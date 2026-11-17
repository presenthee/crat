//! Evaluation sidecar: which output declaration each pointer-pass rewrite derived from which input declaration.
//! Keys follow typed_counter's T1 (`kind`, `owner` = def_path_str, `name`, `idx`).
use rustc_hash::{FxHashMap, FxHashSet};
use rustc_hir::{self as hir, HirId, intravisit};
use rustc_middle::{mir::Local, ty::TyCtxt};
use rustc_span::{Symbol, def_id::LocalDefId};

#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize)]
pub struct DeclKey {
    pub kind: &'static str,
    pub owner: String,
    pub name: String,
    pub idx: String,
}

#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize)]
pub struct ProvenanceRecord {
    pub stage: u8,
    pub rewrite: &'static str,
    pub derived: Option<DeclKey>,
    pub origin: Option<DeclKey>,
}

pub const FIELD_SPEC: (u8, &str) = (1, "field-spec");
pub const EPOCH_SPLIT: (u8, &str) = (2, "epoch-split");
pub const SNAPSHOT: (u8, &str) = (3, "snapshot");
pub const ARRAY_INDEX: (u8, &str) = (4, "array-index");

pub fn record(
    which: (u8, &'static str),
    derived: Option<DeclKey>,
    origin: Option<DeclKey>,
) -> ProvenanceRecord {
    ProvenanceRecord {
        stage: which.0,
        rewrite: which.1,
        derived,
        origin,
    }
}

pub fn fresh_local_key(tcx: TyCtxt<'_>, owner: LocalDefId, name: &str) -> DeclKey {
    DeclKey {
        kind: "local",
        owner: tcx.def_path_str(owner),
        name: name.to_owned(),
        idx: "0".into(),
    }
}

pub fn fn_key(owner: String) -> DeclKey {
    DeclKey {
        kind: "fn",
        owner,
        name: "-".into(),
        idx: "-".into(),
    }
}

/// typed_counter's local `idx`: the ordinal of `binding` among the function's same-named non-parameter bindings,
/// in HIR visit order (`intravisit::walk_body`, nested bodies not entered). `name` is the binding ident's
/// `to_string()`, as typed_counter prints it.
pub fn local_key(tcx: TyCtxt<'_>, owner: LocalDefId, binding: HirId) -> DeclKey {
    let body = tcx.hir_body_owned_by(owner);
    let mut params = FxHashSet::default();
    for p in body.params {
        if let hir::PatKind::Binding(_, id, _, _) = p.pat.kind {
            params.insert(id);
        }
    }
    let mut v = Ordinal {
        target: binding,
        name: tcx.hir_name(binding),
        params,
        n: 0,
        found: None,
    };
    intravisit::walk_body(&mut v, body);
    let (name, idx) = v.found.map_or_else(
        || (tcx.hir_name(binding).to_string(), "?".into()),
        |(name, n)| (name, n.to_string()),
    );
    DeclKey {
        kind: "local",
        owner: tcx.def_path_str(owner),
        name,
        idx,
    }
}

struct Ordinal {
    target: HirId,
    name: Symbol,
    params: FxHashSet<HirId>,
    n: usize,
    found: Option<(String, usize)>,
}

impl<'tcx> intravisit::Visitor<'tcx> for Ordinal {
    fn visit_pat(&mut self, p: &'tcx hir::Pat<'tcx>) {
        if let hir::PatKind::Binding(_, id, ident, _) = p.kind
            && !self.params.contains(&id)
            && ident.name == self.name
        {
            if id == self.target && self.found.is_none() {
                self.found = Some((ident.to_string(), self.n));
            }
            self.n += 1;
        }
        intravisit::walk_pat(self, p);
    }
}

/// `struct_array_targets.json`: the user bindings whose offsets make struct-arrays merge a field group.
#[derive(Debug, Default, PartialEq, Eq, serde::Serialize)]
pub struct StructArrayTargetFile {
    /// struct-arrays rewrote the AST (an affected program, spec §4.6)
    pub changed: bool,
    pub targets: Vec<DeclKey>,
    pub unresolved: usize,
}

/// typed_counter's key of a user binding: `param` with its position for a parameter pattern, else `local_key`.
pub fn binding_key(tcx: TyCtxt<'_>, owner: LocalDefId, binding: HirId) -> DeclKey {
    let body = tcx.hir_body_owned_by(owner);
    for (i, p) in body.params.iter().enumerate() {
        if let hir::PatKind::Binding(_, id, ident, _) = p.pat.kind
            && id == binding
        {
            return DeclKey {
                kind: "param",
                owner: tcx.def_path_str(owner),
                name: ident.to_string(),
                idx: i.to_string(),
            };
        }
    }
    local_key(tcx, owner, binding)
}

pub fn struct_array_targets(
    tcx: TyCtxt<'_>,
    sites: &[crate::analyses::struct_array_field::OffsetSite],
) -> StructArrayTargetFile {
    let mut out = StructArrayTargetFile::default();
    let mut bindings: FxHashMap<LocalDefId, FxHashMap<Local, HirId>> = FxHashMap::default();
    for site in sites {
        let by_local = bindings.entry(site.fn_did).or_insert_with(|| {
            utils::ir::map_thir_to_mir(site.fn_did, false, tcx)
                .binding_to_local
                .into_iter()
                .map(|(hir_id, local)| (local, hir_id))
                .collect()
        });
        match site.local.and_then(|local| by_local.get(&local)) {
            Some(&hir_id) => {
                let key = binding_key(tcx, site.fn_did, hir_id);
                if !out.targets.contains(&key) {
                    out.targets.push(key);
                }
            }
            None => out.unresolved += 1,
        }
    }
    out
}

/// typed_counter's key of parameter `index` of `owner`; `None` past the declared params (variadic)
pub fn param_key(tcx: TyCtxt<'_>, owner: LocalDefId, index: usize) -> Option<DeclKey> {
    let param = tcx.hir_body_owned_by(owner).params.get(index)?;
    let name = match param.pat.kind {
        hir::PatKind::Binding(_, _, ident, _) => ident.to_string(),
        _ => format!("_arg{index}"),
    };
    Some(DeclKey {
        kind: "param",
        owner: tcx.def_path_str(owner),
        name,
        idx: index.to_string(),
    })
}
