use super::*;

fn rewrite_with_config(code: &str, config: &Config) -> (String, BytemuckDependency) {
    let (s, bytemuck, _) =
        ::utils::compilation::run_compiler_on_str(code, |tcx| replace_local_borrows(config, tcx))
            .unwrap();
    (s, bytemuck)
}

fn rewrite_struct_arrays_with_config(code: &str, config: &Config) -> (String, bool) {
    ::utils::compilation::run_compiler_on_str(code, |tcx| {
        let (s, changed, _) = rewrite_struct_arrays(config, tcx);
        (s, changed)
    })
    .unwrap()
}

fn rewrite_array_local_provenance_with_config(code: &str, config: &Config) -> (String, bool) {
    ::utils::compilation::run_compiler_on_str(code, |tcx| {
        rewrite_array_local_provenance(config, tcx)
    })
    .unwrap()
}

fn run_gated_prepasses_then_pointer(code: &str, config: &Config) -> (GatedPrepassResult, String) {
    let gated = run_gated_pointer_prepasses(config, code);
    let (final_source, _) = rewrite_with_config(&gated.source, config);
    (gated, final_source)
}

fn rewrite_array_local_provenance_with_allowlist(
    code: &str,
    accepted: Option<&rustc_hash::FxHashSet<crate::rewriter::profitability::CandidateId>>,
    lineage: &crate::rewriter::profitability::LineageCatalog,
) -> crate::rewriter::array_local_index_rewriter::ArrayLocalRewriteResult {
    ::utils::compilation::run_compiler_on_str(code, |tcx| {
        crate::rewriter::rewrite_array_local_provenance_with_allowlist(
            &Config::default(),
            tcx,
            accepted,
            lineage,
        )
    })
    .unwrap()
}

fn array_local_trace_events(code: &str) -> Vec<crate::rewriter::array_local_trace::TraceEvent> {
    ::utils::compilation::run_compiler_on_str(code, |tcx| {
        crate::rewriter::rewrite_array_local_provenance_trace(&Config::default(), tcx, true).1
    })
    .unwrap()
}

fn rewrite_struct_arrays_then_pointer(code: &str, config: &Config) -> (String, BytemuckDependency) {
    let (pre, changed) = rewrite_struct_arrays_with_config(code, config);
    let input = if changed { pre.as_str() } else { code };
    rewrite_with_config(input, config)
}

fn rewrite_struct_arrays_then_array_local_then_pointer(
    code: &str,
    config: &Config,
) -> (String, BytemuckDependency) {
    let (pre, struct_changed) = rewrite_struct_arrays_with_config(code, config);
    let input = if struct_changed { pre.as_str() } else { code };
    let (pre, array_changed) = rewrite_array_local_provenance_with_config(input, config);
    let input = if array_changed { pre.as_str() } else { input };
    rewrite_with_config(input, config)
}

fn rewrite_struct_param_fields_with_config(code: &str, config: &Config) -> (String, bool) {
    let (s, changed, _) = rewrite_struct_param_fields_full(code, config);
    (s, changed)
}

fn rewrite_struct_param_fields_full(
    code: &str,
    config: &Config,
) -> (String, bool, ::utils::field_spec::FieldSpecMap) {
    ::utils::compilation::run_compiler_on_str(code, |tcx| rewrite_struct_param_fields(config, tcx))
        .unwrap()
}

fn rewrite_struct_param_fields_then_pointer(
    code: &str,
    config: &Config,
) -> (String, BytemuckDependency) {
    let (pre, changed) = rewrite_struct_param_fields_with_config(code, config);
    let input = if changed { pre.as_str() } else { code };
    rewrite_with_config(input, config)
}

fn run_param_field_test(code: &str, includes: &[&str], excludes: &[&str]) {
    let config = Config::default();
    let (s, _) = rewrite_struct_param_fields_with_config(code, &config);
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    for include in includes {
        assert!(s.contains(include), "Expected to find `{include}` in:\n{s}");
    }
    for exclude in excludes {
        assert!(
            !s.contains(exclude),
            "Expected not to find `{exclude}` in:\n{s}",
        );
    }
}

fn run_param_field_test_with_config(
    code: &str,
    config: &Config,
    includes: &[&str],
    excludes: &[&str],
) {
    let (s, _) = rewrite_struct_param_fields_with_config(code, config);
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    for include in includes {
        assert!(s.contains(include), "Expected to find `{include}` in:\n{s}");
    }
    for exclude in excludes {
        assert!(
            !s.contains(exclude),
            "Expected not to find `{exclude}` in:\n{s}",
        );
    }
}

#[test]
fn test_struct_param_field_basic_specialization() {
    run_param_field_test(
        r#"
use ::libc;
#[repr(C)]
pub struct st {
    pub lookup: [u16; 4],
    pub lit: [u32; 4],
}
pub unsafe extern "C" fn build(mut s: *mut st, mut tree: *mut u32) -> libc::c_int {
    if !s.is_null() {
        (*s).lookup[0] = 1 as u16;
    }
    *tree.offset(0) = 0 as u32;
    return 0 as libc::c_int;
}
pub unsafe extern "C" fn fixed(mut s: *mut st) -> libc::c_int {
    return build(s, ((*s).lit).as_mut_ptr());
}
pub unsafe extern "C" fn dynamic(mut s: *mut st) -> libc::c_int {
    return build(0 as *mut st, ((*s).lit).as_mut_ptr());
}
"#,
        &[
            "fn build(mut s: *mut [u16; 4]",
            "(*s)[0] = 1 as u16",
            "&mut (*s).lookup as *mut [u16; 4]",
            "0 as *mut [u16; 4]",
        ],
        &["build(s,", "build(0 as *mut st"],
    );
}

#[test]
fn test_struct_param_field_no_trigger_no_rewrite() {
    // no call site aliases the struct-pointer arg with a sibling field
    // pointer, so build never becomes a trigger and the 2-field struct stays
    // unspecialized; excludes prove no narrowing happened anywhere
    run_param_field_test(
        r#"
use ::libc;
#[repr(C)]
pub struct st {
    pub lookup: [u16; 4],
    pub lit: [u32; 4],
}
pub unsafe extern "C" fn build(mut s: *mut st, mut tree: *mut u32) -> libc::c_int {
    (*s).lookup[0] = 1 as u16;
    *tree.offset(0) = 0 as u32;
    return 0 as libc::c_int;
}
pub unsafe extern "C" fn fixed(mut s: *mut st, mut tree: *mut u32) -> libc::c_int {
    return build(s, tree);
}
"#,
        &["fn build(mut s: *mut st"],
        &["as *mut [u16; 4]", "*mut [u16; 4]"],
    );
}

#[test]
fn test_struct_param_field_forwarding_chain() {
    run_param_field_test(
        r#"
use ::libc;
#[repr(C)]
pub struct st {
    pub lookup: [u16; 4],
    pub lit: [u32; 4],
}
pub unsafe extern "C" fn inner(mut s: *mut st) -> libc::c_int {
    (*s).lookup[1] = 2 as u16;
    return 0 as libc::c_int;
}
pub unsafe extern "C" fn outer(mut s: *mut st, mut tree: *mut u32) -> libc::c_int {
    (*s).lookup[0] = 1 as u16;
    *tree.offset(0) = 0 as u32;
    return inner(s);
}
pub unsafe extern "C" fn top(mut s: *mut st) -> libc::c_int {
    return outer(s, ((*s).lit).as_mut_ptr());
}
"#,
        &[
            "fn inner(mut s: *mut [u16; 4]",
            "fn outer(mut s: *mut [u16; 4]",
            "inner(s)",
            "&mut (*s).lookup as *mut [u16; 4]",
        ],
        &["fn inner(mut s: *mut st", "fn outer(mut s: *mut st"],
    );
}

#[test]
fn test_struct_param_field_source_alias_blocks_rewrite() {
    // `let t = s;` passes the MIR gate but fails AST edit resolution:
    // the group must be dropped whole
    run_param_field_test(
        r#"
use ::libc;
#[repr(C)]
pub struct st {
    pub lookup: [u16; 4],
    pub lit: [u32; 4],
}
pub unsafe extern "C" fn build(mut s: *mut st, mut tree: *mut u32) -> libc::c_int {
    let mut t: *mut st = s;
    (*t).lookup[0] = 1 as u16;
    *tree.offset(0) = 0 as u32;
    return 0 as libc::c_int;
}
pub unsafe extern "C" fn fixed(mut s: *mut st) -> libc::c_int {
    return build(s, ((*s).lit).as_mut_ptr());
}
"#,
        &["fn build(mut s: *mut st"],
        &["as *mut [u16; 4]", "*mut [u16; 4]"],
    );
}

#[test]
fn test_maybe_null_caller_gets_guarded_site() {
    // stray's `p = s;` assigns the bare param outside any rewritable AST
    // shape, but under guarded emission this no longer drops inner/outer:
    // stray is never selected (trigger-based selection), so no AST drop and
    // no cascade fire for it. instead, once inner/outer specialize via
    // top's trigger, stray's call site into inner receives a hoisted guard.
    // stray's own signature is unchanged (it is not itself selected); the
    // guard soundly preserves the null sentinel (null -> null field pointer)
    run_param_field_test(
        r#"
use ::libc;
#[repr(C)]
pub struct st {
    pub lookup: [u16; 4],
    pub lit: [u32; 4],
}
pub unsafe extern "C" fn inner(mut s: *mut st) -> libc::c_int {
    if !s.is_null() {
        (*s).lookup[1] = 2 as u16;
    }
    return 0 as libc::c_int;
}
pub unsafe extern "C" fn outer(mut s: *mut st, mut tree: *mut u32) -> libc::c_int {
    (*s).lookup[0] = 1 as u16;
    *tree.offset(0) = 0 as u32;
    return inner(s);
}
pub unsafe extern "C" fn top(mut s: *mut st) -> libc::c_int {
    return outer(s, ((*s).lit).as_mut_ptr());
}
pub unsafe extern "C" fn stray(mut s: *mut st, mut flag: libc::c_int) -> libc::c_int {
    let mut p: *mut st = 0 as *mut st;
    if flag != 0 {
        p = s;
    }
    return inner(p);
}
"#,
        &[
            "fn inner(mut s: *mut [u16; 4]",
            "fn outer(mut s: *mut [u16; 4]",
            "fn stray(mut s: *mut st",
            "let __crat_g0 = p;",
            "if __crat_g0.is_null()",
            "inner(__crat_g0_field",
        ],
        &["inner(p)"],
    );
}

#[test]
fn test_struct_param_field_specializes_inside_mod_wrapper() {
    // c2rust wraps everything in `pub mod src { pub mod lib { ... } }`;
    // the rewriter must recurse into nested modules to find struct/fn items
    run_param_field_test(
        r#"
use ::libc;
pub mod src {
    pub mod lib {
        use ::libc;
        #[repr(C)]
        pub struct st {
            pub lookup: [u16; 4],
            pub lit: [u32; 4],
        }
        pub unsafe extern "C" fn build(mut s: *mut st, mut tree: *mut u32) -> libc::c_int {
            if !s.is_null() {
                (*s).lookup[0] = 1 as u16;
            }
            *tree.offset(0) = 0 as u32;
            return 0 as libc::c_int;
        }
        pub unsafe extern "C" fn fixed(mut s: *mut st) -> libc::c_int {
            return build(s, ((*s).lit).as_mut_ptr());
        }
        pub unsafe extern "C" fn dynamic(mut s: *mut st) -> libc::c_int {
            return build(0 as *mut st, ((*s).lit).as_mut_ptr());
        }
    }
}
"#,
        &[
            "fn build(mut s: *mut [u16; 4]",
            "(*s)[0] = 1 as u16",
            "&mut (*s).lookup as *mut [u16; 4]",
            "0 as *mut [u16; 4]",
        ],
        &["build(s,", "build(0 as *mut st"],
    );
}

#[test]
fn test_struct_param_field_const_param_specialization() {
    run_param_field_test(
        r#"
use ::libc;
#[repr(C)]
pub struct st {
    pub lookup: [u16; 4],
    pub lit: [u32; 4],
}
pub unsafe extern "C" fn probe(mut s: *const st, mut tree: *mut u32) -> libc::c_int {
    if !s.is_null() {
        return (*s).lookup[0] as libc::c_int;
    }
    *tree.offset(0) = 0 as u32;
    return 0 as libc::c_int;
}
pub unsafe extern "C" fn fixed(mut s: *mut st) -> libc::c_int {
    return probe(s, ((*s).lit).as_mut_ptr());
}
pub unsafe extern "C" fn dynamic(mut s: *mut st) -> libc::c_int {
    return probe(0 as *const st, ((*s).lit).as_mut_ptr());
}
"#,
        &[
            "fn probe(mut s: *const [u16; 4]",
            "&(*s).lookup as *const [u16; 4]",
            "0 as *const [u16; 4]",
        ],
        &["probe(s,", "probe(0 as *const st"],
    );
}

#[test]
fn test_struct_param_field_mixed_mut_forwarding() {
    // a *mut caller param forwards into a *const callee param: both specialize,
    // the forwarding arg stays bare (implicit *mut -> *const coercion)
    run_param_field_test(
        r#"
use ::libc;
#[repr(C)]
pub struct st {
    pub lookup: [u16; 4],
    pub lit: [u32; 4],
}
pub unsafe extern "C" fn inner(mut s: *const st) -> libc::c_int {
    return (*s).lookup[1] as libc::c_int;
}
pub unsafe extern "C" fn outer(mut s: *mut st, mut tree: *mut u32) -> libc::c_int {
    (*s).lookup[0] = 1 as u16;
    *tree.offset(0) = 0 as u32;
    return inner(s);
}
pub unsafe extern "C" fn top(mut s: *mut st) -> libc::c_int {
    return outer(s, ((*s).lit).as_mut_ptr());
}
"#,
        &[
            "fn inner(mut s: *const [u16; 4]",
            "fn outer(mut s: *mut [u16; 4]",
            "inner(s)",
        ],
        &["fn inner(mut s: *const st", "fn outer(mut s: *mut st"],
    );
}

#[test]
fn test_struct_param_field_exposed_renamed_with_record() {
    // exposed by config name match, no attribute on the fn: the internal fn
    // is renamed and stripped as before, but no wrapper is emitted -- the
    // original `build` name disappears entirely, replaced by one
    // FieldSpecEntry the caller (a later pass) can use to synthesize the
    // ABI shim
    let code = r#"
use ::libc;
#[repr(C)]
pub struct st {
    pub lookup: [u16; 4],
    pub lit: [u32; 4],
}
pub unsafe extern "C" fn build(mut s: *mut st, mut tree: *mut u32) -> libc::c_int {
    if !s.is_null() {
        (*s).lookup[0] = 1 as u16;
    }
    *tree.offset(0) = 0 as u32;
    return 0 as libc::c_int;
}
pub unsafe extern "C" fn fixed(mut s: *mut st) -> libc::c_int {
    return build(s, ((*s).lit).as_mut_ptr());
}
"#;
    let mut config = Config::default();
    config.c_exposed_fns.insert("build".to_string());
    let (s, _, map) = rewrite_struct_param_fields_full(code, &config);
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("fn build_field(mut s: *mut [u16; 4]"), "{s}");
    assert!(!s.contains("fn build("), "{s}");
    assert!(!s.contains("no_mangle"), "{s}");

    let entry = map.get("build").unwrap_or_else(|| panic!("{map:?}"));
    assert_eq!(entry.internal, "build_field");
    assert!(matches!(
        entry.attr,
        ::utils::field_spec::FieldSpecAttr::NoMangle
    ));
    assert_eq!(entry.params.len(), 1);
    assert_eq!(entry.params[0].index, 0);
    assert_eq!(entry.params[0].struct_name, "st");
    assert_eq!(entry.params[0].field, "lookup");
    assert_eq!(entry.params[0].mutbl, "mut");
    // module-path format, crate-root case: `tcx.def_path_str` for a
    // top-level fn is just its own name (no `::`), so the module is empty
    assert_eq!(entry.module, "");
}

#[test]
fn test_struct_param_field_module_path_format() {
    // pins the module-path format for a fn nested in c2rust's `pub mod src {
    // pub mod lib { ... } }` wrapper: `tcx.def_path_str` prints
    // `src::lib::build`, so the record's module (the fn's own trailing
    // segment stripped off) is `src::lib`
    let code = r#"
use ::libc;
pub mod src {
    pub mod lib {
        use ::libc;
        #[repr(C)]
        pub struct st {
            pub lookup: [u16; 4],
            pub lit: [u32; 4],
        }
        pub unsafe extern "C" fn build(mut s: *mut st, mut tree: *mut u32) -> libc::c_int {
            if !s.is_null() {
                (*s).lookup[0] = 1 as u16;
            }
            *tree.offset(0) = 0 as u32;
            return 0 as libc::c_int;
        }
        pub unsafe extern "C" fn fixed(mut s: *mut st) -> libc::c_int {
            return build(s, ((*s).lit).as_mut_ptr());
        }
    }
}
"#;
    let mut config = Config::default();
    config.c_exposed_fns.insert("build".to_string());
    let (s, _, map) = rewrite_struct_param_fields_full(code, &config);
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    let entry = map.get("build").unwrap_or_else(|| panic!("{map:?}"));
    assert_eq!(entry.module, "src::lib");
}

#[test]
fn test_struct_param_field_export_name_records_export_name() {
    // the exposed C symbol comes from #[export_name]: the renamed internal
    // function loses the attribute (no wrapper is emitted to carry it), and
    // the record's attr captures the export_name value instead
    let code = r#"
use ::libc;
#[repr(C)]
pub struct st {
    pub lookup: [u16; 4],
    pub lit: [u32; 4],
}
#[export_name = "build"]
pub unsafe extern "C" fn build_impl(mut s: *mut st, mut tree: *mut u32) -> libc::c_int {
    if !s.is_null() {
        (*s).lookup[0] = 1 as u16;
    }
    *tree.offset(0) = 0 as u32;
    return 0 as libc::c_int;
}
pub unsafe extern "C" fn fixed(mut s: *mut st) -> libc::c_int {
    return build_impl(s, ((*s).lit).as_mut_ptr());
}
"#;
    let mut config = Config::default();
    config.c_exposed_fns.insert("build".to_string());
    let (s, _, map) = rewrite_struct_param_fields_full(code, &config);
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(
        s.contains("fn build_impl_field(mut s: *mut [u16; 4]"),
        "{s}"
    );
    assert!(!s.contains("fn build_impl(mut s: *mut st"), "{s}");
    assert_eq!(s.matches("export_name").count(), 0, "{s}");

    let entry = map.get("build").unwrap_or_else(|| panic!("{map:?}"));
    assert_eq!(entry.internal, "build_impl_field");
    assert!(matches!(
        &entry.attr,
        ::utils::field_spec::FieldSpecAttr::ExportName(s) if s == "build"
    ));
}

#[test]
fn test_struct_param_field_wrapper_name_collision_skips() {
    // a pre-existing `build_field` item blocks the rename; the target is dropped
    let code = r#"
use ::libc;
#[repr(C)]
pub struct st {
    pub lookup: [u16; 4],
    pub lit: [u32; 4],
}
pub unsafe extern "C" fn build_field() {}
pub unsafe extern "C" fn build(mut s: *mut st, mut tree: *mut u32) -> libc::c_int {
    if !s.is_null() {
        (*s).lookup[0] = 1 as u16;
    }
    *tree.offset(0) = 0 as u32;
    return 0 as libc::c_int;
}
pub unsafe extern "C" fn fixed(mut s: *mut st) -> libc::c_int {
    return build(s, ((*s).lit).as_mut_ptr());
}
"#;
    let mut config = Config::default();
    config.c_exposed_fns.insert("build".to_string());
    let (s, _, map) = rewrite_struct_param_fields_full(code, &config);
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("fn build(mut s: *mut st"), "{s}");
    assert!(!s.contains("as *mut [u16; 4]"), "{s}");
    assert!(!map.contains_key("build"), "{map:?}");
}

#[test]
fn test_struct_param_field_forward_into_exposed_retargets() {
    // non-exposed outer forwards into exposed inner: outer's forwarding call
    // must retarget to the renamed inner_field
    let code = r#"
use ::libc;
#[repr(C)]
pub struct st {
    pub lookup: [u16; 4],
    pub lit: [u32; 4],
}
pub unsafe extern "C" fn inner(mut s: *mut st) -> libc::c_int {
    (*s).lookup[1] = 2 as u16;
    return 0 as libc::c_int;
}
pub unsafe extern "C" fn outer(mut s: *mut st, mut tree: *mut u32) -> libc::c_int {
    (*s).lookup[0] = 1 as u16;
    *tree.offset(0) = 0 as u32;
    return inner(s);
}
pub unsafe extern "C" fn top(mut s: *mut st) -> libc::c_int {
    return outer(s, ((*s).lit).as_mut_ptr());
}
"#;
    let mut config = Config::default();
    config.c_exposed_fns.insert("inner".to_string());
    run_param_field_test_with_config(
        code,
        &config,
        &[
            "fn inner_field(mut s: *mut [u16; 4]",
            "inner_field(s)",
            "fn outer(mut s: *mut [u16; 4]",
        ],
        &["fn inner(mut s: *mut st", "fn inner(mut s: *mut [u16; 4]"],
    );
}

#[test]
fn test_struct_param_field_no_mangle_records_no_mangle() {
    // the internal fn must lose #[no_mangle] (no wrapper is emitted to keep
    // it); the record's attr is NoMangle. fixed's call site aliases s with a
    // sibling field pointer, triggering build's selection under the
    // trigger-based policy
    let code = r#"
use ::libc;
#[repr(C)]
pub struct st {
    pub lookup: [u16; 4],
    pub lit: [u32; 4],
}
#[no_mangle]
pub unsafe extern "C" fn build(mut s: *mut st, mut tree: *mut u32) -> libc::c_int {
    if !s.is_null() {
        (*s).lookup[0] = 1 as u16;
    }
    *tree.offset(0) = 0 as u32;
    return 0 as libc::c_int;
}
pub unsafe extern "C" fn fixed(mut s: *mut st) -> libc::c_int {
    return build(s, ((*s).lit).as_mut_ptr());
}
"#;
    let mut config = Config::default();
    config.c_exposed_fns.insert("build".to_string());
    let (s, _, map) = rewrite_struct_param_fields_full(code, &config);
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("fn build_field(mut s: *mut [u16; 4]"), "{s}");
    assert!(!s.contains("fn build(mut s: *mut st"), "{s}");
    assert_eq!(s.matches("no_mangle").count(), 0, "{s}");

    let entry = map.get("build").unwrap_or_else(|| panic!("{map:?}"));
    assert_eq!(entry.internal, "build_field");
    assert!(matches!(
        entry.attr,
        ::utils::field_spec::FieldSpecAttr::NoMangle
    ));
}

#[test]
fn test_struct_param_field_const_to_const_forwarding() {
    // top's call site aliases s with a sibling field pointer, triggering
    // outer's selection; outer forwards s into inner, which the forward
    // closure then selects too
    run_param_field_test(
        r#"
use ::libc;
#[repr(C)]
pub struct st {
    pub lookup: [u16; 4],
    pub lit: [u32; 4],
}
pub unsafe extern "C" fn inner(mut s: *const st) -> libc::c_int {
    return (*s).lookup[1] as libc::c_int;
}
pub unsafe extern "C" fn outer(mut s: *const st, mut tree: *mut u32) -> libc::c_int {
    if (*s).lookup[0] as libc::c_int != 0 {
        return inner(s);
    }
    *tree.offset(0) = 0 as u32;
    return 0 as libc::c_int;
}
pub unsafe extern "C" fn top(mut s: *mut st) -> libc::c_int {
    return outer(s, ((*s).lit).as_mut_ptr());
}
"#,
        &[
            "fn inner(mut s: *const [u16; 4]",
            "fn outer(mut s: *const [u16; 4]",
            "inner(s)",
        ],
        &["*const st"],
    );
}

#[test]
fn test_struct_param_field_const_record() {
    // a read-only param specializes to a *const field pointer; the record's
    // param mutbl must reflect that, and no wrapper body (the old
    // null-guard-conversion `let` text) should appear anywhere. fixed's call
    // site aliases s with a sibling field pointer, triggering probe's
    // selection under the trigger-based policy
    let code = r#"
use ::libc;
#[repr(C)]
pub struct st {
    pub lookup: [u16; 4],
    pub lit: [u32; 4],
}
pub unsafe extern "C" fn probe(mut s: *const st, mut tree: *mut u32) -> libc::c_int {
    if !s.is_null() {
        return (*s).lookup[0] as libc::c_int;
    }
    *tree.offset(0) = 0 as u32;
    return 0 as libc::c_int;
}
pub unsafe extern "C" fn fixed(mut s: *mut st) -> libc::c_int {
    return probe(s, ((*s).lit).as_mut_ptr());
}
"#;
    let mut config = Config::default();
    config.c_exposed_fns.insert("probe".to_string());
    let (s, _, map) = rewrite_struct_param_fields_full(code, &config);
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("fn probe_field(mut s: *const [u16; 4]"), "{s}");
    assert!(!s.contains("fn probe(mut s: *const st"), "{s}");
    assert!(!s.contains("__crat_s_field"), "{s}");
    assert!(!s.contains("if s.is_null() { 0 as *const"), "{s}");

    let entry = map.get("probe").unwrap_or_else(|| panic!("{map:?}"));
    assert_eq!(entry.internal, "probe_field");
    assert_eq!(entry.params.len(), 1);
    assert_eq!(entry.params[0].mutbl, "const");
}

#[test]
fn test_struct_param_field_renamed_fn_survives_borrow_promotion() {
    // regression (adapted): the wrapper's null-guarded field conversion used
    // to be emitted inline in the call argument, which collided with
    // replace_local_borrows's independent hoist-opt-ref-borrow and
    // is_null->is_none rewrite rules, producing E0502/E0284-shaped output
    // (see generic_foreach corpus case). the wrapper is gone now, but the
    // chained harness still pins that the renamed fns and their retargeted
    // call sites type-check cleanly once chained through borrow promotion.
    // clear/get each stay single-field candidates (clear touches only size;
    // get only touches data). fixed_clear/fixed_get each pass s alongside a
    // sibling field-address argument on the same base (the standard trigger
    // idiom), triggering clear's and get's selection under the trigger-based
    // policy; use_clear_null exercises a plain null-literal call site, valid
    // once clear is already selected
    let code = r#"
use ::libc;
#[repr(C)]
pub struct st {
    pub size: usize,
    pub data: *mut i32,
    pub lit: [u32; 4],
}
pub unsafe extern "C" fn clear(mut s: *mut st, mut tree: *mut u32) {
    if !s.is_null() {
        (*s).size = 0 as usize;
    }
    *tree.offset(0) = 0 as u32;
}
pub unsafe extern "C" fn get(mut s: *mut st, mut index: usize, mut tree: *mut u32) -> i32 {
    *tree.offset(0) = 0 as u32;
    return *((*s).data).offset(index as isize);
}
pub unsafe extern "C" fn use_clear_null() {
    clear(0 as *mut st, 0 as *mut u32);
}
pub unsafe extern "C" fn fixed_clear(mut s: *mut st) {
    clear(s, ((*s).lit).as_mut_ptr());
}
pub unsafe extern "C" fn fixed_get(mut s: *mut st, mut index: usize) -> i32 {
    return get(s, index, ((*s).lit).as_mut_ptr());
}
"#;
    let mut config = Config::default();
    config.c_exposed_fns.insert("clear".to_string());
    config.c_exposed_fns.insert("get".to_string());
    let (s, _) = rewrite_struct_param_fields_then_pointer(code, &config);
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("fn clear_field"), "{s}");
    assert!(s.contains("fn get_field"), "{s}");
    assert!(s.contains("clear_field("), "{s}");
    assert!(s.contains("get_field("), "{s}");
    assert!(!s.contains("fn clear("), "{s}");
    assert!(!s.contains("fn get("), "{s}");
    assert!(!s.contains("_borrowed = None"), "{s}");
    assert!(!s.contains("None.as_deref_mut"), "{s}");
    assert!(!s.contains("(None).as_deref"), "{s}");
}

#[test]
fn test_guarded_site_statement_mut() {
    // stranger passes a maybe-null local p to selected build in statement
    // position: no sibling field pointer, no nullity fact, so the site gets
    // a hoisted guard rather than dropping build's selection
    run_param_field_test(
        r#"
use ::libc;
#[repr(C)]
pub struct st {
    pub lookup: [u16; 4],
    pub lit: [u32; 4],
}
pub unsafe extern "C" fn build(mut s: *mut st, mut tree: *mut u32) -> libc::c_int {
    if !s.is_null() {
        (*s).lookup[0] = 1 as u16;
    }
    *tree.offset(0) = 0 as u32;
    return 0 as libc::c_int;
}
pub unsafe extern "C" fn fixed(mut s: *mut st) -> libc::c_int {
    return build(s, ((*s).lit).as_mut_ptr());
}
pub unsafe extern "C" fn stranger(mut s: *mut st, mut tree: *mut u32, mut flag: libc::c_int) -> libc::c_int {
    let mut p: *mut st = 0 as *mut st;
    if flag != 0 {
        p = s;
    }
    build(p, tree);
    return 0 as libc::c_int;
}
"#,
        &[
            "fn build(mut s: *mut [u16; 4]",
            "if __crat_g0.is_null()",
            "0 as *mut [u16; 4]",
            "&mut (*__crat_g0).lookup as *mut [u16; 4]",
            "build(__crat_g0_field",
        ],
        &["build(p,"],
    );
}

#[test]
fn test_guarded_site_const() {
    // const-demoted callee (reads only): guarded caller gets the const-branch
    // shape
    run_param_field_test(
        r#"
use ::libc;
#[repr(C)]
pub struct st {
    pub lookup: [u16; 4],
    pub lit: [u32; 4],
}
pub unsafe extern "C" fn probe(mut s: *const st, mut tree: *mut u32) -> libc::c_int {
    if !s.is_null() {
        return (*s).lookup[0] as libc::c_int;
    }
    *tree.offset(0) = 0 as u32;
    return 0 as libc::c_int;
}
pub unsafe extern "C" fn fixed(mut s: *mut st) -> libc::c_int {
    return probe(s, ((*s).lit).as_mut_ptr());
}
pub unsafe extern "C" fn stranger(mut s: *mut st, mut tree: *mut u32, mut flag: libc::c_int) -> libc::c_int {
    let mut p: *const st = 0 as *const st;
    if flag != 0 {
        p = s;
    }
    probe(p, tree);
    return 0 as libc::c_int;
}
"#,
        &[
            "fn probe(mut s: *const [u16; 4]",
            "&(*__crat_g0).lookup as *const [u16; 4]",
            "0 as *const [u16; 4]",
        ],
        &["probe(p,"],
    );
}

#[test]
fn test_guarded_site_in_if_condition() {
    // the two lets appear before the `if` statement; the call inside the
    // condition uses the hoisted name
    run_param_field_test(
        r#"
use ::libc;
#[repr(C)]
pub struct st {
    pub lookup: [u16; 4],
    pub lit: [u32; 4],
}
pub unsafe extern "C" fn build(mut s: *mut st, mut tree: *mut u32) -> libc::c_int {
    if !s.is_null() {
        (*s).lookup[0] = 1 as u16;
    }
    *tree.offset(0) = 0 as u32;
    return 0 as libc::c_int;
}
pub unsafe extern "C" fn fixed(mut s: *mut st) -> libc::c_int {
    return build(s, ((*s).lit).as_mut_ptr());
}
pub unsafe extern "C" fn stranger(mut s: *mut st, mut tree: *mut u32, mut flag: libc::c_int) -> libc::c_int {
    let mut p: *mut st = 0 as *mut st;
    if flag != 0 {
        p = s;
    }
    if build(p, tree) != 0 as libc::c_int {
        return 1 as libc::c_int;
    }
    return 0 as libc::c_int;
}
"#,
        &[
            "let __crat_g0 = p;",
            "if __crat_g0.is_null()",
            "if build(__crat_g0_field",
        ],
        &["build(p,"],
    );
}

#[test]
fn test_guarded_site_in_loop_body() {
    // the guarded call as a statement inside a while body: lets emitted
    // inside the loop body immediately before the call statement
    run_param_field_test(
        r#"
use ::libc;
#[repr(C)]
pub struct st {
    pub lookup: [u16; 4],
    pub lit: [u32; 4],
}
pub unsafe extern "C" fn build(mut s: *mut st, mut tree: *mut u32) -> libc::c_int {
    if !s.is_null() {
        (*s).lookup[0] = 1 as u16;
    }
    *tree.offset(0) = 0 as u32;
    return 0 as libc::c_int;
}
pub unsafe extern "C" fn fixed(mut s: *mut st) -> libc::c_int {
    return build(s, ((*s).lit).as_mut_ptr());
}
pub unsafe extern "C" fn stranger(mut s: *mut st, mut tree: *mut u32, mut flag: libc::c_int) -> libc::c_int {
    let mut p: *mut st = 0 as *mut st;
    if flag != 0 {
        p = s;
    }
    while flag != 0 as libc::c_int {
        flag -= 1;
        build(p, tree);
        flag -= 1;
    }
    return 0 as libc::c_int;
}
"#,
        &[
            "flag -= 1;\n        let __crat_g0 = p;",
            "if __crat_g0.is_null()",
            "build(__crat_g0_field",
        ],
        &["build(p,"],
    );
}

#[test]
fn test_two_guarded_args_mixed() {
    // callee with two specialized params (one mut, one const); one caller
    // passes two maybe-null locals: two capture/guard pairs with distinct
    // names
    run_param_field_test(
        r#"
use ::libc;
#[repr(C)]
pub struct st {
    pub lookup: [u16; 4],
    pub lit: [u32; 4],
}
#[repr(C)]
pub struct rd {
    pub val: [u8; 4],
    pub tag: [u8; 4],
}
pub unsafe extern "C" fn build(mut s: *mut st, mut r: *const rd, mut tree: *mut u8) -> libc::c_int {
    if !s.is_null() {
        (*s).lookup[0] = 1 as u16;
    }
    if !r.is_null() {
        *tree.offset(0) = (*r).val[0];
    }
    return 0 as libc::c_int;
}
pub unsafe extern "C" fn fixed(mut s: *mut st, mut r0: *const rd) -> libc::c_int {
    return build(s, r0, ((*s).lit).as_mut_ptr() as *mut u8);
}
pub unsafe extern "C" fn fixed2(mut s: *mut st, mut r0: *const rd) -> libc::c_int {
    return build(s, r0, ((*r0).tag).as_ptr() as *mut u8);
}
pub unsafe extern "C" fn stranger(mut s: *mut st, mut r0: *const rd, mut tree: *mut u8, mut flag: libc::c_int) -> libc::c_int {
    let mut p: *mut st = 0 as *mut st;
    let mut q: *const rd = 0 as *const rd;
    if flag != 0 {
        p = s;
        q = r0;
    }
    build(p, q, tree);
    return 0 as libc::c_int;
}
"#,
        &[
            "fn build(mut s: *mut [u16; 4]",
            "fn build(",
            "let __crat_g0 = p;",
            "let __crat_g1 = q;",
            "&mut (*__crat_g0).lookup as *mut [u16; 4]",
            "&(*__crat_g1).val as *const [u8; 4]",
        ],
        &["build(p, q,"],
    );
}

#[test]
fn test_guarded_site_in_while_head_drops_target() {
    // the guarded call inside a while HEAD has no sound hoist point: the
    // target must be dropped, and the trigger caller alone must not keep it
    // alive (dropping cascades)
    run_param_field_test(
        r#"
use ::libc;
#[repr(C)]
pub struct st {
    pub lookup: [u16; 4],
    pub lit: [u32; 4],
}
pub unsafe extern "C" fn build(mut s: *mut st, mut tree: *mut u32) -> libc::c_int {
    if !s.is_null() {
        (*s).lookup[0] = 1 as u16;
    }
    *tree.offset(0) = 0 as u32;
    return 0 as libc::c_int;
}
pub unsafe extern "C" fn fixed(mut s: *mut st) -> libc::c_int {
    return build(s, ((*s).lit).as_mut_ptr());
}
pub unsafe extern "C" fn stranger(mut s: *mut st, mut tree: *mut u32, mut flag: libc::c_int) -> libc::c_int {
    let mut p: *mut st = 0 as *mut st;
    if flag != 0 {
        p = s;
    }
    while build(p, tree) != 0 as libc::c_int {
        flag -= 1;
    }
    return 0 as libc::c_int;
}
"#,
        &["fn build(mut s: *mut st"],
        &["__crat_", "*mut [u16; 4]"],
    );
}

#[test]
fn test_direct_and_guarded_in_one_fn() {
    // one function with both a FieldSibling site (Direct inline wrap) and a
    // guarded site: both emissions correct side by side
    run_param_field_test(
        r#"
use ::libc;
#[repr(C)]
pub struct st {
    pub lookup: [u16; 4],
    pub lit: [u32; 4],
}
pub unsafe extern "C" fn build(mut s: *mut st, mut tree: *mut u32) -> libc::c_int {
    if !s.is_null() {
        (*s).lookup[0] = 1 as u16;
    }
    *tree.offset(0) = 0 as u32;
    return 0 as libc::c_int;
}
pub unsafe extern "C" fn fixed(mut s: *mut st) -> libc::c_int {
    return build(s, ((*s).lit).as_mut_ptr());
}
pub unsafe extern "C" fn both(mut s: *mut st, mut tree: *mut u32, mut flag: libc::c_int) -> libc::c_int {
    build(s, ((*s).lit).as_mut_ptr());
    let mut p: *mut st = 0 as *mut st;
    if flag != 0 {
        p = s;
    }
    build(p, tree);
    return 0 as libc::c_int;
}
"#,
        &[
            "&mut (*s).lookup as *mut [u16; 4]",
            "let __crat_g0 = p;",
            "if __crat_g0.is_null()",
            "build(__crat_g0_field",
        ],
        &["build(p,", "build(s,"],
    );
}

#[test]
fn test_guarded_site_survives_borrow_promotion() {
    // chained specialize -> replace_local_borrows: a guarded site's hoisted
    // guard must not collide with the downstream borrow-promotion pass
    let code = r#"
use ::libc;
#[repr(C)]
pub struct st {
    pub lookup: [u16; 4],
    pub lit: [u32; 4],
}
pub unsafe extern "C" fn build(mut s: *mut st, mut tree: *mut u32) -> libc::c_int {
    if !s.is_null() {
        (*s).lookup[0] = 1 as u16;
    }
    *tree.offset(0) = 0 as u32;
    return 0 as libc::c_int;
}
pub unsafe extern "C" fn fixed(mut s: *mut st) -> libc::c_int {
    return build(s, ((*s).lit).as_mut_ptr());
}
pub unsafe extern "C" fn stranger(mut s: *mut st, mut tree: *mut u32, mut flag: libc::c_int) -> libc::c_int {
    let mut p: *mut st = 0 as *mut st;
    if flag != 0 {
        p = s;
    }
    build(p, tree);
    return 0 as libc::c_int;
}
"#;
    let config = Config::default();
    let (s, _) = rewrite_struct_param_fields_then_pointer(code, &config);
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(!s.contains("None.as_deref_mut"), "{s}");
}

fn run_test(code: &str, includes: &[&str], excludes: &[&str]) {
    let config = Config::default();
    let (s, _) = rewrite_with_config(code, &config);
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    for include in includes {
        assert!(s.contains(include), "Expected to find `{include}` in:\n{s}");
    }
    for exclude in excludes {
        assert!(
            !s.contains(exclude),
            "Expected not to find `{exclude}` in:\n{s}",
        );
    }
}

fn run_test_with_config(code: &str, config: &Config, includes: &[&str], excludes: &[&str]) {
    let (s, _) = rewrite_with_config(code, config);
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    for include in includes {
        assert!(s.contains(include), "Expected to find `{include}` in:\n{s}");
    }
    for exclude in excludes {
        assert!(
            !s.contains(exclude),
            "Expected not to find `{exclude}` in:\n{s}",
        );
    }
}

#[test]
fn test_local_ptr_to_ref() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut p: *mut libc::c_int = &mut x;
    *p = 10 as libc::c_int;
    let mut q: *mut libc::c_int = p;
    return *q;
}
"#,
        &["&mut"],
        &["*mut"],
    );
}

#[test]
fn test_rewriter_removes_noop_path_statement_after_pointer_update() {
    run_test(
        r#"
pub unsafe fn fill(mut values: *mut i32) {
    loop {
        *values = 1;
        values = values.offset(1);
        values;
        if *values == 0 { break; }
    }
}
"#,
        &["values ="],
        &["values;", "(values).offset"],
    );
}

#[test]
fn test_rewriter_reborrows_mutable_optional_ref_copied_before_reuse() {
    run_test(
        r#"
pub struct Node {
    pub next: *mut Node,
}

extern "C" {
    fn alloc_node() -> *mut Node;
}

pub unsafe fn append(root: *mut Node) -> *mut Node {
    if root.is_null() {
        return alloc_node();
    }
    let mut alias = root;
    while !(*alias).next.is_null() {
        alias = (*alias).next;
    }
    (*alias).next = append((*alias).next);
    root
}
"#,
        &["let mut alias: Option<&mut crate::Node> = (root).as_mut()"],
        &["let mut alias: Option<&mut crate::Node> = root;"],
    );
}

#[test]
fn test_non_null_param_to_ref() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo(p: *const libc::c_int) -> libc::c_int {
    return *p;
}
"#,
        &["fn foo(p: &i32)", "return *p;"],
        &["Option<&i32>", "*const libc::c_int"],
    );
}

#[test]
fn test_param_null_check_before_deref_stays_optional() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo(p: *const libc::c_int) -> libc::c_int {
    if p.is_null() {
        return 0 as libc::c_int;
    }
    return *p;
}
"#,
        &["p: Option<&i32>", "p.is_none()"],
        &["fn foo(p: &i32)"],
    );
}

#[test]
fn test_non_null_param_late_null_check_rewrites_false() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo(p: *const libc::c_int) -> libc::c_int {
    let x = *p;
    if p.is_null() {
        return 0 as libc::c_int;
    }
    return x;
}
"#,
        &["fn foo(p: &i32)", "if false"],
        &["p.is_none()", "Option<&i32>"],
    );
}

#[test]
fn test_blocked_raw_state_param_gets_local_borrow_alias() {
    run_test(
        r#"
#[repr(C)]
pub struct State {
    pub buflen: i32,
    pub t: [u32; 2],
}

extern "C" {
    fn touch_state(state: *mut State);
    fn touch_words(words: *mut u32);
}

pub unsafe extern "C" fn update(mut S: *mut State) -> i32 {
    let mut left: i32 = (*S).buflen;
    (*S).t[0usize] = ((*S).t[0usize]).wrapping_add(1);
    let words: *mut u32 = ((*S).t).as_mut_ptr();
    touch_words(words);
    touch_state(S);
    return left + (*S).t[0usize] as i32;
}
"#,
        &[
            "pub unsafe extern \"C\" fn update(mut S: *mut crate::State)",
            "let __crat_borrowed_S = S.as_mut().unwrap();",
            "let mut left: i32 = __crat_borrowed_S.buflen;",
            "__crat_borrowed_S.t[0usize] =",
            "let mut words: *mut u32 = (__crat_borrowed_S.t).as_mut_ptr();",
            "return left + __crat_borrowed_S.t[0usize] as i32;",
        ],
        &[
            "pub unsafe extern \"C\" fn update(mut S: &mut State)",
            "let __crat_borrowed_S = unsafe",
            "let mut left: i32 = (*S).buflen;",
            "(*S).t[0usize]",
            "((*S).t).as_mut_ptr()",
        ],
    );
}

#[test]
fn test_reassigned_non_null_param_stays_optional() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo(mut p: *const libc::c_int) -> libc::c_int {
    let x = *p;
    p = std::ptr::null();
    if p.is_null() {
        return x;
    }
    return *p;
}
"#,
        &["mut p: Option<&i32>", "p = None", "p.is_none()"],
        &["fn foo(mut p: &i32)"],
    );
}

#[test]
fn test_rewriter_output_unchanged_when_ownership_analysis_fails() {
    let code = r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut p: *mut libc::c_int = &mut x;
    *p = 10 as libc::c_int;
    let mut q: *mut libc::c_int = p;
    return *q;
}
"#;
    let baseline = rewrite_with_config(code, &Config::default());
    let fallback = rewrite_with_config(
        code,
        &Config {
            force_ownership_analysis_failure: true,
            ..Config::default()
        },
    );

    assert_eq!(fallback, baseline);
    ::utils::compilation::run_compiler_on_str(&fallback.0, ::utils::type_check).expect(&fallback.0);
}

#[test]
fn test_rewriter_rewrites_malloc_scalar_to_opt_box() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut i32;
}

pub unsafe fn foo() -> *mut i32 {
    let mut p: *mut i32 = malloc(std::mem::size_of::<i32>());
    *p = 7;
    return p;
}
"#,
        &[
            "-> Box<i32>",
            "let mut p: Box<i32>",
            "Some(Box::new(<i32 as Default>::default()))",
            "return (Some(p)).unwrap();",
        ],
        &["Box::<i32>::new(", "Box::into_raw(", "Box::leak("],
    );
}

#[test]
fn test_rewriter_rewrites_owned_scalar_struct_field_to_opt_box() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut i32;
}

#[repr(C)]
pub struct Holder {
    pub data: *mut i32,
}

pub unsafe fn stash(owner: *mut Holder) {
    let data: *mut i32 = malloc(std::mem::size_of::<i32>());
    *data = 7;
    (*owner).data = data;
}
"#,
        &[
            "pub data: Option<Box<i32>>",
            "Box::from_raw((data) as *mut i32)",
        ],
        &["pub data: *mut i32", "(*owner).data = data;", "unsafe {"],
    );
}

#[test]
fn test_rewriter_drops_selected_owned_scalar_struct_field_free() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut i32;
    fn free(ptr: *mut core::ffi::c_void);
}

#[repr(C)]
pub struct Holder {
    pub data: *mut i32,
}

pub unsafe fn stash(owner: *mut Holder) {
    let data: *mut i32 = malloc(std::mem::size_of::<i32>());
    (*owner).data = data;
}

pub unsafe fn release(owner: *mut Holder) {
    free((*owner).data as *mut core::ffi::c_void);
}
"#,
        &["pub data: Option<Box<i32>>", "drop(((*owner).data).take())"],
        &["free((*owner).data as *mut core::ffi::c_void);"],
    );
}

#[test]
fn test_rewriter_drops_nested_owned_scalar_struct_field_free() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut i32;
    fn free(ptr: *mut core::ffi::c_void);
}

#[repr(C)]
pub struct Holder {
    pub data: *mut i32,
}

#[repr(C)]
pub struct Outer {
    pub inner: Holder,
}

pub unsafe fn stash(owner: *mut Outer) {
    (*owner).inner.data = malloc(std::mem::size_of::<i32>());
}

pub unsafe fn release(owner: *mut Outer) {
    free((*owner).inner.data as *mut core::ffi::c_void);
}
"#,
        &[
            "pub data: Option<Box<i32>>",
            "drop(((*owner).inner.data).take())",
        ],
        &["drop(((*owner).data).take())"],
    );
}

#[test]
fn test_rewriter_marks_local_owned_scalar_struct_field_free_mutable() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut i32;
    fn free(ptr: *mut core::ffi::c_void);
}

#[repr(C)]
pub struct Holder {
    pub data: *mut i32,
}

pub unsafe fn stash(owner: *mut Holder) {
    (*owner).data = malloc(std::mem::size_of::<i32>());
}

pub unsafe fn release_local() {
    let h = Holder { data: malloc(std::mem::size_of::<i32>()) };
    free(h.data as *mut core::ffi::c_void);
}
"#,
        &["let mut h = Holder", "drop((h.data).take())"],
        &[
            "let h = crate::Holder",
            "free(h.data as *mut core::ffi::c_void);",
        ],
    );
}

#[test]
fn test_rewriter_keeps_unsupported_owned_scalar_struct_field_raw() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut i32;
}

#[repr(C)]
pub struct Holder {
    pub data: *mut i32,
}

pub unsafe fn stash(owner: *mut Holder) {
    (*owner).data = malloc(2 * std::mem::size_of::<i32>());
}
"#,
        &[
            "pub data: *mut i32",
            "malloc(2 * std::mem::size_of::<i32>())",
        ],
        &["pub data: Option<&", "pub data: Option<Box<i32>>"],
    );
}

#[test]
fn test_rewriter_removes_generated_copy_clone_for_owned_scalar_struct_field() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut i32;
}

#[derive(Copy, Clone)]
#[repr(C)]
pub struct Holder {
    pub data: *mut i32,
}

pub unsafe fn stash(owner: *mut Holder) {
    (*owner).data = malloc(std::mem::size_of::<i32>());
}
"#,
        &["pub data: Option<Box<i32>>"],
        &["impl Copy for", "impl Clone for"],
    );
}

#[test]
fn test_rewriter_visits_impl_for_owned_scalar_struct_field() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut i32;
}

#[repr(C)]
pub struct Holder {
    pub data: *mut i32,
}

pub unsafe fn stash(owner: *mut Holder) {
    let data: *mut i32 = malloc(std::mem::size_of::<i32>());
    (*owner).data = data;
}

impl Holder {
    pub unsafe fn init(&mut self) {
        self.data = malloc(std::mem::size_of::<i32>());
    }
}
"#,
        &[
            "pub data: Option<Box<i32>>",
            "Box::from_raw((data) as *mut i32)",
            "self.data = Some(Box::new(<i32 as Default>::default()));",
        ],
        &["pub data: *mut i32", "self.data = malloc"],
    );
}

#[test]
fn test_rewriter_rewrites_malloc_casted_sizeof_local_struct_to_opt_box() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
}

#[repr(C)]
pub struct State {
    pub value: i32,
}

pub unsafe fn make_state() -> *mut State {
    let mut state: *mut State = malloc(::core::mem::size_of::<State>() as usize) as *mut State;
    (*state).value = 7;
    state
}
"#,
        &[
            "pub unsafe fn make_state() -> Box<crate::State>",
            "let mut state: Box<crate::State>",
            "Some(Box::new(crate::State {",
        ],
        &[
            "malloc(::core::mem::size_of::<State>() as usize)",
            "Box::into_raw(",
            "Box::leak(",
        ],
    );
}

#[test]
fn test_rewriter_rewrites_calloc_casted_sizeof_local_struct_to_opt_box() {
    run_test(
        r#"
extern "C" {
    fn calloc(count: usize, size: usize) -> *mut core::ffi::c_void;
}

#[repr(C)]
pub struct State {
    pub value: i32,
}

pub unsafe fn make_state() -> *mut State {
    let mut state: *mut State =
        calloc(1 as usize, ::core::mem::size_of::<State>() as usize) as *mut State;
    (*state).value = 7;
    state
}
"#,
        &[
            "pub unsafe fn make_state() -> Box<crate::State>",
            "let mut state: Box<crate::State>",
            "Some(Box::new(crate::State {",
        ],
        &[
            "calloc(1 as usize, ::core::mem::size_of::<State>() as usize)",
            "Box::into_raw(",
            "Box::leak(",
        ],
    );
}

#[test]
fn test_rewriter_materializes_struct_box_with_raw_pointer_default() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
}

#[repr(C)]
pub struct StructDefaultProbe {
    pub next: *mut i32,
    pub value: i32,
}

pub unsafe fn alloc_struct() -> *mut StructDefaultProbe {
    let mut state: *mut StructDefaultProbe =
        malloc(std::mem::size_of::<crate::StructDefaultProbe>()) as *mut crate::StructDefaultProbe;
    (*state).value = 7;
    state
}
"#,
        &[
            "pub unsafe fn alloc_struct() -> Box<crate::StructDefaultProbe>",
            "let mut state: Box<crate::StructDefaultProbe>",
            "Some(Box::new(crate::StructDefaultProbe {",
            "next: std::ptr::null_mut::<i32>()",
            "value: <i32 as Default>::default()",
        ],
        &[
            "malloc(std::mem::size_of::<crate::StructDefaultProbe>())",
            "Box::into_raw(",
        ],
    );
}

#[test]
fn test_rewriter_materializes_struct_box_with_large_array_defaults() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
}

#[repr(C)]
pub struct StructArrayDefaultProbe {
    pub name: [i8; 64],
    pub nodes: [*mut i32; 100],
}

pub unsafe fn alloc_struct() -> *mut StructArrayDefaultProbe {
    let mut state: *mut StructArrayDefaultProbe =
        malloc(std::mem::size_of::<crate::StructArrayDefaultProbe>()) as *mut crate::StructArrayDefaultProbe;
    (*state).name[0] = 1;
    state
}
"#,
        &[
            "pub unsafe fn alloc_struct() -> Box<crate::StructArrayDefaultProbe>",
            "name: std::array::from_fn",
            "nodes: std::array::from_fn",
            "std::ptr::null_mut::<i32>()",
        ],
        &[
            "malloc(std::mem::size_of::<crate::StructArrayDefaultProbe>())",
            "Box::into_raw(",
        ],
    );
}

#[test]
fn test_rewriter_materializes_struct_box_with_union_default() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
}

#[repr(C)]
pub union TypeConfusion {
    pub int_val: i32,
    pub float_val: f32,
}

#[repr(C)]
pub struct UnionHolderProbe {
    pub data: TypeConfusion,
    pub value: i32,
}

pub unsafe fn alloc_struct() -> *mut UnionHolderProbe {
    let mut state: *mut UnionHolderProbe =
        malloc(std::mem::size_of::<crate::UnionHolderProbe>()) as *mut crate::UnionHolderProbe;
    (*state).value = 7;
    state
}
"#,
        &[
            "pub unsafe fn alloc_struct() -> Box<crate::UnionHolderProbe>",
            "MaybeUninit::<crate::TypeConfusion>::zeroed().assume_init()",
            "value: <i32 as Default>::default()",
        ],
        &[
            "malloc(std::mem::size_of::<crate::UnionHolderProbe>())",
            "Box::into_raw(",
        ],
    );
}

#[test]
fn test_rewriter_rewrites_calloc_array_to_opt_boxed_slice() {
    run_test(
        r#"
extern "C" {
    fn calloc(count: usize, size: usize) -> *mut i32;
}

pub unsafe fn foo() -> *mut i32 {
    let mut p: *mut i32 = calloc(4, std::mem::size_of::<i32>());
    *p.offset(1) = 7;
    p
}
"#,
        &[
            "pub unsafe fn foo() -> Box<[i32]>",
            "let mut p: Box<[i32]>",
            "collect::<Vec<i32>>().into_boxed_slice()",
            "(&mut ((&mut (p)[..])[(1) as usize..]))[0] = 7;",
        ],
        &[
            "Box::leak(",
            "Box::into_raw(",
            "calloc(4, std::mem::size_of::<i32>())",
        ],
    );
}

#[test]
fn test_rewriter_materializes_calloc_array_as_direct_boxed_slice_value() {
    run_test(
        r#"
extern "C" {
    fn calloc(count: usize, size: usize) -> *mut i32;
    fn free(ptr: *mut core::ffi::c_void);
}

pub unsafe fn alloc_arr() {
    let mut data: *mut i32 = calloc(4, std::mem::size_of::<i32>());
    *data.offset(1) = 7;
    free(data as *mut core::ffi::c_void);
}
"#,
        &[
            "pub unsafe fn alloc_arr()",
            "let mut data: Box<[i32]>",
            "collect::<Vec<i32>>().into_boxed_slice()",
            "drop(data);",
        ],
        &[
            "calloc(4, std::mem::size_of::<i32>())",
            "free(data as *mut core::ffi::c_void);",
            "Box::leak(",
            "Box::into_raw(",
        ],
    );
}

#[test]
fn test_rewriter_keeps_calloc_array_binding_as_boxed_slice_without_raw_downgrade() {
    run_test(
        r#"
extern "C" {
    fn calloc(count: usize, size: usize) -> *mut i32;
}

pub unsafe fn alloc_arr() -> *mut i32 {
    let mut data: *mut i32 = calloc(4, std::mem::size_of::<i32>());
    *data.offset(1) = 7;
    data
}
"#,
        &[
            "pub unsafe fn alloc_arr() -> Box<[i32]>",
            "let mut data: Box<[i32]>",
            "collect::<Vec<i32>>().into_boxed_slice()",
            "(&mut ((&mut (data)[..])[(1) as usize..]))[0] = 7;",
        ],
        &[
            "let mut data: *mut i32",
            "calloc(4, std::mem::size_of::<i32>())",
            "Box::leak(",
            "Box::into_raw(",
        ],
    );
}

#[test]
fn test_rewriter_rewrites_byte_calloc_size_to_opt_boxed_slice_len() {
    run_test(
        r#"
extern "C" {
    fn calloc(count: usize, size: usize) -> *mut core::ffi::c_void;
}

pub unsafe fn make_buf(len: usize) -> *mut core::ffi::c_char {
    let p: *mut core::ffi::c_char = calloc(1, len) as *mut core::ffi::c_char;
    *p.offset(len.wrapping_sub(1) as isize) = 0;
    p
}
"#,
        &[
            "pub unsafe fn make_buf(len: usize) -> Box<[i8]>",
            ".wrapping_mul((len) as usize)",
            "std::mem::size_of::<i8>())",
        ],
        &["Box::leak(", "Box::into_raw(", "calloc(1, len)"],
    );
}

#[test]
fn test_rewriter_rewrites_malloc_array_to_opt_boxed_slice() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut i32;
}

pub unsafe fn foo() -> *mut i32 {
    let mut p: *mut i32 = malloc(4 * std::mem::size_of::<i32>());
    *p.offset(1) = 7;
    p
}
"#,
        &[
            "pub unsafe fn foo() -> Box<[i32]>",
            "let mut p: Box<[i32]>",
            "collect::<Vec<i32>>().into_boxed_slice()",
            "(&mut ((&mut (p)[..])[(1) as usize..]))[0] = 7;",
        ],
        &[
            "Box::leak(",
            "Box::into_raw(",
            "malloc(4 * std::mem::size_of::<i32>())",
        ],
    );
}

#[test]
fn test_rewriter_casts_wide_malloc_byte_count_before_size_division() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: u64) -> *mut core::ffi::c_void;
}

pub unsafe fn make_buf(len: u64) -> *mut i8 {
    let p: *mut i8 = malloc(len) as *mut i8;
    *p.offset(1) = 7;
    p
}
"#,
        &["(len) as usize", "std::mem::size_of::<i8>()"],
        &["(len) / std::mem::size_of::<i8>()"],
    );
}

#[test]
fn test_rewriter_keeps_explicit_fn_pointer_return_signature_raw() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut i32;
}

pub unsafe fn alloc_one() -> *mut i32 {
    let mut p: *mut i32 = malloc(std::mem::size_of::<i32>());
    *p = 5;
    return p;
}

pub unsafe fn call_it(f: unsafe fn() -> *mut i32) -> *mut i32 {
    return f();
}

pub unsafe fn foo() -> i32 {
    let p = call_it(alloc_one as unsafe fn() -> *mut i32);
    return *p;
}
"#,
        &[
            "pub unsafe fn alloc_one() -> *mut i32",
            "let mut p: Box<i32>",
            "Box::into_raw(p) as *mut i32",
        ],
        &[],
    );
}

#[test]
fn test_rewriter_converts_opt_box_call_result_into_opt_ref_param() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut i32;
}

pub unsafe fn alloc_one() -> *mut i32 {
    let mut p: *mut i32 = malloc(std::mem::size_of::<i32>());
    *p = 5;
    return p;
}

pub unsafe fn take_raw(p: *mut i32) -> i32 {
    return *p;
}

pub unsafe fn foo() -> i32 {
    return take_raw(alloc_one());
}
"#,
        &["-> Box<i32>", ".as_ref()", "take_raw"],
        &[],
    );
}

#[test]
fn test_rewriter_converts_opt_boxed_slice_call_result_into_slice_param() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut i32;
}

pub unsafe fn alloc_many() -> *mut i32 {
    let mut p: *mut i32 = malloc(4 * std::mem::size_of::<i32>());
    *p.offset(1) = 5;
    p
}

pub unsafe fn take_raw(p: *mut i32) -> i32 {
    return *p.offset(1);
}

pub unsafe fn foo() -> i32 {
    return take_raw(alloc_many());
}
"#,
        &[
            "pub unsafe fn alloc_many() -> Box<[i32]>",
            "pub unsafe fn take_raw(p: &[i32])",
            "return take_raw(&(alloc_many())[..]);",
        ],
        &["std::slice::from_raw_parts(", "Box::leak("],
    );
}

#[test]
fn test_rewriter_rewrites_local_call_boundary_for_opt_box() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut i32;
}

pub unsafe fn id(mut p: *mut i32) -> *mut i32 {
    return p;
}

pub unsafe fn foo() -> *mut i32 {
    let mut p: *mut i32 = malloc(std::mem::size_of::<i32>());
    *p = 7;
    let q: *mut i32 = id(p);
    return q;
}
"#,
        &[
            "pub unsafe fn id(mut p: Option<Box<i32>>) -> Option<Box<i32>>",
            "pub unsafe fn foo() -> Option<Box<i32>>",
            "let mut q: Option<Box<i32>> = id(Some(p));",
        ],
        &[],
    );
}

#[test]
fn test_rewriter_keeps_fn_pointer_scalar_return_raw_while_local_is_box() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut i32;
}

pub unsafe fn keep_raw() -> *mut i32 {
    let mut p: *mut i32 = malloc(std::mem::size_of::<i32>());
    *p = 1;
    return p;
}

pub unsafe fn foo() {
    let fp: unsafe fn() -> *mut i32 = keep_raw;
    let _ = fp();
}
"#,
        &[
            "pub unsafe fn keep_raw() -> *mut i32",
            "let mut p: Box<i32>",
            "Box::into_raw(p) as *mut i32",
            "let fp: unsafe fn() -> *mut i32 = keep_raw;",
        ],
        &[],
    );
}

#[test]
fn test_rewriter_keeps_fn_pointer_array_return_raw_while_local_is_boxed_slice() {
    run_test(
        r#"
extern "C" {
    fn calloc(count: usize, size: usize) -> *mut i32;
}

pub unsafe fn keep_raw_arr() -> *mut i32 {
    let mut p: *mut i32 = calloc(4, std::mem::size_of::<i32>());
    *p.offset(1) = 7;
    p
}

pub unsafe fn foo() {
    let fp: unsafe fn() -> *mut i32 = keep_raw_arr;
    let _ = fp();
}
"#,
        &[
            "pub unsafe fn keep_raw_arr() -> *mut i32",
            "let mut p: Box<[i32]>",
            "Box::leak(p).as_mut_ptr()",
            "let fp: unsafe fn() -> *mut i32 = keep_raw_arr;",
        ],
        &["-> Option<Box<[i32]>>", "Box::into_raw("],
    );
}

#[test]
fn test_rewriter_rewrites_local_call_result_from_opt_box() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut i32;
}

pub unsafe fn alloc_one() -> *mut i32 {
    let mut p: *mut i32 = malloc(std::mem::size_of::<i32>());
    *p = 5;
    return p;
}

pub unsafe fn caller() -> *mut i32 {
    let mut q: *mut i32 = alloc_one();
    *q = 9;
    return q;
}
"#,
        &[
            "fn alloc_one() -> Box<i32>",
            "fn caller() -> Box<i32>",
            "let mut q: Box<i32> = (Some(alloc_one())).unwrap();",
        ],
        &[],
    );
}

#[test]
fn test_rewriter_moves_opt_box_locals_with_take() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut i32;
}

pub unsafe fn move_owner() -> *mut i32 {
    let mut p: *mut i32 = malloc(std::mem::size_of::<i32>());
    *p = 7;
    let q: *mut i32 = p;
    return q;
}
"#,
        &["let mut q: Box<i32> = (Some(p)).unwrap();"],
        &[],
    );
}

#[test]
fn test_rewriter_keeps_composite_realloc_struct_raw_across_return_and_call_result() {
    run_test(
        r#"
extern "C" {
    fn realloc(ptr: *mut core::ffi::c_void, size: usize) -> *mut core::ffi::c_void;
}

#[repr(C)]
pub struct Header {
    tag: i32,
}

pub unsafe fn make_header() -> *mut Header {
    let mut h: *mut Header = std::ptr::null_mut();
    h = realloc(
        std::ptr::null_mut(),
        std::mem::size_of::<Header>() + 16usize,
    ) as *mut Header;
    (*h).tag = 1;
    h
}

pub unsafe fn use_header() -> i32 {
    let mut h: *mut Header = make_header();
    let mut alias: *mut Header = std::ptr::null_mut();
    alias = h;
    return (*alias).tag;
}
"#,
        &[
            "pub unsafe fn make_header() -> *mut crate::Header",
            "let mut h: *mut crate::Header = make_header();",
            "let mut alias: *mut crate::Header = std::ptr::null_mut();",
            "alias = h;",
            "let mut h: *mut crate::Header = std::ptr::null_mut();",
        ],
        &["Option<Box<Header>>"],
    );
}

#[test]
fn test_rewriter_promotes_non_conflicting_local_struct_params() {
    run_test(
        r#"
#[repr(C)]
pub struct State {
    value: i32,
}

pub unsafe fn touch_state(s: *mut State) {
    (*s).value += 1;
}

pub unsafe fn caller(s: *mut State) {
    touch_state(s);
}
        "#,
        &["pub unsafe fn touch_state(mut s: &mut crate::State)"],
        &["pub unsafe fn touch_state(mut s: *mut crate::State)"],
    );
}

#[test]
fn test_rewriter_hoists_local_struct_call_scalar_read() {
    run_test(
        ARG_HOIST_FIXTURE,
        &[
            "pub unsafe fn tree_print_helper(mut tree: &mut crate::Tree, root_id: i32)",
            "let __crat_arg_1 = tree.root_id;",
        ],
        &["*mut crate::Tree"],
    );
}

const ARG_HOIST_FIXTURE: &str = r#"
#[repr(C)]
pub struct Tree {
    root_id: i32,
}

pub unsafe fn tree_print_helper(tree: *mut Tree, root_id: i32) {
    (*tree).root_id = root_id;
}

pub unsafe fn caller(tree: *mut Tree) {
    tree_print_helper(tree, (*tree).root_id);
}
"#;

#[test]
fn test_rewriter_hoists_local_struct_value_call_scalar_read() {
    run_test(
        r#"
#[repr(C)]
pub struct State {
    flags: u64,
    n: i32,
}

pub unsafe fn get_size(state: *mut State, global: i32) -> i32 {
    (*state).n += global;
    (*state).n
}

pub unsafe fn caller() -> i32 {
    let mut state: State = State { flags: 1, n: 0 };
    get_size(&mut state, (1 as u64 & state.flags) as i32)
}
"#,
        &[
            "pub unsafe fn get_size(mut state: &mut crate::State, global: i32)",
            "let __crat_arg_1 = (1 as u64 & state.flags) as i32;",
        ],
        &["*mut crate::State"],
    );
}

#[test]
fn test_rewriter_arg_hoist_disabled_downgrades_local_struct_call_scalar_read() {
    run_test_with_config(
        ARG_HOIST_FIXTURE,
        &disabled(&["arg-hoist"]),
        &["pub unsafe fn tree_print_helper(mut tree: *mut crate::Tree, root_id: i32)"],
        &["pub unsafe fn tree_print_helper(mut tree: &mut crate::Tree", "__crat_arg_"],
    );
}

/// The read precedes the mutable argument: no hoist is needed, so `arg-hoist` does not apply.
const ARG_READ_FIRST_FIXTURE: &str = r#"
#[repr(C)]
pub struct Tree {
    root_id: i32,
}

pub unsafe fn set_root(root_id: i32, tree: *mut Tree) {
    (*tree).root_id = root_id;
}

pub unsafe fn caller(tree: *mut Tree) {
    set_root((*tree).root_id, tree);
}
"#;

/// Without `arg-hoist`, `set_root` keeps `tree` raw (`offset`), so the call needs no hoist.
const ARG_RAW_CALLEE_FIXTURE: &str = r#"
#[repr(C)]
pub struct Tree {
    root_id: i32,
}

pub unsafe fn set_root(tree: *mut Tree, root_id: i32) {
    (*tree.offset(0)).root_id = root_id;
}

pub unsafe fn caller(tree: *mut Tree) {
    set_root(tree, (*tree).root_id);
}
"#;

#[test]
fn test_rewriter_downgrades_local_struct_call_read_without_hoist() {
    for config in [Config::default(), disabled(&["arg-hoist"])] {
        run_test_with_config(
            ARG_READ_FIRST_FIXTURE,
            &config,
            &["pub unsafe fn set_root(root_id: i32, mut tree: *mut crate::Tree)"],
            &["__crat_arg_"],
        );
    }
    // With `arg-hoist` on, `set_root`'s `tree` is a slice and the call is hoisted instead.
    run_test_with_config(
        ARG_RAW_CALLEE_FIXTURE,
        &disabled(&["arg-hoist"]),
        &[
            "pub unsafe fn set_root(mut tree: *mut crate::Tree, root_id: i32)",
            "pub unsafe fn caller(mut tree: *mut crate::Tree)",
        ],
        &["__crat_arg_"],
    );
}

fn arg_hoist_targets_for(code: &str, config: &Config) -> Vec<DeclKey> {
    ::utils::compilation::run_compiler_on_str(code, |tcx| replace_local_borrows(config, tcx).2)
        .unwrap()
}

#[test]
fn test_arg_hoist_targets_name_relaxed_bindings() {
    assert_eq!(
        arg_hoist_targets_for(ARG_HOIST_FIXTURE, &Config::default()),
        vec![
            key("param", "caller", "tree", "0"),
            key("param", "tree_print_helper", "tree", "0"),
        ]
    );
    assert!(arg_hoist_targets_for(ARG_HOIST_FIXTURE, &disabled(&["arg-hoist"])).is_empty());
    assert!(arg_hoist_targets_for(ARG_READ_FIRST_FIXTURE, &Config::default()).is_empty());
}

#[test]
fn test_rewriter_hoists_opt_local_struct_call_scalar_read() {
    run_test(
        r#"
#[repr(C)]
pub struct Tree {
    root_id: i32,
    count: i32,
}

pub unsafe fn tree_print_helper(tree: *mut Tree, root_id: i32) {
    if tree.is_null() { return; }
    (*tree).root_id = root_id;
}

pub unsafe fn caller(tree: *mut Tree) {
    if !tree.is_null() { (*tree).count = 1; }
    tree_print_helper(tree, (*tree).root_id & 7);
}
        "#,
        &[
            "pub unsafe fn tree_print_helper(mut tree: Option<&mut crate::Tree>",
            "pub unsafe fn caller(mut tree: Option<&mut crate::Tree>)",
            "let __crat_arg_1 = (*(tree).as_deref().unwrap()).root_id & 7;",
            "tree_print_helper((tree).as_deref_mut(), __crat_arg_1)",
        ],
        &[],
    );
}

#[test]
fn test_rewriter_hoists_local_struct_call_scalar_read_with_opt_ref_borrow() {
    run_test(
        r#"
#[repr(C)]
pub struct Tree {
    root_id: i32,
    count: i32,
}

pub unsafe fn tree_print_helper(tree: *mut Tree, root_id: i32) {
    (*tree).root_id = root_id;
}

pub unsafe fn caller(tree: *mut Tree) {
    if !tree.is_null() { (*tree).count = 1; }
    tree_print_helper(tree, (*tree).root_id & 7);
}
        "#,
        &[
            "pub unsafe fn tree_print_helper(mut tree: &mut crate::Tree, root_id: i32)",
            "pub unsafe fn caller(mut tree: Option<&mut crate::Tree>)",
        ],
        &[],
    );
}

#[test]
fn test_rewriter_hoists_local_struct_call_conditional_read() {
    run_test(
        r#"
#[repr(C)]
pub struct Buf {
    depth: usize,
    format: i32,
}

pub unsafe fn ensure(p: *mut Buf, needed: usize) -> usize {
    (*p).depth = needed;
    needed
}

pub unsafe fn caller(p: *mut Buf) -> usize {
    ensure(p, if (*p).format != 0 { ((*p).depth).wrapping_add(1) } else { 2 })
}
        "#,
        &[
            "pub unsafe fn ensure(mut p: &mut crate::Buf",
            "let __crat_arg_1 =",
        ],
        &["*mut crate::Buf"],
    );
}

#[test]
fn test_rewriter_keeps_local_struct_call_side_effect_arg_raw() {
    run_test(
        r#"
#[repr(C)]
pub struct Tree {
    root_id: i32,
}

pub unsafe fn bump(tree: *mut Tree) -> i32 {
    (*tree).root_id += 1;
    (*tree).root_id
}

pub unsafe fn tree_print_helper(tree: *mut Tree, root_id: i32, n: i32) {
    (*tree).root_id = root_id + n;
}

pub unsafe fn caller(tree: *mut Tree, other: *mut Tree) {
    tree_print_helper(tree, (*tree).root_id, bump(other));
}
        "#,
        &["pub unsafe fn tree_print_helper(mut tree: *mut crate::Tree"],
        &["__crat_arg_"],
    );
}

#[test]
fn test_rewriter_downgrades_local_struct_call_conflict_with_field_borrow() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut State;
}

#[repr(C)]
pub struct State {
    value: i32,
    buf: [i32; 4],
}

pub unsafe fn touch_state(s: *mut State, buf: *mut i32) -> i32 {
    *buf = (*s).value;
    return (*s).value;
}

pub unsafe fn caller() -> i32 {
    let mut s: *mut State = malloc(std::mem::size_of::<State>());
    (*s).value = 3;
    return touch_state(s, ((*s).buf).as_mut_ptr());
        }
	"#,
        &["pub unsafe fn touch_state(mut s: *mut crate::State, mut buf: &mut i32)"],
        &["pub unsafe fn touch_state(mut s: &crate::State"],
    );
}

#[test]
fn test_rewriter_downgrades_repeated_local_struct_field_call_with_leading_scalar_read() {
    run_test(
        r#"
#[repr(C)]
pub struct State {
    flags: i32,
    fp: *mut i32,
}

pub unsafe fn get_data(flags: i32, fp: *mut i32) -> i32 {
    if !fp.is_null() {
        *fp = flags;
    }
    flags
}

pub unsafe fn caller(state: *mut State) -> i32 {
    get_data((*state).flags, (*state).fp)
}
        "#,
        &["pub unsafe fn caller(mut state: *mut crate::State) -> i32"],
        &["__crat_arg_"],
    );
}

#[test]
fn test_rewriter_allows_disjoint_mutable_local_struct_field_call_args() {
    run_test(
        r#"
#[repr(C)]
pub struct State {
    a: [i32; 4],
    b: [i32; 4],
    c: [i32; 4],
}

pub unsafe fn fill(a: *mut i32, b: *mut i32, c: *mut i32) {
    *a = 1;
    *b = 2;
    *c = 3;
}

pub unsafe fn caller(s: *mut State) {
    fill((*s).a.as_mut_ptr(), (*s).b.as_mut_ptr(), (*s).c.as_mut_ptr());
}
        "#,
        &[
            "pub unsafe fn fill(mut a: &mut i32, mut b: &mut i32, mut c: &mut i32)",
            "pub unsafe fn caller(mut s: &mut crate::State)",
        ],
        &["pub unsafe fn caller(mut s: *mut crate::State)"],
    );
}

#[test]
fn test_rewriter_allows_disjoint_mutable_slice_and_shared_ref_local_struct_field_call_args() {
    run_test(
        r#"
#[repr(C)]
pub struct Inner {
    k: [u8; 4],
}

#[repr(C)]
pub struct Ctx {
    s: [u8; 8],
    inner: Inner,
}

pub unsafe fn absorb(s: *mut u8, m: *const u8, n: usize, inner: *const Inner) {
    let mut i: usize = 0;
    while i < n {
        *s.offset(i as isize) ^= *m.offset(i as isize) ^ (*inner).k[0];
        i += 1;
    }
}

pub unsafe fn tr_absorb(ctx: *mut Ctx, x: u8) {
    let le: [u8; 1] = [x];
    absorb((*ctx).s.as_mut_ptr(), le.as_ptr(), 1, &mut (*ctx).inner);
}

pub unsafe fn tr_opt(ctx: *mut Ctx, x: u8) {
    if ctx.is_null() {
        return;
    }
    let le: [u8; 1] = [x];
    absorb((*ctx).s.as_mut_ptr(), le.as_ptr(), 1, &mut (*ctx).inner);
}

pub unsafe fn run() {
    let mut c: Ctx = Ctx { s: [0; 8], inner: Inner { k: [0; 4] } };
    tr_absorb(&mut c, 3);
    tr_opt(&mut c, 4);
    tr_opt(0 as *mut Ctx, 4);
}
        "#,
        &[
            "pub unsafe fn tr_absorb(mut ctx: &mut crate::Ctx",
            "pub unsafe fn tr_opt(mut ctx: Option<&mut crate::Ctx>",
        ],
        &[
            "pub unsafe fn tr_absorb(mut ctx: *mut crate::Ctx",
            "pub unsafe fn tr_opt(mut ctx: *mut crate::Ctx",
        ],
    );
}

#[test]
fn test_rewriter_keeps_local_struct_callee_promoted_for_raw_field_pointer_bridge() {
    run_test(
        r#"
#[repr(C)]
pub struct State {
    value: i32,
    buf: [i32; 4],
}

pub unsafe fn touch_state(s: *mut State, buf: *const i32) -> i32 {
    (*s).value += *buf;
    return (*s).value;
}

pub unsafe fn caller(s: *mut State) -> i32 {
    touch_state(s, (*s).buf.as_ptr())
}
        "#,
        &[
            "pub unsafe fn touch_state(mut s: &mut crate::State, buf: &i32) -> i32",
            "pub unsafe fn caller(mut s: *mut crate::State) -> i32",
        ],
        &["pub unsafe fn touch_state(mut s: *mut crate::State"],
    );
}

#[test]
fn test_rewriter_keeps_shared_local_struct_array_field_as_mut_ptr_views_safe() {
    run_test(
        r#"
#[repr(C)]
pub struct s {
    pub buffer: [core::ffi::c_int; 3],
}

#[no_mangle]
pub unsafe extern "C" fn foo(mut p: *mut core::ffi::c_int) -> core::ffi::c_int {
    return *p.offset(0 as core::ffi::c_int as isize)
        + *p.offset(1 as core::ffi::c_int as isize);
}

#[no_mangle]
pub unsafe extern "C" fn qux(mut p: *mut core::ffi::c_int) -> core::ffi::c_int {
    *p.offset(0 as core::ffi::c_int as isize) = 1 as core::ffi::c_int;
    *p.offset(1 as core::ffi::c_int as isize) = 1 as core::ffi::c_int;
    return 1 as core::ffi::c_int;
}

#[no_mangle]
pub unsafe extern "C" fn bar(mut sp: *mut s) -> core::ffi::c_int {
    let mut x: core::ffi::c_int = 0 as core::ffi::c_int;
    x += foo(((*sp).buffer).as_mut_ptr());
    x += qux(((*sp).buffer).as_mut_ptr());
    return x;
}

#[no_mangle]
pub unsafe extern "C" fn baz(mut sp: *mut s) -> core::ffi::c_int {
    let mut x: core::ffi::c_int = 0 as core::ffi::c_int;
    let mut q: *mut core::ffi::c_int = ((*sp).buffer).as_mut_ptr();
    x += *q.offset(0 as core::ffi::c_int as isize)
        + *q.offset(1 as core::ffi::c_int as isize);
    let mut r: *mut core::ffi::c_int = &mut *((*sp).buffer)
        .as_mut_ptr()
        .offset(1 as core::ffi::c_int as isize) as *mut core::ffi::c_int;
    x += *r.offset(0 as core::ffi::c_int as isize)
        + *r.offset(1 as core::ffi::c_int as isize);
    x += foo(((*sp).buffer).as_mut_ptr());
    x += foo(&mut *((*sp).buffer).as_mut_ptr().offset(1 as core::ffi::c_int as isize));
    x += foo(((*sp).buffer).as_mut_ptr().offset(1 as core::ffi::c_int as isize));
    return x;
}
        "#,
        &[
            "pub unsafe extern \"C\" fn bar(mut sp: &mut crate::s)",
            "pub unsafe extern \"C\" fn baz(mut sp: &crate::s)",
            "let mut q: &[i32]",
            "let mut r: &[i32]",
            "foo(&",
        ],
        &[
            "pub unsafe extern \"C\" fn baz(mut sp: *mut crate::s)",
            "std::slice::from_raw_parts",
        ],
    );
}

#[test]
fn test_rewriter_downgrades_long_lived_array_field_alias_with_local_offset_index() {
    run_test(
        r#"
#[repr(C)]
pub struct State {
    bitdepth: u32,
    cur_blocksize: u32,
    subframe_bitdepth: u32,
    residuals: [i32; 5],
}

pub unsafe fn decorrelate(t: *mut State) {
    let residuals_0: *mut i32 = ((*t).residuals).as_mut_ptr();
    let mut i: u32 = 0;
    (*t).subframe_bitdepth = (*t).bitdepth;
    while i < (*t).cur_blocksize && i <= 5 {
        *residuals_0.offset(i as isize) = i as i32;
        i += 1;
    }
}
        "#,
        &[
            "pub unsafe fn decorrelate(mut t: &mut crate::State)",
            "let mut residuals_0: &mut [i32]",
        ],
        &[
            "pub unsafe fn decorrelate(mut t: *mut crate::State)",
            "let mut residuals_0: *mut i32",
        ],
    );
}

#[test]
fn test_rewriter_allows_long_lived_raw_pointer_field_borrow() {
    run_test(
        r#"
#[repr(C)]
pub struct Image {
    w: i32,
    h: i32,
    pix: *mut u8,
}

pub unsafe fn premultiply(img: *mut Image) {
    let data: *mut u8 = (*img).pix;
    let w = (*img).w;
    let h = (*img).h;
    *data.offset((w * h - 1) as isize) = 0;
}
        "#,
        &["pub unsafe fn premultiply(mut img: &mut crate::Image)"],
        &["pub unsafe fn premultiply(mut img: *mut crate::Image)"],
    );
}

#[test]
fn test_rewriter_downgrades_local_struct_reborrow_assignment_conflict() {
    run_test(
        r#"
extern "C" {
    fn free(ptr: *mut core::ffi::c_void);
}

#[repr(C)]
pub struct Node {
    next: *mut Node,
}

pub unsafe fn clear_list(head: *mut Node) {
    let mut x: *mut Node = head;
    let mut y: *mut Node = std::ptr::null_mut();
    while !x.is_null() {
        y = (*x).next;
        free(x as *mut core::ffi::c_void);
        x = y;
    }
}
        "#,
        &[
            "let mut x: *mut crate::Node<'_> =",
            "let mut y: *mut crate::Node<'_> = std::ptr::null_mut();",
        ],
        &["Option<&crate::Node>"],
    );
}

#[test]
fn test_rewriter_keeps_local_struct_field_mut_ptr_offset_root_shared() {
    run_test(
        r#"
#[repr(C)]
pub struct ResultItem {
    value: i32,
}

impl Copy for ResultItem {}

impl Clone for ResultItem {
    fn clone(&self) -> Self {
        *self
    }
}

#[repr(C)]
pub struct ResultArray {
    count: i32,
    data: [ResultItem; 4],
}

pub unsafe fn compare(arr: *mut ResultArray, idx: i32) -> i32 {
    let ptr: *mut ResultItem = (*arr).data.as_mut_ptr().offset(idx as isize);
    return (*ptr).value;
}
        "#,
        &[
            "pub unsafe fn compare(arr: &crate::ResultArray",
            "let ptr: Option<&crate::ResultItem>",
        ],
        &[
            "pub unsafe fn compare(mut arr: *mut crate::ResultArray",
            "let ptr: *mut crate::ResultItem",
            "std::slice::from_raw_parts",
        ],
    );
}

#[test]
fn test_rewriter_allows_local_struct_field_mut_ptr_on_mut_root() {
    run_test(
        r#"
#[repr(C)]
pub struct State {
    pos: usize,
    buffer: [u8; 8],
}

pub unsafe fn write_byte(d: *mut u8, value: u8) {
    *d = value;
}

pub unsafe fn add_sample(m: *mut State, value: u8) {
    write_byte((*m).buffer.as_mut_ptr().offset((*m).pos as isize), value);
    (*m).pos += 1;
}
        "#,
        &["pub unsafe fn add_sample(mut m: &mut crate::State"],
        &["pub unsafe fn add_sample(mut m: *mut crate::State"],
    );
}

#[test]
fn test_rewriter_rewrites_array_field_mut_ptr_alias_offset_to_slice_suffix() {
    run_test(
        r#"
#[repr(C)]
pub struct State {
    pos: usize,
    buffer: [u8; 8],
}

pub unsafe fn write_byte(d: *mut u8, value: u8) {
    *d = value;
    *d.offset(1) = value;
}

pub unsafe fn add_sample(m: *mut State, value: u8) {
    let p: *mut u8 = (*m).buffer.as_mut_ptr();
    write_byte(p.offset((*m).pos as isize), value);
    (*m).pos += 1;
}
        "#,
        &[
            "let mut p: &mut [u8]",
            "write_byte(&mut ((p)[(m.pos as isize) as usize..]), value)",
        ],
        &[
            "let p: *mut u8",
            ".buffer.as_mut_ptr()",
            "p.offset((*m).pos as isize)",
        ],
    );
}

#[test]
fn test_rewriter_keeps_array_field_mut_ptr_alias_raw_when_root_reuses_same_field() {
    run_test(
        r#"
#[repr(C)]
pub struct State {
    pos: usize,
    buffer: [u8; 8],
}

pub unsafe fn write_byte(d: *mut u8, value: u8) {
    *d = value;
    *d.offset(1) = value;
}

pub unsafe fn add_sample(m: *mut State, value: u8) {
    let p: *mut u8 = (*m).buffer.as_mut_ptr();
    (*m).buffer[0] = value;
    write_byte(p.offset((*m).pos as isize), value);
}
        "#,
        &["let mut p: *mut u8"],
        &["let mut p: &mut [u8]"],
    );
}

#[test]
fn test_rewriter_downgrades_static_local_struct_array_projection() {
    run_test(
        r#"
#[repr(C)]
pub struct Node {
    id: i32,
}

impl Copy for Node {}

impl Clone for Node {
    fn clone(&self) -> Self {
        *self
    }
}

static mut NODE_STORAGE: [Node; 4] = [Node { id: 0 }; 4];

pub unsafe fn last_node(count: i32) -> i32 {
    let mut end_ptr: *mut Node = NODE_STORAGE.as_mut_ptr().offset(count as isize);
    let mut iter: *mut Node = end_ptr;
    if iter > NODE_STORAGE.as_mut_ptr() {
        iter = iter.offset(-1);
    }
    return (*iter).id;
}
        "#,
        &["let mut end_ptr: *mut crate::Node"],
        &[
            "let mut end_ptr: crate::slice_cursor::SliceCursor",
            "let mut end_ptr: &mut crate::Node",
        ],
    );
}

#[test]
fn test_rewriter_downgrades_foreign_mutable_local_struct_call_arg() {
    run_test(
        r#"
#[repr(C)]
pub struct Match {
    start: i32,
    end: i32,
}

extern "C" {
    fn fill_match(matches: *mut Match) -> i32;
}

pub unsafe fn wrapper(matches: *mut Match) -> i32 {
    return fill_match(matches);
}

pub unsafe fn caller(matches: *mut Match) -> i32 {
    return wrapper(matches);
}
        "#,
        &[
            "pub unsafe fn wrapper(mut matches: *mut crate::Match) -> i32",
            "fill_match(matches)",
        ],
        &["pub unsafe fn wrapper(matches: Option<&crate::Match>"],
    );
}

#[test]
fn test_rewriter_rewrites_add_on_slice_like_receivers() {
    run_test(
        r#"
extern "C" {
    fn realloc(ptr: *mut core::ffi::c_void, size: usize) -> *mut i32;
}

pub unsafe fn fill() -> *mut i32 {
    let mut p: *mut i32 = realloc(std::ptr::null_mut(), 4 * std::mem::size_of::<i32>());
    *p.add(1usize) = 5;
    p
}
"#,
        &[
            "pub unsafe fn fill() -> Option<Box<[i32]>>",
            "Option<Box<[i32]>>",
            ".as_mut_ptr().add(1usize)",
        ],
        &["Box::leak(", "Box::into_raw("],
    );
}

#[test]
fn test_rewriter_rewrites_realloc_null_char_ptr_to_boxed_slice() {
    run_test(
        r#"
extern "C" {
    fn realloc(ptr: *mut core::ffi::c_void, size: usize) -> *mut core::ffi::c_char;
}

pub unsafe fn dup_like(len: usize) -> *mut core::ffi::c_char {
    let p: *mut core::ffi::c_char = realloc(std::ptr::null_mut(), len);
    p
}
"#,
        &[
            "pub unsafe fn dup_like(len: usize) -> Option<Box<[i8]>>",
            "Option<Box<[i8]>>",
            "collect::<Vec<i8>>().into_boxed_slice()",
        ],
        &[
            "Box::leak(",
            "Box::into_raw(",
            "realloc(std::ptr::null_mut(), len)",
        ],
    );
}

#[test]
fn test_rewriter_keeps_foreign_strdup_tail_raw() {
    run_test(
        r#"
extern "C" {
    fn strdup(s: *const core::ffi::c_char) -> *mut core::ffi::c_char;
}

pub unsafe fn dup_tail(s: *const core::ffi::c_char) -> *mut core::ffi::c_char {
    return strdup(s);
}
"#,
        &["-> *mut i8", "return strdup((s).as_ptr());"],
        &["Option<Box", "Option<Box<["],
    );
}

#[test]
fn test_rewriter_promotes_struct_field_pointer_tail_param() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
}

#[repr(C)]
pub struct Map {
    entries: *mut i32,
}

pub unsafe fn create_map() -> *mut Map {
    let map: *mut Map = malloc(std::mem::size_of::<Map>()) as *mut Map;
    (*map).entries = std::ptr::null_mut();
    return map;
}

pub unsafe fn get_entries(map: *mut Map) -> *mut i32 {
    return (*map).entries;
}
"#,
        &[
            "pub unsafe fn create_map<'a>() -> Box<crate::Map<'a>>",
            "Box::new(crate::Map { entries: None })",
            "pub unsafe fn get_entries<'a>(map: &crate::Map<'a>) -> *const i32",
        ],
        &[
            "Option<Box<i32>>",
            "Option<Box<[i32]>>",
            "Box<crate::Map>",
            "&crate::Map)",
            "entries: std::ptr::null_mut",
        ],
    );
}

#[test]
fn test_rewriter_promotes_struct_field_through_borrowed_struct_return() {
    run_test(
        r#"
#[repr(C)]
pub struct Holder {
    pub p: *const i32,
}

pub unsafe fn id_holder(h: *mut Holder) -> *mut Holder {
    h
}

pub unsafe fn touch(mut x: i32) -> i32 {
    let mut h = Holder { p: &raw const x };
    let r = id_holder(&raw mut h);
    *(*r).p
}
"#,
        &[
            "pub struct Holder<'a>",
            "pub p: Option<&'a i32>",
            "pub unsafe fn id_holder<'a>(h: &'a mut crate::Holder<'a>)",
            "-> &'a mut crate::Holder<'a>",
            "Holder { p: Some(&x) }",
        ],
        &["pub p: *const i32", "*(*r).p"],
    );
}

#[test]
fn test_rewriter_promotes_generic_struct_field_synthetic_default_path() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
}

#[repr(C)]
pub struct Holder<T> {
    pub p: *mut T,
}

pub unsafe fn create<T>() -> *mut Holder<T> {
    let holder: *mut Holder<T> = malloc(std::mem::size_of::<Holder<T>>()) as *mut Holder<T>;
    (*holder).p = std::ptr::null_mut();
    return holder;
}
"#,
        &[
            "pub struct Holder<'a, T>",
            "pub p: Option<&'a mut T>",
            "pub unsafe fn create<'a, T>() -> Box<crate::Holder<'a, T>>",
            "Box::new(crate::Holder { p: None })",
        ],
        &[
            "crate::Holder<T> {",
            "Box<crate::Holder<T>>",
            "p: std::ptr::null_mut",
        ],
    );
}

#[test]
fn test_rewriter_promotes_mutable_struct_field_to_option_ref() {
    run_test(
        r#"
#[repr(C)]
pub struct Holder {
    pub p: *mut i32,
}

pub unsafe fn touch(mut x: i32) -> i32 {
    let mut h = Holder { p: &raw mut x };
    *h.p = 7;
    h.p = core::ptr::null_mut();
    if h.p.is_null() {
        return x;
    }
    *h.p
}
"#,
        &[
            "pub struct Holder<'a>",
            "pub p: Option<&'a mut i32>",
            "Holder { p: Some(&mut x) }",
            "h.p = None;",
            "h.p.is_none()",
        ],
        &["pub p: *mut i32", "*h.p"],
    );
}

#[test]
fn test_rewriter_promotes_mutable_struct_field_assigned_from_raw_pointer() {
    run_test(
        r#"
#[repr(C)]
pub struct Holder {
    pub p: *mut i32,
}

pub unsafe fn touch(mut x: i32, mut buf: [i32; 1]) -> i32 {
    let mut h = Holder { p: &raw mut x };
    *h.p = 7;
    h.p = buf.as_mut_ptr();
    if !h.p.is_null() {
        *h.p = 9;
    }
    x
}
"#,
        &[
            "pub struct Holder<'a>",
            "pub p: Option<&'a mut i32>",
            "Holder { p: Some(&mut x) }",
            "h.p = (buf.as_mut_ptr()).as_mut();",
        ],
        &[
            "pub p: *mut i32",
            "h.p = buf.as_mut_ptr();",
            "unsafe { (buf.as_mut_ptr()).as_mut()",
        ],
    );
}

#[test]
fn test_rewriter_promotes_mutable_struct_field_zero_initializer_to_none() {
    run_test(
        r#"
#[repr(C)]
pub struct Holder {
    pub p: *mut i32,
}

pub unsafe fn touch(mut buf: [i32; 1]) -> i32 {
    let mut h = Holder { p: 0 as *mut i32 };
    h.p = buf.as_mut_ptr();
    if !h.p.is_null() {
        *h.p = 9;
    }
    buf[0]
}
"#,
        &[
            "pub struct Holder<'a>",
            "pub p: Option<&'a mut i32>",
            "Holder { p: None }",
            "h.p = (buf.as_mut_ptr()).as_mut();",
        ],
        &["(0).as_mut()", "0 as *mut i32"],
    );
}

#[test]
fn test_rewriter_casts_raw_rhs_assigned_to_promoted_field() {
    run_test(
        r#"
#[repr(C)]
pub struct Holder {
    pub p: *mut i8,
}

pub unsafe fn touch(out: *mut core::ffi::c_void) -> i8 {
    let mut h = Holder { p: std::ptr::null_mut() };
    let _addr = out as usize;
    h.p = out as *mut i8;
    if !h.p.is_null() {
        *h.p = 9;
    }
    0
}
"#,
        &[
            "pub struct Holder<'a>",
            "pub p: Option<&'a mut i8>",
            "h.p = (out as *mut i8).as_mut();",
        ],
        &[
            "h.p = out as *mut i8;",
            "unsafe { (out as *mut i8).as_mut()",
        ],
    );
}

#[test]
fn test_rewriter_promotes_field_with_offset_deref_receiver() {
    run_test(
        r#"
#[repr(C)]
pub struct Holder {
    pub p: *mut i32,
}

pub unsafe fn touch(mut buf: [i32; 2]) -> i32 {
    let mut h = Holder { p: buf.as_mut_ptr() };
    *h.p.offset(1) = 9;
    buf[1]
}
"#,
        &[
            "pub struct Holder<'a>",
            "pub p: &'a mut [i32]",
            "as usize..",
        ],
        &[
            "pub p: Option<&'a mut i32>",
            "pub p: *mut i32",
            "*h.p.offset(1) = 9;",
        ],
    );
}

#[test]
fn test_rewriter_field_base_match_is_paren_insensitive() {
    // the field-base access is written with a redundant paren (`(h).p`), which a
    // pretty-printed string match rejects (`(h).p` != `h.p`); structural matching
    // resolves it and still promotes the field.
    run_test(
        r#"
#[repr(C)]
pub struct Holder {
    pub p: *mut i32,
}

pub unsafe fn touch(mut buf: [i32; 2]) -> i32 {
    let mut h = Holder { p: buf.as_mut_ptr() };
    *(h).p.offset(1) = 9;
    buf[1]
}
"#,
        &["pub p: &'a mut [i32]", "as usize.."],
        &[
            "pub p: Option<&'a mut i32>",
            "pub p: *mut i32",
            ".offset(1)",
        ],
    );
}

#[test]
fn test_rewriter_field_base_distinct_fields_do_not_cross_match() {
    // two pointer fields each form their own base; matching one must never match
    // the other (the `Field` step name differs), so both promote to their own
    // slice independently with no cross-contamination.
    run_test(
        r#"
#[repr(C)]
pub struct Holder {
    pub p: *mut i32,
    pub q: *mut i32,
}

pub unsafe fn touch(mut a: [i32; 2], mut b: [i32; 2]) -> i32 {
    let mut h = Holder { p: a.as_mut_ptr(), q: b.as_mut_ptr() };
    *h.p.offset(1) = 9;
    *h.q.offset(1) = 7;
    a[1] + b[1]
}
"#,
        &["pub p: &'a mut [i32]", "pub q: &'b mut [i32]"],
        &["pub p: *mut i32", "pub q: *mut i32", ".offset(1)"],
    );
}

#[test]
fn test_rewriter_promotes_array_like_struct_field_to_slice() {
    run_test(
        r#"
#[repr(C)]
pub struct Holder {
    pub p: *mut i32,
}

pub unsafe fn touch(mut buf: [i32; 2]) -> i32 {
    let h = Holder { p: buf.as_mut_ptr() };
    *h.p.offset(1) = 9;
    buf[1]
}
"#,
        &["pub p: &'a mut [i32]", "as usize.."],
        &[
            "pub p: Option<&'a mut i32>",
            "pub p: *mut i32",
            "*h.p.offset",
        ],
    );
}

#[test]
fn test_rewriter_promotes_negative_offset_struct_field_to_slice_cursor() {
    run_test(
        r#"
#[repr(C)]
pub struct Holder {
    pub p: *const i32,
}

pub unsafe fn touch(buf: [i32; 4]) -> i32 {
    let h = Holder { p: buf.as_ptr().offset(3) };
    *h.p.offset(-1)
}
"#,
        &[
            "pub p: crate::slice_cursor::SliceCursor<'a, i32>",
            "crate::slice_cursor::SliceCursor::",
            "(h.p)[",
            "-1",
        ],
        &[
            "pub p: Option<&'a i32>",
            "pub p: *const i32",
            "*h.p.offset",
            ".offset_by((-1) as isize)",
        ],
    );
}

#[test]
fn test_rewriter_reads_mutable_cursor_field_through_shared_struct_ref() {
    run_test(
        r#"
#[repr(C)]
pub struct State {
    pub words: *mut u32,
    pub word_index: i32,
}

pub unsafe fn load_word(s: *const State) -> u32 {
    *(*s).words.offset((*s).word_index as isize)
}
"#,
        &[
            "pub words: crate::slice_cursor::SliceCursorMut<'a, u32>",
            "(s.words)[",
            "s.word_index",
        ],
        &[
            "SliceCursor::new((s.words).as_slice())",
            "(s.words).as_slice()",
            "let mut _c = ((*s).words);",
            "*(*s).words.offset",
        ],
    );
}

#[test]
fn test_rewriter_promotes_borrowed_struct_field_offset_deref_to_slice_index() {
    run_test(
        r#"
#[repr(C)]
pub struct State {
    pub words: *const u32,
    pub word_index: i32,
}

pub unsafe fn load_word(s: *const State) -> u32 {
    return *(*s).words.offset((*s).word_index as isize);
}
"#,
        &[
            "pub struct State<'a>",
            "pub words: crate::slice_cursor::SliceCursor<'a, u32>",
            "(s.words)[",
            "s.word_index",
        ],
        &[
            "pub words: Option<&'a u32>",
            "*(*s).words.offset",
            ".offset_by((s.word_index",
        ],
    );
}

#[test]
fn test_rewriter_promotes_field_copied_to_safe_local_alias() {
    run_test(
        r#"
use ::libc;

#[repr(C)]
pub struct Buffer {
    pub content: *const libc::c_uchar,
    pub offset: usize,
}

pub unsafe extern "C" fn first(buffer: *const Buffer) -> libc::c_int {
    let input = (*buffer).content.offset((*buffer).offset as isize);
    *input as libc::c_int
}
"#,
        &[
            "pub struct Buffer<'a>",
            "pub content: &'a [libc::c_uchar]",
            "[(buffer.offset as isize) as usize..]).first()",
        ],
        &[
            "pub content: *const u8",
            "let input = (*buffer).content.offset",
            "*input as",
        ],
    );
}

#[test]
fn test_rewriter_promotes_cursor_field_copied_to_local_offset_alias_with_disjoint_root_update() {
    run_test(
        r#"
#[repr(C)]
pub struct Bs {
    pub buf: *const u8,
    pub pos: i32,
    pub limit: i32,
}

pub unsafe fn get_bits(bs: *mut Bs, n: i32) -> u32 {
    let mut p: *const u8 = ((*bs).buf).offset(((*bs).pos >> 3) as isize);
    (*bs).pos += n;
    if (*bs).pos > (*bs).limit {
        return 0;
    }
    let fresh = *p;
    p = p.offset(1);
    fresh as u32
}
"#,
        &[
            "pub struct Bs<'a>",
            "pub buf: crate::slice_cursor::SliceCursor<'a, u8>",
            "let mut p: crate::slice_cursor::SliceCursor<'_, u8>",
            "p.seek((1) as isize)",
        ],
        &[
            "pub buf: *const u8",
            "std::slice::from_raw_parts(((bs.buf).offset",
            "*p.offset",
        ],
    );
}

const CURSOR_FIELD_OFFSET_ALIAS: &str = r#"
#[repr(C)]
pub struct Bs {
    pub buf: *const u8,
    pub pos: i32,
    pub limit: i32,
}

pub unsafe fn read_two(bs: *const Bs) -> u32 {
    let mut p: *const u8 = ((*bs).buf).offset(((*bs).pos >> 3) as isize);
    if (*bs).pos > (*bs).limit {
        return 0;
    }
    let first = *p as u32;
    p = p.offset(1);
    first + (*p as u32)
}
"#;

#[test]
fn test_rewriter_promotes_cursor_field_copied_to_local_offset_alias_without_root_mutation() {
    run_test(
        CURSOR_FIELD_OFFSET_ALIAS,
        &[
            "pub struct Bs<'a>",
            "pub buf: crate::slice_cursor::SliceCursor<'a, u8>",
            "let mut p: crate::slice_cursor::SliceCursor<'_, u8>",
            "p.seek((1) as isize)",
        ],
        &[
            "pub buf: *const u8",
            "std::slice::from_raw_parts(((bs.buf).offset",
            "*p as u32",
        ],
    );
}

#[test]
fn test_late_cursor_resolution_preserves_cursor_field_offset_alias() {
    let (rewritten, _) = rewrite_with_config(CURSOR_FIELD_OFFSET_ALIAS, &Config::default());
    ::utils::compilation::run_compiler_on_str(&rewritten, ::utils::type_check).expect(&rewritten);
    assert!(
        rewritten.contains("pub buf: crate::slice_cursor::SliceCursor<"),
        "{rewritten}"
    );
    let read_two = rewritten
        .split_once("fn read_two")
        .unwrap()
        .1
        .split_once("pub mod slice_cursor")
        .unwrap()
        .0;
    let initializer = read_two
        .split_once("let mut p:")
        .unwrap()
        .1
        .split_once(';')
        .unwrap()
        .0;
    assert!(
        initializer.contains("crate::slice_cursor::SliceCursor<"),
        "{rewritten}"
    );
    assert!(initializer.contains("bs.buf"), "{rewritten}");
    assert!(initializer.contains(".offset_by("), "{rewritten}");
    assert!(read_two.contains("p.seek("), "{rewritten}");
    assert!(!read_two.contains("from_raw_parts"), "{rewritten}");
    assert!(!read_two.contains(".as_ptr()"), "{rewritten}");
}

#[test]
fn test_rewriter_rewrites_casted_promoted_field_offset_return() {
    run_test(
        r#"
#[repr(C)]
pub struct State {
    pub words: *const u32,
    pub word_index: i32,
    pub count: i32,
}

pub unsafe fn cp_ptr(s: *const State) -> *const i8 {
    return (((*s).words.offset((*s).word_index as isize)) as *const i8)
        .offset(-(((*s).count / 8) as isize));
}
"#,
        &[
            "pub struct State<'a>",
            "pub words: crate::slice_cursor::SliceCursor<'a, u32>",
            "crate::slice_cursor::SliceCursor::from_raw_parts",
            ".offset_by((-((s.count / 8) as isize))",
        ],
        &[
            "pub words: Option<&'a u32>",
            "std::ptr::null::<i8>(), |_x| _x",
        ],
    );
}

#[test]
fn test_rewriter_rewrites_casted_mutable_cursor_field_from_shared_struct_ref() {
    run_test(
        r#"
#[repr(C)]
pub struct State {
    pub words: *mut u32,
    pub word_index: i32,
    pub count: i32,
}

pub unsafe fn cp_ptr(s: *const State) -> *const i8 {
    return (((*s).words.offset((*s).word_index as isize)) as *mut i8)
        .offset(-(((*s).count / 8) as isize)) as *const i8;
}
"#,
        &[
            "pub words: crate::slice_cursor::SliceCursorMut<'a, u32>",
            ".as_slice()",
            ".offset_by((-((s.count / 8) as",
        ],
        &["}).as_mut_ptr()", "*(*s).words.offset"],
    );
}

#[test]
fn test_rewriter_cursor_numeric_cast_uses_bytemuck_not_raw_parts() {
    run_test(
        r#"
#[repr(C)]
pub struct Pair {
    pub a: i32,
    pub b: i32,
}

pub unsafe fn container_from_b(i: *const i32) -> *const Pair {
    ((i as *const i8).offset(-(4 as isize))) as *const Pair
}
"#,
        &[
            "pub unsafe fn container_from_b(i: crate::slice_cursor::SliceCursor<'_, i32>)",
            "bytemuck::cast_slice::<_,",
            "i8>((i).as_slice())",
            ".offset_by((-(4 as isize))",
        ],
        &["crate::slice_cursor::SliceCursor::from_raw_parts((i).as_ptr()"],
    );
}

#[test]
fn test_rewriter_promotes_field_passed_to_unknown_raw_call() {
    run_test(
        r#"
extern "C" {
    fn foreign(p: *mut i32);
}

#[repr(C)]
pub struct Holder {
    pub p: *mut i32,
}

pub unsafe fn touch() -> i32 {
    let mut x = 0;
    let mut h = Holder { p: &raw mut x };
    foreign(h.p);
    *h.p = 7;
    x
}
"#,
        &[
            "pub struct Holder<'a>",
            "pub p: Option<&'a mut i32>",
            "foreign((h.p).as_deref_mut().map_or",
        ],
        &["pub p: *mut i32"],
    );
}

#[test]
fn test_rewriter_promotes_field_passed_to_local_raw_call() {
    run_test(
        r#"
pub unsafe fn local_raw(p: *mut i32) {
    extern "C" {
        fn foreign(p: *mut i32);
    }
    foreign(p);
}

#[repr(C)]
pub struct Holder {
    pub p: *mut i32,
}

pub unsafe fn touch() -> i32 {
    let mut x = 0;
    let mut h = Holder { p: &raw mut x };
    local_raw(h.p);
    *h.p = 7;
    x
}
"#,
        &[
            "pub struct Holder<'a>",
            "pub p: Option<&'a mut i32>",
            "local_raw((h.p).as_deref_mut())",
        ],
        &["pub p: *mut i32"],
    );
}

#[test]
fn test_rewriter_promotes_field_passed_to_local_slice_call() {
    run_test(
        r#"
pub unsafe fn read_second(p: *const i8) -> i32 {
    *p.offset(1) as i32
}

#[repr(C)]
pub struct Holder {
    pub p: *const i8,
}

pub unsafe fn touch(buf: [i8; 2]) -> i32 {
    let h = Holder { p: buf.as_ptr() };
    read_second(h.p)
}
"#,
        &[
            "pub struct Holder<'a>",
            "pub unsafe fn read_second(p: &[i8])",
            "pub p: &'a [i8]",
            "read_second(h.p)",
        ],
        &["pub p: Option<&'a i8>", "pub p: *const i8"],
    );
}

#[test]
fn test_rewriter_stores_slice_param_into_promoted_field_via_raw_bridge() {
    run_test(
        r#"
#[repr(C)]
pub struct Program {
    pub code: *const i32,
    pub n: usize,
}

pub unsafe fn prog_init(p: *mut Program, code: *const i32, n: usize, out: *mut i32) {
    (*p).code = code;
    *out = *code.offset(0);
    (*p).n = n;
}

pub unsafe fn prog_fetch(p: *mut Program, out: *mut i32) {
    *out = *(*p).code.offset(0);
}
"#,
        &[
            "pub struct Program<'a>",
            "pub code: &'a [i32]",
            "code: &'a [i32]",
            "p.code = (code);",
        ],
        &[
            "pub code: Option<&'a i32>",
            "(*p).code = (code).as_ptr().as_ref();",
        ],
    );
}

#[test]
fn test_rewriter_removes_unneeded_generated_copy_for_mutable_struct_field() {
    run_test(
        r#"
#![feature(derive_clone_copy)]

#[repr(C)]
pub struct Holder {
    pub p: *mut i32,
    pub tag: i32,
}

#[automatically_derived]
impl ::core::marker::Copy for Holder {}

#[automatically_derived]
impl ::core::clone::Clone for Holder {
    #[inline]
    fn clone(&self) -> Holder {
        let _: ::core::clone::AssertParamIsClone<*mut i32>;
        let _: ::core::clone::AssertParamIsClone<i32>;
        *self
    }
}

pub unsafe fn touch(mut x: i32) -> i32 {
    let mut h = Holder { p: &raw mut x, tag: 3 };
    *h.p = 7;
    h.p = core::ptr::null_mut();
    h.tag
}
"#,
        &[
            "pub struct Holder<'a>",
            "pub p: Option<&'a mut i32>",
            "Holder { p: Some(&mut x), tag: 3 }",
            "h.p = None;",
        ],
        &[
            "pub p: *mut i32",
            "impl ::core::marker::Copy for Holder",
            "impl ::core::clone::Clone for Holder",
            "*h.p = 7",
        ],
    );
}

#[test]
fn test_rewriter_reborrows_mutable_promoted_field_for_shared_pointer_assignment() {
    run_test(
        r#"
#![feature(derive_clone_copy)]

#[repr(C)]
pub struct Node {
    pub value: i32,
    pub next: *mut Node,
}

#[automatically_derived]
impl ::core::marker::Copy for Node {}

#[automatically_derived]
impl ::core::clone::Clone for Node {
    #[inline]
    fn clone(&self) -> Node {
        let _: ::core::clone::AssertParamIsClone<i32>;
        let _: ::core::clone::AssertParamIsClone<*mut Node>;
        *self
    }
}

pub unsafe fn last_value(mut head: *mut Node) -> i32 {
    if head.is_null() {
        return 0;
    }
    while !(*head).next.is_null() {
        head = (*head).next;
    }
    (*head).value
}
"#,
        &[
            "pub struct Node<'a>",
            "pub next: Option<&'a mut Node<'a>>",
            "head = ((*head.unwrap()).next).as_deref();",
        ],
        &[
            "impl ::core::marker::Copy for Node",
            "impl ::core::clone::Clone for Node",
            "head = unsafe { ((*(head).as_deref().unwrap()).next).as_ref() };",
        ],
    );
}

#[test]
fn test_rewriter_promotes_noop_cast_of_recursive_field_alias() {
    run_test(
        r#"
#[repr(C)]
pub struct Node {
    pub value: i32,
    pub next: *mut Node,
}


pub unsafe fn second_value(current: *const Node) -> i32 {
    if current.is_null() {
        return 0;
    }
    let next: *const Node = (*current).next as *const Node;
    if next.is_null() {
        return (*current).value;
    }
    (*next).value
}
"#,
        &[
            "pub struct Node<'a>",
            "pub next: Option<&'a mut Node<'a>>",
            "((*current.unwrap()).next).as_deref()",
        ],
        &["pub next: *mut Node", "as_ref()"],
    );
}

#[test]
fn test_rewriter_preserves_generated_copy_when_struct_is_reused_after_raw_storage_move() {
    run_test(
        r#"
#![feature(derive_clone_copy)]

#[repr(C)]
pub struct Holder {
    pub p: *mut i32,
    pub tag: i32,
}

#[automatically_derived]
impl ::core::marker::Copy for Holder {}

#[automatically_derived]
impl ::core::clone::Clone for Holder {
    #[inline]
    fn clone(&self) -> Holder {
        let _: ::core::clone::AssertParamIsClone<*mut i32>;
        let _: ::core::clone::AssertParamIsClone<i32>;
        *self
    }
}

pub unsafe fn touch(mut x: i32, slot: *mut Holder) -> i32 {
    let h = Holder { p: &raw mut x, tag: 3 };
    *slot = h;
    *h.p = 7;
    h.tag
}
"#,
        &[
            "pub struct Holder {",
            "pub p: *mut i32",
            "impl ::core::marker::Copy for Holder",
            "impl ::core::clone::Clone for Holder",
            "*slot = h;",
            "*h.p = 7",
        ],
        &["pub p: Option<&'a mut i32>", "Holder<'a>"],
    );
}

#[test]
fn test_rewriter_preserves_generated_copy_when_copy_container_depends_on_struct() {
    run_test(
        r#"
#![feature(derive_clone_copy)]

#[repr(C)]
pub struct Inner {
    pub p: *mut i32,
}

#[automatically_derived]
impl ::core::marker::Copy for Inner {}

#[automatically_derived]
impl ::core::clone::Clone for Inner {
    #[inline]
    fn clone(&self) -> Inner {
        let _: ::core::clone::AssertParamIsClone<*mut i32>;
        *self
    }
}

#[repr(C)]
pub struct Outer {
    pub inner: Inner,
}

#[automatically_derived]
impl ::core::marker::Copy for Outer {}

#[automatically_derived]
impl ::core::clone::Clone for Outer {
    #[inline]
    fn clone(&self) -> Outer {
        let _: ::core::clone::AssertParamIsClone<Inner>;
        *self
    }
}

pub unsafe fn touch(mut x: i32) -> i32 {
    let inner = Inner { p: &raw mut x };
    *inner.p = 7;
    0
}
"#,
        &[
            "pub struct Inner {",
            "pub p: *mut i32",
            "impl ::core::marker::Copy for Inner",
            "impl ::core::marker::Copy for Outer",
        ],
        &["pub p: Option<&'a mut i32>", "Inner<'a>"],
    );
}

#[test]
fn test_rewriter_demotes_promoted_field_struct_return_type() {
    run_test(
        r#"
#[repr(C)]
pub struct Holder {
    pub p: *const i32,
}

pub unsafe fn make(x: *const i32) -> Holder {
    Holder { p: x }
}
"#,
        &["pub struct Holder {", "pub p: *const i32", "-> Holder"],
        &["Holder<'_", "Option<&'a i32>"],
    );
}

#[test]
fn test_rewriter_keeps_tuple_struct_field_raw() {
    run_test(
        r#"
#[repr(C)]
pub struct Holder(pub *mut i32);

pub unsafe fn touch(mut x: i32) -> i32 {
    let h = Holder(&raw mut x);
    *h.0 = 7;
    x
}
"#,
        &[
            "pub struct Holder(pub *mut i32)",
            "Holder(&raw mut (x))",
            "*h.0 = 7",
        ],
        &["Holder<'_", "Option<&'a mut i32>"],
    );
}

#[test]
fn test_rewriter_keeps_direct_freed_returned_pointer_raw() {
    run_test(
        r#"
extern "C" {
    fn free(ptr: *mut core::ffi::c_void);
}

pub unsafe fn id(p: *mut i32) -> *mut i32 {
    p
}

pub unsafe fn caller(mut x: i32) {
    free(id(&raw mut x) as *mut core::ffi::c_void);
}
"#,
        &[
            "pub unsafe fn id(mut p: *mut i32) -> *mut i32",
            "free(id(&raw mut (x)) as *mut core::ffi::c_void)",
        ],
        &["pub unsafe fn id<'a>", "-> &'a mut i32"],
    );
}

#[test]
fn test_rewriter_updates_impl_headers_for_promoted_struct_lifetimes() {
    run_test(
        r#"
#[repr(C)]
pub struct Holder {
    pub p: *const i32,
}

impl Copy for Holder {}

impl Clone for Holder {
    fn clone(&self) -> Self {
        *self
    }
}

pub unsafe fn touch(mut x: i32) -> i32 {
    let h = Holder { p: &raw const x };
    let _ = *h.p;
    x
}
"#,
        &[
            "pub struct Holder<'a>",
            "impl<'a> Copy for Holder<'a>",
            "impl<'a> Clone for Holder<'a>",
            "pub p: Option<&'a i32>",
        ],
        &["impl Copy for Holder {", "impl Clone for Holder {"],
    );
}

#[test]
fn test_rewriter_rewrites_promoted_field_access_inside_impl_methods() {
    run_test(
        r#"
#[repr(C)]
pub struct Holder {
    pub p: *const i32,
}

impl Holder {
    pub unsafe fn read(&self) -> i32 {
        if self.p.is_null() {
            return 0;
        }
        *self.p
    }
}

pub unsafe fn touch(mut x: i32) -> i32 {
    let h = Holder { p: &raw const x };
    let _ = *h.p;
    h.read()
}
"#,
        &[
            "pub struct Holder<'a>",
            "impl<'a> Holder<'a>",
            "self.p.is_none()",
            "*(self.p.unwrap())",
        ],
        &["impl Holder {", "self.p.is_null()", "*self.p"],
    );
}

#[test]
fn test_rewriter_demotes_promoted_field_nested_in_generic_return_type() {
    run_test(
        r#"
#[repr(C)]
pub struct Holder {
    pub p: *mut i32,
}

pub unsafe fn touch(mut x: i32) -> i32 {
    let mut h = Holder { p: &raw mut x };
    *h.p = 7;
    x
}

pub unsafe fn maybe_holder() -> Option<Holder> {
    None
}
"#,
        &[
            "pub struct Holder {",
            "pub p: *mut i32",
            "pub unsafe fn maybe_holder() -> Option<Holder>",
        ],
        &["Holder<'_", "Option<&'a mut i32>"],
    );
}

#[test]
fn test_rewriter_demotes_promoted_field_raw_pointer_return_type() {
    run_test(
        r#"
#[repr(C)]
pub struct Holder {
    pub p: *mut i32,
}

extern "C" {
    fn make_holder() -> *mut Holder;
}

pub unsafe fn touch() {
    let h = make_holder();
    if !(*h).p.is_null() {
        *(*h).p = 7;
    }
}
"#,
        &["pub struct Holder {", "pub p: *mut i32", "-> *mut Holder"],
        &["Holder<'_", "Option<&'a mut i32>"],
    );
}

#[test]
fn test_rewriter_promotes_c_string_field_from_offset_struct_array_call() {
    run_test(
        r#"
#![feature(derive_clone_copy)]

#[derive(Copy, Clone)]
#[repr(C)]
pub struct Record {
    pub name: *const i8,
}

pub unsafe fn consume_c_string(s: *const i8) -> i32 {
    if s.is_null() {
        return 0;
    }
    *s.offset(1) as i32
}

pub unsafe fn force_field_promotion(mut x: i8) -> i32 {
    let r = Record { name: &raw const x };
    *r.name as i32
}

pub unsafe fn show(fields: *mut Record, i: isize) -> i32 {
    consume_c_string((*fields.offset(i)).name)
}
"#,
        &[
            "pub struct Record<'a>",
            "pub name: &'a [i8]",
            "pub unsafe fn consume_c_string(s: &[i8])",
            "consume_c_string(((fields)[(i) as isize]).name)",
        ],
        &["pub name: Option<&'a i8>", "pub name: *const i8"],
    );
}

#[test]
fn test_rewriter_promotes_c_string_field_from_impl_method_call() {
    run_test(
        r#"
#![feature(derive_clone_copy)]

#[derive(Copy, Clone)]
#[repr(C)]
pub struct Record {
    pub name: *const i8,
}

pub unsafe fn consume_c_string(s: *const i8) -> i32 {
    if s.is_null() {
        return 0;
    }
    *s.offset(1) as i32
}

impl Record {
    pub unsafe fn show(fields: *mut Record, i: isize) -> i32 {
        consume_c_string((*fields.offset(i)).name)
    }
}

pub unsafe fn force_field_promotion(mut x: i8) -> i32 {
    let r = Record { name: &raw const x };
    *r.name as i32
}
"#,
        &[
            "pub struct Record<'a>",
            "impl<'a> Record<'a>",
            "pub name: Option<&'a i8>",
            "consume_c_string(&(std::slice::from_raw_parts",
        ],
        &["pub name: *const i8"],
    );
}

#[test]
fn test_rewriter_keeps_direct_raw_field_call_result_raw() {
    run_test(
        r#"
#[repr(C)]
pub struct Holder {
    pub p: *mut i32,
}

pub unsafe fn id(p: *mut i32) -> *mut i32 {
    p
}

pub unsafe fn make(mut x: i32) -> Holder {
    Holder { p: id(&raw mut x) }
}
"#,
        &[
            "pub struct Holder {",
            "pub p: *mut i32",
            "pub unsafe fn id<'a>(p: &'a mut i32) -> *mut i32",
            "Holder { p: id((Some(&mut x)).unwrap()) }",
        ],
        &["Holder<'_", "-> &'a mut i32", "Option<&'a mut i32>"],
    );
}

#[test]
fn test_rewriter_borrows_repeated_optional_mut_arg_without_move() {
    run_test(
        r#"
pub unsafe fn write(p: *mut i32) {
    *p = 1;
}

pub unsafe fn caller(p: *mut i32) {
    if !p.is_null() {
        write(p);
        write(p);
    }
}
"#,
        &[
            "pub unsafe fn caller(mut p: Option<&mut i32>)",
            "let p_borrowed = p.as_deref_mut().unwrap();",
            "write(p_borrowed)",
        ],
        &["write((p).unwrap())"],
    );
}

#[test]
fn test_rewriter_reborrows_repeated_optional_mut_arg_for_optional_callee() {
    run_test(
        r#"
pub unsafe fn maybe_write(p: *mut i32) {
    if !p.is_null() {
        *p = 1;
    }
}

pub unsafe fn caller(p: *mut i32) {
    if !p.is_null() {
        maybe_write(p);
        maybe_write(p);
    }
}
"#,
        &[
            "pub unsafe fn maybe_write(mut p: Option<&mut i32>)",
            "pub unsafe fn caller(mut p: Option<&mut i32>)",
            "maybe_write((p).as_deref_mut())",
        ],
        &["maybe_write(p);"],
    );
}

#[test]
fn test_rewriter_rewrites_noop_cast_local_binding_to_ref() {
    run_test(
        r#"
#[repr(C)]
pub struct Info {
    pub x: i32,
}

pub unsafe fn touch(info: *mut Info) {
    let q: *mut Info = info as *mut Info;
    (*q).x = 1;
}
"#,
        &[
            "pub unsafe fn touch(mut info: &mut crate::Info)",
            "let mut q: &mut crate::Info = (Some(&mut *(info))).unwrap();",
        ],
        &["let mut q: *mut crate::Info"],
    );
}

#[test]
fn test_rewriter_rewrites_noop_cast_local_call_arg_to_ref() {
    run_test(
        r#"
#[repr(C)]
pub struct Info {
    pub x: i32,
}

pub unsafe fn init(info: *mut Info) {
    (*info).x = 1;
}

pub unsafe fn touch(info: *mut Info) {
    init(info as *mut Info);
}
"#,
        &[
            "pub unsafe fn init(mut info: &mut crate::Info)",
            "init((Some(&mut *(info))).unwrap());",
        ],
        &["pub unsafe fn init(mut info: *mut crate::Info)"],
    );
}

#[test]
fn test_rewriter_does_not_demote_ref_callee_for_noop_cast_call() {
    run_test(
        r#"
#[repr(C)]
pub struct State {
    pub h: [u32; 8],
    pub flag: i32,
}

pub unsafe fn init(state: *mut State) {
    (*state).h[0] = 1;
    (*state).flag = 0;
}

pub unsafe fn caller(ctx: *mut State) {
    init(ctx as *mut State);
}
"#,
        &[
            "pub unsafe fn init(mut state: &mut crate::State)",
            "init((Some(&mut *(ctx))).unwrap());",
        ],
        &["pub unsafe fn init(mut state: *mut crate::State)"],
    );
}

#[test]
fn test_rewriter_keeps_raw_casted_foreign_call_input_raw() {
    run_test(
        r#"
extern "C" {
    fn strtol(s: *const core::ffi::c_char, endp: *mut *mut core::ffi::c_char, base: core::ffi::c_int) -> core::ffi::c_long;
}

pub unsafe fn parse(str: *const core::ffi::c_char) -> core::ffi::c_long {
    let mut endp: *mut i8 = str as *mut core::ffi::c_char as *mut i8;
    strtol(str, &raw mut endp, 10)
}
"#,
        &[
            "pub unsafe fn parse(str: *const i8)",
            "let mut endp: *mut i8",
            "str as *mut core::ffi::c_char as *mut i8",
            "strtol(str, &raw mut (endp), 10)",
        ],
        &["str: Option<&i8>", "strtol((str)"],
    );
}

#[test]
fn test_rewriter_rewrites_casted_optional_ref_local_binding() {
    run_test(
        r#"
pub unsafe fn read(bytes: *mut u8) -> i32 {
    let int_ptr: *mut core::ffi::c_int = bytes as *mut core::ffi::c_int;
    if int_ptr.is_null() {
        return 0;
    }
    *int_ptr
}
"#,
        &[
            "let int_ptr: Option<&i32>",
            "as *const i32",
            "int_ptr.is_none()",
        ],
        &["bytes as *mut core::ffi::c_int"],
    );
}

#[test]
fn test_rewriter_promotes_generic_struct_field_preserves_type_args() {
    run_test(
        r#"
#[repr(C)]
pub struct Holder<T> {
    pub p: *mut T,
}

pub unsafe fn touch(mut x: i32) -> i32 {
    let mut h: Holder<i32> = Holder { p: &raw mut x };
    *h.p = 7;
    x
}
"#,
        &[
            "pub struct Holder<'a, T>",
            "pub p: Option<&'a mut T>",
            "let mut h: Holder<'_, i32> = Holder { p: Some(&mut x) };",
        ],
        &["Holder<i32>", "pub p: *mut T", "*h.p"],
    );
}

#[test]
fn test_rewriter_promotes_struct_field_after_existing_lifetime_args() {
    run_test(
        r#"
#[repr(C)]
pub struct Holder<'ctx, T> {
    pub ctx: &'ctx T,
    pub p: *mut T,
}

pub unsafe fn touch<'ctx>(ctx: &'ctx i32, mut x: i32) -> i32 {
    let mut h: Holder<'ctx, i32> = Holder { ctx, p: &raw mut x };
    *h.p = 7;
    *h.ctx
}
"#,
        &[
            "pub struct Holder<'ctx, 'a, T>",
            "pub p: Option<&'a mut T>",
            "let mut h: Holder<'ctx, '_, i32> = Holder { ctx, p: Some(&mut x) };",
        ],
        &[
            "Holder<'a, 'ctx",
            "Holder<'_, 'ctx",
            "Holder<'ctx, i32>",
            "*h.p",
        ],
    );
}

#[test]
fn test_rewriter_promotes_self_referential_struct_field_pointee_lifetime() {
    run_test(
        r#"
#[repr(C)]
pub struct Node {
    pub next: *mut Node,
    pub value: i32,
}

pub unsafe fn touch() -> i32 {
    let mut other = Node { next: std::ptr::null_mut(), value: 1 };
    let mut node = Node { next: &raw mut other, value: 0 };
    (*node.next).value = 2;
    node.value
}
"#,
        &[
            "pub struct Node<'a>",
            "pub next: Option<&'a mut Node<'a>>",
            "Node { next: None, value: 1 }",
            "Node { next: Some(&mut other), value: 0 }",
        ],
        &["Option<&'a mut Node>", "*node.next"],
    );
}

#[test]
fn test_rewriter_promotes_mutable_field_write_from_immutable_holder() {
    run_test(
        r#"
#[repr(C)]
pub struct Holder {
    pub p: *mut i32,
}

pub unsafe fn touch(mut x: i32) -> i32 {
    let h = Holder { p: &raw mut x };
    *h.p = 7;
    x
}
"#,
        &[
            "pub struct Holder<'a>",
            "pub p: Option<&'a mut i32>",
            "let mut h = Holder { p: Some(&mut x) };",
        ],
        &["let h = Holder", "pub p: *mut i32", "*h.p"],
    );
}

#[test]
fn test_rewriter_promotes_mutable_field_write_from_by_value_param() {
    run_test(
        r#"
#[repr(C)]
pub struct Holder {
    pub p: *mut i32,
}

pub unsafe fn write(h: Holder) {
    *h.p = 7;
}

pub unsafe fn touch(mut x: i32) -> i32 {
    let h = Holder { p: &raw mut x };
    write(h);
    x
}
"#,
        &[
            "pub struct Holder<'a>",
            "pub p: Option<&'a mut i32>",
            "pub unsafe fn write(mut h: Holder<'_>)",
        ],
        &["pub unsafe fn write(h: Holder<'_>)", "*h.p"],
    );
}

#[test]
fn test_rewriter_demotes_struct_field_on_active_raw_mut_reborrow() {
    run_test(
        r#"
#[repr(C)]
pub struct Holder {
    pub p: *mut i32,
}

pub unsafe fn touch(mut x: i32) -> i32 {
    let h = Holder { p: &raw mut x };
    let q = &raw mut x;
    *q = 1;
    *h.p = 7;
    x
}
"#,
        &["pub p: *mut i32", "Holder { p: &raw mut x }", "*h.p = 7"],
        &["Option<&'a mut i32>", "h.p.as_deref_mut"],
    );
}

#[test]
fn test_rewriter_demotes_mutable_struct_field_to_field_assignment_with_rhs_reuse() {
    run_test(
        r#"
#[repr(C)]
pub struct Holder {
    pub p: *mut i32,
}

pub unsafe fn touch(mut x: i32, mut y: i32) -> i32 {
    let mut h1 = Holder { p: &raw mut x };
    let h2 = Holder { p: &raw mut y };
    h1.p = h2.p;
    *h1.p = 7;
    *h2.p = 9;
    x
}
"#,
        &["pub p: *mut i32", "h1.p = h2.p;", "*h2.p = 9"],
        &[
            "Option<&'a mut i32>",
            "h1.p.as_deref_mut",
            "h2.p.as_deref_mut",
        ],
    );
}

#[test]
fn test_rewriter_demotes_mutable_struct_field_literal_copy_with_rhs_reuse() {
    run_test(
        r#"
#[repr(C)]
pub struct Holder {
    pub p: *mut i32,
}

pub unsafe fn touch(mut y: i32) -> i32 {
    let h2 = Holder { p: &raw mut y };
    let h1 = Holder { p: h2.p };
    *h1.p = 7;
    *h2.p = 9;
    y
}
"#,
        &["pub p: *mut i32", "Holder { p: h2.p }", "*h2.p = 9"],
        &[
            "Option<&'a mut i32>",
            "h1.p.as_deref_mut",
            "h2.p.as_deref_mut",
        ],
    );
}

#[test]
fn test_rewriter_demotes_mutable_rhs_field_copied_to_shared_field() {
    run_test(
        r#"
#[repr(C)]
pub struct Source {
    pub p: *mut i32,
}

#[repr(C)]
pub struct View {
    pub q: *const i32,
}

pub unsafe fn touch(mut x: i32) -> i32 {
    let src = Source { p: &raw mut x };
    let view = View { q: src.p };
    *src.p = 7;
    *view.q
}
"#,
        &["pub p: *mut i32", "View { q: src.p }", "*src.p = 7"],
        &["pub p: Option<&'a mut i32>", "src.p.as_deref_mut"],
    );
}

#[test]
fn test_rewriter_promotes_nested_struct_path_in_field_pointee_type() {
    run_test(
        r#"
#[repr(C)]
pub struct Node {
    pub value: *mut i32,
}

#[repr(C)]
pub struct Holder {
    pub nodes: *const Vec<Node>,
}

pub unsafe fn set_node(mut x: i32) -> i32 {
    let mut node = Node { value: &raw mut x };
    *node.value = 7;
    x
}

pub unsafe fn hold(nodes: &Vec<Node>) -> usize {
    let holder = Holder { nodes: std::ptr::null() };
    if holder.nodes.is_null() {
        return nodes.len();
    }
    (*holder.nodes).len()
}
"#,
        &[
            "pub struct Node<'a>",
            "pub value: Option<&'a mut i32>",
            "pub struct Holder<'a>",
            "pub nodes: Option<&'a Vec<Node<'a>>>",
        ],
        &["Vec<Node>>", "Vec<Node>"],
    );
}

#[test]
fn test_rewriter_propagates_lifetime_through_nested_struct_value() {
    run_test(
        r#"
#[repr(C)]
pub struct Inner {
    pub value: *mut i32,
}

#[repr(C)]
pub struct Outer {
    pub inner: Inner,
}

pub unsafe fn touch_inner(mut x: i32) -> i32 {
    let mut inner = Inner { value: &raw mut x };
    *inner.value = 7;
    x
}

pub fn outer_size() -> usize {
    std::mem::size_of::<Outer>()
}
"#,
        &[
            "pub struct Inner<'a>",
            "pub struct Outer<'a>",
            "pub inner: Inner<'a>",
            "size_of::<Outer<'_>>()",
        ],
        &["pub inner: Inner<'_>"],
    );
}

#[test]
fn test_rewriter_updates_impl_for_struct_with_dependent_lifetime() {
    run_test(
        r#"
#[repr(C)]
pub struct Inner {
    pub value: *const i32,
}

#[repr(C)]
pub struct Outer {
    pub inner: Inner,
}

impl Copy for Inner {}
impl Clone for Inner {
    fn clone(&self) -> Self { *self }
}
impl Copy for Outer {}
impl Clone for Outer {
    fn clone(&self) -> Self { *self }
}

pub unsafe fn read() -> i32 {
    let x = 7;
    let inner = Inner { value: &raw const x };
    *inner.value
}
"#,
        &[
            "impl<'a> Copy for Outer<'a>",
            "impl<'a> Clone for Outer<'a>",
        ],
        &["impl Copy for Outer {"],
    );
}

#[test]
fn test_rewriter_keeps_unrelated_struct_parameter_lifetimes_independent() {
    run_test(
        r#"
#[repr(C)]
pub struct Left {
    pub data: *const u8,
}

#[repr(C)]
pub struct Right {
    pub data: *const u8,
}

pub unsafe fn seed() -> u8 {
    let value = 7;
    let left = Left { data: &raw const value };
    let right = Right { data: &raw const value };
    *left.data + *right.data
}

pub unsafe fn sum(left: *const Left, right: *const Right) -> u8 {
    *(*left).data + *(*right).data
}
"#,
        &[
            "left: &crate::Left<'a>",
            "right: &crate::Right<'crat_inner_1>",
        ],
        &["fn sum<'a>"],
    );
}

#[test]
fn test_rewriter_ties_promoted_struct_lifetimes_for_pointer_comparison() {
    run_test(
        r#"
#[repr(C)]
pub struct Holder {
    pub data: *mut i32,
}

pub unsafe fn seed() -> i32 {
    let mut value = 7;
    let holder = Holder { data: &raw mut value };
    *holder.data
}

pub unsafe fn same(a: *mut Holder, b: *mut Holder) -> bool {
    a == b
}
"#,
        &[
            "fn same<'crat>",
            "a: Option<&crate::Holder<'crat>>",
            "b: Option<&crate::Holder<'crat>>",
        ],
        &["'crat_inner_1"],
    );
}

#[test]
fn test_rewriter_keeps_fields_reachable_from_union_storage_raw() {
    run_test(
        r#"
#[repr(C)]
pub struct Inner {
    pub data: *mut i32,
}
impl Copy for Inner {}
impl Clone for Inner { fn clone(&self) -> Self { *self } }

#[repr(C)]
pub struct Wrapper {
    pub inner: Inner,
}
impl Copy for Wrapper {}
impl Clone for Wrapper { fn clone(&self) -> Self { *self } }

#[repr(C)]
pub union Storage {
    pub wrapper: Wrapper,
    pub bits: usize,
}
impl Copy for Storage {}
impl Clone for Storage { fn clone(&self) -> Self { *self } }

pub unsafe fn read(wrapper: *mut Wrapper) -> i32 {
    *(*wrapper).inner.data
}
"#,
        &["pub data: *mut i32", "pub union Storage"],
        &["pub struct Inner<'", "Option<&mut i32>"],
    );
}

#[test]
fn test_rewriter_ties_slice_parameter_to_stored_struct_field_lifetime() {
    run_test(
        r#"
#[repr(C)]
pub struct Reader {
    pub data: *const u8,
}

pub unsafe fn init(reader: *mut Reader, data: *const u8) -> u8 {
    (*reader).data = data;
    *(*reader).data.offset(0)
}
"#,
        &[
            "fn init<'crat>",
            "reader: &mut crate::Reader<'crat>",
            "data: &'crat [u8]",
        ],
        &["Reader<'_>, mut data: &'crat"],
    );
}

#[test]
fn test_rewriter_ties_whole_struct_assignment_parameter_lifetimes() {
    run_test(
        r#"
#[repr(C)]
pub struct State {
    pub data: *const i32,
}

impl Copy for State {}
impl Clone for State {
    fn clone(&self) -> Self { *self }
}

pub unsafe fn seed() -> i32 {
    let value = 7;
    let state = State { data: &raw const value };
    *state.data
}

pub unsafe fn copy(dest: *mut State, source: *const State) {
    *dest = *source;
}
"#,
        &[
            "fn copy<'crat>",
            "dest: &mut crate::State<'crat>",
            "source: &crate::State<'crat>",
        ],
        &[],
    );
}

#[test]
fn test_related_parameters_use_return_lifetime() {
    run_test(
        r#"
#[repr(C)]
pub struct Matrix {
    pub values: [f32; 4],
}

pub unsafe fn assign(out: *mut Matrix, input: *const Matrix) -> *mut Matrix {
    if out != input as *mut Matrix {
        (*out).values = (*input).values;
    }
    out
}
"#,
        &[
            "fn assign<'a>",
            "out: &'a mut crate::Matrix",
            "input: Option<&'a crate::Matrix>",
            "-> &'a mut crate::Matrix",
        ],
        &["'crat"],
    );
}

#[test]
fn test_rewriter_does_not_tie_snapshot_to_unpromoted_raw_source_field() {
    run_test(
        r#"
#[repr(C)]
pub struct Reader {
    pub data: *const u8,
}

#[repr(C)]
pub struct Snapshot {
    pub data: *const u8,
}

unsafe fn advance_pointer(data: *mut *const u8) {
    *data = (*data).offset(1);
}

pub unsafe fn advance(reader: *mut Reader) {
    advance_pointer(&mut (*reader).data);
}

pub unsafe fn save(from: *const Reader, to: *mut Snapshot) {
    (*to).data = (*from).data;
}

pub unsafe fn read(reader: *mut Reader) -> u8 {
    let mut snapshot = Snapshot { data: std::ptr::null() };
    save(reader, &raw mut snapshot);
    advance(reader);
    *snapshot.data
}
"#,
        &["pub data: *const u8", "pub struct Snapshot<'"],
        &[],
    );
}

#[test]
fn test_mutable_array_field_projection_through_promoted_struct_parameter() {
    run_test(
        r#"
pub struct State {
    pub values: [u32; 4],
}

pub unsafe fn initialize(state: *mut State) {
    let p: *mut u32 = &mut *((*state).values.as_mut_ptr().offset(1));
    *p = 7;
}
"#,
        &["state: &mut crate::State"],
        &["&mut ((*&*(state)).values)"],
    );
}

#[test]
fn test_shared_view_of_optional_mut_reference_does_not_reborrow_temporary() {
    run_test(
        r#"
pub struct Queue {
    pub values: [i32; 2],
}

unsafe fn first(queue: *const Queue) -> *const i32 {
    (*queue).values.as_ptr()
}

unsafe fn update(queue: *mut Queue) {
    (*queue).values[1] = 2;
}

pub unsafe fn read(queue: *mut Queue) -> i32 {
    update(queue);
    let value = first(queue);
    *value
}
"#,
        &[],
        &[".as_deref()).as_deref()"],
    );
}

#[test]
fn test_nullable_struct_input_returning_interior_pointer_stays_raw() {
    run_test(
        r#"
pub struct State {
    pub values: [i32; 4],
}

pub unsafe fn first(state: *mut State) -> *mut i32 {
    if state.is_null() {
        return std::ptr::null_mut();
    }
    (*state).values.as_mut_ptr()
}
"#,
        &["state: *mut crate::State"],
        &[],
    );
}

#[test]
fn test_rewriter_adds_named_lifetime_to_promoted_struct_alias() {
    run_test(
        r#"
#[repr(C)]
pub struct Holder {
    pub value: *mut i32,
}

pub type HolderAlias = Holder;

pub unsafe fn touch(mut x: i32) -> i32 {
    let holder: HolderAlias = Holder { value: &raw mut x };
    *holder.value
}
"#,
        &[
            "pub type HolderAlias<'a> = Holder<'a>",
            "let holder: HolderAlias<'_>",
        ],
        &["pub type HolderAlias = Holder<'_>"],
    );
}

#[test]
fn test_rewriter_transforms_struct_literal_through_type_alias_constructor() {
    run_test(
        r#"
#[repr(C)]
pub struct Holder {
    pub value: *mut i32,
}

pub type HolderAlias = Holder;

pub unsafe fn touch(mut x: i32) -> i32 {
    let mut holder = Holder { value: &raw mut x };
    *holder.value = 7;
    x
}

pub fn empty() {
    let _holder: HolderAlias = HolderAlias { value: std::ptr::null_mut() };
}
"#,
        &["HolderAlias { value: None }"],
        &["HolderAlias { value: std::ptr::null_mut() }"],
    );
}

#[test]
fn test_rewriter_keeps_reassigned_pointer_parameter_raw() {
    run_test(
        r#"
pub unsafe fn replace(p: *mut i32) -> *mut i32 {
    p
}

pub unsafe fn read(mut p: *mut i32) -> i32 {
    p = replace(p);
    *p
}
"#,
        &["pub unsafe fn read(mut p: *mut i32)"],
        &["pub unsafe fn read(mut p: Option<&mut i32>)"],
    );
}

#[test]
fn test_rewriter_demotes_multiple_mutable_struct_fields_from_same_local() {
    run_test(
        r#"
#[repr(C)]
pub struct Pair {
    pub a: *mut i32,
    pub b: *mut i32,
}

pub unsafe fn touch(mut x: i32) -> i32 {
    let pair = Pair { a: &raw mut x, b: &raw mut x };
    *pair.a = 3;
    *pair.b = 4;
    x
}
"#,
        &[
            "pub a: *mut i32",
            "pub b: *mut i32",
            "Pair { a: &raw mut x, b: &raw mut x }",
        ],
        &["Option<&'a mut i32>", "Some(&mut x)", "as_deref_mut"],
    );
}

#[test]
fn test_rewriter_demotes_mixed_mutable_shared_struct_fields_from_same_local() {
    run_test(
        r#"
#[repr(C)]
pub struct Pair {
    pub a: *mut i32,
    pub b: *const i32,
}

pub unsafe fn touch(mut x: i32) -> i32 {
    let pair = Pair { a: &raw mut x, b: &raw const x };
    *pair.a = 3;
    *pair.b
}
"#,
        &[
            "pub a: *mut i32",
            "pub b: *const i32",
            "Pair { a: &raw mut x, b: &raw const x }",
        ],
        &[
            "Option<&'a mut i32>",
            "Option<&'b i32>",
            "Some(&mut x)",
            "Some(&x)",
        ],
    );
}

#[test]
fn test_rewriter_promotes_shared_struct_field_to_option_ref() {
    run_test(
        r#"
#[repr(C)]
pub struct Holder {
    pub p: *const i32,
}

pub unsafe fn read(x: i32) -> i32 {
    let h = Holder { p: &raw const x };
    *h.p
}
"#,
        &[
            "pub struct Holder<'a>",
            "pub p: Option<&'a i32>",
            "Holder { p: Some(&x) }",
            "h.p.unwrap()",
        ],
        &["pub p: *const i32", "*h.p"],
    );
}

#[test]
fn test_rewriter_promotes_raw_struct_param_for_direct_pointer_field_access() {
    run_test(
        r#"
#[repr(C)]
pub struct Node {
    pub next: *mut Node,
    pub value: i32,
}

pub unsafe fn mark_if_linked(node: *mut Node) -> i32 {
    if ((*node).next).is_null() {
        (*node).value = 0;
    } else {
        (*node).value = 1;
    }
    (*node).value
}
"#,
        &[
            "pub struct Node<'a>",
            "pub next: Option<&'a mut Node<'a>>",
            "pub unsafe fn mark_if_linked<'a>(mut node: &mut crate::Node<'a>)",
            "(node.next).is_none()",
        ],
        &["pub next: *mut Node", "(*node).next", "(*&*(node)).next"],
    );
}

#[test]
fn test_cross_nominal_raw_struct_cast_demotes_pointer_field() {
    run_test(
        r#"
#[repr(C)]
pub struct Holder {
    pub chars: *mut u32,
}

#[repr(C)]
pub struct Other {
    pub chars: *mut u32,
}

extern "C" {
    fn bridge(p: *mut Other);
}

pub unsafe fn read(a: *mut Holder, i: usize) -> u32 {
    bridge(a as *mut Other);
    *(*a).chars.offset(i as isize)
}
"#,
        &["pub chars: *mut u32", "*(*a).chars.offset(i as isize)"],
        &["pub chars: &mut [u32]"],
    );
}

#[test]
fn test_rewriter_preserves_address_taken_field_base_for_promoted_struct_param() {
    run_test(
        r#"
#[repr(C)]
pub struct IntVec {
    pub data: *mut i32,
    pub len: usize,
    pub cap: usize,
}

#[repr(C)]
pub struct VM {
    pub stack: IntVec,
    pub steps: i32,
}

unsafe extern "C" {
    fn free(ptr: *mut core::ffi::c_void);
}

pub unsafe fn init_vec(v: *mut IntVec) {
    free((*v).data as *mut core::ffi::c_void);
    (*v).data = std::ptr::null_mut();
    (*v).len = 0;
    (*v).cap = 0;
}

pub unsafe fn vm_init(vm: *mut VM) {
    init_vec(&mut (*vm).stack);
    (*vm).steps = 0;
}
"#,
        &[
            "pub unsafe fn vm_init(mut vm: &mut crate::VM)",
            "&raw mut (vm.stack)",
            "vm.steps = 0",
        ],
        &[],
    );
}

#[test]
fn test_rewriter_promotes_multiple_struct_fields_with_distinct_lifetimes() {
    run_test(
        r#"
#[repr(C)]
pub struct Pair {
    pub a: *mut i32,
    pub b: *const i32,
}

pub unsafe fn sum(mut x: i32, y: i32) -> i32 {
    let mut pair = Pair { a: &raw mut x, b: &raw const y };
    *pair.a = 3;
    *pair.a + *pair.b
}
"#,
        &[
            "pub struct Pair<'a, 'b>",
            "pub a: Option<&'a mut i32>",
            "pub b: Option<&'b i32>",
            "Pair { a: Some(&mut x), b: Some(&y) }",
        ],
        &["pub a: *mut i32", "pub b: *const i32"],
    );
}

#[test]
fn test_rewriter_keeps_demoted_struct_field_raw() {
    run_test(
        r#"
#[repr(C)]
pub struct Holder {
    pub p: *mut i32,
}

pub unsafe fn conflict() -> i32 {
    let mut x = 0;
    let mut h = Holder { p: &raw mut x };
    x = 1;
    *h.p = 2;
    x
}
"#,
        &["pub p: *mut i32", "*h.p = 2"],
        &["pub struct Holder<'a>", "Option<&'a mut i32>"],
    );
}

#[test]
fn test_rewriter_promotes_identity_return_with_named_lifetime() {
    run_test(
        r#"
pub unsafe fn id(x: *mut i32) -> *mut i32 {
    return x;
}
"#,
        &[
            "pub unsafe fn id<'a>(x: &'a mut i32) -> &'a mut i32",
            "return x;",
        ],
        &["-> *mut i32", "Option<&'a mut i32>"],
    );
}

#[test]
fn test_rewriter_promotes_extern_c_identity_return_with_named_lifetime() {
    run_test(
        r#"
pub unsafe extern "C" fn id(x: *mut i32) -> *mut i32 {
    return x;
}
"#,
        &[
            "pub unsafe extern \"C\" fn id<'a>(x: &'a mut i32) -> &'a mut i32",
            "return x;",
        ],
        &["-> *mut i32", "Option<&'a mut i32>"],
    );
}

#[test]
fn test_rewriter_promotes_interprocedural_return_lifetime() {
    run_test(
        r#"
pub unsafe fn id(x: *mut i32) -> *mut i32 {
    x
}

pub unsafe fn wrap(y: *mut i32) -> *mut i32 {
    id(y)
}
"#,
        &[
            "pub unsafe fn id<'a>(x: &'a mut i32) -> &'a mut i32",
            "pub unsafe fn wrap<'a>(y: &'a mut i32) -> &'a mut i32",
            "id(y)",
        ],
        &["-> *mut i32", "id((y) as *mut"],
    );
}

#[test]
fn test_rewriter_preserves_nullable_returned_borrow_lifetime() {
    run_test(
        r#"
pub unsafe fn maybe(flag: bool, x: *mut i32) -> *mut i32 {
    if flag { x } else { core::ptr::null_mut() }
}
"#,
        &[
            "pub unsafe fn maybe<'a>(flag: bool, mut x: Option<&'a mut i32>)",
            "-> Option<&'a mut i32>",
            "if flag { x } else { None }",
            "None",
        ],
        &["-> &'a mut i32", "panic!()"],
    );
}

#[test]
fn test_rewriter_preserves_nullable_returned_borrow_through_local() {
    run_test(
        r#"
pub unsafe fn maybe_local(flag: bool, x: *mut i32) -> *mut i32 {
    let r = if flag { x } else { core::ptr::null_mut() };
    r
}
"#,
        &[
            "pub unsafe fn maybe_local<'a>(flag: bool, mut x: Option<&'a mut i32>)",
            "-> Option<&'a mut i32>",
            "let mut r: Option<&mut i32> = if flag { x } else { None }",
            "r",
        ],
        &["-> &'a mut i32", "panic!()"],
    );
}

#[test]
fn test_rewriter_preserves_nullable_returned_borrow_null_literal() {
    run_test(
        r#"
pub unsafe fn maybe_zero(flag: bool, x: *mut i32) -> *mut i32 {
    if flag { x } else { 0 as *mut i32 }
}
"#,
        &[
            "pub unsafe fn maybe_zero<'a>(flag: bool, mut x: Option<&'a mut i32>)",
            "-> Option<&'a mut i32>",
            "if flag { x } else { None }",
        ],
        &["-> &'a mut i32", "panic!()"],
    );
}

#[test]
fn test_rewriter_preserves_nullable_returned_input_without_null_return() {
    run_test(
        r#"
pub unsafe fn pick(x: *mut i32, y: *mut i32) -> *mut i32 {
    *y = 1;
    if x.is_null() { y } else { x }
}
"#,
        &[
            "mut x: Option<&'a mut i32>",
            "y: &'a mut i32",
            "-> &'a mut i32",
            "if x.is_none()",
        ],
        &["x: &'a mut i32", "if false"],
    );
}

#[test]
fn test_rewriter_generated_lifetime_names_skip_existing_params() {
    run_test(
        r#"
pub unsafe fn pick_existing<'a>(x: &'a i32, y: *const i32) -> *const i32 {
    y
}
"#,
        &["pub unsafe fn pick_existing<'a, 'b>(x: &'a i32, y: &'b i32) -> &'b i32"],
        &["-> *const i32"],
    );
}

#[test]
fn test_rewriter_rewrites_fn_pointer_input_with_raw_return_relation() {
    run_test(
        r#"
pub unsafe fn id(x: *mut i32) -> *mut i32 {
    x
}

pub unsafe fn caller(mut x: i32) -> i32 {
    let f: unsafe fn(*mut i32) -> *mut i32 = id;
    let p = f(&mut x);
    *p
}
"#,
        &[
            "let f: unsafe fn(Option<&i32>) -> *mut i32 = id",
            "pub unsafe fn id(x: Option<&i32>) -> *mut i32",
        ],
        &["pub unsafe fn id<'a>"],
    );
}

#[test]
fn test_rewriter_bridges_raw_scalar_allocator_root_and_free() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

pub unsafe fn free_nested() {
    let mut p: *mut *mut i32 =
        malloc(std::mem::size_of::<*mut i32>()) as *mut *mut i32;
    free(p as *mut core::ffi::c_void);
}
"#,
        &["Box::leak(Box::new(", "Box::from_raw("],
        &[
            "let mut p: *mut *mut i32 = malloc(",
            "free(p as *mut core::ffi::c_void);",
            "Box::into_raw(",
        ],
    );
}

#[test]
fn test_rewriter_keeps_scalar_raw_malloc_when_only_alias_is_freed() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

pub unsafe fn free_nested_alias() {
    let p: *mut *mut i32 =
        malloc(std::mem::size_of::<*mut i32>()) as *mut *mut i32;
    let q = p;
    free(q as *mut core::ffi::c_void);
}
"#,
        &[
            "malloc(std::mem::size_of::<*mut i32>())",
            "free(q as *mut core::ffi::c_void",
        ],
        &["Box::into_raw(", "Box::from_raw("],
    );
}

#[test]
fn test_rewriter_bridges_raw_scalar_calloc_root_and_free() {
    run_test(
        r#"
extern "C" {
    fn calloc(count: usize, size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

pub unsafe fn free_one() {
    let p: *mut *mut i32 =
        calloc(1, std::mem::size_of::<*mut i32>()) as *mut *mut i32;
    free(p as *mut core::ffi::c_void);
}
"#,
        &["Box::leak(Box::new(", "Box::from_raw("],
        &[
            "calloc(1, std::mem::size_of::<*mut i32>())",
            "free(p as *mut core::ffi::c_void);",
            "Box::into_raw(",
        ],
    );
}

#[test]
fn test_rewriter_bridges_raw_scalar_typedef_sizeof_allocator_root_and_free() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

#[repr(C)]
pub struct Node {
    pub next: *mut NodeAlias,
    pub value: i32,
}

pub type NodeAlias = Node;

#[repr(C)]
pub struct List {
    pub head: *mut NodeAlias,
}

pub unsafe fn push_alias_sized(list: *mut List) {
    let node: *mut NodeAlias =
        malloc(std::mem::size_of::<NodeAlias>()) as *mut NodeAlias;
    if node.is_null() {
        return;
    }
    (*node).next = (*list).head;
    (*list).head = node;
}

pub unsafe fn clear_alias_sized(list: *mut List) {
    free((*list).head as *mut core::ffi::c_void);
}
"#,
        &["Box::leak(Box::new(", "Box::from_raw("],
        &[
            "malloc(std::mem::size_of::<NodeAlias>())",
            "free(p as *mut core::ffi::c_void);",
            "Box::into_raw(",
        ],
    );
}

#[test]
fn test_rewriter_bridges_raw_scalar_field_allocator_root_and_free() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

#[repr(C)]
pub struct Node {
    pub value: i32,
}

#[repr(C)]
pub struct Holder {
    pub node: *mut Node,
}

pub unsafe fn init_and_clear(holder: *mut Holder) {
    (*holder).node = malloc(std::mem::size_of::<Node>()) as *mut Node;
    if ((*holder).node).is_null() {
        return;
    }
    (*(*holder).node).value = 7;
    free((*holder).node as *mut core::ffi::c_void);
}
"#,
        &["Box::leak(Box::new(", "Box::from_raw("],
        &[
            "malloc(std::mem::size_of::<Node>())",
            "free((*holder).node as *mut core::ffi::c_void);",
            "Box::into_raw(",
        ],
    );
}

#[test]
fn test_rewriter_raw_bridge_default_uses_fieldless_enum_zero_variant() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

#[repr(i32)]
pub enum StatusCode {
    STATUS_ERROR = -1,
    STATUS_SUCCESS = 0,
    STATUS_WARNING = 1,
}

#[repr(C)]
pub struct ComputationResult {
    pub value: i32,
    pub status: StatusCode,
}

pub unsafe fn alloc_results(count: usize) {
    let results: *mut ComputationResult =
        malloc(count * std::mem::size_of::<crate::ComputationResult>()) as *mut crate::ComputationResult;
    free(results as *mut core::ffi::c_void);
}
"#,
        &[
            "Box::leak(std::iter::repeat_with(||",
            "status: crate::StatusCode::STATUS_SUCCESS",
            "Box::from_raw(std::ptr::slice_from_raw_parts_mut",
        ],
        &[
            "malloc(count * std::mem::size_of::<crate::ComputationResult>())",
            "free(results as *mut core::ffi::c_void);",
        ],
    );
}

#[test]
fn test_rewriter_keeps_dynamic_local_struct_field_free_raw() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

#[repr(C)]
pub struct Pixel {
    pub value: i32,
}

#[repr(C)]
pub struct Image {
    pub pix: *mut Pixel,
}

pub unsafe fn load(len: usize) {
    let mut img = Image { pix: core::ptr::null_mut() };
    img.pix = malloc(len * std::mem::size_of::<Pixel>()) as *mut Pixel;
    free(img.pix as *mut core::ffi::c_void);
}

pub unsafe fn load_via_local(len: usize) {
    let mut img = Image { pix: core::ptr::null_mut() };
    let pix = malloc(len * std::mem::size_of::<Pixel>()) as *mut Pixel;
    img.pix = pix;
    free(img.pix as *mut core::ffi::c_void);
}
"#,
        &[
            "img.pix = malloc(len * std::mem::size_of::<Pixel>()) as *mut Pixel;",
            "let mut pix: *mut crate::Pixel",
            "img.pix = pix;",
            "free(img.pix as *mut core::ffi::c_void);",
        ],
        &["Box::from_raw("],
    );
}

#[test]
fn test_rewriter_bridges_raw_array_realloc_null_root_and_free() {
    run_test(
        r#"
extern "C" {
    fn realloc(ptr: *mut core::ffi::c_void, size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

pub unsafe fn alloc_chars(len: usize) {
    let buf: *mut core::ffi::c_char =
        realloc(std::ptr::null_mut::<core::ffi::c_void>(), len) as *mut core::ffi::c_char;
    free(buf as *mut core::ffi::c_void);
}
"#,
        &["Box::leak(", "slice_from_raw_parts_mut", "Box::from_raw("],
        &[
            "realloc(std::ptr::null_mut::<core::ffi::c_void>(), len)",
            "free(buf as *mut core::ffi::c_void);",
        ],
    );
}

#[test]
fn test_rewriter_box_from_raw_free_evaluates_argument_once() {
    run_test(
        r#"
extern "C" {
    fn free(ptr: *mut core::ffi::c_void);
    fn alloc_node() -> *mut Node;
}

#[repr(C)]
pub struct Node {
    pub value: i32,
}

pub unsafe fn cleanup() {
    free(alloc_node() as *mut core::ffi::c_void);
}
"#,
        &["let __crat_raw_free =", "Box::from_raw((__crat_raw_free)"],
        &["Box::from_raw((alloc_node()", "unsafe {"],
    );
}

#[test]
fn test_rewriter_keeps_owned_returners_boxed_when_one_result_is_freed() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

pub unsafe fn foo() -> *mut i32 {
    let p: *mut i32 = malloc(std::mem::size_of::<i32>()) as *mut i32;
    p
}

pub unsafe fn bar() -> *mut i32 {
    let p: *mut i32 = malloc(std::mem::size_of::<i32>()) as *mut i32;
    p
}

pub unsafe fn baz() {
    let p: *mut i32 = bar();
    free(p as *mut core::ffi::c_void);
}
"#,
        &[
            "pub unsafe fn foo() -> Box<i32>",
            "pub unsafe fn bar() -> Box<i32>",
            "let mut p: Box<i32>",
            "drop(p);",
        ],
        &[
            "pub unsafe fn bar() -> *mut i32",
            "free(p as *mut core::ffi::c_void);",
            "Box::into_raw(",
        ],
    );
}

#[test]
fn test_rewriter_keeps_nullable_owned_returner_boxed_when_result_is_freed() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

pub unsafe fn make_owned(flag: i32) -> *mut i32 {
    if flag == 0 {
        return std::ptr::null_mut();
    }
    let p: *mut i32 = malloc(std::mem::size_of::<i32>()) as *mut i32;
    p
}

pub unsafe fn cleanup(flag: i32) {
    let p: *mut i32 = make_owned(flag);
    if !p.is_null() {
        free(p as *mut core::ffi::c_void);
    }
}
"#,
        &[
            "pub unsafe fn make_owned(flag: i32) -> Option<Box<i32>>",
            "let mut p: Option<Box<i32>>",
            "if !p.is_none()",
            "drop((p).take());",
        ],
        &[
            "pub unsafe fn make_owned(flag: i32) -> *mut i32",
            "free(p as *mut core::ffi::c_void);",
            "Box::into_raw(",
        ],
    );
}

#[test]
fn test_rewriter_keeps_c_exposed_owned_returner_raw() {
    let mut config = Config::default();
    config.c_exposed_fns.insert("make_owned".to_string());
    run_test_with_config(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
}

#[no_mangle]
pub unsafe extern "C" fn make_owned(flag: i32) -> *mut i32 {
    if flag == 0 {
        return std::ptr::null_mut();
    }
    let p: *mut i32 = malloc(std::mem::size_of::<i32>()) as *mut i32;
    p
}
"#,
        &config,
        &[
            "pub unsafe extern \"C\" fn make_owned(flag: i32) -> *mut i32",
            "Box::into_raw(",
        ],
        &["pub unsafe extern \"C\" fn make_owned(flag: i32) -> Option<Box<i32>>"],
    );
}

#[test]
fn test_rewriter_keeps_predeclared_nullable_owned_call_result_boxed() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

pub unsafe fn make_buffer(flag: i32) -> *mut i8 {
    if flag == 0 {
        return std::ptr::null_mut();
    }
    let p: *mut i8 = malloc(4) as *mut i8;
    p
}

pub unsafe fn first_byte(buffer: *const i8) -> *const i8 {
    if buffer.is_null() {
        return std::ptr::null();
    }
    buffer
}

pub unsafe fn cleanup(flag: i32) {
    let mut buffer: *mut i8 = std::ptr::null_mut();
    let mut found: *const i8 = std::ptr::null();
    buffer = make_buffer(flag);
    if !buffer.is_null() {
        found = first_byte(buffer);
        if !found.is_null() {
            let _offset = found.offset_from(buffer);
        }
        free(buffer as *mut core::ffi::c_void);
        buffer = std::ptr::null_mut();
    }
}
"#,
        &[
            "pub unsafe fn make_buffer(flag: i32) -> Option<Box<[i8]>>",
            "let mut buffer: Option<Box<[i8]>> = None;",
            "buffer = make_buffer(flag);",
            "if !buffer.is_none()",
            "drop((buffer).take());",
            "buffer = None;",
        ],
        &[
            "pub unsafe fn make_buffer(flag: i32) -> *mut i8",
            "let mut buffer: *mut i8",
            "free(buffer as *mut core::ffi::c_void);",
        ],
    );
}

#[test]
fn test_rewriter_does_not_move_box_into_later_freed_alias() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

pub unsafe fn compare_allocations(val: i32) -> i32 {
    let ptr1: *mut i32 = malloc(std::mem::size_of::<i32>()) as *mut i32;
    let mut alias: *mut i32 = std::ptr::null_mut();
    if ptr1.is_null() {
        free(ptr1 as *mut core::ffi::c_void);
        return -1;
    }
    *ptr1 = val;
    alias = ptr1;
    let result = *alias;
    free(ptr1 as *mut core::ffi::c_void);
    result
}
"#,
        &["drop(ptr1);"],
        &["alias = Some(ptr1);"],
    );
}

#[test]
fn test_rewriter_keeps_wrapper_freed_local_raw() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

pub unsafe fn cleanup_resources(ptr: *mut i8) {
    if !ptr.is_null() {
        free(ptr as *mut core::ffi::c_void);
    }
}

pub unsafe fn cleanup() {
    let mut dynamic_str: *mut i8 = std::ptr::null_mut();
    dynamic_str = malloc(50) as *mut i8;
    cleanup_resources(dynamic_str);
}
"#,
        &[
            "let mut dynamic_str: *mut i8 = std::ptr::null_mut();",
            "cleanup_resources((dynamic_str).as_ref());",
        ],
        &["let mut dynamic_str: Option<Box<[i8]>>"],
    );
}

#[test]
fn test_rewriter_keeps_raw_storage_call_result_raw() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
}

pub unsafe fn dup() -> *mut i8 {
    let p: *mut i8 = malloc(8) as *mut i8;
    p
}

pub unsafe fn store(slot: *mut *mut i8) {
    *slot = dup();
}
"#,
        &["pub unsafe fn dup() -> *mut i8", "*slot = dup();"],
        &["pub unsafe fn dup() -> Option<Box<[i8]>>"],
    );
}

#[test]
fn test_rewriter_consumes_direct_owned_call_result_free() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

pub unsafe fn make_owned() -> *mut i32 {
    let p: *mut i32 = malloc(std::mem::size_of::<i32>()) as *mut i32;
    p
}

pub unsafe fn cleanup() {
    free(make_owned() as *mut core::ffi::c_void);
}
"#,
        &[
            "pub unsafe fn make_owned() -> Box<i32>",
            "drop(make_owned());",
        ],
        &[
            "pub unsafe fn make_owned() -> *mut i32",
            "free(make_owned() as *mut core::ffi::c_void);",
            "Box::from_raw(",
            "Box::into_raw(",
        ],
    );
}

#[test]
fn test_rewriter_bridges_outermost_local_allocator_wrappers() {
    run_test(
        r#"
extern "C" {
    fn calloc(count: usize, size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

pub unsafe fn alloc_zeroed(num: usize, size: usize) -> *mut core::ffi::c_void {
    let out: *mut core::ffi::c_void = calloc(num, size);
    if out.is_null() {
        std::process::abort();
    }
    out
}

pub unsafe fn dealloc_ptr(ptr: *mut core::ffi::c_void) {
    free(ptr);
}

pub unsafe fn foo() {
    let p: *mut i32 = alloc_zeroed(1, std::mem::size_of::<i32>()) as *mut i32;
    dealloc_ptr(p as *mut core::ffi::c_void);
}
"#,
        &["Box::leak(Box::new(", "Box::from_raw("],
        &[
            "alloc_zeroed(1, std::mem::size_of::<i32>())",
            "dealloc_ptr(p as *mut core::ffi::c_void);",
            "Box::into_raw(",
        ],
    );
}

#[test]
fn test_rewriter_generalizes_wrapper_returning_allocated_local() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
    fn snprintf(dst: *mut core::ffi::c_char, size: usize, fmt: *const core::ffi::c_char, ...);
}

pub unsafe fn create_msg(v: i32) -> *mut core::ffi::c_char {
    let msg: *mut core::ffi::c_char = malloc(64) as *mut core::ffi::c_char;
    if msg.is_null() {
        return std::ptr::null_mut();
    }
    snprintf(msg, 64, b"value=%d\0" as *const u8 as *const core::ffi::c_char, v);
    msg
}

pub unsafe fn free_msg(msg: *mut core::ffi::c_void) {
    free(msg);
}

pub unsafe fn caller() {
    let msg: *mut core::ffi::c_char = create_msg(7);
    free_msg(msg as *mut core::ffi::c_void);
}
"#,
        // `snprintf` fills `msg`, so `create_msg` is no allocator wrapper and the call stays.
        &["create_msg(7)"],
        &["malloc(64)"],
    );
}

#[test]
fn test_rewriter_keeps_initialized_allocator_wrapper_call_raw() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

#[repr(C)]
pub struct BufferArray {
    pub buffers: *mut i32,
    pub count: i32,
}

pub unsafe fn alloc_array(count: i32) -> *mut BufferArray {
    let arr: *mut BufferArray =
        malloc(std::mem::size_of::<BufferArray>()) as *mut BufferArray;
    if arr.is_null() {
        return std::ptr::null_mut();
    }
    (*arr).buffers = malloc((count as usize) * std::mem::size_of::<i32>()) as *mut i32;
    (*arr).count = count;
    arr
}

pub unsafe fn free_array(arr: *mut BufferArray) {
    free((*arr).buffers as *mut core::ffi::c_void);
    free(arr as *mut core::ffi::c_void);
}

pub unsafe fn caller(count: i32) {
    let arr: *mut BufferArray = alloc_array(count);
    if arr.is_null() {
        return;
    }
    *(*arr).buffers = 1;
    free_array(arr);
}
"#,
        &[
            "alloc_array(count)",
            "let mut arr: Box<crate::BufferArray>",
            "(*arr).buffers =\n        malloc((count as usize) * std::mem::size_of::<i32>())",
        ],
        &["let mut arr: *mut crate::BufferArray = Box::into_raw(Box::new"],
    );
}

#[test]
fn test_rewriter_generalizes_wrapper_with_internal_free_after_foreign_use() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
    fn memcpy(dst: *mut core::ffi::c_void, src: *const core::ffi::c_void, size: usize) -> *mut core::ffi::c_void;
}

pub unsafe fn copy_and_sum(src: *mut i32, count: usize) -> i32 {
    let dest: *mut i32 =
        malloc(count * std::mem::size_of::<i32>()) as *mut i32;
    if dest.is_null() {
        return -1;
    }
    memcpy(
        dest as *mut core::ffi::c_void,
        src as *const core::ffi::c_void,
        count * std::mem::size_of::<i32>(),
    );
    let out = *dest;
    free(dest as *mut core::ffi::c_void);
    out
}
"#,
        &[
            "pub unsafe fn copy_and_sum(src: &[i32], count: usize) -> i32",
            "let mut dest: Box<[i32]>",
            "collect::<Vec<i32>>().into_boxed_slice()",
            "memcpy((&mut (dest)[..]).as_mut_ptr() as *mut _,",
            "drop(dest);",
        ],
        &[
            "malloc(count * std::mem::size_of::<i32>())",
            "free(dest as *mut core::ffi::c_void);",
            "Box::leak(",
            "slice_from_raw_parts_mut",
            "Box::from_raw(",
        ],
    );
}

#[test]
fn test_rewriter_preserves_boxed_slice_offset_projection() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

pub unsafe fn copy_and_sum(src: *mut i32, count: i32) -> i32 {
    let dest: *mut i32 =
        malloc(count as usize * std::mem::size_of::<i32>()) as *mut i32;
    if dest.is_null() {
        return -1;
    }
    let mut i = 0;
    while i < count {
        *dest.offset(i as isize) = *src.offset(i as isize);
        i += 1;
    }
    let mut sum = 0;
    let mut j = 0;
    while j < count {
        sum += *dest.offset(j as isize);
        j += 1;
    }
    free(dest as *mut core::ffi::c_void);
    sum
}
"#,
        &[
            "let mut dest: Box<[i32]>",
            "[(i as isize) as usize..]",
            "[(j as isize) as usize..]",
        ],
        &["(&mut (dest)[..])[0]", "sum += (&(dest)[..])[0]"],
    );
}

#[test]
fn test_rewriter_keeps_wrapper_escape_through_parameter_raw_in_m9() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
}

pub unsafe fn alloc_into(out: *mut *mut *mut i32) {
    let p: *mut *mut i32 =
        malloc(std::mem::size_of::<*mut i32>()) as *mut *mut i32;
    *out = p;
}
"#,
        &["malloc(std::mem::size_of::<*mut i32>())"],
        &["Box::into_raw(", "Box::leak("],
    );
}

#[test]
fn test_rewriter_keeps_wrapper_escape_through_global_raw_in_m9() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
}

static mut SLOT: *mut *mut i32 = std::ptr::null_mut();

pub unsafe fn save_global() {
    let p: *mut *mut i32 =
        malloc(std::mem::size_of::<*mut i32>()) as *mut *mut i32;
    SLOT = p;
}
"#,
        &["malloc(std::mem::size_of::<*mut i32>())"],
        &["Box::into_raw(", "Box::leak("],
    );
}

#[test]
fn test_rewriter_admits_local_scalar_temp_malloc_free_shape_in_m10() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
    fn strlen(s: *const core::ffi::c_char) -> usize;
    fn puts(s: *const core::ffi::c_char) -> core::ffi::c_int;
}

pub unsafe fn helper(out: *mut core::ffi::c_char) -> i32 {
    let len: usize = strlen(out).wrapping_add(5);
    let buf: *mut core::ffi::c_char = malloc(len) as *mut core::ffi::c_char;
    if buf.is_null() {
        return -1;
    }
    puts(buf);
    free(buf as *mut core::ffi::c_void);
    0
}

pub unsafe fn caller(out: *mut core::ffi::c_char) -> i32 {
    helper(out)
}
"#,
        &[
            "pub unsafe fn helper(out: &[i8]) -> i32",
            "let mut buf: Box<[i8]>",
            "collect::<Vec<i8>>().into_boxed_slice()",
            "puts((&mut (buf)[..]).as_mut_ptr());",
            "drop(buf);",
        ],
        &[
            "malloc(len)",
            "free(buf as *mut core::ffi::c_void);",
            "Box::leak(",
            "slice_from_raw_parts_mut",
            "Box::from_raw(",
        ],
    );
}

#[test]
fn test_rewriter_keeps_field_read_size_source_raw_in_m10() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

#[repr(C)]
pub struct State {
    pub len: usize,
}

pub unsafe fn helper(state: State) -> i32 {
    let len: usize = state.len;
    let buf: *mut core::ffi::c_char = malloc(len) as *mut core::ffi::c_char;
    if buf.is_null() {
        return -1;
    }
    free(buf as *mut core::ffi::c_void);
    0
}

pub unsafe fn caller(state: State) -> i32 {
    helper(state)
}
"#,
        &["malloc(len)", "free(buf as *mut core::ffi::c_void);"],
        &["Box::leak(", "Box::from_raw(", "slice_from_raw_parts_mut"],
    );
}

#[test]
fn test_rewriter_keeps_deref_read_size_source_raw_in_m10() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

pub unsafe fn helper(n: *const usize) -> i32 {
    let len: usize = *n;
    let buf: *mut core::ffi::c_char = malloc(len) as *mut core::ffi::c_char;
    if buf.is_null() {
        return -1;
    }
    free(buf as *mut core::ffi::c_void);
    0
}

pub unsafe fn caller(n: *const usize) -> i32 {
    helper(n)
}
"#,
        &["malloc(len)", "free(buf as *mut core::ffi::c_void);"],
        &["Box::leak(", "Box::from_raw(", "slice_from_raw_parts_mut"],
    );
}

#[test]
fn test_rewriter_allows_borrow_only_local_callee_for_raw_bridge_in_m10() {
    run_test(
        r#"
extern "C" {
    fn calloc(count: usize, size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

#[repr(C)]
pub struct State {
    pub value: i32,
}

unsafe fn touch(state: *mut State) -> i32 {
    (*state).value = 7;
    (*state).value
}

pub unsafe fn helper() -> i32 {
    let s: *mut State = calloc(1, std::mem::size_of::<State>()) as *mut State;
    if s.is_null() {
        return -1;
    }
    let result = touch(s);
    free(s as *mut core::ffi::c_void);
    result
}
"#,
        &[
            "let mut s: Box<crate::State>",
            "Some(Box::new(crate::State {",
            "value: <i32 as Default>::default()",
            "unsafe fn touch(mut state: &mut crate::State) -> i32",
            "let result = touch((Some(&mut *((s).as_mut()))).unwrap());",
            "drop(s);",
        ],
        &[
            "calloc(1, std::mem::size_of::<State>())",
            "free(s as *mut core::ffi::c_void);",
            "Box::leak(",
            "slice_from_raw_parts_mut",
            "Box::from_raw(",
        ],
    );
}

#[test]
fn test_rewriter_keeps_local_callee_pointer_alias_raw_in_m10() {
    run_test(
        r#"
extern "C" {
    fn calloc(count: usize, size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

#[repr(C)]
pub struct State {
    pub value: i32,
}

unsafe fn touch_with_alias(state: *mut State) -> i32 {
    let alias = state;
    (*alias).value = 7;
    (*alias).value
}

pub unsafe fn helper() -> i32 {
    let s: *mut State = calloc(1, std::mem::size_of::<State>()) as *mut State;
    if s.is_null() {
        return -1;
    }
    let result = touch_with_alias(s);
    free(s as *mut core::ffi::c_void);
    result
}
"#,
        &[
            "let mut s: Box<crate::State>",
            "unsafe fn touch_with_alias(mut state: &mut crate::State) -> i32",
            "let result = touch_with_alias((Some(&mut *((s).as_mut()))).unwrap());",
            "drop(s);",
        ],
        &[
            "calloc(1, std::mem::size_of::<State>())",
            "free(s as *mut core::ffi::c_void);",
            "Box::into_raw(",
            "Box::leak(",
            "Box::from_raw(",
        ],
    );
}

#[test]
fn test_rewriter_keeps_local_callee_pointer_return_raw_in_m10() {
    run_test(
        r#"
extern "C" {
    fn calloc(count: usize, size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

#[repr(C)]
pub struct State {
    pub value: i32,
}

unsafe fn echo(state: *mut State) -> *mut State {
    state
}

pub unsafe fn helper() -> i32 {
    let s: *mut State = calloc(1, std::mem::size_of::<State>()) as *mut State;
    if s.is_null() {
        return -1;
    }
    let result = echo(s);
    free(result as *mut core::ffi::c_void);
    0
}
"#,
        &["Box::leak(Box::new(", "Box::from_raw("],
        &[
            "calloc(1, std::mem::size_of::<State>())",
            "free(result as *mut core::ffi::c_void);",
            "Box::into_raw(",
        ],
    );
}

#[test]
fn test_rewriter_keeps_local_callee_pointer_free_raw_in_m10() {
    run_test(
        r#"
extern "C" {
    fn calloc(count: usize, size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

#[repr(C)]
pub struct State {
    pub value: i32,
}

unsafe fn consume(state: *mut State) {
    free(state as *mut core::ffi::c_void);
}

pub unsafe fn helper() -> i32 {
    let s: *mut State = calloc(1, std::mem::size_of::<State>()) as *mut State;
    if s.is_null() {
        return -1;
    }
    consume(s);
    0
}
"#,
        &["Box::leak(Box::new(", "Box::from_raw("],
        &[
            "calloc(1, std::mem::size_of::<State>())",
            "free(state as *mut core::ffi::c_void);",
            "Box::into_raw(",
        ],
    );
}

#[test]
fn test_rewriter_keeps_local_callee_pointer_global_store_raw_in_m10() {
    run_test(
        r#"
extern "C" {
    fn calloc(count: usize, size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

#[repr(C)]
pub struct State {
    pub value: i32,
}

static mut SLOT: *mut State = std::ptr::null_mut();

unsafe fn stash(state: *mut State) {
    SLOT = state;
}

pub unsafe fn helper() -> i32 {
    let s: *mut State = calloc(1, std::mem::size_of::<State>()) as *mut State;
    if s.is_null() {
        return -1;
    }
    stash(s);
    free(s as *mut core::ffi::c_void);
    0
}
"#,
        &["Box::leak(Box::new(", "Box::from_raw("],
        &[
            "calloc(1, std::mem::size_of::<State>())",
            "free(s as *mut core::ffi::c_void);",
            "Box::into_raw(",
        ],
    );
}

#[test]
fn test_rewriter_keeps_cjson_style_local_field_storage_raw_in_m10() {
    run_test(
        r#"
extern "C" {
    fn calloc(count: usize, size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

#[repr(C)]
pub struct State {
    pub value: i32,
}

#[repr(C)]
pub struct PrintBuf {
    pub buffer: *mut State,
    pub length: usize,
}

unsafe fn print_preallocated_like(buffer: *mut State, length: usize) -> i32 {
    let mut p = PrintBuf {
        buffer: std::ptr::null_mut::<State>(),
        length: 0,
    };
    p.buffer = buffer;
    p.length = length;
    if p.buffer.is_null() {
        0
    } else {
        1
    }
}

pub unsafe fn helper() -> i32 {
    let s: *mut State = calloc(1, std::mem::size_of::<State>()) as *mut State;
    if s.is_null() {
        return -1;
    }
    let result = print_preallocated_like(s, 1);
    free(s as *mut core::ffi::c_void);
    result
}
"#,
        &[
            "let mut s: Box<crate::State>",
            "unsafe fn print_preallocated_like(mut buffer: *mut crate::State,",
            "print_preallocated_like(((s).as_mut()) as *mut crate::State, 1)",
            "drop(s);",
        ],
        &[
            "calloc(1, std::mem::size_of::<State>())",
            "free(s as *mut core::ffi::c_void);",
            "Box::into_raw(",
            "Box::leak(",
            "Box::from_raw(",
        ],
    );
}

#[test]
fn test_rewriter_allows_memcpy_style_local_helper_use_in_m12() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
    fn memcpy(
        dest: *mut core::ffi::c_void,
        src: *const core::ffi::c_void,
        n: usize,
    ) -> *mut core::ffi::c_void;
}

#[repr(C)]
pub struct State {
    pub value: i32,
}

unsafe fn init_state(state: *mut State) {
    let template = State { value: 7 };
    memcpy(
        state as *mut core::ffi::c_void,
        &template as *const State as *const core::ffi::c_void,
        std::mem::size_of::<State>(),
    );
}

pub unsafe fn checkshift_like() -> i32 {
    let state: *mut State = malloc(std::mem::size_of::<State>()) as *mut State;
    if state.is_null() {
        return -1;
    }
    init_state(state);
    let result = (*state).value;
    free(state as *mut core::ffi::c_void);
    result
}
"#,
        &["Box::leak(Box::new(", "Box::from_raw("],
        &[
            "malloc(std::mem::size_of::<State>())",
            "free(state as *mut core::ffi::c_void);",
            "Box::into_raw(",
        ],
    );
}

#[test]
fn test_rewriter_consumes_direct_scalar_free_for_boxed_root() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

#[repr(C)]
pub struct State {
    pub value: i32,
}

pub unsafe fn free_state() {
    let state: *mut State = malloc(std::mem::size_of::<State>()) as *mut State;
    if state.is_null() {
        return;
    }
    (*state).value = 7;
    free(state as *mut core::ffi::c_void);
}
"#,
        &[
            "let mut state: Box<crate::State>",
            "if false { return; }",
            "(*state).value = 7;",
            "drop(state);",
        ],
        &[
            "malloc(std::mem::size_of::<State>())",
            "free(state as *mut core::ffi::c_void);",
            "Box::from_raw(",
            "Box::into_raw(",
            "Box::leak(",
        ],
    );
}

#[test]
fn test_rewriter_keeps_unknown_foreign_helper_use_raw_in_m12() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
    fn puts(s: *const core::ffi::c_char) -> i32;
}

unsafe fn show_task(task: *mut core::ffi::c_char) {
    puts(task);
}

pub unsafe fn driver_like(length: usize) -> i32 {
    let task: *mut core::ffi::c_char = malloc(length.wrapping_add(1)) as *mut core::ffi::c_char;
    if task.is_null() {
        return -1;
    }
    show_task(task);
    free(task as *mut core::ffi::c_void);
    0
}
"#,
        &[
            "malloc(length.wrapping_add(1))",
            "free(task as *mut core::ffi::c_void);",
        ],
        &["Box::into_raw(", "Box::leak(", "Box::from_raw("],
    );
}

#[test]
fn test_rewriter_keeps_raw_local_for_raw_return_call_result_assignment() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
    fn snprintf(
        s: *mut core::ffi::c_char,
        maxlen: usize,
        format: *const core::ffi::c_char,
        ...
    ) -> i32;
}

pub unsafe fn create_result_string(
    op: *const core::ffi::c_char,
    val: i32,
) -> *mut core::ffi::c_char {
    let str: *mut core::ffi::c_char = malloc(64) as *mut core::ffi::c_char;
    if str.is_null() {
        return std::ptr::null_mut();
    }
    snprintf(
        str,
        64,
        b"Operation: %s, Value: %d\0" as *const u8 as *const core::ffi::c_char,
        op,
        val,
    );
    str
}

pub unsafe fn multiply_with_log(a: i32, b: i32) -> (i32, *mut i8) {
    let mut log_msg: *mut i8 = std::ptr::null_mut();
    log_msg = create_result_string(
        b"multiply\0" as *const u8 as *const core::ffi::c_char,
        a * b,
    ) as *mut i8;
    if log_msg.is_null() {
        return (0, log_msg);
    }
    (a * b, log_msg)
}
"#,
        &[
            "pub unsafe fn multiply_with_log(a: i32, b: i32) -> (i32, *mut i8)",
            "let mut log_msg: *mut i8 = std::ptr::null_mut();",
            "log_msg =",
            "create_result_string(unsafe",
            "std::slice::from_raw_parts",
        ],
        &[
            "Option<&mut i8>",
            ".as_mut()",
            "return (0, (log_msg).as_deref_mut()",
        ],
    );
}

#[test]
fn test_rewriter_allows_returned_byte_calloc_buffer_in_m13() {
    run_test(
        r#"
extern "C" {
    fn calloc(count: usize, size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

pub unsafe fn decode_like(len: usize, fail: bool) -> *mut core::ffi::c_char {
    let dest: *mut core::ffi::c_char =
        calloc(std::mem::size_of::<core::ffi::c_char>(), len) as *mut core::ffi::c_char;
    if dest.is_null() {
        return std::ptr::null_mut();
    }
    if fail {
        free(dest as *mut core::ffi::c_void);
        return std::ptr::null_mut();
    }
    dest
}
"#,
        &["Box::leak("],
        &["calloc(std::mem::size_of::<core::ffi::c_char>(), len)"],
    );
}

#[test]
fn test_rewriter_consumes_direct_boxed_slice_free() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

pub unsafe fn free_many() {
    let buf: *mut i32 = malloc(4 * std::mem::size_of::<i32>()) as *mut i32;
    if buf.is_null() {
        return;
    }
    *buf.offset(1) = 7;
    free(buf as *mut core::ffi::c_void);
}
"#,
        &[
            "let mut buf: Box<[i32]>",
            "if false { return; }",
            "drop(buf);",
        ],
        &[
            "malloc(4 * std::mem::size_of::<i32>())",
            "free(buf as *mut core::ffi::c_void);",
            "Box::leak(",
            "Box::from_raw(",
        ],
    );
}

#[test]
#[ignore = "requires branchy owning-return inference beyond direct free consumption"]
fn test_rewriter_consumes_branchy_free_or_return_boxed_slice() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

pub unsafe fn alloc_or_free(flag: bool) -> *mut i32 {
    let buf: *mut i32 = malloc(4 * std::mem::size_of::<i32>()) as *mut i32;
    if buf.is_null() {
        return std::ptr::null_mut();
    }
    if flag {
        free(buf as *mut core::ffi::c_void);
        return std::ptr::null_mut();
    }
    buf
}
"#,
        &[
            "pub unsafe fn alloc_or_free(flag: bool) -> Option<Box<[i32]>>",
            "let mut buf: Option<Box<[i32]>>",
            "if buf.is_none()",
            "drop((buf).take());",
            "return None;",
            "(buf).take()",
        ],
        &[
            "malloc(4 * std::mem::size_of::<i32>())",
            "free(buf as *mut core::ffi::c_void);",
            "Box::from_raw(",
            "Box::leak(",
        ],
    );
}

#[test]
fn test_rewriter_keeps_opaque_byte_calloc_wrapper_return_raw_in_m13() {
    run_test(
        r#"
extern "C" {
    fn calloc(count: usize, size: usize) -> *mut core::ffi::c_void;
}

pub unsafe fn opaque_factory(len: usize) -> *mut core::ffi::c_void {
    let dest: *mut core::ffi::c_void =
        calloc(std::mem::size_of::<core::ffi::c_char>(), len);
    if dest.is_null() {
        return std::ptr::null_mut();
    }
    dest
}
"#,
        &["calloc(std::mem::size_of::<core::ffi::c_char>(), len)"],
        &["Box::leak(", "Box::into_raw("],
    );
}

#[test]
fn test_rewriter_keeps_helper_cleanup_byte_calloc_raw_in_m13() {
    run_test(
        r#"
extern "C" {
    fn calloc(count: usize, size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

unsafe fn cleanup_resources(dynamic_buf: *mut core::ffi::c_void) {
    free(dynamic_buf);
}

pub unsafe fn decode_like(len: usize) -> i32 {
    let dest: *mut core::ffi::c_void =
        calloc(std::mem::size_of::<core::ffi::c_char>(), len);
    if dest.is_null() {
        return -1;
    }
    cleanup_resources(dest);
    0
}
"#,
        &[
            "calloc(std::mem::size_of::<core::ffi::c_char>(), len)",
            "cleanup_resources(dest);",
        ],
        &["Box::leak(", "Box::into_raw("],
    );
}

#[test]
fn test_rewriter_keeps_non_byte_reversed_calloc_raw_in_m13() {
    run_test(
        r#"
extern "C" {
    fn calloc(count: usize, size: usize) -> *mut core::ffi::c_void;
}

pub unsafe fn alloc_words(len: usize) -> *mut i32 {
    let dest: *mut i32 = calloc(std::mem::size_of::<i32>(), len) as *mut i32;
    if dest.is_null() {
        return std::ptr::null_mut();
    }
    dest
}
"#,
        &["calloc(std::mem::size_of::<i32>(), len)"],
        &["Box::leak(", "Box::into_raw("],
    );
}

#[test]
fn test_rewriter_allows_byte_view_alias_of_returned_byte_buffer_in_m13() {
    run_test(
        r#"
extern "C" {
    fn calloc(count: usize, size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

pub unsafe fn decode_like(len: usize) -> *mut core::ffi::c_char {
    let dest: *mut core::ffi::c_char =
        calloc(std::mem::size_of::<core::ffi::c_char>(), len) as *mut core::ffi::c_char;
    if dest.is_null() {
        return std::ptr::null_mut();
    }
    let mut p: *mut core::ffi::c_uchar = dest as *mut core::ffi::c_uchar;
    *p = b'A';
    p = p.offset(1);
    *p = 0;
    dest
}

pub unsafe fn caller(len: usize) {
    let dest = decode_like(len);
    if !dest.is_null() {
        free(dest as *mut core::ffi::c_void);
    }
}
"#,
        &["Box::leak("],
        &["calloc(std::mem::size_of::<core::ffi::c_char>(), len)"],
    );
}

#[test]
fn test_rewriter_keeps_returned_byte_buffer_alias_return_raw_in_m13() {
    run_test(
        r#"
extern "C" {
    fn calloc(count: usize, size: usize) -> *mut core::ffi::c_void;
}

pub unsafe fn decode_like(len: usize) -> *mut core::ffi::c_char {
    let dest: *mut core::ffi::c_char =
        calloc(std::mem::size_of::<core::ffi::c_char>(), len) as *mut core::ffi::c_char;
    if dest.is_null() {
        return std::ptr::null_mut();
    }
    let p: *mut core::ffi::c_uchar = dest as *mut core::ffi::c_uchar;
    p as *mut core::ffi::c_char
}
"#,
        &["calloc(std::mem::size_of::<core::ffi::c_char>(), len)"],
        &["Box::leak(", "slice_from_raw_parts_mut", "Box::from_raw("],
    );
}

#[test]
fn test_rewriter_keeps_returned_byte_buffer_alias_free_raw_in_m13() {
    run_test(
        r#"
extern "C" {
    fn calloc(count: usize, size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

pub unsafe fn decode_like(len: usize) -> *mut core::ffi::c_char {
    let dest: *mut core::ffi::c_char =
        calloc(std::mem::size_of::<core::ffi::c_char>(), len) as *mut core::ffi::c_char;
    if dest.is_null() {
        return std::ptr::null_mut();
    }
    let p: *mut core::ffi::c_uchar = dest as *mut core::ffi::c_uchar;
    free(p as *mut core::ffi::c_void);
    std::ptr::null_mut()
}
"#,
        &["calloc(std::mem::size_of::<core::ffi::c_char>(), len)"],
        &["Box::leak(", "slice_from_raw_parts_mut", "Box::from_raw("],
    );
}

#[test]
fn test_rewriter_keeps_returned_byte_buffer_alias_store_raw_in_m13() {
    run_test(
        r#"
extern "C" {
    fn calloc(count: usize, size: usize) -> *mut core::ffi::c_void;
}

static mut SLOT: *mut core::ffi::c_uchar = std::ptr::null_mut();

pub unsafe fn decode_like(len: usize) -> *mut core::ffi::c_char {
    let dest: *mut core::ffi::c_char =
        calloc(std::mem::size_of::<core::ffi::c_char>(), len) as *mut core::ffi::c_char;
    if dest.is_null() {
        return std::ptr::null_mut();
    }
    let p: *mut core::ffi::c_uchar = dest as *mut core::ffi::c_uchar;
    SLOT = p;
    dest
}
"#,
        &["calloc(std::mem::size_of::<core::ffi::c_char>(), len)"],
        &["Box::leak(", "slice_from_raw_parts_mut", "Box::from_raw("],
    );
}

#[test]
fn test_rewriter_keeps_non_byte_view_alias_raw_in_m13() {
    run_test(
        r#"
extern "C" {
    fn calloc(count: usize, size: usize) -> *mut core::ffi::c_void;
}

pub unsafe fn alloc_words(len: usize) -> *mut i32 {
    let dest: *mut i32 = calloc(std::mem::size_of::<i32>(), len) as *mut i32;
    if dest.is_null() {
        return std::ptr::null_mut();
    }
    let p: *mut u16 = dest as *mut u16;
    let _ = p;
    dest
}
"#,
        &["calloc(std::mem::size_of::<i32>(), len)"],
        &["Box::leak(", "slice_from_raw_parts_mut", "Box::from_raw("],
    );
}

#[test]
fn test_rewriter_keeps_owner_struct_field_frees_raw_in_m7() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

#[repr(C)]
pub struct Holder {
    pub data: *mut i32,
}

pub unsafe fn foo() {
    let owner: *mut Holder = malloc(std::mem::size_of::<Holder>()) as *mut Holder;
    (*owner).data = malloc(4 * std::mem::size_of::<i32>()) as *mut i32;
    free((*owner).data as *mut core::ffi::c_void);
    free(owner as *mut core::ffi::c_void);
}
"#,
        &[
            "malloc(4 * std::mem::size_of::<i32>())",
            "free((*owner).data as *mut core::ffi::c_void);",
        ],
        &[],
    );
}

#[test]
fn test_rewriter_preserves_fn_pointer_signature_with_opt_box_raw_fallback() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut i32;
}

pub unsafe fn alloc_one() -> *mut i32 {
    let mut p: *mut i32 = malloc(std::mem::size_of::<i32>());
    *p = 5;
    return p;
}

pub unsafe fn caller() -> *mut i32 {
    let f: unsafe fn() -> *mut i32 = alloc_one;
    return f();
}
"#,
        &[
            "fn alloc_one() -> *mut i32",
            "let mut p: Box<i32>",
            "Box::into_raw(p) as *mut i32",
        ],
        &[],
    );
}

#[test]
fn test_rewriter_preserves_fn_pointer_signature_with_opt_boxed_slice_raw_fallback() {
    run_test(
        r#"
extern "C" {
    fn calloc(count: usize, size: usize) -> *mut i32;
}

pub unsafe fn alloc_arr() -> *mut i32 {
    let mut p: *mut i32 = calloc(4, std::mem::size_of::<i32>());
    *p.offset(1) = 7;
    p
}

pub unsafe fn caller() -> *mut i32 {
    let f: unsafe fn() -> *mut i32 = alloc_arr;
    return f();
}
"#,
        &[
            "fn alloc_arr() -> *mut i32",
            "let mut p: Box<[i32]>",
            "Box::leak(p).as_mut_ptr()",
            "let f: unsafe fn() -> *mut i32 = alloc_arr;",
        ],
        &["-> Option<Box<[i32]>>", "Box::into_raw("],
    );
}

#[test]
fn test_rewriter_mixed_return_shapes_do_not_infer_box_signature() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut i32;
}

pub unsafe fn maybe_alloc(flag: bool) -> *mut i32 {
    let mut p: *mut i32 = malloc(std::mem::size_of::<i32>());
    *p = 7;
    if flag {
        return p;
    }
    return 0 as *mut i32;
}
"#,
        &[
            "fn maybe_alloc(flag: bool) -> *const i32",
            "std::ptr::null()",
            "Box::into_raw(p) as *const i32",
        ],
        &["-> Option<Box<i32>>"],
    );
}

// ===== Cross-PtrKind assignment tests (same type, no cast) =====

/// Raw q = OptRef p: p is promoted (OptRef), q copies p then p is used again,
/// invalidating q's copy-loan → q demoted to Raw. Conversion: raw_from_opt_ref.
#[test]
fn test_raw_eq_ref() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut p: *mut libc::c_int = &mut x;
    *p = 10 as libc::c_int;
    let mut q: *mut libc::c_int = p;
    *p = 20 as libc::c_int;
    return *q;
}
"#,
        &[
            "let mut p: &mut i32",
            "let mut q: *const i32 = (p) as *mut i32",
        ],
        &[],
    );
}

/// OptRef q = Raw p: p has overlapping borrow conflict → demoted to Raw.
/// q = p after conflict, used simply → promoted to OptRef. Conversion: opt_ref_from_raw.
#[test]
fn test_ref_eq_raw() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut p: *mut libc::c_int = &mut x;
    let mut r: *mut libc::c_int = &mut x;
    *p = 10 as libc::c_int;
    *r = 20 as libc::c_int;
    let mut q: *mut libc::c_int = p;
    return *q;
}
"#,
        &[".as_ref()", "let mut q: &i32"],
        &[],
    );
}

/// Raw q = Slice p: p uses .offset() → Arr + promoted = Slice. q copies p,
/// then p used again → q's loan invalidated → q Raw. Conversion: raw_from_slice.
#[test]
fn test_raw_eq_slice() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut arr: [libc::c_int; 10] = [0; 10];
    let mut p: *mut libc::c_int = arr.as_mut_ptr();
    *p.offset(0 as isize) = 10 as libc::c_int;
    *p.offset(1 as isize) = 20 as libc::c_int;
    let mut q: *mut libc::c_int = p;
    *p.offset(2 as isize) = 30 as libc::c_int;
    return *q;
}
"#,
        &[".as_", "_ptr()", "&mut [i32]"],
        &[],
    );
}

/// OptRef q = Slice p: p uses .offset() → Slice. q = p (no array ops,
/// fatness doesn't propagate) → Ptr + promoted = OptRef. Conversion: opt_ref_from_slice.
#[test]
fn test_ref_eq_slice() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut arr: [libc::c_int; 10] = [0; 10];
    let mut p: *mut libc::c_int = arr.as_mut_ptr();
    *p.offset(0 as isize) = 10 as libc::c_int;
    *p.offset(1 as isize) = 20 as libc::c_int;
    let mut q: *mut libc::c_int = p;
    return *q;
}
"#,
        &[".first()", "Option<&i32>", "&mut [i32]"],
        &[],
    );
}

/// Slice q = Raw p: p has overlapping borrow conflict → demoted → Raw.
/// q = p, then q does array ops → Arr + promoted = Slice. Conversion: slice_from_raw.
#[test]
fn test_slice_eq_raw() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut p: *mut libc::c_int = &mut x;
    let mut r: *mut libc::c_int = &mut x;
    *p = 10 as libc::c_int;
    *r = 20 as libc::c_int;
    let mut q: *mut libc::c_int = p;
    *q.offset(0 as isize) = 30 as libc::c_int;
    return *q.offset(0 as isize);
}
"#,
        &["from_raw_parts_mut", "&mut [i32]"],
        &[],
    );
}

/// Slice q = Slice p: both p and q use .offset() → both Arr + promoted = Slice.
/// Conversion: slice_from_slice.
#[test]
fn test_slice_eq_slice() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut arr: [libc::c_int; 10] = [0; 10];
    let mut p: *mut libc::c_int = arr.as_mut_ptr();
    *p.offset(0 as isize) = 10 as libc::c_int;
    *p.offset(1 as isize) = 20 as libc::c_int;
    let mut q: *mut libc::c_int = p;
    *q.offset(0 as isize) = 30 as libc::c_int;
    return *q.offset(1 as isize);
}
"#,
        &["&mut [i32]"],
        &["*mut"],
    );
}

// ===== Bytemuck type cast tests (same-size numerics) =====

/// OptRef q = OptRef p with type cast: both promoted (OptRef), but p is c_int
/// and q is c_uint. Same-size numerics → bytemuck::cast_ref.
/// Conversion: opt_ref_from_opt_ref (bytemuck branch).
#[test]
fn test_ref_eq_ref_bytemuck() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut p: *mut libc::c_int = &mut x;
    *p = 10 as libc::c_int;
    let mut q: *mut libc::c_uint = p as *mut libc::c_uint;
    return *q as libc::c_int;
}
"#,
        &[
            "bytemuck::cast_ref",
            "let mut q: &u32",
            "let mut p: &mut i32",
        ],
        &["*mut"],
    );
}

/// OptRef q = Slice p with type cast: p uses .offset() → Slice.
/// q = p (cast, no array ops) → OptRef. Same-size numerics → bytemuck::cast_ref.
/// Conversion: opt_ref_from_slice (bytemuck branch).
#[test]
fn test_ref_eq_slice_bytemuck() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut arr: [libc::c_int; 10] = [0; 10];
    let mut p: *mut libc::c_int = arr.as_mut_ptr();
    *p.offset(0 as isize) = 10 as libc::c_int;
    *p.offset(1 as isize) = 20 as libc::c_int;
    let mut q: *mut libc::c_uint = p as *mut libc::c_uint;
    return *q as libc::c_int;
}
"#,
        &["bytemuck::cast_ref", "Option<&u32>", "&mut [i32]"],
        &["*mut"],
    );
}

/// Slice q = Slice p with type cast: both use .offset() → both Slice.
/// p is c_int, q is c_uint. Same-size numerics → bytemuck::cast_slice_mut.
/// Conversion: slice_from_slice (bytemuck branch).
#[test]
fn test_slice_eq_slice_bytemuck() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut arr: [libc::c_int; 10] = [0; 10];
    let mut p: *mut libc::c_int = arr.as_mut_ptr();
    *p.offset(0 as isize) = 10 as libc::c_int;
    *p.offset(1 as isize) = 20 as libc::c_int;
    let mut q: *mut libc::c_uint = p as *mut libc::c_uint;
    *q.offset(0 as isize) = 30 as libc::c_uint;
    return *q.offset(1 as isize) as libc::c_int;
}
"#,
        &["bytemuck::cast_slice_mut", "&mut [u32]", "&mut [i32]"],
        &["*mut"],
    );
}

// ===== Non-bytemuck type cast tests =====
// For raw_from_*, opt_ref_from_raw, slice_from_raw: any different types trigger
// the cast branch (no bytemuck path exists). Uses c_int vs c_short.
// For opt_ref_from_opt_ref, opt_ref_from_slice: different-size numerics
// (c_int vs c_short) fail same_size → non-bytemuck else branch.
// For slice_from_slice: at least one non-numeric type needed (struct Pair)
// since all numerics go to bytemuck regardless of size.

/// Raw q = OptRef p, with type cast. q demoted via separate overlapping
/// borrow on y, then reassigned from OptRef p.
/// Conversion: raw_from_opt_ref (need_cast branch).
#[test]
fn test_raw_eq_ref_cast() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut y: libc::c_short = 0 as libc::c_short;
    let mut p: *mut libc::c_int = &mut x;
    *p = 10 as libc::c_int;
    let mut q: *mut libc::c_short = &mut y;
    let mut s: *mut libc::c_short = &mut y;
    *q = 1 as libc::c_short;
    *s = 2 as libc::c_short;
    q = p as *mut libc::c_short;
    return *q as libc::c_int;
}
"#,
        &["q = (p) as *mut i32 as *mut i16", "let mut p: &mut i32"],
        &["bytemuck"],
    );
}

/// Raw q = Slice p, with type cast. q demoted via separate overlapping
/// borrow on y, then reassigned from Slice p.
/// Conversion: raw_from_slice (need_cast branch).
#[test]
fn test_raw_eq_slice_cast() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut arr: [libc::c_int; 10] = [0; 10];
    let mut y: libc::c_short = 0 as libc::c_short;
    let mut p: *mut libc::c_int = arr.as_mut_ptr();
    *p.offset(0 as isize) = 10 as libc::c_int;
    *p.offset(1 as isize) = 20 as libc::c_int;
    let mut q: *mut libc::c_short = &mut y;
    let mut s: *mut libc::c_short = &mut y;
    *q = 1 as libc::c_short;
    *s = 2 as libc::c_short;
    q = p as *mut libc::c_short;
    return *q as libc::c_int;
}
"#,
        &["as_mut_ptr() as *mut _", "&mut [i32]"],
        &["bytemuck"],
    );
}

/// OptRef q = Raw p, with type cast. p has overlapping borrow conflict → Raw.
/// q = p with cast, used simply → OptRef.
/// Conversion: opt_ref_from_raw (need_cast branch).
#[test]
fn test_ref_eq_raw_cast() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut p: *mut libc::c_int = &mut x;
    let mut r: *mut libc::c_int = &mut x;
    *p = 10 as libc::c_int;
    *r = 20 as libc::c_int;
    let mut q: *mut libc::c_short = p as *mut libc::c_short;
    return *q as libc::c_int;
}
"#,
        &["as *const i16", ".as_ref()", "let mut q: &i16"],
        &["bytemuck"],
    );
}

#[test]
fn test_rewriter_wraps_raw_to_opt_ref_call_boundary_in_safe_context() {
    run_test(
        r#"
pub unsafe fn foo() -> i32 {
    let mut x: i32 = 42;
    let mut p: *mut i32 = &mut x;
    let mut r: *mut i32 = &mut x;
    *p = 10;
    *r = 20;
    let mut q: *mut i32 = p;
    *q
}
"#,
        &["let mut q: &i32", ".as_ref()"],
        &[],
    );
}

/// OptRef q = OptRef p, with type cast. Both promoted but p is c_int, q is c_short.
/// Different-size numerics → same_size fails → non-bytemuck cast.
/// Conversion: opt_ref_from_opt_ref (pointer-cast else branch).
#[test]
fn test_ref_eq_ref_cast() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut p: *mut libc::c_int = &mut x;
    *p = 10 as libc::c_int;
    let mut q: *mut libc::c_short = p as *mut libc::c_short;
    return *q as libc::c_int;
}
"#,
        &["as *const i16", "let mut q: &i16", "let mut p: &mut i32"],
        &["bytemuck"],
    );
}

/// OptRef q = Slice p, with type cast. p uses .offset() → Slice.
/// q = p (cast, no array ops) → OptRef. Different-size numerics → non-bytemuck cast.
/// Conversion: opt_ref_from_slice (pointer-cast else branch).
#[test]
fn test_ref_eq_slice_cast() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut arr: [libc::c_int; 10] = [0; 10];
    let mut p: *mut libc::c_int = arr.as_mut_ptr();
    *p.offset(0 as isize) = 10 as libc::c_int;
    *p.offset(1 as isize) = 20 as libc::c_int;
    let mut q: *mut libc::c_short = p as *mut libc::c_short;
    return *q as libc::c_int;
}
"#,
        &["as *const _ as *const _", ".first()", "&mut [i32]"],
        &["bytemuck"],
    );
}

/// Slice q = Raw p, with type cast. p has overlapping borrow conflict → Raw.
/// q = p with cast, uses .offset() → Slice.
/// Conversion: slice_from_raw (need_cast branch).
#[test]
fn test_slice_eq_raw_cast() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut p: *mut libc::c_int = &mut x;
    let mut r: *mut libc::c_int = &mut x;
    *p = 10 as libc::c_int;
    *r = 20 as libc::c_int;
    let mut q: *mut libc::c_short = p as *mut libc::c_short;
    *q.offset(0 as isize) = 30 as libc::c_short;
    return *q.offset(0 as isize) as libc::c_int;
}
"#,
        &["from_raw_parts_mut", "as *mut _", "&mut [i16]"],
        &["bytemuck"],
    );
}

/// Slice q = Slice p, with type cast. Both use .offset() → both Slice.
/// p is a bytemuck-derivable struct Pair, q is c_int, so the reinterpreted
/// slice view can use bytemuck instead of an open-ended raw-parts fallback.
/// Conversion: slice_from_slice (pointer-cast else branch).
#[test]
fn test_slice_eq_slice_cast() {
    run_test(
        r#"
use ::libc;
#[repr(C)]
pub struct Pair {
    pub a: libc::c_int,
    pub b: libc::c_int,
}
impl Copy for Pair {}
impl Clone for Pair {
    fn clone(&self) -> Self { *self }
}
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut arr: [Pair; 10] = [Pair { a: 0, b: 0 }; 10];
    let mut p: *mut Pair = arr.as_mut_ptr();
    (*p.offset(0 as isize)).a = 10 as libc::c_int;
    (*p.offset(1 as isize)).a = 20 as libc::c_int;
    let mut q: *mut libc::c_int = p as *mut libc::c_int;
    *q.offset(0 as isize) = 30 as libc::c_int;
    return *q.offset(1 as isize);
}
"#,
        &[
            "#[derive(bytemuck::Zeroable, bytemuck::Pod)]",
            "bytemuck::cast_slice_mut::<_, i32>",
            "&mut [i32]",
        ],
        &["from_raw_parts_mut", "1_000_000"],
    );
}

// ===== projected_expr tests: offset chain on an array base =====
// `arr.as_ptr().offset(a).offset(b)` must become one slice start `a + b`.
// One slice per offset, `[a..][b..]`, panics for a negative `b` even when
// `a + b` is in bounds.

/// The form the array-index rewrite emits for `*dest.offset(-1)`: a
/// pointee-preserving cast sits between the two offsets.
#[test]
fn test_array_offset_chain_with_same_type_cast_folds() {
    let code = r#"
use ::libc;
pub unsafe extern "C" fn foo(mut n: libc::c_int) -> libc::c_int {
    let mut path: [libc::c_char; 16] = [0; 16];
    let mut dest_idx: isize = n as isize;
    return *((path).as_ptr().offset(dest_idx) as *mut libc::c_char)
        .offset(-(1 as libc::c_int as isize)) as libc::c_int;
}
"#;
    let (s, _) = rewrite_with_config(code, &Config::default());
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    // the pretty-printer breaks lines inside the slice start
    let s = s.split_whitespace().collect::<Vec<_>>().join(" ");
    let folded = "((dest_idx) as isize).wrapping_add((-(1 as libc::c_int as isize)) as isize)";
    assert!(s.contains(folded), "{s}");
    assert!(!s.contains("(-(1 as libc::c_int as isize)) as usize"), "{s}");
    assert!(!s.contains("*mut"), "{s}");
}

/// The same chain as the target of a write and as a pointer value.
#[test]
fn test_array_offset_chain_folds_for_write_and_pointer_value() {
    let code = r#"
use ::libc;
pub unsafe extern "C" fn foo(mut i: libc::c_int) -> libc::c_int {
    let mut path: [libc::c_char; 16] = [0; 16];
    *path.as_mut_ptr().offset(i as isize).offset(-(1 as libc::c_int as isize)) =
        1 as libc::c_int as libc::c_char;
    let mut r: *mut libc::c_char =
        path.as_mut_ptr().offset(i as isize).offset(-(1 as libc::c_int as isize));
    *r = 2 as libc::c_int as libc::c_char;
    return path[0 as libc::c_int as usize] as libc::c_int;
}
"#;
    let (s, _) = rewrite_with_config(code, &Config::default());
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    // the pretty-printer breaks lines inside the slice start
    let s = s.split_whitespace().collect::<Vec<_>>().join(" ");
    let folded = "((i as isize) as isize).wrapping_add((-(1 as libc::c_int as isize)) as isize)";
    assert_eq!(s.matches(folded).count(), 2, "{s}");
    assert!(!s.contains("(-(1 as libc::c_int as isize)) as usize"), "{s}");
}

/// A single offset on an array base keeps its form.
#[test]
fn test_array_single_offset_is_unchanged() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo(mut i: libc::c_int) -> libc::c_int {
    let mut path: [libc::c_char; 16] = [0; 16];
    return *path.as_mut_ptr().offset(i as isize) as libc::c_int;
}
"#,
        &["(&(path))[(i as isize) as usize..]"],
        &["wrapping_add"],
    );
}

// ===== projected_expr tests: offset and cast projections on Slice base =====
// When the RHS is `p.offset(n)` or `(p as *mut T).offset(n)` and p is Slice,
// projected_expr transforms the projections before passing to the conversion
// function. Offset becomes `[(n) as usize..]`; non-usize cast calls
// slice_from_slice internally.

// --- Single offset ---

/// OptRef q = Slice p.offset(2): projected_expr transforms offset to
/// slice range `(p)[(2) as usize..]`, then opt_ref_from_slice → .first().
#[test]
fn test_ref_eq_slice_offset() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut arr: [libc::c_int; 10] = [0; 10];
    let mut p: *mut libc::c_int = arr.as_mut_ptr();
    *p.offset(0 as isize) = 10 as libc::c_int;
    *p.offset(1 as isize) = 20 as libc::c_int;
    let mut q: *mut libc::c_int = p.offset(2 as isize);
    return *q;
}
"#,
        &["as usize..]", ".first()", "Option<&i32>"],
        &["*mut"],
    );
}

/// Slice q = Slice p.offset(2): projected_expr transforms offset to
/// slice range, then slice_from_slice → &mut(...).
#[test]
fn test_slice_eq_slice_offset() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut arr: [libc::c_int; 10] = [0; 10];
    let mut p: *mut libc::c_int = arr.as_mut_ptr();
    *p.offset(0 as isize) = 10 as libc::c_int;
    *p.offset(1 as isize) = 20 as libc::c_int;
    let mut q: *mut libc::c_int = p.offset(2 as isize);
    *q.offset(0 as isize) = 30 as libc::c_int;
    return *q.offset(0 as isize);
}
"#,
        &["as usize..]", "&mut [i32]"],
        &["*mut"],
    );
}

// --- Multiple offsets ---

/// OptRef q = Slice p.offset(2).offset(1): projected_expr chains two
/// offset projections into nested slice ranges.
#[test]
fn test_ref_eq_slice_multi_offset() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut arr: [libc::c_int; 10] = [0; 10];
    let mut p: *mut libc::c_int = arr.as_mut_ptr();
    *p.offset(0 as isize) = 10 as libc::c_int;
    *p.offset(1 as isize) = 20 as libc::c_int;
    let mut q: *mut libc::c_int = p.offset(2 as isize).offset(1 as isize);
    return *q;
}
"#,
        &[
            "(2 as isize) as usize..]",
            "(1 as isize) as usize..]",
            ".first()",
        ],
        &["*mut"],
    );
}

/// Slice q = Slice p.offset(2).offset(1): projected_expr chains two
/// offset projections, then slice_from_slice → &mut(...).
#[test]
fn test_slice_eq_slice_multi_offset() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut arr: [libc::c_int; 10] = [0; 10];
    let mut p: *mut libc::c_int = arr.as_mut_ptr();
    *p.offset(0 as isize) = 10 as libc::c_int;
    *p.offset(1 as isize) = 20 as libc::c_int;
    let mut q: *mut libc::c_int = p.offset(2 as isize).offset(1 as isize);
    *q.offset(0 as isize) = 30 as libc::c_int;
    return *q.offset(0 as isize);
}
"#,
        &[
            "(2 as isize) as usize..]",
            "(1 as isize) as usize..]",
            "&mut [i32]",
        ],
        &["*mut"],
    );
}

// ===== addr_of tests: RHS is `&mut x` (taking address of a local variable) =====
// The `addr_of` branch handles RHS expressions of the form `&mut x`.
// 3 PtrKind contexts (Raw, OptRef, Slice) × 2-3 sub-cases (need_cast, ty_updated).

// --- Raw context ---

/// addr_of with Raw context, no cast: overlapping borrows on x demote both
/// pointers to Raw. Output: `&raw mut (x)`.
#[test]
fn test_addr_of_raw() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut p: *mut libc::c_int = &mut x;
    let mut r: *mut libc::c_int = &mut x;
    *p = 10 as libc::c_int;
    *r = 20 as libc::c_int;
    return *p;
}
"#,
        &["&raw mut"],
        &["Some(", "slice::from"],
    );
}

/// addr_of with Raw context, with cast: overlapping borrows + type cast.
/// Output: `&raw mut (x) as *mut i16`.
#[test]
fn test_addr_of_raw_cast() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut p: *mut libc::c_short = &mut x as *mut libc::c_int as *mut libc::c_short;
    let mut r: *mut libc::c_short = &mut x as *mut libc::c_int as *mut libc::c_short;
    *p = 10 as libc::c_short;
    *r = 20 as libc::c_short;
    return *p as libc::c_int;
}
"#,
        &["&raw mut", "as *mut i16"],
        &["Some("],
    );
}

// --- OptRef context ---

/// addr_of with OptRef context, no cast: simple `&mut x` usage, no conflicts.
/// Output: `Some(&mut (x))`.
#[test]
fn test_addr_of_ref() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut p: *mut libc::c_int = &mut x;
    *p = 10 as libc::c_int;
    return *p;
}
"#,
        &["let mut p: &mut i32", "Some(&mut"],
        &["*mut", "bytemuck"],
    );
}

/// addr_of with OptRef context, bytemuck cast: same-size numerics (c_int vs c_uint).
/// p is read-only so m=false → `Some(bytemuck::cast_ref::<_, u32>(&(x)))`.
#[test]
fn test_addr_of_ref_bytemuck() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut p: *mut libc::c_uint = &mut x as *mut libc::c_int as *mut libc::c_uint;
    return *p as libc::c_int;
}
"#,
        &["bytemuck::cast_ref", "let mut p: &u32"],
        &["*mut"],
    );
}

/// addr_of with OptRef context, non-bytemuck cast: different-size numerics
/// (c_int vs c_short). p is read-only so m=false → `Some(&*(&raw const (x) as *const i16))`.
#[test]
fn test_addr_of_ref_cast() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut p: *mut libc::c_short = &mut x as *mut libc::c_int as *mut libc::c_short;
    return *p as libc::c_int;
}
"#,
        &["&raw const", "as *const i16", "Some("],
        &["bytemuck"],
    );
}

// --- Slice context ---

/// addr_of with Slice context, no cast: `&mut x` with .offset() usage gives
/// p array_pointer status → Slice. Output: `std::slice::from_mut(&mut (x))`.
#[test]
fn test_addr_of_slice() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut p: *mut libc::c_int = &mut x;
    *p.offset(0 as isize) = 10 as libc::c_int;
    return *p.offset(0 as isize);
}
"#,
        &["slice::from_mut", "&mut [i32]"],
        &["*mut", "bytemuck"],
    );
}

/// addr_of with Slice context, bytemuck cast: same-size numerics (c_int vs c_uint)
/// with .offset() usage. Output: `std::slice::from_mut(bytemuck::cast_mut(&mut (x)))`.
#[test]
fn test_addr_of_slice_bytemuck() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut p: *mut libc::c_uint = &mut x as *mut libc::c_int as *mut libc::c_uint;
    *p.offset(0 as isize) = 10 as libc::c_uint;
    return *p.offset(0 as isize) as libc::c_int;
}
"#,
        &["bytemuck::cast_mut", "slice::from_mut", "&mut [u32]"],
        &["*mut"],
    );
}

/// addr_of with Slice context, non-bytemuck cast: different-size numerics
/// (c_int vs c_short) with .offset() usage.
/// Output: `std::slice::from_raw_parts_mut(&raw mut (x) as *mut _, 1_000_000)`.
#[test]
fn test_addr_of_slice_cast() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut p: *mut libc::c_short = &mut x as *mut libc::c_int as *mut libc::c_short;
    *p.offset(0 as isize) = 10 as libc::c_short;
    return *p.offset(0 as isize) as libc::c_int;
}
"#,
        &["from_raw_parts_mut", "&raw mut", "&mut [i16]"],
        &["bytemuck"],
    );
}

#[test]
fn test_addr_of_fixed_array_slice_cast_uses_bytemuck() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut arr: [libc::c_int; 10] = [0; 10];
    let mut p: *mut libc::c_short = &mut arr as *mut [libc::c_int; 10] as *mut libc::c_short;
    *p.offset(0 as isize) = 10 as libc::c_short;
    *p.offset(1 as isize) = 20 as libc::c_short;
    return *p.offset(0 as isize) as libc::c_int;
}
"#,
        &["bytemuck::cast_slice_mut::<_, i16>", "&mut [i16]"],
        &["from_raw_parts_mut", "1_000_000", "&raw mut"],
    );
}

// --- Non-usize cast + offset ---

/// OptRef q = Slice (p as *mut c_uint).offset(2): projected_expr first
/// applies cast via slice_from_slice (bytemuck for same-size numerics),
/// then offset → `(bytemuck::cast_slice(p))[(2) as usize..]`.
#[test]
fn test_ref_eq_slice_cast_offset() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut arr: [libc::c_int; 10] = [0; 10];
    let mut p: *mut libc::c_int = arr.as_mut_ptr();
    *p.offset(0 as isize) = 10 as libc::c_int;
    *p.offset(1 as isize) = 20 as libc::c_int;
    let mut q: *mut libc::c_uint = (p as *mut libc::c_uint).offset(2 as isize);
    return *q as libc::c_int;
}
"#,
        &[
            "bytemuck::cast_slice",
            "as usize..]",
            ".first()",
            "Option<&u32>",
        ],
        &["*mut"],
    );
}

/// Slice q = Slice (p as *mut c_uint).offset(2): projected_expr first
/// applies cast via slice_from_slice (bytemuck), then offset →
/// `(bytemuck::cast_slice_mut(p))[(2) as usize..]`.
#[test]
fn test_slice_eq_slice_cast_offset() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut arr: [libc::c_int; 10] = [0; 10];
    let mut p: *mut libc::c_int = arr.as_mut_ptr();
    *p.offset(0 as isize) = 10 as libc::c_int;
    *p.offset(1 as isize) = 20 as libc::c_int;
    let mut q: *mut libc::c_uint = (p as *mut libc::c_uint).offset(2 as isize);
    *q.offset(0 as isize) = 30 as libc::c_uint;
    return *q.offset(0 as isize) as libc::c_int;
}
"#,
        &["bytemuck::cast_slice_mut", "as usize..]", "&mut [u32]"],
        &["*mut"],
    );
}

// ===== visit_expr code path tests =====

/// Binary pointer comparison (ExprKind::Binary with comparison ops on pointer-typed operands).
/// Both sides are transformed as PtrKind::Raw — OptRef pointers get converted via
/// `map_or(null_mut, ...)` for the comparison.
#[test]
fn test_ptr_comparison() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut y: libc::c_int = 43 as libc::c_int;
    let mut p: *mut libc::c_int = &mut x;
    let mut q: *mut libc::c_int = &mut y;
    *p = 10 as libc::c_int;
    *q = 20 as libc::c_int;
    if p == q { return 1 as libc::c_int; }
    return 0 as libc::c_int;
}
"#,
        &["let mut p: &mut i32", "as *mut i32 =="],
        &[],
    );
}

/// Function call with pointer argument — local function, sig_decs lookup succeeds.
/// bar's parameter is proven non-null and the call site unwraps p accordingly.
#[test]
fn test_ptr_call_arg() {
    run_test(
        r#"
use ::libc;
unsafe fn bar(p: *mut libc::c_int) -> libc::c_int { return *p; }
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut p: *mut libc::c_int = &mut x;
    *p = 10 as libc::c_int;
    return bar(p);
}
"#,
        &["fn bar(p: &i32)", "bar((Some(&*(p))).unwrap())"],
        &[],
    );
}

/// `.is_null()` on OptRef pointer → `.is_none()`.
#[test]
fn test_is_null_ref() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut p: *mut libc::c_int = &mut x;
    *p = 10 as libc::c_int;
    if p.is_null() { return 0 as libc::c_int; }
    return *p;
}
"#,
        &["if false", "let mut p: &mut i32"],
        &["is_null", "is_none"],
    );
}

/// `.is_null()` on Slice pointer → `.is_empty()`.
#[test]
fn test_is_null_slice() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut p: *mut libc::c_int = &mut x;
    *p.offset(0 as isize) = 10 as libc::c_int;
    if p.is_null() { return 0 as libc::c_int; }
    return *p.offset(0 as isize);
}
"#,
        &["is_empty", "&mut [i32]"],
        &["is_null"],
    );
}

/// a cast around a projected slice pointer must not hide its promoted base
/// from null-check rewriting.
#[test]
fn test_is_null_projected_cast_slice() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut values: [libc::c_int; 4] = [0; 4];
    let mut p: *mut libc::c_int = values.as_mut_ptr();
    *p.offset(1 as isize) = 10 as libc::c_int;
    if !((p.offset(1 as isize) as *mut libc::c_int).is_null()) {
        return *p.offset(1 as isize);
    }
    return 0 as libc::c_int;
}
"#,
        &["&mut [i32]", "is_empty"],
        &["is_null", ").offset(1 as isize) as *mut i32"],
    );
}

#[test]
fn test_address_taken_pointer_field_stays_raw_for_nested_pointer_parameter() {
    run_test(
        r#"
pub struct Context {
    pub next: *const u8,
}

unsafe fn advance(next: *mut *const u8) {
    *next = (*next).offset(1);
}

pub unsafe fn read(context: *mut Context) -> u8 {
    let before = *(*context).next;
    advance(&mut (*context).next);
    before + *(*context).next
}
"#,
        &["pub next: *const u8", "&raw mut (context.next)"],
        &[
            "pub next: &[u8]",
            "pub next: crate::slice_cursor::SliceCursor",
        ],
    );
}

#[test]
fn test_pointer_fields_stay_raw_across_nominal_struct_pointer_cast() {
    run_test(
        r#"
#[repr(C)]
pub struct Number {
    pub len: usize,
    pub data: *mut u32,
}

#[repr(C)]
pub struct AllocatorNumber {
    pub len: usize,
    pub data: *mut u32,
}

unsafe fn reserve(number: *mut AllocatorNumber) {
    (*number).len = 1;
}

pub unsafe fn set(number: *mut Number) {
    reserve(number as *mut AllocatorNumber);
    *(*number).data = 7;
}
"#,
        &["pub data: *mut u32"],
        &["pub data: Option<&mut u32>", "pub data: &mut [u32]"],
    );
}

/// Return statement with raw pointer return type — p is internally OptRef
/// but the function returns `*mut c_int`, so the return coerces p to Raw.
#[test]
fn test_return_raw_ptr() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> *mut libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut p: *mut libc::c_int = &mut x;
    *p = 10 as libc::c_int;
    return p;
}
"#,
        &["&raw mut"],
        &["Option<", "&mut ["],
    );
}

/// Tuple return with a pointer element: p is promoted to Option<&mut>,
/// and the return expression must coerce the tuple element back to raw.
#[test]
fn test_return_tuple_with_ptr() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> (libc::c_int, *mut libc::c_int) {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut p: *mut libc::c_int = &mut x;
    *p = 10 as libc::c_int;
    return (0 as libc::c_int, p);
}
"#,
        &["let mut p: &mut i32", "(p) as *mut i32"],
        &[],
    );
}

#[test]
fn test_outparam_tuple_result_keeps_forced_raw_call_result_mutability() {
    run_test(
        r#"
extern "C" {
    fn printf(__format: *const core::ffi::c_char, ...) -> core::ffi::c_int;
    fn snprintf(
        __s: *mut core::ffi::c_char,
        __maxlen: usize,
        __format: *const core::ffi::c_char,
        ...
    ) -> core::ffi::c_int;
    fn malloc(__size: usize) -> *mut core::ffi::c_void;
    fn free(__ptr: *mut core::ffi::c_void);
    fn strcmp(__s1: *const core::ffi::c_char, __s2: *const core::ffi::c_char)
        -> core::ffi::c_int;
}

pub unsafe fn create_result_string(
    mut op: *const core::ffi::c_char,
    mut val: core::ffi::c_int,
) -> *mut core::ffi::c_char {
    let mut str: *mut core::ffi::c_char = malloc(64usize) as *mut core::ffi::c_char;
    if str.is_null() {
        return 0 as *mut core::ffi::c_char;
    }
    snprintf(
        str,
        64usize,
        b"Operation: %s, Value: %d\0" as *const u8 as *const core::ffi::c_char,
        op,
        val,
    );
    return str;
}

pub unsafe fn multiply_with_log(
    mut a: core::ffi::c_int,
    mut b: core::ffi::c_int,
) -> (core::ffi::c_int, *mut i8) {
    let mut log_msg___v: *mut i8 = 0 as *mut _;
    log_msg___v =
        create_result_string(b"multiply\0" as *const u8 as *const core::ffi::c_char, a * b);
    if (log_msg___v).is_null() {
        return (0 as core::ffi::c_int, log_msg___v);
    }
    return (a * b, log_msg___v);
}

pub unsafe fn complexmode(
    mut value1: core::ffi::c_int,
    mut value2: core::ffi::c_int,
) -> core::ffi::c_int {
    let mut result: core::ffi::c_int = 0;
    let mut log_message: *mut core::ffi::c_char = 0 as *mut core::ffi::c_char;
    result = {
        let rv___t = multiply_with_log(value1, value2);
        *(&mut log_message) = rv___t.1;
        rv___t.0
    };
    if log_message.is_null()
        || strcmp(log_message, b"\0" as *const u8 as *const core::ffi::c_char) == 0
    {
        printf(b"Log message creation failed\n\0" as *const u8 as *const core::ffi::c_char);
    } else {
        printf(
            b"Mode 2: %s\n\0" as *const u8 as *const core::ffi::c_char,
            log_message,
        );
        free(log_message as *mut core::ffi::c_void);
    }
    result
}
"#,
        &[
            "let mut log_msg___v: *mut i8",
            "let mut log_message: *mut i8",
            "Some(&mut log_message).unwrap() = rv___t.1",
        ],
        &["let mut log_msg___v: *const i8", "let mut log_message: &"],
    );
}

/// Slice deref fallback: `*p` on a Slice variable without offset → `(p)[0]`.
/// When p is Slice but deref doesn't match the `&arr[start..]` pattern,
/// the else branch at line 296 produces `(*p)[0]`.
#[test]
fn test_deref_slice_no_offset() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut arr: [libc::c_int; 10] = [0; 10];
    let mut p: *mut libc::c_int = arr.as_mut_ptr();
    *p.offset(1 as isize) = 10 as libc::c_int;
    *p = 20 as libc::c_int;
    return *p;
}
"#,
        &["[0]", "&mut [i32]"],
        &["*mut"],
    );
}

// ===== transform_ptr code path tests: null literal, if-else, block, cast_int =====

/// Null literal (`0 as *mut T`) assigned to OptRef pointer → `None`.
/// Exercises the `is_zero() + PtrCtx::Rhs(OptRef)` branch.
#[test]
fn test_null_ptr_opt_ref() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut p: *mut libc::c_int = &mut x;
    *p = 10 as libc::c_int;
    p = 0 as *mut libc::c_int;
    return if p.is_null() { 0 as libc::c_int } else { 1 as libc::c_int };
}
"#,
        &["None", "Option<&mut i32>"],
        &["null_mut"],
    );
}

/// Null literal (`0 as *mut T`) assigned to Slice pointer → `&mut []`.
/// Exercises the `is_zero() + PtrCtx::Rhs(Slice)` branch.
#[test]
fn test_null_ptr_slice() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut arr: [libc::c_int; 10] = [0; 10];
    let mut p: *mut libc::c_int = arr.as_mut_ptr();
    *p.offset(0 as isize) = 10 as libc::c_int;
    p = 0 as *mut libc::c_int;
    return 0 as libc::c_int;
}
"#,
        &["&mut []", "&mut [i32]"],
        &["null_mut"],
    );
}

/// Null constructors assigned to SliceCursor pointers should use the matching
/// empty cursor type, not raw/null or a nonexistent cursor reference type.
#[test]
fn test_null_ptr_constructor_slice_cursor() {
    let config = Config::default();
    let (s, _) = rewrite_with_config(
        r#"
use ::libc;
pub unsafe extern "C" fn mut_cursor() -> libc::c_int {
    let mut arr: [libc::c_int; 4] = [0; 4];
    let mut p: *mut libc::c_int = arr.as_mut_ptr().offset(2);
    *p.offset(-1) = 10 as libc::c_int;
    p = std::ptr::null_mut();
    return 0 as libc::c_int;
}

pub unsafe extern "C" fn shared_cursor() -> libc::c_int {
    let arr: [libc::c_int; 4] = [1; 4];
    let mut p: *const libc::c_int = arr.as_ptr().offset(2);
    let v = *p.offset(-1);
    p = std::ptr::null();
    return v;
}
"#,
        &config,
    );

    assert!(
        s.contains("crate::slice_cursor::SliceCursorMut::empty()"),
        "Expected mutable null constructor to use SliceCursorMut::empty():\n{s}"
    );
    assert!(
        s.contains("crate::slice_cursor::SliceCursor::empty()"),
        "Expected shared null constructor to use SliceCursor::empty():\n{s}"
    );
    assert!(
        !s.contains("SliceCursorRef::empty()"),
        "Expected no nonexistent SliceCursorRef constructor:\n{s}"
    );
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
}

/// Null literal (`0 as *mut T`) assigned to Raw pointer → `std::ptr::null_mut()`.
/// Exercises the `is_zero() + PtrCtx::Rhs(Raw)` branch.
#[test]
fn test_null_ptr_raw() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut p: *mut libc::c_int = &mut x;
    let mut r: *mut libc::c_int = &mut x;
    *p = 10 as libc::c_int;
    *r = 20 as libc::c_int;
    p = 0 as *mut libc::c_int;
    return *r;
}
"#,
        &["null_mut"],
        &["None"],
    );
}

/// Dereference of null literal: `*(0 as *mut T)`.
/// Exercises the `is_zero() + PtrCtx::Deref` branch, which returns `PtrKind::Raw(m)`
/// and leaves the expression unchanged. The result is a raw deref that passes through.
#[test]
fn test_deref_null() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = *(0 as *mut libc::c_int);
    return x;
}
"#,
        &["*(0"],
        &["Option<", "&mut ["],
    );
}

/// If-else (ternary) pointer expression: `p = if cond { &mut x } else { &mut y }`.
/// Exercises the `ExprKind::If` branch in `transform_ptr` — both branches
/// are recursively transformed.
#[test]
fn test_if_else_ptr() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut y: libc::c_int = 43 as libc::c_int;
    let mut cond: libc::c_int = 1 as libc::c_int;
    let mut p: *mut libc::c_int = if cond != 0 { &mut x } else { &mut y };
    *p = 10 as libc::c_int;
    return *p;
}
"#,
        &["let mut p: &mut i32", "Some(&mut"],
        &["*mut"],
    );
}

/// Block-wrapped pointer expression: `p = { &mut x }`.
/// Exercises the `ExprKind::Block` branch in `transform_ptr` — the inner
/// expression is recursively transformed.
#[test]
fn test_block_ptr() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut p: *mut libc::c_int = { &mut x };
    *p = 10 as libc::c_int;
    return *p;
}
"#,
        &["let mut p: &mut i32", "Some(&mut"],
        &["*mut"],
    );
}

/// Integer-to-pointer cast via usize bitwise op: `q = (p as usize | 0) as *mut c_int`.
/// Exercises the `cast_int` branch in `transform_ptr` — the Binary expression
/// prevents `unwrap_cast_and_paren` from stripping the usize cast, so `ptr_expr`
/// sees a Cast to usize and sets `cast_int = true`. q must be Raw (overlapping
/// borrow) to match `PtrCtx::Rhs(Raw)`. Uses `|` (not `+`) since `projected_expr`
/// only handles `BitAnd`/`BitOr` for `IntegerBinOp`.
#[test]
fn test_cast_int_ptr() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut y: libc::c_int = 43 as libc::c_int;
    let mut q: *mut libc::c_int = &mut y;
    let mut s: *mut libc::c_int = &mut y;
    *q = 1 as libc::c_int;
    *s = 2 as libc::c_int;
    let mut p: *mut libc::c_int = &mut x;
    *p = 10 as libc::c_int;
    q = (p as usize | 0 as usize) as *mut libc::c_int;
    return *q;
}
"#,
        &["as usize"],
        &[],
    );
}

/// Round trip through `wrapping_add` (`PtrExprProj::IntegerOp`): the inner
/// `p as usize` is also visited by the integer-cast arm of `visit_expr`, but
/// the round-trip rewrite must still convert `p` only once.
#[test]
fn test_cast_int_ptr_wrapping_add() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut y: libc::c_int = 43 as libc::c_int;
    let mut q: *mut libc::c_int = &mut y;
    let mut s: *mut libc::c_int = &mut y;
    *q = 1 as libc::c_int;
    *s = 2 as libc::c_int;
    let mut p: *mut libc::c_int = &mut x;
    *p = 10 as libc::c_int;
    q = (p as usize).wrapping_add(0 as usize) as *mut libc::c_int;
    return *q;
}
"#,
        &[
            "let mut p: &mut i32",
            "(((p) as *mut i32) as usize).wrapping_add(",
        ],
        &["as *mut i32) as *mut i32"],
    );
}

/// Pointer-to-integer cast whose result stays an integer: a `&mut` param is
/// turned back into a raw pointer before the cast (E0606 otherwise).
#[test]
fn test_ptr_to_int_cast_ref_param() {
    run_test(
        r#"
pub unsafe fn bump(mut p: *mut i32) -> usize {
    *p += 1;
    p as usize
}
"#,
        &["mut p: &mut i32", "(p) as *mut i32 as usize"],
        &[],
    );
}

/// Same for a slice param: the address comes from `.as_mut_ptr()`.
#[test]
fn test_ptr_to_int_cast_slice_param() {
    run_test(
        r#"
pub unsafe fn clear(mut p: *mut i32) -> usize {
    *p.offset(1 as isize) = 0;
    p as usize
}
"#,
        &[".as_mut_ptr() as usize"],
        &[],
    );
}

/// Pointer-to-pointer cast before the integer cast: `p as *mut u8 as usize`.
#[test]
fn test_ptr_to_int_cast_chain() {
    run_test(
        r#"
pub unsafe fn bump(mut p: *mut i32) -> usize {
    *p += 1;
    p as *mut u8 as usize
}
"#,
        &["mut p: &mut i32", "as *mut u8 as usize"],
        &[],
    );
}

/// Signed and C integer targets.
#[test]
fn test_ptr_to_int_cast_isize_c_ulong() {
    run_test(
        r#"
use ::libc;
pub unsafe fn addr(mut p: *mut i32) -> libc::c_ulong {
    *p += 1;
    (p as isize as libc::c_ulong).wrapping_add(p as libc::c_ulong)
}
"#,
        &[
            "mut p: &mut i32",
            "as *mut i32 as isize",
            "as *mut i32 as libc::c_ulong",
        ],
        &[],
    );
}

/// A byte buffer passed as `p as *mut u16`: a `&mut [u16]` parameter would need
/// a `bytemuck` cast that panics on misaligned addresses, so it stays raw.
#[test]
fn test_upcast_call_arg_keeps_param_raw() {
    run_test(
        r#"
pub unsafe fn copy_be16(mut pdest: *mut u16, mut psource: *mut u16) {
    let mut source: *mut u8 = psource as *mut u8;
    let mut dest: *mut u8 = pdest as *mut u8;
    *dest.offset(0) = *source.offset(1);
    *dest.offset(1) = *source.offset(0);
}
pub unsafe fn put(mut buf: *mut u8, mut v: u16) {
    let mut p: *mut u8 = buf;
    *p = 1;
    p = p.offset(1);
    copy_be16(p as *mut u16, &mut v as *mut u16);
}
"#,
        &["mut pdest: *mut u16"],
        &["cast_slice_mut::<_, u16>"],
    );
}

#[test]
fn test_same_align_cast_call_arg_still_promoted() {
    run_test(
        r#"
pub unsafe fn inc(mut p: *mut u32) {
    *p = (*p).wrapping_add(1);
}
pub unsafe fn f() -> i32 {
    let mut x: i32 = 0;
    inc(&mut x as *mut i32 as *mut u32);
    x
}
"#,
        &["mut p: &mut u32"],
        &[],
    );
}

#[test]
fn test_downcast_call_arg_still_promoted() {
    run_test(
        r#"
pub unsafe fn second(mut p: *mut u8) -> u8 {
    *p.offset(1)
}
pub unsafe fn g(mut buf: *mut u32) -> u8 {
    *buf = 7;
    second(buf as *mut u8)
}
"#,
        &["mut p: &[u8]"],
        &[],
    );
}

#[test]
fn test_void_ptr_cast_call_arg_not_demoted() {
    run_test(
        r#"
use ::libc;
pub unsafe fn get16(mut p: *mut u16) -> u16 {
    *p
}
pub unsafe fn h(mut v: *mut libc::c_void) -> u16 {
    get16(v as *mut u16)
}
"#,
        &["mut p: &u16"],
        &[],
    );
}

// ===== as_ptr + Raw context tests (lines 549-565) =====

/// as_ptr + Raw, no cast: overlapping borrows from `.as_mut_ptr()` demote both
/// to Raw. Same types → `!need_cast`. Output: `(arr).as_mut_ptr()`.
#[test]
fn test_as_ptr_raw_no_cast() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut arr: [libc::c_int; 10] = [0; 10];
    let mut p: *mut libc::c_int = arr.as_mut_ptr();
    let mut q: *mut libc::c_int = arr.as_mut_ptr();
    *p = 10 as libc::c_int;
    *q = 20 as libc::c_int;
    return *p;
}
"#,
        &["as_mut_ptr()"],
        &["Some(", "Option<"],
    );
}

/// as_ptr + Raw, with cast: overlapping borrows + type cast (c_int vs c_short).
/// Output: `(arr).as_mut_ptr() as *mut _`.
#[test]
fn test_as_ptr_raw_cast() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut arr: [libc::c_int; 10] = [0; 10];
    let mut p: *mut libc::c_short = arr.as_mut_ptr() as *mut libc::c_short;
    let mut q: *mut libc::c_short = arr.as_mut_ptr() as *mut libc::c_short;
    *p = 10 as libc::c_short;
    *q = 20 as libc::c_short;
    return *p as libc::c_int;
}
"#,
        &["as_mut_ptr()) as *mut _"],
        &["Some(", "Option<"],
    );
}

// ===== as_ptr + OptRef context tests (lines 567-599) =====

/// as_ptr + OptRef, no cast: single borrow from `.as_mut_ptr()`, no overlap,
/// no offset -> promoted to OptRef. Same types. Output uses `first_mut`.
#[test]
fn test_as_ptr_ref_no_cast() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut arr: [libc::c_int; 10] = [0; 10];
    let mut p: *mut libc::c_int = arr.as_mut_ptr();
    *p = 10 as libc::c_int;
    return *p;
}
"#,
        &["Option<&mut i32>", ".first_mut()"],
        &["bytemuck"],
    );
}

/// as_ptr + OptRef, bytemuck cast: single borrow, c_int vs c_uint (same-size numerics).
/// Output casts the safe array view and then uses `first_mut`.
#[test]
fn test_as_ptr_ref_bytemuck() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut arr: [libc::c_int; 10] = [0; 10];
    let mut p: *mut libc::c_uint = arr.as_mut_ptr() as *mut libc::c_uint;
    *p = 10 as libc::c_uint;
    return *p as libc::c_int;
}
"#,
        &[
            "Option<&mut u32>",
            "bytemuck::cast_slice_mut",
            ".first_mut()",
        ],
        &["from_raw_parts_mut"],
    );
}

/// as_ptr + OptRef, non-bytemuck cast: single borrow, c_int (4B) vs c_short (2B)
/// → different size → else branch. Output: `Some(&mut *(arr).as_mut_ptr() as *mut i16)`.
#[test]
fn test_as_ptr_ref_ptr_cast() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut arr: [libc::c_int; 10] = [0; 10];
    let mut p: *mut libc::c_short = arr.as_mut_ptr() as *mut libc::c_short;
    *p = 10 as libc::c_short;
    return *p as libc::c_int;
}
"#,
        &["Option<&mut i16>", ".as_mut()"],
        &["bytemuck"],
    );
}

// ===== as_ptr + Slice + need_cast tests (lines 616-637) =====

/// as_ptr + Slice, bytemuck cast: same-size numerics (c_int ↔ c_uint) with offset.
/// Output: `bytemuck::cast_slice_mut(&mut (arr))`.
#[test]
fn test_as_ptr_slice_bytemuck() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut arr: [libc::c_int; 10] = [0; 10];
    let mut p: *mut libc::c_uint = arr.as_mut_ptr() as *mut libc::c_uint;
    *p.offset(0 as isize) = 10 as libc::c_uint;
    *p.offset(1 as isize) = 20 as libc::c_uint;
    return *p.offset(0 as isize) as libc::c_int;
}
"#,
        &["bytemuck::cast_slice_mut", "&mut [u32]"],
        &["from_raw_parts_mut"],
    );
}

#[test]
fn test_as_ptr_call_arg_uses_safe_slice_view() {
    run_test(
        r#"
extern crate alloc;

pub unsafe fn consume(out: *mut i32, input: *const i32) {
    *out.offset(0) = *input.offset(0);
}

pub unsafe fn foo() -> i32 {
    let mut out = vec![0; 4];
    let input = [1, 2, 3, 4];
    consume(out.as_mut_ptr(), input.as_ptr());
    out[0]
}
"#,
        &["consume(&mut (out), &(input));"],
        &["from_raw_parts", "from_raw_parts_mut"],
    );
}

#[test]
fn test_as_ptr_from_vec_ref_uses_safe_slice_view() {
    run_test(
        r#"
pub unsafe fn foo() -> i32 {
    let mut alloca_allocations: Vec<Vec<u8>> = Vec::new();
    let mut data: *mut i32 = 0 as *mut i32;
    alloca_allocations.push(::std::vec::from_elem(
        0u8,
        10usize * ::core::mem::size_of::<i32>(),
    ));
    data = alloca_allocations.last_mut().unwrap().as_mut_ptr() as *mut i32;
    *data.offset(0) = 7;
    *data.offset(1) = 9;
    *data.offset(0)
}
"#,
        &[
            "let mut data: &mut [i32]",
            "bytemuck::cast_slice_mut",
            "alloca_allocations.last_mut().unwrap()",
        ],
        &["from_raw_parts_mut"],
    );
}

#[test]
fn test_as_ptr_deref_offset_uses_safe_slice_index() {
    run_test(
        r#"
extern crate alloc;

pub unsafe fn foo(idx: usize) -> i32 {
    let mut out = vec![0; 4];
    *out.as_mut_ptr().offset(idx as isize) = 7;
    out[idx]
}
"#,
        &["as usize..]))[0]"],
        &[".as_mut()", "from_raw_parts_mut"],
    );
}

#[test]
fn test_addr_of_scalar_byte_slice_uses_bytemuck_bytes_of() {
    run_test(
        r#"
pub type uint64_t = u64;

pub unsafe fn hash(mut key: uint64_t) -> u64 {
    let mut bytes: *const u8 = &mut key as *mut uint64_t as *mut u8;
    let mut hash = 0u64;
    let mut i = 0usize;
    while i < ::core::mem::size_of::<uint64_t>() {
        hash += *bytes.offset(i as isize) as u64;
        i += 1;
    }
    hash
}
"#,
        &["let mut bytes: &[u8] = bytemuck::bytes_of(&(key));"],
        &["from_raw_parts", "&raw const"],
    );
}

#[test]
fn test_addr_of_no_padding_struct_byte_slice_uses_bytemuck_bytes_of() {
    let code = r#"
#[repr(C)]
pub struct House {
    pub floors: i32,
    pub bedrooms: i32,
    pub bathrooms: f64,
}
impl Copy for House {}
impl Clone for House {
    fn clone(&self) -> Self { *self }
}

pub unsafe fn hash(mut house: House) -> u64 {
    let mut bytes: *const u8 = &mut house as *mut House as *mut u8;
    let mut hash = 0u64;
    let mut i = 0usize;
    while i < ::core::mem::size_of::<House>() {
        hash += *bytes.offset(i as isize) as u64;
        i += 1;
    }
    hash
}
"#;
    let (s, bytemuck) = rewrite_with_config(code, &Config::default());
    assert_eq!(bytemuck, BytemuckDependency::Derive);
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    for include in [
        "#[derive(bytemuck::NoUninit)]",
        "let mut bytes: &[u8] = bytemuck::bytes_of(&(house));",
    ] {
        assert!(s.contains(include), "Expected to find `{include}` in:\n{s}");
    }
    for exclude in ["from_raw_parts", "&raw const"] {
        assert!(
            !s.contains(exclude),
            "Expected not to find `{exclude}` in:\n{s}",
        );
    }
}

#[test]
fn test_addr_of_padded_struct_byte_slice_stays_raw_parts() {
    let code = r#"
#[repr(C)]
pub struct Padded {
    pub tag: u8,
    pub value: u32,
}
impl Copy for Padded {}
impl Clone for Padded {
    fn clone(&self) -> Self { *self }
}

pub unsafe fn hash(mut value: Padded) -> u64 {
    let mut bytes: *const u8 = &mut value as *mut Padded as *mut u8;
    let mut hash = 0u64;
    let mut i = 0usize;
    while i < ::core::mem::size_of::<Padded>() {
        hash += *bytes.offset(i as isize) as u64;
        i += 1;
    }
    hash
}
"#;
    let (s, bytemuck) = rewrite_with_config(code, &Config::default());
    assert_eq!(bytemuck, BytemuckDependency::None);
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(
        s.contains("from_raw_parts"),
        "Expected raw fallback in:\n{s}"
    );
    for exclude in ["bytemuck::bytes_of", "derive(bytemuck"] {
        assert!(
            !s.contains(exclude),
            "Expected not to find `{exclude}` in:\n{s}",
        );
    }
}

#[test]
fn test_array_field_ptr_arithmetic_uses_slice_suffix() {
    run_test(
        r#"
#[repr(C)]
pub struct Block {
    pub next: *mut Block,
    pub storage: [i8; 8],
}

#[repr(C)]
pub struct Arena {
    pub storage: *mut Block,
    pub remaining: usize,
}

pub unsafe fn alloc_from_block(a: *mut Arena, len: usize) -> i8 {
    let mut p: *mut i8 = (*(*a).storage).storage.as_mut_ptr().offset(
        ((*a).remaining as isize) - (len as isize),
    );
    *p = 1;
    *p.offset(1) = 2;
    *p.offset(1)
}
"#,
        &["let mut p: &mut [i8]", "&mut (&mut ((*a.storage).storage))"],
        &["from_raw_parts_mut", ".as_mut_ptr().offset"],
    );
}

#[test]
fn test_array_field_zero_offset_slice_arg_uses_slice_suffix() {
    run_test(
        r#"
#[repr(C)]
pub struct Info {
    pub addr: [u32; 8],
}

pub unsafe fn consume(addr: *mut u32) {
    *addr.offset(0) = 1;
    *addr.offset(1) = 2;
}

pub unsafe fn foo() {
    let mut info = Info { addr: [0; 8] };
    consume(info.addr.as_mut_ptr().offset(0));
}
"#,
        &["consume(&mut (info.addr)["],
        &["from_raw_parts_mut", ".addr.as_mut_ptr().offset"],
    );
}

#[test]
fn test_array_field_unsigned_offset_slice_arg_uses_slice_suffix() {
    run_test(
        r#"
#[repr(C)]
pub struct Info {
    pub addr: [u8; 16],
    pub pos: u32,
}

pub unsafe fn consume(addr: *mut u8) {
    *addr.offset(0) = 1;
    *addr.offset(1) = 2;
}

pub unsafe fn foo(info: *mut Info) {
    let pos = (*info).pos % 8;
    consume((*info).addr.as_mut_ptr().offset(pos as isize));
}
"#,
        &["consume(&mut (info.addr)[(pos as isize) as usize..]);"],
        &["from_raw_parts_mut", ".addr.as_mut_ptr().offset"],
    );
}

#[test]
fn test_array_field_c_int_arithmetic_offset_slice_arg_uses_slice_suffix() {
    run_test(
        r#"
#[repr(C)]
pub struct Md5 {
    pub buffer: [u8; 72],
}

pub unsafe fn unpack(d: *const u8) -> u32 {
    return *d.offset(0) as u32
        | ((*d.offset(1) as u32) << 8);
}

pub unsafe fn transform(m: *mut Md5) -> u32 {
    return unpack(
        &mut *(*m)
            .buffer
            .as_mut_ptr()
            .offset((10 as core::ffi::c_int * 4 as core::ffi::c_int) as isize),
    );
}
"#,
        &[
            "pub unsafe fn unpack(d: &[u8])",
            "unpack(&",
            "buffer)[",
            "10 as core::ffi::c_int",
            "4 as core::ffi::c_int",
            "as usize..])",
        ],
        &["from_raw_parts", ".buffer.as_mut_ptr().offset"],
    );
}

#[test]
fn test_raw_root_array_field_as_mut_ptr_slice_arg_uses_direct_borrow() {
    run_test(
        r#"
#[repr(C)]
pub struct Info {
    pub data: [i8; 4],
}

static mut SLOT: *mut Info = 0 as *mut Info;

pub unsafe fn consume(data: *const i8) -> i32 {
    *data.offset(0) as i32
}

pub unsafe fn foo() -> i32 {
    let info = SLOT;
    consume((*info).data.as_ptr())
}
"#,
        &["consume(&(&((*info).data))[..])"],
        &["from_raw_parts", ".data.as_ptr()"],
    );
}

#[test]
fn test_array_field_const_offset_raw_arg_uses_slice_suffix_ptr() {
    run_test(
        r#"
extern "C" {
    fn memset(dst: *mut core::ffi::c_void, c: i32, n: usize) -> *mut core::ffi::c_void;
}

#[repr(C)]
pub struct Ctx {
    pub ctr: [u8; 16],
}

pub unsafe fn foo() {
    let mut ctx = Ctx { ctr: [0; 16] };
    memset(ctx.ctr.as_mut_ptr().offset(12) as *mut _, 0, 4);
}
"#,
        &["&mut (ctx.ctr)[(12) as usize..]).as_mut_ptr()"],
        &[".ctr.as_mut_ptr().offset"],
    );
}

#[test]
fn test_array_field_unsigned_offset_raw_arg_uses_slice_suffix_ptr() {
    run_test(
        r#"
extern "C" {
    fn memcpy(dst: *mut core::ffi::c_void, src: *const core::ffi::c_void, n: usize)
        -> *mut core::ffi::c_void;
}

#[repr(C)]
pub struct Ctx {
    pub buffer: [u8; 16],
    pub buffer_pos: u64,
}

pub unsafe fn foo(n: usize) {
    let mut out = [0u8; 16];
    let mut ctx = Ctx {
        buffer: [0; 16],
        buffer_pos: 4,
    };
    memcpy(
        out.as_mut_ptr() as *mut _,
        ctx.buffer.as_mut_ptr().offset(ctx.buffer_pos as isize) as *const _,
        n,
    );
}
"#,
        &["&(ctx.buffer)[(ctx.buffer_pos as isize) as usize..]).as_ptr()"],
        &[".buffer.as_mut_ptr().offset"],
    );
}

/// as_ptr + Slice, bytemuck-derivable cast: struct array cast to c_int pointer.
#[test]
fn test_as_ptr_slice_reinterpretation_uses_bytemuck() {
    run_test(
        r#"
use ::libc;
#[repr(C)]
pub struct Pair {
    pub a: libc::c_int,
    pub b: libc::c_int,
}
impl Copy for Pair {}
impl Clone for Pair {
    fn clone(&self) -> Self { *self }
}
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut arr: [Pair; 10] = [Pair { a: 0, b: 0 }; 10];
    let mut p: *mut libc::c_int = arr.as_mut_ptr() as *mut libc::c_int;
    *p.offset(0 as isize) = 10 as libc::c_int;
    *p.offset(1 as isize) = 20 as libc::c_int;
    return *p.offset(0 as isize);
}
"#,
        &[
            "#[derive(bytemuck::Zeroable, bytemuck::Pod)]",
            "bytemuck::cast_slice_mut::<_, i32>",
            "&mut [i32]",
        ],
        &["from_raw_parts", "1_000_000"],
    );
}

#[test]
fn test_indexed_slice_reinterpretation_avoids_bytemuck_cast() {
    run_test(
        r#"
use ::libc;
#[repr(C)]
pub struct Header {
    pub a: libc::c_int,
    pub b: libc::c_int,
}
impl Copy for Header {}
impl Clone for Header {
    fn clone(&self) -> Self { *self }
}
#[repr(C)]
pub struct Chunk {
    pub a: libc::c_int,
    pub b: libc::c_int,
}
impl Copy for Chunk {}
impl Clone for Chunk {
    fn clone(&self) -> Self { *self }
}
pub unsafe extern "C" fn foo(data: *const Header) -> libc::c_int {
    let header: *const Header = data;
    let chunk: *const Chunk = header.offset(1 as isize) as *const Chunk;
    return (*chunk).a;
}
"#,
        &["first().map", "_x as *const _ as *const _"],
        &["bytemuck::cast_slice::<_, crate::Chunk>"],
    );
}

// ===== ByteStr tests (lines 700-732) =====

/// ByteStr + OptRef, u8: byte string literal used as `*const u8`, single deref
/// (no offset) → OptRef. `lhs_inner_ty == u8` → `.first()`.
#[test]
fn test_bytestr_opt_ref_u8() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut s: *const libc::c_uchar = b"hello\x00" as *const u8;
    return *s as libc::c_int;
}
"#,
        &[".first()"],
        &["*const", "bytemuck"],
    );
}

/// ByteStr + OptRef, numeric cast: byte string cast to `*const c_int`.
/// `lhs_inner_ty = i32` (numeric, not u8) → `bytemuck::cast_slice(...).first()`.
#[test]
fn test_bytestr_opt_ref_numeric() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut s: *const libc::c_int = b"hell" as *const u8 as *const libc::c_int;
    return *s;
}
"#,
        &["bytemuck::cast_slice", ".first()"],
        &["*const"],
    );
}

/// ByteStr + Slice, u8: byte string with offset → Slice. `lhs_inner_ty == u8`
/// → expression cloned.
#[test]
fn test_bytestr_slice_u8() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut s: *const libc::c_uchar = b"hello\x00" as *const u8;
    let a: libc::c_uchar = *s.offset(0 as isize);
    let b: libc::c_uchar = *s.offset(1 as isize);
    return (a as libc::c_int) + (b as libc::c_int);
}
"#,
        &["&[u8]"],
        &["*const", "bytemuck"],
    );
}

/// ByteStr + Slice, numeric cast: byte string cast to `*const c_int` with offset.
/// `lhs_inner_ty = i32` (not u8) → `bytemuck::cast_slice(...)`.
#[test]
fn test_bytestr_slice_numeric() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut s: *const libc::c_int = b"hellworl" as *const u8 as *const libc::c_int;
    let a: libc::c_int = *s.offset(0 as isize);
    let b: libc::c_int = *s.offset(1 as isize);
    return a + b;
}
"#,
        &["bytemuck::cast_slice"],
        &["*const"],
    );
}

#[test]
fn test_static_i8_bytestr_slice_uses_const_compatible_cast() {
    run_test(
        r#"
#[repr(C)]
pub struct Entry {
    pub name: *const i8,
}

impl Copy for Entry {}
impl Clone for Entry {
    fn clone(&self) -> Self { *self }
}

static mut ENTRIES: [Entry; 1] = [Entry {
    name: b"name\0" as *const u8 as *const i8,
}];

pub unsafe fn read_name() -> i8 {
    let entry = ENTRIES[0];
    *entry.name.offset(0) + *entry.name.offset(1)
}
"#,
        &["std::slice::from_raw_parts", "*const i8"],
        &["bytemuck::cast_slice"],
    );
}

#[test]
fn test_mutable_bytestr_argument_uses_writable_copy() {
    run_test(
        r#"
pub unsafe fn overwrite(p: *mut i8) {
    *p.offset(0) = b'X' as i8;
    *p.offset(1) = b'Y' as i8;
}
pub unsafe fn caller() {
    overwrite(b"ab\0" as *const u8 as *const i8 as *mut i8);
}
"#,
        &["Box::leak", "to_vec().into_boxed_slice()"],
        &[],
    );
}

#[test]
fn test_bytestr_conditional_cast_drops_obsolete_raw_cast() {
    run_test(
        r#"
pub unsafe fn first(flag: bool) -> i8 {
    let fmt: *mut i8 = (if flag {
        b"a\0" as *const u8 as *const i8
    } else {
        b"b\0" as *const u8 as *const i8
    }) as *mut i8;
    *fmt
}
"#,
        &["let fmt: &i8", "std::slice::from_raw_parts"],
        &["as *mut i8"],
    );
}

#[test]
fn test_casted_raw_pointer_deref_keeps_pointee_cast() {
    run_test(
        r#"
pub unsafe fn read(ptr: *mut core::ffi::c_void) -> u32 {
    *(ptr as *mut u32)
}
"#,
        &["*(ptr as *mut u32)"],
        &["*ptr"],
    );
}

#[test]
fn test_transmuted_fn_ptr_local_call_uses_declared_raw_signature() {
    run_test(
        r#"
pub type Erased = Option<unsafe fn()>;
pub type Concrete = Option<unsafe fn(*mut i32)>;

pub struct Hooks {
    pub callback: Erased,
}

pub unsafe fn target(p: *mut i32) {
    *p = 7;
}

pub unsafe fn install(hooks: &mut Hooks) {
    hooks.callback = std::mem::transmute::<Concrete, Erased>(
        Some(target as unsafe fn(*mut i32)),
    );
}

pub unsafe fn invoke(hooks: &Hooks, p: *mut i32) {
    let callback: Concrete = std::mem::transmute::<Erased, Concrete>(hooks.callback);
    callback.unwrap()(p);
}
"#,
        &["callback.unwrap()((p).as_mut_ptr())"],
        &["callback.unwrap()((p).as_mut())"],
    );
}

#[test]
fn test_fn_ptr_cast_rewrites_pointer_type_alias_inputs() {
    run_test(
        r#"
pub type IntPtr = *mut i32;

pub unsafe fn target(p: IntPtr) {
    *p = 7;
}

pub unsafe fn install() {
    let _erased = std::mem::transmute::<_, unsafe fn()>(
        target as unsafe fn(IntPtr),
    );
}
"#,
        &["target as unsafe fn(&mut i32)"],
        &["target as unsafe fn(IntPtr)"],
    );
}

// ===== Fallthrough tests (lines 734-755): struct field pointer access =====

/// Fallthrough + OptRef: struct field `s.data` is a `*mut c_int` → `PtrExprBaseKind::Other`.
/// Single borrow → promoted to OptRef.
#[test]
fn test_field_ptr_opt_ref() {
    run_test(
        r#"
use ::libc;
#[repr(C)]
pub struct Foo {
    pub data: *mut libc::c_int,
}
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut s: Foo = Foo { data: &mut x };
    let mut p: *mut libc::c_int = s.data;
    *p = 10 as libc::c_int;
    return *p;
}
"#,
        &["Option<&mut i32>"],
        &["*mut i32"],
    );
}

/// Fallthrough + Slice: struct field `s.data` with `.offset()` → Slice.
#[test]
fn test_field_ptr_slice() {
    run_test(
        r#"
use ::libc;
#[repr(C)]
pub struct Foo {
    pub data: *mut libc::c_int,
}
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut s: Foo = Foo { data: &mut x };
    let mut p: *mut libc::c_int = s.data;
    *p.offset(0 as isize) = 10 as libc::c_int;
    return *p.offset(0 as isize);
}
"#,
        &["&mut [i32]"],
        &["*mut i32"],
    );
}

// ===== slice_from_raw Branch A tests: method call (offset/as_mut_ptr/as_ptr) =====

/// slice_from_raw Branch A1 (no cast): `q = p.offset(2)` where p is Raw, q is Slice.
/// `method_call_name(p.offset(2))` → "offset" → skip null check, no cast needed.
#[test]
fn test_sfr_method_call_no_cast() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut p: *mut libc::c_int = &mut x;
    let mut r: *mut libc::c_int = &mut x;
    *p = 1 as libc::c_int;
    *r = 2 as libc::c_int;
    let mut q: *mut libc::c_int = p.offset(2 as isize);
    *q.offset(0 as isize) = 10 as libc::c_int;
    return *q.offset(0 as isize);
}
"#,
        &["from_raw_parts_mut", "p.offset"],
        &["is_null", "let _x"],
    );
}

/// slice_from_raw Branch A2 (with cast): `q = p.offset(2) as *mut c_short` where p is Raw.
/// `unwrap_cast_and_paren` strips cast → "offset" → Branch A, `need_cast=true` → `as *mut _`.
#[test]
fn test_sfr_method_call_cast() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut p: *mut libc::c_int = &mut x;
    let mut r: *mut libc::c_int = &mut x;
    *p = 1 as libc::c_int;
    *r = 2 as libc::c_int;
    let mut q: *mut libc::c_short = p.offset(2 as isize) as *mut libc::c_short;
    *q.offset(0 as isize) = 10 as libc::c_short;
    return *q.offset(0 as isize) as libc::c_int;
}
"#,
        &["from_raw_parts_mut", "as *mut _"],
        &["is_null", "let _x"],
    );
}

// ===== slice_from_raw Branch C tests: side effects =====
// A function call returning a raw pointer has side effects (Call is not whitelisted)
// and reaches the fallthrough path (PtrExprBaseKind::Other at line 1153).
// transform_ptr does NOT recurse into Call expressions, so slice_from_raw sees the
// full call expression and hits Branch C.

/// slice_from_raw Branch C1 (side effects, no cast): `q = identity(p)` where
/// identity is an extern function returning a raw pointer. `has_side_effects(Call)` → true,
/// same types → C1. Uses extern to avoid parameter transformation.
#[test]
fn test_sfr_side_effects_no_cast() {
    run_test(
        r#"
use ::libc;
extern "C" { fn identity(p: *mut libc::c_int) -> *mut libc::c_int; }
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut q: *mut libc::c_int = identity(&mut x);
    *q.offset(0 as isize) = 10 as libc::c_int;
    return *q.offset(0 as isize);
}
"#,
        &["let _x", "from_raw_parts_mut", "as *mut _"],
        &[],
    );
}

/// slice_from_raw Branch C2 (side effects, with cast): `q = identity(p) as *mut c_short`.
/// `has_side_effects(Call)` → true, different types → need_cast → C2. Uses extern to
/// avoid parameter transformation.
#[test]
fn test_sfr_side_effects_cast() {
    run_test(
        r#"
use ::libc;
extern "C" { fn identity(p: *mut libc::c_int) -> *mut libc::c_int; }
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut q: *mut libc::c_short = identity(&mut x) as *mut libc::c_short;
    *q.offset(0 as isize) = 10 as libc::c_short;
    return *q.offset(0 as isize) as libc::c_int;
}
"#,
        &["let _x", "from_raw_parts_mut", "as *mut _"],
        &[],
    );
}

// ===== addr_of + pointer arithmetic tests =====

/// addr_of with cast + offset: `*(&mut x as *mut c_int as *mut c_char).offset(1) = 0`.
/// The addr_of block builds a slice via `std::slice::from_mut`, applies Cast via
/// bytemuck::cast_slice_mut, then Offset as range indexing. visit_expr converts
/// `*&mut slice[n..]` → `slice[n]`.
#[test]
fn test_addr_of_cast_offset() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() {
    let mut x: libc::c_int = 0 as libc::c_int;
    *(&mut x as *mut libc::c_int as *mut libc::c_char)
        .offset(1 as libc::c_int as isize) = 0 as libc::c_char;
}

"#,
        &["bytemuck::cast_slice_mut", "slice::from_mut", "as usize..]"],
        &["*mut", "as *mut"],
    );
}

#[test]
fn test_negative_offset_from_struct_field_address_stays_raw() {
    run_test(
        r#"
#[repr(C)]
pub struct Info {
    pub prefix: [i32; 4],
    pub fields: [i32; 4],
}

pub unsafe fn read_prefix(info: &mut Info) -> i32 {
    *(&mut info.fields[0] as *mut i32).offset(-(3 as isize))
}
"#,
        &["as *mut i32).offset(-(3 as isize))"],
        &["18446744073709551613", "slice::from_mut", "slice::from_ref"],
    );
}

#[test]
fn test_flexible_array_member_pointer_uses_allocated_tail() {
    run_test(
        r#"
#[repr(C)]
pub struct Stream {
    pub count: i32,
    pub buffer: [f64; 0],
}

pub unsafe fn update(stream: *mut Stream, index: i32, value: f64) -> f64 {
    let buffer: *mut f64 = (*stream).buffer.as_mut_ptr();
    *buffer.offset(index as isize) = value;
    *buffer.offset(index as isize)
}
"#,
        &[
            "SliceCursorMut<'_, f64>",
            "SliceCursorMut::from_raw_parts_mut",
            "1_000_000",
        ],
        &["SliceCursorMut::new(&mut stream.buffer)"],
    );
}

#[test]
fn test_param_byte_cast_offset_rewrites_to_slice_cursor() {
    run_test(
        r#"
#[repr(C)]
pub struct Info {
    pub leaf_addr: [u32; 8],
}

pub unsafe extern "C" fn set_type(addr: *mut u32, offset: i32, value: u32) {
    *(addr as *mut u8).offset(offset as isize) = value as u8;
}

pub unsafe extern "C" fn caller(info: *mut Info, offset: i32, value: u32) {
    let leaf_addr: *mut u32 = (*info).leaf_addr.as_mut_ptr();
    set_type(leaf_addr as *mut u32, offset, value);
}
"#,
        &[
            "crate::slice_cursor::SliceCursorMut<'_, u32>",
            "SliceCursorMut::from_raw_parts_mut((addr).as_ptr()",
            "as *mut u8, 1_000_000",
            "set_type((leaf_addr).as_deref_mut(), offset, value);",
        ],
        &[
            "pub unsafe extern \"C\" fn set_type(mut addr: *mut u32",
            "*(addr as *mut u8).offset",
            "bytemuck::cast_slice_mut",
        ],
    );
}

#[test]
fn test_foreign_struct_escape_demotes_later_array_field_pointer() {
    run_test(
        r#"
#[repr(C)]
pub struct Info {
    pub leaf_addr: [u32; 8],
}

extern "C" {
    fn consume(ptr: *mut core::ffi::c_void);
}

pub unsafe extern "C" fn set_type(addr: *mut u32, offset: i32, value: u32) {
    *(addr as *mut u8).offset(offset as isize) = value as u8;
}

pub unsafe extern "C" fn caller(v_info: *mut core::ffi::c_void, offset: i32, value: u32) {
    let info: *mut Info = v_info as *mut Info;
    consume(info as *mut core::ffi::c_void);
    let leaf_addr: *mut u32 = (*info).leaf_addr.as_mut_ptr();
    set_type(leaf_addr as *mut u32, offset, value);
}
"#,
        &[
            "pub unsafe extern \"C\" fn set_type(mut addr: *mut u32",
            "let mut leaf_addr: *mut u32",
            "set_type(leaf_addr as *mut u32, offset, value)",
        ],
        &[
            "crate::slice_cursor::SliceCursorMut<'_, u32>",
            "bytemuck::cast_slice_mut",
        ],
    );
}

#[test]
fn test_c_exposed_abi_struct_without_interface_wrapper_stays_raw() {
    let mut config = Config::default();
    config.c_exposed_fns.insert("parse_number".to_string());
    run_test_with_config(
        r#"
#[repr(C)]
pub struct parse_buffer {
    pub content: *const u8,
    pub length: usize,
    pub offset: usize,
    pub depth: usize,
}

#[repr(C)]
pub struct cJSON {
    pub valueint: i32,
}

#[no_mangle]
pub unsafe extern "C" fn parse_number(item: *mut cJSON, input_buffer: *mut parse_buffer) -> i32 {
    if input_buffer.is_null() || (*input_buffer).content.is_null() {
        return 0;
    }
    let b = *(*input_buffer).content.offset((*input_buffer).offset as isize);
    (*item).valueint = b as i32;
    (*input_buffer).offset += 1;
    return 1;
}
"#,
        &config,
        &["pub content: *const u8"],
        &["pub struct parse_buffer<", "pub content: &'"],
    );
}

#[test]
fn test_abi_struct_passed_to_foreign_fn_stays_raw() {
    // `glob` fills `gl_pathv`, so its layout must stay C's; with a local `glob` the
    // same field is free to be rewritten.
    for (decl, frozen) in [
        (
            "extern \"C\" {\n    fn glob(pattern: *const i8, pglob: *mut glob_t) -> i32;\n}",
            true,
        ),
        (
            "pub unsafe fn glob(_pattern: *const i8, pglob: *mut glob_t) -> i32 {\n    (*pglob).gl_pathc = 0;\n    0\n}",
            false,
        ),
    ] {
        let code = format!(
            r#"
#[repr(C)]
pub struct glob_t {{
    pub gl_pathc: usize,
    pub gl_pathv: *mut *mut i8,
}}

{decl}

pub unsafe fn count(pattern: *const i8) -> i32 {{
    let mut result = glob_t {{
        gl_pathc: 0,
        gl_pathv: std::ptr::null_mut(),
    }};
    glob(pattern, &raw mut result);
    let mut n = 0;
    let mut i = 0;
    while i < result.gl_pathc {{
        if !(*result.gl_pathv.offset(i as isize)).is_null() {{
            n += 1;
        }}
        i += 1;
    }}
    n
}}
"#
        );
        let raw = "pub gl_pathv: *mut *mut i8";
        if frozen {
            run_test(&code, &[raw], &[]);
        } else {
            run_test(&code, &[], &[raw]);
        }
    }
}

#[test]
fn test_cursor_from_strrchr_keeps_argument_as_base() {
    // `end` walks backward from `strrchr`'s result, so the cursor must start inside `s`.
    run_test(
        r#"
extern "C" {
    fn strrchr(s: *const i8, c: i32) -> *mut i8;
}

pub unsafe fn trailing_digits(s: *const i8) -> i32 {
    let mut end: *const i8 = strrchr(s, 0);
    if end == s {
        return 0;
    }
    end = end.offset(-1);
    let mut n = 0;
    while end != s && *end >= b'0' as i8 && *end <= b'9' as i8 {
        end = end.offset(-1);
        n += 1;
    }
    n
}
"#,
        &["SliceCursor::with_pos("],
        &["from_raw_parts(_x"],
    );
}

#[test]
fn test_c_exposed_thin_struct_opt_ref_field_can_promote() {
    let mut config = Config::default();
    config.c_exposed_fns.insert("smallestValue".to_string());
    run_test_with_config(
        r#"
#[repr(C)]
pub struct ListNode {
    pub value: i32,
    pub next: *mut ListNode,
}

#[no_mangle]
pub unsafe extern "C" fn smallestValue(mut head: *mut ListNode) -> i32 {
    if head.is_null() {
        return -1;
    }
    let mut smallest = (*head).value;
    while !(*head).next.is_null() {
        head = (*head).next;
        if (*head).value < smallest {
            smallest = (*head).value;
        }
    }
    smallest
}
"#,
        &config,
        &[
            "pub struct ListNode<'a>",
            "pub next: Option<&'a mut ListNode<'a>>",
            "head = ((*head.unwrap()).next).as_deref();",
        ],
        &[
            "pub next: *mut ListNode",
            "head = unsafe { ((*head.unwrap()).next).as_ref() };",
        ],
    );
}

#[test]
fn test_c_exposed_strduped_struct_field_stays_raw() {
    let mut config = Config::default();
    config.c_exposed_fns.insert("parse".to_string());
    run_test_with_config(
        r#"
extern "C" {
    fn strdup(s: *const i8) -> *mut i8;
}

#[repr(C)]
pub struct OsData {
    pub arch: *mut i8,
}

#[no_mangle]
pub unsafe extern "C" fn parse(osd: *mut OsData, s: *const i8) -> i32 {
    (*osd).arch = strdup(s);
    if ((*osd).arch).is_null() {
        return 0;
    }
    *(*osd).arch as i32
}
"#,
        &config,
        &["pub arch: *mut i8", "osd.arch = strdup((s).as_ptr());"],
        &[
            "pub struct OsData<'",
            "pub arch: Option<&",
            "strdup(s)).as_mut()",
        ],
    );
}

#[test]
fn test_c_exposed_slice_element_abi_struct_fields_stay_raw() {
    let mut config = Config::default();
    config.c_exposed_fns.insert("driver".to_string());
    run_test_with_config(
        r#"
#[repr(C)]
pub struct Record {
    pub name: *const i8,
    pub value: i32,
}

#[no_mangle]
pub unsafe extern "C" fn driver(records: *const Record) -> i32 {
    if records.is_null() {
        return 0;
    }
    let first = records.offset(0);
    if (*first).name.is_null() {
        return (*first).value;
    }
    return *(*first).name as i32 + (*first).value;
}
"#,
        &config,
        &["pub name: *const i8"],
        &["pub struct Record<", "pub name: Option<&", "pub name: &'"],
    );
}

#[test]
fn test_c_exposed_wrapped_function_keeps_non_slice_struct_param_field_thin() {
    let mut config = Config::default();
    config
        .c_exposed_fns
        .insert("SPX_wots_gen_leafx1".to_string());
    run_test_with_config(
        r#"
#[repr(C)]
pub struct Info {
    pub steps: *const u32,
    pub leaf_addr: [u32; 8],
}

#[no_mangle]
pub unsafe extern "C" fn SPX_wots_gen_leafx1(dest: *mut u8, info: *mut Info, len: usize) {
    let mut i = 0usize;
    while i < len {
        *dest.offset(i as isize) = *(*info).steps.offset(i as isize) as u8;
        i += 1;
    }
    *dest.offset(0) = (*info).leaf_addr[0] as u8;
}
"#,
        &config,
        &["pub steps: *const u32", "dest: &mut [u8]"],
        &["pub struct Info<", "pub steps: &'"],
    );
}

#[test]
fn test_c_exposed_wrapped_function_non_slice_struct_param_opt_ref_field_can_promote() {
    let mut config = Config::default();
    config.c_exposed_fns.insert("fill_values".to_string());
    run_test_with_config(
        r#"
#[repr(C)]
pub struct ListNode {
    pub value: i32,
    pub next: *mut ListNode,
}

#[no_mangle]
pub unsafe extern "C" fn fill_values(dest: *mut i32, mut head: *mut ListNode, len: usize) {
    let mut i = 0usize;
    while i < len && !head.is_null() {
        *dest.offset(i as isize) = (*head).value;
        head = (*head).next;
        i += 1;
    }
}
"#,
        &config,
        &[
            "dest: &mut [i32]",
            "pub struct ListNode<'a>",
            "pub next: Option<&'a mut ListNode<'a>>",
        ],
        &["pub next: *mut ListNode"],
    );
}

#[test]
fn test_c_exposed_wrapped_function_keeps_cursor_struct_field_raw() {
    let mut config = Config::default();
    config.c_exposed_fns.insert("read_bits".to_string());
    run_test_with_config(
        r#"
#[repr(C)]
pub struct Bs {
    pub buf: *const u8,
    pub pos: i32,
    pub limit: i32,
}

#[repr(C)]
pub struct Out {
    pub value: i32,
}

#[no_mangle]
pub unsafe extern "C" fn read_bits(bs: *mut Bs, out: *mut Out, hdr: *const u8) -> i32 {
    if bs.is_null() || out.is_null() || hdr.is_null() {
        return 0;
    }
    let mut p: *const u8 = ((*bs).buf).offset(((*bs).pos >> 3) as isize);
    (*bs).pos += 8;
    if (*bs).pos > (*bs).limit {
        return 0;
    }
    (*out).value = *hdr.offset(1) as i32;
    let first = *p as i32;
    p = p.offset(1);
    first + (*p as i32)
}
"#,
        &config,
        &["pub struct Bs {", "pub buf: *const u8"],
        &[
            "pub struct Bs<'",
            "pub buf: crate::slice_cursor::SliceCursor",
        ],
    );
}

pub(crate) const MERGE_SORT_RAW_BARRIER: &str = r#"
#[repr(C)]
#[derive(Clone, Copy)]
pub struct Sprite {
    pub key: i32,
}

unsafe extern "C" fn iteration(
    a: *const Sprite,
    lo: i32,
    split: i32,
    hi: i32,
    b: *mut Sprite,
) {
    let mut i = lo;
    let mut j = split;
    let mut k = lo;
    while k < hi {
        if i < split
            && (j >= hi
                || (*a.offset(i as isize)).key
                    <= (*a.offset(j as isize)).key)
        {
            *b.offset(k as isize) = *a.offset(i as isize);
            i += 1;
        } else {
            *b.offset(k as isize) = *a.offset(j as isize);
            j += 1;
        }
        k += 1;
    }
}

unsafe extern "C" fn recurse(
    b: *mut Sprite,
    lo: i32,
    hi: i32,
    a: *mut Sprite,
) {
    if hi - lo <= 1 {
        return;
    }
    let split = (lo + hi) / 2;
    recurse(a, lo, split, b);
    recurse(a, split, hi, b);
    iteration(b, lo, split, hi, a);
}

#[no_mangle]
pub unsafe extern "C" fn merge_sort(
    a: *mut Sprite,
    b: *mut Sprite,
    size: i32,
) {
    recurse(b, 0, size, a);
}
"#;

#[test]
fn test_late_cursor_resolution_demotes_merge_sort_wrappers_at_raw_barrier() {
    let mut config = Config::default();
    config.c_exposed_fns.insert("merge_sort".to_string());
    let (rewritten, _) = rewrite_with_config(MERGE_SORT_RAW_BARRIER, &config);
    // Pointer emits the expanded Clone derive, which uses this nightly helper.
    let checkable = format!("#![feature(derive_clone_copy)]\n{rewritten}");
    ::utils::compilation::run_compiler_on_str(&checkable, ::utils::type_check).expect(&checkable);
    let rewritten = rewritten.replace("crate::Sprite", "Sprite");

    let signature = |name| {
        rewritten
            .split_once(&format!("fn {name}"))
            .unwrap()
            .1
            .split_once('{')
            .unwrap()
            .0
    };
    let iteration = signature("iteration");
    assert!(iteration.contains("a: *const Sprite"), "{rewritten}");
    assert!(iteration.contains("b: *mut Sprite"), "{rewritten}");
    let recurse = signature("recurse");
    assert!(recurse.contains("a: *mut Sprite"), "{rewritten}");
    assert!(recurse.contains("b: *mut Sprite"), "{rewritten}");
    let merge_sort = signature("merge_sort");
    assert!(merge_sort.contains("a: &mut [Sprite]"), "{rewritten}");
    assert!(merge_sort.contains("b: &mut [Sprite]"), "{rewritten}");
    assert!(!merge_sort.contains("SliceCursor"), "{rewritten}");
    let call = rewritten
        .split_once("fn merge_sort")
        .unwrap()
        .1
        .split_once('{')
        .unwrap()
        .1
        .split_once(';')
        .unwrap()
        .0;
    assert!(call.contains("recurse("), "{rewritten}");
    assert_eq!(call.matches(".as_mut_ptr()").count(), 2, "{rewritten}");
}

#[test]
fn test_late_cursor_resolution_demotes_merge_sort_wrappers_with_direct_memcpy() {
    // Regression: removing the direct-foreign buffer-argument exception from
    // cursor boundary collection must retain these inputs and fail this test.
    let merge_sort = MERGE_SORT_RAW_BARRIER.replace(
        "    recurse(b, 0, size, a);",
        r#"    memcpy(
        b as *mut core::ffi::c_void,
        a as *const core::ffi::c_void,
        std::mem::size_of::<Sprite>().wrapping_mul(size as usize),
    );
    recurse(b, 0, size, a);"#,
    );
    let code = format!(
        r#"
extern "C" {{
    fn memcpy(
        dest: *mut core::ffi::c_void,
        src: *const core::ffi::c_void,
        n: usize,
    ) -> *mut core::ffi::c_void;
}}

{merge_sort}
"#
    );
    let mut config = Config::default();
    config.c_exposed_fns.insert("merge_sort".to_string());
    let (rewritten, _) = rewrite_with_config(&code, &config);
    // Pointer emits the expanded Clone derive, which uses this nightly helper.
    let checkable = format!("#![feature(derive_clone_copy)]\n{rewritten}");
    ::utils::compilation::run_compiler_on_str(&checkable, ::utils::type_check).expect(&checkable);
    let rewritten = rewritten.replace("crate::Sprite", "Sprite");

    let signature = rewritten
        .split_once("fn merge_sort")
        .unwrap()
        .1
        .split_once('{')
        .unwrap()
        .0;
    assert!(signature.contains("a: &mut [Sprite]"), "{rewritten}");
    assert!(signature.contains("b: &mut [Sprite]"), "{rewritten}");
    assert!(!signature.contains("SliceCursor"), "{rewritten}");
    assert!(
        rewritten.contains("memcpy((b).as_mut_ptr() as *mut _"),
        "{rewritten}"
    );
    assert!(
        rewritten.contains("(a).as_ptr() as *const _"),
        "{rewritten}"
    );
}

#[test]
fn test_interproc_negative_offset_propagation() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo(
    mut end: *mut libc::c_int,
    mut count: libc::c_int,
) -> libc::c_int {
    let mut sum: libc::c_int = 0 as libc::c_int;
    let mut ptr: *mut libc::c_int = end;
    let mut i: libc::c_int = 0 as libc::c_int;
    while i < count {
        sum += *ptr;
        ptr = ptr.offset(-1);
        i += 1;
    }
    return sum;
}
pub unsafe extern "C" fn bar() -> libc::c_int {
    let mut arr: [libc::c_int; 5] = [1, 2, 3, 4, 5];
    let mut p: *mut libc::c_int = arr.as_mut_ptr();
    let mut last_element: *mut libc::c_int = p.offset(4 as isize);
    return foo(last_element, 5 as libc::c_int);
}
"#,
        &[
            "let mut last_element: crate::slice_cursor::SliceCursor",
            "foo(last_element, 5 as libc::c_int)",
        ],
        &["let mut last_element: &[i32]"],
    );
}

#[test]
fn test_late_cursor_resolution_retains_fallcalc_reverse_chain() {
    let code = r#"
pub unsafe fn reverse(end: *mut i32, count: i32) -> i32 {
    let mut sum = 0;
    let mut ptr: *mut i32 = end;
    let mut i = 0;
    while i < count {
        sum += *ptr;
        ptr = ptr.offset(-1);
        i += 1;
    }
    sum
}

pub unsafe fn calculate() -> i32 {
    let mut values = [1, 2, 3, 4, 5];
    let p: *mut i32 = values.as_mut_ptr();
    let mut last_element: *mut i32 = p.offset(4);
    reverse(last_element, 5)
}
"#;
    let (rewritten, _) = rewrite_with_config(code, &Config::default());
    ::utils::compilation::run_compiler_on_str(&rewritten, ::utils::type_check).expect(&rewritten);
    let reverse = rewritten.split_once("fn reverse").unwrap().1;
    let (signature, body) = reverse.split_once('{').unwrap();
    assert!(
        signature.contains("end: crate::slice_cursor::SliceCursor"),
        "{rewritten}"
    );
    let body = body.split_once("fn calculate").unwrap().0;
    assert!(body.contains("ptr.seek("), "{rewritten}");
    assert!(body.contains("(-1) as isize"), "{rewritten}");
    let calculate = rewritten.split_once("fn calculate").unwrap().1;
    assert!(
        calculate.contains("let mut last_element: crate::slice_cursor::SliceCursor"),
        "{rewritten}"
    );
    assert!(
        calculate.contains("reverse(last_element, 5)"),
        "{rewritten}"
    );
    let call = calculate
        .split_once("reverse(")
        .unwrap()
        .1
        .split_once(')')
        .unwrap()
        .0;
    assert!(!call.contains(".as_mut_ptr"), "{rewritten}");
}

#[test]
fn test_late_cursor_resolution_freezes_function_pointer_signature() {
    let mut config = Config::default();
    config.c_exposed_fns.insert("merge_sort".to_string());
    let (ungrouped, _) = rewrite_with_config(MERGE_SORT_RAW_BARRIER, &config);
    let checkable = format!("#![feature(derive_clone_copy)]\n{ungrouped}");
    ::utils::compilation::run_compiler_on_str(&checkable, ::utils::type_check).expect(&checkable);
    let signature = ungrouped
        .split_once("fn merge_sort")
        .unwrap()
        .1
        .split_once('{')
        .unwrap()
        .0;
    assert_eq!(
        signature.matches("&mut [crate::Sprite]").count(),
        2,
        "{ungrouped}"
    );

    let code = format!(
        "{MERGE_SORT_RAW_BARRIER}
pub fn keep_fn_pointer() {{
    let callback: unsafe extern \"C\" fn(*mut Sprite, *mut Sprite, i32) = merge_sort;
}}"
    );
    let (rewritten, _) = rewrite_with_config(&code, &config);
    let checkable = format!("#![feature(derive_clone_copy)]\n{rewritten}");
    ::utils::compilation::run_compiler_on_str(&checkable, ::utils::type_check).expect(&checkable);
    let signature = rewritten
        .split_once("fn merge_sort")
        .unwrap()
        .1
        .split_once('{')
        .unwrap()
        .0;
    assert_eq!(
        signature
            .matches("crate::slice_cursor::SliceCursorMut<")
            .count(),
        2,
        "{rewritten}"
    );
    let annotation = rewritten
        .split_once("let callback:")
        .unwrap()
        .1
        .split_once("= merge_sort")
        .unwrap()
        .0;
    assert!(
        annotation.contains("unsafe extern \"C\" fn("),
        "{rewritten}"
    );
    assert_eq!(
        annotation
            .matches("crate::slice_cursor::SliceCursorMut<")
            .count(),
        2,
        "{rewritten}"
    );
    assert!(!annotation.contains("*mut"), "{rewritten}");
}

#[test]
fn test_raw_local_caller_keeps_negative_cursor_input_raw() {
    run_test(
        r#"
extern "C" {
    fn foreign() -> *const u8;
}

pub unsafe fn read_before(p: *const u8) -> u8 {
    *p.offset(-1)
}

pub unsafe fn drive() -> u8 {
    let p = foreign();
    read_before(p)
}
"#,
        &["pub unsafe fn read_before", "p: *const u8"],
        &[
            "fn read_before(p: crate::slice_cursor::SliceCursor",
            "fn read_before(mut p: crate::slice_cursor::SliceCursor",
        ],
    );
}

#[test]
fn test_raw_field_caller_keeps_dynamic_backward_cursor_input_raw() {
    run_test(
        r#"
#[repr(C)]
pub struct State {
    pub values: *mut u16,
}

pub unsafe fn store(values: *mut u16, links: *const i32) {
    *values.offset(*links.offset(1) as isize) = 7;
}

pub unsafe fn drive(state: *mut State, links: *const i32) {
    store((*state).values, links);
}
"#,
        &["pub unsafe fn store(mut values: *mut u16"],
        &[
            "pub unsafe fn store(values: crate::slice_cursor::SliceCursorMut",
            "SliceCursorMut::from_raw_parts_mut((*state).values",
        ],
    );
}

#[test]
fn test_local_loaded_from_raw_abi_field_stays_raw() {
    let mut config = Config::default();
    config.c_exposed_fns.insert("update".to_string());
    run_test_with_config(
        r#"
#[repr(C)]
pub struct State {
    pub values: *mut u32,
}

#[no_mangle]
pub unsafe extern "C" fn update(state: *mut State, index: usize, value: u32) {
    let values: *mut u32 = (*state).values;
    *values.offset(index as isize) = value;
}
"#,
        &config,
        &[
            "pub values: *mut u32",
            "let mut values: *mut u32",
            "*values.offset(index as isize) = value",
        ],
        &["let values: &mut [u32]", "from_raw_parts_mut(state.values"],
    );
}

#[test]
fn test_array_pointer_caller_keeps_negative_cursor_input_cursor() {
    run_test(
        r#"
pub unsafe fn read_before(p: *const u8) -> u8 {
    *p.offset(-1)
}

pub unsafe fn drive() -> u8 {
    let buf = [1u8, 2, 3, 4];
    read_before(buf.as_ptr().offset(1))
}
"#,
        &[
            "pub unsafe fn read_before",
            "p: crate::slice_cursor::SliceCursor",
        ],
        &[
            "fn read_before(p: *const u8)",
            "fn read_before(mut p: *const u8)",
        ],
    );
}

#[test]
fn test_mut_cursor_multi_offset_deref_uses_combined_index() {
    run_test(
        r#"
pub unsafe fn write_offset(p: *mut i32, a: isize, b: isize) {
    *p.offset(a).offset(b) = 1;
}
"#,
        &[
            "let __crat_index = ((a) as isize).wrapping_add((b) as isize);",
            "(p)[__crat_index] = 1",
        ],
        &["(p).as_deref_mut().offset_by"],
    );
}

#[test]
fn test_mut_cursor_multi_offset_call_reborrows_once() {
    run_test(
        r#"
pub unsafe fn recurse(items: *mut i32, a: isize, b: isize) {
    if b == 0 {
        return;
    }
    recurse(items.offset(a).offset(b), a, b - 1);
    *items = b as i32;
}
"#,
        &["as_deref_mut", ")).offset_by((b) as isize)"],
        &["as_deref_mut().offset_by((b) as isize)"],
    );
}

#[test]
fn test_opt_boxed_slice_offset_cursor_uses_slice_view_base() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut i32;
    fn free(ptr: *mut core::ffi::c_void);
}

pub unsafe fn consume(mut end: *mut i32, mut count: i32) -> i32 {
    let mut sum: i32 = 0;
    while count > 0 {
        sum += *end;
        end = end.offset(-1);
        count -= 1;
    }
    sum
}

pub unsafe fn foo() -> i32 {
    let mut array_size: i32 = 5;
    let mut data_array: *mut i32 =
        malloc(array_size as usize * std::mem::size_of::<i32>()) as *mut i32;
    if data_array.is_null() {
        return -1;
    }
    let mut i: i32 = 0;
    while i < array_size {
        *data_array.offset(i as isize) = i + 1;
        i += 1;
    }
    let mut last_element: *mut i32 =
        data_array.offset((array_size as isize) + -(1 as isize));
    let sum = consume(last_element, array_size);
    free(data_array as *mut core::ffi::c_void);
    sum
}
"#,
        &[
            "let mut data_array: Box<[i32]>",
            "SliceCursor::with_pos(&(data_array)[..]",
            "if false { return -1; }",
        ],
        &["SliceCursor::with_pos(&data_array"],
    );
}

#[test]
fn test_owned_malloc_array_negative_offset_borrows_boxed_slice_as_cursor() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut i32;
}

pub unsafe fn foo() -> i32 {
    let mut data_array: *mut i32 = malloc(5 * std::mem::size_of::<i32>()) as *mut i32;
    if data_array.is_null() {
        return -1;
    }
    let mut i: i32 = 0;
    while i < 5 {
        *data_array.offset(i as isize) = i + 1;
        i += 1;
    }
    let mut tail: *mut i32 = data_array.offset(4 as isize);
    *tail.offset(-2 as isize)
}
"#,
        &[
            "let mut data_array: Box<[i32]>",
            "SliceCursor::with_pos(&(data_array)[..]",
            "if false { return -1; }",
        ],
        &[
            "let mut data_array: *mut i32",
            "let mut tail: *mut i32",
            "SliceCursor::with_pos(&data_array",
        ],
    );
}

#[test]
fn test_inline_offset_call_arg_borrows_boxed_slice_as_cursor() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut i32;
    fn free(ptr: *mut core::ffi::c_void);
}

pub unsafe fn consume(mut end: *mut i32, mut count: i32) -> i32 {
    let mut sum: i32 = 0;
    while count > 0 {
        sum += *end;
        end = end.offset(-1);
        count -= 1;
    }
    sum
}

pub unsafe fn foo() -> i32 {
    let mut array_size: i32 = 5;
    let mut data_array: *mut i32 =
        malloc(array_size as usize * std::mem::size_of::<i32>()) as *mut i32;
    if data_array.is_null() {
        return -1;
    }
    let mut i: i32 = 0;
    while i < array_size {
        *data_array.offset(i as isize) = i + 1;
        i += 1;
    }
    let sum = consume(data_array.offset((array_size as isize) + -(1 as isize)), array_size);
    free(data_array as *mut core::ffi::c_void);
    sum
}
"#,
        &[
            "let mut data_array: Box<[i32]>",
            "consume(crate::slice_cursor::SliceCursor::with_pos(&(data_array)[..]",
            "if false { return -1; }",
        ],
        &[
            "let mut last_element:",
            "SliceCursor::with_pos(&data_array",
            "consume(data_array.offset(",
        ],
    );
}

#[test]
fn test_shared_array_field_offset_stays_shared() {
    run_test(
        r#"
extern "C" {
    fn memcpy(dst: *mut core::ffi::c_void, src: *const core::ffi::c_void, n: usize)
        -> *mut core::ffi::c_void;
}

#[repr(C)]
pub struct buffer_t {
    pub data: [u8; 256],
    pub length: usize,
}

pub unsafe fn copy_tail(
    mut src: *const buffer_t,
    mut split_pos: usize,
    mut dst: *mut buffer_t,
) {
    memcpy(
        ((*dst).data).as_mut_ptr() as *mut core::ffi::c_void,
        (*src).data.as_ptr().offset(split_pos as isize) as *const core::ffi::c_void,
        1,
    );
}
"#,
        &["&(src.data)[("],
        &["&mut (src.data)"],
    );
}

#[test]
fn test_replace_local_borrows_does_not_run_struct_array_field_pre_stage() {
    let code = r#"
#[repr(C)]
pub struct Elem {
    pub x: i32,
}
impl Copy for Elem {}
impl Clone for Elem {
    fn clone(&self) -> Self {
        *self
    }
}

#[repr(C)]
pub struct Group {
    pub a: Elem,
    pub b: Elem,
    pub c: Elem,
    pub tag: i32,
}

pub unsafe fn foo() -> i32 {
    let mut s: Group = Group {
        a: Elem { x: 1 },
        b: Elem { x: 2 },
        c: Elem { x: 3 },
        tag: 4,
    };
    let mut p: *mut Elem = &raw mut s.a;
    let mut q: *mut Elem = p as *mut Elem;
    (*q.offset(1)).x = 7;
    s.b.x
}
"#;
    let (s, _) = rewrite_with_config(code, &Config::default());
    assert!(!s.contains("pub a: [Elem; 3]"), "{s}");
    assert!(s.contains("pub b: Elem"), "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
}

#[test]
fn test_array_local_rewriter_rewrites_simple_non_null_derived_local() {
    let code = r#"
pub unsafe fn foo(mut p: *mut i32) -> i32 {
    let mut q: *mut i32 = p.offset(3);
    *p = 1;
    *q = 3;
    *q
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(changed, "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("let mut q_idx: isize = (3) as isize"), "{s}");
    assert!(!s.contains("let mut q: *mut i32"), "{s}");
    assert!(s.contains("*((p).offset(q_idx) as *mut i32) = 3"), "{s}");
    assert!(s.contains("*((p).offset(q_idx) as *mut i32)"), "{s}");
}

#[test]
fn test_array_local_rewriter_uses_option_index_for_nullable_local() {
    let code = r#"
pub unsafe fn foo(mut p: *mut i32, mut k: isize) -> i32 {
    let mut q: *mut i32 = std::ptr::null_mut();
    if q.is_null() {
        q = p.offset(k);
    }
    *q = 7;
    q = q.offset(1);
    *q
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(changed, "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("let mut q_idx: Option<isize> = None"), "{s}");
    assert!(s.contains("if q_idx.is_none()"), "{s}");
    assert!(s.contains("q_idx = Some(k)"), "{s}");
    assert!(
        s.contains("*((p).offset(q_idx.unwrap()) as *mut i32) = 7"),
        "{s}"
    );
    assert!(!s.contains("let mut q: *mut i32"), "{s}");
    assert!(!s.contains("q.is_null()"), "{s}");
}

#[test]
fn test_array_local_rewriter_preserves_nullable_pointer_value_use() {
    let code = r#"
pub unsafe fn foo(mut p: *mut i32, mut take: bool) -> *mut i32 {
    let mut q: *mut i32 = std::ptr::null_mut();
    if take {
        q = p.add(2);
    }
    q
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(changed, "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("let mut q_idx: Option<isize> = None"), "{s}");
    assert!(s.contains("q_idx = Some((2) as isize)"), "{s}");
    assert!(
        s.contains("q_idx.map_or(std::ptr::null_mut() as *mut i32"),
        "{s}"
    );
    assert!(s.contains("|idx| ((p).offset(idx)) as *mut i32"), "{s}");
    assert!(!s.contains("let mut q: *mut i32"), "{s}");
}

#[test]
fn test_array_local_rewriter_lowers_nullable_projected_deref_through_base() {
    // a nullable index-backed member that is projected-derefed (`*prev.offset(x)`)
    // lowers directly through the base pointer instead of the map_or bridge.
    let code = r#"
pub unsafe fn foo(mut raw: *mut u8, mut take: bool, mut x: isize) -> u8 {
    let mut prev: *mut u8 = std::ptr::null_mut();
    if take {
        prev = raw;
    }
    raw = raw.offset(1);
    *prev.offset(x)
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(changed, "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("let mut prev_idx: Option<isize> = None"), "{s}");
    assert!(
        s.contains("*((raw).offset((prev_idx.unwrap()) + (x)) as *mut u8)"),
        "projected deref lowered through base: {s}"
    );
    assert!(
        !s.contains("prev_idx.map_or"),
        "no map_or bridge for the deref: {s}"
    );
}

#[test]
fn test_projected_nullable_deref_no_raw_bridge_after_promotion() {
    // reduced from B02_organic/unfilter_lib: `raw` is a moving base cursor that
    // borrow-promotes to a slice cursor; `prev` is a nullable member projected-
    // derefed. the promoted base must not leave a `map_or(...).as_mut_ptr().offset`
    // bridge.
    let code = r#"
pub unsafe extern "C" fn unfilter_like(mut h: i32, mut len: i32, mut raw: *mut u8) {
    let mut prev: *mut u8 = std::ptr::null_mut();
    let mut x: i32 = 0;
    let mut y: i32 = 1;
    while y < h {
        raw = raw.offset(1);
        if !prev.is_null() {
            x = 0;
            while x < len {
                *raw.offset(x as isize) = (*raw.offset(x as isize) as i32
                    + *prev.offset(x as isize) as i32) as u8;
                x += 1;
            }
        }
        prev = raw;
        raw = raw.offset(len as isize);
        y += 1;
    }
}
"#;
    let config = Config::default();
    let (s, _) = rewrite_struct_arrays_then_array_local_then_pointer(code, &config);
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(
        !s.contains(".as_mut_ptr()).offset("),
        "no raw bridge for the projected nullable deref: {s}"
    );
    assert!(!s.contains("prev_idx.map_or"), "{s}");
}

#[test]
fn test_array_local_rewriter_leaves_cast_projected_deref_unchanged() {
    // a receiver cast in the projection keeps the bare member, which the existing
    // map_or pointer-value fallback lowers; the projected-deref branch bails.
    let code = r#"
pub unsafe fn foo(mut raw: *mut u8, mut take: bool, mut x: isize) -> u16 {
    let mut prev: *mut u8 = std::ptr::null_mut();
    if take {
        prev = raw;
    }
    raw = raw.offset(1);
    *(prev as *mut u16).offset(x)
}
"#;
    let (s, _) = rewrite_array_local_provenance_with_config(code, &Config::default());
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(
        s.contains("prev_idx.map_or"),
        "cast receiver bails to map_or: {s}"
    );
}

#[test]
fn test_array_local_rewriter_leaves_non_nullable_projected_deref_to_existing_lowering() {
    // a non-nullable index-backed member keeps its existing lowering; the
    // nullable-gated projected-deref branch does not fire.
    let code = r#"
pub unsafe fn foo(mut raw: *mut i32, mut x: isize) -> i32 {
    let mut p: *mut i32 = raw.offset(1);
    raw = raw.offset(2);
    let v = *p.offset(x);
    let _ = raw;
    v
}
"#;
    let (s, _) = rewrite_array_local_provenance_with_config(code, &Config::default());
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    // `p` is index-backed but non-nullable, so it keeps the existing double-offset
    // lowering (deferred to item 10) rather than the nullable projected-base form.
    assert!(s.contains("let mut p_idx: isize"), "{s}");
    assert!(!s.contains("p_idx.unwrap()"), "{s}");
    assert!(
        s.contains("*((raw).offset(p_idx) as *mut i32).offset(x)"),
        "{s}"
    );
}

#[test]
fn test_array_local_rewriter_keeps_direct_base_write_cursor_index_only() {
    let code = r#"
pub unsafe fn wcscat_like(mut dst: *mut i32, mut num_elem: usize, mut src: *const i32) -> i32 {
    let mut ptr: *mut i32 = dst.offset(0);
    if dst.is_null() || num_elem == 0 {
        return 22;
    }
    while ptr < dst.offset(num_elem as isize) && *ptr != 0 {
        ptr = ptr.offset(1);
    }
    while ptr < dst.offset(num_elem as isize) {
        let fresh = *src;
        src = src.offset(1);
        *ptr = fresh;
        let seen = *ptr;
        ptr = ptr.offset(1);
        if seen == 0 {
            return 0;
        }
    }
    *dst = 0;
    34
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(changed, "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("let mut ptr_idx: isize"), "{s}");
    assert!(!s.contains("let mut ptr: *mut i32"), "{s}");
    assert!(!s.contains("*ptr"), "{s}");
}

#[test]
fn test_array_local_rewriter_keeps_cast_cursor_index_only() {
    let code = r#"
fn parse_bool(c: i8) -> bool {
    c == 89 || c == 121
}

pub unsafe fn validate_sequence(mut sequence: *mut i8, mut len: usize) -> i32 {
    if len == 0 {
        return 0;
    }
    let mut bools: *mut bool = sequence as *mut bool;
    let mut i: usize = 0;
    while i < len {
        let val: bool = parse_bool(*sequence.offset(i as isize));
        *bools.offset(i as isize) = val;
        i = i.wrapping_add(1);
    }
    if !*bools.offset(0) {
        return -10;
    }
    if len > 1 && (*bools.offset(len.wrapping_sub(1) as isize)) as i32 != 0 {
        return -11;
    }
    0
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(changed, "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("let mut bools_idx: isize"), "{s}");
    assert!(!s.contains("let mut bools: *mut bool"), "{s}");
    assert!(!s.contains("*bools.offset"), "{s}");
}

#[test]
fn test_array_local_map_or_closure_body_rewrites_slice_base_offset() {
    let code = r#"
pub unsafe fn foo(mut raw: *mut i32, mut take: bool, mut k: isize) -> *mut i32 {
    let mut prev: *mut i32 = std::ptr::null_mut();
    if take {
        prev = raw.offset(k);
    }
    *raw.offset(0) = 3;
    prev
}
"#;
    let (s, _) = rewrite_struct_arrays_then_array_local_then_pointer(code, &Config::default());
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("mut raw: &mut [i32]"), "{s}");
    let compact = s.split_whitespace().collect::<String>();
    assert!(
        compact.contains(
            "prev_idx.map_or(std::ptr::null_mut()as*muti32,|idx|((raw)[(idx)asusize..]).as_mut_ptr())"
        ),
        "{s}"
    );
    assert!(!s.contains("(raw).offset(idx as isize)"), "{s}");
}

#[test]
fn test_raw_map_or_with_reference_closure_body_is_not_rewritten() {
    let code = r#"
pub unsafe fn foo(mut opt: Option<&mut i32>) -> *mut i32 {
    opt.as_deref_mut().map_or(std::ptr::null_mut::<i32>(), |_x| _x)
}
"#;
    let (s, _) = rewrite_with_config(code, &Config::default());
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("map_or"), "{s}");
}

#[test]
fn test_non_option_map_or_with_raw_closure_body_is_not_rewritten() {
    let code = r#"
struct Wrapper;

impl Wrapper {
    unsafe fn map_or<F>(self, fallback: *mut i32, f: F) -> *mut i32
    where
        F: FnOnce(usize) -> *mut i32,
    {
        let result = f(0);
        if result.is_null() {
            fallback
        } else {
            result
        }
    }
}

pub unsafe fn foo(wrapper: Wrapper) -> *mut i32 {
    let addr = 0usize;
    wrapper.map_or(std::ptr::null_mut::<i32>(), |idx| (addr as *mut i32).offset(idx as isize))
}
"#;
    let (s, _) = rewrite_with_config(code, &Config::default());
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("wrapper.map_or"), "{s}");
    assert!(s.contains("(addr as *mut i32).offset(idx as isize)"), "{s}");
}

#[test]
fn test_array_local_rewriter_skips_assignment_with_planned_local_in_rhs() {
    let code = r#"
pub unsafe fn foo(mut p: *mut i32) -> i32 {
    let mut q: *mut i32 = std::ptr::null_mut();
    q = p.offset(if q.is_null() { 0 } else { 1 });
    *q
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(!changed, "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("let mut q: *mut i32"), "{s}");
    assert!(s.contains("q = p.offset(if q.is_null()"), "{s}");
}

#[test]
fn test_array_local_rewriter_does_not_treat_local_null_mut_as_null_literal() {
    let code = r#"
pub unsafe fn null_mut() -> *mut i32 {
    0 as *mut i32
}

pub unsafe fn foo(mut p: *mut i32) -> i32 {
    let mut q: *mut i32 = null_mut();
    q = p.add(1);
    *q
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(!changed, "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("let mut q: *mut i32 = null_mut()"), "{s}");
}

#[test]
fn test_array_local_rewriter_rewrites_self_relative_assignment() {
    let code = r#"
pub unsafe fn foo(mut p: *mut i32) -> i32 {
    let mut q: *mut i32 = p.offset(1);
    *p = 1;
    q = q.offset(2);
    *q = 9;
    *q
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(changed, "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("let mut q_idx: isize = (1) as isize"), "{s}");
    assert!(s.contains("q_idx ="), "{s}");
    assert!(s.contains("(q_idx) + ((2) as isize)"), "{s}");
    assert!(!s.contains("let mut q: *mut i32"), "{s}");
    assert!(s.contains("*((p).offset(q_idx) as *mut i32) = 9"), "{s}");
    assert!(!s.contains("q = q.offset"), "{s}");
}

#[test]
fn test_array_local_rewriter_parenthesizes_compound_relative_offset() {
    let code = r#"
pub unsafe fn foo(mut p: *mut i32, n: isize, mask: isize) -> i32 {
    let mut q: *mut i32 = p.offset(1);
    *p = 1;
    q = q.offset(n & mask);
    *q
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(changed, "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("q_idx = (q_idx) + (n & mask)"), "{s}");
    assert!(!s.contains("q_idx = q_idx + n & mask"), "{s}");
}

#[test]
fn test_array_local_rewriter_skips_address_taken_derived_local() {
    let code = r#"
pub unsafe fn foo(mut p: *mut i32, out: *mut *mut i32) {
    let mut q: *mut i32 = p.offset(3);
    let _addr: *mut *mut i32 = &raw mut q;
    *p = 0;
    *q = 1;
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(!changed, "{s}");
    assert!(s.contains("let mut q: *mut i32 = p.offset(3)"), "{s}");
    assert!(s.contains("&raw mut q"), "{s}");
}

#[test]
fn test_array_local_rewriter_skips_unsupported_assignment_source() {
    let code = r#"
pub unsafe fn foo(mut p: *mut i32, r: *mut i32) {
    let mut q: *mut i32 = p.offset(3);
    *p = 0;
    q = r;
    *q = 1;
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(!changed, "{s}");
    assert!(s.contains("let mut q: *mut i32 = p.offset(3)"), "{s}");
    assert!(s.contains("q = r"), "{s}");
}

#[test]
fn test_array_local_rewriter_tracks_index_when_base_is_reassigned() {
    let code = r#"
pub unsafe fn foo(mut p: *mut i32) -> i32 {
    let mut q: *mut i32 = p.offset(1);
    p = p.offset(1);
    *q + *p
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(changed, "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("let mut p_idx: isize = 0isize"), "{s}");
    assert!(s.contains("let mut q_idx: isize"), "{s}");
    assert!(s.contains("(p_idx) + ((1) as isize)"), "{s}");
    assert!(s.contains("p_idx = (p_idx) + ((1) as isize)"), "{s}");
    assert!(s.contains("let mut q: *mut i32"), "{s}");
    assert!(s.contains("*q + *((p).offset(p_idx) as *mut i32)"), "{s}");
    assert!(!s.contains("p = p.offset(1)"), "{s}");
}

#[test]
fn test_array_local_rewriter_preserves_member_before_base_cursor_move() {
    let code = r#"
pub unsafe fn foo(mut p: *mut i32, n: isize) -> i32 {
    let mut prev: *mut i32 = p;
    p = p.offset(n);
    *prev + *p
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(changed, "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("let mut p_idx: isize = 0isize"), "{s}");
    assert!(s.contains("let mut prev_idx: isize = p_idx"), "{s}");
    assert!(s.contains("p_idx = (p_idx) + (n)"), "{s}");
    assert!(s.contains("let mut prev: *mut i32"), "{s}");
    assert!(
        s.contains("*prev + *((p).offset(p_idx) as *mut i32)"),
        "{s}"
    );
    assert!(!s.contains("p = p.offset(n)"), "{s}");
}

#[test]
fn test_pointer_pipeline_runs_array_local_rewriter_before_pointer_rewriter() {
    let code = r#"
pub unsafe fn foo(mut p: *mut i32) -> i32 {
    let mut q: *mut i32 = p.offset(3);
    *p = 1;
    *q = 3;
    *q
}
"#;
    let (s, _) = rewrite_struct_arrays_then_array_local_then_pointer(code, &Config::default());
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("q_idx"), "{s}");
    assert!(!s.contains("let mut q: *mut i32"), "{s}");
    assert!(s.contains("(p)[((q_idx)) as usize] = 3"), "{s}");
}

#[test]
fn test_array_local_rewriter_uses_slice_base_pointer_after_struct_arrays() {
    let code = r#"
pub unsafe fn foo(p: &[i32], n: isize) -> i32 {
    let mut q: *mut i32 = p.as_ptr().offset(n) as *mut i32;
    if q > p.as_ptr() as *mut i32 {
        *q
    } else {
        0
    }
}
"#;
    let (s, array_changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(array_changed, "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("q_idx"), "{s}");
    assert!(s.contains("(p).as_ptr().offset"), "{s}");
    assert!(!s.contains("p.offset"), "{s}");
}

#[test]
fn test_array_local_rewriter_rewrites_wrapped_array_field_pointer_initializers() {
    let code = r#"
#[repr(C)]
pub struct Item {
    pub value: i32,
}

#[repr(C)]
pub struct ResultArray {
    pub data: [Item; 8],
    pub count: i32,
}

pub unsafe fn weighted(mut arr: *mut ResultArray, mut i: isize) -> i32 {
    let mut current: *mut Item =
        &mut *((*arr).data).as_mut_ptr().offset(i) as *mut Item;
    let mut base: *mut Item =
        &mut *((*arr).data).as_mut_ptr().offset(0) as *mut Item;
    let cmp: i32 = if current > base { 1 } else { 0 };
    let weight: isize = current.offset_from(base);
    (*current).value + weight as i32 + cmp
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(
        changed,
        "expected wrapped pointer initializers to be rewritten:\n{s}"
    );
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("let mut current_idx: isize = i"), "{s}");
    assert!(s.contains("let mut base_idx: isize = (0) as isize"), "{s}");
    assert!(s.contains("if current_idx > base_idx"), "{s}");
    assert!(s.contains(".data).as_ptr().offset(current_idx)"), "{s}");
    assert!(!s.contains("let mut current: *mut Item"), "{s}");
    assert!(!s.contains("let mut base: *mut Item"), "{s}");
}

#[test]
fn test_array_local_rewriter_materializes_read_only_field_base_local() {
    let code = r#"
#[repr(C)]
pub struct Bucket {
    pub hash: [usize; 8],
    pub index: [isize; 8],
}

#[repr(C)]
pub struct Table {
    pub storage: *mut Bucket,
    pub len: usize,
}

pub unsafe fn sum_hashes(mut table: *mut Table) -> usize {
    let mut total: usize = 0;
    let mut i: usize = 0;
    while i < (*table).len {
        let mut ob: *mut Bucket = (*table).storage.offset(i as isize);
        let mut j: usize = 0;
        while j < 8 {
            if (*ob).index[j] >= 0 {
                total = total.wrapping_add((*ob).hash[j]);
            }
            j += 1;
        }
        i += 1;
    }
    total
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(changed, "expected materialized read-only rewrite:\n{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("ob_idx"), "{s}");
    assert!(
        s.contains("let ob: *mut Bucket")
            || s.contains("let mut ob: *mut Bucket")
            || s.contains("let ob: *mut crate::Bucket")
            || s.contains("let mut ob: *mut crate::Bucket"),
        "expected ob to stay materialized as a raw pointer before pointer rewriting:\n{s}"
    );
    assert!(
        s.contains("(*ob).index[j as usize]") || s.contains("(*ob).index[j]"),
        "{s}"
    );
    assert!(
        s.contains("(*ob).hash[j as usize]") || s.contains("(*ob).hash[j]"),
        "{s}"
    );
    let storage_offset_uses = s.matches("storage).offset(ob_idx)").count();
    assert!(
        storage_offset_uses <= 1,
        "expected at most one storage offset to materialize ob, got {storage_offset_uses}:\n{s}"
    );
}

#[test]
fn test_struct_array_field_run_from_field_rooted_offset() {
    let code = r#"
#[repr(C)]
pub struct Elem {
    pub x: i32,
}
impl Copy for Elem {}
impl Clone for Elem {
    fn clone(&self) -> Self {
        *self
    }
}

#[repr(C)]
pub struct Group {
    pub a: Elem,
    pub b: Elem,
    pub c: Elem,
    pub tag: i32,
}

pub unsafe fn foo() -> i32 {
    let mut s: Group = Group {
        a: Elem { x: 1 },
        b: Elem { x: 2 },
        c: Elem { x: 3 },
        tag: 4,
    };
    let mut p: *mut Elem = &raw mut s.a;
    let mut q: *mut Elem = p as *mut Elem;
    (*q.offset(1)).x = 7;
    s.b.x
}
"#;
    let (s, bytemuck) = rewrite_struct_arrays_then_pointer(code, &Config::default());
    assert_eq!(bytemuck, BytemuckDependency::None);
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    for include in [
        "pub a: [Elem; 3]",
        "a: [Elem { x: 1 }, Elem { x: 2 }, Elem { x: 3 }]",
        "s.a[1].x",
    ] {
        assert!(s.contains(include), "Expected to find `{include}` in:\n{s}");
    }
    for exclude in ["pub b: Elem", "s.b.x"] {
        assert!(
            !s.contains(exclude),
            "Expected not to find `{exclude}` in:\n{s}",
        );
    }
}

#[test]
fn test_struct_array_rejects_offset_with_different_pointee_type() {
    let code = r#"
#[repr(C)]
pub struct Group {
    pub a: i32,
    pub b: i32,
    pub c: i32,
}

pub unsafe fn foo(s: *mut Group) {
    let p: *mut i32 = &raw mut (*s).a;
    let q: *mut i64 = p as *mut i64;
    let _r = q.offset(1);
}
"#;
    let (s, changed) = rewrite_struct_arrays_with_config(code, &Config::default());
    assert!(!changed, "{s}");
    assert!(s.contains("pub a: i32"), "{s}");
    assert!(s.contains("pub b: i32"), "{s}");
    assert!(s.contains("pub c: i32"), "{s}");
    assert!(!s.contains("pub a: [i32; 3]"), "{s}");
}

#[test]
fn test_struct_array_rejects_offset_with_same_size_different_pointee_type() {
    let code = r#"
#[repr(C)]
pub struct Pair {
    pub key: i32,
    pub value: i32,
}

#[repr(C)]
pub struct Header {
    pub length: usize,
    pub capacity: usize,
    pub payload: *mut core::ffi::c_void,
}

pub unsafe fn foo(items: *mut Pair) -> usize {
    let header = items.offset(-1) as *mut Header;
    (*header).length + (*header).capacity
}
"#;
    let (s, changed) = rewrite_struct_arrays_with_config(code, &Config::default());
    assert!(!changed, "{s}");
    assert!(s.contains("pub length: usize"), "{s}");
    assert!(s.contains("pub capacity: usize"), "{s}");
    assert!(!s.contains("pub length: [usize; 2]"), "{s}");
}

#[test]
fn test_struct_array_rejects_nested_array_element_type() {
    let code = r#"
#[repr(C)]
#[derive(Copy, Clone)]
pub struct c2v {
    pub x: f32,
    pub y: f32,
}

#[repr(C)]
#[derive(Copy, Clone)]
pub struct c2Poly {
    pub count: i32,
    pub verts: [c2v; 8],
    pub norms: [c2v; 8],
}

pub unsafe fn foo(poly: *mut c2Poly) {
    let p: *mut [c2v; 8] = &raw mut (*poly).verts;
    let _q = p.offset(1);
}
"#;
    let (s, changed) = rewrite_struct_arrays_with_config(code, &Config::default());
    assert!(!changed, "{s}");
    assert!(s.contains("pub verts: [c2v; 8]"), "{s}");
    assert!(s.contains("pub norms: [c2v; 8]"), "{s}");
    assert!(!s.contains("pub verts: [[c2v; 8]; 2]"), "{s}");
}

#[test]
fn test_struct_array_rejects_whole_struct_byte_inspection() {
    let code = r#"
#[repr(C)]
#[derive(Copy, Clone)]
pub struct house_t {
    pub floors: i32,
    pub bedrooms: i32,
    pub bathrooms: f64,
}

extern "C" {
    fn print_hex(p: *mut core::ffi::c_uchar, n: core::ffi::c_int);
}

pub unsafe fn foo() {
    let mut house = house_t {
        floors: 2,
        bedrooms: 3,
        bathrooms: 1.5,
    };
    print_hex(
        &mut house as *mut house_t as *mut core::ffi::c_uchar,
        ::core::mem::size_of::<house_t>() as core::ffi::c_int,
    );
}
"#;
    let (s, changed) = rewrite_struct_arrays_with_config(code, &Config::default());
    assert!(!changed, "{s}");
    assert!(s.contains("pub floors: i32"), "{s}");
    assert!(s.contains("pub bedrooms: i32"), "{s}");
    assert!(!s.contains("pub floors: [i32; 2]"), "{s}");
}

#[test]
fn test_struct_array_rejects_partial_literal_group() {
    let code = r#"
#[repr(C)]
pub struct Group {
    pub a: i32,
    pub b: i32,
    pub c: i32,
}

pub unsafe fn foo(s: *mut Group) {
    let _partial = Group { a: 1, ..*s };
    let p: *mut i32 = &raw mut (*s).a;
    let _q = p.offset(1);
}
"#;
    let (s, changed) = rewrite_struct_arrays_with_config(code, &Config::default());
    assert!(!changed, "{s}");
    assert!(s.contains("pub a: i32"), "{s}");
    assert!(s.contains("pub b: i32"), "{s}");
    assert!(s.contains("pub c: i32"), "{s}");
}

#[test]
fn test_struct_array_rejects_offset_of_escape() {
    let code = r#"
#[repr(C)]
pub struct Group {
    pub a: i32,
    pub b: i32,
    pub c: i32,
}

pub unsafe fn foo(s: *mut Group) -> usize {
    let p: *mut i32 = &raw mut (*s).a;
    let _q = p.offset(1);
    ::core::mem::offset_of!(Group, b)
}
"#;
    let (s, changed) = rewrite_struct_arrays_with_config(code, &Config::default());
    assert!(!changed, "{s}");
    assert!(s.contains("pub a: i32"), "{s}");
    assert!(s.contains("pub b: i32"), "{s}");
    assert!(s.contains("pub c: i32"), "{s}");
    assert!(!s.contains("pub a: [i32; 3]"), "{s}");
}

#[test]
fn test_cursor_mut_to_ref_preserves_pos() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo(
    mut end: *const libc::c_int,
    mut count: libc::c_int,
) -> libc::c_int {
    let mut sum: libc::c_int = 0 as libc::c_int;
    while count > 0 {
        sum += *end;
        end = end.offset(-1);
        count -= 1;
    }
    return sum;
}
pub unsafe extern "C" fn bar() -> libc::c_int {
    let mut arr: [libc::c_int; 6] = [1, 2, 3, 4, 5, 6];
    let mut p: *mut libc::c_int = arr.as_mut_ptr();
    *p = 9 as libc::c_int;
    p = p.offset(1 as isize);
    p = p.offset(-1 as isize);
    let mut q: *const libc::c_int = p.offset(4 as isize) as *const libc::c_int;
    return foo(q, 1 as libc::c_int);
}
"#,
        &["SliceCursor::new((p).as_slice())", ".offset_by((4 as"],
        &["}).as_deref()"],
    );
}

/// Fallthrough + Raw: overlapping borrows from struct field `s.data` → both demoted to Raw.
#[test]
fn test_field_ptr_raw() {
    run_test(
        r#"
use ::libc;
#[repr(C)]
pub struct Foo {
    pub data: *mut libc::c_int,
}
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut s: Foo = Foo { data: &mut x };
    let mut p: *mut libc::c_int = s.data;
    let mut q: *mut libc::c_int = s.data;
    *p = 10 as libc::c_int;
    *q = 20 as libc::c_int;
    return *p;
}
"#,
        &["s.data"],
        &["Option<", "&mut ["],
    );
}

/// Raw pointer mutability cast: `p` is *mut (writes through it), `q` is *const
/// (only compared). The comparison `p == q` requires matching types, so a cast
/// is inserted.
#[test]
fn test_raw_ptr_mutability_cast() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 0 as libc::c_int;
    let mut p: *mut libc::c_int = &mut x;
    let mut q: *mut libc::c_int = &mut x;
    *p = 1 as libc::c_int;
    return (p == q) as libc::c_int;
}
"#,
        &["*mut", "*const"],
        &[],
    );
}

/// Return type mutability: function returns a pointer that is never written through,
/// so the return type should become *const.
#[test]
fn test_return_type_mutability() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo(mut x: *mut libc::c_int) -> *mut libc::c_int {
    return x;
}
"#,
        &[
            "pub unsafe extern \"C\" fn foo<'a>(mut x: &'a mut i32)",
            "-> &'a mut i32",
        ],
        &["-> *mut libc::c_int", "*const"],
    );
}

/// Call-site cast: callee's return type mutability changes and the caller
/// needs a cast to match.
#[test]
fn test_call_site_return_type_cast() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo(mut x: *mut libc::c_int) -> *mut libc::c_int {
    return x;
}
pub unsafe extern "C" fn bar() {
    let mut x: libc::c_int = 0 as libc::c_int;
    let mut p: *mut libc::c_int = 0 as *mut libc::c_int;
    let mut q: *mut *mut libc::c_int = &mut p;
    *q = foo(&mut x);
}
"#,
        &[
            "pub unsafe extern \"C\" fn foo<'a>(mut x: &'a mut i32)",
            "-> &'a mut i32",
            "*q = (foo((Some(&mut x)).unwrap())) as *mut i32;",
        ],
        &[
            "pub unsafe extern \"C\" fn foo(mut x: *mut libc::c_int)",
            "-> *mut libc::c_int",
        ],
    );
}

mod ownership_analysis {
    use std::{
        fs,
        path::{Path, PathBuf},
    };

    use points_to::andersen;
    use rustc_hash::{FxHashMap, FxHashSet};
    use rustc_hir::{ItemKind, OwnerNode, def_id::DefId};
    use rustc_middle::{mir::Local, ty::TyCtxt};
    use rustc_span::def_id::LocalDefId;

    use crate::{
        analyses::{
            output_params::compute_output_params,
            ownership::{
                AnalysisKind, CrateCtxt, Ownership, Param,
                ssa::{AnalysisResults, consume::Consume},
                whole_program::WholeProgramAnalysis,
            },
            type_qualifier::foster::mutability::mutability_analysis,
        },
        utils::rustc::RustProgram,
    };

    fn run_compiler<F: FnOnce(TyCtxt<'_>) + Send>(code: &str, f: F) {
        ::utils::compilation::run_compiler_on_str(code, f).unwrap_or_else(|e| e.raise());
    }

    fn collect_program(tcx: TyCtxt<'_>) -> RustProgram<'_> {
        let mut functions = Vec::new();
        let mut structs = Vec::new();
        for maybe_owner in tcx.hir_crate(()).owners.iter() {
            let Some(owner) = maybe_owner.as_owner() else {
                continue;
            };
            let OwnerNode::Item(item) = owner.node() else {
                continue;
            };
            match item.kind {
                ItemKind::Fn { .. } => functions.push(item.owner_id.def_id),
                ItemKind::Struct(..) => structs.push(item.owner_id.def_id),
                _ => {}
            }
        }

        RustProgram {
            tcx,
            functions,
            structs,
        }
    }

    fn compute_param_aliases(
        tcx: TyCtxt<'_>,
    ) -> FxHashMap<LocalDefId, FxHashMap<Local, FxHashSet<Local>>> {
        let arena = typed_arena::Arena::new();
        let tss = utils::ty_shape::get_ty_shapes(&arena, tcx, false);
        let config = andersen::Config {
            use_optimized_mir: false,
            c_exposed_fns: FxHashSet::default(),
        };
        let pre = andersen::pre_analyze(&config, &tss, tcx);
        let points_to = andersen::analyze(&config, &pre, &tss, tcx);

        let mut param_aliases = FxHashMap::default();
        for def_id in tcx.hir_body_owners() {
            let Some(calls) = pre.call_args.get(&def_id) else {
                continue;
            };
            let mut aliases: FxHashMap<_, FxHashSet<_>> = FxHashMap::default();
            let body = tcx.mir_drops_elaborated_and_const_checked(def_id).borrow();
            for call_args in calls {
                for i in 0..body.arg_count {
                    for j in 0..i {
                        let Some(arg_i) = call_args[i] else { continue };
                        let Some(arg_j) = call_args[j] else { continue };
                        let mut sol_i = points_to[arg_i].clone();
                        sol_i.intersect(&points_to[arg_j]);
                        if !sol_i.is_empty() {
                            let i = Local::from_usize(i + 1);
                            let j = Local::from_usize(j + 1);
                            aliases.entry(i).or_default().insert(j);
                            aliases.entry(j).or_default().insert(i);
                        }
                    }
                }
            }
            if !aliases.is_empty() {
                param_aliases.insert(def_id, aliases);
            }
        }

        param_aliases
    }

    fn analyze_program<'tcx>(
        program: &RustProgram<'tcx>,
    ) -> crate::analyses::ownership::whole_program::WholeProgramResults<'tcx> {
        let mutability_result = mutability_analysis(program);
        let aliases: FxHashMap<LocalDefId, FxHashMap<Local, FxHashSet<Local>>> =
            FxHashMap::default();
        let output_params = compute_output_params(program, &mutability_result, &aliases);
        let crate_ctxt = CrateCtxt::new(program);
        <WholeProgramAnalysis as AnalysisKind>::analyze(crate_ctxt, &output_params)
            .expect("ownership analysis should succeed")
    }

    fn find_function(program: &RustProgram<'_>, name: &str) -> DefId {
        program
            .functions
            .iter()
            .map(|did| did.to_def_id())
            .find(|&did| {
                let path = program.tcx.def_path_str(did);
                path.rsplit("::").next() == Some(name)
            })
            .unwrap_or_else(|| panic!("function `{name}` not found"))
    }

    fn collect_guarded_rust_files(path: &Path, files: &mut Vec<PathBuf>) {
        if path.is_dir() {
            for entry in fs::read_dir(path).unwrap_or_else(|err| {
                panic!("failed to read guarded path `{}`: {err}", path.display())
            }) {
                let entry = entry.unwrap_or_else(|err| {
                    panic!("failed to iterate guarded path `{}`: {err}", path.display())
                });
                collect_guarded_rust_files(&entry.path(), files);
            }
            return;
        }

        if path.extension().is_some_and(|ext| ext == "rs") {
            files.push(path.to_path_buf());
        }
    }

    fn forbidden_mir_source_bytes() -> Vec<u8> {
        [b"optimized".as_slice(), b"_mir".as_slice(), b"(".as_slice()].concat()
    }

    #[test]
    fn mir_source_regression_guard_rejects_legacy_callsites() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
        let guarded_paths = [
            root.join("analyses/output_params"),
            root.join("analyses/ownership"),
            root.join("tests.rs"),
        ];
        let needle = forbidden_mir_source_bytes();
        let mut files = Vec::new();
        for path in &guarded_paths {
            collect_guarded_rust_files(path, &mut files);
        }
        files.sort();

        let offenders = files
            .into_iter()
            .filter(|path| {
                let bytes = fs::read(path).unwrap_or_else(|err| {
                    panic!("failed to read guarded file `{}`: {err}", path.display())
                });
                bytes
                    .windows(needle.len())
                    .any(|window| window == needle.as_slice())
            })
            .map(|path| {
                path.strip_prefix(env!("CARGO_MANIFEST_DIR"))
                    .unwrap_or(path.as_path())
                    .display()
                    .to_string()
            })
            .collect::<Vec<_>>();

        assert!(
            offenders.is_empty(),
            "legacy MIR source token found in guarded files:\n{}",
            offenders.join("\n")
        );
    }

    #[test]
    fn overlapping_call_args_form_alias_cluster() {
        run_compiler(
            r#"
pub unsafe fn keep_alias_raw(a: *mut i32, b: *mut i32) -> *mut i32 {
    let _ = b;
    a
}

pub unsafe fn foo() -> *mut i32 {
    let mut x = 7i32;
    let p: *mut i32 = &mut x;
    keep_alias_raw(p, p)
}
"#,
            |tcx| {
                let aliases = compute_param_aliases(tcx);
                let keep_alias_raw = tcx
                    .hir_crate(())
                    .owners
                    .iter()
                    .filter_map(|maybe_owner| maybe_owner.as_owner())
                    .find_map(|owner| {
                        let OwnerNode::Item(item) = owner.node() else {
                            return None;
                        };
                        let ItemKind::Fn { .. } = item.kind else {
                            return None;
                        };
                        (tcx.item_name(item.owner_id.def_id.to_def_id()).as_str()
                            == "keep_alias_raw")
                            .then_some(item.owner_id.def_id)
                    })
                    .expect("keep_alias_raw should exist");

                let keep_alias_raw_aliases = aliases
                    .get(&keep_alias_raw)
                    .expect("expected alias cluster for keep_alias_raw");
                assert!(
                    keep_alias_raw_aliases
                        .get(&Local::from_u32(1))
                        .is_some_and(|locals| locals.contains(&Local::from_u32(2)))
                );
                assert!(
                    keep_alias_raw_aliases
                        .get(&Local::from_u32(2))
                        .is_some_and(|locals| locals.contains(&Local::from_u32(1)))
                );
            },
        );
    }

    #[test]
    fn ownership_from_option_and_display() {
        assert_eq!(Ownership::from(Some(true)), Ownership::Owning);
        assert_eq!(Ownership::from(Some(false)), Ownership::Transient);
        assert_eq!(Ownership::from(None), Ownership::Unknown);

        assert_eq!(Ownership::Owning.to_string(), "&move");
        assert_eq!(Ownership::Transient.to_string(), "&");
        assert_eq!(Ownership::Unknown.to_string(), "&any");
    }

    #[test]
    fn param_helpers_cover_normal_and_output_variants() {
        let normal = Param::Normal(7u8);
        assert!(!normal.is_output());
        assert_eq!(normal.clone().into_input(), 7);
        assert_eq!(normal.clone().into_output(), None);
        assert_eq!(normal.clone().expect_normal(), 7);

        let output = Param::Output(Consume {
            r#use: 11u8,
            def: 13u8,
        });
        assert!(output.is_output());
        assert_eq!(output.clone().into_input(), 11);
        assert_eq!(output.clone().into_output(), Some(13));
        let consume = output.clone().expect_output();
        assert_eq!(consume.r#use, 11);
        assert_eq!(consume.def, 13);

        let mapped = output.map(|x| x as u16 + 1);
        let mapped = mapped.expect_output();
        assert_eq!(mapped.r#use, 12);
        assert_eq!(mapped.def, 14);
    }

    #[test]
    fn malloc_source_marks_return_as_owning() {
        run_compiler(
            r#"
extern "C" {
    fn malloc(size: usize) -> *mut i32;
}

pub unsafe fn alloc_one() -> *mut i32 {
    malloc(4)
}
"#,
            |tcx| {
                let program = collect_program(tcx);
                let results = analyze_program(&program);
                let alloc_one = find_function(&program, "alloc_one");

                let ret = results
                    .fn_sig(alloc_one)
                    .next()
                    .unwrap()
                    .unwrap()
                    .expect_normal();
                assert_eq!(ret, [Ownership::Owning]);
            },
        );
    }

    #[test]
    fn free_sink_clears_ownership_before_return() {
        run_compiler(
            r#"
extern "C" {
    fn malloc(size: usize) -> *mut i32;
    fn free(ptr: *mut i32);
}

pub unsafe fn alloc_then_free() -> *mut i32 {
    let p = malloc(4);
    free(p);
    p
}
"#,
            |tcx| {
                let program = collect_program(tcx);
                let results = analyze_program(&program);
                let did = find_function(&program, "alloc_then_free");

                // `free` is modeled as a sink, so returning the same pointer should not
                // keep it in an owning state.
                let ret = results.fn_sig(did).next().unwrap().unwrap().expect_normal();
                assert_eq!(ret, [Ownership::Transient]);
            },
        );
    }

    #[test]
    fn ownership_propagates_through_local_function_calls() {
        run_compiler(
            r#"
extern "C" {
    fn malloc(size: usize) -> *mut i32;
}

pub unsafe fn alloc() -> *mut i32 {
    malloc(4)
}

pub unsafe fn wrapper() -> *mut i32 {
    alloc()
}
"#,
            |tcx| {
                let program = collect_program(tcx);
                let results = analyze_program(&program);

                let alloc = find_function(&program, "alloc");
                let wrapper = find_function(&program, "wrapper");

                let alloc_ret = results
                    .fn_sig(alloc)
                    .next()
                    .unwrap()
                    .unwrap()
                    .expect_normal();
                let wrapper_ret = results
                    .fn_sig(wrapper)
                    .next()
                    .unwrap()
                    .unwrap()
                    .expect_normal();

                assert_eq!(alloc_ret, [Ownership::Owning]);
                assert_eq!(wrapper_ret, [Ownership::Owning]);
            },
        );
    }

    #[test]
    fn unknown_foreign_calls_are_treated_conservatively() {
        run_compiler(
            r#"
extern "C" {
    fn mystery(ptr: *mut i32) -> *mut i32;
}

pub unsafe fn passthrough_unknown(p: *mut i32) -> *mut i32 {
    mystery(p)
}
"#,
            |tcx| {
                let program = collect_program(tcx);
                let results = analyze_program(&program);
                let did = find_function(&program, "passthrough_unknown");

                let mut sig = results.fn_sig(did);
                let ret = sig.next().unwrap().unwrap().expect_normal();
                let arg = sig.next().unwrap().unwrap().expect_output();

                // For unknown calls, the analysis borrows the destination and only lends args.
                assert_eq!(ret, [Ownership::Transient]);
                assert_eq!(arg.r#use[0], Ownership::Owning);
                assert_eq!(arg.def[0], Ownership::Owning);
            },
        );
    }

    #[test]
    fn mutable_pointer_to_pointer_argument_becomes_output_param() {
        run_compiler(
            r#"
pub unsafe fn write_out(out: *mut *mut i32, value: *mut i32) {
    *out = value;
}
"#,
            |tcx| {
                let program = collect_program(tcx);
                let results = analyze_program(&program);
                let did = find_function(&program, "write_out");

                let mut sig = results.fn_sig(did);
                assert!(sig.next().unwrap().is_none());

                let output_like = sig.next().unwrap().unwrap();
                let passthrough = sig.next().unwrap().unwrap();

                let output_like = output_like.expect_output();
                assert_eq!(output_like.r#use[0], Ownership::Owning);
                assert_eq!(output_like.def[0], Ownership::Owning);
                assert!(matches!(passthrough, Param::Normal(_)));
            },
        );
    }

    #[test]
    fn solidify_marks_return_local_as_owning_for_malloc() {
        run_compiler(
            r#"
extern "C" {
    fn malloc(size: usize) -> *mut i32;
}

pub unsafe fn alloc_one() -> *mut i32 {
    malloc(4)
}
"#,
            |tcx| {
                let program = collect_program(tcx);
                let results = analyze_program(&program);
                let solidified = results.solidify(&program);
                let did = find_function(&program, "alloc_one");

                let return_local = Local::from_u32(0);
                let ret_local = solidified.fn_results(&did).local_result(return_local);
                assert_eq!(ret_local, [Ownership::Owning]);
            },
        );
    }

    #[test]
    fn refinement_reaches_high_precision_for_nested_pointer_output() {
        run_compiler(
            r#"
pub unsafe fn write_out(out: *mut *mut i32, value: *mut i32) {
    *out = value;
}
"#,
            |tcx| {
                let program = collect_program(tcx);
                let results = analyze_program(&program);
                let did = find_function(&program, "write_out");
                assert!(
                    results.precision(&did) >= 2,
                    "nested pointer flow should keep precision >= 2",
                );

                let solidified = results.solidify(&program);
                let output_param = solidified.fn_results(&did).local_result(Local::from_u32(1));
                assert_eq!(output_param.len(), 2);
                assert_eq!(output_param[0], Ownership::Owning);
            },
        );
    }

    #[test]
    fn refinement_drops_precision_for_conflicting_phi_merge() {
        run_compiler(
            r#"
extern "C" {
    fn malloc(size: usize) -> *mut i32;
}

pub unsafe fn phi_merge(flag: bool, p: *mut i32) -> *mut i32 {
    let mut x: *mut i32 = p;
    if flag {
        x = malloc(4);
    }
    x
}
"#,
            |tcx| {
                let program = collect_program(tcx);
                let results = analyze_program(&program);
                let did = find_function(&program, "phi_merge");
                assert_eq!(
                    results.precision(&did),
                    0,
                    "conflicting phi merge should force conservative precision fallback",
                );

                let solidified = results.solidify(&program);
                let body = &*tcx
                    .mir_drops_elaborated_and_const_checked(did.expect_local())
                    .borrow();
                let fn_results = solidified.fn_results(&did);

                let ptr_temporaries = body
                    .local_decls
                    .iter_enumerated()
                    .filter(|(local, decl)| {
                        decl.ty.is_raw_ptr() && local.index() > body.arg_count && local.index() != 0
                    })
                    .map(|(local, _)| local)
                    .collect::<Vec<_>>();

                assert!(
                    !ptr_temporaries.is_empty(),
                    "expected at least one pointer temporary around branch merge",
                );

                assert!(ptr_temporaries.iter().all(|&local| {
                    fn_results
                        .local_result(local)
                        .first()
                        .is_none_or(|ownership| !ownership.is_owning())
                }));
            },
        );
    }

    #[test]
    fn solidify_struct_field_results_are_exposed() {
        run_compiler(
            r#"
#[repr(C)]
pub struct Holder {
    pub p: *mut i32,
}

extern "C" {
    fn malloc(size: usize) -> *mut i32;
}

pub unsafe fn make_holder() -> Holder {
    Holder { p: malloc(4) }
}
"#,
            |tcx| {
                let program = collect_program(tcx);
                let results = analyze_program(&program);
                let solidified = results.solidify(&program);

                let holder = program
                    .structs
                    .iter()
                    .map(|did| did.to_def_id())
                    .find(|&did| tcx.def_path_str(did).rsplit("::").next() == Some("Holder"))
                    .expect("struct `Holder` not found");

                let fields = solidified.struct_results(&holder).collect::<Vec<_>>();
                assert_eq!(fields.len(), 1);
                assert_eq!(fields[0].len(), 1);
            },
        );
    }
}

#[test]
fn test_array_local_rewriter_field_base_group_rewrites_loop_pointers() {
    let code = r#"
#[repr(C)]
pub struct Image {
    pub pix: *mut u8,
    pub w: i32,
    pub h: i32,
}
pub unsafe fn flip(mut img: *mut Image) {
    let mut pix: *mut u8 = (*img).pix;
    let mut w: i32 = (*img).w;
    let mut h: i32 = (*img).h;
    let mut flips: i32 = h / 2;
    let mut i: i32 = 0;
    while i < flips {
        let mut a: *mut u8 = pix.offset((w * i) as isize);
        let mut b: *mut u8 = pix.offset((w * (h - i - 1)) as isize);
        let mut j: i32 = 0;
        while j < w {
            let t: u8 = *a;
            *a = *b;
            *b = t;
            a = a.offset(1);
            b = b.offset(1);
            j += 1;
        }
        i += 1;
    }
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    eprintln!("changed={changed}\n{s}");
    assert!(changed, "expected rewrite to change the code:\n{s}");
    assert!(s.contains("a_idx"), "expected a_idx in:\n{s}");
    assert!(s.contains("b_idx"), "expected b_idx in:\n{s}");
    // pix is never reassigned so it stays as a raw pointer — not rewritten to an index
    assert!(
        s.contains("let mut pix: *mut u8") || s.contains("let pix: *mut u8"),
        "expected pix to remain as a raw pointer in:\n{s}"
    );
    // a and b are only used through indices into pix — no materialized pointer locals
    assert!(
        !s.contains("let mut a: *mut u8") && !s.contains("let a: *mut u8"),
        "expected a NOT to be materialized in:\n{s}"
    );
    assert!(
        !s.contains("let mut b: *mut u8") && !s.contains("let b: *mut u8"),
        "expected b NOT to be materialized in:\n{s}"
    );
    assert!(
        s.contains("pix).offset(a_idx)"),
        "expected pix offset by a_idx in:\n{s}"
    );
    assert!(
        s.contains("pix).offset(b_idx)"),
        "expected pix offset by b_idx in:\n{s}"
    );
}

#[test]
fn test_array_local_rewriter_materializes_mutable_moving_cursors() {
    let code = r#"
#[repr(C)]
pub struct Image {
    pub pix: *mut u8,
    pub w: i32,
    pub h: i32,
}

pub unsafe fn flip(mut img: *mut Image) {
    let mut pix: *mut u8 = (*img).pix;
    let mut w: i32 = (*img).w;
    let mut h: i32 = (*img).h;
    let mut flips: i32 = h / 2;
    let mut i: i32 = 0;
    while i < flips {
        let mut a: *mut u8 = pix.offset((w * i) as isize);
        let mut b: *mut u8 = pix.offset((w * (h - i - 1)) as isize);
        let mut j: i32 = 0;
        while j < w {
            let t: u8 = *a;
            *a = *b;
            *b = t;
            a = a.offset(1);
            b = b.offset(1);
            j += 1;
        }
        i += 1;
    }
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(changed, "expected rewrite to change the code:\n{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("a_idx"), "{s}");
    assert!(s.contains("b_idx"), "{s}");
    // pix is never reassigned — stays as a raw pointer, not rewritten to an index
    assert!(
        s.contains("let mut pix: *mut u8") || s.contains("let pix: *mut u8"),
        "expected pix to remain as raw pointer:\n{s}"
    );
    // a and b become index-only — no separate pointer locals
    assert!(
        !s.contains("let mut a: *mut u8") && !s.contains("let a: *mut u8"),
        "expected a not to be materialized:\n{s}"
    );
    assert!(
        !s.contains("let mut b: *mut u8") && !s.contains("let b: *mut u8"),
        "expected b not to be materialized:\n{s}"
    );
    assert!(
        s.contains("pix).offset(a_idx)"),
        "expected reads/writes through pix offset by a_idx:\n{s}"
    );
    assert!(
        s.contains("pix).offset(b_idx)"),
        "expected reads/writes through pix offset by b_idx:\n{s}"
    );
    assert!(
        s.contains("a_idx = (a_idx) +") || s.contains("a_idx = a_idx +") || s.contains("a_idx +="),
        "expected a_idx to be advanced relative to itself:\n{s}"
    );
    assert!(
        s.contains("b_idx = (b_idx) +") || s.contains("b_idx = b_idx +") || s.contains("b_idx +="),
        "expected b_idx to be advanced relative to itself:\n{s}"
    );
}

#[test]
fn test_array_local_rewriter_skips_materialization_when_pointer_escapes() {
    let code = r#"
#[repr(C)]
pub struct Holder {
    pub data: *mut i32,
}

unsafe extern "C" {
    fn store_pointer(p: *mut i32);
}

pub unsafe fn expose(mut h: *mut Holder, mut i: isize) {
    let mut p: *mut i32 = (*h).data.offset(i);
    store_pointer(p);
    *p = 3;
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    if changed {
        assert!(
            !s.contains("let p: &") && !s.contains("let mut p: &mut"),
            "escaping pointer must not be materialized as a reference:\n{s}"
        );
    }
}

#[test]
fn test_array_local_rewriter_rewrites_reassigned_pointee_field_base_live() {
    // (*s).out is caller-visible: the field write is KEPT live, a shadow
    // counter tracks the advance, and members materialize off the live field
    // with the counter subtracted (approach D).
    let code = r#"
#[repr(C)]
pub struct State {
    pub out: *mut i8,
    pub out_end: *mut i8,
}

pub unsafe fn copy_from_back(mut s: *mut State, mut length: isize, mut distance: isize) -> i32 {
    let mut src: *mut i8 = (*s).out.offset(-distance);
    let mut dst: *mut i8 = (*s).out;
    (*s).out = (*s).out.offset(length);
    *dst = *src;
    dst = dst.offset(1);
    src = src.offset(1);
    *dst as i32 + *src as i32
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(changed, "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    // field write kept live
    assert!(s.contains("(*s).out = (*s).out.offset(length)"), "{s}");
    // shadow counter declared and advanced
    assert!(s.contains("let mut out_idx: isize = 0isize"), "{s}");
    assert!(s.contains("out_idx = (out_idx) + (length)"), "{s}");
    // members are indexes, materialized with - out_idx
    assert!(s.contains("src_idx"), "{s}");
    assert!(s.contains("dst_idx"), "{s}");
    assert!(s.contains("- (out_idx)"), "{s}");
}

#[test]
fn test_array_local_rewriter_field_base_through_aliased_pointer_param() {
    // the root `s` is declared through a pointer alias; the field base
    // (*s).out is a raw pointer and must be offset directly.
    let code = r#"
#[repr(C)]
pub struct State {
    pub out: *mut i8,
    pub out_end: *mut i8,
}
pub type State_t = *mut State;

pub unsafe fn copy_from_back(mut s: State_t, mut length: isize, mut distance: isize) -> i32 {
    let mut src: *mut i8 = (*s).out.offset(-distance);
    let mut dst: *mut i8 = (*s).out;
    (*s).out = (*s).out.offset(length);
    *dst = *src;
    dst = dst.offset(1);
    src = src.offset(1);
    *dst as i32 + *src as i32
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(changed, "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(!s.contains(".as_ptr()"), "{s}");
    assert!(s.contains("src_idx"), "{s}");
}

#[test]
fn test_array_local_rewriter_direct_base_declared_through_pointer_alias() {
    let code = r#"
pub type buf_t = *mut i32;
pub unsafe fn foo(mut p: buf_t) -> i32 {
    let mut q: *mut i32 = p.offset(3);
    *p = 1;
    *q = 3;
    *q
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(changed, "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(!s.contains(".as_ptr()"), "{s}");
    assert!(s.contains("q_idx"), "{s}");
}

#[test]
fn test_array_local_rewriter_raw_field_of_by_value_struct_param() {
    // the root `s` is not a pointer but the field base s.out is; `out` is not
    // the first field, so the base is a field path rather than the root local.
    let code = r#"
#[repr(C)]
pub struct State {
    pub out_end: *mut i8,
    pub out: *mut i8,
}

pub unsafe fn copy_from_back(mut s: State, mut length: isize, mut distance: isize) -> i32 {
    let mut src: *mut i8 = s.out.offset(-distance);
    let mut dst: *mut i8 = s.out;
    s.out = s.out.offset(length);
    *dst = *src;
    dst = dst.offset(1);
    src = src.offset(1);
    *dst as i32 + *src as i32
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(changed, "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(!s.contains(".as_ptr()"), "{s}");
    assert!(s.contains("src_idx"), "{s}");
}

#[test]
fn test_array_local_rewriter_raw_field_through_reference_param() {
    let code = r#"
#[repr(C)]
pub struct State {
    pub out_end: *mut i8,
    pub out: *mut i8,
}

pub unsafe fn copy_from_back(mut s: &mut State, mut length: isize, mut distance: isize) -> i32 {
    let mut src: *mut i8 = (*s).out.offset(-distance);
    let mut dst: *mut i8 = (*s).out;
    (*s).out = (*s).out.offset(length);
    *dst = *src;
    dst = dst.offset(1);
    src = src.offset(1);
    *dst as i32 + *src as i32
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(changed, "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(!s.contains(".as_ptr()"), "{s}");
    assert!(s.contains("src_idx"), "{s}");
}

#[test]
fn test_array_local_rewriter_rewrites_memory_copy_cursors_of_reassigned_pointee_field_base() {
    // (*s).out is caller-visible: the field write is KEPT live (approach D),
    // a shadow counter tracks the advance, and members are index-rewritten.
    let code = r#"
#[repr(C)]
pub struct State {
    pub out: *mut i8,
}

unsafe extern "C" {
    fn memset(ptr: *mut core::ffi::c_void, value: i32, n: usize) -> *mut core::ffi::c_void;
}

pub unsafe fn copy_from_back(mut s: *mut State, mut length: i32, mut distance: i32) {
    let mut src: *mut i8 = (*s).out.offset(-(distance as isize));
    let mut dst: *mut i8 = (*s).out;
    (*s).out = (*s).out.offset(length as isize);
    if distance == 1 {
        memset(dst as *mut core::ffi::c_void, (*src) as i32, length as usize);
    } else {
        while length != 0 {
            length -= 1;
            let fresh = *src;
            src = src.offset(1);
            *dst = fresh;
            dst = dst.offset(1);
        }
    }
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(changed, "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    // field write kept live
    assert!(s.contains("(*s).out ="), "{s}");
    // member index vars present
    assert!(s.contains("src_idx") || s.contains("dst_idx"), "{s}");
    // shadow counter for out declared
    assert!(s.contains("out_idx"), "{s}");
}

#[test]
fn test_array_local_rewriter_rewrites_two_reassigned_pointee_field_bases() {
    // both (*p).a and (*p).b are caller-visible field bases; both are rewritten
    // with the live-field / shadow-counter scheme (approach D).
    let code = r#"
#[repr(C)]
pub struct Pair {
    pub a: *mut i8,
    pub b: *mut i16,
}

pub unsafe fn dual(mut p: *mut Pair, mut da: isize, mut db: isize) -> i32 {
    let mut ax: *mut i8 = (*p).a.offset(1);
    let mut bx: *mut i16 = (*p).b.offset(1);
    (*p).a = (*p).a.offset(da);
    (*p).b = (*p).b.offset(db);
    ax = ax.offset(1);
    bx = bx.offset(1);
    *ax as i32 + *bx as i32
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(changed, "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    // field writes kept live
    assert!(s.contains("(*p).a ="), "{s}");
    assert!(s.contains("(*p).b ="), "{s}");
    // member index vars present
    assert!(s.contains("ax_idx") || s.contains("a_idx"), "{s}");
    assert!(s.contains("bx_idx") || s.contains("b_idx"), "{s}");
}

#[test]
fn test_array_local_rewriter_skips_live_field_base_with_non_self_advance() {
    // the base field is reassigned from a member, not a self-advance,
    // cannot track the counter; the group is dropped and left unrewritten.
    let code = r#"
#[repr(C)]
pub struct State {
    pub out: *mut i8,
}

pub unsafe fn f(mut s: *mut State, mut n: isize) -> i32 {
    let mut cur: *mut i8 = (*s).out.offset(n);
    (*s).out = cur;
    cur = cur.offset(1);
    *cur as i32
}
"#;
    let (s, _changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("(*s).out = cur"), "{s}");
    assert!(!s.contains("out_idx"), "{s}");
}

#[test]
fn test_array_local_rewriter_skips_group_when_member_application_fails() {
    let code = r#"
#[repr(C)]
pub struct ProcessState {
    pub buffer: *mut i8,
}

unsafe extern "C" {
    fn memchr(ptr: *const core::ffi::c_void, ch: i32, n: usize) -> *mut core::ffi::c_void;
}

pub unsafe fn process_buffer(mut state: *mut ProcessState, mut target: i8, mut remaining: usize) -> i32 {
    let mut count: i32 = 0;
    let mut ptr: *mut i8 = (*state).buffer;
    while remaining > 0 {
        let mut found: *mut i8 = memchr(ptr as *const core::ffi::c_void, target as i32, remaining) as *mut i8;
        if found.is_null() {
            break;
        }
        count += 1;
        remaining = remaining.wrapping_sub((found.offset_from(ptr) + 1) as usize);
        ptr = found.offset(1);
    }
    count
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(!changed, "partial group rewrite must be rolled back:\n{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("let mut ptr: *mut i8"), "{s}");
    assert!(s.contains("let mut found: *mut i8"), "{s}");
    assert!(!s.contains("ptr_idx"), "{s}");
}

#[test]
fn test_array_local_rewriter_rejects_size_changing_receiver_cast() {
    // `(p as *mut i8).offset(12)` advances 12 *bytes* past an *mut i32 base;
    // recording index 12 and re-materializing in i32 units would be 48 bytes.
    // the rewriter must leave q untouched.
    let code = r#"
pub unsafe fn foo(mut p: *mut i32) -> i32 {
    let mut q: *mut i32 = (p as *mut i8).offset(12) as *mut i32;
    *p = 1;
    *q = 3;
    *q
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(
        !changed,
        "size-changing receiver cast must not be rewritten:\n{s}"
    );
    assert!(
        s.contains("let mut q: *mut i32"),
        "q must stay a raw pointer:\n{s}"
    );
    assert!(!s.contains("q_idx"), "no index must be derived for q:\n{s}");
}

#[test]
fn test_array_local_rewriter_keeps_offset_then_cast() {
    // offset-then-cast: the index is computed in base (i32) units, the cast is
    // applied to the result, so this stays rewritten (control).
    let code = r#"
pub unsafe fn foo(mut p: *mut i32) -> i32 {
    let mut q: *mut i32 = p.offset(3) as *mut i32;
    *p = 1;
    *q = 3;
    *q
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(changed, "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("let mut q_idx: isize = (3) as isize"), "{s}");
    assert!(!s.contains("let mut q: *mut i32"), "{s}");
}

#[test]
fn test_array_local_rewriter_keeps_equal_size_receiver_cast() {
    // `(p as *const u8).offset(3)` over an *mut i8 base: pointee size is
    // unchanged (1 == 1), so the index unit is correct and the rewrite stands.
    let code = r#"
pub unsafe fn foo(mut p: *mut i8) -> i8 {
    let mut q: *mut i8 = (p as *const u8).offset(3) as *mut i8;
    *p = 1;
    *q = 3;
    *q
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(changed, "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("let mut q_idx: isize = (3) as isize"), "{s}");
    assert!(!s.contains("let mut q: *mut i8"), "{s}");
}

#[test]
fn test_array_local_rewriter_offset_from_not_folded_across_size_cast() {
    // q is a size-changing cast cursor; its offset_from(r) must NOT be folded
    // into an index subtraction, because q has no valid base-unit index.
    let code = r#"
pub unsafe fn foo(mut base: *mut i32) -> isize {
    let mut q: *mut i32 = (base as *mut i8).offset(12) as *mut i32;
    let mut r: *mut i32 = base.offset(1);
    *base = 0;
    *q = 0;
    *r = 0;
    q.offset_from(r)
}
"#;
    let (s, _changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    // r may be independently rewritten to r_idx (no size-changing cast on r's
    // receiver), so we check only that q is the (unrewritten) receiver of
    // offset_from, not that r specifically appears as the argument.
    assert!(
        s.contains("q.offset_from("),
        "offset_from must be preserved:\n{s}"
    );
    assert!(
        !s.contains("q_idx"),
        "no index must be derived for the cast cursor q:\n{s}"
    );
}

#[test]
fn test_array_local_trace_records_selection_and_apply_for_rewritten_group() {
    use crate::rewriter::array_local_trace::{TraceStage, TraceSubject};
    // a simple selectable + rewritten group (mirrors
    // test_array_local_rewriter_rewrites_simple_non_null_derived_local).
    let code = r#"
pub unsafe fn foo(mut p: *mut i32) -> i32 {
    let mut q: *mut i32 = p.offset(3);
    *p = 1;
    *q = 3;
    *q
}
"#;
    let events = array_local_trace_events(code);
    assert!(
        events.iter().any(|e| e.stage == TraceStage::Selection),
        "expected at least one Selection event: {events:#?}"
    );
    assert!(
        events.iter().any(|e| e.stage == TraceStage::Apply
            && matches!(&e.subject, TraceSubject::Member(name) if name == "q")),
        "expected an Apply event for member q: {events:#?}"
    );
}

#[test]
fn test_array_local_trace_reports_anonymous_offset_origin() {
    use crate::rewriter::array_local_trace::{TraceStage, TraceSubject};

    let code = r#"
pub unsafe fn anonymous_offset_member(p: *mut i32) -> i32 {
    let q = p.offset(1);
    let first = *p;
    let second = *q.offset(1);
    first + second
}
"#;
    let events = array_local_trace_events(code);
    assert!(
        events.iter().any(|event| event.stage == TraceStage::Origin
            && matches!(event.subject, TraceSubject::Member(_))
            && event.reason.contains("origin=expression")
            && event.reason.contains("ast=yes")
            && event.reason.contains("shape=offset")),
        "expected an anonymous offset origin event: {events:#?}"
    );
    assert!(
        events.iter().any(|event| event.stage == TraceStage::Origin
            && matches!(event.subject, TraceSubject::Member(_))
            && event
                .reason
                .contains("origin=binding-copy source=_1 represented=yes")),
        "expected a copy of the represented base binding: {events:#?}"
    );
}

#[test]
fn test_array_local_trace_disabled_is_neutral() {
    // enabling the trace must not change the rewritten output, and the disabled
    // trace must record nothing.
    let code = r#"
pub unsafe fn foo(mut p: *mut i32) -> i32 {
    let mut q: *mut i32 = p.offset(3);
    *p = 1;
    *q = 3;
    *q
}
"#;
    let (src_enabled, _events, candidates_enabled) =
        ::utils::compilation::run_compiler_on_str(code, |tcx| {
            crate::rewriter::rewrite_array_local_provenance_trace(&Config::default(), tcx, true)
        })
        .unwrap();
    let (src_disabled, events_disabled, candidates_disabled) =
        ::utils::compilation::run_compiler_on_str(code, |tcx| {
            crate::rewriter::rewrite_array_local_provenance_trace(&Config::default(), tcx, false)
        })
        .unwrap();
    assert!(
        events_disabled.is_empty(),
        "disabled trace must record nothing: {events_disabled:#?}"
    );
    assert_eq!(
        src_enabled, src_disabled,
        "enabling the trace must not change pass output"
    );
    assert_eq!(
        candidates_enabled, candidates_disabled,
        "enabling the trace must not change P1 candidate records"
    );
}

#[test]
fn test_array_local_trace_records_prune_drop_with_assignment_text() {
    use crate::rewriter::array_local_trace::{TraceDecision, TraceStage};
    // q is reassigned via an expression the index rewrite cannot handle, so the
    // prune pass drops it; the trace records a Prune/Dropped event whose reason
    // includes the offending assignment text.
    let code = r#"
pub unsafe fn foo(mut p: *mut i32) -> i32 {
    let mut q: *mut i32 = std::ptr::null_mut();
    q = p.offset(if q.is_null() { 0 } else { 1 });
    *q
}
"#;
    let events = array_local_trace_events(code);
    assert!(
        events.iter().any(|e| e.stage == TraceStage::Prune
            && e.decision == TraceDecision::Dropped
            && e.reason.contains("q.is_null()")),
        "expected a Prune/Dropped event mentioning the offending assignment: {events:#?}"
    );
}

#[test]
fn test_array_local_partial_group_characterization() {
    // characterization of the spec's partial_group() shape. with conditional
    // cursor support (task 2), q's `if`-RHS is now derivable: both branches
    // express as index values relative to `p_idx`, so q is fully index-rewritten.
    let code = r#"
pub unsafe fn partial_group() -> i32 {
    let mut buf = [0i32; 4];
    let mut p = buf.as_mut_ptr();
    let mut q = p.offset(1);
    q = if *p == 0 { p.offset(2) } else { p };
    *p = 1;
    *q = 2;
    *p + *q
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    // the rewritten source must always compile (no undeclared *_idx).
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    // both p and q are now index-rewritten.
    assert!(changed, "p and q should be rewritten: {s}");
    assert!(s.contains("p_idx"), "p rewritten to an index: {s}");
    assert!(
        s.contains("let mut p_idx: isize = 0isize"),
        "p_idx initialized: {s}"
    );
    assert!(s.contains("q_idx"), "q rewritten to an index: {s}");
    assert!(
        s.contains("(buf).as_ptr().offset(p_idx) as *mut i32"),
        "p accesses use buf base with p_idx: {s}"
    );
}

#[test]
fn test_array_local_rewriter_copies_group_member_in_init_and_assignment() {
    // q is initialized and re-assigned by directly copying p (another member of
    // the same {base, p, q} group). both must lower to an index copy q_idx = p_idx.
    let code = r#"
pub unsafe fn foo(mut base: *mut i32, n: isize) -> i32 {
    let mut p: *mut i32 = base.offset(n);
    let mut q: *mut i32 = p;
    *q = 1;
    q = p;
    *q = 2;
    *p + *q
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(changed, "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("p_idx"), "p rewritten: {s}");
    assert!(s.contains("q_idx"), "q rewritten: {s}");
    // both the init and the assignment copy the index.
    assert!(s.matches("q_idx").count() >= 2, "q copied from p_idx: {s}");
    assert!(
        !s.contains("let mut q: *mut i32 = p"),
        "raw copy removed: {s}"
    );
}

#[test]
fn test_array_local_rewriter_rejects_cross_group_copy() {
    // q is copied from `other`, a raw pointer that is NOT in q's group. q must
    // stay raw (item-6 model) and the output must still compile.
    let code = r#"
pub unsafe fn foo(mut base: *mut i32, other: *mut i32, n: isize) -> i32 {
    let mut p: *mut i32 = base.offset(n);
    let mut q: *mut i32 = other;
    *p = 1;
    *q = 2;
    *p + *q
}
"#;
    let (s, _changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(
        s.contains("let mut q: *mut i32 = other"),
        "cross-group copy stays raw: {s}"
    );
    assert!(!s.contains("q_idx"), "q not index-rewritten: {s}");
}

#[test]
fn test_array_local_rewriter_lowers_member_relative_conditional() {
    // p is updated by a conditional whose branches are q.offset(1) and q (a
    // sibling member). it must lower to an index-valued conditional.
    let code = r#"
pub unsafe fn foo(mut base: *mut i32, n: isize) -> i32 {
    let mut p: *mut i32 = base.offset(n);
    let mut q: *mut i32 = p;
    q = q.offset(1);
    p = if *q != 0 { q.offset(1) } else { q };
    *p + *q
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(changed, "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    // the emitted form splits `p_idx =` and `if` across a line break, so check
    // both parts independently.
    assert!(
        s.contains("p_idx ="),
        "p updated via an index assignment: {s}"
    );
    assert!(
        s.contains("if *((base).offset(q_idx)"),
        "condition rewrites *q to base-indexed deref: {s}"
    );
    assert!(
        s.contains("(q_idx) + ((1) as isize)"),
        "then branch is q_idx+1: {s}"
    );
    assert!(s.contains("else { q_idx }"), "else branch is q_idx: {s}");
    assert!(
        !s.contains("p = if"),
        "no raw pointer conditional for p: {s}"
    );
}

#[test]
fn test_array_local_rewriter_lowers_base_relative_conditional() {
    // both branches derive from the base; indices 2 and 0. a second member `p`
    // ensures the planner forms a group (a lone `q = base` with no offset may
    // not trigger planning).
    let code = r#"
pub unsafe fn foo(mut base: *mut i32, c: bool) -> i32 {
    let mut p: *mut i32 = base.offset(1);
    let mut q: *mut i32 = base;
    q = if c { base.offset(2) } else { base };
    *q + *p
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(changed, "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("q_idx"), "q rewritten with index: {s}");
    assert!(!s.contains("q = if"), "no raw pointer conditional: {s}");
}

#[test]
fn test_array_local_rewriter_rejects_conditional_without_else() {
    // a conditional missing an else branch is unsupported; q stays raw.
    let code = r#"
pub unsafe fn foo(mut base: *mut i32, n: isize, c: bool) -> i32 {
    let mut q: *mut i32 = base.offset(n);
    if c { q = q.offset(1); }
    *q
}
"#;
    let (s, _changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    // an `if` statement (no else, not an assignment RHS) is not a conditional
    // cursor update; q's self-advance inside it stays handled as today.
}

#[test]
fn test_array_local_rewriter_rewrites_tu_linkage_read_stdin_shape() {
    // mirrors B02_synthetic/tu_linkage::read_stdin: a local array base with two
    // cursors where q is copied from p (let mut q = p) and p is updated by a
    // conditional (p = if *q != 0 { q.offset(1) } else { q }).  both must rewrite
    // to indices.
    //
    // `total += *q + *p` keeps p live at the same MIR location as q so that the
    // simultaneous-liveness gate in classify_rewrite_groups admits the {buf,p,q}
    // group.  the real B02_synthetic/tu_linkage corpus case also passes the gate
    // (p is materialized and read in the body).
    let code = r#"
pub unsafe fn read_stdin(mut buf: [i32; 64]) -> i32 {
    let mut total: i32 = 0;
    let mut p: *mut i32 = buf.as_mut_ptr();
    while *p != 0 {
        let mut q: *mut i32 = p;
        while *q != 0 && *q != 32 {
            q = q.offset(1);
        }
        total += *q + *p;
        p = if *q != 0 { q.offset(1) } else { q };
    }
    total
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(changed, "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("p_idx"), "p rewritten to an index: {s}");
    assert!(s.contains("q_idx"), "q rewritten to an index: {s}");
    // q is initialized by copying p — let mut q_idx: isize = p_idx.
    assert!(
        s.contains("let mut q_idx: isize = p_idx"),
        "q copy lowered to index copy: {s}"
    );
    // the emitted form splits `p_idx =` and `if` across a line break — check parts.
    assert!(s.contains("p_idx ="), "p updated via index assignment: {s}");
    // no raw pointer offset operations remain for the two cursors.
    assert!(!s.contains("q = q.offset(1)"), "q advance lowered: {s}");
    assert!(!s.contains("p = if *q"), "p conditional lowered: {s}");
    // p is fully index-only: no kept raw pointer or reference binding.
    assert!(
        !s.contains("let mut p: *mut i32") && !s.contains("let mut p: &i32"),
        "p is index-only: {s}"
    );
}

#[test]
fn test_array_local_rewriter_copies_nullable_group_member() {
    // q starts null (Option<isize>) and is later copied from p; the copy must
    // preserve the Option value (q_idx = p_idx), not re-wrap it.
    let code = r#"
pub unsafe fn foo(mut base: *mut i32, n: isize, c: bool) -> i32 {
    let mut p: *mut i32 = std::ptr::null_mut();
    if c { p = base.offset(n); }
    let mut q: *mut i32 = std::ptr::null_mut();
    q = p;
    if !q.is_null() { *q = 7; }
    0
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(changed, "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    // p and q are Option<isize>; the copy is a plain Option assignment.
    assert!(
        s.contains("q_idx = p_idx"),
        "nullable copy preserves the Option: {s}"
    );
    assert!(
        !s.contains("q_idx = Some(p_idx)"),
        "no re-wrap of the Option: {s}"
    );
}

#[test]
fn test_array_local_rewriter_keeps_moving_deref_cursor_index_only() {
    // two cursors that both move and deref (never passed to a call, never stored
    // as a pointer value) stay index-only instead of kept &T references.
    let code = r#"
pub unsafe fn foo(mut base: *mut i32, n: isize) -> i32 {
    let mut p: *mut i32 = base.offset(1);
    let mut q: *mut i32 = base.offset(2);
    let mut total: i32 = 0;
    let mut i: isize = 0;
    while i < n {
        total += *p + *q;
        p = p.offset(1);
        q = q.offset(1);
        i += 1;
    }
    total
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(changed, "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(
        s.contains("p_idx") && s.contains("q_idx"),
        "cursors index-rewritten: {s}"
    );
    assert!(
        !s.contains("let mut p: &i32") && !s.contains("let mut q: &i32"),
        "moving deref cursors are index-only, not kept references: {s}"
    );
}

#[test]
fn test_array_local_rewriter_inline_materializes_call_argument_cursor() {
    // a moving cursor passed to a foreign function stays index-only; the raw
    // pointer is reconstructed inline at the call, with no kept binding.
    let code = r#"
unsafe extern "C" { fn sink(p: *const i32) -> i32; }
pub unsafe fn foo(mut base: *mut i32, n: isize) -> i32 {
    let mut p: *mut i32 = base.offset(1);
    let mut q: *mut i32 = base.offset(2);
    let mut total: i32 = 0;
    let mut i: isize = 0;
    while i < n {
        total += sink(p) + *q;
        p = p.offset(1);
        q = q.offset(1);
        i += 1;
    }
    total
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(changed, "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("p_idx"), "p is index-only: {s}");
    assert!(
        !s.contains("let mut p: *mut i32"),
        "no kept raw pointer for p: {s}"
    );
    assert!(s.contains("sink("), "call preserved: {s}");
}

#[test]
fn test_array_local_rewriter_rewrites_single_base_strstr_cursor() {
    // a cursor initialised from strstr(base, needle) becomes a nullable
    // Option<isize> index initialised via offset_from against the base.
    // q is a second mutable cursor (base + n) that keeps base live in the loop
    // so the simultaneous-liveness gate in classify_rewrite_groups admits the
    // {base, p, q} group.
    let code = r#"
unsafe extern "C" { fn strstr(h: *const i8, n: *const i8) -> *mut i8; }
pub unsafe fn foo(base: *mut i8, needle: *const i8, n: isize) -> i32 {
    let mut p: *mut i8 = strstr(base, needle);
    let mut q: *mut i8 = base.offset(n);
    let mut total: i32 = 0;
    let mut i: isize = 0;
    while i < n {
        if !p.is_null() {
            total += *p as i32;
            p = p.offset(1);
        }
        total += *q as i32;
        q = q.offset(-1);
        i += 1;
    }
    total
}

"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(changed, "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("p_idx"), "p index-rewritten: {s}");
    assert!(s.contains("Option<isize>"), "nullable index: {s}");
    assert!(s.contains("offset_from"), "offset_from init: {s}");
    assert!(
        !s.contains("let mut p: *mut i8"),
        "no kept raw pointer for p: {s}"
    );
}

#[test]
fn test_array_local_allowlist_replays_complete_candidate_with_stable_member_order() {
    // this catches a replay implementation that derives an ID from HashMap
    // iteration or applies only a subset of a provenance rewrite group.
    let code = r#"
pub unsafe fn foo(mut base: *mut i32, n: isize) -> i32 {
    let mut q: *mut i32 = base.offset(2);
    let mut p: *mut i32 = base.offset(1);
    let mut total: i32 = 0;
    let mut i: isize = 0;
    while i < n {
        total += *p + *q;
        p = p.offset(1);
        q = q.offset(1);
        i += 1;
    }
    total
}
"#;
    let trial = rewrite_array_local_provenance_with_allowlist(
        code,
        None,
        &crate::rewriter::profitability::LineageCatalog::default(),
    );
    assert_eq!(trial.candidates.len(), 1, "{trial:#?}");
    let candidate = &trial.candidates[0];
    let artifact_ids = candidate
        .artifacts
        .iter()
        .map(|artifact| artifact.id.clone())
        .collect::<rustc_hash::FxHashSet<_>>();
    assert_eq!(
        artifact_ids.len(),
        candidate.artifacts.len(),
        "{candidate:#?}"
    );
    let crate::rewriter::profitability::CandidateId::ArrayLocal { members, .. } = &candidate.id
    else {
        panic!("array-local pass produced a non-array candidate: {candidate:#?}");
    };
    assert_eq!(
        members.as_slice(),
        &[
            crate::rewriter::profitability::SourceBindingKey::new("p", 0),
            crate::rewriter::profitability::SourceBindingKey::new("q", 0),
        ],
    );
    let accepted = rustc_hash::FxHashSet::from_iter([candidate.id.clone()]);
    let replay = rewrite_array_local_provenance_with_allowlist(
        code,
        Some(&accepted),
        &crate::rewriter::profitability::LineageCatalog::default(),
    );
    assert!(replay.changed, "{}", replay.source);
    assert_eq!(replay.candidates.len(), 1);
    assert!(replay.source.contains("p_idx"), "{}", replay.source);
    assert!(replay.source.contains("q_idx"), "{}", replay.source);
    ::utils::compilation::run_compiler_on_str(&replay.source, ::utils::type_check)
        .expect(&replay.source);
}

#[test]
fn test_array_local_allowlist_omits_unaccepted_group() {
    // an explicit replay allowlist is a hard gate: no matching record means the
    // whole group remains source-identical, regardless of its local cost shape.
    let code = r#"
pub unsafe fn foo(mut base: *mut i32) -> i32 {
    let mut p: *mut i32 = base.offset(1);
    p = p.offset(1);
    *p
}
"#;
    let accepted = rustc_hash::FxHashSet::default();
    let replay = rewrite_array_local_provenance_with_allowlist(
        code,
        Some(&accepted),
        &crate::rewriter::profitability::LineageCatalog::default(),
    );
    assert!(!replay.changed, "{}", replay.source);
    assert!(replay.candidates.is_empty(), "{replay:#?}");
    assert!(replay.source.contains("let mut p: *mut i32"));
    ::utils::compilation::run_compiler_on_str(&replay.source, ::utils::type_check)
        .expect(&replay.source);
}

#[test]
fn test_array_local_profitability_rejection_omits_replay_group() {
    // with raw materializations tied, the compiler-backed reports expose one
    // additional trial unsafe operation, so the shared gate rejects the group.
    let code = r#"
pub unsafe fn foo(mut p: *mut i32) -> i32 {
    let mut q: *mut i32 = p.offset(3);
    *p = 1;
    *q = 3;
    *q
}
"#;
    let trial = rewrite_array_local_provenance_with_allowlist(
        code,
        None,
        &crate::rewriter::profitability::LineageCatalog::default(),
    );
    assert!(trial.changed, "{}", trial.source);
    let trial_report = ::utils::compilation::run_compiler_on_str(&trial.source, |tcx| {
        crate::rewriter::collect_promotion_report(
            &Config::default(),
            tcx,
            &crate::rewriter::profitability::LineageCatalog::default(),
            &trial.artifacts,
        )
    })
    .unwrap();
    let baseline_report = ::utils::compilation::run_compiler_on_str(code, |tcx| {
        crate::rewriter::collect_promotion_report(
            &Config::default(),
            tcx,
            &crate::rewriter::profitability::LineageCatalog::default(),
            &trial.artifacts,
        )
    })
    .unwrap();
    let measurement = crate::rewriter::profitability::CandidateMeasurement {
        baseline: baseline_report.observations[0].metrics.clone(),
        trial: trial_report.observations[0].metrics.clone(),
        unknown_promotions: baseline_report.unknown_attributions
            + trial_report.unknown_attributions,
    };
    assert!(
        matches!(
            crate::rewriter::profitability::decide(measurement.clone()),
            crate::rewriter::profitability::ProfitabilityDecision::Reject {
                reason: crate::rewriter::profitability::RejectionReason::MoreUnsafeOperations,
                ..
            }
        ),
        "{measurement:?}"
    );
    let rejected = rustc_hash::FxHashSet::default();
    let replay = rewrite_array_local_provenance_with_allowlist(
        code,
        Some(&rejected),
        &crate::rewriter::profitability::LineageCatalog::default(),
    );
    assert!(!replay.changed, "{}", replay.source);
    assert!(replay.source.contains("let mut q: *mut i32"));
}

#[test]
fn test_array_local_candidate_keys_distinguish_shadowed_members() {
    // a name-only candidate identity would merge these two lexical `p`
    // bindings. the compiler-backed trial must retain their occurrences.
    let code = r#"
pub unsafe fn foo(mut base: *mut i32) -> i32 {
    let mut total = 0;
    {
        let mut p: *mut i32 = base.offset(1);
        p = p.offset(1);
        total += *p;
    }
    {
        let mut p: *mut i32 = base.offset(2);
        p = p.offset(1);
        total += *p;
    }
    total
}
"#;
    let trial = rewrite_array_local_provenance_with_allowlist(
        code,
        None,
        &crate::rewriter::profitability::LineageCatalog::default(),
    );
    let mut occurrences = trial
        .candidates
        .iter()
        .flat_map(|candidate| match &candidate.id {
            crate::rewriter::profitability::CandidateId::ArrayLocal { members, .. } => members,
            _ => unreachable!("array-local adapter returned a non-array candidate"),
        })
        .filter(|member| member.name == "p")
        .map(|member| member.occurrence)
        .collect::<Vec<_>>();
    occurrences.sort_unstable();
    assert_eq!(occurrences, vec![0, 1], "{trial:#?}");
}

#[test]
fn test_array_local_allowlist_rejects_epoch_parent_not_selected() {
    // replay must not consume an epoch-generated cursor unless the epoch record
    // that created it is selected by the same shared gate.
    let code = r#"
pub unsafe fn foo(mut p: *mut i32, mut r: *mut i32) -> i32 {
    let mut q: *mut i32 = 0 as *mut i32;
    q = p.offset(3);
    *p = 1;
    *q = 3;
    let a: i32 = *q;
    q = r.offset(1);
    *r = 2;
    *q = 5;
    a
}
"#;
    let epoch = rewrite_epoch_split_with_allowlist_config(code, None);
    assert!(epoch.changed, "{}", epoch.source);
    let trial = rewrite_array_local_provenance_with_allowlist(&epoch.source, None, &epoch.lineage);
    assert!(!trial.candidates.is_empty(), "{trial:#?}");
    let accepted = rustc_hash::FxHashSet::from_iter(
        trial
            .candidates
            .iter()
            .map(|candidate| candidate.id.clone()),
    );
    let replay = rewrite_array_local_provenance_with_allowlist(
        &epoch.source,
        Some(&accepted),
        &epoch.lineage,
    );
    assert!(!replay.changed, "{}", replay.source);
    assert!(
        replay.candidates.iter().all(|candidate| {
            candidate.counts.unknown == 1
                && candidate.artifacts.iter().any(|artifact| {
                    artifact.fate == crate::rewriter::profitability::ArtifactFate::Unknown
                })
        }),
        "{replay:#?}"
    );
    assert!(replay.source.contains("q_0"));
    ::utils::compilation::run_compiler_on_str(&replay.source, ::utils::type_check)
        .expect(&replay.source);
}

#[test]
fn test_array_local_allowlist_fails_closed_for_ambiguous_epoch_lineage() {
    // duplicate lineage attribution is ambiguous even when the array candidate
    // itself is allowlisted, so replay leaves the complete group untouched.
    let code = r#"
pub unsafe fn foo(mut base: *mut i32, n: isize) -> i32 {
    let mut p: *mut i32 = base.offset(1);
    let mut q: *mut i32 = base.offset(2);
    p = p.offset(n);
    q = q.offset(1);
    *p + *q
}
"#;
    let trial = rewrite_array_local_provenance_with_allowlist(
        code,
        None,
        &crate::rewriter::profitability::LineageCatalog::default(),
    );
    assert_eq!(trial.candidates.len(), 1, "{trial:#?}");
    let candidate = &trial.candidates[0];
    let crate::rewriter::profitability::CandidateId::ArrayLocal { function, .. } = candidate.id
    else {
        unreachable!("expected an array-local candidate");
    };
    let mut lineage = crate::rewriter::profitability::LineageCatalog::default();
    lineage.insert(
        function,
        "p",
        crate::rewriter::profitability::CandidateId::epoch(
            function,
            crate::rewriter::profitability::SourceBindingKey::new("scratch", 0),
        ),
        0,
    );
    lineage.insert(
        function,
        "p",
        crate::rewriter::profitability::CandidateId::epoch(
            function,
            crate::rewriter::profitability::SourceBindingKey::new("other", 0),
        ),
        0,
    );
    let accepted = rustc_hash::FxHashSet::from_iter([candidate.id.clone()]);
    let replay = rewrite_array_local_provenance_with_allowlist(code, Some(&accepted), &lineage);
    assert!(!replay.changed, "{}", replay.source);
    assert!(
        replay
            .candidates
            .iter()
            .any(|candidate| candidate.counts.unknown == 1)
    );
    assert!(replay.source.contains("let mut p: *mut i32"));
}

// ── epoch split (pointer-pass stage before array-local provenance) ────────────

fn rewrite_epoch_split_with_config(code: &str, config: &Config) -> (String, bool) {
    ::utils::compilation::run_compiler_on_str(code, |tcx| rewrite_epoch_split(config, tcx)).unwrap()
}

fn analyze_epoch_split_candidates_with_config(code: &str) -> crate::rewriter::EpochSplitTrialPlan {
    ::utils::compilation::run_compiler_on_str(code, |tcx| {
        crate::rewriter::analyze_epoch_split_candidates(tcx)
    })
    .unwrap()
}

fn rewrite_epoch_split_with_allowlist_config(
    code: &str,
    accepted: Option<&rustc_hash::FxHashSet<crate::rewriter::profitability::CandidateId>>,
) -> crate::rewriter::EpochSplitRewriteResult {
    ::utils::compilation::run_compiler_on_str(code, |tcx| {
        crate::rewriter::rewrite_epoch_split_with_allowlist(&Config::default(), tcx, accepted)
    })
    .unwrap()
}

fn run_epoch_split_test(code: &str, includes: &[&str], excludes: &[&str]) {
    let (s, _) = rewrite_epoch_split_with_config(code, &Config::default());
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    for include in includes {
        assert!(s.contains(include), "Expected to find `{include}` in:\n{s}");
    }
    for exclude in excludes {
        assert!(
            !s.contains(exclude),
            "Expected not to find `{exclude}` in:\n{s}"
        );
    }
}

#[test]
fn test_epoch_split_skips_single_base() {
    // a single-base scratch local is NOT split: only genuine multi-base reuse is
    // split, so the original binding and its sole assignment are left untouched.
    run_epoch_split_test(
        r#"
pub unsafe extern "C" fn f(mut a: *mut i8) -> *mut i8 {
    let mut x: *mut i8 = 0 as *mut i8;
    x = a;
    return x;
}
        "#,
        &["let mut x: *mut i8 = 0 as *mut i8", "x = a", "return x"],
        &["x_0"],
    )
}

#[test]
fn test_epoch_split_sequential_bases() {
    // two unrelated bases through one scratch local -> two epoch lets.
    run_epoch_split_test(
        r#"
pub unsafe extern "C" fn f(mut a: *mut i8, mut b: *mut i8) -> *mut i8 {
    let mut x: *mut i8 = 0 as *mut i8;
    x = a;
    let _c: i8 = *x;
    x = b;
    return x;
}
        "#,
        &[
            "let mut x_0: *mut i8 = a",
            "let mut x_1: *mut i8 = b",
            "_c: i8 = *x_0",
            "return x_1",
        ],
        &["let mut x: *mut i8 = 0 as *mut i8"],
    )
}

#[test]
fn test_epoch_split_trial_records_stable_generated_lineage() {
    let code = r#"
pub unsafe extern "C" fn f(mut a: *mut i8, mut b: *mut i8) -> *mut i8 {
    let mut x: *mut i8 = 0 as *mut i8;
    x = a;
    let _c: i8 = *x;
    x = b;
    x
}
    "#;
    let trial = analyze_epoch_split_candidates_with_config(code);
    assert_eq!(trial.candidates.len(), 1, "{trial:?}");
    let candidate = &trial.candidates[0];
    assert_eq!(candidate.generated_epochs.len(), 2, "{candidate:?}");
    assert_eq!(candidate.generated_epochs[0].name, "x_0");
    assert_eq!(candidate.generated_epochs[0].ordinal, 0);
    assert_eq!(candidate.generated_epochs[1].name, "x_1");
    assert_eq!(candidate.generated_epochs[1].ordinal, 1);
    assert_eq!(
        trial.lineage.lookup(
            match candidate.id {
                crate::rewriter::profitability::CandidateId::Epoch { function, .. } => function,
                _ => unreachable!("epoch split produced a non-epoch candidate"),
            },
            "x_1",
        ),
        Some((&candidate.id, 1)),
    );
    assert!(candidate.artifacts.iter().any(|artifact| {
        artifact.ownership == crate::rewriter::profitability::ArtifactOwnership::Baseline
            && artifact.fate == crate::rewriter::profitability::ArtifactFate::Eliminated
            && artifact.id.ordinal == usize::MAX
    }));
    assert_eq!(
        candidate
            .artifacts
            .iter()
            .filter(|artifact| {
                artifact.ownership == crate::rewriter::profitability::ArtifactOwnership::Trial
                    && artifact.fate == crate::rewriter::profitability::ArtifactFate::RemainsRaw
            })
            .count(),
        2,
    );
}

#[test]
fn test_epoch_split_allowlist_rejects_raw_increasing_trial() {
    // the shared downstream report proves both generated epochs remain raw, so
    // the shared profitability decision rejects the raw-increasing trial.
    let code = r#"
pub unsafe extern "C" fn f(
    mut a: *mut core::ffi::c_void,
    mut b: *mut core::ffi::c_void,
) -> *mut core::ffi::c_void {
    let mut x: *mut core::ffi::c_void = 0 as *mut core::ffi::c_void;
    x = a;
    let _is_null: bool = x.is_null();
    x = b;
    x
}
    "#;
    let trial = rewrite_epoch_split_with_allowlist_config(code, None);
    let trial_report = ::utils::compilation::run_compiler_on_str(&trial.source, |tcx| {
        crate::rewriter::collect_promotion_report(
            &Config::default(),
            tcx,
            &trial.lineage,
            &trial.artifacts,
        )
    })
    .unwrap();
    assert_eq!(
        trial_report.observations[0]
            .artifacts
            .iter()
            .filter(|artifact| {
                artifact.ownership == crate::rewriter::profitability::ArtifactOwnership::Trial
                    && artifact.fate == crate::rewriter::profitability::ArtifactFate::RemainsRaw
            })
            .count(),
        2,
    );
    let mut baseline_artifact = trial.candidates[0].artifacts[0].clone();
    baseline_artifact.ownership = crate::rewriter::profitability::ArtifactOwnership::Trial;
    baseline_artifact.fate = crate::rewriter::profitability::ArtifactFate::RemainsRaw;
    let baseline_report = ::utils::compilation::run_compiler_on_str(code, |tcx| {
        crate::rewriter::collect_promotion_report(
            &Config::default(),
            tcx,
            &crate::rewriter::profitability::LineageCatalog::default(),
            &[baseline_artifact],
        )
    })
    .unwrap();
    let measurement = crate::rewriter::profitability::CandidateMeasurement {
        baseline: baseline_report.observations[0].metrics.clone(),
        trial: trial_report.observations[0].metrics.clone(),
        unknown_promotions: baseline_report.unknown_attributions
            + trial_report.unknown_attributions,
    };
    assert!(
        matches!(
            crate::rewriter::profitability::decide(measurement.clone()),
            crate::rewriter::profitability::ProfitabilityDecision::Reject {
                reason: crate::rewriter::profitability::RejectionReason::MoreRawMaterializations,
                ..
            }
        ),
        "{measurement:?}",
    );
    let accepted = rustc_hash::FxHashSet::default();
    let replay = rewrite_epoch_split_with_allowlist_config(code, Some(&accepted));
    assert!(!replay.changed, "{}", replay.source);
    assert!(replay.candidates.is_empty());
    assert!(replay.artifacts.is_empty());
    assert!(
        replay
            .source
            .contains("let mut x: *mut core::ffi::c_void = 0 as *mut core::ffi::c_void")
    );
    assert!(replay.source.contains("x = a"));
    assert!(replay.source.contains("x = b"));
    ::utils::compilation::run_compiler_on_str(&replay.source, ::utils::type_check)
        .expect(&replay.source);
}

#[test]
fn test_epoch_split_allowlist_replays_complete_promotable_candidate() {
    // the generated locals are proven promotable by the downstream report; the
    // gate can therefore select this complete scratch-local candidate for replay.
    let code = r#"
pub unsafe fn f() -> i32 {
    let mut a: i32 = 1;
    let mut b: i32 = 2;
    let mut x: *mut i32 = 0 as *mut i32;
    x = &mut a;
    *x = 3;
    x = &mut b;
    *x
}
    "#;
    let trial = analyze_epoch_split_candidates_with_config(code);
    let accepted = rustc_hash::FxHashSet::from_iter([trial.candidates[0].id.clone()]);
    let result = rewrite_epoch_split_with_allowlist_config(code, Some(&accepted));
    assert!(result.changed, "{}", result.source);
    assert_eq!(result.candidates.len(), 1);
    assert_eq!(result.candidates[0].generated_epochs.len(), 2);
    assert!(result.source.contains("let mut x_0: *mut i32 = &mut a"));
    assert!(result.source.contains("let mut x_1: *mut i32 = &mut b"));
    assert!(
        !result
            .source
            .contains("let mut x: *mut i32 = 0 as *mut i32")
    );
    ::utils::compilation::run_compiler_on_str(&result.source, ::utils::type_check)
        .expect(&result.source);
    let report = ::utils::compilation::run_compiler_on_str(&result.source, |tcx| {
        crate::rewriter::collect_promotion_report(
            &Config::default(),
            tcx,
            &result.lineage,
            &result.artifacts,
        )
    })
    .unwrap();
    assert!(report.observations[0].artifacts.iter().any(|artifact| {
        artifact.ownership == crate::rewriter::profitability::ArtifactOwnership::Trial
            && matches!(
                artifact.fate,
                crate::rewriter::profitability::ArtifactFate::Promoted(_)
            )
    }));
}

#[test]
fn test_epoch_split_allowlist_skips_missing_candidate_identity() {
    let code = r#"
pub unsafe extern "C" fn f(mut a: *mut i8, mut b: *mut i8) -> *mut i8 {
    let mut x: *mut i8 = 0 as *mut i8;
    x = a;
    let _c: i8 = *x;
    x = b;
    x
}
    "#;
    let trial = analyze_epoch_split_candidates_with_config(code);
    let crate::rewriter::profitability::CandidateId::Epoch { function, .. } =
        &trial.candidates[0].id
    else {
        unreachable!("epoch split produced a non-epoch candidate");
    };
    let accepted =
        rustc_hash::FxHashSet::from_iter([crate::rewriter::profitability::CandidateId::epoch(
            *function,
            crate::rewriter::profitability::SourceBindingKey::new("missing", 0),
        )]);
    let result = rewrite_epoch_split_with_allowlist_config(code, Some(&accepted));
    assert!(!result.changed, "{}", result.source);
    assert!(result.candidates.is_empty());
    assert!(result.source.contains("let mut x: *mut i8 = 0 as *mut i8"));
}

#[test]
fn test_epoch_split_allowlist_skips_ambiguous_candidate_identity() {
    let code = r#"
pub unsafe extern "C" fn f(mut a: *mut i8, mut b: *mut i8) -> *mut i8 {
    let mut x: *mut i8 = 0 as *mut i8;
    x = a;
    let _c: i8 = *x;
    x = b;
    x
}
    "#;
    let mut trial = analyze_epoch_split_candidates_with_config(code);
    let candidate = trial.candidates[0].clone();
    let accepted = rustc_hash::FxHashSet::from_iter([candidate.id.clone()]);
    // a duplicated record models an identity collision discovered during replay.
    trial.candidates.push(candidate);
    let (_, selected, lineage) = trial.select(Some(&accepted));
    assert!(selected.is_empty());
    assert!(
        lineage
            .lookup_all(
                match &accepted.iter().next().unwrap() {
                    crate::rewriter::profitability::CandidateId::Epoch { function, .. } =>
                        *function,
                    _ => unreachable!("epoch split produced a non-epoch candidate"),
                },
                "x_0",
            )
            .is_none()
    );
}

#[test]
fn test_epoch_split_same_epoch_movement() {
    // `.offset` on the same local keeps the epoch and stays an assignment (not a
    // `let`); a later distinct base gives the local a second epoch so it splits.
    run_epoch_split_test(
        r#"
pub unsafe extern "C" fn f(mut a: *mut i8, mut b: *mut i8) -> *mut i8 {
    let mut x: *mut i8 = 0 as *mut i8;
    x = a;
    x = x.offset(1 as isize);
    let _c: i8 = *x;
    x = b;
    return x;
}
        "#,
        &[
            "let mut x_0: *mut i8 = a",
            "x_0 = x_0.offset",
            "let mut x_1: *mut i8 = b",
            "return x_1",
        ],
        &["let mut x: *mut i8 = 0 as *mut i8"],
    )
}

#[test]
fn test_epoch_split_rejects_addr_taken() {
    // the local is rejected because it is address-taken (`&mut x`), leaving the
    // scratch local unchanged.
    run_epoch_split_test(
        r#"
pub unsafe extern "C" fn f(mut a: *mut u8) -> *mut u8 {
    let mut x: *mut u8 = 0 as *mut u8;
    x = a;
    x = x.wrapping_add(1 as usize);
    let p: *mut *mut u8 = &mut x;
    return x;
}
        "#,
        &["let mut x: *mut u8 = 0 as *mut u8"],
        &["x_0"],
    )
}

#[test]
fn test_epoch_split_branch_contained() {
    // two branch-contained epochs (one per arm), each used only inside its arm and
    // not after the join -> the local has two epochs and splits within each branch.
    run_epoch_split_test(
        r#"
extern "C" {
    fn foo(_: *mut i8);
}
pub unsafe extern "C" fn f(mut a: *mut i8, mut b: *mut i8, cond: i32) {
    let mut x: *mut i8 = 0 as *mut i8;
    if cond != 0 {
        x = a;
        foo(x);
    } else {
        x = b;
        foo(x);
    }
}
        "#,
        &[
            "let mut x_0: *mut i8 = a",
            "foo(x_0)",
            "let mut x_1: *mut i8 = b",
            "foo(x_1)",
        ],
        &["let mut x: *mut i8 = 0 as *mut i8"],
    )
}

#[test]
fn test_epoch_split_rejects_cross_join_use() {
    // one branch assigns; the post-if use may see old-or-new -> reject, preserve write.
    run_epoch_split_test(
        r#"
pub unsafe extern "C" fn f(mut a: *mut i8, cond: i32) -> *mut i8 {
    let mut x: *mut i8 = 0 as *mut i8;
    if cond != 0 {
        x = a;
    }
    return x;
}
        "#,
        &["let mut x: *mut i8 = 0 as *mut i8", "x = a", "return x"],
        &["x_0"],
    )
}

#[test]
fn test_epoch_split_rejects_loop_base_change() {
    // a base change inside a loop cannot be promoted to a `let` -> reject.
    run_epoch_split_test(
        r#"
pub unsafe extern "C" fn f(mut a: *mut i8, n: i32) -> *mut i8 {
    let mut x: *mut i8 = 0 as *mut i8;
    let mut i: i32 = 0;
    while i < n {
        x = a;
        i += 1;
    }
    return x;
}
        "#,
        &["let mut x: *mut i8 = 0 as *mut i8", "x = a"],
        &["x_0"],
    )
}

#[test]
fn test_epoch_split_loop_same_epoch_movement() {
    // incoming epoch, loop only moves it (renamed, no `let` in loop); a later
    // distinct base gives the local a second epoch so it splits.
    run_epoch_split_test(
        r#"
pub unsafe extern "C" fn f(mut a: *mut i8, mut b: *mut i8, n: i32) -> *mut i8 {
    let mut x: *mut i8 = 0 as *mut i8;
    x = a;
    let mut i: i32 = 0;
    while i < n {
        x = x.offset(1 as isize);
        i += 1;
    }
    x = b;
    return x;
}
        "#,
        &[
            "let mut x_0: *mut i8 = a",
            "x_0 = x_0.offset",
            "let mut x_1: *mut i8 = b",
            "return x_1",
        ],
        &["let mut x: *mut i8 = 0 as *mut i8"],
    )
}

#[test]
fn test_epoch_split_use_kinds() {
    // deref, null check, call arg, cast, and pointer-method uses all rename to the
    // epoch local; a second distinct base gives the local two epochs so it splits.
    run_epoch_split_test(
        r#"
pub unsafe extern "C" fn use_ptr(p: *mut i8) {}
pub unsafe extern "C" fn f(mut a: *mut i8, mut b: *mut i8) -> i32 {
    let mut x: *mut i8 = 0 as *mut i8;
    x = a;
    let d: i8 = *x;                 // deref
    if !x.is_null() {               // null check + pointer method
        use_ptr(x);                 // call argument
        let c: *const i8 = x as *const i8; // cast
    }
    x = b;
    return d as i32;
}
        "#,
        &[
            "let mut x_0: *mut i8 = a",
            "*x_0",
            "x_0.is_null()",
            "use_ptr(x_0)",
            "x_0 as *const i8",
            "let mut x_1: *mut i8 = b",
        ],
        &["let mut x: *mut i8 = 0 as *mut i8"],
    )
}

#[test]
fn test_epoch_split_parse_uname_shape() {
    run_epoch_split_test(
        r#"
extern "C" {
    fn strstr(_: *const i8, _: *const i8) -> *mut i8;
    fn get_os_arch(_: *mut i8) -> *mut i8;
    fn use_c(_: *mut i8);
}
pub unsafe extern "C" fn f(mut uname: *mut i8, cond: i32) {
    let mut str_tmp: *mut i8 = 0 as *mut i8;
    str_tmp = strstr(uname, uname);
    if cond != 0 {
        str_tmp = str_tmp.offset(7 as isize);
        use_c(str_tmp);
    } else {
        str_tmp = get_os_arch(uname);
        if !str_tmp.is_null() {
            use_c(str_tmp);
        }
    }
}
        "#,
        &[
            "let mut str_tmp_0: *mut i8 = strstr",
            "str_tmp_0 = str_tmp_0.offset",
            "let mut str_tmp_1: *mut i8 = get_os_arch",
            "str_tmp_1.is_null()",
        ],
        &["let mut str_tmp: *mut i8 = 0 as *mut i8"],
    )
}

#[test]
fn test_epoch_split_rejects_epoch_escaping_block() {
    // two epochs where the second is created inside a nested block and then used
    // after the block: the block-scoped epoch `let` would be out of scope, so the
    // whole local is rejected (left unsplit) rather than dangling.
    run_epoch_split_test(
        r#"
pub unsafe extern "C" fn f(mut a: *mut i8, mut b: *mut i8) -> *mut i8 {
    let mut x: *mut i8 = 0 as *mut i8;
    x = a;
    'c_blk: {
        x = b;
    }
    return x;
}
        "#,
        &[
            "let mut x: *mut i8 = 0 as *mut i8",
            "x = a",
            "x = b",
            "return x",
        ],
        &["x_0", "x_1"],
    )
}

#[test]
fn test_epoch_split_then_array_local_index_backing() {
    // the integration the stage exists for: a multi-base scratch local splits into
    // per-epoch locals, and the array-local pass then index-rewrites each epoch
    // against its own base. without the split, `q` is multi-base and the
    // array-local pass cannot rewrite it at all.
    let code = r#"
pub unsafe fn foo(mut p: *mut i32, mut r: *mut i32) -> i32 {
    let mut q: *mut i32 = 0 as *mut i32;
    q = p.offset(3);
    *p = 1;
    *q = 3;
    let a: i32 = *q;
    q = r.offset(1);
    *r = 2;
    *q = 5;
    a
}
"#;
    let config = Config::default();
    let (split, changed) = rewrite_epoch_split_with_config(code, &config);
    assert!(changed, "{split}");
    let (s, changed) = rewrite_array_local_provenance_with_config(&split, &config);
    assert!(changed, "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("let mut q_0_idx: isize = (3) as isize"), "{s}");
    assert!(s.contains("let mut q_1_idx: isize = (1) as isize"), "{s}");
    assert!(s.contains("*((p).offset(q_0_idx) as *mut i32) = 3"), "{s}");
    assert!(s.contains("*((r).offset(q_1_idx) as *mut i32) = 5"), "{s}");
    assert!(!s.contains("let mut q: *mut i32"), "{s}");
}

#[test]
fn gated_pointer_prepasses_preserve_trial_selection_and_replay_order() {
    use crate::rewriter::profitability::{
        CandidateId, ProfitabilityDecision, ProfitabilityMetric, ProfitabilityMetrics,
    };
    // this fixture has one whole-local epoch candidate and array-local groups
    // derived from its generated epochs. The driver must finish the complete
    // in-memory trial before restoring the checkpoint and replaying IDs.
    let code = r#"
pub unsafe fn foo(mut p: *mut i32, mut r: *mut i32) -> i32 {
    let mut q: *mut i32 = 0 as *mut i32;
    q = p.offset(3);
    *p = 1;
    *q = 3;
    let a: i32 = *q;
    q = r.offset(1);
    *r = 2;
    *q = 5;
    a
}
"#;

    let (result, final_source) = run_gated_prepasses_then_pointer(code, &Config::default());
    assert_eq!(
        result.phases,
        vec![
            GatedPrepassPhase::EpochTrial,
            GatedPrepassPhase::AliasingTrial,
            GatedPrepassPhase::ArrayTrial,
            GatedPrepassPhase::DownstreamReport,
            GatedPrepassPhase::ArraySelection,
            GatedPrepassPhase::EpochSelection,
            GatedPrepassPhase::RestoreCheckpoint,
            GatedPrepassPhase::EpochReplay,
            GatedPrepassPhase::AliasingReplay,
            GatedPrepassPhase::ArrayReplay,
        ]
    );
    assert_eq!((result.accepted_epochs, result.rejected_epochs), (1, 0));
    assert_eq!((result.accepted_arrays, result.rejected_arrays), (2, 0));
    assert_eq!(result.decisions.len(), 3);
    let mut saw_p = false;
    let mut saw_r = false;
    let mut saw_epoch = false;
    for record in &result.decisions {
        let ProfitabilityDecision::Accept {
            measurement,
            deciding_metric: ProfitabilityMetric::RawMaterializations,
        } = &record.decision
        else {
            panic!("unexpected profitability decision: {record:?}");
        };
        match &record.candidate {
            CandidateId::ArrayLocal { base, .. } if base.name == "p" => {
                saw_p = true;
                assert_eq!(
                    (measurement.baseline.clone(), measurement.trial.clone()),
                    (
                        ProfitabilityMetrics {
                            raw_materializations: 1,
                            unsafe_operations: 4,
                            dereferences: 3,
                        },
                        ProfitabilityMetrics {
                            raw_materializations: 0,
                            unsafe_operations: 5,
                            dereferences: 3,
                        },
                    )
                );
            }
            CandidateId::ArrayLocal { base, .. } if base.name == "r" => {
                saw_r = true;
                assert_eq!(
                    (measurement.baseline.clone(), measurement.trial.clone()),
                    (
                        ProfitabilityMetrics {
                            raw_materializations: 1,
                            unsafe_operations: 3,
                            dereferences: 2,
                        },
                        ProfitabilityMetrics {
                            raw_materializations: 0,
                            unsafe_operations: 3,
                            dereferences: 2,
                        },
                    )
                );
            }
            CandidateId::Epoch { binding, .. } if binding.name == "q" => {
                saw_epoch = true;
                assert_eq!(
                    (measurement.baseline.clone(), measurement.trial.clone()),
                    (
                        ProfitabilityMetrics {
                            raw_materializations: 1,
                            unsafe_operations: 5,
                            dereferences: 3,
                        },
                        ProfitabilityMetrics {
                            raw_materializations: 0,
                            unsafe_operations: 6,
                            dereferences: 3,
                        },
                    )
                );
            }
            _ => panic!("unexpected candidate: {record:?}"),
        }
        assert_eq!(measurement.unknown_promotions, 0);
    }
    assert!((saw_p && saw_r && saw_epoch), "{:#?}", result.decisions);
    assert!(!result.combined_trial_failed);
    ::utils::compilation::run_compiler_on_str(&final_source, ::utils::type_check)
        .expect(&final_source);
}

#[test]
fn gated_pointer_prepasses_uses_each_reported_metric_as_the_decider() {
    use crate::rewriter::{
        CandidateObservation, array_local_index_rewriter,
        profitability::{
            CandidateId, ProfitabilityDecision, ProfitabilityMetric, ProfitabilityMetrics,
            SourceBindingKey,
        },
    };

    let id = CandidateId::array_local(
        rustc_span::def_id::DefPathHash::default(),
        SourceBindingKey::new("base", 0),
        vec![SourceBindingKey::new("member", 0)],
    );
    let candidate = array_local_index_rewriter::ArrayLocalCandidateRecord {
        id: id.clone(),
        artifacts: Vec::new(),
        counts: array_local_index_rewriter::ArrayLocalArtifactCounts::default(),
        upstream_origins: Vec::new(),
    };
    let observation = |metrics| CandidateObservation {
        candidate: id.clone(),
        artifacts: Vec::new(),
        metrics,
        unknown_attributions: 0,
    };

    for (baseline, trial, deciding_metric) in [
        (
            ProfitabilityMetrics {
                raw_materializations: 2,
                unsafe_operations: 5,
                dereferences: 4,
            },
            ProfitabilityMetrics {
                raw_materializations: 1,
                unsafe_operations: 7,
                dereferences: 6,
            },
            ProfitabilityMetric::RawMaterializations,
        ),
        (
            ProfitabilityMetrics {
                raw_materializations: 1,
                unsafe_operations: 5,
                dereferences: 4,
            },
            ProfitabilityMetrics {
                raw_materializations: 1,
                unsafe_operations: 4,
                dereferences: 6,
            },
            ProfitabilityMetric::UnsafeOperations,
        ),
        (
            ProfitabilityMetrics {
                raw_materializations: 1,
                unsafe_operations: 5,
                dereferences: 4,
            },
            ProfitabilityMetrics {
                raw_materializations: 1,
                unsafe_operations: 5,
                dereferences: 3,
            },
            ProfitabilityMetric::Dereferences,
        ),
    ] {
        let baseline = observation(baseline);
        let trial = observation(trial);
        let measurement =
            crate::rewriter::array_candidate_measurement(&candidate, Some(&baseline), Some(&trial));
        assert!(matches!(
            crate::rewriter::profitability::decide(measurement),
            ProfitabilityDecision::Accept {
                deciding_metric: actual,
                ..
            } if actual == deciding_metric
        ));
    }
}

#[test]
fn gated_pointer_prepasses_rejects_unknown_or_missing_candidate_reports() {
    use crate::rewriter::{
        CandidateObservation, array_local_index_rewriter,
        profitability::{
            CandidateId, ProfitabilityDecision, ProfitabilityMetrics, RejectionReason,
            SourceBindingKey,
        },
    };

    let id = CandidateId::array_local(
        rustc_span::def_id::DefPathHash::default(),
        SourceBindingKey::new("base", 0),
        vec![SourceBindingKey::new("member", 0)],
    );
    let candidate = array_local_index_rewriter::ArrayLocalCandidateRecord {
        id: id.clone(),
        artifacts: Vec::new(),
        counts: array_local_index_rewriter::ArrayLocalArtifactCounts::default(),
        upstream_origins: Vec::new(),
    };
    let baseline = CandidateObservation {
        candidate: id,
        artifacts: Vec::new(),
        metrics: ProfitabilityMetrics {
            raw_materializations: 1,
            unsafe_operations: 1,
            dereferences: 1,
        },
        unknown_attributions: 1,
    };

    for measurement in [
        crate::rewriter::array_candidate_measurement(&candidate, Some(&baseline), None),
        crate::rewriter::array_candidate_measurement(&candidate, None, Some(&baseline)),
    ] {
        assert!(matches!(
            crate::rewriter::profitability::decide(measurement),
            ProfitabilityDecision::Reject {
                reason: RejectionReason::UnknownAttribution,
                ..
            }
        ));
    }
}

#[test]
fn gated_pointer_prepasses_epoch_measurement_adds_only_retained_array_deltas() {
    use crate::rewriter::{
        CandidateObservation, EpochSplitCandidateRecord,
        array_local_index_rewriter::{ArrayLocalArtifactCounts, ArrayLocalCandidateRecord},
        profitability::{
            CandidateId, CandidateMeasurement, ProfitabilityMetrics, SourceBindingKey,
        },
    };

    let function = rustc_span::def_id::DefPathHash::default();
    let epoch_id = CandidateId::epoch(function, SourceBindingKey::new("scratch", 0));
    let array_id = CandidateId::array_local(
        function,
        SourceBindingKey::new("base", 0),
        vec![SourceBindingKey::new("scratch_0", 0)],
    );
    let epoch = EpochSplitCandidateRecord {
        id: epoch_id.clone(),
        generated_epochs: Vec::new(),
        artifacts: Vec::new(),
    };
    let array = ArrayLocalCandidateRecord {
        id: array_id.clone(),
        artifacts: Vec::new(),
        counts: ArrayLocalArtifactCounts::default(),
        upstream_origins: vec![epoch_id.clone()],
    };
    let observation = |metrics| CandidateObservation {
        candidate: epoch_id.clone(),
        artifacts: Vec::new(),
        metrics,
        unknown_attributions: 0,
    };
    let baseline = observation(ProfitabilityMetrics {
        raw_materializations: 1,
        unsafe_operations: 5,
        dereferences: 3,
    });
    let pre_array = observation(ProfitabilityMetrics {
        raw_materializations: 2,
        unsafe_operations: 6,
        dereferences: 4,
    });
    let array_measurements = rustc_hash::FxHashMap::from_iter([(
        array_id.clone(),
        CandidateMeasurement {
            baseline: ProfitabilityMetrics {
                raw_materializations: 1,
                unsafe_operations: 3,
                dereferences: 2,
            },
            trial: ProfitabilityMetrics {
                raw_materializations: 0,
                unsafe_operations: 1,
                dereferences: 1,
            },
            unknown_promotions: 0,
        },
    )]);
    let accepted = rustc_hash::FxHashSet::from_iter([array_id]);

    let measurement = crate::rewriter::epoch_candidate_measurement(
        &epoch,
        Some(&baseline),
        Some(&pre_array),
        &[array],
        &accepted,
        &array_measurements,
    );
    assert_eq!(measurement.baseline, baseline.metrics);
    assert_eq!(
        measurement.trial,
        ProfitabilityMetrics {
            raw_materializations: 1,
            unsafe_operations: 4,
            dereferences: 3,
        }
    );
}

#[test]
fn gated_pointer_prepasses_aliasing_propagates_epoch_lineage_to_snapshots() {
    use crate::rewriter::profitability::CandidateId;

    let code = r#"
pub unsafe fn callee(out: *mut i32, src: *const i32) {
    *out = *src;
}
pub unsafe fn driver(mut p: *mut i32, mut r: *mut i32) {
    let mut q: *mut i32 = 0 as *mut i32;
    q = p.offset(0);
    callee(q, q);
    q = r.offset(0);
    callee(q, q);
}
"#;
    let epoch = ::utils::compilation::run_compiler_on_str(code, |tcx| {
        crate::rewriter::rewrite_epoch_split_with_allowlist(&Config::default(), tcx, None)
    })
    .unwrap();
    assert!(epoch.changed, "{}", epoch.source);
    let parent = epoch.candidates[0].id.clone();
    let CandidateId::Epoch { function, .. } = parent else { unreachable!() };
    let result = ::utils::compilation::run_compiler_on_str(&epoch.source, |tcx| {
        crate::rewriter::rewrite_aliasing_with_lineage(&Config::default(), tcx, &epoch.lineage)
    })
    .unwrap();

    assert!(result.changed, "{}", result.source);
    assert!(result.source.contains("__crat_snap_0"), "{}", result.source);
    assert_eq!(
        result.lineage.lookup(function, "__crat_snap_0"),
        Some((&parent, 0))
    );
}

#[test]
fn gated_pointer_prepasses_reject_array_groups_with_rejected_epoch_parent() {
    // shadowed whole-locals make baseline attribution ambiguous, so both epoch
    // parents fail closed even though their generated array groups are locally
    // profitable. None of those groups may escape the hierarchy during replay.
    let code = r#"
pub unsafe fn foo(
    mut p: *mut i32,
    mut r: *mut i32,
) -> i32 {
    let mut total = 0;
    {
        let mut q: *mut i32 = 0 as *mut i32;
        q = p.offset(3);
        *p = 1;
        *q = 3;
        total += *q;
        q = r.offset(1);
        *r = 2;
        *q = 5;
        total += *q;
    }
    {
        let mut q: *mut i32 = 0 as *mut i32;
        q = p.offset(2);
        *q = 7;
        total += *q;
        q = r.offset(2);
        *q = 9;
        total += *q;
    }
    total
}
"#;

    let result = run_gated_pointer_prepasses(&Config::default(), code);
    assert_eq!(result.accepted_epochs, 0, "{:#?}", result.decisions);
    assert_eq!(result.rejected_epochs, 2, "{:#?}", result.decisions);
    assert_eq!(result.accepted_arrays, 0, "{:#?}", result.decisions);
    assert!(result.rejected_arrays > 0, "{:#?}", result.decisions);
    assert!(result.source.contains("let mut q: *mut i32"));
    assert!(!result.source.contains("q_0_idx"));
    ::utils::compilation::run_compiler_on_str(&result.source, ::utils::type_check)
        .expect(&result.source);
}

#[test]
fn gated_pointer_prepasses_reject_mixed_epoch_lineage_even_when_both_parents_pass() {
    use crate::rewriter::profitability::{
        CandidateId, CandidateMeasurement, ProfitabilityDecision, ProfitabilityMetrics,
        SourceBindingKey,
    };

    let function = rustc_span::def_id::DefPathHash::default();
    let left = CandidateId::epoch(function, SourceBindingKey::new("left", 0));
    let right = CandidateId::epoch(function, SourceBindingKey::new("right", 0));
    let accepted = rustc_hash::FxHashSet::from_iter([left.clone(), right.clone()]);
    let decision = ProfitabilityDecision::Accept {
        measurement: CandidateMeasurement {
            baseline: ProfitabilityMetrics {
                raw_materializations: 1,
                unsafe_operations: 0,
                dereferences: 0,
            },
            trial: ProfitabilityMetrics {
                raw_materializations: 0,
                unsafe_operations: 0,
                dereferences: 0,
            },
            unknown_promotions: 0,
        },
        deciding_metric: crate::rewriter::profitability::ProfitabilityMetric::RawMaterializations,
    };

    let decision =
        crate::rewriter::gate_array_decision_by_upstream(decision, &[left, right], &accepted);
    assert!(matches!(
        decision,
        ProfitabilityDecision::Reject {
            reason: crate::rewriter::profitability::RejectionReason::UnknownAttribution,
            ..
        }
    ));
}

#[test]
fn gated_pointer_prepasses_trial_failure_falls_back_through_aliasing_and_pointer() {
    let code = r#"
pub unsafe fn callee(out: *mut i32, src: *const i32) {
    *out = *src;
}
pub unsafe fn driver() {
    let mut a: [i32; 16] = [0; 16];
    callee(a.as_mut_ptr(), a.as_ptr());
}
"#;
    let config = Config {
        force_gated_prepass_trial_failure: true,
        ..Config::default()
    };

    let (result, final_source) = run_gated_prepasses_then_pointer(code, &config);
    assert!(result.combined_trial_failed);
    assert_eq!(result.accepted_epochs, 0);
    assert_eq!(result.accepted_arrays, 0);
    assert!(result.source.contains("__crat_snap_0"), "{}", result.source);
    assert!(result.phases.contains(&GatedPrepassPhase::AliasingFallback));
    ::utils::compilation::run_compiler_on_str(&final_source, ::utils::type_check)
        .expect(&final_source);
}

#[test]
fn test_array_local_rewriter_folds_value_position_offset_chain() {
    // a projection chain used as a pointer VALUE (call argument) must fold its
    // offsets into the nullable index closure instead of stacking a raw
    // `.offset` on top of the materialized pointer.
    let code = r#"
unsafe extern "C" {
    fn strstr(a: *const i8, b: *const i8) -> *mut i8;
    fn strdup(a: *const i8) -> *mut i8;
    fn consume(p: *mut i8);
}

pub unsafe fn f(mut uname: *mut i8, k: isize) -> *mut i8 {
    let mut out: *mut i8 = std::ptr::null_mut();
    let mut p0: *mut i8 = strstr(uname, b"x\0" as *const u8 as *const i8);
    if !p0.is_null() {
        *p0 = 0;
        p0 = p0.offset(2);
        p0 = p0.offset(1);
        consume(p0.offset(k));
        out = strdup(p0);
    } else {
        let mut p1: *mut i8 = strstr(uname, b"y\0" as *const u8 as *const i8);
        if !p1.is_null() {
            *p1 = 0;
            p1 = p1.offset(1);
            out = strdup(p1);
        }
    }
    return out;
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(changed, "expected cursors to be index-rewritten:\n{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    // the call-derived index seeds from the bare base, not `base.offset(0isize)`.
    assert!(s.contains("offset_from((uname))"), "{s}");
    assert!(!s.contains("offset(0isize)"), "{s}");
    // the chained value use folds its offset into the closure index...
    assert!(s.contains(".offset((idx) + (k))"), "{s}");
    // ...instead of stacking a second raw offset on the materialized pointer.
    assert!(!s.contains(".offset(k)"), "{s}");
}

#[test]
fn test_array_local_rewriter_skips_unprofitable_nullable_raw_base_group() {
    // value-heavy nullable cursors of a raw base: every call argument, deref
    // write, and value use would keep one raw offset per site after an index
    // rewrite, while only one self-advance per cursor goes away. the cost
    // model keeps the raw locals instead of net-increasing unsafe operations.
    let code = r#"
unsafe extern "C" {
    fn strstr(a: *const i8, b: *const i8) -> *mut i8;
    fn strdup(a: *const i8) -> *mut i8;
    fn consume(p: *mut i8);
}

pub unsafe fn f(mut uname: *mut i8) -> *mut i8 {
    let mut out: *mut i8 = std::ptr::null_mut();
    let mut p0: *mut i8 = strstr(uname, b"x\0" as *const u8 as *const i8);
    if !p0.is_null() {
        *p0 = 0;
        p0 = p0.offset(2);
        consume(p0);
        consume(p0);
        out = strdup(p0);
    }
    return out;
}
"#;
    // the guard applies to raw parameter bases of c-exposed functions only:
    // any other base may still be upgraded to a slice by later stages.
    let mut config = Config::default();
    config.c_exposed_fns.insert("f".to_string());
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &config);
    let _ = changed;
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("let mut p0: *mut i8"), "{s}");
    assert!(!s.contains("p0_idx"), "{s}");
}

#[test]
fn test_struct_param_field_cross_module_guarded_exposed_call_site_compiles() {
    // c2rust merges translation units as sibling modules importing each
    // other via plain `use` items (not the single-crate-body shape every
    // other struct_param_field_spec test uses). module `b`'s `stranger`
    // reaches the exposed, `_field`-renamed `build` through
    // `use crate::a::build;` and specializes a maybe-null argument into a
    // hoisted guard whose cast type comes from the field's declared AST
    // type, which spells the c2rust alias `myint_t` -- a type module `b`
    // never imports. two bugs, reproduced together:
    // - bug A (E0425/E0432): the call site rewrite retargets to
    //   `build_field`, so module b's `use crate::a::build;` must be renamed
    //   to `use crate::a::build_field;` in place -- no wrapper preserves the
    //   original `build` name any more, so leaving the old import in place
    //   (even alongside a new one) would dangle
    // - bug B (E0412): the hoisted guard casts through `myint_t`, which is
    //   only in scope inside module `a`
    let mut config = Config::default();
    config.c_exposed_fns.insert("build".to_string());
    let code = r#"
use ::libc;
pub mod a {
    use ::libc;
    pub type myint_t = u16;
    #[repr(C)]
    pub struct st {
        pub lookup: [myint_t; 4],
        pub lit: [u32; 4],
    }
    pub unsafe extern "C" fn build(mut s: *mut st, mut tree: *mut u32) -> libc::c_int {
        if !s.is_null() {
            (*s).lookup[0] = 1 as myint_t;
        }
        *tree.offset(0) = 0 as u32;
        return 0 as libc::c_int;
    }
    pub unsafe extern "C" fn fixed(mut s: *mut st) -> libc::c_int {
        return build(s, ((*s).lit).as_mut_ptr());
    }
}
pub mod b {
    use ::libc;
    use crate::a::build;
    use crate::a::st;
    pub unsafe extern "C" fn stranger(
        mut s: *mut st,
        mut tree: *mut u32,
        mut flag: libc::c_int,
    ) -> libc::c_int {
        let mut p: *mut st = 0 as *mut st;
        if flag != 0 {
            p = s;
        }
        build(p, tree);
        return 0 as libc::c_int;
    }
}
"#;
    let (s, _) = rewrite_struct_param_fields_with_config(code, &config);
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    // bug A fix: module b's import is renamed in place to the `_field`
    // redirect target; the original (now-dangling) name must not remain
    assert!(s.contains("use crate::a::build_field"), "{s}");
    assert!(!s.contains("use crate::a::build;"), "{s}");
    assert!(s.contains("build_field(__crat_g0_field"), "{s}");
    // bug B fix: module b's hoisted guard casts through the alias-free MIR
    // spelling `[u16; 4]`, not the c2rust alias `myint_t` (which module b
    // never imports). `myint_t` legitimately still appears in module `a`
    // (the alias definition itself, and the same-module signature emission
    // this task does not touch), so isolate module b's text
    let mod_b = s.split("pub mod b").nth(1).expect("module b present");
    assert!(mod_b.contains("*mut [u16; 4]"), "{s}");
    assert!(!mod_b.contains("myint_t"), "{s}");
}

#[test]
fn test_struct_param_field_glob_use_no_corrupted_sibling_import() {
    // guards `renamed_field_use`'s UseTreeKind::Simple-only gate. before the
    // gate, the prefix-truncation (`rfind("::")` + truncate, meant to drop a
    // Simple use's trailing symbol segment) was applied uniformly to every
    // `use` item's `tree.prefix`. for a non-Simple tree the last `::`
    // segment of `prefix` is a real module path component, not a symbol --
    // for `use crate::a::*;` (Glob), `tree.prefix` is `crate::a`, so the old
    // code would truncate at the `crate`/`a` boundary and emit the corrupted
    // `use crate::build_field;` (missing the `a::` module segment entirely),
    // rather than either the correct sibling or nothing.
    //
    // empirically, `crate::a::*` already resolves `build_field` into scope
    // by itself (that's the point of a glob import), so `renamed_field_use`
    // never reaches the corrupting code even pre-gate: HIR resolves a glob
    // `use` item's `value_ns` to the module, not to the specific fn, so the
    // `Res::Def(DefKind::Fn, _)` match fails before the prefix is ever
    // touched. this test pins that (the output must compile and must NOT
    // contain a second, corrupted `use crate::build_field;`), and the gate
    // added above is the documented, fail-closed backstop for any future
    // change to the HIR resolution path that would otherwise let a Glob (or
    // Nested) tree reach the truncation logic.
    //
    // a true `UseTreeKind::Nested` case (`use crate::a::{build, st};`)
    // cannot be exercised end-to-end here: `AstToHirMapper::map_item_to_item`
    // (crates/utils/src/ir/ast_to_hir.rs:90) panics unconditionally on any
    // Nested use tree, crate-wide, before rewriting begins -- confirmed by
    // direct probe (`thread 'rustc' panicked at
    // crates/utils/src/ir/ast_to_hir.rs:90:22: explicit panic`). that panic
    // fires regardless of this fix, so no test (e2e or otherwise, since
    // `renamed_field_use` requires a live `TyCtxt` to call at all) can drive
    // a Nested tree into this gate; the Simple-only match is verified here
    // for Glob, and by code inspection for Nested (structurally identical:
    // `tree.prefix` for `use crate::a::{b, c};` is `crate::a`, the same
    // "prefix has no symbol segment" shape as Glob).
    let mut config = Config::default();
    config.c_exposed_fns.insert("build".to_string());
    let code = r#"
use ::libc;
pub mod a {
    use ::libc;
    pub type myint_t = u16;
    #[repr(C)]
    pub struct st {
        pub lookup: [myint_t; 4],
        pub lit: [u32; 4],
    }
    pub unsafe extern "C" fn build(mut s: *mut st, mut tree: *mut u32) -> libc::c_int {
        if !s.is_null() {
            (*s).lookup[0] = 1 as myint_t;
        }
        *tree.offset(0) = 0 as u32;
        return 0 as libc::c_int;
    }
    pub unsafe extern "C" fn fixed(mut s: *mut st) -> libc::c_int {
        return build(s, ((*s).lit).as_mut_ptr());
    }
}
pub mod b {
    use ::libc;
    use crate::a::*;
    pub unsafe extern "C" fn stranger(
        mut s: *mut st,
        mut tree: *mut u32,
        mut flag: libc::c_int,
    ) -> libc::c_int {
        let mut p: *mut st = 0 as *mut st;
        if flag != 0 {
            p = s;
        }
        build(p, tree);
        return 0 as libc::c_int;
    }
}
"#;
    let (s, _) = rewrite_struct_param_fields_with_config(code, &config);
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    // the glob import brings `build_field` into module b's scope on its
    // own; no additional sibling `use` should be injected for it, and in
    // particular no corrupted `use crate::build_field;` (missing `a::`)
    let mod_b = s.split("pub mod b").nth(1).expect("module b present");
    assert!(!mod_b.contains("use crate::build_field"), "{s}");
    assert!(!mod_b.contains("use crate::a::build_field"), "{s}");
}

fn rewrite_aliasing_with_config(code: &str, config: &Config) -> (String, bool) {
    ::utils::compilation::run_compiler_on_str(code, |tcx| rewrite_aliasing(config, tcx)).unwrap()
}

#[test]
fn snapshot_prefix_copy_is_emitted() {
    let code = r#"
pub unsafe fn callee(out: *mut i32, src: *const i32, len: i32) {
    let _ = len;
    *out = *src;
}
pub unsafe fn driver(len: i32) {
    let mut a: [i32; 16] = [0; 16];
    callee(a.as_mut_ptr(), a.as_ptr(), len);
}
"#;
    let (s, changed) = rewrite_aliasing_with_config(code, &Config::default());
    assert!(changed);
    assert!(
        s.contains("*(a.as_ptr() as *const i32 as *const [i32; 1]);"),
        "expected the snapshot let in:\n{s}"
    );
    assert!(
        s.contains("callee(a.as_mut_ptr(), __crat_snap_0.as_ptr(), len);"),
        "expected the rewritten argument in:\n{s}"
    );
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
}

fn snapshot_targets_for(code: &str, config: &Config) -> Vec<crate::rewriter::provenance::DeclKey> {
    ::utils::compilation::run_compiler_on_str(code, |tcx| {
        crate::rewriter::rewrite_aliasing_with_lineage(
            config,
            tcx,
            &crate::rewriter::profitability::LineageCatalog::default(),
        )
        .targets
    })
    .unwrap()
}

const SNAPSHOT_TARGET_CODE: &str = r#"
pub unsafe fn callee(out: *mut i32, src: *const i32, len: i32) {
    let _ = len;
    *out = *src;
}
pub unsafe fn driver(len: i32) {
    let mut a: [i32; 16] = [0; 16];
    callee(a.as_mut_ptr(), a.as_ptr(), len);
}
"#;

#[test]
fn test_snapshot_targets_name_aliased_callee_params() {
    assert_eq!(
        snapshot_targets_for(SNAPSHOT_TARGET_CODE, &Config::default()),
        vec![
            key("param", "callee", "out", "0"),
            key("param", "callee", "src", "1")
        ]
    );
}

#[test]
fn test_snapshot_targets_empty_when_disabled() {
    assert!(snapshot_targets_for(SNAPSHOT_TARGET_CODE, &disabled(&["snapshot"])).is_empty());
}

#[test]
fn snapshot_in_safe_fn_wraps_initializer_in_unsafe() {
    let code = r#"
pub unsafe fn callee(out: *mut i32, src: *const i32) {
    *out = *src;
}
pub fn driver() {
    let mut a: [i32; 16] = [0; 16];
    unsafe {
        callee(a.as_mut_ptr(), a.as_ptr());
    }
}
"#;
    let (s, changed) = rewrite_aliasing_with_config(code, &Config::default());
    assert!(changed);
    assert!(
        s.contains("unsafe { *(a.as_ptr() as *const i32 as *const [i32; 1]) };"),
        "expected an unsafe-wrapped initializer in:\n{s}"
    );
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
}

#[test]
fn snapshot_expression_position_call_is_untouched() {
    // The call's value is used, so there is no statement to insert before;
    // the site is infeasible and the callee must not be rewritten at all.
    let code = r#"
pub unsafe fn callee(out: *mut i32, src: *const i32) -> i32 {
    *out = *src;
    0
}
pub unsafe fn driver() -> i32 {
    let mut a: [i32; 16] = [0; 16];
    let r = callee(a.as_mut_ptr(), a.as_ptr());
    r
}
"#;
    let (s, changed) = rewrite_aliasing_with_config(code, &Config::default());
    assert!(!changed);
    assert!(!s.contains("__crat_snap"), "no snapshot expected in:\n{s}");
}

#[test]
fn snapshot_whole_array_is_rejected_when_access_order_is_unknown() {
    // A write at a dynamic parameter offset precedes the reads, so the
    // call-site access-order query stays unknown and snapshotting is
    // rejected before the whole-array fallback.
    let code = r#"
pub unsafe fn callee(out: *mut u8, a: *const u8, b: *const u8, n: usize) {
    *out.offset(n as isize) = 0;
    let v = *a.offset(n as isize) ^ *b.offset(n as isize);
    *out.offset(n as isize) = v;
}
pub unsafe fn driver(n: usize) {
    let mut arr: [u8; 16] = [0; 16];
    callee(arr.as_mut_ptr(), arr.as_ptr(), arr.as_ptr(), n);
}
"#;
    let (s, changed) = rewrite_aliasing_with_config(code, &Config::default());
    assert!(!changed);
    assert!(!s.contains("__crat_snap"), "no snapshot expected in:\n{s}");
}

#[test]
fn snapshot_pass_reports_unchanged_without_candidates() {
    let code = r#"
pub unsafe fn callee(out: *mut i32, src: *const i32) {
    *out = *src;
}
pub unsafe fn driver() {
    let mut a: [i32; 4] = [0; 4];
    let mut b: [i32; 4] = [0; 4];
    callee(a.as_mut_ptr(), b.as_ptr());
}
"#;
    let (s, changed) = rewrite_aliasing_with_config(code, &Config::default());
    assert!(!changed);
    assert!(!s.contains("__crat_snap"), "no snapshot expected in:\n{s}");
}

const RUNTIME_SNAPSHOT_FMA: &str = r#"
pub unsafe fn fma_array(
    out: *mut i32,
    mul1: *const i32,
    mul2: *const i32,
    add: *const i32,
    len: i32,
) {
    let mut i = 0i32;
    while i < len {
        *out.offset(i as isize) = *mul1.offset(i as isize)
            * *mul2.offset(i as isize)
            + *add.offset(i as isize);
        i += 1;
    }
}
pub unsafe fn driver(out: *mut i32, len: i32) {
    fma_array(out, out, out, out, len);
}
pub unsafe fn root(len: i32) {
    let mut values = [0i32; 16];
    driver(values.as_mut_ptr(), len);
}
"#;

#[test]
fn snapshot_runtime_prefix_captures_once_and_emits_three_vecs() {
    // Assumes CRAT_SNAPSHOT_VALIDATE is unset; hold the lock so a
    // concurrently running SnapshotValidateEnv user can't flip it mid-test.
    let _guard = SNAPSHOT_VALIDATE_ENV_LOCK
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner());
    let (rewritten, changed) =
        rewrite_aliasing_with_config(RUNTIME_SNAPSHOT_FMA, &Config::default());
    assert!(changed);
    assert_eq!(
        rewritten.matches("let __crat_snap_len_").count(),
        1,
        "{rewritten}"
    );
    assert_eq!(rewritten.matches("Vec<i32>").count(), 3, "{rewritten}");
    assert_eq!(rewritten.matches(".to_vec()").count(), 3, "{rewritten}");
    assert_eq!(
        rewritten.matches("if __crat_snap_len_0 > 0").count(),
        3,
        "{rewritten}"
    );
    assert_eq!(
        rewritten.matches("__crat_snap_len_0 as usize").count(),
        3,
        "{rewritten}",
    );
    let compact: String = rewritten.split_whitespace().collect();
    assert!(compact.contains(
        "fma_array(out,__crat_snap_1.as_ptr(),__crat_snap_2.as_ptr(),__crat_snap_3.as_ptr(),__crat_snap_len_0);"
    ), "{rewritten}");
    ::utils::compilation::run_compiler_on_str(&rewritten, ::utils::type_check).expect(&rewritten);
}

#[test]
fn snapshot_runtime_prefix_rejects_any_non_plain_call_argument() {
    let code = RUNTIME_SNAPSHOT_FMA.replace(
        "fma_array(out, out, out, out, len);",
        "fma_array(out, out.offset(0), out, out, len);",
    );
    let (rewritten, changed) = rewrite_aliasing_with_config(&code, &Config::default());
    assert!(!changed);
    assert!(!rewritten.contains("__crat_snap"), "{rewritten}");
}

#[test]
fn snapshot_runtime_prefix_rejects_non_parameter_length_path() {
    let code = RUNTIME_SNAPSHOT_FMA.replace(
        "fma_array(out, out, out, out, len);",
        "let count = len; fma_array(out, out, out, out, count);",
    );
    let (rewritten, changed) = rewrite_aliasing_with_config(&code, &Config::default());
    assert!(!changed);
    assert!(!rewritten.contains("__crat_snap"), "{rewritten}");
}

#[test]
fn snapshot_runtime_prefix_accepts_parenthesized_plain_arguments() {
    let code = RUNTIME_SNAPSHOT_FMA.replace(
        "fma_array(out, out, out, out, len);",
        "fma_array((out), (out), (out), (out), (len));",
    );
    let (rewritten, changed) = rewrite_aliasing_with_config(&code, &Config::default());
    assert!(changed);
    assert_eq!(rewritten.matches("Vec<i32>").count(), 3, "{rewritten}");
    ::utils::compilation::run_compiler_on_str(&rewritten, ::utils::type_check).expect(&rewritten);
}

#[test]
fn snapshot_runtime_prefix_in_safe_fn_wraps_raw_read() {
    let code = RUNTIME_SNAPSHOT_FMA.replace(
        "pub unsafe fn driver(out: *mut i32, len: i32) {\n    fma_array(out, out, out, out, len);\n}",
        "pub fn driver(out: *mut i32, len: i32) { unsafe { fma_array(out, out, out, out, len); } }",
    );
    let (rewritten, changed) = rewrite_aliasing_with_config(&code, &Config::default());
    assert!(changed);
    let compact: String = rewritten.split_whitespace().collect();
    assert!(
        compact.contains("unsafe{std::slice::from_raw_parts"),
        "{rewritten}"
    );
    ::utils::compilation::run_compiler_on_str(&rewritten, ::utils::type_check).expect(&rewritten);
}

// `rewrite_aliasing` reads `CRAT_SNAPSHOT_VALIDATE` from the process
// environment, which every test in this binary shares. Any test that
// depends on the variable's value (set or unset) must hold this lock for
// the duration of its rewrite, or it can race with a concurrently running
// test that flips the variable out from under it.
static SNAPSHOT_VALIDATE_ENV_LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());

struct SnapshotValidateEnv<'a> {
    previous: Option<std::ffi::OsString>,
    _guard: std::sync::MutexGuard<'a, ()>,
}

impl SnapshotValidateEnv<'_> {
    fn enable() -> Self {
        let guard = SNAPSHOT_VALIDATE_ENV_LOCK
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        let previous = std::env::var_os("CRAT_SNAPSHOT_VALIDATE");
        unsafe { std::env::set_var("CRAT_SNAPSHOT_VALIDATE", "1") };
        Self {
            previous,
            _guard: guard,
        }
    }
}

impl Drop for SnapshotValidateEnv<'_> {
    fn drop(&mut self) {
        match self.previous.take() {
            Some(value) => unsafe { std::env::set_var("CRAT_SNAPSHOT_VALIDATE", value) },
            None => unsafe { std::env::remove_var("CRAT_SNAPSHOT_VALIDATE") },
        }
    }
}

#[test]
fn snapshot_runtime_prefix_validation_uses_captured_length() {
    let _env = SnapshotValidateEnv::enable();
    let (rewritten, changed) =
        rewrite_aliasing_with_config(RUNTIME_SNAPSHOT_FMA, &Config::default());
    assert!(changed);
    assert_eq!(
        rewritten.matches("debug_assert_eq!").count(),
        3,
        "{rewritten}"
    );
    assert_eq!(
        rewritten.matches("__crat_snap_len_0 as usize").count(),
        6,
        "three initializers plus three validation reads: {rewritten}",
    );
    assert!(!rewritten.contains("len as usize"), "{rewritten}");
    ::utils::compilation::run_compiler_on_str(&rewritten, ::utils::type_check).expect(&rewritten);
}

#[test]
fn test_call_result_pattern_binding_raw() {
    run_test(
        r#"
unsafe fn init(mut buf: *mut u8, mut n: usize) -> Result<*mut u8, u32> {
    let mut chunk___v: *mut u8 = 0 as *mut u8;
    if n < 4 as usize { return Err(1 as u32); }
    chunk___v = buf.offset(1 as isize);
    *chunk___v.offset(2 as isize) = 0 as u8;
    return Ok(chunk___v);
}
pub unsafe fn create(mut buf: *mut u8, mut n: usize) -> u32 {
    let mut chunk: *mut u8 = 0 as *mut u8;
    let mut error: u32 = match { let rv___ = init(buf, n); rv___ } {
        Ok(v___) => { *(&mut chunk) = v___; 0 }
        Err(v___) => v___,
    };
    if error != 0 { return error; }
    *chunk.offset(1 as isize) = 1 as u8;
    return 0 as u32;
}
unsafe fn encode(mut storage: *mut u8, mut n: usize) -> (Result<u64, i32>, Option<*mut u8>) {
    let mut output___s: bool = false;
    let mut output___v: *mut u8 = 0 as *mut u8;
    if n == 0 as usize { return (Err(0 as i32), None); }
    output___s = true;
    output___v = storage.offset(0 as isize);
    *output___v.offset(1 as isize) = 0 as u8;
    return (Ok(0 as u64), if output___s { Some(output___v) } else { None });
}
pub unsafe fn process(mut storage: *mut u8, mut n: usize, mut out: *mut *mut u8) -> u64 {
    let rv___t = encode(storage, n);
    if let Some(v___) = rv___t.1 { *out = v___ };
    return match rv___t.0 { Ok(v) => v, Err(_) => 0 as u64 };
}
"#,
        &["*Some(&mut chunk).unwrap() = v___;", "((out))[0] = v___"],
        &["(v___).as_mut_ptr()"],
    );
}

#[test]
fn test_ctor_arg_payload_mutability() {
    run_test(
        r#"
pub unsafe fn encode(mut storage: *mut u8, mut n: usize) -> (Result<u64, i32>, Option<*mut u8>) {
    let mut output___s: bool = false;
    let mut output___v: *mut u8 = 0 as *mut u8;
    if n == 0 as usize { return (Err(0 as i32), None); }
    output___s = true;
    output___v = storage.offset(0 as isize);
    let mut x: u8 = *output___v.offset(1 as isize);
    return (Ok(x as u64), if output___s { Some(output___v) } else { None });
}
"#,
        &["Some((output___v).as_ptr().cast_mut())"],
        &[],
    );
}

#[test]
fn test_slice_local_deref_offset_uses_direct_index() {
    run_test(
        r#"
pub struct U {
    pub v: u32,
}
impl U {
    pub fn set_v(&mut self, x: u32) {
        self.v = x;
    }
}
pub struct N {
    pub u: U,
}
unsafe fn count(mut nodes: *const N, n: usize) -> u32 {
    let mut s: u32 = 0;
    let mut i: usize = 0;
    while i < n {
        s = s.wrapping_add((*nodes.offset(i as isize)).u.v);
        i = i + 1;
    }
    s
}
pub unsafe fn eval(mut nodes: *mut N, pos: usize) {
    (*nodes.offset(pos as isize)).u.set_v(count(nodes, pos));
    (*nodes.offset(1 as isize)).u.v = 0;
}
"#,
        &["(nodes)[((pos as isize)) as usize]"],
        &["usize..]))[0]"],
    );
}

#[test]
fn test_cursor_field_index_through_raw_struct_ptr_borrows_explicitly() {
    run_test(
        r#"
// Not `repr(C)`: a C-ABI struct passed to a foreign function keeps its raw fields.
pub struct State {
    pub words: *mut u32,
}

extern "C" {
    fn observe(s: *mut State);
}

pub unsafe fn shift(s: *mut State, c: i32) {
    *(*s).words.offset(c as isize) = *(*s).words.offset((c - 1) as isize);
    observe(s);
    observe(s.offset(1));
}
"#,
        &[
            "pub words: crate::slice_cursor::SliceCursorMut<'a, u32>",
            "(&mut ((*s).words))[",
            "(&((*s).words))[",
        ],
        &[],
    );
}

#[test]
fn test_block_tail_keeps_outer_cast_pointee() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn read() -> (*mut libc::c_void, Option<i32>) {
    (0 as *mut libc::c_void, None)
}
pub unsafe extern "C" fn get() -> libc::c_int {
    let mut size: libc::c_int = 0;
    let mut q: *mut libc::c_int = 0 as *mut libc::c_int;
    q = {
        let rv___t = read();
        if let Some(v___) = rv___t.1 { *(&mut size) = v___ };
        rv___t.0
    } as *mut libc::c_int;
    if q.is_null() {
        return 0;
    }
    return *q + size;
}
"#,
        &["Option<&i32>", "as *const i32).as_ref()"],
        &[],
    );
}

#[test]
fn test_cursor_to_slice_arg_casts_pointee() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn copy_be32(mut pdest: *mut u32, mut psource: *mut u32) {
    let mut source: *mut libc::c_uchar = psource as *mut libc::c_uchar;
    let mut dest: *mut libc::c_uchar = pdest as *mut libc::c_uchar;
    *dest.offset(0 as libc::c_int as isize) = *source.offset(3 as libc::c_int as isize);
    *dest.offset(3 as libc::c_int as isize) = *source.offset(0 as libc::c_int as isize);
}
pub unsafe extern "C" fn load(mut buf: *mut libc::c_uchar, mut n: libc::c_int) -> u32 {
    let mut p: *mut libc::c_uchar = buf;
    let mut id: u32 = 0;
    p = p.offset(n as isize);
    copy_be32(&mut id, p as *mut u32);
    p = p.offset(4 as libc::c_int as isize);
    return id + *p as u32;
}
"#,
        &["mut psource: *mut u32", "(p).as_ptr().cast_mut() as *mut _"],
        &["bytemuck::cast_slice::<_, u32>("],
    );
}

#[test]
fn test_cursor_to_slice_arg_casts_pointee_same_align() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn sum2(mut psource: *mut u32) -> u32 {
    (*psource.offset(0)).wrapping_add(*psource.offset(1))
}
pub unsafe extern "C" fn load(mut buf: *mut libc::c_int, mut n: libc::c_int) -> u32 {
    let mut p: *mut libc::c_int = buf;
    p = p.offset(n as isize);
    let mut s: u32 = sum2(p as *mut u32);
    p = p.offset(2 as libc::c_int as isize);
    return s.wrapping_add(*p as u32);
}
"#,
        &["bytemuck::cast_slice::<_, u32>("],
        &[],
    );
}

#[test]
fn test_ref_returning_accessor_to_slice_arg() {
    run_test(
        r#"
use ::libc;
pub struct U {
    pub v: i16,
}
impl U {
    pub fn get_v_mut(&mut self) -> &mut i16 {
        &mut self.v
    }
}
pub struct V {
    pub u: U,
}
pub unsafe extern "C" fn copy_be16(mut pdest: *mut u16, mut psource: *mut u16) {
    let mut source: *mut libc::c_uchar = psource as *mut libc::c_uchar;
    let mut dest: *mut libc::c_uchar = pdest as *mut libc::c_uchar;
    *dest.offset(0 as libc::c_int as isize) = *source.offset(1 as libc::c_int as isize);
    *dest.offset(1 as libc::c_int as isize) = *source.offset(0 as libc::c_int as isize);
}
pub unsafe extern "C" fn store(mut value: *mut V, mut p: *mut u16) {
    copy_be16((*value).u.get_v_mut() as *mut i16 as *mut u16, p);
}
"#,
        &["std::slice::from_mut(bytemuck::cast_mut("],
        &["is_null"],
    );
}

// ---- evaluation gates (--pointer-disable) ----

fn disabled(values: &[&str]) -> Config {
    Config {
        disabled: values.iter().map(|v| v.to_string()).collect(),
        ..Config::default()
    }
}

const EVAL_GATED_FIXTURE: &str = r#"
pub unsafe fn foo(mut p: *mut i32, mut r: *mut i32) -> i32 {
    let mut q: *mut i32 = 0 as *mut i32;
    q = p.offset(3);
    *p = 1;
    *q = 3;
    let a: i32 = *q;
    q = r.offset(1);
    *r = 2;
    *q = 5;
    a
}
"#;

const EVAL_SNAPSHOT_FIXTURE: &str = r#"
pub unsafe fn callee(out: *mut i32, src: *const i32, len: i32) {
    let _ = len;
    *out = *src;
}
pub unsafe fn driver(len: i32) {
    let mut a: [i32; 16] = [0; 16];
    callee(a.as_mut_ptr(), a.as_ptr(), len);
}
"#;

const EVAL_FIELD_SPEC_FIXTURE: &str = r#"
use ::libc;
#[repr(C)]
pub struct st {
    pub lookup: [u16; 4],
    pub lit: [u32; 4],
}
pub unsafe extern "C" fn build(mut s: *mut st, mut tree: *mut u32) -> libc::c_int {
    if !s.is_null() {
        (*s).lookup[0] = 1 as u16;
    }
    *tree.offset(0) = 0 as u32;
    return 0 as libc::c_int;
}
pub unsafe extern "C" fn fixed(mut s: *mut st) -> libc::c_int {
    return build(s, ((*s).lit).as_mut_ptr());
}
"#;

const EVAL_STRUCT_ARRAY_FIXTURE: &str = r#"
#[repr(C)]
pub struct Elem {
    pub x: i32,
}
impl Copy for Elem {}
impl Clone for Elem {
    fn clone(&self) -> Self {
        *self
    }
}

#[repr(C)]
pub struct Group {
    pub a: Elem,
    pub b: Elem,
    pub c: Elem,
    pub tag: i32,
}

pub unsafe fn foo() -> i32 {
    let mut s: Group = Group {
        a: Elem { x: 1 },
        b: Elem { x: 2 },
        c: Elem { x: 3 },
        tag: 4,
    };
    let mut p: *mut Elem = &raw mut s.a;
    let mut q: *mut Elem = p as *mut Elem;
    (*q.offset(1)).x = 7;
    s.b.x
}
"#;

#[test]
fn test_eval_gate_epoch_split() {
    let (on, _) = run_gated_prepasses_then_pointer(EVAL_GATED_FIXTURE, &Config::default());
    assert_eq!(on.accepted_epochs, 1, "{}", on.source);
    let (off, _) =
        run_gated_prepasses_then_pointer(EVAL_GATED_FIXTURE, &disabled(&["epoch-split"]));
    assert_eq!(off.accepted_epochs, 0);
    assert!(
        !off.source.contains("q_0") && !off.source.contains("q_1"),
        "{}",
        off.source
    );
}

#[test]
fn test_eval_gate_array_index() {
    let (on, _) = run_gated_prepasses_then_pointer(EVAL_GATED_FIXTURE, &Config::default());
    assert_eq!(on.accepted_arrays, 2, "{}", on.source);
    let (off, _) =
        run_gated_prepasses_then_pointer(EVAL_GATED_FIXTURE, &disabled(&["array-index"]));
    assert_eq!(off.accepted_arrays, 0);
    assert!(!off.source.contains("_idx"), "{}", off.source);
}

#[test]
fn test_eval_gate_snapshot() {
    let (_, on) = rewrite_aliasing_with_config(EVAL_SNAPSHOT_FIXTURE, &Config::default());
    assert!(on);
    let (_, off) = rewrite_aliasing_with_config(EVAL_SNAPSHOT_FIXTURE, &disabled(&["snapshot"]));
    assert!(!off);
    let gated = run_gated_pointer_prepasses(&disabled(&["snapshot"]), EVAL_SNAPSHOT_FIXTURE);
    assert!(!gated.source.contains("[i32; 1]);"), "{}", gated.source);
}

#[test]
fn test_eval_gate_field_spec() {
    let (_, on, specs_on) =
        rewrite_struct_param_fields_full(EVAL_FIELD_SPEC_FIXTURE, &Config::default());
    assert!(on);
    let _ = specs_on;
    let (_, off, specs) =
        rewrite_struct_param_fields_full(EVAL_FIELD_SPEC_FIXTURE, &disabled(&["field-spec"]));
    assert!(!off);
    assert!(specs.is_empty());
}

#[test]
fn test_eval_gate_struct_arrays() {
    let (_, on) = rewrite_struct_arrays_with_config(EVAL_STRUCT_ARRAY_FIXTURE, &Config::default());
    assert!(on);
    let (_, off) =
        rewrite_struct_arrays_with_config(EVAL_STRUCT_ARRAY_FIXTURE, &disabled(&["struct-arrays"]));
    assert!(!off);
}

const EVAL_NEG_FIELD_FIXTURE: &str = r#"
#[repr(C)]
pub struct Holder {
    pub p: *const i32,
}

pub unsafe fn touch(buf: [i32; 4]) -> i32 {
    let h = Holder { p: buf.as_ptr().offset(3) };
    *h.p.offset(-1)
}
"#;

const EVAL_NEG_LOCAL_FIXTURE: &str = r#"
pub unsafe fn back(mut a: *mut i32, n: i32) -> i32 {
    let mut p: *mut i32 = a.offset(n as isize);
    p = p.offset(-1);
    *p
}
"#;

#[test]
fn test_eval_cursor_as_slice_field() {
    let (on, _) = rewrite_with_config(EVAL_NEG_FIELD_FIXTURE, &Config::default());
    assert!(on.contains("SliceCursor"), "{on}");
    let (off, _) = rewrite_with_config(EVAL_NEG_FIELD_FIXTURE, &disabled(&["cursor-as-slice"]));
    assert!(!off.contains("SliceCursor"), "{off}");
    assert!(!off.contains("mod slice_cursor"), "{off}");
}

#[test]
fn test_eval_cursor_as_slice_local() {
    let (on, _) = rewrite_with_config(EVAL_NEG_LOCAL_FIXTURE, &Config::default());
    assert!(on.contains("SliceCursor"), "{on}");
    let (off, _) = rewrite_with_config(EVAL_NEG_LOCAL_FIXTURE, &disabled(&["cursor-as-slice"]));
    assert!(!off.contains("SliceCursor"), "{off}");
}

fn force_raw(disable: &[&str], entries: &[&str]) -> Config {
    Config {
        force_raw: entries.iter().map(|v| v.to_string()).collect(),
        ..disabled(disable)
    }
}

#[test]
fn test_eval_force_raw_local() {
    let (naive, _) = rewrite_with_config(EVAL_NEG_LOCAL_FIXTURE, &disabled(&["cursor-as-slice"]));
    assert!(naive.contains("(-1) as usize"), "{naive}");
    run_test_with_config(
        EVAL_NEG_LOCAL_FIXTURE,
        &force_raw(&["cursor-as-slice"], &["back::p", "nosuch::x"]),
        &[".offset(-1"],
        &["(-1) as usize", "SliceCursor"],
    );
}

#[test]
fn test_eval_force_raw_param() {
    let code = r#"
pub unsafe fn sum_rev(mut end: *const i32, n: i32) -> i32 {
    let mut s: i32 = 0;
    let mut i: i32 = 0;
    while i < n {
        end = end.offset(-1);
        s += *end;
        i += 1;
    }
    s
}
pub unsafe fn caller(buf: *const i32) -> i32 {
    sum_rev(buf.offset(4), 4)
}
"#;
    let (naive, _) = rewrite_with_config(code, &disabled(&["cursor-as-slice"]));
    assert!(naive.contains("(-1) as usize"), "{naive}");
    run_test_with_config(
        code,
        &force_raw(&["cursor-as-slice"], &["sum_rev::end"]),
        &["end: *const i32", ".offset(-1"],
        &["(-1) as usize", "SliceCursor"],
    );
}

// ---- evaluation provenance sidecar ----
use crate::rewriter::provenance::{DeclKey, ProvenanceRecord};

fn key(kind: &'static str, owner: &str, name: &str, idx: &str) -> DeclKey {
    DeclKey {
        kind,
        owner: owner.into(),
        name: name.into(),
        idx: idx.into(),
    }
}

fn struct_array_targets_for(
    code: &str,
) -> (bool, crate::rewriter::provenance::StructArrayTargetFile) {
    ::utils::compilation::run_compiler_on_str(code, |tcx| {
        let (_, changed, targets) = rewrite_struct_arrays(&Config::default(), tcx);
        (changed, targets)
    })
    .unwrap()
}

const STRUCT_ARRAY_TYPES: &str = r#"
#[repr(C)]
pub struct Elem {
    pub x: i32,
}
impl Copy for Elem {}
impl Clone for Elem {
    fn clone(&self) -> Self {
        *self
    }
}

#[repr(C)]
pub struct Group {
    pub a: Elem,
    pub b: Elem,
    pub c: Elem,
    pub tag: i32,
}
"#;

#[test]
fn test_struct_array_targets_name_temp_copied_pointer() {
    let code = format!(
        "{STRUCT_ARRAY_TYPES}{}",
        r#"
pub unsafe fn foo() -> i32 {
    let mut s: Group = Group { a: Elem { x: 1 }, b: Elem { x: 2 }, c: Elem { x: 3 }, tag: 4 };
    let mut p: *mut Elem = &raw mut s.a;
    let mut q: *mut Elem = p as *mut Elem;
    (*q.offset(1)).x = 7;
    s.b.x
}
"#
    );
    let (changed, file) = struct_array_targets_for(&code);
    assert!(changed && file.changed);
    assert_eq!(file.targets, vec![key("local", "foo", "q", "0")]);
    assert_eq!(file.unresolved, 0);
}

#[test]
fn test_struct_array_targets_name_local_binding() {
    let code = format!(
        "{STRUCT_ARRAY_TYPES}{}",
        r#"
pub unsafe fn foo(i: i32) -> i32 {
    let mut s: Group = Group { a: Elem { x: 1 }, b: Elem { x: 2 }, c: Elem { x: 3 }, tag: 4 };
    let mut verts: *mut Elem = &raw mut s.a;
    (*verts.offset(i as isize)).x = 7;
    s.b.x
}
"#
    );
    let (changed, file) = struct_array_targets_for(&code);
    assert!(changed && file.changed);
    assert_eq!(file.targets, vec![key("local", "foo", "verts", "0")]);
    assert_eq!(file.unresolved, 0);
}

#[test]
fn test_struct_array_targets_name_param_binding() {
    let code = format!(
        "{STRUCT_ARRAY_TYPES}{}",
        r#"
pub unsafe fn set(verts: *mut Elem, i: i32) {
    (*verts.offset(i as isize)).x = 7;
}

pub unsafe fn foo() -> i32 {
    let mut s: Group = Group { a: Elem { x: 1 }, b: Elem { x: 2 }, c: Elem { x: 3 }, tag: 4 };
    set(&raw mut s.a, 1);
    s.b.x
}
"#
    );
    let (changed, file) = struct_array_targets_for(&code);
    if changed {
        assert_eq!(file.targets, vec![key("param", "set", "verts", "0")]);
        assert_eq!(file.unresolved, 0);
    } else {
        // Andersen did not connect the caller's field to the callee's offset: no target, by design.
        assert_eq!(file, Default::default());
    }
}

#[test]
fn test_struct_array_targets_empty_when_disabled() {
    let code = format!(
        "{STRUCT_ARRAY_TYPES}{}",
        r#"
pub unsafe fn foo() -> i32 {
    let mut s: Group = Group { a: Elem { x: 1 }, b: Elem { x: 2 }, c: Elem { x: 3 }, tag: 4 };
    let mut q: *mut Elem = &raw mut s.a;
    (*q.offset(1)).x = 7;
    s.b.x
}
"#
    );
    let file = ::utils::compilation::run_compiler_on_str(&code, |tcx| {
        rewrite_struct_arrays(&disabled(&["struct-arrays"]), tcx).2
    })
    .unwrap();
    assert_eq!(file, Default::default());
}

const EVAL_GUARD_FIXTURE: &str = r#"
use ::libc;
#[repr(C)]
pub struct st {
    pub lookup: [u16; 4],
    pub lit: [u32; 4],
}
pub unsafe extern "C" fn inner(mut s: *mut st) -> libc::c_int {
    if !s.is_null() {
        (*s).lookup[1] = 2 as u16;
    }
    return 0 as libc::c_int;
}
pub unsafe extern "C" fn outer(mut s: *mut st, mut tree: *mut u32) -> libc::c_int {
    (*s).lookup[0] = 1 as u16;
    *tree.offset(0) = 0 as u32;
    return inner(s);
}
pub unsafe extern "C" fn top(mut s: *mut st) -> libc::c_int {
    return outer(s, ((*s).lit).as_mut_ptr());
}
pub unsafe extern "C" fn stray(mut s: *mut st, mut flag: libc::c_int) -> libc::c_int {
    let mut p: *mut st = 0 as *mut st;
    if flag != 0 {
        p = s;
    }
    return inner(p);
}
"#;

const EVAL_RENAME_FIXTURE: &str = r#"
use ::libc;
#[repr(C)]
pub struct st {
    pub lookup: [u16; 4],
    pub lit: [u32; 4],
}
pub unsafe extern "C" fn build(mut s: *mut st, mut tree: *mut u32) -> libc::c_int {
    if !s.is_null() {
        (*s).lookup[0] = 1 as u16;
    }
    *tree.offset(0) = 0 as u32;
    return 0 as libc::c_int;
}
pub unsafe extern "C" fn fixed(mut s: *mut st) -> libc::c_int {
    return build(s, ((*s).lit).as_mut_ptr());
}
"#;

#[test]
fn test_eval_provenance_epoch_split() {
    let code = r#"
pub unsafe extern "C" fn f(mut a: *mut i8, mut b: *mut i8) -> *mut i8 {
    let mut x: *mut i8 = 0 as *mut i8;
    x = a;
    let _c: i8 = *x;
    x = b;
    return x;
}
"#;
    let r = ::utils::compilation::run_compiler_on_str(code, |tcx| {
        crate::rewriter::rewrite_epoch_split_with_allowlist(&Config::default(), tcx, None)
    })
    .unwrap();
    for n in ["x_0", "x_1"] {
        assert!(
            r.provenance.contains(&ProvenanceRecord {
                stage: 2,
                rewrite: "epoch-split",
                derived: Some(key("local", "f", n, "0")),
                origin: Some(key("local", "f", "x", "0")),
            }),
            "{:?}",
            r.provenance
        );
    }
}

#[test]
fn test_eval_provenance_snapshot() {
    let r = ::utils::compilation::run_compiler_on_str(EVAL_SNAPSHOT_FIXTURE, |tcx| {
        crate::rewriter::rewrite_aliasing_with_lineage(
            &Config::default(),
            tcx,
            &crate::rewriter::profitability::LineageCatalog::default(),
        )
    })
    .unwrap();
    assert!(
        r.provenance.iter().any(|p| p.stage == 3
            && p.rewrite == "snapshot"
            && p.origin.is_none()
            && p.derived
                .as_ref()
                .is_some_and(|d| d.owner == "driver" && d.name.starts_with("__crat_snap_"))),
        "{:?}",
        r.provenance
    );
}

#[test]
fn test_eval_provenance_array_index_removed() {
    let code = r#"
pub unsafe fn foo(mut p: *mut i32) -> i32 {
    let mut q: *mut i32 = p.offset(3);
    *p = 1;
    *q = 3;
    *q
}
"#;
    let r = rewrite_array_local_provenance_with_allowlist(
        code,
        None,
        &crate::rewriter::profitability::LineageCatalog::default(),
    );
    assert!(
        r.provenance.contains(&ProvenanceRecord {
            stage: 4,
            rewrite: "array-index",
            derived: None,
            origin: Some(key("local", "foo", "q", "0")),
        }),
        "{:?}",
        r.provenance
    );
}

#[test]
fn test_eval_provenance_field_spec_guard() {
    let (_, _, _, prov) = ::utils::compilation::run_compiler_on_str(EVAL_GUARD_FIXTURE, |tcx| {
        crate::rewriter::rewrite_struct_param_fields_with_provenance(&Config::default(), tcx)
    })
    .unwrap();
    assert!(
        prov.iter().any(|p| p.stage == 1
            && p.origin.is_none()
            && p.derived
                .as_ref()
                .is_some_and(|d| d.kind == "local" && d.name == "__crat_g0")),
        "{prov:?}"
    );
}

#[test]
fn test_eval_provenance_field_spec_exposed_rename() {
    let mut config = Config::default();
    config.c_exposed_fns.insert("build".to_string());
    let (_, _, _, prov) = ::utils::compilation::run_compiler_on_str(EVAL_RENAME_FIXTURE, |tcx| {
        crate::rewriter::rewrite_struct_param_fields_with_provenance(&config, tcx)
    })
    .unwrap();
    assert_eq!(
        prov,
        vec![ProvenanceRecord {
            stage: 1,
            rewrite: "field-spec",
            derived: Some(key("fn", "build_field", "-", "-")),
            origin: Some(key("fn", "build", "-", "-")),
        }]
    );
}

#[test]
fn test_eval_provenance_gated_replay_only() {
    let gated = run_gated_pointer_prepasses(&Config::default(), EVAL_GATED_FIXTURE);
    let epoch: Vec<_> = gated
        .provenance
        .iter()
        .filter(|p| p.rewrite == "epoch-split")
        .collect();
    assert!(!epoch.is_empty(), "{}", gated.source);
    for p in &epoch {
        assert_eq!(
            gated.provenance.iter().filter(|q| q == p).count(),
            1,
            "{:?}",
            gated.provenance
        );
    }
}

#[test]
fn test_eval_provenance_disabled_gate_emits_nothing() {
    for rewrite in ["epoch-split", "array-index"] {
        let on = run_gated_pointer_prepasses(&Config::default(), EVAL_GATED_FIXTURE);
        assert!(
            on.provenance.iter().any(|p| p.rewrite == rewrite),
            "{:?}",
            on.provenance
        );
        let off = run_gated_pointer_prepasses(&disabled(&[rewrite]), EVAL_GATED_FIXTURE);
        assert!(
            off.provenance.iter().all(|p| p.rewrite != rewrite),
            "{rewrite}: {:?}",
            off.provenance
        );
    }
}

#[test]
fn test_foreign_out_param_local_stays_raw() {
    // `strtol` writes a thin C pointer through `&mut e`: `e` must keep its C layout.
    run_test(
        r#"
extern "C" {
    fn strtol(s: *const core::ffi::c_char, end: *mut *mut core::ffi::c_char,
              base: core::ffi::c_int) -> core::ffi::c_long;
}
pub unsafe fn parse(p: *const core::ffi::c_char) -> i64 {
    let mut e: *mut core::ffi::c_char = core::ptr::null_mut();
    let t = strtol(p, &mut e, 10);
    if !e.is_null() && *e == 0 { t } else { -1 }
}
"#,
        &["let mut e: *mut"],
        &["as *mut *mut", "let mut e: &"],
    );
}

#[test]
fn test_slice_field_behind_shared_ref_cast_is_shared_borrow() {
    // `cur` only reads `words` through `s: &State`; the cast view between the two offsets must
    // borrow it shared, while `put` keeps `words` a mutable slice.
    run_test(
        r#"
pub struct State { pub words: *mut u32, pub idx: u32 }
pub unsafe fn cur(s: *const State) -> *const i8 {
    (((*s).words).offset((*s).idx as usize as isize) as *mut i8).offset(1)
}
pub unsafe fn put(s: *mut State, v: u32) {
    *((*s).words).offset((*s).idx as isize) = v;
}
"#,
        &[
            "pub words: &'a mut [u32]",
            "bytemuck::cast_slice::<_,",
            "(&((s.words)",
        ],
        &["cast_slice_mut"],
    );
}

const FAILED_GROUP_CODE: &str = r#"
unsafe extern "C" {
    fn memchr(s: *const core::ffi::c_void, c: i32, n: usize) -> *mut core::ffi::c_void;
}
pub unsafe fn find(mut buffer: *const i8, mut size: usize, mut target: i32) -> i32 {
    let mut result: *mut core::ffi::c_void =
        memchr(buffer as *const core::ffi::c_void, target, size);
    if !result.is_null() {
        return (result as *mut i8).offset_from(buffer) as i32;
    }
    -1
}
pub unsafe fn foo(mut p: *mut i32) -> i32 {
    let mut q: *mut i32 = p.offset(3);
    *p = 1;
    *q = 3;
    *q
}
"#;

#[test]
fn test_array_local_rewriter_keeps_other_groups_when_one_group_fails() {
    let (s, changed) =
        rewrite_array_local_provenance_with_config(FAILED_GROUP_CODE, &Config::default());
    assert!(changed, "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("let mut q_idx: isize = (3) as isize"), "{s}");
    assert!(s.contains("*((p).offset(q_idx) as *mut i32) = 3"), "{s}");
    assert!(s.contains("let mut result: *mut core::ffi::c_void"), "{s}");
    assert!(!s.contains("result_idx"), "{s}");
}

#[test]
fn test_array_local_candidates_mark_only_failed_group_unknown() {
    let trial = rewrite_array_local_provenance_with_allowlist(
        FAILED_GROUP_CODE,
        None,
        &crate::rewriter::profitability::LineageCatalog::default(),
    );
    assert_eq!(trial.candidates.len(), 2, "{trial:#?}");
    assert_eq!(
        trial
            .candidates
            .iter()
            .filter(|candidate| candidate.counts.unknown == 1)
            .count(),
        1,
        "{trial:#?}"
    );
    assert_eq!(
        trial
            .candidates
            .iter()
            .filter(|candidate| candidate.counts.eliminated == 1 && candidate.counts.unknown == 0)
            .count(),
        1,
        "{trial:#?}"
    );
}

#[test]
fn test_array_local_trace_reports_dropped_group_once() {
    use crate::rewriter::array_local_trace::{TraceDecision, TraceEvent, TraceStage, TraceSubject};

    fn apply_events<'a>(events: &'a [TraceEvent], member: &str) -> Vec<&'a TraceEvent> {
        events
            .iter()
            .filter(|e| {
                e.stage == TraceStage::Apply
                    && matches!(&e.subject, TraceSubject::Member(name) if name == member)
            })
            .collect()
    }

    let events = array_local_trace_events(FAILED_GROUP_CODE);
    let result_events = apply_events(&events, "result");
    assert_eq!(result_events.len(), 1, "{events:#?}");
    assert_eq!(
        result_events[0].decision,
        TraceDecision::Dropped,
        "{events:#?}"
    );
    assert!(result_events[0].reason.contains("memchr"), "{events:#?}");

    // only the final round is traced: `q` has the same apply events as when
    // `foo` is the only function.
    let foo_only = array_local_trace_events(
        r#"
pub unsafe fn foo(mut p: *mut i32) -> i32 {
    let mut q: *mut i32 = p.offset(3);
    *p = 1;
    *q = 3;
    *q
}
"#,
    );
    assert!(!apply_events(&foo_only, "q").is_empty(), "{foo_only:#?}");
    assert_eq!(
        apply_events(&events, "q").len(),
        apply_events(&foo_only, "q").len(),
        "{events:#?}"
    );
}

const HEAP_ANCHOR_CODE: &str = r#"
unsafe extern "C" {
    fn malloc(n: usize) -> *mut core::ffi::c_void;
}
pub unsafe fn heap(mut n: usize) -> *mut i32 {
    let mut dest: *mut i32 = malloc(n.wrapping_mul(4)) as *mut i32;
    let mut p: *mut i32 = dest;
    let mut i: usize = 0;
    while i < n {
        *p = i as i32;
        p = p.offset(1);
        i = i.wrapping_add(1);
    }
    dest
}
"#;

#[test]
fn test_array_local_rewriter_indexes_member_of_heap_anchor() {
    let (s, changed) =
        rewrite_array_local_provenance_with_config(HEAP_ANCHOR_CODE, &Config::default());
    assert!(changed, "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("let mut dest: *mut i32 ="), "{s}");
    assert!(s.contains("let mut p_idx: isize = 0isize;"), "{s}");
    assert!(
        s.contains("*((dest).offset(p_idx) as *mut i32) = i as i32;"),
        "{s}"
    );
}

#[test]
fn test_array_local_rewriter_indexes_member_of_call_return_anchor() {
    let code = r#"
unsafe extern "C" {
    fn make(n: usize) -> *mut i32;
}
pub unsafe fn callret(mut n: usize) -> *mut i32 {
    let mut dest: *mut i32 = make(n);
    let mut p: *mut i32 = dest;
    let mut i: usize = 0;
    while i < n {
        *p = i as i32;
        p = p.offset(1);
        i = i.wrapping_add(1);
    }
    dest
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(changed, "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("let mut dest: *mut i32 = make(n);"), "{s}");
    assert!(s.contains("let mut p_idx: isize = 0isize;"), "{s}");
    assert!(
        s.contains("*((dest).offset(p_idx) as *mut i32) = i as i32;"),
        "{s}"
    );
}

#[test]
fn test_array_local_rewriter_derived_anchor_can_be_disabled() {
    let (s, changed) = rewrite_array_local_provenance_with_config(
        HEAP_ANCHOR_CODE,
        &disabled(&["derived-anchor"]),
    );
    assert!(!changed, "{s}");
    assert!(!s.contains("p_idx"), "{s}");
}
