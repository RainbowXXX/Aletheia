use std::path::{Path, PathBuf};
use std::process::Command;

use aletheia::core::{CtorDecl, Environment, FieldDecl, InductiveDecl, ParamDecl, RecShape, Term};
use aletheia::elab::ElabState;
use aletheia::export;
use aletheia::kernel;
use aletheia::level::{Level, Sort};

fn project_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn checker_bin() -> PathBuf {
    project_root().join("formal/.lake/build/bin/aletheia-check")
}

fn run_lean_checker(alecore: &str, tag: &str) -> Result<String, String> {
    let bin = checker_bin();
    assert!(
        bin.exists(),
        "Lean 4 external checker not built at `{}` — run `cd formal && lake build` first",
        bin.display()
    );
    let tmp = std::env::temp_dir().join(format!("aletheia_ext_{tag}_{}.alecore", std::process::id()));
    std::fs::write(&tmp, alecore).map_err(|e| format!("write tmp failed: {e}"))?;
    let out = Command::new(&bin)
        .arg(&tmp)
        .output()
        .map_err(|e| format!("failed to spawn `{}`: {e}", bin.display()))?;
    let _ = std::fs::remove_file(&tmp);
    let stdout = String::from_utf8_lossy(&out.stdout).to_string();
    let stderr = String::from_utf8_lossy(&out.stderr).to_string();
    if out.status.success() {
        Ok(stdout)
    } else {
        Err(format!("{stdout}{stderr}"))
    }
}

fn load_and_export(rel_path: &str) -> String {
    let root = project_root();
    let mut elab = ElabState::new();
    elab.add_search_path(root.join("stdlib"));
    elab.load_file(&root.join(rel_path))
        .unwrap_or_else(|e| panic!("Rust kernel failed on `{rel_path}`: {e}"));
    export::export_env(&elab.env)
}

#[test]
fn ext_verify_stdlib_and_all_examples() {
    let files = [
        "stdlib/prelude.ale",
        "examples/01_observational_eq.ale",
        "examples/02_integers_quotient.ale",
        "examples/03_classical_and_sprop.ale",
        "examples/04_typeclasses_and_structures.ale",
        "examples/05_wtypes_and_wellfounded.ale",
    ];
    for rel in files {
        let exported = load_and_export(rel);
        let tag = Path::new(rel)
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("file");
        let out = run_lean_checker(&exported, tag)
            .unwrap_or_else(|err| panic!("Lean 4 external checker rejected `{rel}`:\n{err}"));
        assert!(out.contains("verified"), "unexpected checker output: {out}");
    }
}

#[test]
fn ext_verify_synthetic_ott_edge_cases() {
    let mut env = Environment::new();
    let u = Level::param("u");
    let v = Level::param("v");

    // 1. Polymorphic Box.{u} (A : Type u) : Type u | mk (x : A)
    let box_ind = InductiveDecl {
        name: "Box".to_string(),
        univ_params: vec!["u".to_string()],
        params: vec![ParamDecl {
            name: "A".to_string(),
            ty: Term::sort(Sort::type_u(u.clone())),
            sort: Sort::type_u(Level::succ(u.clone())),
        }],
        sort: Sort::type_u(u.clone()),
        ctors: vec![CtorDecl {
            name: "Box.mk".to_string(),
            fields: vec![FieldDecl {
                name: "val".to_string(),
                ty: Term::var(0),
                sort: Sort::type_u(u.clone()),
                rec_shape: RecShape::NonRec,
            }],
        }],
    };
    kernel::add_inductive(&mut env, box_ind).unwrap();

    // 2. Parameterized Cast on Box.{u} A -> Box.{u} B + CastRefl
    //    def box_cast.{u} (A B : Type u) (e : A ~ B) (x : A) : Box.{u} B :=
    //      cast.{u} (Box.{u} A) (Box.{u} B) e (Box.mk.{u} A x)
    let box_a = Term::app(Term::cnst("Box", vec![u.clone()]), Term::var(3));
    let box_b = Term::app(Term::cnst("Box", vec![u.clone()]), Term::var(2));
    let cast_body = std::rc::Rc::new(Term::Cast {
        level: u.clone(),
        from: box_a,
        to: box_b.clone(),
        eq: Term::var(1),
        val: Term::apps(Term::cnst("Box.mk", vec![u.clone()]), [Term::var(3), Term::var(0)]),
    });
    let box_cast_ty = Term::pi(
        "A",
        Sort::type_u(Level::succ(u.clone())),
        Sort::type_u(Level::succ(u.clone())),
        Term::sort(Sort::type_u(u.clone())),
        Term::pi(
            "B",
            Sort::type_u(Level::succ(u.clone())),
            Sort::type_u(Level::succ(u.clone())),
            Term::sort(Sort::type_u(u.clone())),
            Term::pi(
                "e",
                Sort::SProp,
                Sort::type_u(u.clone()),
                std::rc::Rc::new(Term::ObsEq {
                    ty_sort: Sort::type_u(Level::succ(u.clone())),
                    ty: Term::sort(Sort::type_u(u.clone())),
                    lhs: Term::var(1),
                    rhs: Term::var(0),
                }),
                Term::pi(
                    "x",
                    Sort::type_u(u.clone()),
                    Sort::type_u(u.clone()),
                    Term::var(2),
                    box_b,
                ),
            ),
        ),
    );
    let box_cast_term = Term::lam(
        "A",
        Term::sort(Sort::type_u(u.clone())),
        Term::lam(
            "B",
            Term::sort(Sort::type_u(u.clone())),
            Term::lam(
                "e",
                std::rc::Rc::new(Term::ObsEq {
                    ty_sort: Sort::type_u(Level::succ(u.clone())),
                    ty: Term::sort(Sort::type_u(u.clone())),
                    lhs: Term::var(1),
                    rhs: Term::var(0),
                }),
                Term::lam("x", Term::var(2), cast_body),
            ),
        ),
    );
    kernel::add_def(
        &mut env,
        "box_cast".to_string(),
        vec!["u".to_string()],
        box_cast_ty,
        box_cast_term,
        false,
        false,
    )
    .unwrap();

    // 3. Empty SProp inductive allowing large elimination into Type v
    let empty_s = InductiveDecl {
        name: "MyFalse".to_string(),
        univ_params: vec![],
        params: vec![],
        sort: Sort::SProp,
        ctors: vec![],
    };
    kernel::add_inductive(&mut env, empty_s).unwrap();
    let elim_ty = Term::pi(
        "A",
        Sort::type_u(Level::succ(v.clone())),
        Sort::type_u(Level::succ(v.clone())),
        Term::sort(Sort::type_u(v.clone())),
        Term::pi(
            "h",
            Sort::SProp,
            Sort::type_u(v.clone()),
            Term::cnst("MyFalse", vec![]),
            Term::var(1),
        ),
    );
    let elim_body = Term::lam(
        "A",
        Term::sort(Sort::type_u(v.clone())),
        Term::lam(
            "h",
            Term::cnst("MyFalse", vec![]),
            std::rc::Rc::new(Term::IndRec {
                ind_name: "MyFalse".to_string(),
                levels: vec![],
                motive_sort: Sort::type_u(v.clone()),
                params: vec![],
                motive: Term::lam("_", Term::cnst("MyFalse", vec![]), Term::var(2)),
                branches: vec![],
                scrut: Term::var(0),
            }),
        ),
    );
    kernel::add_def(
        &mut env,
        "my_false_elim".to_string(),
        vec!["v".to_string()],
        elim_ty,
        elim_body,
        false,
        false,
    )
    .unwrap();

    let exported = export::export_env(&env);
    let out = run_lean_checker(&exported, "synthetic_ott")
        .unwrap_or_else(|e| panic!("Lean 4 external checker rejected synthetic OTT suite:\n{e}"));
    assert!(out.contains("4 top-level declarations"), "unexpected output: {out}");
}

#[test]
fn ext_rejects_adversarial_corrupted_alecore() {
    let cases: &[(&str, &str)] = &[
        // 1. Direct type mismatch: tt_s : ⊥_s
        (
            "bad_empty_proof",
            r#"(alecore 1
              (def "boom" () (emptys) (tts) true false)
            )"#,
        ),
        // 2. Non-strictly-positive inductive: Bad | mk : (Bad -> Bad) -> Bad
        (
            "bad_neg_inductive",
            r#"(alecore 1
              (inductive "Bad" () () (type (z))
                ((ctor "Bad.mk" ((field "f" (pi "_" (type (z)) (type (z)) (const "Bad" ()) (const "Bad" ())) (type (z)))))))
            )"#,
        ),
        // 3. Russell / predicativity violation: field in Type 0 inside Type 0 inductive
        (
            "bad_predicativity",
            r#"(alecore 1
              (inductive "Big" () () (type (z))
                ((ctor "Big.mk" ((field "A" (sort (type (z))) (type (s (z))))))))
            )"#,
        ),
        // 4. Illegal large elimination of 1-ctor SProp inductive into Type 0
        (
            "bad_sprop_large_elim",
            r#"(alecore 1
              (inductive "UnitP" () () (sprop) ((ctor "UnitP.mk" ())))
              (inductive "Bool" () () (type (z)) ((ctor "Bool.false" ()) (ctor "Bool.true" ())))
              (def "bad_elim" ()
                (pi "h" (sprop) (type (z)) (const "UnitP" ()) (const "Bool" ()))
                (lam "h" (const "UnitP" ())
                  (indrec "UnitP" () (type (z)) () (lam "_" (const "UnitP" ()) (const "Bool" ())) ((const "Bool.true" ())) (var 0)))
                false false)
            )"#,
        ),
        // 5. Unbound universe parameter `u`
        (
            "bad_unbound_univ",
            r#"(alecore 1
              (axiom "leak" () (sort (type (p "u"))) false)
            )"#,
        ),
        // 6. Theorem with non-SProp type
        (
            "bad_thm_type",
            r#"(alecore 1
              (inductive "Unit" () () (type (z)) ((ctor "Unit.mk" ())))
              (def "not_prop" () (const "Unit" ()) (const "Unit.mk" ()) true false)
            )"#,
        ),
        // 7. Computable def secretly calling a noncomputable axiom
        (
            "bad_noncomp_leak",
            r#"(alecore 1
              (inductive "Unit" () () (type (z)) ((ctor "Unit.mk" ())))
              (axiom "choice_u" () (const "Unit" ()) true)
              (def "sneaky" () (const "Unit" ()) (const "choice_u" ()) false false)
            )"#,
        ),
        // 8. Polymorphic universe inequality soundness: (Type u ~ Type v) must NOT reduce to ⊥_s
        (
            "bad_univ_obseq_false",
            r#"(alecore 1
              (def "bogus_neq" ("u" "v")
                (pi "h" (sprop) (sprop)
                  (obseq (type (s (m (s (p "u")) (s (p "v")))))
                    (sort (type (m (s (p "u")) (s (p "v")))))
                    (sort (type (p "u")))
                    (sort (type (p "v"))))
                  (emptys))
                (lam "h"
                  (obseq (type (s (m (s (p "u")) (s (p "v")))))
                    (sort (type (m (s (p "u")) (s (p "v")))))
                    (sort (type (p "u")))
                    (sort (type (p "v"))))
                  (var 0))
                true false)
            )"#,
        ),
        // 9. Duplicate declaration name
        (
            "bad_redef",
            r#"(alecore 1
              (axiom "A" () (sort (sprop)) false)
              (axiom "A" () (sort (sprop)) false)
            )"#,
        ),
    ];

    for (name, src) in cases {
        let res = run_lean_checker(src, name);
        assert!(
            res.is_err(),
            "SECURITY BUG: Lean 4 external checker ACCEPTED invalid `{name}`!\nstdout: {:?}",
            res.ok()
        );
    }
}
