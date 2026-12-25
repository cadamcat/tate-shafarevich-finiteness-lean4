-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.RSum

/-!
# Telescope on the internal powerset
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA
open NSA
set_option synthInstance.maxSize 4096

variable {I : Obj}

namespace IPred

def fullP : IPred I := Transfer.Prog.read ((_ : PUnit.{1}) × Type _) (fun ρ => (delta% ρ.2) → Prop) (fun ρ x => True) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I) (IPred I) (by
                           (set_option backward.isDefEq.respectTransparency false in
                            have q10 := fun (q1 : ShelfModel.Stage) => have q8 := (fun (q2 : ShelfModel.Sample → Type _) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ q2
                              (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q4 (@Transfer.tr_std q1 Type Prop) :);
                              have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q7 := (@Transfer.Prog.fits q1 ((_ : PUnit.{1}) × Type _) (fun ρ => ρ.2 → Prop) (fun ρ x => True)
                              (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I) (IPred I) (fun i => ⟨PUnit.unit, q2 i⟩) q4 q6 :); (Transfer.doneBase q1 _ q7 :) :);
                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (_ + 1)) (Type _)) q8 :)
                            exact Transfer.doneClose _ _ q10))
def emptyP : IPred I := Transfer.Prog.read ((_ : PUnit.{1}) × Type _) (fun ρ => (delta% ρ.2) → Prop) (fun ρ x => False) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I) (IPred I) (by
                            (set_option backward.isDefEq.respectTransparency false in
                             have q10 := fun (q1 : ShelfModel.Stage) => have q8 := (fun (q2 : ShelfModel.Sample → Type _) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ q2
                               (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q4 (@Transfer.tr_std q1 Type Prop) :);
                               have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q7 := (@Transfer.Prog.fits q1 ((_ : PUnit.{1}) × Type _) (fun ρ => ρ.2 → Prop) (fun ρ x => False)
                               (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I) (IPred I) (fun i => ⟨PUnit.unit, q2 i⟩) q4 q6 :); (Transfer.doneBase q1 _ q7 :) :);
                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (_ + 1)) (Type _)) q8 :)
                             exact Transfer.doneClose _ _ q10))
def plus (i : I) (s : IPred I) : IPred I := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type _) × (delta% ρ.2)) × ((delta% (delta% ρ.1).2) → Prop)) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) → Prop) (fun ρ j =>
  j = (delta% (delta% ρ.1).2) ∨ (delta% ρ.2) j) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type _) × (delta% ρ.2)) (fun ρ => (delta% (delta% ρ.1).2) → Prop) (IPred I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ => (delta% ρ.2)) I
  (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I) i) s) (IPred I) (by
                                                (set_option backward.isDefEq.respectTransparency false in
                                                 have q23 := fun (q1 : ShelfModel.Stage) => have q21 := (fun (q2 : ShelfModel.Sample → Type _) (q3 : Rep q1 I q2) => have q20 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → q2
                                                   (q4.run i)) (q6 : Rep q4.stage i q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q2 (q4.run i))
                                                   (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q7
                                                   (@Transfer.tr_std q4.stage Type Prop) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q19 := (fun (q10 : Reidx q4.stage)
                                                   (q11 : (i : ShelfModel.Sample) → q2 (q4.run (q10.run i)) → Prop) (q12 : Rep q10.stage s q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard
                                                   (Type _)) _ I _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ =>
                                                   ρ.2) I _ i _ (fun i => q5 (q10.run i)) q13 (Rep.reidx q6 q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) (IPred I) _ s _ q11 q14 q12 :);
                                                   have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q13 (@Transfer.tr_std q10.stage Type Prop) :);
                                                   have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q16 :); have q18 := (@Transfer.Prog.fits q10.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type _) × ρ.2) × (ρ.1.2 → Prop))
                                                   (fun ρ => ρ.1.1.2 → Prop) (fun ρ j => j = ρ.1.2 ∨ ρ.2 j) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type _) × ρ.2) (fun ρ => ρ.1.2 → Prop) (IPred I) (Transfer.Prog.push
                                                   ((_ : PUnit.{1}) × Type _) (fun ρ => ρ.2) I (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I) i) s) (IPred I) (fun i => ⟨⟨⟨PUnit.unit, q2
                                                   (q4.run (q10.run i))⟩, q5 (q10.run i)⟩, q11 i⟩) q15 q17 :); (Transfer.doneBase q10.stage _ q18 :) :); (Transfer.discharge _ _ (IPred I) _ _ q9 q19 :) :);
                                                   (Transfer.discharge _ _ _ _ _ q3 q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (_ + 1)) (Type _)) q21 :)
                                                 exact Transfer.doneClose _ _ q23))

@[simp] theorem mem_fullP (i : I) : i ∈ (fullP : IPred I) := by (suffices q0 : ∀ {I : Type u_1} (i : I), True from (by
                                                                    set_option backward.isDefEq.respectTransparency false in
                                                                    have q16 := fun (q7 : ShelfModel.Stage) => have q14 := (fun (q8 : ShelfModel.Sample → Type u_1) (q9 : Rep q7 I q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                      Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q8 (@Transfer.Prog.models_empty q7) q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                      (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q10 (@Transfer.tr_std q7 Type Prop) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                      ρ.1.2 → ρ.2) _ _ q11 :); have q13 := (@Transfer.Prog.fits q7 ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → Prop) (fun ρ x => True) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                      Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) (IPred I) (fun i => ⟨PUnit.unit, q8 i⟩) q10 q12 :); (Transfer.doneBase q7 _ q13 :) :);
                                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 (Type (u_1 + 1)) (Type u_1)) q14 :)
                                                                    have q31 := fun (q1 : ShelfModel.Stage) => have q29 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q28 := (fun (q4 : Reidx q1)
                                                                      (q5 : (i : ShelfModel.Sample) → q2 (q4.run i)) (q6 : Rep q4.stage i q5) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
                                                                      (Type u_1)) _ I _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                      (Transfer.doneClose _ _ q16) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q17
                                                                      (@Transfer.tr_std q4.stage Type Prop) :); have q20 := (@Transfer.Prog.models_push q4.stage ((_ : (_ : PUnit.{1}) × Type u_1) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr I
                                                                      (fixed Prop)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1)
                                                                      (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) (fixed Prop)) fullP (fun i => ⟨⟨PUnit.unit, q2 (q4.run i)⟩, Prop⟩) (fun i x => True) q19 q18 :);
                                                                      have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ q5 q20 q6 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I
                                                                      (fixed Prop) fullP i) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval fullP i) _ (fun i => True)
                                                                      (@Transfer.Prog.models_empty q4.stage) q22 :); have q24 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q23 :); have q26 := (fun (q25 : ShelfModel.Sample) => @q0 (q2
                                                                      (q4.run q25)) (q5 q25) :); (Transfer.doneBase q4.stage _ (Transfer.finish (i ∈ fullP) _ q24 q26) :) :); (Transfer.discharge _ _ _ _ _ q3 q28 :) :);
                                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q29 :)
                                                                    exact Transfer.doneClose _ _ q31); clear I mem_fullP i; intro I i); trivial
@[simp] theorem mem_emptyP (i : I) : i ∉ (emptyP : IPred I) := by (suffices q0 : ∀ {I : Type u_1} (i : I), ¬(fun x => False) i from (by
                                                                      set_option backward.isDefEq.respectTransparency false in
                                                                      have q16 := fun (q7 : ShelfModel.Stage) => have q14 := (fun (q8 : ShelfModel.Sample → Type u_1) (q9 : Rep q7 I q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                        Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q8 (@Transfer.Prog.models_empty q7) q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                        (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q10 (@Transfer.tr_std q7 Type Prop) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                        ρ.1.2 → ρ.2) _ _ q11 :); have q13 := (@Transfer.Prog.fits q7 ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → Prop) (fun ρ x => False)
                                                                        (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) (IPred I) (fun i => ⟨PUnit.unit, q8 i⟩) q10 q12 :);
                                                                        (Transfer.doneBase q7 _ q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 (Type (u_1 + 1)) (Type u_1)) q14 :)
                                                                      have q31 := fun (q1 : ShelfModel.Stage) => have q29 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q28 := (fun (q4 : Reidx q1)
                                                                        (q5 : (i : ShelfModel.Sample) → q2 (q4.run i)) (q6 : Rep q4.stage i q5) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
                                                                        (Type u_1)) _ I _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                        (Transfer.doneClose _ _ q16) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q17
                                                                        (@Transfer.tr_std q4.stage Type Prop) :); have q20 := (@Transfer.Prog.models_push q4.stage ((_ : (_ : PUnit.{1}) × Type u_1) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr I
                                                                        (fixed Prop)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1)
                                                                        (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) (fixed Prop)) emptyP (fun i => ⟨⟨PUnit.unit, q2 (q4.run i)⟩, Prop⟩) (fun i x => False) q19 q18 :);
                                                                        have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ q5 q20 q6 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I
                                                                        (fixed Prop) emptyP i) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval emptyP i) _ (fun i => False)
                                                                        (@Transfer.Prog.models_empty q4.stage) q22 :); have q24 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q23 :); have q26 := (fun (q25 : ShelfModel.Sample) => @q0 (q2
                                                                        (q4.run q25)) (q5 q25) :); have q27 := (Transfer.finish _ _ (Transfer.tr_not (i ∈ emptyP) _ q24) q26 :); (Transfer.doneBase q4.stage _ q27 :) :);
                                                                        (Transfer.discharge _ _ _ _ _ q3 q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q29 :)
                                                                      exact Transfer.doneClose _ _ q31); clear I mem_emptyP i; intro I i); simp
@[simp] theorem mem_plus {s : IPred I} {i j : I} : j ∈ plus i s ↔ j = i ∨ j ∈ s := by
  (suffices q0 : ∀ {I : Type u_1} {i : I} {s : I → Prop} {j : I}, (fun j => j = i ∨ s j) j ↔ j = i ∨ s j from (by
      set_option backward.isDefEq.respectTransparency false in
      let q8 := fixed Prop
      have q39 := fun (q17 : ShelfModel.Stage) => have q37 := (fun (q18 : ShelfModel.Sample → Type u_1) (q19 : Rep q17 I q18) => have q36 := (fun (q20 : Reidx q17) (q21 : (i : ShelfModel.Sample) → q18 (q20.run i))
        (q22 : Rep q20.stage i q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q18 (q20.run i)) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx q19 q20) :);
        have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q8 _ (fun i => Prop) q23 (@Transfer.tr_std q20.stage Type Prop) :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q24 :);
        have q35 := (fun (q26 : Reidx q20.stage) (q27 : (i : ShelfModel.Sample) → q18 (q20.run (q26.run i)) → Prop) (q28 : Rep q26.stage s q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
        (Type u_1)) _ I _ (fun i => q18 (q20.run (q26.run i))) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx q19 q20) q26) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) I _ i _ (fun i => q21 (q26.run i)) q29
        (Rep.reidx q22 q26) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) (IPred I) _ s _ q27 q30 q28 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q8 _ (fun i => Prop) q29
        (@Transfer.tr_std q26.stage Type Prop) :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q32 :); have q34 := (@Transfer.Prog.fits q26.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type u_1) × ρ.2) × (ρ.1.2 → Prop))
        (fun ρ => ρ.1.1.2 → Prop) (fun ρ j => j = ρ.1.2 ∨ ρ.2 j) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type u_1) × ρ.2) (fun ρ => ρ.1.2 → Prop) (IPred I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2) I
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) i) s) (IPred I) (fun i => ⟨⟨⟨PUnit.unit, q18 (q20.run (q26.run i))⟩, q21 (q26.run i)⟩, q27 i⟩) q31 q33 :);
        (Transfer.doneBase q26.stage _ q34 :) :); (Transfer.discharge _ _ (IPred I) _ _ q25 q35 :) :); (Transfer.discharge _ _ _ _ _ q19 q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 (Type (u_1 + 1)) (Type u_1)) q37 :)
      have q67 := fun (q1 : ShelfModel.Stage) => have q65 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q64 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → q2 (q4.run i)) (q6 : Rep q4.stage i q5) =>
        have q7 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q9 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ q8 _ (fun i => Prop) q7 (@Transfer.tr_std q4.stage Type Prop) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q63 := (fun (q11 : Reidx q4.stage)
        (q12 : (i : ShelfModel.Sample) → q2 (q4.run (q11.run i)) → Prop) (q13 : Rep q11.stage s q12) => have q61 := (fun (q14 : Reidx q11.stage) (q15 : (i : ShelfModel.Sample) → q2 (q4.run (q11.run (q14.run i))))
        (q16 : Rep q14.stage j q15) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q4.run (q11.run (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx
        (Rep.reidx (Rep.reidx q3 q4) q11) q14) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) I _ i _ (fun i => q5 (q11.run (q14.run i))) q40 (Rep.reidx (Rep.reidx q6 q11) q14) :); have q42 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.2 → Prop) (IPred I) _ s _ (fun i => q12 (q14.run i)) q41 (Rep.reidx q13 q14) :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q39) _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ q8 _ (fun i => Prop) q40 (@Transfer.tr_std q14.stage Type Prop) :); have q45 := (@Transfer.Prog.models_push q14.stage ((_ : (_ : PUnit.{1}) × Type u_1) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr I q8)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) q8) (plus i s) (fun i =>
        ⟨⟨PUnit.unit, q2 (q4.run (q11.run (q14.run i)))⟩, Prop⟩) (fun i j => j = q5 (q11.run (q14.run i)) ∨ q12 (q14.run i) j) q44 q43 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ j _ q15 q45 q16 :);
        have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q8 (plus i s) j) _ q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Prop) q8 _ (ieval (plus i s) j) _ (fun i => q15 i = q5 (q11.run (q14.run i)) ∨ q12
        (q14.run i) (q15 i)) (@Transfer.Prog.models_empty q14.stage) q47 :); have q49 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q48 :); have q50 := (Transfer.tr_eq _ _ _ _ _ _ q16 (Rep.reidx (Rep.reidx q6 q11) q14) :);
        have q51 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I q8) _ s _ (fun i => q12 (q14.run i)) q44 (Rep.reidx q13 q14) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ j _ q15 q51 q16 :);
        have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q8 s j) _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Prop) q8 _ (ieval s j) _ (fun i => q12 (q14.run i) (q15 i))
        (@Transfer.Prog.models_empty q14.stage) q53 :); have q55 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q54 :); have q56 := (Transfer.tr_iff (j ∈ plus i s) _ _ _ q49 (Transfer.tr_or _ (j ∈ s) _ _ q50 q55) :); have q59 := (fun
        (q57 : ShelfModel.Sample) => @q0 (q2 (q4.run (q11.run (q14.run q57)))) (q5 (q11.run (q14.run q57))) (q12 (q14.run q57)) (q15 q57) :); (Transfer.doneBase q14.stage _ (Transfer.finish _ _ q56 q59) :) :); (Transfer.discharge _ _ _ _ _
        (Rep.reidx (Rep.reidx q3 q4) q11) q61 :) :); (Transfer.discharge _ _ (IPred I) _ _ q10 q63 :) :); (Transfer.discharge _ _ _ _ _ q3 q64 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q65 :)
      exact Transfer.doneClose _ _ q67); clear I mem_plus s i j; intro I i s j); rfl

end IPred

open IPred Growth HMeasure

private theorem sum_chain₀ {I : Type*} [LinearOrder I] (f : (I → Prop) → ℝ)
    (s : Finset I) (down : ∀ i j, i < j → j ∈ s → i ∈ s) :
    ∑ j ∈ s, (f (fun i => i = j ∨ i < j) - f (fun i => i < j)) =
      f (fun i => i ∈ s) - f (fun _ => False) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | @insert a s h ih =>
    have e (i) : i ∈ s ↔ i < a :=
      ⟨h i, fun l => Finset.mem_of_mem_insert_of_ne
        (down _ _ l (Finset.mem_insert_self ..)) l.ne⟩
    rw [Finset.sum_insert (by simp [e]), ih (fun i j k m => (e i).mpr (k.trans (h j m)))]
    simp only [Finset.mem_insert,e]
    ring

set_option maxHeartbeats 4000000 in
/-- Evaluate a telescoping sum along initial segments `p j` (indices before j). -/
theorem sum_chain {I : Obj} {G : Scale} [G.Small I]
    (p : I → IPred I) (ir : ∀ i, i ∉ p i)
    (tr : ∀ i j k, i ∈ p j → j ∈ p k → i ∈ p k)
    (tot : ∀ i j, i ∉ p j → j ∉ p i → i = j)
    (f : IPred I → G.R) (lp : Legal p) (lf : Legal f) :
    Scale.sum (fun j => f (plus j (p j)) - f (p j)) = f fullP - f emptyP := by
  have := G.small_hFinite I
  obtain ⟨p,rfl⟩ := lp.internal
  obtain ⟨s,hf,he,hs,k⟩ : ∃ s : HFinset (IPred I), fullP ∈ s ∧ emptyP ∈ s ∧
      (∀ i, p i ∈ s ∧ plus i (p i) ∈ s) ∧
      (HFinset.card s : ℝˢ) ≤ (hcard I : ℝˢ) + hcard I + 1 + 1 := by
    (suffices q0 : ∀ {I : Type u_1}, Finite I → ∀ (p : I → I → Prop), ∃ (s : Finset (I → Prop)), (fun (x : I) => True) ∈ s ∧ (fun (x : I) => False) ∈ s ∧ (∀ (i : I), p i ∈ s ∧ (fun (j : I) => j = i ∨ p i j) ∈ s) ∧ Nat.cast
       (Finset.card s) ≤ HAdd.hAdd (α := ℝ) (Nat.cast (Nat.card I)) (Nat.cast (Nat.card I)) + OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := GermKit.U.standard (Type u_1)
        have q37 := fun (q28 : ShelfModel.Stage) => have q35 := (fun (q29 : ShelfModel.Sample → Type u_1) (q30 : Rep q28 I q29) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _ q29
          (@Transfer.Prog.models_empty q28) q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q31 (@Transfer.tr_std q28 Type Prop) :);
          have q33 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q32 :); have q34 := (@Transfer.Prog.fits q28 ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → Prop) (fun ρ x => True) (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type u_1) q4 Transfer.Prog.empty I) (IPred I) (fun i => ⟨PUnit.unit, q29 i⟩) q31 q33 :); (Transfer.doneBase q28 _ q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28 (Type (u_1 + 1)) (Type u_1)) q35 :)
        have q50 := fun (q41 : ShelfModel.Stage) => have q48 := (fun (q42 : ShelfModel.Sample → Type u_1) (q43 : Rep q41 I q42) => have q44 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _ q42
          (@Transfer.Prog.models_empty q41) q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q44 (@Transfer.tr_std q41 Type Prop) :);
          have q46 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q45 :); have q47 := (@Transfer.Prog.fits q41 ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → Prop) (fun ρ x => False) (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type u_1) q4 Transfer.Prog.empty I) (IPred I) (fun i => ⟨PUnit.unit, q42 i⟩) q44 q46 :); (Transfer.doneBase q41 _ q47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q41 (Type (u_1 + 1)) (Type u_1)) q48 :)
        let q103 := fixed ℝ
        let q105 : (Hy ℝ) := hnatCast (hcard I)
        let q106 := q105 + q105
        let q107 := q106 + 1
        have q133 := fun (q1 : ShelfModel.Stage) => have q131 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q5 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _
          (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q130 := (fun (q6 : Reidx q1) (q7 : ∀ (i : ShelfModel.Sample), Finite (q2 (q6.run i))) =>
          have q8 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _
          (IPred I) _ (fun i => q2 (q6.run i) → Prop) q8 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q8 (@Transfer.tr_std _ Type Prop))) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q9 :); have q128 := (fun (q11 : Reidx q6.stage) (q12 : (i : ShelfModel.Sample) → q2 (q6.run (q11.run i)) → q2 (q6.run (q11.run i)) → Prop) (q13 : Rep q11.stage p q12) => have q14 := (Transfer.Prog.models_push _
          (fun ρ => Type u_1) q4 _ I _ (fun i => q2 (q6.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q6) q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
          (fixed Prop) _ (fun i => Prop) q14 (@Transfer.tr_std q11.stage Type Prop) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _
          (IPred I) _ (fun i => q2 (q6.run (q11.run i)) → Prop) (@Transfer.Prog.models_empty q11.stage) q16 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q17 :); have q123 := (fun (q19 : Obj.El (HFinset (IPred I)))
          (q20 : Reidx q11.stage) (q21 : (i : ShelfModel.Sample) → Finset (q2 (q6.run (q11.run (q20.run i))) → Prop)) (q22 : Rep q20.stage q19 q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _ (fun i => q2
          (q6.run (q11.run (q20.run i)))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q11) q20) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _
          (fun i => Prop) q23 (@Transfer.tr_std q20.stage Type Prop) :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ (IPred I) _ (fun i => q2
          (q6.run (q11.run (q20.run i))) → Prop) (@Transfer.Prog.models_empty q20.stage) q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset (IPred I)) _ q19 _ q21 q26 q22 :);
          have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q37) _ q23 :); have q39 := (@Transfer.Prog.models_push q20.stage ((ρ : (_ : PUnit.{1}) × Type u_1) × Finset ρ.2) (fun ρ => ρ.1.2) (IPred I) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finset ρ.2) (HFinset (IPred I)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty (IPred I)) q19) fullP (fun i => ⟨⟨PUnit.unit, q2 (q6.run (q11.run
          (q20.run i))) → Prop⟩, q21 i⟩) (fun i x => True) q27 q38 :); have q40 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q39 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q50) _ q23 :);
          have q52 := (@Transfer.Prog.models_push q20.stage ((ρ : (_ : PUnit.{1}) × Type u_1) × Finset ρ.2) (fun ρ => ρ.1.2) (IPred I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finset ρ.2) (HFinset (IPred I))
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty (IPred I)) q19) emptyP (fun i => ⟨⟨PUnit.unit, q2 (q6.run (q11.run (q20.run i))) → Prop⟩, q21 i⟩) (fun i x => False) q27 q51 :);
          have q53 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q52 :); have q98 := (fun (q54 : Obj.El I) (q55 : Reidx q20.stage) (q56 : (i : ShelfModel.Sample) → q2 (q6.run (q11.run (q20.run (q55.run i)))))
          (q57 : Rep q55.stage q54 q56) => have q58 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q11) q20) q55 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _ (fun i => q2 (q6.run (q11.run (q20.run
          (q55.run i))))) (@Transfer.Prog.models_empty q55.stage) q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q59 (@Transfer.tr_std q55.stage Type Prop) :);
          have q61 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ (IPred I) _ (fun i => q2 (q6.run (q11.run (q20.run (q55.run i)))) → Prop)
          (@Transfer.Prog.models_empty q55.stage) q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset (IPred I)) _ q19 _ (fun i => q21 (q55.run i)) q62 (@Rep.reidx _ _ _ q19 q21 q22 q55) :);
          have q64 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ (IPred I) _ (fun i => q2 (q6.run (q11.run (q20.run (q55.run i)))) → Prop) q59 q61 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I
          (IPred I)) _ p _ (fun i => q12 (q20.run (q55.run i))) q64 (Rep.reidx (@Rep.reidx _ _ _ p q12 q13 q20) q55) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q54 _ q56 q65 q57 :);
          have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (IPred I) p q54) _ q66 :); have q68 := (@Transfer.Prog.models_push q55.stage ((ρ : (_ : PUnit.{1}) × Type u_1) × Finset ρ.2) (fun ρ => ρ.1.2) (IPred I)
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finset ρ.2) (HFinset (IPred I)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty (IPred I)) q19) (ieval p q54) (fun i => ⟨⟨PUnit.unit, q2 (q6.run
          (q11.run (q20.run (q55.run i)))) → Prop⟩, q21 (q55.run i)⟩) (fun i => q12 (q20.run (q55.run i)) (q56 i)) q63 q67 :); have q69 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q68 :); have q92 := (fun
          (q70 : ShelfModel.Stage) => have q90 := (fun (q71 : ShelfModel.Sample → Type u_1) (q72 : Rep q70 I q71) => have q89 := (fun (q73 : Reidx q70) (q74 : (i : ShelfModel.Sample) → q71 (q73.run i)) (q75 : Rep q73.stage q54 q74) =>
          have q76 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _ (fun i => q71 (q73.run i)) (@Transfer.Prog.models_empty q73.stage) (Rep.reidx q72 q73) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q76 (@Transfer.tr_std q73.stage Type Prop) :); have q78 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q77 :); have q88 := (fun (q79 : Reidx q73.stage)
          (q80 : (i : ShelfModel.Sample) → q71 (q73.run (q79.run i)) → Prop) (q81 : Rep q79.stage (ieval p q54) q80) => have q82 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _ (fun i => q71 (q73.run (q79.run i)))
          (@Transfer.Prog.models_empty q79.stage) (Rep.reidx (Rep.reidx q72 q73) q79) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) I _ q54 _ (fun i => q74 (q79.run i)) q82 (Rep.reidx q75 q79) :);
          have q84 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) (IPred I) _ (ieval p q54) _ q80 q83 q81 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q82
          (@Transfer.tr_std q79.stage Type Prop) :); have q86 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q85 :); have q87 := (@Transfer.Prog.fits q79.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type u_1) × ρ.2) × (ρ.1.2 → Prop))
          (fun ρ => ρ.1.1.2 → Prop) (fun ρ j => j = ρ.1.2 ∨ ρ.2 j) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type u_1) × ρ.2) (fun ρ => ρ.1.2 → Prop) (IPred I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2) I
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty I) q54) (ieval p q54)) (IPred I) (fun i => ⟨⟨⟨PUnit.unit, q71 (q73.run (q79.run i))⟩, q74 (q79.run i)⟩, q80 i⟩) q84 q86 :);
          (Transfer.doneBase q79.stage _ q87 :) :); (Transfer.discharge _ _ (IPred I) _ _ q78 q88 :) :); (Transfer.discharge _ _ _ _ _ q72 q89 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q70 (Type (u_1 + 1))
          (Type u_1)) q90 :) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) I _ q54 _ q56 q59 q57 :); have q94 := (@Transfer.Prog.models_push q55.stage ((ρ : (_ : PUnit.{1}) × Type u_1) × ρ.2) (fun ρ => ρ.1.2 → Prop) (IPred I)
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2) I (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty I) q54) (ieval p q54) (fun i => ⟨⟨PUnit.unit, q2 (q6.run (q11.run (q20.run
          (q55.run i))))⟩, q56 i⟩) (fun i => q12 (q20.run (q55.run i)) (q56 i)) q93 q67 :); have q95 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q92) _ q94 :); have q96 := (@Transfer.Prog.models_push q55.stage
          ((ρ : (_ : PUnit.{1}) × Type u_1) × Finset ρ.2) (fun ρ => ρ.1.2) (IPred I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finset ρ.2) (HFinset (IPred I)) (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type u_1) q4 Transfer.Prog.empty (IPred I)) q19) (plus q54 (ieval p q54)) (fun i => ⟨⟨PUnit.unit, q2 (q6.run (q11.run (q20.run (q55.run i)))) → Prop⟩, q21 (q55.run i)⟩) (fun i j => j = q56 i ∨ q12 (q20.run (q55.run i))
          (q56 i) j) q63 q95 :); have q97 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q96 :); (Transfer.tr_and _ _ _ _ q69 q97 :) :); have q99 := (@Transfer.tr_all q20.stage I (fun i => q2 (q6.run (q11.run (q20.run i))))
          (fun i => ieval p i ∈ q19 ∧ plus i (ieval p i) ∈ q19) (fun i i_1 => q12 (q20.run i) i_1 ∈ q21 i ∧ (fun j => j = i_1 ∨ q12 (q20.run i) i_1 j) ∈ q21 i) (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q11) q20) q98 :);
          have q100 := (@hnatCast._proof_1 ℝ Real.instNatCast (HFinset.card q19) :); have q101 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 (IPred I) q19) _ q27 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ (HFinset.card q19) _ (fun i => Finset.card (q21 i)) (@Transfer.Prog.models_empty q20.stage) q101 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q103 _ (hnatCast (HFinset.card q19)) _ (fun i => Nat.cast
          (Finset.card (q21 i))) (@Transfer.Prog.models_empty q20.stage) (Transfer.Prog.rep_read _ _ _ _ _ q100 _ q102) :); have q108 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 I) _ q23 :);
          have q109 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard I) _ (fun i => Nat.card (q2 (q6.run (q11.run (q20.run i))))) (@Transfer.Prog.models_empty q20.stage) q108 :); have q110 := (Transfer.Prog.rep_read _ _ _ _ _
          (@hnatCast._proof_1 ℝ Real.instNatCast (hcard I)) _ q109 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q103 _ q105 _ (fun i => Nat.cast (Nat.card (q2 (q6.run (q11.run (q20.run i))))))
          (@Transfer.Prog.models_empty q20.stage) q110 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q103 _ q105 _ (fun i => Nat.cast (Nat.card (q2 (q6.run (q11.run (q20.run i)))))) q111 q110 :);
          have q113 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q105 q105) _ q112 :); have q114 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q103 _ q106 _ (fun i => Nat.cast (Nat.card (q2 (q6.run (q11.run
          (q20.run i))))) + Nat.cast (Nat.card (q2 (q6.run (q11.run (q20.run i)))))) (@Transfer.Prog.models_empty q20.stage) q113 :); have q115 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q103 _ 1 _ (fun i => 1) q114
          (@Transfer.tr_std q20.stage ℝ 1) :); have q116 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q106 1) _ q115 :); have q117 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q103 _ q107 _ (fun i => Nat.cast
          (Nat.card (q2 (q6.run (q11.run (q20.run i))))) + Nat.cast (Nat.card (q2 (q6.run (q11.run (q20.run i))))) + 1) (@Transfer.Prog.models_empty q20.stage) q116 :); have q118 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q103 _ 1 _
          (fun i => 1) q117 (@Transfer.tr_std q20.stage ℝ 1) :); have q119 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q107 1) _ q118 :); have q120 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q103 _
          (q107 + 1) _ (fun i => Nat.cast (Nat.card (q2 (q6.run (q11.run (q20.run i))))) + Nat.cast (Nat.card (q2 (q6.run (q11.run (q20.run i))))) + 1 + 1) q104 q119 :); have q121 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ q120 :); have q122 := (Transfer.tr_and _ _ _ _ q53 (Transfer.tr_and _ _ _ _ q99 q121) :); (Transfer.tr_and _ _ _ _ q40 q122 :) :); have q124 := (@Transfer.tr_ex q11.stage (HFinset (IPred I)) (fun i => Finset (q2
          (q6.run (q11.run i)) → Prop)) (fun s => fullP ∈ s ∧ emptyP ∈ s ∧ (∀ (i : Obj.El I), ieval p i ∈ s ∧ plus i (ieval p i) ∈ s) ∧ hnatCast (HFinset.card s) ≤ q107 + 1) (fun (i : ShelfModel.Sample) (s : Finset (q2 (q6.run
          (q11.run i)) → Prop)) => (fun (x : q2 (q6.run (q11.run i))) => True) ∈ s ∧ (fun (x : q2 (q6.run (q11.run i))) => False) ∈ s ∧ (∀ (i_1 : q2 (q6.run (q11.run i))), q12 i i_1 ∈ s ∧ (fun (j : q2 (q6.run (q11.run i))) =>
          j = i_1 ∨ q12 i i_1 j) ∈ s) ∧ Nat.cast (Finset.card s) ≤ HAdd.hAdd (α := ℝ) (Nat.cast (Nat.card.{u_1} (q2 (q6.run (q11.run i))))) (Nat.cast (Nat.card.{u_1} (q2 (q6.run (q11.run i))))) + OfNat.ofNat (nat_lit 1) + OfNat.ofNat
          (nat_lit 1)) q18 q123 :); have q126 := (fun (q125 : ShelfModel.Sample) => q0 (q7 (q11.run q125)) (q12 q125) :); (Transfer.doneBase q11.stage _ (Transfer.finish _ _ q124 q126) :) :); (Transfer.discharge _ _ (Arr I
          (IPred I)) _ _ q10 q128 :) :); (Transfer.dischargeProof _ _ _ this _ q5 q130 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q131 :)
        exact Transfer.doneClose _ _ q133); rename_i qc0; clear I qc0 f lf this p ir tr tot lp; intro I this p)
    classical
    let := Fintype.ofFinite I
    let q (i : I) := fun j => j = i ∨ p i j
    refine ⟨insert _ (insert _ ((Finset.univ.image p) ∪ (Finset.univ.image q))),
      Finset.mem_insert_self .., Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
      fun i => ?_,?_⟩
    · constructor <;> apply Finset.mem_insert_of_mem <;> apply Finset.mem_insert_of_mem
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem p (Finset.mem_univ i))
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem q (Finset.mem_univ i))
    · rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
      norm_cast
      apply (Finset.card_insert_le ..).trans (Nat.succ_le_succ _)
      apply (Finset.card_insert_le ..).trans (Nat.succ_le_succ _)
      exact (Finset.card_union_le ..).trans
        (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  have : G.Light s := ⟨by (set_option backward.isDefEq.respectTransparency false in
                           rename_i qi1
                           let q2 : (Hy ℝ) := hnatCast (HFinset.card s)
                           have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                           let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                           let q6 := Tropic.Step.one q5
                           have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                           let q10 := Tropic.Step.two q5
                           let q11 : (Hy ℝ) := hnatCast (hcard I) + hnatCast (hcard I)
                           let q12 := q11 + 1
                           let q13 := q12 + 1
                           let q14 := Tropic.Op.sub q5 q2 q13
                           let q15 : (Tropic.Basis q5) := { base := 19, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => hnatCast (hcard I))) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q11)
                             fun h => q12) (Tropic.fork q5 5 (fun h => q13) fun h => q14)) }
                           have q16 := Tropic.spot_intro q5 q15 2 (hnatCast (hcard I)) 19 rfl rfl
                           have q17 := Tropic.Lin.radd _ _ _ _ q16 _ _ q16 _ _ (Tropic.spot_intro q5 q15 3 q11 19 rfl rfl) (@Eq.refl (Obj.El (fixed ℝ)) q11)
                           have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q15 3 q11 19 rfl rfl) _ _ (Tropic.spot_intro q5 q15 0 q6 19 rfl rfl) _ _ (Tropic.spot_intro q5 q15 4 q12 19 rfl rfl) rfl
                           have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q15 4 q12 19 rfl rfl) _ _ (Tropic.spot_intro q5 q15 0 q6 19 rfl rfl) _ _ (Tropic.spot_intro q5 q15 5 q13 19 rfl rfl) (@Eq.refl (Obj.El (fixed ℝ)) q13)
                           have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q15 6 q14 19 rfl rfl) _ _ (Tropic.spot_intro q5 q15 5 q13 19 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q2 19 rfl rfl) (Tropic.Op.subRow q5 q2 q13)
                           have q21 := Tropic.Lin.rzPlus q5 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) q19
                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) q20
                           have q22 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q17 _ q18) _ q21
                           have q30 := @Iff.mp _ (Tropic.Good q5 true true q14) (Tropic.Op.leSub q5 q2 q13) k
                           have q31 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q5 q15 6 q14 19 rfl rfl) q30
                           have q41 := Tropic.checked q5 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                             (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))))) 19 rfl rfl
                           have q43 := fun (q1 : ¬Scale.Mod G q2) => have q25 := (fun (q23 : Tropic.Cmp q5 q10 q2 q6) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q5 q15 _ _ q6 _ (Tropic.spot_intro q5 q15 0 q6 19 rfl rfl) q2 _
                             (Tropic.spot_intro q5 q15 1 q2 19 rfl rfl) q1 q8 _ (@Tropic.Mag.weak q5 q15 _ q10 q2 _ (Tropic.spot_intro q5 q15 1 q2 19 rfl rfl) q6 _ (Tropic.spot_intro q5 q15 0 q6 19 rfl rfl) q23
                             (@Tropic.Step.cmp_z q5 _ q2 q6 q1) (@Tropic.Mag.twoMark q5 _)) (@Tropic.checked q5 q15 _ 19 rfl rfl)) :); have q26 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q15 0 q6 19 rfl rfl) q25 :);
                             have q27 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) q26 2 :); have q28 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q2 _ q22) _ q27 :); have q35 := (fun
                             (q33 : Tropic.Good q5 true true q2) => have q34 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (HFinset.card s)) q33 :); (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1 q34 :) :); have q37 := (fun
                             (q9 : ¬Tropic.Cmp q5 q10 q2 (hnatCast (hcard I))) => have q29 := (Tropic.Lin.times q5 q15 true q2 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q16 q9) 2 :);
                             have q32 := (Tropic.Lin.plus q5 q15 true q2 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) 2) q29 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) q31 :);
                             (Tropic.Lin.finish q5 q15 true q2 true (Tropic.Pack.spot (Nat.pow 19 1)) (@Tropic.spot_intro q5 _ 1 q2 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3))
                             (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot
                             (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 19 1)))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) 2) (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 19 6))))) (Tropic.Lin.plus _ _ _ _ _ q28 _ q32) 0 (@Tropic.checked q5 q15 _ 19 rfl rfl) q35 :) :); have q38 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37)
                             (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :); have q39 := (Tropic.Mag.weak _ _ _ _ _ _ q16 _ _ (Tropic.spot_intro q5 q15 0 q6 19 rfl rfl) (@Scale.small_mod _ _ qi1) q38 (Tropic.Mag.rootMark q5 (Scale.v G)) :);
                             have q40 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 1 q2 19 rfl rfl) _ _ q16 (Classical.byContradiction q37) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (Tropic.Mag.twoMark q5 (Scale.v G)) :);
                             have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 0 q6 19 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q2 19 rfl rfl) q1 q8 _ (Tropic.Mag.plus _ _ _ _ q39 _ q40) q41 :);
                             (Tropic.Mag.finish _ _ q42 :)
                           exact Classical.byContradiction q43)⟩
  obtain ⟨g,h⟩ := lf.approxRes_on (count s)
  rw [supp_count] at h

  have e := Scale.sum_approx (f := fun j => f (plus j (p j)) - f (p j))
    (g := fun j => g (plus j (p j)) - g (p j)) (by exact fun I_1 => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 - ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ =>
      ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Plot.app (legal_ieval_const g J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type u_1) × ρ.2) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.1.2 → Prop)
      (fun ρ j => j = ρ.1.2 ∨ ρ.2 j) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type u_1) × ρ.2) (fun ρ => ρ.1.2 → Prop) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2) (legal_auto
      (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) J) ‹Plot x›) (Plot.app (lp J) ‹Plot x›))))) (Plot.app (legal_ieval_const g J) (Plot.app (lp J) ‹Plot x›))))
    (fun j => by (set_option backward.isDefEq.respectTransparency false in
                  let q2 := ieval p j
                  let q3 := plus j q2
                  let q4 := ieval g q3
                  let q5 := ieval g q2
                  let q6 := q4 - q5
                  let q7 := Scale.R.val (f q3 - f q2)
                  have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                  let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                  let q10 := Tropic.Step.one q9
                  let q11 := Scale.R.val (f q3)
                  let q12 := q4 - q11
                  have q13 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v G) q10 q12) (@Iff.refl _) (h _ (And.right (hs j)))
                  let q15 := Tropic.Step.two q9
                  let q16 := q6 - q7
                  let q17 := Scale.R.val (f q2)
                  let q18 := q5 - q17
                  let q19 : (Tropic.Basis q9) := { base := 19, env := Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q12) fun h => q10) (Tropic.fork q9 2 (fun h => q16) (Tropic.fork q9 3 (fun h => q6) fun h => q5)))
                                                     (Tropic.fork q9 6 (Tropic.fork q9 5 (fun h => q4) fun h => q11 - q17) (Tropic.fork q9 7 (fun h => q17) (Tropic.fork q9 8 (fun h => q11) fun h => q18))) }
                  have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q19 3 q6 19 rfl rfl) _ _ (Tropic.spot_intro q9 q19 4 q5 19 rfl rfl) _ _ (Tropic.spot_intro q9 q19 5 q4 19 rfl rfl) (Tropic.Op.subRow q9 q4 q5)
                  have q21 := Tropic.spot_intro q9 q19 6 (q11 - q17) 19 rfl rfl
                  have q22 := Tropic.Lin.radd _ _ _ _ q21 _ _ (Tropic.spot_intro q9 q19 7 q17 19 rfl rfl) _ _ (Tropic.spot_intro q9 q19 8 q11 19 rfl rfl) (Tropic.Op.subRow q9 q11 q17)
                  have q23 := Tropic.Lin.rzPlus _ _ _ q20 _ (Tropic.Lin.rzNeg _ _ _ q22)
                  have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q19 9 q18 19 rfl rfl) _ _ (Tropic.spot_intro q9 q19 7 q17 19 rfl rfl) _ _ (Tropic.spot_intro q9 q19 4 q5 19 rfl rfl) (Tropic.Op.subRow q9 q5 q17)
                  have q25 := Tropic.Lin.rzPlus _ _ _ q24 _ (@Tropic.Lin.rzNeg q9 q19 _ (@Tropic.Lin.radd q9 q19 q12 _ (@Tropic.spot_intro q9 q19 0 q12 19 rfl rfl) q11 _ (Tropic.spot_intro q9 q19 8 q11 19 rfl rfl) q4 _
                    (Tropic.spot_intro q9 q19 5 q4 19 rfl rfl) (@Tropic.Op.subRow q9 q4 q11)))
                  have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q19 q16 _ (@Tropic.spot_intro q9 q19 2 q16 19 rfl rfl) _ _ q21 q6 _ (Tropic.spot_intro q9 q19 3 q6 19 rfl rfl) (@Tropic.Op.subRow q9 q6 _)) _ q25
                  have q27 := Tropic.Lin.ofZero _ _ false q16 _ (Tropic.Lin.rzPlus _ _ _ q23 _ q26)
                  have q29 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v G) q10 q18) (@Iff.refl _) (h _ (And.left (hs j)))
                  have q35 := Tropic.checked q9 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                    (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) 19 rfl rfl
                  have q45 := fun (q1 : ¬AlmostEq (Scale.v G) q6 q7) => have q31 := (fun (q30 : ¬Tropic.Cmp q9 (Scale.v G) q10 q16) => q1 (@Iff.mpr _ _ (@Iff.refl _) q30) :); have q32 := (Tropic.Step.cmp_link _ _ _ _
                    (Classical.byContradiction q31) (Tropic.Step.cmp_z _ _ _ _ q13) :); have q33 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q19 1 q10 19 rfl rfl) _ _ (Tropic.spot_intro q9 q19 2 q16 19 rfl rfl)
                    (Classical.byContradiction q31) (Tropic.Step.cmp_z _ _ _ _ q13) (Tropic.Mag.rootMark q9 (Scale.v G)) :); have q37 := (fun (q28 : Tropic.Cmp q9 q15 q16 q18) => have q34 := (Tropic.Mag.weak _ _ _ _ _ _
                    (Tropic.spot_intro q9 q19 2 q16 19 rfl rfl) _ _ (Tropic.spot_intro q9 q19 9 q18 19 rfl rfl) q28 q32 (Tropic.Mag.twoMark q9 (Scale.v G)) :); have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _
                    (Tropic.spot_intro q9 q19 9 q18 19 rfl rfl) _ _ (Tropic.spot_intro q9 q19 1 q10 19 rfl rfl) q29 (Tropic.Step.cmp_link _ _ _ _ q28 q32) _ (Tropic.Mag.plus _ _ _ _ q33 _ q34) q35 :); (Tropic.Mag.finish _ _ q36 :) :);
                    have q38 := (Tropic.Lin.ofSmall q9 q19 false q16 true q18 (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.spot_intro q9 q19 9 q18 19 rfl rfl) q37 :); have q42 := (fun (q14 : ¬Tropic.Cmp q9 q15 q16 q12) =>
                    have q39 := (Tropic.Lin.ofSmall q9 q19 false q16 false q12 (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.spot_intro q9 q19 0 q12 19 rfl rfl) q14 :); have q40 := (Tropic.Lin.plus q9 q19 false q16 (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 19 9))) q38 (Tropic.Pack.spot (Nat.pow 19 0)) q39 :); (Tropic.Lin.finish q9 q19 false q16 false (Tropic.Pack.spot (Nat.pow 19 2)) (@Tropic.spot_intro q9 _ 2 q16 19 rfl rfl) (Tropic.Pack.plus
                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.swap
                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                    (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9))
                    (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 8)))
                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q40) 0
                    (@Tropic.checked q9 q19 _ 19 rfl rfl) q32 :) :); have q43 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q42) q32 :); have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 19 rfl rfl) _ _
                    (@Tropic.spot_intro _ _ 1 _ 19 rfl rfl) q13 q43 _ (@Tropic.Mag.plus q9 q19 _ _ q33 _ (@Tropic.Mag.weak q9 q19 _ q15 q16 _ (Tropic.spot_intro q9 q19 2 q16 19 rfl rfl) q12 _ (Tropic.spot_intro q9 q19 0 q12 19 rfl rfl)
                    (Classical.byContradiction q42) q32 (Tropic.Mag.twoMark q9 (Scale.v G)))) (@Tropic.checked q9 q19 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q44 :)
                  exact Classical.byContradiction q45))
  have z : hsum (fun j => g (plus j (p j)) - g (p j)) = g fullP - g emptyP := by
    (suffices q0 : ∀ {x27 : Type u_1}, ∀ (x28 : x27 → x27 → Prop), (∀ (i : x27), ¬x28 i i) → (∀ (i j k : x27), x28 j i → x28 k j → x28 k i) → (∀ (i j : x27), ¬x28 j i → ¬x28 i j → i = j) → ∀ (x32 : Finite x27), ∀ (x33 : (x27 → Prop) → ℝ), @Eq ℝ
       (@FMeasure.eval x27 (@FMeasure.count x27 (@Finset.univ x27 (@Fintype.ofFinite x27 (HFinset.univ._proof_1 ⟨⟨PUnit.unit, x27⟩, x32⟩)))) (fun j => (x33 fun j_1 => j_1 = j ∨ x28 j j_1) - x33 (x28 j))) ((x33 fun x => True) - x33 fun x =>
       False) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        let q4 := GermKit.U.standard (Type u_1)
        let q11 := Arr I (IPred I)
        let q16 := fixed Prop
        let q22 := Arr I q16
        let q123 := fixed ℝ
        let q129 := Arr (IPred I) q123
        let q130 := count (HFinset.univ I)
        let q131 := opackOn (HFinset.pred (supp q130)) fun j => ieval g (plus j (ieval p j)) - ieval g (ieval p j)
        have q194 := @instSubHy._proof_1 ℝ Real.instSub (ieval g fullP) (ieval g emptyP)
        have q207 := fun (q198 : ShelfModel.Stage) => have q199 := (@Transfer.tr_std q198 (Type (u_1 + 1)) (Type u_1) :); have q206 := (fun (q200 : ShelfModel.Sample → Type u_1) (q201 : Rep q198 I q200) =>
          have q202 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _ q200 (@Transfer.Prog.models_empty q198) q201 :); have q203 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q16 _ (fun i =>
          Prop) q202 (@Transfer.tr_std q198 Type Prop) :); have q204 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q203 :); have q205 := (@Transfer.Prog.fits q198 ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → Prop) (fun ρ x =>
          True) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty I) (IPred I) (fun i => ⟨PUnit.unit, q200 i⟩) q202 q204 :); (Transfer.doneBase q198 _ q205 :) :); (Transfer.dischargeFixed _ _ _ _ _ q199 q206 :)
        have q221 := fun (q212 : ShelfModel.Stage) => have q213 := (@Transfer.tr_std q212 (Type (u_1 + 1)) (Type u_1) :); have q220 := (fun (q214 : ShelfModel.Sample → Type u_1) (q215 : Rep q212 I q214) =>
          have q216 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _ q214 (@Transfer.Prog.models_empty q212) q215 :); have q217 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q16 _ (fun i =>
          Prop) q216 (@Transfer.tr_std q212 Type Prop) :); have q218 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q217 :); have q219 := (@Transfer.Prog.fits q212 ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → Prop) (fun ρ x =>
          False) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty I) (IPred I) (fun i => ⟨PUnit.unit, q214 i⟩) q216 q218 :); (Transfer.doneBase q212 _ q219 :) :); (Transfer.dischargeFixed _ _ _ _ _ q213 q220 :)
        have q240 := fun (q1 : ShelfModel.Stage) => have q238 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q6 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ (IPred I) _ (fun i => q2 i → Prop) q5 (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ q5 (@Transfer.tr_std q1 Type Prop))) :);
          have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :); have q237 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → q2 (q8.run i) → q2 (q8.run i) → Prop) (q10 : Rep q8.stage p q9) => have q29 := (fun
          (q12 : Obj.El I) (q13 : Reidx q8.stage) (q14 : (i : ShelfModel.Sample) → q2 (q8.run (q13.run i))) (q15 : Rep q13.stage q12 q14) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _ (fun i => q2 (q8.run
          (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q8) q13) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ (IPred I) _ (fun i => q2 (q8.run (q13.run i)) → Prop) q17
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ q16 _ _ q17 (@Transfer.tr_std _ Type Prop))) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ p _ (fun i => q9 (q13.run i)) q18
          (@Rep.reidx _ q11 _ p q9 q10 q13) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q12 _ q14 q19 q15 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (IPred I) p q12) _ q20 :);
          have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q16 _ (fun i => Prop) q17 (@Transfer.tr_std q13.stage Type Prop) :); have q24 := (@Transfer.Prog.models_push q13.stage
          ((_ : (_ : PUnit.{1}) × Type u_1) × Type) (fun ρ => ρ.1.2 → ρ.2) q22 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type u_1) q4 Transfer.Prog.empty I) q16) (ieval p q12) (fun i => ⟨⟨PUnit.unit, q2 (q8.run (q13.run i))⟩, Prop⟩) (fun i => q9 (q13.run i) (q14 i)) q23 q21 :); have q25 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.1.2) I _ q12 _ q14 q24 q15 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q16 (ieval p q12) q12) _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Prop) q16 _ (ieval (ieval p q12) q12) _
          (fun i => q9 (q13.run i) (q14 i) (q14 i)) (@Transfer.Prog.models_empty q13.stage) q26 :); have q28 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q27 :); (Transfer.tr_not (q12 ∈ ieval p q12) _ q28 :) :);
          have q30 := (@Transfer.tr_all q8.stage I (fun i => q2 (q8.run i)) (fun i => i ∉ ieval p i) (fun i i_1 => ¬q9 i i_1 i_1) (Rep.reidx q3 q8) q29 :); have q236 := (fun (q31 : Reidx q8.stage) (q32 : ∀ (i : ShelfModel.Sample) (i_1 : q2
          (q8.run (q31.run i))), ¬q9 (q31.run i) i_1 i_1) => have q76 := (fun (q33 : Obj.El I) (q34 : Reidx q31.stage) (q35 : (i : ShelfModel.Sample) → q2 (q8.run (q31.run (q34.run i)))) (q36 : Rep q34.stage q33 q35) => have q74 := (fun
          (q37 : Obj.El I) (q38 : Reidx q34.stage) (q39 : (i : ShelfModel.Sample) → q2 (q8.run (q31.run (q34.run (q38.run i))))) (q40 : Rep q38.stage q37 q39) => have q41 := (Rep.reidx (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q8) q31) q34) q38 :); have q72 := (fun (q42 : Obj.El I) (q43 : Reidx q38.stage) (q44 : (i : ShelfModel.Sample) → q2 (q8.run (q31.run (q34.run (q38.run (q43.run i)))))) (q45 : Rep q43.stage q42 q44) =>
          have q46 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _ (fun i => q2 (q8.run (q31.run (q34.run (q38.run (q43.run i)))))) (@Transfer.Prog.models_empty q43.stage) (@Rep.reidx _ q4 _ I _ q41 q43) :);
          have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q16 _ (fun i => Prop) q46 (@Transfer.tr_std q43.stage Type Prop) :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q47 :);
          have q49 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ (IPred I) _ (fun i => q2 (q8.run (q31.run (q34.run (q38.run (q43.run i))))) → Prop) q46 q48 :); have q50 := (Rep.reidx (@Rep.reidx _ q11 _ p _
          (@Rep.reidx _ q11 _ p _ (@Rep.reidx _ q11 _ p q9 q10 q31) q34) q38) q43 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ p _ (fun i => q9 (q31.run (q34.run (q38.run (q43.run i))))) q49 q50 :);
          have q52 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q37 _ (fun i => q39 (q43.run i)) q51 (@Rep.reidx _ I _ q37 q39 q40 q43) :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I
          (IPred I) p q37) _ q52 :); have q54 := (@Transfer.Prog.models_push q43.stage ((_ : (_ : PUnit.{1}) × Type u_1) × Type) (fun ρ => ρ.1.2 → ρ.2) q22 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type)
          (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty I) q16) (ieval p q37) (fun i => ⟨⟨PUnit.unit, q2 (q8.run (q31.run (q34.run (q38.run (q43.run i)))))⟩, Prop⟩) (fun i => q9 (q31.run
          (q34.run (q38.run (q43.run i)))) (q39 (q43.run i))) q47 q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q33 _ (fun i => q35 (q38.run (q43.run i))) q54 (@Rep.reidx _ I _ q33 _
          (@Rep.reidx _ I _ q33 q35 q36 q38) q43) :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q16 (ieval p q37) q33) _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Prop) q16 _ (ieval
          (ieval p q37) q33) _ (fun i => q9 (q31.run (q34.run (q38.run (q43.run i)))) (q39 (q43.run i)) (q35 (q38.run (q43.run i)))) (@Transfer.Prog.models_empty q43.stage) q56 :); have q58 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.2) _ _ q57 :); let q59 := (ieval p q42 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q42 _ q44 q51 q45 :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (IPred I) p q42) _ q60 :);
          have q62 := (@Transfer.Prog.models_push q43.stage ((_ : (_ : PUnit.{1}) × Type u_1) × Type) (fun ρ => ρ.1.2 → ρ.2) q22 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type) (GermKit.U.standard Type)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty I) q16) q59 (fun i => ⟨⟨PUnit.unit, q2 (q8.run (q31.run (q34.run (q38.run (q43.run i)))))⟩, Prop⟩) (fun i => q9 (q31.run (q34.run (q38.run (q43.run i))))
          (q44 i)) q47 q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q37 _ (fun i => q39 (q43.run i)) q62 (@Rep.reidx _ I _ q37 q39 q40 q43) :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 I q16 q59 q37) _ q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Prop) q16 _ (ieval q59 q37) _ (fun i => q9 (q31.run (q34.run (q38.run (q43.run i)))) (q44 i) (q39 (q43.run i)))
          (@Transfer.Prog.models_empty q43.stage) q64 :); have q66 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q65 :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q16 q59 q33) _
          (@Transfer.Prog.models_push _ _ _ I _ q33 _ _ q62 (@Rep.reidx _ I _ q33 _ (@Rep.reidx _ I _ q33 q35 q36 q38) q43)) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Prop) q16 _ (ieval q59 q33) _ (fun i => q9 (q31.run (q34.run
          (q38.run (q43.run i)))) (q44 i) (q35 (q38.run (q43.run i)))) (@Transfer.Prog.models_empty q43.stage) q67 :); have q69 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q68 :); have q70 := (Transfer.tr_arrow (q37 ∈ q59)
          (q33 ∈ q59) _ _ q66 q69 :); (Transfer.tr_arrow (q33 ∈ ieval p q37) _ _ _ q58 q70 :) :); (Transfer.tr_all _ _ (fun k => q33 ∈ ieval p q37 → q37 ∈ ieval p k → q33 ∈ ieval p k) (fun i k => q9 (q31.run (q34.run (q38.run i))) (q39 i)
          (q35 (q38.run i)) → q9 (q31.run (q34.run (q38.run i))) k (q39 i) → q9 (q31.run (q34.run (q38.run i))) k (q35 (q38.run i))) q41 q72 :) :); (Transfer.tr_all _ _ (fun j =>
          ∀ (k : Obj.El I), q33 ∈ ieval p j → j ∈ ieval p k → q33 ∈ ieval p k) (fun i j => ∀ (k : q2 (q8.run (q31.run (q34.run i)))), q9 (q31.run (q34.run i)) j (q35 i) → q9 (q31.run (q34.run i)) k j → q9 (q31.run (q34.run i)) k (q35 i))
          (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q31) q34) q74 :) :); have q77 := (Transfer.tr_all _ _ (fun i => ∀ (j k : Obj.El I), i ∈ ieval p j → j ∈ ieval p k → i ∈ ieval p k) (fun i i_1 => ∀ (j k : q2 (q8.run (q31.run i))), q9
          (q31.run i) j i_1 → q9 (q31.run i) k j → q9 (q31.run i) k i_1) (Rep.reidx (Rep.reidx q3 q8) q31) q76 :); have q235 := (fun (q78 : Reidx q31.stage) (q79 : ∀ (i : ShelfModel.Sample) (i_1 j k : q2 (q8.run (q31.run (q78.run i)))), q9
          (q31.run (q78.run i)) j i_1 → q9 (q31.run (q78.run i)) k j → q9 (q31.run (q78.run i)) k i_1) => have q112 := (fun (q80 : Obj.El I) (q81 : Reidx q78.stage) (q82 : (i : ShelfModel.Sample) → q2 (q8.run (q31.run (q78.run
          (q81.run i))))) (q83 : Rep q81.stage q80 q82) => have q84 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q31) q78) q81 :); have q110 := (fun (q85 : Obj.El I) (q86 : Reidx q81.stage) (q87 : (i : ShelfModel.Sample) → q2
          (q8.run (q31.run (q78.run (q81.run (q86.run i)))))) (q88 : Rep q86.stage q85 q87) => have q89 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _ (fun i => q2 (q8.run (q31.run (q78.run (q81.run (q86.run i))))))
          (@Transfer.Prog.models_empty q86.stage) (@Rep.reidx _ q4 _ I _ q84 q86) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q16 _ (fun i => Prop) q89 (@Transfer.tr_std q86.stage Type Prop) :);
          have q91 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q90 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ (IPred I) _ (fun i => q2 (q8.run (q31.run (q78.run (q81.run
          (q86.run i))))) → Prop) q89 q91 :); have q93 := (Rep.reidx (@Rep.reidx _ q11 _ p _ (@Rep.reidx _ q11 _ p _ (@Rep.reidx _ q11 _ p q9 q10 q31) q78) q81) q86 :); have q94 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.2 → ρ.2) q11 _ p _ (fun i => q9 (q31.run (q78.run (q81.run (q86.run i))))) q92 q93 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q85 _ q87 q94 q88 :); have q96 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 I (IPred I) p q85) _ q95 :); have q97 := (@Transfer.Prog.models_push q86.stage ((_ : (_ : PUnit.{1}) × Type u_1) × Type) (fun ρ => ρ.1.2 → ρ.2) q22 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type)
          (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty I) q16) (ieval p q85) (fun i => ⟨⟨PUnit.unit, q2 (q8.run (q31.run (q78.run (q81.run (q86.run i)))))⟩, Prop⟩) (fun i => q9 (q31.run
          (q78.run (q81.run (q86.run i)))) (q87 i)) q90 q96 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q80 _ (fun i => q82 (q86.run i)) q97 (@Rep.reidx _ I _ q80 q82 q83 q86) :);
          have q99 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q16 (ieval p q85) q80) _ q98 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Prop) q16 _ (ieval (ieval p q85) q80) _ (fun i => q9 (q31.run (q78.run (q81.run
          (q86.run i)))) (q87 i) (q82 (q86.run i))) (@Transfer.Prog.models_empty q86.stage) q99 :); have q101 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q100 :); have q102 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I
          (IPred I) p q80) _ (@Transfer.Prog.models_push _ _ _ I _ q80 _ _ q94 (@Rep.reidx _ I _ q80 q82 q83 q86)) :); have q103 := (@Transfer.Prog.models_push q86.stage ((_ : (_ : PUnit.{1}) × Type u_1) × Type) (fun ρ => ρ.1.2 → ρ.2) q22
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty I) q16) (ieval p q80) (fun i => ⟨⟨PUnit.unit, q2 (q8.run (q31.run
          (q78.run (q81.run (q86.run i)))))⟩, Prop⟩) (fun i => q9 (q31.run (q78.run (q81.run (q86.run i)))) (q82 (q86.run i))) q90 q102 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q85 _ q87 q103 q88 :);
          have q105 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q16 (ieval p q80) q85) _ q104 :); have q106 := (Transfer.Prog.models_push _ (fun ρ => Prop) q16 _ (ieval (ieval p q80) q85) _ (fun i => q9 (q31.run (q78.run
          (q81.run (q86.run i)))) (q82 (q86.run i)) (q87 i)) (@Transfer.Prog.models_empty q86.stage) q105 :); have q107 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q106 :); have q108 := (Transfer.tr_arrow _ _ _ _ (Transfer.tr_not
          (q85 ∈ ieval p q80) _ q107) (@Transfer.tr_eq _ I _ q80 q85 _ q87 (@Rep.reidx _ I _ q80 q82 q83 q86) q88) :); (Transfer.tr_arrow _ _ _ _ (Transfer.tr_not (q80 ∈ ieval p q85) _ q101) q108 :) :); (Transfer.tr_all _ _ (fun j =>
          q80 ∉ ieval p j → j ∉ ieval p q80 → q80 = j) (fun i j => ¬q9 (q31.run (q78.run (q81.run i))) j (q82 i) → ¬q9 (q31.run (q78.run (q81.run i))) (q82 i) j → q82 i = j) q84 q110 :) :); have q113 := (Transfer.tr_all _ _ (fun i =>
          ∀ (j : Obj.El I), i ∉ ieval p j → j ∉ ieval p i → i = j) (fun i i_1 => ∀ (j : q2 (q8.run (q31.run (q78.run i)))), ¬q9 (q31.run (q78.run i)) j i_1 → ¬q9 (q31.run (q78.run i)) i_1 j → i_1 = j) (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q8) q31) q78) q112 :); have q234 := (fun (q114 : Reidx q78.stage) (q115 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q8.run (q31.run (q78.run (q114.run i))))), ¬q9 (q31.run (q78.run (q114.run i))) j i_1 → ¬q9 (q31.run
          (q78.run (q114.run i))) i_1 j → i_1 = j) => have q116 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ I _ _ (@Transfer.Prog.models_empty _)
          (@Rep.reidx _ q4 _ I _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q31) q78) q114))) :); have q233 := (fun (q117 : Reidx q114.stage) (q118 : ∀ (i : ShelfModel.Sample), Finite (q2 (q8.run (q31.run (q78.run (q114.run
          (q117.run i))))))) => have q119 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _ (fun i => q2 (q8.run (q31.run (q78.run (q114.run (q117.run i)))))) (@Transfer.Prog.models_empty q117.stage) (@Rep.reidx _ q4 _ I _
          (@Rep.reidx _ q4 _ I _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q31) q78) q114) q117) :); have q120 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q16 _ (fun i => Prop) q119
          (@Transfer.tr_std q117.stage Type Prop) :); have q121 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q120 :); have q122 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ (IPred I) _ (fun i => q2 (q8.run
          (q31.run (q78.run (q114.run (q117.run i))))) → Prop) (@Transfer.Prog.models_empty q117.stage) q121 :); have q124 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q123 _ (fun i => ℝ) q122
          (@Transfer.tr_std q117.stage Type ℝ) :); have q125 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q124 :); have q177 := (Rep.reidx (@Rep.reidx _ q11 _ p _ (@Rep.reidx _ q11 _ p _
          (@Rep.reidx _ q11 _ p q9 q10 q31) q78) q114) q117 :); have q232 := (fun (q126 : Reidx q117.stage) (q127 : (i : ShelfModel.Sample) → (q2 (q8.run (q31.run (q78.run (q114.run (q117.run (q126.run i)))))) → Prop) → ℝ)
          (q128 : Rep q126.stage g q127) => have q132 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _ (fun i => q2 (q8.run (q31.run (q78.run (q114.run (q117.run (q126.run i))))))) (@Transfer.Prog.models_empty q126.stage)
          (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q31) q78) q114) q117) q126) :); have q134 := (fun (q133 : ShelfModel.Sample) => q118 (q126.run q133) :);
          have q135 := (@Transfer.Prog.models_assumeProof q126.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finite ρ.2) _ (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty I) qi1 (fun i => ⟨PUnit.unit, q2 (q8.run
          (q31.run (q78.run (q114.run (q117.run (q126.run i))))))⟩) q134 q132 :); have q136 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ qi1) _ q135 :); have q137 := (@Transfer.Prog.models_push q126.stage
          ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty I) (HFinset.univ I) (fun i => ⟨PUnit.unit, q2 (q8.run (q31.run (q78.run (q114.run (q117.run
          (q126.run i))))))⟩) (fun (i : ShelfModel.Sample) => @Finset.univ (q2 (q8.run (q31.run (q78.run (q114.run (q117.run (q126.run i))))))) (Fintype.ofFinite (q2 (q8.run (q31.run (q78.run (q114.run (q117.run
          (q126.run i))))))))) q132 q136 :); have q138 := (Transfer.Prog.rep_read _ _ _ _ _ (@count._proof_1 I (HFinset.univ I)) _ q137 :); have q139 := (@Transfer.Prog.models_push q126.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ =>
          FMeasure ρ.2) (HMeasure I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty I) q130 (fun i => ⟨PUnit.unit, q2 (q8.run (q31.run (q78.run (q114.run (q117.run (q126.run i))))))⟩) (fun
          (i : ShelfModel.Sample) => @FMeasure.count (q2 (q8.run (q31.run (q78.run (q114.run (q117.run (q126.run i))))))) (@Finset.univ (q2 (q8.run (q31.run (q78.run (q114.run (q117.run (q126.run i))))))) (Fintype.ofFinite (q2 (q8.run
          (q31.run (q78.run (q114.run (q117.run (q126.run i)))))))))) q132 q138 :); have q190 := (fun (q140 : Obj.El I) (q141 : Reidx q126.stage) (q142 : (i : ShelfModel.Sample) → q2 (q8.run (q31.run (q78.run (q114.run (q117.run (q126.run
          (q141.run i)))))))) (q143 : Rep q141.stage q140 q142) => let q144 := (ieval p q140 :); let q145 := (plus q140 q144 :); have q146 := (@instSubHy._proof_1 ℝ Real.instSub (ieval g q145) (ieval g q144) :); have q147 := (Rep.reidx
          (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q31) q78) q114) q117) q126) q141 :); have q148 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _ (fun i => q2
          (q8.run (q31.run (q78.run (q114.run (q117.run (q126.run (q141.run i)))))))) (@Transfer.Prog.models_empty q141.stage) q147 :); have q149 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q16 _ (fun i =>
          Prop) q148 (@Transfer.tr_std q141.stage Type Prop) :); have q150 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q149 :); have q151 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ (IPred I) _ (fun i => q2
          (q8.run (q31.run (q78.run (q114.run (q117.run (q126.run (q141.run i))))))) → Prop) (@Transfer.Prog.models_empty q141.stage) q150 :); have q152 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q123 _
          (fun i => ℝ) q151 (@Transfer.tr_std q141.stage Type ℝ) :); have q153 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q129 _ g _ (fun i => q127 (q141.run i)) q152 (@Rep.reidx _ q129 _ g q127 q128 q141) :); have q176 := (fun
          (q154 : ShelfModel.Stage) => have q155 := (@Transfer.tr_std q154 (Type (u_1 + 1)) (Type u_1) :); have q175 := (fun (q156 : ShelfModel.Sample → Type u_1) (q157 : Rep q154 I q156) => have q174 := (fun (q158 : Reidx q154)
          (q159 : (i : ShelfModel.Sample) → q156 (q158.run i)) (q160 : Rep q158.stage q140 q159) => have q161 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _ (fun i => q156 (q158.run i)) (@Transfer.Prog.models_empty q158.stage)
          (Rep.reidx q157 q158) :); have q162 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q16 _ (fun i => Prop) q161 (@Transfer.tr_std q158.stage Type Prop) :); have q163 := (Transfer.Prog.rep_readType _
          (fun ρ => ρ.1.2 → ρ.2) _ _ q162 :); have q173 := (fun (q164 : Reidx q158.stage) (q165 : (i : ShelfModel.Sample) → q156 (q158.run (q164.run i)) → Prop) (q166 : Rep q164.stage q144 q165) => have q167 := (Transfer.Prog.models_push _
          (fun ρ => Type u_1) q4 _ I _ (fun i => q156 (q158.run (q164.run i))) (@Transfer.Prog.models_empty q164.stage) (Rep.reidx (Rep.reidx q157 q158) q164) :); have q168 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) I _ q140 _ (fun i =>
          q159 (q164.run i)) q167 (Rep.reidx q160 q164) :); have q169 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) (IPred I) _ q144 _ q165 q168 q166 :); have q170 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ q16 _ (fun i => Prop) q167 (@Transfer.tr_std q164.stage Type Prop) :); have q171 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q170 :); have q172 := (@Transfer.Prog.fits q164.stage
          ((ρ : (ρ : (_ : PUnit.{1}) × Type u_1) × ρ.2) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.1.2 → Prop) (fun ρ j => j = ρ.1.2 ∨ ρ.2 j) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type u_1) × ρ.2) (fun ρ => ρ.1.2 → Prop) (IPred I)
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2) I (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty I) q140) q144) (IPred I) (fun i => ⟨⟨⟨PUnit.unit, q156 (q158.run (q164.run i))⟩, q159
          (q164.run i)⟩, q165 i⟩) q169 q171 :); (Transfer.doneBase q164.stage _ q172 :) :); (Transfer.discharge _ _ (IPred I) _ _ q163 q173 :) :); (Transfer.discharge _ _ _ _ _ q157 q174 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ q155 q175 :) :); have q178 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ (IPred I) _ (fun i => q2 (q8.run (q31.run (q78.run (q114.run (q117.run (q126.run
          (q141.run i))))))) → Prop) q148 q150 :); have q179 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ p _ (fun i => q9 (q31.run (q78.run (q114.run (q117.run (q126.run (q141.run i))))))) q178 (Rep.reidx
          (Rep.reidx q177 q126) q141) :); have q180 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q140 _ q142 q179 q143 :); have q181 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (IPred I) p q140) _ q180 :);
          have q182 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) I _ q140 _ q142 q148 q143 :); have q183 := (@Transfer.Prog.models_push q141.stage ((ρ : (_ : PUnit.{1}) × Type u_1) × ρ.2) (fun ρ => ρ.1.2 → Prop) (IPred I)
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2) I (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty I) q140) q144 (fun i => ⟨⟨PUnit.unit, q2 (q8.run (q31.run (q78.run (q114.run (q117.run
          (q126.run (q141.run i)))))))⟩, q142 i⟩) (fun i => q9 (q31.run (q78.run (q114.run (q117.run (q126.run (q141.run i)))))) (q142 i)) q182 q181 :); have q184 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q176) _ q183 :);
          have q185 := (@Transfer.Prog.models_push q141.stage ((ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) (IPred I) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u_1) × Type) (fun ρ =>
          ρ.1.2 → ρ.2) q129 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty (IPred I)) q123) g) q145 (fun i =>
          ⟨⟨⟨PUnit.unit, q2 (q8.run (q31.run (q78.run (q114.run (q117.run (q126.run (q141.run i))))))) → Prop⟩, ℝ⟩, q127 (q141.run i)⟩) (fun i j => j = q142 i ∨ q9 (q31.run (q78.run (q114.run (q117.run (q126.run (q141.run i))))))
          (q142 i) j) q153 q184 :); have q186 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (IPred I) q123 g q145) _ q185 :); have q187 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q123 _ (ieval g q145) _ (fun i => q127 (q141.run i)
          fun j => j = q142 i ∨ q9 (q31.run (q78.run (q114.run (q117.run (q126.run (q141.run i)))))) (q142 i) j) (@Transfer.Prog.models_empty q141.stage) q186 :); have q188 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1
          (IPred I) q123 g q144) _ (@Transfer.Prog.models_push _ _ _ _ _ q144 _ _ q153 q181) :); have q189 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q123 _ (ieval g q144) _ (fun i => q127 (q141.run i) (q9 (q31.run (q78.run (q114.run
          (q117.run (q126.run (q141.run i)))))) (q142 i))) q187 q188 :); (Transfer.Prog.rep_read _ _ _ _ _ q146 _ q189 :) :); have q191 := (opackOn_rep _ _ (fun j => ieval g (plus j (ieval p j)) - ieval g (ieval p j)) _ _ (fun i j =>
          (q127 i fun j_1 => j_1 = j ∨ q9 (q31.run (q78.run (q114.run (q117.run (q126.run i))))) j j_1) - q127 i (q9 (q31.run (q78.run (q114.run (q117.run (q126.run i))))) j)) (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _
          (@Rep.reidx _ q4 _ I _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q31) q78) q114) q117) q126) (@Transfer.tr_std q126.stage Type ℝ) q190 (HFinset.pred (supp q130)) :); have q192 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ)
          (Arr I q123) _ q131 _ (fun i j => (q127 i fun j_1 => j_1 = j ∨ q9 (q31.run (q78.run (q114.run (q117.run (q126.run i))))) j j_1) - q127 i (q9 (q31.run (q78.run (q114.run (q117.run (q126.run i))))) j)) q139 q191 :);
          have q193 := (Transfer.Prog.rep_read _ _ _ _ _ (@eval._proof_1 I q130 q131) _ q192 :); have q195 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ (IPred I) _ (fun i => q2 (q8.run (q31.run (q78.run (q114.run (q117.run
          (q126.run i)))))) → Prop) (@Transfer.Prog.models_empty q126.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ q16 _ _ q132 (@Transfer.tr_std _ Type Prop))) :);
          have q196 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q123 _ (fun i => ℝ) q195 (@Transfer.tr_std q126.stage Type ℝ) :); have q197 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.2 → ρ.2) q129 _ g _ q127 q196 q128 :); have q208 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q207) _ q132 :); have q209 := (@Transfer.Prog.models_push q126.stage
          ((ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) (IPred I) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u_1) × Type) (fun ρ => ρ.1.2 → ρ.2) q129 (Transfer.Prog.push
          ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty (IPred I)) q123) g) fullP (fun i => ⟨⟨⟨PUnit.unit, q2 (q8.run (q31.run (q78.run
          (q114.run (q117.run (q126.run i)))))) → Prop⟩, ℝ⟩, q127 i⟩) (fun i x => True) q197 q208 :); have q210 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (IPred I) q123 g fullP) _ q209 :);
          have q211 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q123 _ (ieval g fullP) _ (fun i => q127 i fun x => True) (@Transfer.Prog.models_empty q126.stage) q210 :); have q222 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q221) _ q132 :); have q223 := (@Transfer.Prog.models_push q126.stage ((ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) (IPred I) (Transfer.Prog.push
          ((_ : (_ : PUnit.{1}) × Type u_1) × Type) (fun ρ => ρ.1.2 → ρ.2) q129 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type u_1) q4 Transfer.Prog.empty (IPred I)) q123) g) emptyP (fun i => ⟨⟨⟨PUnit.unit, q2 (q8.run (q31.run (q78.run (q114.run (q117.run (q126.run i)))))) → Prop⟩, ℝ⟩, q127 i⟩) (fun i x => False) q197 q222 :);
          have q224 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (IPred I) q123 g emptyP) _ q223 :); have q225 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q123 _ (ieval g emptyP) _ (fun i => q127 i fun x => False) q211 q224 :);
          have q226 := (Transfer.tr_eq _ _ (hsum fun j => ieval g (plus j (ieval p j)) - ieval g (ieval p j)) _ _ _ q193 (Transfer.Prog.rep_read _ _ _ _ _ q194 _ q225) :); have q230 := (fun (q227 : ShelfModel.Sample) => have q228 := (q32
          (q78.run (q114.run (q117.run (q126.run q227)))) :); (q0 _ q228 (q79 (q114.run (q117.run (q126.run q227)))) (q115 (q117.run (q126.run q227))) (q118 (q126.run q227)) (q127 q227) :) :); (Transfer.doneBase q126.stage _
          (Transfer.finish _ _ q226 q230) :) :); (Transfer.discharge _ _ q129 _ _ q125 q232 :) :); (Transfer.dischargeProof _ _ _ qi1 _ q116 q233 :) :); (Transfer.dischargeProof _ _ _ tot _ q113 q234 :) :);
          (Transfer.dischargeProof _ _ _ tr _ q77 q235 :) :); (Transfer.dischargeProof _ _ _ ir _ q30 q236 :) :); (Transfer.discharge _ _ q11 _ _ q7 q237 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q238 :)
        exact Transfer.doneClose _ _ q240); rename_i qc1 qc0; clear I qc1 f lf qc0 p ir tr tot lp s hf he hs k this g h e; intro I p ir tr tot this g)
    rw [FMeasure.eval_count]
    classical
    let r (i j : I) := p j i
    have : IsStrictTotalOrder I r := { irrefl := ir, trans := tr, trichotomous := tot }
    let := linearOrderOfSTO r
    let := Fintype.ofFinite I
    simpa only [Finset.mem_univ] using! sum_chain₀ g Finset.univ (by simp)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := Scale.sum fun j => f (plus j (ieval p j)) - f (ieval p j)
   let q3 := f fullP - f emptyP
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Step.one q5
   let q7 := ieval g emptyP
   let q8 := q7 - Scale.R.val (f emptyP)
   have q9 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q8) (@Iff.refl _) (h _ he)
   let q11 := Tropic.Step.two q5
   let q12 := Scale.R.val q2
   let q13 := Scale.R.val (f fullP) - Scale.R.val (f emptyP)
   let q14 := Tropic.Op.sub q5 q12 q13
   let q15 := hsum fun j => ieval g (plus j (ieval p j)) - ieval g (ieval p j)
   let q16 := q15 - q12
   let q17 := ieval g fullP
   let q18 := Tropic.Op.sub q5 q15 (q17 - q7)
   let q19 := q17 - Scale.R.val (f fullP)
   let q20 : (Tropic.Basis q5) := { base := 27, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q8) (Tropic.fork q5 1 (fun h => q6) fun h => q14)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q13) fun h => Scale.R.val
                                      (f emptyP)) (Tropic.fork q5 5 (fun h => Scale.R.val (f fullP)) fun h => q12))) (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h => q16) (Tropic.fork q5 8 (fun h => q15) fun h => q17 - q7)) (Tropic.fork q5 11
     (Tropic.fork q5 10 (fun h => q7) fun h => q17) (Tropic.fork q5 12 (fun h => q18) fun h => q19))) }
   have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q20 2 q14 27 rfl rfl) _ _ (Tropic.spot_intro q5 q20 3 q13 27 rfl rfl) _ _ (Tropic.spot_intro q5 q20 6 q12 27 rfl rfl) (Tropic.Op.subRow q5 q12 q13)
   have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q20 7 q16 27 rfl rfl) _ _ (Tropic.spot_intro q5 q20 6 q12 27 rfl rfl) _ _ (Tropic.spot_intro q5 q20 8 q15 27 rfl rfl) (Tropic.Op.subRow q5 q15 q12)
   have q23 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q21) _ (Tropic.Lin.rzNeg _ _ _ q22)
   have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 _ q13 _ (@Tropic.spot_intro q5 _ 3 q13 27 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 4 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 5 _ 27 rfl rfl) (@Tropic.Op.subRow q5 _ _)) _ q23
   have q25 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q20 9 (q17 - q7) 27 rfl rfl) _ _ (Tropic.spot_intro q5 q20 10 q7 27 rfl rfl) _ _ (Tropic.spot_intro q5 q20 11 q17 27 rfl rfl) (Tropic.Op.subRow q5 q17 q7)
   have q26 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q20 12 q18 27 rfl rfl) _ _ (Tropic.spot_intro q5 q20 9 (q17 - q7) 27 rfl rfl) _ _ (Tropic.spot_intro q5 q20 8 q15 27 rfl rfl) (@Tropic.Op.subRow q5 q15 _)
   have q27 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q25) _ q26
   have q28 := Tropic.spot_intro q5 q20 5 (Scale.R.val (f fullP)) 27 rfl rfl
   have q29 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q20 13 q19 27 rfl rfl) _ _ q28 _ _ (Tropic.spot_intro q5 q20 11 q17 27 rfl rfl) (Tropic.Op.subRow q5 q17 (Scale.R.val (f fullP)))
   have q30 := Tropic.Lin.rzPlus _ _ _ q29 _ (@Tropic.Lin.rzNeg q5 q20 _ (@Tropic.Lin.radd q5 q20 q8 _ (@Tropic.spot_intro q5 q20 0 q8 27 rfl rfl) _ _ (@Tropic.spot_intro q5 q20 4 _ 27 rfl rfl) q7 _
     (Tropic.spot_intro q5 q20 10 q7 27 rfl rfl) (@Tropic.Op.subRow q5 q7 _)))
   have q31 := Tropic.Lin.rzPlus _ _ _ q24 _ (Tropic.Lin.rzPlus _ _ _ q27 _ q30)
   have q44 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q16) (@Iff.refl _) e
   have q45 := Tropic.checked q5 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))))) 27 rfl rfl
   have q50 := @Iff.mp _ (Tropic.Good q5 false false q18) (@Tropic.Op.eqSub q5 q15 _) z
   have q51 := Tropic.Lin.ofGood _ _ false q14 true _ _ (Tropic.spot_intro q5 q20 12 q18 27 rfl rfl) q50
   have q53 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q19) (@Iff.refl _) (h _ hf)
   have q64 := fun (q1 : ¬q2 = q3) => have q35 := (fun (q33 : Tropic.Good q5 false false q14) => q1 (@Iff.mpr _ _ (@RTrop.eq G q2 q3) (@Iff.mpr _ _ (@Tropic.Op.eqSub q5 q12 q13) q33)) :); have q38 := (fun (q37 : q12 = Scale.R.val q3) => q1
     (@Iff.mpr _ _ (@RTrop.eq G q2 q3) q37) :); have q39 := (Tropic.Op.impApp _ _ (@Scale.R.gap G q2 q3) (Iff.mpr (@Iff.refl _) q38) :); have q41 := (fun (q36 : ¬Tropic.Cmp q5 (Scale.v G) q6 q14) => @Iff.mp _ (¬¬Grow (Scale.v G) 1
     (q12 - Scale.R.val q3)) (@Iff.refl _) q39 (@Iff.mpr _ _ (@Iff.refl _) q36) :); have q42 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q20 1 q6 27 rfl rfl) _ _ (Tropic.spot_intro q5 q20 2 q14 27 rfl rfl)
     (Classical.byContradiction q41) (Tropic.Step.cmp_z _ _ _ _ q9) (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q47 := (fun (q32 : Tropic.Cmp q5 q11 q14 q16) => have q43 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q20 2 q14 27 rfl rfl) _ _ (Tropic.spot_intro q5 q20 7 q16 27 rfl rfl) q32 q35 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q20 7 q16 27 rfl rfl) _ _
     (Tropic.spot_intro q5 q20 1 q6 27 rfl rfl) q44 (Tropic.Step.cmp_link _ _ _ _ q32 q35) _ (Tropic.Mag.plus _ _ _ _ q42 _ q43) q45 :); (Tropic.Mag.finish _ _ q46 :) :); have q48 := (Tropic.Lin.ofSmall q5 q20 false q14 false q16
     (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.spot_intro q5 q20 7 q16 27 rfl rfl) q47 :); have q49 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q14 _ q31) (Tropic.Pack.spot (Nat.pow 27 7)) q48 :); have q55 := (fun
     (q52 : Tropic.Cmp q5 q11 q14 q19) => have q54 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q20 13 q19 27 rfl rfl) _ _ (Tropic.spot_intro q5 q20 1 q6 27 rfl rfl) q53 (Tropic.Step.cmp_link _ _ _ _ q52 q35) _
     (@Tropic.Mag.plus q5 q20 _ _ q42 _ (@Tropic.Mag.weak q5 q20 _ q11 q14 _ (Tropic.spot_intro q5 q20 2 q14 27 rfl rfl) q19 _ (Tropic.spot_intro q5 q20 13 q19 27 rfl rfl) q52 q35 (Tropic.Mag.twoMark q5 (Scale.v G))))
     (@Tropic.checked q5 q20 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q54 :) :); have q56 := (Tropic.Lin.ofSmall q5 q20 false q14 true q19 (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.spot_intro q5 q20 13 q19 27 rfl rfl) q55 :);
     have q61 := (fun (q10 : ¬Tropic.Cmp q5 q11 q14 q8) => have q57 := (Tropic.Lin.ofSmall q5 q20 false q14 false q8 (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.spot_intro q5 q20 0 q8 27 rfl rfl) q10 :);
     have q58 := (Tropic.Lin.plus q5 q20 false q14 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13))) q56 (Tropic.Pack.spot (Nat.pow 27 0)) q57 :); have q59 := (Tropic.Lin.plus q5 q20 false q14 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 12))) q51 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13))) (Tropic.Pack.spot (Nat.pow 27 0))) q58 :); (Tropic.Lin.finish q5 q20 false q14 true (Tropic.Pack.spot (Nat.pow 27 2))
     (@Tropic.spot_intro q5 _ 2 q14 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 4)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot (Nat.pow 27 5)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 10)))))))) (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13))) (Tropic.Pack.spot
     (Nat.pow 27 0))))) (Tropic.Lin.plus _ _ _ _ _ q49 _ q59) 0 (@Tropic.checked q5 q20 _ 27 rfl rfl) q35 :) :); have q62 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q61) q35 :); have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro _ _ 0 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 27 rfl rfl) q9 q62 _ (@Tropic.Mag.plus q5 q20 _ _ q42 _ (@Tropic.Mag.weak q5 q20 _ q11 q14 _ (Tropic.spot_intro q5 q20 2 q14 27 rfl rfl) q8 _
     (Tropic.spot_intro q5 q20 0 q8 27 rfl rfl) (Classical.byContradiction q61) q35 (Tropic.Mag.twoMark q5 (Scale.v G)))) (@Tropic.checked q5 q20 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q63 :)
   exact Classical.byContradiction q64)


theorem Scale.sum_nonpos_thru {G g : Scale} (hg : g ≤ G) [g.Small I] [G.Small I]
    (f : I → G.R) (lf : Legal f) (h : ∀ i, f i ≤ₐ[g.v] 0) :
    Scale.sum f ≤ₐ[g.v] 0 := by
  have := G.small_hFinite I
  obtain ⟨a,ha⟩ := lf.approxRes
  have z := Scale.sum_approx (by exact fun I_1 => legal_ieval_const a I_1) ha
  have e : hsum a ≤ₐ[g.v] hsum (fun _ : I => 0) :=
    heval_ale _ (g.mod_mass _) (by exact fun I_1 => legal_ieval_const a I_1) (by exact fun I_1 => plot_fun fun J r x a => legal_auto 0 J) (
                                                      fun i _ => by (set_option backward.isDefEq.respectTransparency false in
                                                                     rename_i qi1 _
                                                                     have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                     let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                     let q4 := Tropic.Step.one q3
                                                                     have q5 := @Iff.mp _ (¬Tropic.Cmp q3 (v g) q4 (max (R.val (f i) - 0) 0)) (@Iff.refl _) (h i)
                                                                     let q7 := ieval a i - 0
                                                                     let q8 := max q7 0
                                                                     let q9 := Tropic.Step.zero q3
                                                                     let q10 := Tropic.Op.sub q3 q8 q9
                                                                     let q11 := Tropic.Step.cost q3 (v g)
                                                                     have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                     let q13 : (Tropic.Basis q3) := { base := 25, env := Tropic.fork q3 7 (Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => max (R.val (f i) - 0) 0) fun h => q4)
                                                                                                        (Tropic.fork q3 2 (fun h => q8) fun h => q10)) (Tropic.fork q3 5 (Tropic.fork q3 4 (fun h => q7) fun h => q9) (Tropic.fork q3 6
                                                                                                        (fun h => ieval a i) fun h => Tropic.Op.sub q3 q8 q7))) (Tropic.fork q3 11 (Tropic.fork q3 9 (Tropic.fork q3 8 (fun h =>
                                                                       ieval a i - R.val (f i)) fun h => R.val (f i)) (Tropic.fork q3 10 (fun h => R.val (f i) - 0) fun h => Tropic.Op.sub q3 (max (R.val (f i) - 0) 0) (R.val (f i) - 0)))
                                                                       (Tropic.fork q3 13 (Tropic.fork q3 12 (fun h => q11) fun h => v g) (Tropic.fork q3 14 (fun h => 2) fun h => Tropic.Op.sub q3 2 (v g)))) }
                                                                     have q14 := Tropic.spot_intro q3 q13 7 (Tropic.Op.sub q3 q8 q7) 25 rfl rfl
                                                                     have q15 := Tropic.Lin.radd _ _ _ _ q14 _ _ (Tropic.spot_intro q3 q13 4 q7 25 rfl rfl) _ _ (Tropic.spot_intro q3 q13 2 q8 25 rfl rfl) (Tropic.Op.subRow q3 q8 q7)
                                                                     have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q13 3 q10 25 rfl rfl) _ _ (Tropic.spot_intro q3 q13 5 q9 25 rfl rfl) _ _
                                                                       (Tropic.spot_intro q3 q13 2 q8 25 rfl rfl) (Tropic.Op.subRow q3 q8 q9)
                                                                     have q17 := Tropic.Lin.rzPlus _ _ _ q15 _ (Tropic.Lin.rzNeg _ _ _ q16)
                                                                     have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 _ _ (@Tropic.Lin.radd q3 _ q7 _ (@Tropic.spot_intro q3 _ 4 q7 25 rfl rfl) q9 _
                                                                       (@Tropic.spot_intro q3 _ 5 q9 25 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 6 _ 25 rfl rfl) (@Tropic.Op.subRow q3 _ q9))) _ q17
                                                                     have q19 := Tropic.spot_intro q3 q13 8 (ieval a i - R.val (f i)) 25 rfl rfl
                                                                     have q20 := Tropic.spot_intro q3 q13 9 (R.val (f i)) 25 rfl rfl
                                                                     have q21 := Tropic.spot_intro q3 q13 6 (ieval a i) 25 rfl rfl
                                                                     have q22 := Tropic.Lin.radd _ _ _ _ q19 _ _ q20 _ _ q21 (Tropic.Op.subRow q3 (ieval a i) (R.val (f i)))
                                                                     have q23 := Tropic.spot_intro q3 q13 10 (R.val (f i) - 0) 25 rfl rfl
                                                                     have q24 := Tropic.Lin.radd _ _ _ _ q23 _ _ (Tropic.spot_intro q3 q13 5 q9 25 rfl rfl) _ _ q20 (Tropic.Op.subRow q3 (R.val (f i)) q9)
                                                                     have q25 := Tropic.Lin.rzPlus _ _ _ q24 _ (@Tropic.Lin.rzNeg q3 q13 _ (@Tropic.Lin.radd q3 q13 _ _ (@Tropic.spot_intro q3 q13 11 _ 25 rfl rfl) _ _ q23 _ _
                                                                       (@Tropic.spot_intro q3 q13 0 _ 25 rfl rfl) (@Tropic.Op.subRow q3 _ _)))
                                                                     have q26 := Tropic.Lin.rzPlus _ _ _ q18 _ (Tropic.Lin.rzPlus _ _ _ q22 _ q25)
                                                                     have q27 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q9)
                                                                     have q28 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q3 q13 5 q9 25 rfl rfl) q27
                                                                     let q31 := Tropic.Step.two q3
                                                                     have q34 := @Iff.mp _ (¬Tropic.Cmp q3 (v G) q4 (hsum (ieval a) - R.val (sum f))) (@Iff.refl _) z
                                                                     have q36 := Tropic.Lin.ofGood _ _ false q8 false _ _ (Tropic.spot_intro q3 q13 5 q9 25 rfl rfl) rfl
                                                                     have q40 := Tropic.checked q3 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3))
                                                                       (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot
                                                                       (Nat.pow 25 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 2)) 1))) 25 rfl rfl
                                                                     have q49 := @Iff.mp _ (¬Tropic.Cmp q3 (v G) q4 (ieval a i - R.val (f i))) (@Iff.refl _) (ha i)
                                                                     have q52 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q3 q13 1 q4 25 rfl rfl)
                                                                     have q53 := Tropic.Mag.ofUnit _ _ (v G) _ (Tropic.Mag.negUnit _ _ _ q52)
                                                                     have q57 := fun (q55 : Tropic.Good q3 false false q11) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q55)
                                                                     have q66 := Tropic.Lin.ofZero _ _ true q4 _ (@Tropic.Lin.rzPlus q3 q13 _ (@Tropic.Lin.rscale q3 q13 _ _ (@Tropic.spot_intro q3 q13 14 _ 25 rfl rfl) q4 _
                                                                       (Tropic.spot_intro q3 q13 1 q4 25 rfl rfl) 1 2 (@Tropic.Op.castRow q3 2)) _ (@Tropic.Lin.radd q3 q13 _ _ (@Tropic.spot_intro q3 q13 15 _ 25 rfl rfl) _ _
                                                                       (Tropic.spot_intro q3 q13 13 (v g) 25 rfl rfl) _ _ (@Tropic.spot_intro q3 q13 14 _ 25 rfl rfl) (@Tropic.Op.subRow q3 _ _)))
                                                                     have q68 := Tropic.spot_intro q3 q13 15 (Tropic.Op.sub q3 2 (v g)) 25 rfl rfl
                                                                     have q69 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 2 (v g))) (Tropic.Op.leSub q3 2 (v g)) (two_le g)
                                                                     have q72 := fun (q65 : ¬Tropic.Promo q3 true q4 (v g)) => have q67 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q3 q13 13 (v g) 25 rfl rfl) q65 :);
                                                                       have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13))) q67 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 15)))
                                                                       (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q68 q69) :); (Tropic.Lin.finish q3 q13 true q4 true (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.spot_intro q3 q13 1 q4 25 rfl rfl)
                                                                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 14)) 1)
                                                                                                                         (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                         (Tropic.Pack.spot (Nat.pow 25 15)) (Tropic.Pack.spot (Nat.pow 25 13))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                         (Nat.pow 25 14))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13))) (Tropic.Pack.swap
                                                                                                                         (Tropic.Pack.spot (Nat.pow 25 15))))) (Tropic.Lin.plus _ _ _ _ _ q66 _ q70) 1 (@Tropic.checked q3 q13 _ 25 rfl rfl)
                                                                                                                         (Tropic.Step.pos_one q3) :)
                                                                     have q73 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q72)
                                                                     have q74 := Tropic.Step.cmp_link _ q31 _ _ q73 (Tropic.Step.cmp_z _ _ _ _ q34)
                                                                     have q75 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q13 13 (v g) 25 rfl rfl) _ _ (Tropic.spot_intro q3 q13 1 q4 25 rfl rfl) hg q74 (Tropic.Mag.rootMark q3 (v G))
                                                                     have q82 := Tropic.spot_intro q3 q13 0 (max (R.val (f i) - 0) 0) 25 rfl rfl
                                                                     have q83 := Tropic.Lin.ofGood _ _ true q10 false _ _ (@Tropic.spot_intro q3 q13 11 _ 25 rfl rfl) (Tropic.Op.maxX q3 (R.val (f i) - 0) q9)
                                                                     have q95 := Tropic.checked q3 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))))
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                       (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 25 3))))))) 25 rfl rfl
                                                                     have q97 := fun (q1 : ¬AlmostLE (v g) (ieval a i) 0) => have q33 := (fun (q32 : ¬Tropic.Cmp q3 (v g) q4 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q32) :);
                                                                       have q35 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) (Tropic.Step.cmp_z _ _ _ _ q34) :); have q42 := (fun (q30 : ¬Tropic.Cmp q3 q31 q8 q10) =>
                                                                       have q37 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q3 q13 3 q10 25 rfl rfl) q30 :); have q38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                       (Nat.pow 25 5)) q36 (Tropic.Pack.spot (Nat.pow 25 3)) q37 :); have q39 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q3 q13 _ q8 _
                                                                       (Tropic.Lin.rzNeg _ _ _ q16)) _ q38 :); (Tropic.Lin.finish q3 q13 false q8 false (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.spot_intro q3 q13 2 q8 25 rfl rfl)
                                                                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 3)))) q39 0 q40 q35 :) :); have q44 := (fun
                                                                       (q29 : ¬Tropic.Good q3 false false (Tropic.Op.sub q3 q8 q7)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q42) q35 (Tropic.Op.maxComp q3 q7 q9 q29) :);
                                                                       have q45 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q44) :); have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 5)) q28
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q14 q45) :); have q47 := (Tropic.Lin.plus _ _ _ _ _
                                                                       (Tropic.Lin.ofZero _ _ true q10 _ q26) _ q46 :); have q50 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q42) q35 :); have q81 := (fun
                                                                       (q48 : Tropic.Promo q3 true q10 (ieval a i - R.val (f i))) => have q51 := (Tropic.Step.cmp_link _ q31 _ _ (Tropic.Step.promo_cmp _ _ _ _ q48) q50 :); have q63 := (fun
                                                                       (q54 : Tropic.Cmp q3 q31 q11 q4) => have q58 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q13 12 q11 25 rfl rfl) _ _
                                                                       (Tropic.spot_intro q3 q13 1 q4 25 rfl rfl) q54 q57 (Tropic.Mag.twoMark q3 (v G)) :); have q59 := (Tropic.Mag.forceMark _ _ _ _ _
                                                                       (Tropic.spot_intro q3 q13 12 q11 25 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q53 _ q58) (@Tropic.checked q3 q13 _ 25 rfl rfl) :); have q60 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                       (Tropic.spot_intro q3 q13 1 q4 25 rfl rfl) _ _ (Tropic.spot_intro q3 q13 2 q8 25 rfl rfl) (Classical.byContradiction q33) (Tropic.Step.cmp_z _ _ _ _ q34) q59 :);
                                                                       have q61 := (Tropic.Mag.plus _ _ _ _ q60 _ (@Tropic.Mag.plus q3 q13 _ _ (@Tropic.Mag.weak q3 q13 _ q31 q8 _ (Tropic.spot_intro q3 q13 2 q8 25 rfl rfl) q10 _
                                                                       (Tropic.spot_intro q3 q13 3 q10 25 rfl rfl) (Classical.byContradiction q42) q35 (Tropic.Mag.twoMark q3 (v G))) _ (@Tropic.Mag.weak q3 q13 _ q31 q10 _
                                                                       (Tropic.spot_intro q3 q13 3 q10 25 rfl rfl) _ _ q19 (Tropic.Step.promo_cmp _ _ _ _ q48) q50 (Tropic.Mag.twoMark q3 (v G)))) :);
                                                                       have q62 := (Tropic.Mag.forceOut _ _ _ _ _ _ q19 _ _ (Tropic.spot_intro q3 q13 1 q4 25 rfl rfl) q49 q51 _ q61 (@Tropic.checked q3 q13 _ 25 rfl rfl) :);
                                                                       (Tropic.Mag.finish _ _ q62 :) :); have q64 := (Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q3 q13 12 q11 25 rfl rfl) _ _ (Tropic.spot_intro q3 q13 13
                                                                       (v g) 25 rfl rfl) (Tropic.Step.cost_ub _ _ q63) q57 (Tropic.Mag.twoMark q3 (v G)) :); have q76 := (Tropic.Mag.plus _ _ _ _ q53 _ (Tropic.Mag.plus _ _ _ _ q64 _ q75) :);
                                                                       have q77 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q3 q13 12 q11 25 rfl rfl) _ q76 (@Tropic.checked q3 q13 _ 25 rfl rfl) :);
                                                                       have q78 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q13 1 q4 25 rfl rfl) _ _ (Tropic.spot_intro q3 q13 2 q8 25 rfl rfl) (Classical.byContradiction q33)
                                                                       (Tropic.Step.cmp_z _ _ _ _ q34) q77 :); have q79 := (Tropic.Mag.plus _ _ _ _ q78 _ (@Tropic.Mag.plus q3 q13 _ _ (@Tropic.Mag.weak q3 q13 _ q31 q8 _
                                                                       (Tropic.spot_intro q3 q13 2 q8 25 rfl rfl) q10 _ (Tropic.spot_intro q3 q13 3 q10 25 rfl rfl) (Classical.byContradiction q42) q35 (Tropic.Mag.twoMark q3 (v G))) _
                                                                       (@Tropic.Mag.weak q3 q13 _ q31 q10 _ (Tropic.spot_intro q3 q13 3 q10 25 rfl rfl) _ _ q19 (Tropic.Step.promo_cmp _ _ _ _ q48) q50 (Tropic.Mag.twoMark q3 (v G)))) :);
                                                                       have q80 := (Tropic.Mag.forceOut _ _ _ _ _ _ q19 _ _ (Tropic.spot_intro q3 q13 1 q4 25 rfl rfl) q49 q51 _ q79 (@Tropic.checked q3 q13 _ 25 rfl rfl) :);
                                                                       (Tropic.Mag.finish _ _ q80 :) :); have q89 := (fun (q86 : Tropic.Good q3 true true q10) => have q87 := (Tropic.Step.sign_zero _ q10 (Tropic.Op.maxY q3 q7 q9) q86 :);
                                                                       (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q42) q35 q87 :) :); have q91 := (fun (q6 : ¬Tropic.Promo q3 true q10 (max (R.val (f i) - 0) 0)) =>
                                                                       have q84 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q82 q6) (Tropic.Pack.spot
                                                                       (Nat.pow 25 11)) q83 :); have q85 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q19 q81) _ q84 :);
                                                                       (Tropic.Lin.finish q3 q13 true q10 true (Tropic.Pack.spot (Nat.pow 25 3)) (@Tropic.spot_intro q3 _ 3 q10 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot (Nat.pow 25 5)))
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot
                                                                       (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3))
                                                                       (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                       (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                       (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))))))) (Tropic.Pack.plus
                                                                       (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8)))
                                                                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.spot (Nat.pow 25 11))))) (Tropic.Lin.plus _ _ _ _ _ q47 _ q85) 0
                                                                       (@Tropic.checked q3 q13 _ 25 rfl rfl) q89 :) :); have q92 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q91) :); have q93 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                       (Tropic.spot_intro q3 q13 1 q4 25 rfl rfl) _ _ (Tropic.spot_intro q3 q13 2 q8 25 rfl rfl) (Classical.byContradiction q33) (Tropic.Step.cmp_z _ _ _ _ q34)
                                                                       (Tropic.Mag.rootMark q3 (v g)) :); have q94 := (Tropic.Mag.plus _ _ _ _ q93 _ (@Tropic.Mag.plus q3 q13 _ _ (@Tropic.Mag.weak q3 q13 _ q31 q8 _
                                                                       (Tropic.spot_intro q3 q13 2 q8 25 rfl rfl) q10 _ (Tropic.spot_intro q3 q13 3 q10 25 rfl rfl) (Classical.byContradiction q42) q35 (@Tropic.Mag.twoMark q3 _)) _
                                                                       (@Tropic.Mag.weak q3 q13 _ q31 q10 _ (Tropic.spot_intro q3 q13 3 q10 25 rfl rfl) _ _ q82 q92 q50 (@Tropic.Mag.twoMark q3 _))) :);
                                                                       have q96 := (Tropic.Mag.forceOut _ _ _ _ _ _ q82 _ _ (Tropic.spot_intro q3 q13 1 q4 25 rfl rfl) q5 (Tropic.Step.cmp_link _ q31 _ _ q92 q50) _ q94 q95 :);
                                                                       (Tropic.Mag.finish _ _ q96 :)
                                                                     exact Classical.byContradiction q97))
  have : hsum (fun _ : I => 0) = 0 := by (suffices q0 : ∀ {x15 : Type u_1}, ∀ (x16 : Finite x15), @Eq ℝ (@FMeasure.eval x15 (@FMeasure.count x15 (@Finset.univ x15 (@Fintype.ofFinite x15 (HFinset.univ._proof_1 ⟨⟨PUnit.unit, x15⟩, x16⟩))))
                                            (fun x => 0)) 0 from (by
                                             set_option backward.isDefEq.respectTransparency false in
                                             let q7 := count (HFinset.univ I)
                                             let q8 : (Obj.El (Arr I (fixed ℝ))) := opackOn (HFinset.pred (supp q7)) fun x => 0
                                             have q29 := fun (q1 : ShelfModel.Stage) => have q27 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q4 := (Transfer.tr_fact (IsHFinite I) _
                                               (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q26 := (fun (q5 : Reidx q1)
                                               (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q5.run i))
                                               (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q10 := (@Transfer.Prog.models_assumeProof q5.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finite ρ.2) _
                                               (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) this (fun i => ⟨PUnit.unit, q2 (q5.run i)⟩) q6 q9 :);
                                               have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ this) _ q10 :); have q12 := (@Transfer.Prog.models_push q5.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finset ρ.2)
                                               (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) (HFinset.univ I) (fun i => ⟨PUnit.unit, q2 (q5.run i)⟩) (fun
                                               (i : ShelfModel.Sample) => @Finset.univ (q2 (q5.run i)) (Fintype.ofFinite (q2 (q5.run i)))) q9 q11 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@count._proof_1 I
                                               (HFinset.univ I)) _ q12 :); have q14 := (@Transfer.Prog.models_push q5.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => FMeasure ρ.2) (HMeasure I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1)
                                               (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) q7 (fun i => ⟨PUnit.unit, q2 (q5.run i)⟩) (fun (i : ShelfModel.Sample) => @FMeasure.count (q2 (q5.run i)) (@Finset.univ (q2 (q5.run i))
                                               (Fintype.ofFinite (q2 (q5.run i))))) q9 q13 :); have q19 := (fun (q15 : Obj.El I) (q16 : Reidx q5.stage) (q17 : (i : ShelfModel.Sample) → q2 (q5.run (q16.run i)))
                                               (q18 : Rep q16.stage q15 q17) => @Transfer.tr_std q16.stage ℝ 0 :); have q20 := (opackOn_rep _ _ (fun x => 0) _ _ (fun i x => 0) (Rep.reidx q3 q5) (@Transfer.tr_std q5.stage Type ℝ) q19
                                               (HFinset.pred (supp q7)) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr I (fixed ℝ)) _ q8 _ (fun i x => 0) q14 q20 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _
                                               (@eval._proof_1 I q7 q8) _ q21 :); have q23 := (Transfer.tr_eq _ _ (hsum fun (x : Obj.El I) => OfNat.ofNat (nat_lit 0)) _ _ _ q22 (@Transfer.tr_std q5.stage ℝ 0) :);
                                               have q25 := (Transfer.finish _ _ q23 (fun (q24 : ShelfModel.Sample) => q0 (q6 q24)) :); (Transfer.doneBase q5.stage _ q25 :) :); (Transfer.dischargeProof _ _ _ this _ q4 q26 :) :);
                                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q27 :)
                                             exact Transfer.doneClose _ _ q29); rename_i qc1 qc0; clear I sum_nonpos_thru qc1 qc0 f lf h this a ha z e; intro I this); simp
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := R.val (sum f) - 0
   let q6 := max q5 0
   let q7 := Tropic.Step.zero q4
   let q8 := Tropic.Op.sub q4 q6 q7
   let q9 := max (hsum (ieval a) - hsum fun (x : Obj.El I) => OfNat.ofNat (nat_lit 0)) (OfNat.ofNat (nat_lit 0))
   let q10 := Tropic.Step.one q4
   let q11 := Tropic.Op.sub q4 q6 q5
   let q12 := Tropic.Step.cost q4 (v g)
   have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q14 := Tropic.Op.sub q4 2 (v g)
   let q15 : (Tropic.Basis q4) := { base := nat_lit 27, env := Tropic.fork q4 (nat_lit 7) (Tropic.fork q4 (nat_lit 3) (Tropic.fork q4 (nat_lit 1) (Tropic.fork q4 (nat_lit 0) (fun (h : ℕ) => q9) fun (h : ℕ) => q10) (Tropic.fork q4
                                      (nat_lit 2) (fun (h : ℕ) => q6) fun (h : ℕ) => q8)) (Tropic.fork q4 (nat_lit 5) (Tropic.fork q4 (nat_lit 4) (fun (h : ℕ) => q5) fun (h : ℕ) => q7) (Tropic.fork q4 (nat_lit 6) (fun (h : ℕ) => R.val
                                      (sum f)) fun (h : ℕ) => q11))) (Tropic.fork q4 (nat_lit 11) (Tropic.fork q4 (nat_lit 9) (Tropic.fork q4 (nat_lit 8) (fun (h : ℕ) => hsum (ieval a) - R.val (sum f)) fun (h : ℕ) => hsum (ieval a))
     (Tropic.fork q4 (nat_lit 10) (fun (h : ℕ) => hsum (ieval a) - hsum fun (x : Obj.El I) => OfNat.ofNat (nat_lit 0)) fun (h : ℕ) => hsum fun (x : Obj.El I) => OfNat.ofNat (nat_lit 0))) (Tropic.fork q4 (nat_lit 13) (Tropic.fork q4
     (nat_lit 12) (fun (h : ℕ) => Tropic.Op.sub q4 q9 (hsum (ieval a) - hsum fun (x : Obj.El I) => OfNat.ofNat (nat_lit 0))) fun (h : ℕ) => q12) (Tropic.fork q4 (nat_lit 14) (fun (h : ℕ) => v g) (Tropic.fork q4 (nat_lit 15) (fun (h : ℕ) =>
     OfNat.ofNat (nat_lit 2)) fun (h : ℕ) => q14)))) }
   have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q15 7 q11 27 rfl rfl) _ _ (Tropic.spot_intro q4 q15 4 q5 27 rfl rfl) _ _ (Tropic.spot_intro q4 q15 2 q6 27 rfl rfl) (Tropic.Op.subRow q4 q6 q5)
   have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q15 3 q8 27 rfl rfl) _ _ (Tropic.spot_intro q4 q15 5 q7 27 rfl rfl) _ _ (Tropic.spot_intro q4 q15 2 q6 27 rfl rfl) (Tropic.Op.subRow q4 q6 q7)
   have q18 := Tropic.Lin.rzPlus _ _ _ q16 _ (Tropic.Lin.rzNeg _ _ _ q17)
   have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ q5 _ (@Tropic.spot_intro q4 _ 4 q5 27 rfl rfl) q7 _ (@Tropic.spot_intro q4 _ 5 q7 27 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 6 _ 27 rfl rfl)
     (@Tropic.Op.subRow q4 _ q7))) _ q18
   have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q15 _ _ (@Tropic.spot_intro q4 q15 10 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q4 q15 11 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q4 q15 9 _ 27 rfl rfl) (@Tropic.Op.subRow q4 _ _)) _
     (@Tropic.Lin.rzNeg q4 q15 _ (@Tropic.Lin.radd q4 q15 _ _ (@Tropic.spot_intro q4 q15 12 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q4 q15 10 _ 27 rfl rfl) q9 _ (@Tropic.spot_intro q4 q15 0 q9 27 rfl rfl) (@Tropic.Op.subRow q4 q9 _)))
   have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q15 _ (@Tropic.Lin.radd q4 q15 _ _ (@Tropic.spot_intro q4 q15 8 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q4 q15 6 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q4 q15 9 _ 27 rfl rfl)
     (@Tropic.Op.subRow q4 _ _))) _ q20
   have q22 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q19 _ q21)
   have q23 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q7)
   have q24 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q4 q15 5 q7 27 rfl rfl) q23
   have q25 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 5)) q24 2
   let q28 := Tropic.Step.two q4
   have q31 := @Iff.mp _ (¬Tropic.Cmp q4 (v g) q10 q9) (@Iff.refl _) e
   have q33 := Tropic.Lin.ofGood _ _ false q6 false _ _ (Tropic.spot_intro q4 q15 5 q7 27 rfl rfl) rfl
   have q37 := Tropic.checked q4 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 2)) 1))) 27 rfl rfl
   have q45 := Tropic.spot_intro q4 q15 8 (hsum (ieval a) - R.val (sum f)) 27 rfl rfl
   have q49 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q15 1 q10 27 rfl rfl)
   have q50 := Tropic.Mag.ofUnit _ _ (v G) _ (Tropic.Mag.negUnit _ _ _ q49)
   have q54 := fun (q52 : Tropic.Good q4 false false q12) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q52)
   have q63 := Tropic.Lin.ofZero _ _ true q10 _ (@Tropic.Lin.rzPlus q4 q15 _ (@Tropic.Lin.rscale q4 q15 _ _ (@Tropic.spot_intro q4 q15 15 _ 27 rfl rfl) q10 _ (Tropic.spot_intro q4 q15 1 q10 27 rfl rfl) 1 2 (@Tropic.Op.castRow q4 2)) _
     (@Tropic.Lin.radd q4 q15 q14 _ (@Tropic.spot_intro q4 q15 16 q14 27 rfl rfl) _ _ (Tropic.spot_intro q4 q15 14 (v g) 27 rfl rfl) _ _ (@Tropic.spot_intro q4 q15 15 _ 27 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
   have q65 := @Iff.mp _ (Tropic.Good q4 true true q14) (Tropic.Op.leSub q4 2 (v g)) (two_le g)
   have q66 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q4 q15 16 q14 27 rfl rfl) q65
   have q69 := fun (q62 : ¬Tropic.Promo q4 true q10 (v g)) => have q64 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q15 14 (v g) 27 rfl rfl) q62 :); have q67 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 14))) q64 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 16))) q66 :); (Tropic.Lin.finish q4 q15 true q10 true (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.spot_intro q4 q15 1 q10 27 rfl rfl) (Tropic.Pack.plus
                                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                            (Nat.pow 27 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 16)) (Tropic.Pack.spot (Nat.pow 27 14))) (Tropic.Pack.swap
                                                                                            (Tropic.Pack.spot (Nat.pow 27 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 14))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                            (Nat.pow 27 16))))) (Tropic.Lin.plus _ _ _ _ _ q63 _ q67) 1 (@Tropic.checked q4 q15 _ 27 rfl rfl) (Tropic.Step.pos_one q4) :)
   have q70 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q69)
   have q71 := Tropic.Step.cmp_link _ q28 _ _ q70 (Tropic.Step.cmp_z _ _ _ _ q31)
   have q72 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 14 (v g) 27 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q10 27 rfl rfl) hg q71 (Tropic.Mag.rootMark q4 (v G))
   have q79 := Tropic.spot_intro q4 q15 11 (hsum fun (x : Obj.El I) => OfNat.ofNat (nat_lit 0)) 27 rfl rfl
   have q80 := Tropic.Step.of_zero q4 (hsum fun (x : Obj.El I) => OfNat.ofNat (nat_lit 0)) true this
   have q83 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q4 q15 12 _ 27 rfl rfl) (@Tropic.Op.maxX q4 _ q7)
   have q95 := Tropic.checked q4 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))))))) 27 rfl rfl
   have q97 := fun (q1 : ¬AlmostLE (v g) (R.val (sum f)) 0) => have q30 := (fun (q29 : ¬Tropic.Cmp q4 (v g) q10 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q29) :); have q32 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30)
     (Tropic.Step.cmp_z _ _ _ _ q31) :); have q39 := (fun (q27 : ¬Tropic.Cmp q4 q28 q6 q8) => have q34 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q15 3 q8 27 rfl rfl) q27 :); have q35 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 27 5)) q33 (Tropic.Pack.spot (Nat.pow 27 3)) q34 :); have q36 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q15 _ q6 _ (Tropic.Lin.rzNeg _ _ _ q17)) _ q35 :); (Tropic.Lin.finish q4 q15 false q6 false
     (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.spot_intro q4 q15 2 q6 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 3)))) q36 0 q37 q32 :) :); have q41 := (fun (q26 : ¬Tropic.Good q4 false false q11) => Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q39) q32 (Tropic.Op.maxComp q4 q5 q7 q26) :); have q42 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q41) :); have q43 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _
     (Tropic.spot_intro q4 q15 7 q11 27 rfl rfl) q42 :); have q44 := (Tropic.Lin.plus _ _ _ _ _ q25 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) q43 :); have q47 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q39) q32 :); have q78 := (fun (q46 : Tropic.Promo q4 false q8 (hsum (ieval a) - R.val (sum f))) => have q48 := (Tropic.Step.cmp_link _ q28 _ _ (Tropic.Step.promo_cmp _ _ _ _ q46) q47 :); have q60 := (fun
     (q51 : Tropic.Cmp q4 q28 q12 q10) => have q55 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 13 q12 27 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q10 27 rfl rfl) q51 q54 (Tropic.Mag.twoMark q4 (v G)) :);
     have q56 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q15 13 q12 27 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q50 _ q55) (@Tropic.checked q4 q15 _ 27 rfl rfl) :); have q57 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q15 1 q10 27 rfl rfl) _ _ (Tropic.spot_intro q4 q15 2 q6 27 rfl rfl) (Classical.byContradiction q30) (Tropic.Step.cmp_z _ _ _ _ q31) q56 :); have q58 := (Tropic.Mag.plus _ _ _ _ q57 _ (@Tropic.Mag.plus q4 q15 _ _
     (@Tropic.Mag.weak q4 q15 _ q28 q6 _ (Tropic.spot_intro q4 q15 2 q6 27 rfl rfl) q8 _ (Tropic.spot_intro q4 q15 3 q8 27 rfl rfl) (Classical.byContradiction q39) q32 (Tropic.Mag.twoMark q4 (v G))) _ (@Tropic.Mag.weak q4 q15 _ q28 q8 _
     (Tropic.spot_intro q4 q15 3 q8 27 rfl rfl) _ _ q45 (Tropic.Step.promo_cmp _ _ _ _ q46) q47 (Tropic.Mag.twoMark q4 (v G)))) :); have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _ q45 _ _ (Tropic.spot_intro q4 q15 1 q10 27 rfl rfl)
     (@Iff.mp _ _ (@Iff.refl _) z) q48 _ q58 (@Tropic.checked q4 q15 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q59 :) :); have q61 := (Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q4 q15 13 q12 27 rfl rfl) _ _
     (Tropic.spot_intro q4 q15 14 (v g) 27 rfl rfl) (Tropic.Step.cost_ub _ _ q60) q54 (Tropic.Mag.twoMark q4 (v G)) :); have q73 := (Tropic.Mag.plus _ _ _ _ q50 _ (Tropic.Mag.plus _ _ _ _ q61 _ q72) :);
     have q74 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q15 13 q12 27 rfl rfl) _ q73 (@Tropic.checked q4 q15 _ 27 rfl rfl) :); have q75 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 1 q10 27 rfl rfl) _ _
     (Tropic.spot_intro q4 q15 2 q6 27 rfl rfl) (Classical.byContradiction q30) (Tropic.Step.cmp_z _ _ _ _ q31) q74 :); have q76 := (Tropic.Mag.plus _ _ _ _ q75 _ (@Tropic.Mag.plus q4 q15 _ _ (@Tropic.Mag.weak q4 q15 _ q28 q6 _
     (Tropic.spot_intro q4 q15 2 q6 27 rfl rfl) q8 _ (Tropic.spot_intro q4 q15 3 q8 27 rfl rfl) (Classical.byContradiction q39) q32 (Tropic.Mag.twoMark q4 (v G))) _ (@Tropic.Mag.weak q4 q15 _ q28 q8 _
     (Tropic.spot_intro q4 q15 3 q8 27 rfl rfl) _ _ q45 (Tropic.Step.promo_cmp _ _ _ _ q46) q47 (Tropic.Mag.twoMark q4 (v G)))) :); have q77 := (Tropic.Mag.forceOut _ _ _ _ _ _ q45 _ _ (Tropic.spot_intro q4 q15 1 q10 27 rfl rfl)
     (@Iff.mp _ _ (@Iff.refl _) z) q48 _ q76 (@Tropic.checked q4 q15 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q77 :) :); have q81 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q45 q78)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q79 q80) :); have q89 := (fun (q86 : Tropic.Good q4 true true q8) => have q87 := (Tropic.Step.sign_zero _ q8 (Tropic.Op.maxY q4 q5 q7) q86 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q39) q32 q87 :) :); have q91 := (fun (q2 : ¬Tropic.Promo q4 true q8 q9) => have q82 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q9 27 rfl rfl) q2 :);
     have q84 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) q82 (Tropic.Pack.spot (Nat.pow 27 12)) q83 :); have q85 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q22 _ q44) _
     (Tropic.Lin.plus _ _ _ _ _ q81 _ q84) :); (Tropic.Lin.finish q4 q15 true q8 true (Tropic.Pack.spot (Nat.pow 27 3)) (@Tropic.spot_intro q4 _ 3 q8 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot
     (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9)))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 27 5)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.spot (Nat.pow 27 12))))) q85 0 (@Tropic.checked q4 q15 _ 27 rfl rfl) q89 :) :); have q92 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q91) :);
     have q93 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 1 q10 27 rfl rfl) _ _ (Tropic.spot_intro q4 q15 2 q6 27 rfl rfl) (Classical.byContradiction q30) (Tropic.Step.cmp_z _ _ _ _ q31) (Tropic.Mag.rootMark q4 (v g)) :);
     have q94 := (Tropic.Mag.plus _ _ _ _ q93 _ (@Tropic.Mag.plus q4 q15 _ _ (@Tropic.Mag.weak q4 q15 _ q28 q6 _ (Tropic.spot_intro q4 q15 2 q6 27 rfl rfl) q8 _ (Tropic.spot_intro q4 q15 3 q8 27 rfl rfl) (Classical.byContradiction q39) q32
     (@Tropic.Mag.twoMark q4 _)) _ (@Tropic.Mag.weak q4 q15 _ q28 q8 _ (Tropic.spot_intro q4 q15 3 q8 27 rfl rfl) q9 _ (Tropic.spot_intro q4 q15 0 q9 27 rfl rfl) q92 q47 (@Tropic.Mag.twoMark q4 _))) :);
     have q96 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q9 27 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q10 27 rfl rfl) q31 (Tropic.Step.cmp_link _ q28 _ _ q92 q47) _ q94 q95 :); (Tropic.Mag.finish _ _ q96 :)
   exact Classical.byContradiction q97)



theorem ipred_telescope_thru {G g : Scale} (hg : g ≤ G)
    [g.Small I]
    (μ : IPred I → G.R) (h : ∀ s i, i ∉ s → μ (plus i s) ≤ₐ[g.v] μ s)
    (hμ : Legal μ) :
    μ fullP ≤ₐ[g.v] μ emptyP := by
  have : G.Small I := Scale.Small.mono (by infer_instance) hg
  obtain ⟨p,ir,tr,tot⟩ : ∃ p : I ⟶ᵢ IPred I, (∀ i, i ∉ p i) ∧
      (∀ i j k, i ∈ p j → j ∈ p k → i ∈ p k) ∧
      ∀ i j, i ∉ p j → j ∉ p i → i = j := by
    (suffices q0 : ∀ {I : Type u_1}, ∃ (p : I → I → Prop), (∀ (i : I), ¬p i i) ∧ (∀ (i j k : I), p j i → p k j → p k i) ∧ ∀ (i j : I), ¬p j i → ¬p i j → i = j from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := GermKit.U.standard (Type u_1)
        let q9 := Arr I (IPred I)
        let q17 := fixed Prop
        let q24 := Arr I q17
        let q25 := Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty I) q17
        have q116 := fun (q1 : ShelfModel.Stage) => have q114 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q6 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ (IPred I) _ (fun i => q2 i → Prop) q5 (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ q5 (@Transfer.tr_std q1 Type Prop))) :);
          have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :); have q110 := (fun (q8 : Obj.El q9) (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → q2 (q10.run i) → q2 (q10.run i) → Prop)
          (q12 : Rep q10.stage q8 q11) => have q31 := (fun (q13 : Obj.El I) (q14 : Reidx q10.stage) (q15 : (i : ShelfModel.Sample) → q2 (q10.run (q14.run i))) (q16 : Rep q14.stage q13 q15) => have q18 := (Transfer.Prog.models_push _
          (fun ρ => Type u_1) q4 _ I _ (fun i => q2 (q10.run (q14.run i))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx q3 q10) q14) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ (IPred I) _
          (fun i => q2 (q10.run (q14.run i)) → Prop) q18 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ q17 _ _ q18 (@Transfer.tr_std _ Type Prop))) :); have q20 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.2 → ρ.2) q9 _ q8 _ (fun i => q11 (q14.run i)) q19 (@Rep.reidx _ q9 _ q8 q11 q12 q14) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q13 _ q15 q20 q16 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 I (IPred I) q8 q13) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q17 _ (fun i => Prop) q18 (@Transfer.tr_std q14.stage Type Prop) :);
          have q26 := (@Transfer.Prog.models_push q14.stage ((_ : (_ : PUnit.{1}) × Type u_1) × Type) (fun ρ => ρ.1.2 → ρ.2) q24 q25 (ieval q8 q13) (fun i => ⟨⟨PUnit.unit, q2 (q10.run (q14.run i))⟩, Prop⟩) (fun i => q11 (q14.run i)
          (q15 i)) q23 q22 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q13 _ q15 q26 q16 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q17 (ieval q8 q13) q13) _ q27 :);
          have q29 := (Transfer.Prog.models_push _ (fun ρ => Prop) q17 _ (ieval (ieval q8 q13) q13) _ (fun i => q11 (q14.run i) (q15 i) (q15 i)) (@Transfer.Prog.models_empty q14.stage) q28 :); have q30 := (Transfer.Prog.tr_readProp _
          (fun ρ => ρ.2) _ _ q29 :); (Transfer.tr_not (q13 ∈ ieval q8 q13) _ q30 :) :); have q32 := (@Transfer.tr_all q10.stage I (fun i => q2 (q10.run i)) (fun i => i ∉ ieval q8 i) (fun i i_1 => ¬q11 i i_1 i_1) (Rep.reidx q3 q10) q31 :);
          have q75 := (fun (q33 : Obj.El I) (q34 : Reidx q10.stage) (q35 : (i : ShelfModel.Sample) → q2 (q10.run (q34.run i))) (q36 : Rep q34.stage q33 q35) => have q73 := (fun (q37 : Obj.El I) (q38 : Reidx q34.stage)
          (q39 : (i : ShelfModel.Sample) → q2 (q10.run (q34.run (q38.run i)))) (q40 : Rep q38.stage q37 q39) => have q71 := (fun (q41 : Obj.El I) (q42 : Reidx q38.stage) (q43 : (i : ShelfModel.Sample) → q2 (q10.run (q34.run (q38.run
          (q42.run i))))) (q44 : Rep q42.stage q41 q43) => have q45 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q34) q38) q42 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _ (fun i => q2 (q10.run
          (q34.run (q38.run (q42.run i))))) (@Transfer.Prog.models_empty q42.stage) q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q17 _ (fun i => Prop) q46
          (@Transfer.tr_std q42.stage Type Prop) :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ (IPred I) _ (fun i => q2 (q10.run (q34.run
          (q38.run (q42.run i)))) → Prop) q46 q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q9 _ q8 _ (fun i => q11 (q34.run (q38.run (q42.run i)))) q49 (@Rep.reidx _ q9 _ q8 _ (@Rep.reidx _ q9 _ q8 _
          (@Rep.reidx _ q9 _ q8 q11 q12 q34) q38) q42) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q37 _ (fun i => q39 (q42.run i)) q50 (Rep.reidx q40 q42) :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 I (IPred I) q8 q37) _ q51 :); have q53 := (@Transfer.Prog.models_push q42.stage ((_ : (_ : PUnit.{1}) × Type u_1) × Type) (fun ρ => ρ.1.2 → ρ.2) q24 q25 (ieval q8 q37) (fun i => ⟨⟨PUnit.unit, q2 (q10.run (q34.run
          (q38.run (q42.run i))))⟩, Prop⟩) (fun i => q11 (q34.run (q38.run (q42.run i))) (q39 (q42.run i))) q47 q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q33 _ (fun i => q35 (q38.run (q42.run i))) q53
          (Rep.reidx (Rep.reidx q36 q38) q42) :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q17 (ieval q8 q37) q33) _ q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Prop) q17 _ (ieval (ieval q8 q37) q33) _
          (fun i => q11 (q34.run (q38.run (q42.run i))) (q39 (q42.run i)) (q35 (q38.run (q42.run i)))) (@Transfer.Prog.models_empty q42.stage) q55 :); have q57 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q56 :);
          let q58 := (ieval q8 q41 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q41 _ q43 q50 q44 :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (IPred I) q8 q41) _ q59 :);
          have q61 := (@Transfer.Prog.models_push q42.stage ((_ : (_ : PUnit.{1}) × Type u_1) × Type) (fun ρ => ρ.1.2 → ρ.2) q24 q25 q58 (fun i => ⟨⟨PUnit.unit, q2 (q10.run (q34.run (q38.run (q42.run i))))⟩, Prop⟩) (fun i => q11 (q34.run
          (q38.run (q42.run i))) (q43 i)) q47 q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q37 _ (fun i => q39 (q42.run i)) q61 (Rep.reidx q40 q42) :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 I q17 q58 q37) _ q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Prop) q17 _ (ieval q58 q37) _ (fun i => q11 (q34.run (q38.run (q42.run i))) (q43 i) (q39 (q42.run i)))
          (@Transfer.Prog.models_empty q42.stage) q63 :); have q65 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q64 :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q17 q58 q33) _
          (@Transfer.Prog.models_push _ _ _ I _ q33 _ _ q61 (Rep.reidx (Rep.reidx q36 q38) q42)) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Prop) q17 _ (ieval q58 q33) _ (fun i => q11 (q34.run (q38.run (q42.run i))) (q43 i) (q35
          (q38.run (q42.run i)))) (@Transfer.Prog.models_empty q42.stage) q66 :); have q68 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q67 :); have q69 := (Transfer.tr_arrow (q37 ∈ q58) (q33 ∈ q58) _ _ q65 q68 :); (Transfer.tr_arrow
          (q33 ∈ ieval q8 q37) _ _ _ q57 q69 :) :); (Transfer.tr_all _ _ (fun k => q33 ∈ ieval q8 q37 → q37 ∈ ieval q8 k → q33 ∈ ieval q8 k) (fun i k => q11 (q34.run (q38.run i)) (q39 i) (q35 (q38.run i)) → q11 (q34.run (q38.run i)) k
          (q39 i) → q11 (q34.run (q38.run i)) k (q35 (q38.run i))) (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q34) q38) q71 :) :); (Transfer.tr_all _ _ (fun j => ∀ (k : Obj.El I), q33 ∈ ieval q8 j → j ∈ ieval q8 k → q33 ∈ ieval q8 k)
          (fun i j => ∀ (k : q2 (q10.run (q34.run i))), q11 (q34.run i) j (q35 i) → q11 (q34.run i) k j → q11 (q34.run i) k (q35 i)) (Rep.reidx (Rep.reidx q3 q10) q34) q73 :) :); have q76 := (Transfer.tr_all _ _ (fun i =>
          ∀ (j k : Obj.El I), i ∈ ieval q8 j → j ∈ ieval q8 k → i ∈ ieval q8 k) (fun i i_1 => ∀ (j k : q2 (q10.run i)), q11 i j i_1 → q11 i k j → q11 i k i_1) (Rep.reidx q3 q10) q75 :); have q107 := (fun (q77 : Obj.El I)
          (q78 : Reidx q10.stage) (q79 : (i : ShelfModel.Sample) → q2 (q10.run (q78.run i))) (q80 : Rep q78.stage q77 q79) => have q105 := (fun (q81 : Obj.El I) (q82 : Reidx q78.stage) (q83 : (i : ShelfModel.Sample) → q2 (q10.run (q78.run
          (q82.run i)))) (q84 : Rep q82.stage q81 q83) => have q85 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _ (fun i => q2 (q10.run (q78.run (q82.run i)))) (@Transfer.Prog.models_empty q82.stage) (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q10) q78) q82) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ (IPred I) _ (fun i => q2 (q10.run (q78.run (q82.run i))) → Prop) q85 (@Transfer.Prog.rep_readType _ _ _ q25 _
          (@Transfer.Prog.models_push _ _ _ _ _ q17 _ _ q85 (@Transfer.tr_std _ Type Prop))) :); have q87 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q9 _ q8 _ (fun i => q11 (q78.run (q82.run i))) q86 (@Rep.reidx _ q9 _ q8 _
          (@Rep.reidx _ q9 _ q8 q11 q12 q78) q82) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q81 _ q83 q87 q84 :); have q89 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (IPred I) q8 q81) _ q88 :);
          have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q17 _ (fun i => Prop) q85 (@Transfer.tr_std q82.stage Type Prop) :); have q91 := (@Transfer.Prog.models_push q82.stage
          ((_ : (_ : PUnit.{1}) × Type u_1) × Type) (fun ρ => ρ.1.2 → ρ.2) q24 q25 (ieval q8 q81) (fun i => ⟨⟨PUnit.unit, q2 (q10.run (q78.run (q82.run i)))⟩, Prop⟩) (fun i => q11 (q78.run (q82.run i)) (q83 i)) q90 q89 :);
          have q92 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q77 _ (fun i => q79 (q82.run i)) q91 (Rep.reidx q80 q82) :); have q93 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q17 (ieval q8 q81) q77) _ q92 :);
          have q94 := (Transfer.Prog.models_push _ (fun ρ => Prop) q17 _ (ieval (ieval q8 q81) q77) _ (fun i => q11 (q78.run (q82.run i)) (q83 i) (q79 (q82.run i))) (@Transfer.Prog.models_empty q82.stage) q93 :);
          have q95 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q94 :); have q96 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (IPred I) q8 q77) _ (@Transfer.Prog.models_push _ _ _ I _ q77 _ _ q87 (Rep.reidx q80 q82)) :);
          have q97 := (@Transfer.Prog.models_push q82.stage ((_ : (_ : PUnit.{1}) × Type u_1) × Type) (fun ρ => ρ.1.2 → ρ.2) q24 q25 (ieval q8 q77) (fun i => ⟨⟨PUnit.unit, q2 (q10.run (q78.run (q82.run i)))⟩, Prop⟩) (fun i => q11 (q78.run
          (q82.run i)) (q79 (q82.run i))) q90 q96 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q81 _ q83 q97 q84 :); have q99 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q17 (ieval q8 q77) q81) _ q98 :);
          have q100 := (Transfer.Prog.models_push _ (fun ρ => Prop) q17 _ (ieval (ieval q8 q77) q81) _ (fun i => q11 (q78.run (q82.run i)) (q79 (q82.run i)) (q83 i)) (@Transfer.Prog.models_empty q82.stage) q99 :);
          have q101 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q100 :); have q102 := (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx q80 q82) q84 :); have q103 := (Transfer.tr_arrow _ _ _ _ (Transfer.tr_not
          (q81 ∈ ieval q8 q77) _ q101) q102 :); (Transfer.tr_arrow _ _ _ _ (Transfer.tr_not (q77 ∈ ieval q8 q81) _ q95) q103 :) :); (Transfer.tr_all _ _ (fun j => q77 ∉ ieval q8 j → j ∉ ieval q8 q77 → q77 = j) (fun i j => ¬q11 (q78.run i) j
          (q79 i) → ¬q11 (q78.run i) (q79 i) j → q79 i = j) (Rep.reidx (Rep.reidx q3 q10) q78) q105 :) :); have q108 := (Transfer.tr_all _ _ (fun i => ∀ (j : Obj.El I), i ∉ ieval q8 j → j ∉ ieval q8 i → i = j) (fun i i_1 => ∀ (j : q2
          (q10.run i)), ¬q11 i j i_1 → ¬q11 i i_1 j → i_1 = j) (Rep.reidx q3 q10) q107 :); (Transfer.tr_and _ _ _ _ q32 (Transfer.tr_and _ _ _ _ q76 q108) :) :); have q111 := (@Transfer.tr_ex q1 q9 (fun i => q2 i → q2 i → Prop) (fun p =>
          (∀ (i : Obj.El I), i ∉ ieval p i) ∧ (∀ (i j k : Obj.El I), i ∈ ieval p j → j ∈ ieval p k → i ∈ ieval p k) ∧ ∀ (i j : Obj.El I), i ∉ ieval p j → j ∉ ieval p i → i = j) (fun i p =>
          (∀ (i : q2 i), ¬p i i) ∧ (∀ (i_1 j k : q2 i), p j i_1 → p k j → p k i_1) ∧ ∀ (i_1 j : q2 i), ¬p j i_1 → ¬p i_1 j → i_1 = j) q7 q110 :); have q113 := (Transfer.finish _ _ q111 (fun (q112 : ShelfModel.Sample) => @q0 (q2 q112)) :);
          (Transfer.doneBase q1 _ q113 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q114 :)
        exact Transfer.doneClose _ _ q116); rename_i qc0; clear I ipred_telescope_thru qc0 μ h hμ this; intro I)
    let : LinearOrder I := WellOrderingRel.isWellOrder.linearOrder
    exact ⟨fun j i => i < j, lt_irrefl, fun _ _ _ => lt_trans,
      fun _ _ a b => le_antisymm (le_of_not_gt b) (le_of_not_gt a)⟩
  have e := Scale.sum_nonpos_thru hg (fun j => μ (plus j (p j)) - μ (p j))
    (by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_sub J) (Plot.app (hμ J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type u_1) × ρ.2) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.1.2 → Prop) (fun ρ j =>
          j = ρ.1.2 ∨ ρ.2 j) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type u_1) × ρ.2) (fun ρ => ρ.1.2 → Prop) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) J) ‹Plot x›) (Plot.app (legal_ieval_const p J) ‹Plot x›))))) (Plot.app (hμ J) (Plot.app (legal_ieval_const p J) ‹Plot x›))) (
                fun j => by (set_option backward.isDefEq.respectTransparency false in
                             let q2 := μ (plus j (ieval p j))
                             let q3 := Scale.R.val (q2 - μ (ieval p j))
                             have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                             let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                             let q6 := q3 - 0
                             let q7 := Tropic.Step.zero q5
                             let q8 := Scale.R.val q2 - Scale.R.val (μ (ieval p j))
                             let q9 := max q6 0
                             let q10 := Tropic.Op.sub q5 q9 q7
                             let q11 := max (Scale.R.val q2 - Scale.R.val (μ (ieval p j))) 0
                             let q12 := Tropic.Step.one q5
                             let q13 : (Tropic.Basis q5) := { base := 19, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q7) (Tropic.fork q5 2 (fun h => q8) fun h => Tropic.Op.sub q5 q9 q6))
                                                                (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => q9) fun h => q10) (Tropic.fork q5 6 (fun h => Tropic.Op.sub q5 q11 q8) (Tropic.fork q5 7 (fun h => q11) fun h => q12))) }
                             have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q13 0 q6 19 rfl rfl) _ _ (Tropic.spot_intro q5 q13 1 q7 19 rfl rfl) _ _ (Tropic.spot_intro q5 q13 2 q8 19 rfl rfl) (Tropic.Op.subRow q5 q8 q7)
                             have q15 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q5 q13 3 _ 19 rfl rfl) _ _ (Tropic.spot_intro q5 q13 0 q6 19 rfl rfl) _ _ (Tropic.spot_intro q5 q13 4 q9 19 rfl rfl) (Tropic.Op.subRow q5 q9 q6)
                             have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ q15
                             have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 q10 _ (@Tropic.spot_intro q5 q13 5 q10 19 rfl rfl) q7 _ (Tropic.spot_intro q5 q13 1 q7 19 rfl rfl) q9 _
                               (Tropic.spot_intro q5 q13 4 q9 19 rfl rfl) (@Tropic.Op.subRow q5 q9 q7))) _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 6 _ 19 rfl rfl) q8 _
                               (Tropic.spot_intro q5 q13 2 q8 19 rfl rfl) q11 _ (@Tropic.spot_intro q5 q13 7 q11 19 rfl rfl) (@Tropic.Op.subRow q5 q11 q8)))
                             have q18 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q17)
                             have q19 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q7)
                             have q20 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q5 q13 1 q7 19 rfl rfl) q19
                             have q21 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 1)) q20 2
                             let q24 := Tropic.Step.two q5
                             have q25 := Tropic.Lin.ofZero _ _ false q9 _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 q10 _ (@Tropic.spot_intro q5 q13 5 q10 19 rfl rfl) q7 _ (Tropic.spot_intro q5 q13 1 q7 19 rfl rfl) q9 _
                               (Tropic.spot_intro q5 q13 4 q9 19 rfl rfl) (@Tropic.Op.subRow q5 q9 q7)))
                             have q26 := Tropic.Lin.ofGood _ _ false q9 false _ _ (Tropic.spot_intro q5 q13 1 q7 19 rfl rfl) rfl
                             have q31 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v g) q12 q11) (@Iff.refl _) (h _ _ (ir j))
                             have q47 := Tropic.Lin.ofGood _ _ true q10 false _ _ (@Tropic.spot_intro q5 q13 6 _ 19 rfl rfl) (Tropic.Op.maxX q5 q8 q7)
                             have q56 := fun (q1 : ¬AlmostLE (Scale.v g) q3 0) => have q30 := (fun (q29 : ¬Tropic.Cmp q5 (Scale.v g) q12 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q29) :); have q32 := (Tropic.Step.cmp_link _ _ _ _
                               (Classical.byContradiction q30) (Tropic.Step.cmp_z _ _ _ _ q31) :); have q34 := (fun (q23 : ¬Tropic.Cmp q5 q24 q9 q10) => have q27 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                               (Tropic.spot_intro q5 q13 5 q10 19 rfl rfl) q23 :); have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 1)) q26 (Tropic.Pack.spot (Nat.pow 19 5)) q27 :); (Tropic.Lin.finish q5 q13 false q9 false
                               (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.spot_intro q5 q13 4 q9 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot
                               (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Lin.plus _ _ _ _ _ q25 _ q28) 0
                               (@Tropic.checked q5 q13 _ 19 rfl rfl) q32 :) :); have q36 := (fun (q22 : ¬Tropic.Good q5 false false (Tropic.Op.sub q5 q9 q6)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) q32
                               (Tropic.Op.maxComp q5 q6 q7 q22) :); have q37 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q36) :); have q38 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _
                               (@Tropic.spot_intro q5 q13 3 _ 19 rfl rfl) q37 :); have q40 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) q32 :); have q42 := (Tropic.Mag.weak _ _ _ _ _ _
                               (Tropic.spot_intro q5 q13 8 q12 19 rfl rfl) _ _ (Tropic.spot_intro q5 q13 4 q9 19 rfl rfl) (Classical.byContradiction q30) (Tropic.Step.cmp_z _ _ _ _ q31) (Tropic.Mag.rootMark q5 (Scale.v g)) :);
                               have q45 := (fun (q39 : Tropic.Promo q5 true q10 q11) => have q41 := (Tropic.Step.cmp_link _ q24 _ _ (Tropic.Step.promo_cmp _ _ _ _ q39) q40 :); have q43 := (Tropic.Mag.plus _ _ _ _ q42 _
                               (@Tropic.Mag.plus q5 q13 _ _ (@Tropic.Mag.weak q5 q13 _ q24 q9 _ (Tropic.spot_intro q5 q13 4 q9 19 rfl rfl) q10 _ (Tropic.spot_intro q5 q13 5 q10 19 rfl rfl) (Classical.byContradiction q34) q32
                               (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q13 _ q24 q10 _ (Tropic.spot_intro q5 q13 5 q10 19 rfl rfl) q11 _ (Tropic.spot_intro q5 q13 7 q11 19 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q39) q40
                               (@Tropic.Mag.twoMark q5 _))) :); have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q13 7 q11 19 rfl rfl) _ _ (Tropic.spot_intro q5 q13 8 q12 19 rfl rfl) q31 q41 _ q43
                               (@Tropic.checked q5 q13 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q44 :) :); have q46 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q13 7 q11 19 rfl rfl) q45 :);
                               have q48 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) q46 (Tropic.Pack.spot (Nat.pow 19 6)) q47 :); have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 19 3))) q38 _ q48 :); have q50 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q18 _ q21) _ q49 :); have q54 := (fun (q51 : Tropic.Good q5 true true q10) =>
                               have q52 := (Tropic.Step.sign_zero _ q10 (Tropic.Op.maxY q5 q6 q7) q51 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) q32 q52 :) :);
                               (Tropic.Lin.finish q5 q13 true q10 true (Tropic.Pack.spot (Nat.pow 19 5)) (@Tropic.spot_intro _ _ 5 _ 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                  (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                  (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                  (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 1)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap
                                  (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.spot (Nat.pow 19 6))))) q50 0 (@Tropic.checked q5 q13 _ 19 rfl rfl) q54 :)
                             exact Classical.byContradiction q56))
  rw [sum_chain (lp := by exact fun I_1 => legal_ieval_const p I_1) (lf := by exact fun I => hμ I) p ir tr tot μ] at e
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
   let q4 := Scale.R.val (μ fullP) - Scale.R.val (μ emptyP)
   let q5 := max q4 0
   let q6 := Tropic.Step.zero q3
   let q7 := Tropic.Op.sub q3 q5 q6
   let q8 : (Tropic.Basis q3) := { base := 17, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q5 q4) fun h => q4) (Tropic.fork q3 2 (fun h => q5) fun h => q7)) (Tropic.fork q3 5 (Tropic.fork q3 4
     (fun h => q6) fun h => Scale.R.val (μ fullP - μ emptyP) - 0) (Tropic.fork q3 6 (fun h => Tropic.Op.sub q3 (max (Scale.R.val (μ fullP - μ emptyP) - 0) 0) (Scale.R.val (μ fullP - μ emptyP) - 0)) (Tropic.fork q3 7 (fun h => max
     (Scale.R.val (μ fullP - μ emptyP) - 0) 0) fun h => Tropic.Step.one q3))) }
   have q9 := Tropic.spot_intro q3 q8 0 (Tropic.Op.sub q3 q5 q4) 17 rfl rfl
   have q10 := Tropic.Lin.radd _ _ _ _ q9 _ _ (Tropic.spot_intro q3 q8 1 q4 17 rfl rfl) _ _ (Tropic.spot_intro q3 q8 2 q5 17 rfl rfl) (Tropic.Op.subRow q3 q5 q4)
   have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q8 3 q7 17 rfl rfl) _ _ (Tropic.spot_intro q3 q8 4 q6 17 rfl rfl) _ _ (Tropic.spot_intro q3 q8 2 q5 17 rfl rfl) (Tropic.Op.subRow q3 q5 q6)
   have q12 := Tropic.Lin.rzPlus _ _ _ q10 _ (Tropic.Lin.rzNeg _ _ _ q11)
   have q13 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q3 q8 _ _ (@Tropic.spot_intro q3 q8 5 _ 17 rfl rfl) q6 _ (Tropic.spot_intro q3 q8 4 q6 17 rfl rfl) q4 _ (Tropic.spot_intro q3 q8 1 q4 17 rfl rfl) (@Tropic.Op.subRow q3 q4 q6)) _
     (@Tropic.Lin.rzNeg q3 q8 _ (@Tropic.Lin.radd q3 q8 _ _ (@Tropic.spot_intro q3 q8 6 _ 17 rfl rfl) _ _ (@Tropic.spot_intro q3 q8 5 _ 17 rfl rfl) _ _ (@Tropic.spot_intro q3 q8 7 _ 17 rfl rfl) (@Tropic.Op.subRow q3 _ _)))
   have q14 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q12 _ q13)
   have q20 := Tropic.Lin.ofGood _ _ false q5 false _ _ (Tropic.spot_intro q3 q8 4 q6 17 rfl rfl) rfl
   have q24 := Tropic.checked q3 q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.spot (Nat.pow 17 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 2)) 1))) 17 rfl rfl
   have q32 := Tropic.spot_intro q3 q8 8 (Tropic.Step.one q3) 17 rfl rfl
   have q38 := Tropic.Lin.ofGood _ _ true q7 false _ _ (@Tropic.spot_intro q3 q8 6 _ 17 rfl rfl) (@Tropic.Op.maxX q3 _ q6)
   have q45 := fun (q1 : ¬AlmostLE (Scale.v g) (Scale.R.val (μ fullP)) (Scale.R.val (μ emptyP))) => have q18 := (fun (q17 : ¬Tropic.Cmp q3 (Scale.v g) (Tropic.Step.one q3) q5) => q1 (@Iff.mpr _ _ (@Iff.refl _) q17) :);
     have q19 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q18) (@Tropic.Step.cmp_z q3 _ _ _ (@Iff.mp _ _ (@Iff.refl _) e)) :); have q26 := (fun (q16 : ¬Tropic.Cmp q3 (Tropic.Step.two q3) q5 q7) =>
     have q21 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q3 q8 3 q7 17 rfl rfl) q16 :); have q22 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 4)) q20 (Tropic.Pack.spot (Nat.pow 17 3)) q21 :);
     have q23 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q3 q8 _ q5 _ (Tropic.Lin.rzNeg _ _ _ q11)) _ q22 :); (Tropic.Lin.finish q3 q8 false q5 false (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.spot_intro q3 q8 2 q5 17 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 17 4)) (Tropic.Pack.spot (Nat.pow 17 3)))) q23 0 q24 q19 :) :); have q28 := (fun (q15 : ¬Tropic.Good q3 false false (Tropic.Op.sub q3 q5 q4)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q26) q19
     (Tropic.Op.maxComp q3 q4 q6 q15) :); have q29 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q28) :); have q30 := (Tropic.Lin.plus _ _ _ _ _ q14 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))
     (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q9 q29) :); have q33 := (Tropic.Mag.weak _ _ _ _ _ _ q32 _ _ (Tropic.spot_intro q3 q8 2 q5 17 rfl rfl) (Classical.byContradiction q18) (@Tropic.Step.cmp_z q3 _ _ _ (@Iff.mp _ _ (@Iff.refl _) e))
     (Tropic.Mag.rootMark q3 (Scale.v g)) :); have q36 := (fun (q31 : Tropic.Promo q3 true q7 (max (Scale.R.val (μ fullP - μ emptyP) - 0) 0)) => have q34 := (Tropic.Mag.plus _ _ _ _ q33 _ (@Tropic.Mag.plus q3 q8 _ _
     (@Tropic.Mag.weak q3 q8 _ _ q5 _ (Tropic.spot_intro q3 q8 2 q5 17 rfl rfl) q7 _ (Tropic.spot_intro q3 q8 3 q7 17 rfl rfl) (Classical.byContradiction q26) q19 (@Tropic.Mag.twoMark q3 _)) _ (@Tropic.Mag.weak q3 q8 _ _ q7 _
     (Tropic.spot_intro q3 q8 3 q7 17 rfl rfl) _ _ (@Tropic.spot_intro q3 q8 7 _ 17 rfl rfl) (@Tropic.Step.promo_cmp q3 q7 _ _ q31) (@Tropic.Step.cmp_link q3 _ q5 q7 (Classical.byContradiction q26) q19) (@Tropic.Mag.twoMark q3 _))) :);
     have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q3 q8 7 _ 17 rfl rfl) _ _ q32 (@Iff.mp _ _ (@Iff.refl _) e) (@Tropic.Step.cmp_link q3 _ q7 _ (@Tropic.Step.promo_cmp q3 q7 _ _ q31) (@Tropic.Step.cmp_link q3 _ q5 q7
     (Classical.byContradiction q26) q19)) _ q34 (@Tropic.checked q3 q8 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q35 :) :); have q37 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q3 q8 7 _ 17 rfl rfl) q36 :);
     have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))) q37 (Tropic.Pack.spot (Nat.pow 17 6)) q38 :); have q43 := (fun (q40 : Tropic.Good q3 true true q7) => have q41 := (Tropic.Step.sign_zero _ q7
     (Tropic.Op.maxY q3 q4 q6) q40 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q26) q19 q41 :) :);
     (Tropic.Lin.finish q3 q8 true q7 true (Tropic.Pack.spot (Nat.pow 17 3)) (@Tropic.spot_intro _ _ 3 _ 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot
        (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 17 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))))))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.spot (Nat.pow 17 6)))) (Tropic.Lin.plus _ _ _ _ _ q30 _ q39) 0 (@Tropic.checked q3 q8 _ 17 rfl rfl) q43 :)
   exact Classical.byContradiction q45)

theorem ipred_telescope {G : Scale} [G.Small I]
    (μ : IPred I → G.R) (h : ∀ s i, i ∉ s → μ (plus i s) ≤ μ s)
    (hμ : Legal μ) :
    μ fullP ≤ μ emptyP := by
  have := ipred_telescope_thru (le_refl G) μ
    (fun s i hi => by (set_option backward.isDefEq.respectTransparency false in
                       have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                       let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                       let q4 := Scale.R.val (μ (plus i s)) - Scale.R.val (μ s)
                       let q5 := max q4 0
                       let q6 := Tropic.Step.zero q3
                       let q7 := Tropic.Op.sub q3 q5 q6
                       let q8 : (Tropic.Basis q3) := { base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q5 q4) fun h => q4) (Tropic.fork q3 2 (fun h => q5) (Tropic.fork q3 3 (fun h => q7) fun h => q6)) }
                       have q9 := Tropic.spot_intro q3 q8 0 (Tropic.Op.sub q3 q5 q4) 11 rfl rfl
                       have q10 := Tropic.Lin.radd _ _ _ _ q9 _ _ (Tropic.spot_intro q3 q8 1 q4 11 rfl rfl) _ _ (Tropic.spot_intro q3 q8 2 q5 11 rfl rfl) (Tropic.Op.subRow q3 q5 q4)
                       have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q8 3 q7 11 rfl rfl) _ _ (Tropic.spot_intro q3 q8 4 q6 11 rfl rfl) _ _ (Tropic.spot_intro q3 q8 2 q5 11 rfl rfl) (Tropic.Op.subRow q3 q5 q6)
                       have q12 := Tropic.Lin.rzPlus _ _ _ q10 _ (Tropic.Lin.rzNeg _ _ _ q11)
                       have q13 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q6)
                       have q14 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q3 q8 4 q6 11 rfl rfl) q13
                       have q15 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q12) (Tropic.Pack.spot (Nat.pow 11 4)) q14
                       have q16 := Tropic.Op.leSub q3 (Scale.R.val (μ (plus i s))) (Scale.R.val (μ s))
                       have q17 := Iff.mp (@RTrop.le G (μ (plus i s)) (μ s)) (h _ _ hi)
                       have q18 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q3 q8 1 q4 11 rfl rfl) (@Iff.mp _ (Tropic.Good q3 true true q4) q16 q17)
                       let q22 := Tropic.Step.one q3
                       have q26 := fun (q24 : Tropic.Good q3 false false q22) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q24)
                       have q28 := Tropic.Lin.ofGood _ _ false q5 false _ _ (Tropic.spot_intro q3 q8 4 q6 11 rfl rfl) rfl
                       have q32 := Tropic.checked q3 q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap
                         (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 2)) 1))) 11 rfl rfl
                       have q44 := fun (q1 : ¬AlmostLE (Scale.v G) (Scale.R.val (μ (plus i s))) (Scale.R.val (μ s))) => have q23 := (fun (q21 : ¬Tropic.Cmp q3 (Scale.v G) q22 q5) => q1 (@Iff.mpr _ _ (@Iff.refl _) q21) :);
                         have q27 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q23) q26 :); have q34 := (fun (q20 : ¬Tropic.Cmp q3 (Tropic.Step.two q3) q5 q7) => have q29 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                         (Tropic.spot_intro q3 q8 3 q7 11 rfl rfl) q20 :); have q30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 4)) q28 (Tropic.Pack.spot (Nat.pow 11 3)) q29 :); have q31 := (Tropic.Lin.plus _ _ _ _ _
                         (@Tropic.Lin.ofZero q3 q8 _ q5 _ (Tropic.Lin.rzNeg _ _ _ q11)) _ q30 :); (Tropic.Lin.finish q3 q8 false q5 false (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q3 q8 2 q5 11 rfl rfl) (Tropic.Pack.plus
                         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.spot
                         (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3)))) q31 0 q32 q27 :) :); have q36 := (fun (q19 : ¬Tropic.Good q3 false false (Tropic.Op.sub q3 q5 q4)) => Tropic.Step.cmp_link _ _ _ _
                         (Classical.byContradiction q34) q27 (Tropic.Op.maxComp q3 q4 q6 q19) :); have q37 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q36) :); have q38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                         (Tropic.Pack.spot (Nat.pow 11 1))) q18 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q9 q37) :); have q42 := (fun (q39 : Tropic.Good q3 true true q7) =>
                         have q40 := (Tropic.Step.sign_zero _ q7 (Tropic.Op.maxY q3 q4 q6) q39 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) q27 q40 :) :);
                         (Tropic.Lin.finish q3 q8 true q7 true (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro _ _ 3 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                            (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3))
                            (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Lin.plus _ _ _ _ _ q15 _ q38) 0 (@Tropic.checked q3 q8 _ 11 rfl rfl) q42 :)
                       exact Classical.byContradiction q44)) hμ
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
   let q4 := Scale.R.val (μ fullP)
   let q5 := Scale.R.val (μ emptyP)
   let q6 := max (q4 - q5) 0
   let q7 := Tropic.Op.sub q3 q4 q5
   let q8 : (Tropic.Basis q3) := { base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q6 q7) fun h => q7) (Tropic.fork q3 2 (fun h => q6) fun h => Tropic.Step.one q3) }
   have q9 := Tropic.spot_intro q3 q8 0 (Tropic.Op.sub q3 q6 q7) 7 rfl rfl
   have q10 := Tropic.Lin.radd _ _ _ _ q9 _ _ (Tropic.spot_intro q3 q8 1 q7 7 rfl rfl) _ _ (Tropic.spot_intro q3 q8 2 q6 7 rfl rfl) (Tropic.Op.subRow q3 q6 q7)
   have q11 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzNeg _ _ _ q10)
   have q13 := Tropic.spot_intro q3 q8 3 (Tropic.Step.one q3) 7 rfl rfl
   have q28 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v G) (Tropic.Step.one q3) q6) (@Iff.refl _) this
   have q34 := Tropic.Lin.ofGood _ _ true q7 false _ _ q9 (Tropic.Op.maxX q3 q7 (Tropic.Step.zero q3))
   have q40 := fun (q1 : ¬μ fullP ≤ μ emptyP) => have q17 := (fun (q14 : Tropic.Good q3 false false q7) => have q15 := (@Iff.mpr _ (Tropic.Good q3 true true q7) (Tropic.Op.leSub q3 q4 q5) (Tropic.Step.of_zero _ _ true q14) :); (q1 (Iff.mpr
     (@RTrop.le G (μ fullP) (μ emptyP)) q15) :) :); have q24 := (fun (q20 : q4 = q5) => have q21 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q3 q4 q5) q20) :); have q22 := (@Iff.mpr _ (Tropic.Good q3 true true q7)
     (Tropic.Op.leSub q3 q4 q5) q21 :); (q1 (Iff.mpr (@RTrop.le G (μ fullP) (μ emptyP)) q22) :) :); have q25 := (Tropic.Op.impApp _ _ (@Scale.R.gap G (μ fullP) (μ emptyP)) (Iff.mpr (Iff.refl (¬q4 = q5)) q24) :); have q27 := (fun
     (q19 : ¬Tropic.Cmp q3 (Scale.v G) (Tropic.Step.one q3) q7) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 (q4 - q5)) (@Iff.refl _) q25 (@Iff.mpr _ _ (@Iff.refl _) q19) :); have q29 := (Tropic.Mag.weak _ _ _ _ _ _ q13 _ _
     (Tropic.spot_intro q3 q8 1 q7 7 rfl rfl) (Classical.byContradiction q27) (Tropic.Step.cmp_z _ _ _ _ q28) (Tropic.Mag.rootMark q3 (Scale.v G)) :); have q32 := (fun (q12 : Tropic.Promo q3 true q7 q6) =>
     have q18 := (Tropic.Step.cmp_link _ (Tropic.Step.two q3) _ _ (Tropic.Step.promo_cmp _ _ _ _ q12) q17 :); have q30 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q3) _ _ (Tropic.spot_intro q3 q8 1 q7 7 rfl rfl) _ _
     (Tropic.spot_intro q3 q8 2 q6 7 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q12) q17 (Tropic.Mag.twoMark q3 (Scale.v G)) :); have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q8 2 q6 7 rfl rfl) _ _ q13 (@Iff.mp _ _
     (@Iff.refl _) this) q18 _ (Tropic.Mag.plus _ _ _ _ q29 _ q30) (@Tropic.checked q3 q8 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q31 :) :); have q33 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q3 q8 2 q6 7 rfl rfl) q32 :);
     have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q33 (Tropic.Pack.spot (Nat.pow 7 0)) q34 :); have q38 := (fun (q36 : Tropic.Good q3 true true q7) => have q37 := (Iff.mpr (@RTrop.le G (μ fullP)
     (μ emptyP)) (@Iff.mpr _ _ (Tropic.Op.leSub q3 q4 q5) q36) :); (q1 q37 :) :); (Tropic.Lin.finish q3 q8 true q7 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                     (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.spot (Nat.pow 7 0))))
                                                                                     (Tropic.Lin.plus _ _ _ _ _ q11 _ q35) 0 (@Tropic.checked q3 q8 _ 7 rfl rfl) q38 :)
   exact Classical.byContradiction q40)

end OAI.NumberTheory.RankCircuits.NSA
