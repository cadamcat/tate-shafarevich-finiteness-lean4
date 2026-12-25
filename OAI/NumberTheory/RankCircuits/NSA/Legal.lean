-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
import Mathlib.Data.Fintype.Lattice
import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import OAI.NumberTheory.RankCircuits.NSA.LegalRules

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter

/-!
# Internal operations at the legality interface
-/

section
variable {I : Obj.{u}}

def ISigma (A : I ⟶ᵢ fixed (Type v)) : Obj := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Type u) × ((delta% ρ.2) → Type v)) (fun ρ => Sigma (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => (delta% ρ.2) → Type v)
  (Arr I (fixed (Type v))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) A)

namespace ISigma
variable {A : I ⟶ᵢ fixed (Type v)}

def mk (i : I) (x : A i) : ISigma A := Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type u) × ((delta% ρ.2) → Type v)) × (delta% (delta% ρ.1).2)) × (delta% (delta% ρ.1).2) (delta% ρ.2)) (fun ρ => Sigma
  (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => ⟨(delta% (delta% ρ.1).2), (delta% ρ.2)⟩) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × ((delta% ρ.2) → Type v)) × (delta% (delta% ρ.1).2)) (fun ρ => (delta% (delta% ρ.1).2)
  (delta% ρ.2)) (ieval A i) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type u) × ((delta% ρ.2) → Type v)) (fun ρ => (delta% (delta% ρ.1).2)) I (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => (delta% ρ.2) → Type v) (Arr I (fixed
  (Type v))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) A) i) x) (ISigma A) (by
                                           (set_option backward.isDefEq.respectTransparency false in
                                            have q35 := fun (q1 : ShelfModel.Stage) => have q33 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q32 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → q2 (q4.run i))
                                              (q6 : Rep q4.stage i q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                              (Rep.reidx q3 q4) :); have q8 := (@Transfer.tr_std q4.stage (Type (v + 1)) (Type v) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _
                                              (fixed (Type v)) _ (fun i => Type v) q7 q8 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q30 := (fun (q11 : Reidx q4.stage)
                                              (q12 : (i : ShelfModel.Sample) → q2 (q4.run (q11.run i)) → Type v) (q13 : Rep q11.stage A q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _
                                              (fun i => q2 (q4.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q4) q11) :); have q15 := (@Transfer.tr_std q11.stage (Type (v + 1)) (Type v) :);
                                              have q16 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ (fixed (Type v)) _ (fun i => Type v) q14 q15 :); have q17 := (Transfer.Prog.models_push _
                                              (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed (Type v))) _ A _ q12 q16 q13 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ (fun i => q5 (q11.run i)) q17 (Rep.reidx q6 q11) :);
                                              have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed (Type v)) A i) _ q18 :); have q29 := (fun (q20 : Reidx q11.stage) (q21 : (i : ShelfModel.Sample) → q12 (q20.run i) (q5
                                              (q11.run (q20.run i)))) (q22 : Rep q20.stage x q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run (q11.run (q20.run i))))
                                              (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q20) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) (Arr I (fixed (Type v))) _ A _
                                              (fun i => q12 (q20.run i)) q23 (Rep.reidx q13 q20) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ (fun i => q5 (q11.run (q20.run i))) q24 (Rep.reidx
                                              (Rep.reidx q6 q11) q20) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ρ.2) (ieval A i) _ x _ q21 q25 q22 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                              Sigma ρ.2) _ _ q24 :); have q28 := (@Transfer.Prog.fits q20.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) × ρ.1.2) × ρ.1.2 ρ.2) (fun ρ => Sigma ρ.1.1.2) (fun ρ =>
                                              ⟨ρ.1.2, ρ.2⟩) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) × ρ.1.2) (fun ρ => ρ.1.2 ρ.2) (ieval A i) (Transfer.Prog.push
                                              ((ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) (fun ρ => ρ.1.2) I (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2 → Type v) (Arr I (fixed (Type v)))
                                              (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) A) i) x) (ISigma A) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q20.run i)))⟩, q12
                                              (q20.run i)⟩, q5 (q11.run (q20.run i))⟩, q21 i⟩) q26 q27 :); (Transfer.doneBase q20.stage _ q28 :) :); (Transfer.discharge _ _ (ieval A i) _ _ q19 q29 :) :); (Transfer.discharge _ _ (Arr I
                                              (fixed (Type v))) _ _ q10 q30 :) :); (Transfer.discharge _ _ _ _ _ q3 q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q33 :)
                                            exact Transfer.doneClose _ _ q35))
def fst (z : ISigma A) : I := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × ((delta% ρ.2) → Type v)) × Sigma (delta% ρ.2)) (fun ρ => (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => (delta% ρ.2).fst) (Transfer.Prog.push
  ((ρ : (_ : PUnit.{1}) × Type u) × ((delta% ρ.2) → Type v)) (fun ρ => Sigma (delta% ρ.2)) (ISigma A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => (delta% ρ.2) → Type v) (Arr I (fixed (Type v)))
  (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) A) z) I (by
                                  (set_option backward.isDefEq.respectTransparency false in
                                   have q25 := fun (q1 : ShelfModel.Stage) => have q23 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
                                     (Type u)) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ (fixed (Type v)) _ (fun i => Type v) q4
                                     (@Transfer.tr_std q1 (Type (v + 1)) (Type v)) :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q21 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2
                                     (q7.run i) → Type v) (q9 : Rep q7.stage A q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q7.run i))
                                     (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) (Arr I (fixed (Type v))) _ A _ q8 q10 q9 :);
                                     have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Sigma ρ.2) _ _ q11 :); have q20 := (fun (q13 : Reidx q7.stage) (q14 : (i : ShelfModel.Sample) → Sigma (q8 (q13.run i))) (q15 : Rep q13.stage z q14) =>
                                     have q16 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q7.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx
                                     (Rep.reidx q3 q7) q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) (Arr I (fixed (Type v))) _ A _ (fun i => q8 (q13.run i)) q16 (Rep.reidx q9 q13) :);
                                     have q18 := (Transfer.Prog.models_push _ (fun ρ => Sigma ρ.2) (ISigma A) _ z _ q14 q17 q15 :); have q19 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.fst) _ I _ q18 (Rep.reidx
                                     (Rep.reidx q3 q7) q13) :); (Transfer.doneBase q13.stage _ q19 :) :); (Transfer.discharge _ _ (ISigma A) _ _ q12 q20 :) :); (Transfer.discharge _ _ (Arr I (fixed (Type v))) _ _ q6 q21 :) :);
                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q23 :)
                                   exact Transfer.doneClose _ _ q25))
def snd (z : ISigma A) : A (fst z) := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × ((delta% ρ.2) → Type v)) × Sigma (delta% ρ.2)) (fun ρ => (delta% (delta% ρ.1).2) (delta% ρ.2).fst) (fun ρ => (delta% ρ.2).snd)
  (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type u) × ((delta% ρ.2) → Type v)) (fun ρ => Sigma (delta% ρ.2)) (ISigma A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => (delta% ρ.2) → Type v) (Arr I (fixed (Type v)))
  (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) A) z) (ieval A (fst z)) (by
                                          (set_option backward.isDefEq.respectTransparency false in
                                           let q10 := Arr I (fixed (Type v))
                                           have q43 := fun (q20 : ShelfModel.Stage) => have q41 := (fun (q21 : ShelfModel.Sample → Type u) (q22 : Rep q20 I q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type u)
                                             (GermKit.U.standard (Type u)) _ I _ q21 (@Transfer.Prog.models_empty q20) q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ (fixed
                                             (Type v)) _ (fun i => Type v) q23 (@Transfer.tr_std q20 (Type (v + 1)) (Type v)) :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q24 :); have q40 := (fun
                                             (q26 : Reidx q20) (q27 : (i : ShelfModel.Sample) → q21 (q26.run i) → Type v) (q28 : Rep q26.stage A q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
                                             (Type u)) _ I _ (fun i => q21 (q26.run i)) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx q22 q26) :); have q30 := (Transfer.Prog.models_push _ (fun ρ =>
                                             ρ.2 → Type v) q10 _ A _ q27 q29 q28 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Sigma ρ.2) _ _ q30 :); have q39 := (fun (q32 : Reidx q26.stage) (q33 : (i : ShelfModel.Sample) → Sigma
                                             (q27 (q32.run i))) (q34 : Rep q32.stage z q33) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q21 (q26.run (q32.run i)))
                                             (@Transfer.Prog.models_empty q32.stage) (Rep.reidx (Rep.reidx q22 q26) q32) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) q10 _ A _ (fun i => q27 (q32.run i)) q35
                                             (Rep.reidx q28 q32) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Sigma ρ.2) (ISigma A) _ z _ q33 q36 q34 :); have q38 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.2) (fun ρ =>
                                             ρ.2.fst) _ I _ q37 (Rep.reidx (Rep.reidx q22 q26) q32) :); (Transfer.doneBase q32.stage _ q38 :) :); (Transfer.discharge _ _ (ISigma A) _ _ q31 q39 :) :);
                                             (Transfer.discharge _ _ q10 _ _ q25 q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 (Type (u + 1)) (Type u)) q41 :)
                                           have q55 := fun (q1 : ShelfModel.Stage) => have q53 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
                                             (Type u)) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ (fixed (Type v)) _ (fun i =>
                                             Type v) q4 (@Transfer.tr_std q1 (Type (v + 1)) (Type v)) :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q52 := (fun (q7 : Reidx q1)
                                             (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → Type v) (q9 : Rep q7.stage A q8) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2
                                             (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) q10 _ A _ q8 q11 q9 :);
                                             have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Sigma ρ.2) _ _ q12 :); have q51 := (fun (q14 : Reidx q7.stage) (q15 : (i : ShelfModel.Sample) → Sigma (q8 (q14.run i)))
                                             (q16 : Rep q14.stage z q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q7.run (q14.run i)))
                                             (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx q3 q7) q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) q10 _ A _ (fun i => q8 (q14.run i)) q17
                                             (Rep.reidx q9 q14) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Sigma ρ.2) (ISigma A) _ z _ q15 q18 q16 :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _
                                             (Transfer.doneClose _ _ q43) _ q19 :); have q45 := (@Transfer.tr_std q14.stage (Type (v + 1)) (Type v) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard
                                             (Type (v + 1))) _ (fixed (Type v)) _ (fun i => Type v) q17 q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q10 _ A _ (fun i => q8 (q14.run i)) q46 (Rep.reidx q9 q14) :);
                                             have q48 := (@Transfer.Prog.models_push q14.stage ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type (v + 1)) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) I (Transfer.Prog.push
                                             ((_ : (_ : PUnit.{1}) × Type u) × Type (v + 1)) (fun ρ => ρ.1.2 → ρ.2) q10 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1)))
                                             (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) (fixed (Type v))) A) (fst z) (fun i => ⟨⟨⟨PUnit.unit, q2 (q7.run (q14.run i))⟩, Type v⟩, q8
                                             (q14.run i)⟩) (fun i => (q15 i).fst) q47 q44 :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed (Type v)) A (fst z)) _ q48 :); have q50 := (@Transfer.Prog.fits q14.stage
                                             ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) × Sigma ρ.2) (fun ρ => ρ.1.2 ρ.2.fst) (fun ρ => ρ.2.snd) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) (fun ρ =>
                                             Sigma ρ.2) (ISigma A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2 → Type v) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard
                                             (Type u)) Transfer.Prog.empty I) A) z) (ieval A (fst z)) (fun i => ⟨⟨⟨PUnit.unit, q2 (q7.run (q14.run i))⟩, q8 (q14.run i)⟩, q15 i⟩) q19 q49 :); (Transfer.doneBase q14.stage _ q50 :) :);
                                             (Transfer.discharge _ _ (ISigma A) _ _ q13 q51 :) :); (Transfer.discharge _ _ q10 _ _ q6 q52 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q53 :)
                                           exact Transfer.doneClose _ _ q55))

@[simp] theorem fst_mk (i : I) (x : A i) : fst (mk i x) = i := by (suffices q0 : ∀ {I : Type u} {A : I → Type v} (i : I) (x : A i), (Sigma.mk (β := A) i x).fst (β := A) = i from (by
                                                                      set_option backward.isDefEq.respectTransparency false in
                                                                      let q4 := GermKit.U.standard (Type u)
                                                                      let q11 := Arr I (fixed (Type v))
                                                                      have q47 := fun (q24 : ShelfModel.Stage) => have q45 := (fun (q25 : ShelfModel.Sample → Type u) (q26 : Rep q24 I q25) => have q27 := (Transfer.Prog.models_push _
                                                                        (fun ρ => Type u) q4 _ I _ q25 (@Transfer.Prog.models_empty q24) q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type
                                                                        (v + 1))) _ (fixed (Type v)) _ (fun i => Type v) q27 (@Transfer.tr_std q24 (Type (v + 1)) (Type v)) :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                        ρ.1.2 → ρ.2) _ _ q28 :); have q44 := (fun (q30 : Reidx q24) (q31 : (i : ShelfModel.Sample) → q25 (q30.run i) → Type v) (q32 : Rep q30.stage A q31) =>
                                                                        have q33 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q25 (q30.run i)) (@Transfer.Prog.models_empty q30.stage) (Rep.reidx q26 q30) :);
                                                                        have q34 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) q11 _ A _ q31 q33 q32 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Sigma ρ.2) _ _ q34 :);
                                                                        have q43 := (fun (q36 : Reidx q30.stage) (q37 : (i : ShelfModel.Sample) → Sigma (q31 (q36.run i))) (q38 : Rep q36.stage (mk i x) q37) =>
                                                                        have q39 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q25 (q30.run (q36.run i))) (@Transfer.Prog.models_empty q36.stage) (Rep.reidx
                                                                        (Rep.reidx q26 q30) q36) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) q11 _ A _ (fun i => q31 (q36.run i)) q39 (Rep.reidx q32 q36) :);
                                                                        have q41 := (Transfer.Prog.models_push _ (fun ρ => Sigma ρ.2) (ISigma A) _ (mk i x) _ q37 q40 q38 :); have q42 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.2) (fun ρ =>
                                                                        ρ.2.fst) _ I _ q41 (Rep.reidx (Rep.reidx q26 q30) q36) :); (Transfer.doneBase q36.stage _ q42 :) :); (Transfer.discharge _ _ (ISigma A) _ _ q35 q43 :) :);
                                                                        (Transfer.discharge _ _ q11 _ _ q29 q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24 (Type (u + 1)) (Type u)) q45 :)
                                                                      let q76 := Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2 → Type v) q11 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) q4 Transfer.Prog.empty I) A
                                                                      have q83 := fun (q48 : ShelfModel.Stage) => have q81 := (fun (q49 : ShelfModel.Sample → Type u) (q50 : Rep q48 I q49) => have q80 := (fun (q51 : Reidx q48)
                                                                        (q52 : (i : ShelfModel.Sample) → q49 (q51.run i)) (q53 : Rep q51.stage i q52) => have q54 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q49
                                                                        (q51.run i)) (@Transfer.Prog.models_empty q51.stage) (Rep.reidx q50 q51) :); have q55 := (@Transfer.tr_std q51.stage (Type (v + 1)) (Type v) :);
                                                                        have q56 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ (fixed (Type v)) _ (fun i => Type v) q54 q55 :);
                                                                        have q57 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q56 :); have q79 := (fun (q58 : Reidx q51.stage) (q59 : (i : ShelfModel.Sample) → q49 (q51.run
                                                                        (q58.run i)) → Type v) (q60 : Rep q58.stage A q59) => have q61 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q49 (q51.run (q58.run i)))
                                                                        (@Transfer.Prog.models_empty q58.stage) (Rep.reidx (Rep.reidx q50 q51) q58) :); have q62 := (@Transfer.tr_std q58.stage (Type (v + 1)) (Type v) :);
                                                                        have q63 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ (fixed (Type v)) _ (fun i => Type v) q61 q62 :);
                                                                        have q64 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ A _ q59 q63 q60 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ (fun i =>
                                                                        q52 (q58.run i)) q64 (Rep.reidx q53 q58) :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed (Type v)) A i) _ q65 :); have q78 := (fun
                                                                        (q67 : Reidx q58.stage) (q68 : (i : ShelfModel.Sample) → q59 (q67.run i) (q52 (q58.run (q67.run i)))) (q69 : Rep q67.stage x q68) => have q70 := (Rep.reidx (Rep.reidx
                                                                        (Rep.reidx q50 q51) q58) q67 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q49 (q51.run (q58.run (q67.run i))))
                                                                        (@Transfer.Prog.models_empty q67.stage) q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) q11 _ A _ (fun i => q59 (q67.run i)) q71
                                                                        (Rep.reidx q60 q67) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ (fun i => q52 (q58.run (q67.run i))) q72 (Rep.reidx
                                                                        (Rep.reidx q53 q58) q67) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ρ.2) (ieval A i) _ x _ q68 q73 q69 :); have q75 := (Transfer.Prog.rep_readType _
                                                                        (fun ρ => Sigma ρ.2) _ _ q72 :); have q77 := (@Transfer.Prog.fits q67.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) × ρ.1.2) × ρ.1.2 ρ.2) (fun ρ =>
                                                                        Sigma ρ.1.1.2) (fun ρ => ⟨ρ.1.2, ρ.2⟩) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) × ρ.1.2) (fun ρ => ρ.1.2 ρ.2) (ieval A i)
                                                                        (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) (fun ρ => ρ.1.2) I q76 i) x) (ISigma A) (fun i => ⟨⟨⟨⟨PUnit.unit, q49 (q51.run (q58.run
                                                                        (q67.run i)))⟩, q59 (q67.run i)⟩, q52 (q58.run (q67.run i))⟩, q68 i⟩) q74 q75 :); (Transfer.doneBase q67.stage _ q77 :) :); (Transfer.discharge _ _
                                                                        (ieval A i) _ _ q66 q78 :) :); (Transfer.discharge _ _ q11 _ _ q57 q79 :) :); (Transfer.discharge _ _ _ _ _ q50 q80 :) :);
                                                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q48 (Type (u + 1)) (Type u)) q81 :)
                                                                      have q102 := fun (q1 : ShelfModel.Stage) => have q100 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                        Type u) q4 _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ (fixed
                                                                        (Type v)) _ (fun i => Type v) q5 (@Transfer.tr_std q1 (Type (v + 1)) (Type v)) :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :);
                                                                        have q99 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → q2 (q8.run i) → Type v) (q10 : Rep q8.stage A q9) => have q97 := (fun (q12 : Reidx q8.stage)
                                                                        (q13 : (i : ShelfModel.Sample) → q2 (q8.run (q12.run i))) (q14 : Rep q12.stage i q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i =>
                                                                        q2 (q8.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q8) q12) :); have q16 := (@Transfer.tr_std q12.stage (Type (v + 1))
                                                                        (Type v) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ (fixed (Type v)) _ (fun i => Type v) q15 q16 :);
                                                                        have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ A _ (fun i => q9 (q12.run i)) q17 (Rep.reidx q10 q12) :); have q19 := (Transfer.Prog.models_push _
                                                                        (fun ρ => ρ.1.1.2) I _ i _ q13 q18 q14 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed (Type v)) A i) _ q19 :); have q96 := (fun
                                                                        (q21 : Reidx q12.stage) (q22 : (i : ShelfModel.Sample) → q9 (q12.run (q21.run i)) (q13 (q21.run i))) (q23 : Rep q21.stage x q22) =>
                                                                        have q84 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q2 (q8.run (q12.run (q21.run i)))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx
                                                                        (Rep.reidx (Rep.reidx q3 q8) q12) q21) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) q11 _ A _ (fun i => q9 (q12.run (q21.run i))) q84 (Rep.reidx
                                                                        (Rep.reidx q10 q12) q21) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ (fun i => q13 (q21.run i)) q85 (Rep.reidx q14 q21) :);
                                                                        have q87 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ρ.2) (ieval A i) _ x _ q22 q86 q23 :); have q88 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                        (Transfer.doneClose _ _ q83) _ q87 :); have q89 := (@Transfer.Prog.models_push q21.stage ((ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) (fun ρ => Sigma ρ.2)
                                                                        (ISigma A) q76 (mk i x) (fun i => ⟨⟨PUnit.unit, q2 (q8.run (q12.run (q21.run i)))⟩, q9 (q12.run (q21.run i))⟩) (fun i => ⟨q13 (q21.run i), q22 i⟩) q85 q88 :);
                                                                        have q90 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q47) _ q89 :); have q91 := (Transfer.tr_eq _ _ (fst (mk i x)) _ _ _ q90 (Rep.reidx q14 q21) :);
                                                                        have q94 := (fun (q92 : ShelfModel.Sample) => @q0 (q2 (q8.run (q12.run (q21.run q92)))) (q9 (q12.run (q21.run q92))) (q13 (q21.run q92)) (q22 q92) :);
                                                                        (Transfer.doneBase q21.stage _ (Transfer.finish _ _ q91 q94) :) :); (Transfer.discharge _ _ (ieval A i) _ _ q20 q96 :) :); (Transfer.discharge _ _ _ _ _
                                                                        (Rep.reidx q3 q8) q97 :) :); (Transfer.discharge _ _ q11 _ _ q7 q99 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q100 :)
                                                                      exact Transfer.doneClose _ _ q102); clear I A fst_mk i x; intro I A i x); rfl
@[simp] theorem eta (z : ISigma A) : mk (fst z) (snd z) = z := by (suffices q0 : ∀ {I : Type u} {A : I → Type v} (z : Sigma A), ⟨z.fst, z.snd⟩ = z from (by
                                                                      set_option backward.isDefEq.respectTransparency false in
                                                                      let q4 := GermKit.U.standard (Type u)
                                                                      let q6 := fixed (Type v)
                                                                      let q12 := Arr I q6
                                                                      let q19 := ISigma A
                                                                      let q26 := fst z
                                                                      let q43 := ieval A q26
                                                                      let q50 := Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2 → Type v) q12 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) q4 Transfer.Prog.empty I) A
                                                                      let q51 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) (fun ρ => ρ.1.2) I q50 q26
                                                                      have q58 := fun (q20 : ShelfModel.Stage) => have q56 := (fun (q21 : ShelfModel.Sample → Type u) (q22 : Rep q20 I q21) => have q55 := (fun (q23 : Reidx q20)
                                                                        (q24 : (i : ShelfModel.Sample) → q21 (q23.run i)) (q25 : Rep q23.stage q26 q24) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q21
                                                                        (q23.run i)) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx q22 q23) :); have q28 := (@Transfer.tr_std q23.stage (Type (v + 1)) (Type v) :);
                                                                        have q29 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q6 _ (fun i => Type v) q27 q28 :);
                                                                        have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q29 :); have q54 := (fun (q31 : Reidx q23.stage) (q32 : (i : ShelfModel.Sample) → q21 (q23.run
                                                                        (q31.run i)) → Type v) (q33 : Rep q31.stage A q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q21 (q23.run (q31.run i)))
                                                                        (@Transfer.Prog.models_empty q31.stage) (Rep.reidx (Rep.reidx q22 q23) q31) :); have q35 := (@Transfer.tr_std q31.stage (Type (v + 1)) (Type v) :);
                                                                        have q36 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q6 _ (fun i => Type v) q34 q35 :);
                                                                        have q37 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q12 _ A _ q32 q36 q33 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q26 _
                                                                        (fun i => q24 (q31.run i)) q37 (Rep.reidx q25 q31) :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q6 A q26) _ q38 :); have q53 := (fun
                                                                        (q40 : Reidx q31.stage) (q41 : (i : ShelfModel.Sample) → q32 (q40.run i) (q24 (q31.run (q40.run i)))) (q42 : Rep q40.stage (snd z) q41) => have q44 := (Rep.reidx
                                                                        (Rep.reidx (Rep.reidx q22 q23) q31) q40 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q21 (q23.run (q31.run (q40.run i))))
                                                                        (@Transfer.Prog.models_empty q40.stage) q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) q12 _ A _ (fun i => q32 (q40.run i)) q45
                                                                        (Rep.reidx q33 q40) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q26 _ (fun i => q24 (q31.run (q40.run i))) q46 (Rep.reidx
                                                                        (Rep.reidx q25 q31) q40) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ρ.2) q43 _ (snd z) _ q41 q47 q42 :); have q49 := (Transfer.Prog.rep_readType _
                                                                        (fun ρ => Sigma ρ.2) _ _ q46 :); have q52 := (@Transfer.Prog.fits q40.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) × ρ.1.2) × ρ.1.2 ρ.2) (fun ρ =>
                                                                        Sigma ρ.1.1.2) (fun ρ => ⟨ρ.1.2, ρ.2⟩) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) × ρ.1.2) (fun ρ => ρ.1.2 ρ.2) q43 q51 (snd z)) q19
                                                                        (fun i => ⟨⟨⟨⟨PUnit.unit, q21 (q23.run (q31.run (q40.run i)))⟩, q32 (q40.run i)⟩, q24 (q31.run (q40.run i))⟩, q41 i⟩) q48 q49 :);
                                                                        (Transfer.doneBase q40.stage _ q52 :) :); (Transfer.discharge _ _ q43 _ _ q39 q53 :) :); (Transfer.discharge _ _ q12 _ _ q30 q54 :) :);
                                                                        (Transfer.discharge _ _ _ _ _ q22 q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 (Type (u + 1)) (Type u)) q56 :)
                                                                      have q82 := fun (q59 : ShelfModel.Stage) => have q80 := (fun (q60 : ShelfModel.Sample → Type u) (q61 : Rep q59 I q60) => have q62 := (Transfer.Prog.models_push _
                                                                        (fun ρ => Type u) q4 _ I _ q60 (@Transfer.Prog.models_empty q59) q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type
                                                                        (v + 1))) _ q6 _ (fun i => Type v) q62 (@Transfer.tr_std q59 (Type (v + 1)) (Type v)) :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q63 :);
                                                                        have q79 := (fun (q65 : Reidx q59) (q66 : (i : ShelfModel.Sample) → q60 (q65.run i) → Type v) (q67 : Rep q65.stage A q66) => have q68 := (Transfer.Prog.models_push _
                                                                        (fun ρ => Type u) q4 _ I _ (fun i => q60 (q65.run i)) (@Transfer.Prog.models_empty q65.stage) (Rep.reidx q61 q65) :); have q69 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                        ρ.2 → Type v) q12 _ A _ q66 q68 q67 :); have q70 := (Transfer.Prog.rep_readType _ (fun ρ => Sigma ρ.2) _ _ q69 :); have q78 := (fun (q71 : Reidx q65.stage)
                                                                        (q72 : (i : ShelfModel.Sample) → Sigma (q66 (q71.run i))) (q73 : Rep q71.stage z q72) => have q74 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i =>
                                                                        q60 (q65.run (q71.run i))) (@Transfer.Prog.models_empty q71.stage) (Rep.reidx (Rep.reidx q61 q65) q71) :); have q75 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                        ρ.2 → Type v) q12 _ A _ (fun i => q66 (q71.run i)) q74 (Rep.reidx q67 q71) :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Sigma ρ.2) q19 _ z _ q72 q75 q73 :);
                                                                        have q77 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.fst) _ I _ q76 (Rep.reidx (Rep.reidx q61 q65) q71) :); (Transfer.doneBase q71.stage _ q77 :) :);
                                                                        (Transfer.discharge _ _ q19 _ _ q70 q78 :) :); (Transfer.discharge _ _ q12 _ _ q64 q79 :) :);
                                                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q59 (Type (u + 1)) (Type u)) q80 :)
                                                                      have q117 := fun (q88 : ShelfModel.Stage) => have q115 := (fun (q89 : ShelfModel.Sample → Type u) (q90 : Rep q88 I q89) => have q91 := (Transfer.Prog.models_push _
                                                                        (fun ρ => Type u) q4 _ I _ q89 (@Transfer.Prog.models_empty q88) q90 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type
                                                                        (v + 1))) _ q6 _ (fun i => Type v) q91 (@Transfer.tr_std q88 (Type (v + 1)) (Type v)) :); have q93 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q92 :);
                                                                        have q114 := (fun (q94 : Reidx q88) (q95 : (i : ShelfModel.Sample) → q89 (q94.run i) → Type v) (q96 : Rep q94.stage A q95) => have q97 := (Transfer.Prog.models_push _
                                                                        (fun ρ => Type u) q4 _ I _ (fun i => q89 (q94.run i)) (@Transfer.Prog.models_empty q94.stage) (Rep.reidx q90 q94) :); have q98 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                        ρ.2 → Type v) q12 _ A _ q95 q97 q96 :); have q99 := (Transfer.Prog.rep_readType _ (fun ρ => Sigma ρ.2) _ _ q98 :); have q113 := (fun (q100 : Reidx q94.stage)
                                                                        (q101 : (i : ShelfModel.Sample) → Sigma (q95 (q100.run i))) (q102 : Rep q100.stage z q101) => have q103 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _
                                                                        (fun i => q89 (q94.run (q100.run i))) (@Transfer.Prog.models_empty q100.stage) (Rep.reidx (Rep.reidx q90 q94) q100) :); have q104 := (Transfer.Prog.models_push _
                                                                        (fun ρ => ρ.2 → Type v) q12 _ A _ (fun i => q95 (q100.run i)) q103 (Rep.reidx q96 q100) :); have q105 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                        Sigma ρ.2) q19 _ z _ q101 q104 q102 :); have q106 := (@Transfer.tr_std q100.stage (Type (v + 1)) (Type v) :); have q107 := (Transfer.Prog.models_push _ (fun ρ => Type
                                                                        (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q6 _ (fun i => Type v) q103 q106 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q12 _ A _ (fun i =>
                                                                        q95 (q100.run i)) q107 (Rep.reidx q96 q100) :); have q109 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q82) _ q105 :);
                                                                        have q110 := (@Transfer.Prog.models_push q100.stage ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type (v + 1)) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) I (Transfer.Prog.push
                                                                        ((_ : (_ : PUnit.{1}) × Type u) × Type (v + 1)) (fun ρ => ρ.1.2 → ρ.2) q12 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type (v + 1)) (GermKit.U.standard
                                                                        (Type (v + 1))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) q4 Transfer.Prog.empty I) q6) A) q26 (fun i => ⟨⟨⟨PUnit.unit, q89 (q94.run (q100.run i))⟩, Type v⟩, q95
                                                                        (q100.run i)⟩) (fun i => (q101 i).fst) q108 q109 :); have q111 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q6 A q26) _ q110 :);
                                                                        have q112 := (@Transfer.Prog.fits q100.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) × Sigma ρ.2) (fun ρ => ρ.1.2 ρ.2.fst) (fun ρ => ρ.2.snd)
                                                                        (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) (fun ρ => Sigma ρ.2) q19 q50 z) q43 (fun i => ⟨⟨⟨PUnit.unit, q89 (q94.run (q100.run i))⟩, q95
                                                                        (q100.run i)⟩, q101 i⟩) q105 q111 :); (Transfer.doneBase q100.stage _ q112 :) :); (Transfer.discharge _ _ q19 _ _ q99 q113 :) :);
                                                                        (Transfer.discharge _ _ q12 _ _ q93 q114 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q88 (Type (u + 1)) (Type u)) q115 :)
                                                                      have q130 := fun (q1 : ShelfModel.Stage) => have q128 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                        Type u) q4 _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q6 _
                                                                        (fun i => Type v) q5 (@Transfer.tr_std q1 (Type (v + 1)) (Type v)) :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q127 := (fun
                                                                        (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) → Type v) (q11 : Rep q9.stage A q10) => have q13 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                        Type u) q4 _ I _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q14 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                        ρ.2 → Type v) q12 _ A _ q10 q13 q11 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Sigma ρ.2) _ _ q14 :); have q126 := (fun (q16 : Reidx q9.stage)
                                                                        (q17 : (i : ShelfModel.Sample) → Sigma (q10 (q16.run i))) (q18 : Rep q16.stage z q17) => have q83 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i =>
                                                                        q2 (q9.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q3 q9) q16) :); have q84 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                        ρ.2 → Type v) q12 _ A _ (fun i => q10 (q16.run i)) q83 (Rep.reidx q11 q16) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Sigma ρ.2) q19 _ z _ q17 q84 q18 :);
                                                                        have q86 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q82) _ q85 :); have q87 := (@Transfer.Prog.models_push q16.stage
                                                                        ((ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) (fun ρ => ρ.1.2) I q50 q26 (fun i => ⟨⟨PUnit.unit, q2 (q9.run (q16.run i))⟩, q10 (q16.run i)⟩) (fun i =>
                                                                        (q17 i).fst) q84 q86 :); have q118 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q117) _ q85 :); have q119 := (@Transfer.Prog.models_push q16.stage
                                                                        ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) × ρ.1.2) (fun ρ => ρ.1.2 ρ.2) q43 q51 (snd z) (fun i => ⟨⟨⟨PUnit.unit, q2 (q9.run (q16.run i))⟩, q10
                                                                        (q16.run i)⟩, (q17 i).fst⟩) (fun i => (q17 i).snd) q87 q118 :); have q120 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q58) _ q119 :);
                                                                        have q121 := (Transfer.tr_eq _ _ (mk q26 (snd z)) _ _ _ q120 q18 :); have q124 := (fun (q122 : ShelfModel.Sample) => @q0 (q2 (q9.run (q16.run q122))) (q10
                                                                        (q16.run q122)) (q17 q122) :); (Transfer.doneBase q16.stage _ (Transfer.finish _ _ q121 q124) :) :); (Transfer.discharge _ _ q19 _ _ q15 q126 :) :);
                                                                        (Transfer.discharge _ _ q12 _ _ q8 q127 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q128 :)
                                                                      exact Transfer.doneClose _ _ q130); clear I A eta z; intro I A z); rfl

theorem mk_inj {i j : I} {x : A i} {y : A j} (h : mk i x = mk j y) :
    (⟨i,x⟩ : Σ k, Obj.El (A k)) = ⟨j,y⟩ := by
  have hij : i = j := by simpa using congrArg fst h
  subst j
  congr
  (suffices q0 : ∀ {I : Type u} {A : I → Type v} {i : I} {x y : A i}, Sigma.mk (β := A) i x = Sigma.mk (β := A) i y → x = y from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard (Type u)
      let q6 := fixed (Type v)
      let q12 := Arr I q6
      let q25 := ieval A i
      let q63 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) (fun ρ => ρ.1.2) I (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2 → Type v) q12 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type u) q4 Transfer.Prog.empty I) A) i
      have q70 := fun (q35 : ShelfModel.Stage) => have q68 := (fun (q36 : ShelfModel.Sample → Type u) (q37 : Rep q35 I q36) => have q67 := (fun (q38 : Reidx q35) (q39 : (i : ShelfModel.Sample) → q36 (q38.run i))
        (q40 : Rep q38.stage i q39) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q36 (q38.run i)) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx q37 q38) :); have q42 := (@Transfer.tr_std q38.stage
        (Type (v + 1)) (Type v) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q6 _ (fun i => Type v) q41 q42 :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q43 :); have q66 := (fun (q45 : Reidx q38.stage) (q46 : (i : ShelfModel.Sample) → q36 (q38.run (q45.run i)) → Type v) (q47 : Rep q45.stage A q46) => have q48 := (Transfer.Prog.models_push _ (fun ρ =>
        Type u) q4 _ I _ (fun i => q36 (q38.run (q45.run i))) (@Transfer.Prog.models_empty q45.stage) (Rep.reidx (Rep.reidx q37 q38) q45) :); have q49 := (@Transfer.tr_std q45.stage (Type (v + 1)) (Type v) :);
        have q50 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q6 _ (fun i => Type v) q48 q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q12 _ A _ q46 q50 q47 :);
        have q52 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ (fun i => q39 (q45.run i)) q51 (Rep.reidx q40 q45) :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q6 A i) _ q52 :); have q65 := (fun
        (q54 : Reidx q45.stage) (q55 : (i : ShelfModel.Sample) → q46 (q54.run i) (q39 (q45.run (q54.run i)))) (q56 : Rep q54.stage x q55) => have q57 := (Rep.reidx (Rep.reidx (Rep.reidx q37 q38) q45) q54 :);
        have q58 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q36 (q38.run (q45.run (q54.run i)))) (@Transfer.Prog.models_empty q54.stage) q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.2 → Type v) q12 _ A _ (fun i => q46 (q54.run i)) q58 (Rep.reidx q47 q54) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ (fun i => q39 (q45.run (q54.run i))) q59 (Rep.reidx (Rep.reidx q40 q45) q54) :);
        have q61 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ρ.2) q25 _ x _ q55 q60 q56 :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ => Sigma ρ.2) _ _ q59 :); have q64 := (@Transfer.Prog.fits q54.stage
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) × ρ.1.2) × ρ.1.2 ρ.2) (fun ρ => Sigma ρ.1.1.2) (fun ρ => ⟨ρ.1.2, ρ.2⟩) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) × ρ.1.2) (fun ρ =>
        ρ.1.2 ρ.2) q25 q63 x) (ISigma A) (fun i => ⟨⟨⟨⟨PUnit.unit, q36 (q38.run (q45.run (q54.run i)))⟩, q46 (q54.run i)⟩, q39 (q45.run (q54.run i))⟩, q55 i⟩) q61 q62 :); (Transfer.doneBase q54.stage _ q64 :) :);
        (Transfer.discharge _ _ q25 _ _ q53 q65 :) :); (Transfer.discharge _ _ q12 _ _ q44 q66 :) :); (Transfer.discharge _ _ _ _ _ q37 q67 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q35 (Type (u + 1)) (Type u)) q68 :)
      have q112 := fun (q78 : ShelfModel.Stage) => have q110 := (fun (q79 : ShelfModel.Sample → Type u) (q80 : Rep q78 I q79) => have q109 := (fun (q81 : Reidx q78) (q82 : (i : ShelfModel.Sample) → q79 (q81.run i))
        (q83 : Rep q81.stage i q82) => have q84 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q79 (q81.run i)) (@Transfer.Prog.models_empty q81.stage) (Rep.reidx q80 q81) :); have q85 := (@Transfer.tr_std q81.stage
        (Type (v + 1)) (Type v) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q6 _ (fun i => Type v) q84 q85 :); have q87 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q86 :); have q108 := (fun (q88 : Reidx q81.stage) (q89 : (i : ShelfModel.Sample) → q79 (q81.run (q88.run i)) → Type v) (q90 : Rep q88.stage A q89) => have q91 := (Transfer.Prog.models_push _ (fun ρ =>
        Type u) q4 _ I _ (fun i => q79 (q81.run (q88.run i))) (@Transfer.Prog.models_empty q88.stage) (Rep.reidx (Rep.reidx q80 q81) q88) :); have q92 := (@Transfer.tr_std q88.stage (Type (v + 1)) (Type v) :);
        have q93 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q6 _ (fun i => Type v) q91 q92 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q12 _ A _ q89 q93 q90 :);
        have q95 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ (fun i => q82 (q88.run i)) q94 (Rep.reidx q83 q88) :); have q96 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q6 A i) _ q95 :); have q107 := (fun
        (q97 : Reidx q88.stage) (q98 : (i : ShelfModel.Sample) → q89 (q97.run i) (q82 (q88.run (q97.run i)))) (q99 : Rep q97.stage y q98) => have q100 := (Rep.reidx (Rep.reidx (Rep.reidx q80 q81) q88) q97 :);
        have q101 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q79 (q81.run (q88.run (q97.run i)))) (@Transfer.Prog.models_empty q97.stage) q100 :); have q102 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.2 → Type v) q12 _ A _ (fun i => q89 (q97.run i)) q101 (Rep.reidx q90 q97) :); have q103 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ (fun i => q82 (q88.run (q97.run i))) q102 (Rep.reidx (Rep.reidx q83 q88) q97) :);
        have q104 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ρ.2) q25 _ y _ q98 q103 q99 :); have q105 := (Transfer.Prog.rep_readType _ (fun ρ => Sigma ρ.2) _ _ q102 :); have q106 := (@Transfer.Prog.fits q97.stage
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) × ρ.1.2) × ρ.1.2 ρ.2) (fun ρ => Sigma ρ.1.1.2) (fun ρ => ⟨ρ.1.2, ρ.2⟩) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) × ρ.1.2) (fun ρ =>
        ρ.1.2 ρ.2) q25 q63 y) (ISigma A) (fun i => ⟨⟨⟨⟨PUnit.unit, q79 (q81.run (q88.run (q97.run i)))⟩, q89 (q97.run i)⟩, q82 (q88.run (q97.run i))⟩, q98 i⟩) q104 q105 :); (Transfer.doneBase q97.stage _ q106 :) :);
        (Transfer.discharge _ _ q25 _ _ q96 q107 :) :); (Transfer.discharge _ _ q12 _ _ q87 q108 :) :); (Transfer.discharge _ _ _ _ _ q80 q109 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q78 (Type (u + 1)) (Type u)) q110 :)
      have q127 := fun (q1 : ShelfModel.Stage) => have q125 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q7 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q6 _ (fun i => Type v) q5 (@Transfer.tr_std q1 (Type (v + 1)) (Type v)) :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q7 :); have q124 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) → Type v) (q11 : Rep q9.stage A q10) => have q122 := (fun (q13 : Reidx q9.stage) (q14 : (i : ShelfModel.Sample) → q2 (q9.run
        (q13.run i))) (q15 : Rep q13.stage i q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q2 (q9.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q9) q13) :);
        have q17 := (@Transfer.tr_std q13.stage (Type (v + 1)) (Type v) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q6 _ (fun i => Type v) q16 q17 :);
        have q19 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q12 _ A _ (fun i => q10 (q13.run i)) q18 (Rep.reidx q11 q13) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ q14 q19 q15 :);
        have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q6 A i) _ q20 :); have q121 := (fun (q22 : Reidx q13.stage) (q23 : (i : ShelfModel.Sample) → q10 (q13.run (q22.run i)) (q14 (q22.run i)))
        (q24 : Rep q22.stage x q23) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q2 (q9.run (q13.run (q22.run i)))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q9) q13) q22) :); have q27 := (@Transfer.tr_std q22.stage (Type (v + 1)) (Type v) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q6 _ (fun i =>
        Type v) q26 q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q12 _ A _ (fun i => q10 (q13.run (q22.run i))) q28 (Rep.reidx (Rep.reidx q11 q13) q22) :); have q30 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) I _ i _ (fun i => q14 (q22.run i)) q29 (Rep.reidx q15 q22) :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q6 A i) _ q30 :); have q120 := (fun (q32 : Reidx q22.stage)
        (q33 : (i : ShelfModel.Sample) → q10 (q13.run (q22.run (q32.run i))) (q14 (q22.run (q32.run i)))) (q34 : Rep q32.stage y q33) => have q71 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q13) q22) q32 :);
        have q72 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q2 (q9.run (q13.run (q22.run (q32.run i))))) (@Transfer.Prog.models_empty q32.stage) q71 :); have q73 := (Rep.reidx (Rep.reidx
        (Rep.reidx q11 q13) q22) q32 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) q12 _ A _ (fun i => q10 (q13.run (q22.run (q32.run i)))) q72 q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _
        (fun i => q14 (q22.run (q32.run i))) q74 (Rep.reidx (Rep.reidx q15 q22) q32) :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ρ.2) q25 _ x _ (fun i => q23 (q32.run i)) q75 (@Rep.reidx _ q25 _ x q23 q24 q32) :);
        have q77 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q70) _ q76 :); have q113 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q112) _ (@Transfer.Prog.models_push _ _ _ q25 q63 y _ q33 q75 q34) :);
        have q114 := (Transfer.tr_eq _ _ (mk i x) (mk i y) _ _ q77 q113 :); have q119 := (fun (q115 : Reidx q32.stage) (q116 : ∀ (i : ShelfModel.Sample), Eq (α := Sigma.{u, v} (α := q2 (q9.run (q13.run (q22.run (q32.run (q115.run i))))))
        (q10 (q13.run (q22.run (q32.run (q115.run i)))))) (Sigma.mk (β := q10 (q13.run (q22.run (q32.run (q115.run i))))) (q14 (q22.run (q32.run (q115.run i)))) (q23 (q32.run (q115.run i)))) (Sigma.mk (β := q10 (q13.run (q22.run (q32.run
        (q115.run i))))) (q14 (q22.run (q32.run (q115.run i)))) (q33 (q115.run i)))) => have q118 := (Transfer.finish _ _ (@Transfer.tr_eq _ q25 _ x y _ _ (@Rep.reidx _ q25 _ x _ (@Rep.reidx _ q25 _ x q23 q24 q32) q115)
        (@Rep.reidx _ q25 _ y q33 q34 q115)) (fun (q117 : ShelfModel.Sample) => q0 (q116 q117)) :); (Transfer.doneBase q115.stage _ q118 :) :); (Transfer.dischargeProof _ _ _ h _ q114 q119 :) :);
        (Transfer.discharge _ _ q25 _ _ q31 q120 :) :); (Transfer.discharge _ _ q25 _ _ q21 q121 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q9) q122 :) :); (Transfer.discharge _ _ q12 _ _ q8 q124 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q125 :)
      exact Transfer.doneClose _ _ q127); clear I A mk_inj i x y h; intro I A i x y h)
  exact eq_of_heq (Sigma.mk.inj h).2

theorem apply_mk {β : Sort w} (f : (i : I) → A i → β) (i : I) (x : A i) :
    f (fst (mk i x)) (snd (mk i x)) = f i x :=
  congrArg (fun p : Σ k, Obj.El (A k) => f p.1 p.2) (mk_inj (eta _))

end ISigma
end


section
variable {A : Obj.{u}} {B : Obj.{v}}

theorem arr_nonempty (f : A → B) : Nonempty (A ⟶ᵢ B) := by
  by_cases h : Nonempty A
  · exact ⟨iconst _ (f h.some)⟩
  · (suffices q0 : ∀ {A : Type u}, ¬Nonempty A → ∀ {B : Type v}, Nonempty (A → B) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 A q2) => have q4 := (Transfer.tr_not _ _ (Transfer.tr_nonempty _ _ q3) :); have q17 := (fun (q5 : Reidx q1)
          (q6 : ∀ (i : ShelfModel.Sample), ¬Nonempty (q2 (q5.run i))) => have q7 := (@Transfer.tr_std q5.stage (Type (v + 1)) (Type v) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _
          (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q16 := (fun (q8 : ShelfModel.Sample → Type v) (q9 : Rep q5.stage B q8) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type v)
          (GermKit.U.standard (Type v)) _ B _ q8 q10 q9 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q14 := (fun (q13 : ShelfModel.Sample) => @q0 _ (q6 q13) (q8 q13) :);
          have q15 := (Transfer.finish _ _ (Transfer.tr_nonempty (Arr A B) _ q12) q14 :); (Transfer.doneBase q5.stage _ q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ q7 q16 :) :); (Transfer.dischargeProof _ _ _ h _ q4 q17 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q18 :)
        exact Transfer.doneClose _ _ q20); clear A B arr_nonempty f h; intro A h B)
    exact ⟨fun x => (h ⟨x⟩).elim⟩

/-- Pack a function on internal types as an internal map.
Junk if the function isn't internal. -/
def ipack (f : A → B) : A ⟶ᵢ B := by
  classical
  exact if h : IsInternal f then h.choose else (arr_nonempty f).some

theorem ipack_apply_of_internal {f : A → B} (h : IsInternal f) (a : A) :
    ipack f a = f a := by
  unfold ipack
  rw [dif_pos h]
  exact (congrFun h.choose_spec a).symm

theorem ipack_apply [Testable A] {f : A → B} (h : Legal f) (a : A) :
    ipack f a = f a :=
  ipack_apply_of_internal h.internal _

end


section
variable {I : Probe} {A : I ⟶ᵢ fixed (Type u)}

set_option maxHeartbeats 4000000 in
def unboxMap (g : ISigma A ⟶ᵢ Dyn.{v}) (i : I) (B : Obj.{v})
    (h : ∀ x : A i, ∃ y : B, g (ISigma.mk i x) = ibox y) :
    A i ⟶ᵢ B :=
  Transfer.Prog.read { ρ : (ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Type 3) × ((delta% ρ.2) → Type u)) × (delta% (delta% ρ.1).2)) × Type v) × (Sigma
                         (delta% (delta% (delta% ρ.1).1).2) → GermKit.D) // ∀ (x : (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2)), ∃ (y : (delta% (delta% ρ.1).2)), (delta% ρ.2)
                         ⟨(delta% (delta% (delta% ρ.1).1).2), x⟩ = { type := (delta% (delta% ρ.1).2), val := y } } (fun
    (ρ : { ρ : (ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Type 3) × ((delta% ρ.2) → Type u)) × (delta% (delta% ρ.1).2)) × Type v) × (Sigma (delta% (delta% (delta% ρ.1).1).2) → GermKit.D) // ∀ (x : (delta% (delta% (delta% (delta% ρ.1).1).1).2)
             (delta% (delta% (delta% ρ.1).1).2)), ∃ (y : (delta% (delta% ρ.1).2)), (delta% ρ.2) ⟨(delta% (delta% (delta% ρ.1).1).2), x⟩ = { type := (delta% (delta% ρ.1).2), val := y } }) =>
    (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2) → (delta% (delta% (delta% ρ.1).1).2)) (fun
    (ρ : { ρ : (ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Type 3) × ((delta% ρ.2) → Type u)) × (delta% (delta% ρ.1).2)) × Type v) × (Sigma (delta% (delta% (delta% ρ.1).1).2) → GermKit.D) // ∀ (x : (delta% (delta% (delta% (delta% ρ.1).1).1).2)
             (delta% (delta% (delta% ρ.1).1).2)), ∃ (y : (delta% (delta% ρ.1).2)), (delta% ρ.2) ⟨(delta% (delta% (delta% ρ.1).1).2), x⟩ = { type := (delta% (delta% ρ.1).2), val := y } })
    (x : (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2)) => Exists.choose (((fun hpb0 hpb1 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact @Subtype.property (@Sigma.{max (max (max 4 3 (u + 1)) 3) (v + 1), max (max 3 u) (v + 1)} (@Sigma.{max (max 4 3 (u + 1)) 3, v + 1} (@Sigma.{max 4 3 (u + 1), 3} (@Sigma.{4, max 3 (u + 1)} (@Sigma.{0, 4} PUnit.{1} fun
         (ρ : PUnit.{1}) => Type 3) fun (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) => ρ.2 → Type u) fun (ρ : @Sigma.{4, max 3 (u + 1)} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun
         (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) => ρ.2 → Type u) => ρ.1.2) fun (ρ : @Sigma.{max 4 3 (u + 1), 3} (@Sigma.{4, max 3 (u + 1)} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun
         (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) => ρ.2 → Type u) fun (ρ : @Sigma.{4, max 3 (u + 1)} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) =>
         Type 3) => ρ.2 → Type u) => ρ.1.2) => Type v) fun (ρ : @Sigma.{max (max 4 3 (u + 1)) 3, v + 1} (@Sigma.{max 4 3 (u + 1), 3} (@Sigma.{4, max 3 (u + 1)} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun
         (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) => ρ.2 → Type u) fun (ρ : @Sigma.{4, max 3 (u + 1)} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) =>
         Type 3) => ρ.2 → Type u) => ρ.1.2) fun (ρ : @Sigma.{max 4 3 (u + 1), 3} (@Sigma.{4, max 3 (u + 1)} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) =>
         ρ.2 → Type u) fun (ρ : @Sigma.{4, max 3 (u + 1)} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) => ρ.2 → Type u) => ρ.1.2) => Type v) =>
         @Sigma.{3, u} ρ.1.1.1.2 ρ.1.1.2 → GermKit.D.{v}) (fun ρ => ∀ (x : ρ.1.1.1.2 ρ.1.1.2), ∃ y, ρ.2
         ⟨ρ.1.1.2, x⟩ = { type := ρ.1.2, val := y }) hpb0 hpb1))) : ∀ (ρ : { ρ : (ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Type 3) × ((delta% ρ.2) → Type u)) × (delta% (delta% ρ.1).2)) × Type v) × (Sigma (delta% (delta% (delta% ρ.1).1).2) → GermKit.D) // ∀ (x : (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2)), ∃ (y : (delta% (delta% ρ.1).2)), (delta% ρ.2) ⟨(delta% (delta% (delta% ρ.1).1).2), x⟩ = { type := (delta% (delta% ρ.1).2), val := y } }) (x : (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2)), ∃ (y : (delta% (delta% (delta% ρ.1).1).2)), (delta% (delta% ρ.1).2) ⟨(delta% (delta% (delta% (delta% ρ.1).1).1).2), x⟩ = { type := (delta% (delta% (delta% ρ.1).1).2), val := y }) ρ x)) (Transfer.Prog.assumeProof ((ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Type 3) × ((delta% ρ.2) → Type u)) × (delta% (delta% ρ.1).2)) × Type v) × (Sigma (delta% (delta% (delta% ρ.1).1).2) → GermKit.D)) (fun (ρ : (ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Type 3) × ((delta% ρ.2) → Type u)) × (delta% (delta% ρ.1).2)) × Type v) × (Sigma (delta% (delta% (delta% ρ.1).1).2) → GermKit.D)) => ∀ (x : (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2)), ∃ (y : (delta% (delta% ρ.1).2)), (delta% ρ.2) ⟨(delta% (delta% (delta% ρ.1).1).2), x⟩ = { type := (delta% (delta% ρ.1).2), val := y }) (∀ (x : Obj.El (ieval A i)), ∃ (y : Obj.El B), ieval g (ISigma.mk i x) = ibox y) (Transfer.Prog.push ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Type 3) × ((delta% ρ.2) → Type u)) × (delta% (delta% ρ.1).2)) × Type v) (fun (ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Type 3) × ((delta% ρ.2) → Type u)) × (delta% (delta% ρ.1).2)) × Type v) => Sigma (delta% (delta% (delta% ρ.1).1).2) → GermKit.D) (Arr (ISigma A) Dyn) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Type 3) × ((delta% ρ.2) → Type u)) × (delta% (delta% ρ.1).2)) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type 3) × ((delta% ρ.2) → Type u)) × (delta% (delta% ρ.1).2)) => Type v) (GermKit.U.standard (Type v)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type 3) × ((delta% ρ.2) → Type u)) (fun (ρ : (ρ : (_ : PUnit.{1}) × Type 3) × ((delta% ρ.2) → Type u)) => (delta% (delta% ρ.1).2)) I.obj (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3) (fun (ρ : (_ : PUnit.{1}) × Type 3) => (delta% ρ.2) → Type u) (Arr I.obj (fixed (Type u))) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty (delta% I.1)) A) i) B) g) h) (Arr (ieval A i) B) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q10 := Arr I.obj (fixed (Type u))
       let q20 := ISigma A
       let q35 := ieval A i
       have q129 := fun (q1 : ShelfModel.Stage) => have q127 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 I.obj q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I.obj _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type (u + 1)) (GermKit.U.standard (Type (u + 1))) _ (fixed (Type u)) _ (fun i => Type u) q4 (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) :);
         have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q126 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → Type u) (q9 : Rep q7.stage A q8) => have q124 := (fun
         (q11 : Reidx q7.stage) (q12 : (i : ShelfModel.Sample) → q2 (q7.run (q11.run i))) (q13 : Rep q11.stage i q12) => have q14 := (@Transfer.tr_std q11.stage (Type (v + 1)) (Type v) :); have q17 := (Transfer.Prog.models_push _ (fun ρ =>
         Type 3) (GermKit.U.standard (Type 3)) _ I.obj _ (fun i => q2 (q7.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q7) q11) :); have q18 := (Transfer.Prog.models_push _ (fun ρ =>
         ρ.2 → Type u) q10 _ A _ (fun i => q8 (q11.run i)) q17 (Rep.reidx q9 q11) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Sigma ρ.2) _ _ q18 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type (max u 3))
         (GermKit.U.standard (Type (max u 3))) _ q20 _ (fun i => Sigma (q8 (q11.run i))) (@Transfer.Prog.models_empty q11.stage) q19 :); have q22 := (@Transfer.tr_std q11.stage (Type (v + 1)) GermKit.D :);
         have q23 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ Dyn _ (fun i => GermKit.D) q21 q22 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q23 :);
         have q123 := (fun (q15 : ShelfModel.Sample → Type v) (q16 : Rep q11.stage B q15) => have q121 := (fun (q25 : Reidx q11.stage) (q26 : (i : ShelfModel.Sample) → @Sigma.{3, u} (q2 (@Reidx.run q1 q7 (@Reidx.run (@Reidx.stage q1 q7) q11
         (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q7) q11) q25 i)))) (q8 (@Reidx.run (@Reidx.stage q1 q7) q11 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q7) q11) q25 i))) → GermKit.D.{v}) (q27 : Rep q25.stage g q26) =>
         have q28 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I.obj _ (fun i => q2 (q7.run (q11.run (q25.run i)))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx
         (Rep.reidx q3 q7) q11) q25) :); have q29 := (@Transfer.tr_std q25.stage (Type (u + 1)) (Type u) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type (u + 1)) (GermKit.U.standard (Type (u + 1))) _ (fixed (Type u)) _ (fun i =>
         Type u) q28 q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q10 _ A _ (fun i => q8 (q11.run (q25.run i))) q30 (Rep.reidx (Rep.reidx q9 q11) q25) :); have q32 := (Transfer.Prog.models_push _ (fun ρ =>
         ρ.1.1.2) I.obj _ i _ (fun i => q12 (q25.run i)) q31 (Rep.reidx q13 q25) :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I.obj (fixed (Type u)) A i) _ q32 :); have q98 := (fun (q34 : Obj.El q35)
         (q36 : Reidx q25.stage) (q37 : (i : ShelfModel.Sample) → q8 (q11.run (q25.run (q36.run i))) (q12 (q25.run (q36.run i)))) (q38 : Rep q36.stage q34 q37) => have q85 := (fun (q51 : ShelfModel.Stage) => have q83 := (fun
         (q52 : ShelfModel.Sample → Type 3) (q53 : Rep q51 I.obj q52) => have q82 := (fun (q54 : Reidx q51) (q55 : (i : ShelfModel.Sample) → q52 (q54.run i)) (q56 : Rep q54.stage i q55) => have q57 := (Transfer.Prog.models_push _ (fun ρ =>
         Type 3) (GermKit.U.standard (Type 3)) _ I.obj _ (fun i => q52 (q54.run i)) (@Transfer.Prog.models_empty q54.stage) (Rep.reidx q53 q54) :); have q58 := (@Transfer.tr_std q54.stage (Type (u + 1)) (Type u) :);
         have q59 := (Transfer.Prog.models_push _ (fun ρ => Type (u + 1)) (GermKit.U.standard (Type (u + 1))) _ (fixed (Type u)) _ (fun i => Type u) q57 q58 :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q59 :);
         have q81 := (fun (q61 : Reidx q54.stage) (q62 : (i : ShelfModel.Sample) → q52 (q54.run (q61.run i)) → Type u) (q63 : Rep q61.stage A q62) => have q64 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
         (Type 3)) _ I.obj _ (fun i => q52 (q54.run (q61.run i))) (@Transfer.Prog.models_empty q61.stage) (Rep.reidx (Rep.reidx q53 q54) q61) :); have q65 := (@Transfer.tr_std q61.stage (Type (u + 1)) (Type u) :);
         have q66 := (Transfer.Prog.models_push _ (fun ρ => Type (u + 1)) (GermKit.U.standard (Type (u + 1))) _ (fixed (Type u)) _ (fun i => Type u) q64 q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ =>
         ρ.1.2 → ρ.2) q10 _ A _ q62 q66 q63 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I.obj _ i _ (fun i => q55 (q61.run i)) q67 (Rep.reidx q56 q61) :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _
         (@ieval._proof_1 I.obj (fixed (Type u)) A i) _ q68 :); have q80 := (fun (q70 : Reidx q61.stage) (q71 : (i : ShelfModel.Sample) → q62 (q70.run i) (q55 (q61.run (q70.run i)))) (q72 : Rep q70.stage q34 q71) => have q73 := (Rep.reidx
         (Rep.reidx (Rep.reidx q53 q54) q61) q70 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I.obj _ (fun i => q52 (q54.run (q61.run (q70.run i))))
         (@Transfer.Prog.models_empty q70.stage) q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type u) q10 _ A _ (fun i => q62 (q70.run i)) q74 (Rep.reidx q63 q70) :); have q76 := (Transfer.Prog.models_push _ (fun ρ =>
         ρ.1.2) I.obj _ i _ (fun i => q55 (q61.run (q70.run i))) q75 (Rep.reidx (Rep.reidx q56 q61) q70) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ρ.2) q35 _ q34 _ q71 q76 q72 :); have q78 := (Transfer.Prog.rep_readType _
         (fun ρ => Sigma ρ.2) _ _ q75 :); have q79 := (@Transfer.Prog.fits q70.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u)) × ρ.1.2) × ρ.1.2 ρ.2) (fun ρ => Sigma ρ.1.1.2) (fun ρ => ⟨ρ.1.2, ρ.2⟩) (Transfer.Prog.push
         ((ρ : (ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u)) × ρ.1.2) (fun ρ => ρ.1.2 ρ.2) q35 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u)) (fun ρ => ρ.1.2) I.obj (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3)
         (fun ρ => ρ.2 → Type u) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty I.obj) A) i) q34) q20 (fun i => ⟨⟨⟨⟨PUnit.unit, q52 (q54.run (q61.run (q70.run i)))⟩, q62
         (q70.run i)⟩, q55 (q61.run (q70.run i))⟩, q71 i⟩) q77 q78 :); (Transfer.doneBase q70.stage _ q79 :) :); (Transfer.discharge _ _ q35 _ _ q69 q80 :) :); (Transfer.discharge _ _ q10 _ _ q60 q81 :) :);
         (Transfer.discharge _ _ _ _ _ q53 q82 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q51 (Type 4) (Type 3)) q83 :) :); have q96 := (fun (q39 : Obj.El B) (q40 : Reidx q36.stage) (q41 : (i : ShelfModel.Sample) → q15
         (q25.run (q36.run (q40.run i)))) (q42 : Rep q40.stage q39 q41) => have q43 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I.obj _ (fun i => q2 (q7.run (q11.run (q25.run (q36.run (q40.run i))))))
         (@Transfer.Prog.models_empty q40.stage) (@Rep.reidx _ _ _ I.obj _ (@Rep.reidx _ _ _ I.obj _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q11) q25) q36) q40) :); have q44 := (Rep.reidx (@Rep.reidx _ q10 _ A _ (Rep.reidx
         (Rep.reidx q9 q11) q25) q36) q40 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type u) q10 _ A _ (fun i => q8 (q11.run (q25.run (q36.run (q40.run i))))) q43 q44 :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ =>
         Sigma ρ.2) _ _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type (max 3 u)) (GermKit.U.standard (Type (max 3 u))) _ q20 _ (fun i => Sigma (q8 (q11.run (q25.run (q36.run (q40.run i))))))
         (@Transfer.Prog.models_empty q40.stage) q46 :); have q48 := (@Transfer.tr_std q40.stage (Type (v + 1)) GermKit.D :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ Dyn _
         (fun i => GermKit.D) q47 q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr.{max 3 u, v + 1} q20 Dyn) _ g _ (fun i => q26 (q36.run (q40.run i))) q49 (@Rep.reidx _ _ _ g _
         (@Rep.reidx _ _ _ g q26 q27 q36) q40) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I.obj _ i _ (fun i => q12 (q25.run (q36.run (q40.run i)))) q45 (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i _
         (Rep.reidx q13 q25) q36) q40) :); have q87 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ρ.2) q35 _ q34 _ (fun i => q37 (q40.run i)) q86 (Rep.reidx q38 q40) :); have q88 := (Transfer.Prog.rep_read _ _ _ _ _
         (Transfer.doneClose _ _ q85) _ q87 :); have q89 := (@Transfer.Prog.models_push q40.stage ((ρ : (_ : (_ : PUnit.{1}) × Type (max 3 u)) × Type (v + 1)) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q20 (Transfer.Prog.push
         ((_ : (_ : PUnit.{1}) × Type (max 3 u)) × Type (v + 1)) (fun ρ => ρ.1.2 → ρ.2) (Arr q20 Dyn) (Transfer.Prog.push ((_ : PUnit.{1}) × Type (max 3 u)) (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1)))
         (Transfer.Prog.push PUnit.{1} (fun ρ => Type (max 3 u)) (GermKit.U.standard (Type (max 3 u))) Transfer.Prog.empty q20) Dyn) g) (ISigma.mk i q34) (fun i => ⟨⟨⟨PUnit.unit, Sigma (q8 (q11.run (q25.run (q36.run
         (q40.run i)))))⟩, GermKit.D⟩, q26 (q36.run (q40.run i))⟩) (fun i => ⟨q12 (q25.run (q36.run (q40.run i))), q37 (q40.run i)⟩) q50 q88 :); have q90 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q20 Dyn g
         (ISigma.mk i q34)) _ q89 :); have q91 := (Rep.reidx (Rep.reidx (Rep.reidx q16 q25) q36) q40 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ B _ (fun i => q15 (q25.run (q36.run
         (q40.run i)))) (@Transfer.Prog.models_empty q40.stage) q91 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) B _ q39 _ q41 q92 q42 :); have q94 := (Transfer.Prog.rep_read _ _ _ _ _ (@ibox._proof_1 B q39) _ q93 :);
         (Transfer.tr_eq _ _ (ieval g (ISigma.mk i q34)) (ibox q39) _ _ q90 q94 :) :); (Transfer.tr_ex _ _ (fun y => ieval g (ISigma.mk i q34) = ibox y) (fun i y => q26 (q36.run i) ⟨q12 (q25.run
         (q36.run i)), q37 i⟩ = { type := q15 (q25.run (q36.run i)), val := y }) (Rep.reidx (Rep.reidx q16 q25) q36) q96 :) :); have q99 := (Transfer.tr_all q35 _ (fun (x : Obj.El q35) => ∃ (y : Obj.El B), ieval g (ISigma.mk i x) = ibox y)
         (fun i x => ∃ y, q26 i ⟨q12 (q25.run i), x⟩ = { type := q15 (q25.run i), val := y }) q33 q98 :); have q120 := (fun (q100 : Reidx q25.stage) (q101 : ∀ (i : ShelfModel.Sample) (x : q8 (q11.run (q25.run (q100.run i))) (q12 (q25.run
         (q100.run i)))), ∃ y, q26 (q100.run i) ⟨q12 (q25.run (q100.run i)), x⟩ = { type := q15 (q25.run (q100.run i)), val := y }) => have q102 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q11) q25) q100 :);
         have q103 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I.obj _ (fun i => q2 (q7.run (q11.run (q25.run (q100.run i))))) (@Transfer.Prog.models_empty q100.stage) q102 :); have q104 := (Rep.reidx
         (Rep.reidx (Rep.reidx q9 q11) q25) q100 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type u) q10 _ A _ (fun i => q8 (q11.run (q25.run (q100.run i)))) q103 q104 :); have q106 := (Transfer.Prog.models_push _
         (fun ρ => ρ.1.2) I.obj _ i _ (fun i => q12 (q25.run (q100.run i))) q105 (Rep.reidx (Rep.reidx q13 q25) q100) :); have q107 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ B _ (fun i => q15 (q25.run
         (q100.run i))) q106 (Rep.reidx (Rep.reidx q16 q25) q100) :); have q108 := (Transfer.Prog.models_push _ (fun
         (ρ : @Sigma.{max (max 4 3 (u + 1)) 3, v + 1} (@Sigma.{max 4 3 (u + 1), 3} (@Sigma.{4, max 3 (u + 1)} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) =>
         ρ.2 → Type u) fun (ρ : @Sigma.{4, max 3 (u + 1)} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) => ρ.2 → Type u) => ρ.1.2) fun
         (ρ : @Sigma.{max 4 3 (u + 1), 3} (@Sigma.{4, max 3 (u + 1)} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) => ρ.2 → Type u) fun
         (ρ : @Sigma.{4, max 3 (u + 1)} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) => ρ.2 → Type u) => ρ.1.2) => Type v) =>
         @Sigma.{3, u} ρ.1.1.1.2 ρ.1.1.2 → GermKit.D.{v}) (Arr.{max u 3, v + 1} q20 Dyn) _ g _ (fun i => q26 (q100.run i)) q107 (@Rep.reidx _ _ _ g q26 q27 q100) :); have q109 := (@Transfer.Prog.models_assumeProof q100.stage
         (@Sigma.{max (max (max 4 3 (u + 1)) 3) (v + 1), max (max 3 u) (v + 1)} (@Sigma.{max (max 4 3 (u + 1)) 3, v + 1} (@Sigma.{max 4 3 (u + 1), 3} (@Sigma.{4, max 3 (u + 1)} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun
         (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) => ρ.2 → Type u) fun (ρ : @Sigma.{4, max 3 (u + 1)} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) =>
         Type 3) => ρ.2 → Type u) => ρ.1.2) fun (ρ : @Sigma.{max 4 3 (u + 1), 3} (@Sigma.{4, max 3 (u + 1)} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) =>
         ρ.2 → Type u) fun (ρ : @Sigma.{4, max 3 (u + 1)} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) => ρ.2 → Type u) => ρ.1.2) => Type v) fun
         (ρ : @Sigma.{max (max 4 3 (u + 1)) 3, v + 1} (@Sigma.{max 4 3 (u + 1), 3} (@Sigma.{4, max 3 (u + 1)} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) =>
         ρ.2 → Type u) fun (ρ : @Sigma.{4, max 3 (u + 1)} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) => ρ.2 → Type u) => ρ.1.2) fun
         (ρ : @Sigma.{max 4 3 (u + 1), 3} (@Sigma.{4, max 3 (u + 1)} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) => ρ.2 → Type u) fun
         (ρ : @Sigma.{4, max 3 (u + 1)} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) => ρ.2 → Type u) => ρ.1.2) => Type v) =>
         @Sigma.{3, u} ρ.1.1.1.2 ρ.1.1.2 → GermKit.D.{v}) (fun ρ => ∀ (x : ρ.1.1.1.2 ρ.1.1.2), ∃ y, ρ.2 ⟨ρ.1.1.2, x⟩ = { type := ρ.1.2, val := y }) (∀ (x : Obj.El q35), ∃ (y : Obj.El B), ieval g (ISigma.mk i x) = ibox y) (Transfer.Prog.push
         ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u)) × ρ.1.2) × Type v) (fun ρ => Sigma ρ.1.1.2 → GermKit.D) (Arr q20 Dyn) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u)) × ρ.1.2) (fun ρ => Type v)
         (GermKit.U.standard (Type v)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u)) (fun ρ => ρ.1.2) I.obj (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → Type u) q10
         (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty I.obj) A) i) B) g) h (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q7.run (q11.run (q25.run (q100.run i))))⟩, q8 (q11.run (q25.run
         (q100.run i)))⟩, q12 (q25.run (q100.run i))⟩, q15 (q25.run (q100.run i))⟩, q26 (q100.run i)⟩) q101 q108 :); have q110 := (@Transfer.tr_std q100.stage (Type (u + 1)) (Type u) :); have q111 := (Transfer.Prog.models_push _ (fun ρ =>
         Type 3) (GermKit.U.standard (Type 3)) _ I.obj _ (fun i => q2 (q7.run (q11.run (q25.run (q100.run i))))) (@Transfer.Prog.models_empty q100.stage) q102 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Type (u + 1))
         (GermKit.U.standard (Type (u + 1))) _ (fixed (Type u)) _ (fun i => Type u) q111 q110 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q10 _ A _ (fun i => q8 (q11.run (q25.run (q100.run i)))) q112 q104 :);
         have q114 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I.obj _ i _ (fun i => q12 (q25.run (q100.run i))) q113 (Rep.reidx (Rep.reidx q13 q25) q100) :); have q115 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I.obj
         (fixed (Type u)) A i) _ q114 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ q35 _ (fun i => q8 (q11.run (q25.run (q100.run i))) (q12 (q25.run (q100.run i))))
         (@Transfer.Prog.models_empty q100.stage) q115 :); have q117 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ B _ (fun i => q15 (q25.run (q100.run i))) q116 (Rep.reidx (Rep.reidx q16 q25) q100) :);
         have q118 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q117 :); have q119 := (@Transfer.Prog.fits q100.stage
         ({ ρ : (ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u)) × ρ.1.2) × Type v) × (Sigma ρ.1.1.2 → GermKit.D) // ∀ (x : ρ.1.1.1.2 ρ.1.1.2), ∃ (y : ρ.1.2), ρ.2 ⟨ρ.1.1.2, x⟩ = { type := ρ.1.2, val := y } }) (fun ρ =>
         ρ.1.1.1.1.2 ρ.1.1.1.2 → ρ.1.1.2) (fun ρ x => Exists.choose (ρ.2 x)) (Transfer.Prog.assumeProof ((ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u)) × ρ.1.2) × Type v) × (Sigma ρ.1.1.2 → GermKit.D)) (fun ρ =>
         ∀ (x : ρ.1.1.1.2 ρ.1.1.2), ∃ y, ρ.2 ⟨ρ.1.1.2, x⟩ = { type := ρ.1.2, val := y }) (∀ (x : Obj.El q35), ∃ y, ieval g (ISigma.mk i x) = ibox y) (Transfer.Prog.push
         ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u)) × ρ.1.2) × Type v) (fun ρ => Sigma ρ.1.1.2 → GermKit.D) (Arr q20 Dyn) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u)) × ρ.1.2) (fun ρ => Type v)
         (GermKit.U.standard (Type v)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u)) (fun ρ => ρ.1.2) I.obj (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → Type u) q10
         (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty I.obj) A) i) B) g) h) (Arr q35 B) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q7.run (q11.run (q25.run (q100.run i))))⟩, q8 (q11.run (q25.run
         (q100.run i)))⟩, q12 (q25.run (q100.run i))⟩, q15 (q25.run (q100.run i))⟩, q26 (q100.run i)⟩, q101 i⟩) q109 q118 :); (Transfer.doneBase q100.stage _ q119 :) :); (Transfer.dischargeProof _ _ _ h _ q99 q120 :) :);
         (Transfer.discharge _ _ (Arr.{max u 3, v + 1} q20 Dyn) _ _ q24 q121 :) :); (Transfer.dischargeFixed _ _ _ _ _ q14 q123 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q7) q124 :) :);
         (Transfer.discharge _ _ q10 _ _ q6 q126 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q127 :)
       exact Transfer.doneClose _ _ q129))

set_option maxHeartbeats 4000000 in
theorem unboxMap_spec (g : ISigma A ⟶ᵢ Dyn.{v}) (i : I) (B : Obj.{v})
    (h : ∀ x : A i, ∃ y : B, g (ISigma.mk i x) = ibox y) (x : A i) :
    g (ISigma.mk i x) = ibox (unboxMap g i B h x) := by
  (suffices q0 : ∀ (capture : Type 3) {A : capture → Type u} (g : Sigma A → GermKit.D) (i : capture) (x : A i) (B : Type v) (h : ∀ (x : A i), ∃ y, g ⟨i, x⟩ = { type := B, val := y }), g
     ⟨i, x⟩ = { type := B, val := (fun x => Exists.choose (unboxMap._proof_1 ⟨⟨⟨⟨⟨⟨PUnit.unit, capture⟩, A⟩, i⟩, B⟩, g⟩, h⟩ x)) x } from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard (Type 3)
      let q6 := GermKit.U.standard (Type (u + 1))
      let q7 := fixed (Type u)
      let q13 := Arr I.obj q7
      let q17 := ISigma A
      let q25 := Arr.{max u 3, v + 1} q17 Dyn
      let q38 := ieval A i
      let q42 := GermKit.U.standard (Type v)
      let q66 := Arr.{max 3 u, v + 1} q17 Dyn
      let q96 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u)) (fun ρ => ρ.1.2) I.obj (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → Type u) q13 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type 3) q4 Transfer.Prog.empty I.obj) A) i
      let q107 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type (max 3 u)) × Type (v + 1)) (fun ρ => ρ.1.2 → ρ.2) q66 (Transfer.Prog.push ((_ : PUnit.{1}) × Type (max 3 u)) (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1)))
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type (max 3 u)) (GermKit.U.standard (Type (max 3 u))) Transfer.Prog.empty q17) Dyn) g
      have q161 := fun (q127 : ShelfModel.Stage) => have q159 := (fun (q128 : ShelfModel.Sample → Type 3) (q129 : Rep q127 I.obj q128) => have q158 := (fun (q130 : Reidx q127) (q131 : (i : ShelfModel.Sample) → q128 (q130.run i))
        (q132 : Rep q130.stage i q131) => have q133 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ I.obj _ (fun i => q128 (q130.run i)) (@Transfer.Prog.models_empty q130.stage) (Rep.reidx q129 q130) :);
        have q134 := (@Transfer.tr_std q130.stage (Type (u + 1)) (Type u) :); have q135 := (Transfer.Prog.models_push _ (fun ρ => Type (u + 1)) q6 _ q7 _ (fun i => Type u) q133 q134 :); have q136 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q135 :); have q157 := (fun (q137 : Reidx q130.stage) (q138 : (i : ShelfModel.Sample) → q128 (q130.run (q137.run i)) → Type u) (q139 : Rep q137.stage A q138) => have q140 := (Transfer.Prog.models_push _ (fun ρ =>
        Type 3) q4 _ I.obj _ (fun i => q128 (q130.run (q137.run i))) (@Transfer.Prog.models_empty q137.stage) (Rep.reidx (Rep.reidx q129 q130) q137) :); have q141 := (@Transfer.tr_std q137.stage (Type (u + 1)) (Type u) :);
        have q142 := (Transfer.Prog.models_push _ (fun ρ => Type (u + 1)) q6 _ q7 _ (fun i => Type u) q140 q141 :); have q143 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q13 _ A _ q138 q142 q139 :);
        have q144 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I.obj _ i _ (fun i => q131 (q137.run i)) q143 (Rep.reidx q132 q137) :); have q145 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I.obj q7 A i) _ q144 :);
        have q156 := (fun (q146 : Reidx q137.stage) (q147 : (i : ShelfModel.Sample) → q138 (q146.run i) (q131 (q137.run (q146.run i)))) (q148 : Rep q146.stage x q147) => have q149 := (Rep.reidx (Rep.reidx
        (Rep.reidx q129 q130) q137) q146 :); have q150 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ I.obj _ (fun i => q128 (q130.run (q137.run (q146.run i)))) (@Transfer.Prog.models_empty q146.stage) q149 :);
        have q151 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type u) q13 _ A _ (fun i => q138 (q146.run i)) q150 (Rep.reidx q139 q146) :); have q152 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I.obj _ i _ (fun i => q131 (q137.run
        (q146.run i))) q151 (Rep.reidx (Rep.reidx q132 q137) q146) :); have q153 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ρ.2) q38 _ x _ q147 q152 q148 :); have q154 := (Transfer.Prog.rep_readType _ (fun ρ => Sigma ρ.2) _ _ q151 :);
        have q155 := (@Transfer.Prog.fits q146.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u)) × ρ.1.2) × ρ.1.2 ρ.2) (fun ρ => Sigma ρ.1.1.2) (fun ρ => ⟨ρ.1.2, ρ.2⟩) (Transfer.Prog.push
        ((ρ : (ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u)) × ρ.1.2) (fun ρ => ρ.1.2 ρ.2) q38 q96 x) q17 (fun i => ⟨⟨⟨⟨PUnit.unit, q128 (q130.run (q137.run (q146.run i)))⟩, q138 (q146.run i)⟩, q131 (q137.run
        (q146.run i))⟩, q147 i⟩) q153 q154 :); (Transfer.doneBase q146.stage _ q155 :) :); (Transfer.discharge _ _ q38 _ _ q145 q156 :) :); (Transfer.discharge _ _ q13 _ _ q136 q157 :) :); (Transfer.discharge _ _ _ _ _ q129 q158 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q127 (Type 4) (Type 3)) q159 :)
      let q165 := ieval (unboxMap g i B h) x
      let q278 := Transfer.Prog.push.{max (max (max 4 3 (u + 1)) 3) (v + 1), max (max 3 u) (v + 1)} (@Sigma.{max (max 4 3 (u + 1)) 3, v + 1} (@Sigma.{max 4 3 (u + 1), 3} (@Sigma.{4, max 3 (u + 1)} (@Sigma.{0, 4} PUnit.{1} fun
        (ρ : PUnit.{1}) => Type 3) fun (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) => ρ.2 → Type u) fun (ρ : @Sigma.{4, max 3 (u + 1)} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun
        (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) => ρ.2 → Type u) => ρ.1.2) fun (ρ : @Sigma.{max 4 3 (u + 1), 3} (@Sigma.{4, max 3 (u + 1)} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun
        (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) => ρ.2 → Type u) fun (ρ : @Sigma.{4, max 3 (u + 1)} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) =>
        Type 3) => ρ.2 → Type u) => ρ.1.2) => Type v) (fun (ρ : @Sigma.{max (max 4 3 (u + 1)) 3, v + 1} (@Sigma.{max 4 3 (u + 1), 3} (@Sigma.{4, max 3 (u + 1)} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun
        (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) => ρ.2 → Type u) fun (ρ : @Sigma.{4, max 3 (u + 1)} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) =>
        Type 3) => ρ.2 → Type u) => ρ.1.2) fun (ρ : @Sigma.{max 4 3 (u + 1), 3} (@Sigma.{4, max 3 (u + 1)} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) =>
        ρ.2 → Type u) fun (ρ : @Sigma.{4, max 3 (u + 1)} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) => ρ.2 → Type u) => ρ.1.2) => Type v) =>
        @Sigma.{3, u} ρ.1.1.1.2 ρ.1.1.2 → GermKit.D.{v}) q25 (Transfer.Prog.push.{max (max 4 3 (u + 1)) 3, v + 1} (@Sigma.{max 4 3 (u + 1), 3} (@Sigma.{4, max 3 (u + 1)} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun
        (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) => ρ.2 → Type u) fun (ρ : @Sigma.{4, max 3 (u + 1)} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) =>
        Type 3) => ρ.2 → Type u) => ρ.1.2) (fun (ρ : @Sigma.{max 4 3 (u + 1), 3} (@Sigma.{4, max 3 (u + 1)} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) =>
        ρ.2 → Type u) fun (ρ : @Sigma.{4, max 3 (u + 1)} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) => ρ.2 → Type u) => ρ.1.2) => Type v) q42
        (Transfer.Prog.push.{max 4 3 (u + 1), 3} (@Sigma.{4, max 3 (u + 1)} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) => ρ.2 → Type u) (fun
        (ρ : @Sigma.{4, max 3 (u + 1)} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) => ρ.2 → Type u) => ρ.1.2) (Probe.obj I)
        (Transfer.Prog.push.{4, max 3 (u + 1)} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) (fun (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) => ρ.2 → Type u) q13 (Transfer.Prog.push.{0, 4} PUnit.{1} (fun
        (ρ : PUnit.{1}) => Type 3) q4 Transfer.Prog.empty (Probe.obj I)) A) i) B) g
      have q298 := fun (q173 : ShelfModel.Stage) => have q296 := (fun (q174 : ShelfModel.Sample → Type 3) (q175 : Rep q173 I.obj q174) => have q176 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ I.obj _ q174
        (@Transfer.Prog.models_empty q173) q175 :); have q177 := (Transfer.Prog.models_push _ (fun ρ => Type (u + 1)) q6 _ q7 _ (fun i => Type u) q176 (@Transfer.tr_std q173 (Type (u + 1)) (Type u)) :);
        have q178 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q177 :); have q295 := (fun (q179 : Reidx q173) (q180 : (i : ShelfModel.Sample) → q174 (q179.run i) → Type u) (q181 : Rep q179.stage A q180) => have q293 := (fun
        (q182 : Reidx q179.stage) (q183 : (i : ShelfModel.Sample) → q174 (q179.run (q182.run i))) (q184 : Rep q182.stage i q183) => have q185 := (@Transfer.tr_std q182.stage (Type (v + 1)) (Type v) :);
        have q188 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ I.obj _ (fun i => q174 (q179.run (q182.run i))) (@Transfer.Prog.models_empty q182.stage) (Rep.reidx (Rep.reidx q175 q179) q182) :);
        have q189 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type u) q13 _ A _ (fun i => q180 (q182.run i)) q188 (Rep.reidx q181 q182) :); have q190 := (Transfer.Prog.rep_readType _ (fun ρ => Sigma ρ.2) _ _ q189 :);
        have q191 := (Transfer.Prog.models_push _ (fun ρ => Type (max u 3)) (GermKit.U.standard (Type (max u 3))) _ q17 _ (fun i => Sigma (q180 (q182.run i))) (@Transfer.Prog.models_empty q182.stage) q190 :);
        have q192 := (@Transfer.tr_std q182.stage (Type (v + 1)) GermKit.D :); have q193 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ Dyn _ (fun i => GermKit.D) q191 q192 :);
        have q194 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q193 :); have q292 := (fun (q186 : ShelfModel.Sample → Type v) (q187 : Rep q182.stage B q186) => have q291 := (fun (q195 : Reidx q182.stage)
        (q196 : (i : ShelfModel.Sample) → @Sigma.{3, u} (q174 (@Reidx.run q173 q179 (@Reidx.run (@Reidx.stage q173 q179) q182 (@Reidx.run (@Reidx.stage (@Reidx.stage q173 q179) q182) q195 i)))) (q180 (@Reidx.run
        (@Reidx.stage q173 q179) q182 (@Reidx.run (@Reidx.stage (@Reidx.stage q173 q179) q182) q195 i))) → GermKit.D.{v}) (q197 : Rep q195.stage g q196) => have q198 := (Rep.reidx (Rep.reidx (Rep.reidx q175 q179) q182) q195 :);
        have q199 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ I.obj _ (fun i => q174 (q179.run (q182.run (q195.run i)))) (@Transfer.Prog.models_empty q195.stage) q198 :); have q200 := (@Transfer.tr_std q195.stage (Type (u + 1))
        (Type u) :); have q201 := (Transfer.Prog.models_push _ (fun ρ => Type (u + 1)) q6 _ q7 _ (fun i => Type u) q199 q200 :); have q202 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q13 _ A _ (fun i => q180 (q182.run
        (q195.run i))) q201 (Rep.reidx (Rep.reidx q181 q182) q195) :); have q203 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I.obj _ i _ (fun i => q183 (q195.run i)) q202 (Rep.reidx q184 q195) :);
        have q204 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I.obj q7 A i) _ q203 :); have q268 := (fun (q205 : Obj.El q38) (q206 : Reidx q195.stage) (q207 : (i : ShelfModel.Sample) → q180 (q182.run (q195.run (q206.run i))) (q183
        (q195.run (q206.run i)))) (q208 : Rep q206.stage q205 q207) => have q255 := (fun (q221 : ShelfModel.Stage) => have q253 := (fun (q222 : ShelfModel.Sample → Type 3) (q223 : Rep q221 I.obj q222) => have q252 := (fun
        (q224 : Reidx q221) (q225 : (i : ShelfModel.Sample) → q222 (q224.run i)) (q226 : Rep q224.stage i q225) => have q227 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ I.obj _ (fun i => q222 (q224.run i))
        (@Transfer.Prog.models_empty q224.stage) (Rep.reidx q223 q224) :); have q228 := (@Transfer.tr_std q224.stage (Type (u + 1)) (Type u) :); have q229 := (Transfer.Prog.models_push _ (fun ρ => Type (u + 1)) q6 _ q7 _ (fun i =>
        Type u) q227 q228 :); have q230 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q229 :); have q251 := (fun (q231 : Reidx q224.stage) (q232 : (i : ShelfModel.Sample) → q222 (q224.run (q231.run i)) → Type u)
        (q233 : Rep q231.stage A q232) => have q234 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ I.obj _ (fun i => q222 (q224.run (q231.run i))) (@Transfer.Prog.models_empty q231.stage) (Rep.reidx (Rep.reidx q223 q224) q231) :);
        have q235 := (@Transfer.tr_std q231.stage (Type (u + 1)) (Type u) :); have q236 := (Transfer.Prog.models_push _ (fun ρ => Type (u + 1)) q6 _ q7 _ (fun i => Type u) q234 q235 :); have q237 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → ρ.2) q13 _ A _ q232 q236 q233 :); have q238 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I.obj _ i _ (fun i => q225 (q231.run i)) q237 (Rep.reidx q226 q231) :); have q239 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 I.obj q7 A i) _ q238 :); have q250 := (fun (q240 : Reidx q231.stage) (q241 : (i : ShelfModel.Sample) → q232 (q240.run i) (q225 (q231.run (q240.run i)))) (q242 : Rep q240.stage q205 q241) => have q243 := (Rep.reidx
        (Rep.reidx (Rep.reidx q223 q224) q231) q240 :); have q244 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ I.obj _ (fun i => q222 (q224.run (q231.run (q240.run i)))) (@Transfer.Prog.models_empty q240.stage) q243 :);
        have q245 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type u) q13 _ A _ (fun i => q232 (q240.run i)) q244 (Rep.reidx q233 q240) :); have q246 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I.obj _ i _ (fun i => q225 (q231.run
        (q240.run i))) q245 (Rep.reidx (Rep.reidx q226 q231) q240) :); have q247 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ρ.2) q38 _ q205 _ q241 q246 q242 :); have q248 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Sigma ρ.2) _ _ q245 :); have q249 := (@Transfer.Prog.fits q240.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u)) × ρ.1.2) × ρ.1.2 ρ.2) (fun ρ => Sigma ρ.1.1.2) (fun ρ => ⟨ρ.1.2, ρ.2⟩) (Transfer.Prog.push
        ((ρ : (ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u)) × ρ.1.2) (fun ρ => ρ.1.2 ρ.2) q38 q96 q205) q17 (fun i => ⟨⟨⟨⟨PUnit.unit, q222 (q224.run (q231.run (q240.run i)))⟩, q232 (q240.run i)⟩, q225 (q231.run
        (q240.run i))⟩, q241 i⟩) q247 q248 :); (Transfer.doneBase q240.stage _ q249 :) :); (Transfer.discharge _ _ q38 _ _ q239 q250 :) :); (Transfer.discharge _ _ q13 _ _ q230 q251 :) :); (Transfer.discharge _ _ _ _ _ q223 q252 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q221 (Type 4) (Type 3)) q253 :) :); have q266 := (fun (q209 : Obj.El B) (q210 : Reidx q206.stage) (q211 : (i : ShelfModel.Sample) → q186 (q195.run (q206.run (q210.run i))))
        (q212 : Rep q210.stage q209 q211) => have q213 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ I.obj _ (fun i => q174 (q179.run (q182.run (q195.run (q206.run (q210.run i)))))) (@Transfer.Prog.models_empty q210.stage)
        (@Rep.reidx _ q4 _ I.obj _ (@Rep.reidx _ q4 _ I.obj _ q198 q206) q210) :); have q214 := (Rep.reidx (@Rep.reidx _ q13 _ A _ (Rep.reidx (Rep.reidx q181 q182) q195) q206) q210 :); have q215 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.2 → Type u) q13 _ A _ (fun i => q180 (q182.run (q195.run (q206.run (q210.run i))))) q213 q214 :); have q216 := (Transfer.Prog.rep_readType _ (fun ρ => Sigma ρ.2) _ _ q215 :); have q217 := (Transfer.Prog.models_push _ (fun ρ =>
        Type (max 3 u)) (GermKit.U.standard (Type (max 3 u))) _ q17 _ (fun i => Sigma (q180 (q182.run (q195.run (q206.run (q210.run i)))))) (@Transfer.Prog.models_empty q210.stage) q216 :); have q218 := (@Transfer.tr_std q210.stage (Type
        (v + 1)) GermKit.D :); have q219 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ Dyn _ (fun i => GermKit.D) q217 q218 :); have q220 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → ρ.2) q66 _ g _ (fun i => q196 (q206.run (q210.run i))) q219 (@Rep.reidx _ q25 _ g _ (@Rep.reidx _ q25 _ g q196 q197 q206) q210) :); have q256 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I.obj _ i _ (fun i => q183
        (q195.run (q206.run (q210.run i)))) q215 (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i _ (Rep.reidx q184 q195) q206) q210) :); have q257 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ρ.2) q38 _ q205 _ (fun i => q207 (q210.run i)) q256
        (Rep.reidx q208 q210) :); have q258 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q255) _ q257 :); have q259 := (@Transfer.Prog.models_push q210.stage ((ρ : (_ : (_ : PUnit.{1}) × Type (max 3 u)) × Type
        (v + 1)) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q17 q107 (ISigma.mk i q205) (fun i => ⟨⟨⟨PUnit.unit, Sigma (q180 (q182.run (q195.run (q206.run (q210.run i)))))⟩, GermKit.D⟩, q196 (q206.run (q210.run i))⟩) (fun i => ⟨q183 (q195.run
        (q206.run (q210.run i))), q207 (q210.run i)⟩) q220 q258 :); have q260 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q17 Dyn g (ISigma.mk i q205)) _ q259 :); have q261 := (Rep.reidx (Rep.reidx
        (Rep.reidx q187 q195) q206) q210 :); have q262 := (Transfer.Prog.models_push _ (fun ρ => Type v) q42 _ B _ (fun i => q186 (q195.run (q206.run (q210.run i)))) (@Transfer.Prog.models_empty q210.stage) q261 :);
        have q263 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) B _ q209 _ q211 q262 q212 :); have q264 := (Transfer.Prog.rep_read _ _ _ _ _ (@ibox._proof_1 B q209) _ q263 :); (Transfer.tr_eq _ _ (ieval g (ISigma.mk i q205))
        (ibox q209) _ _ q260 q264 :) :); (@Transfer.tr_ex q206.stage B (fun i => q186 (q195.run (q206.run i))) (fun y => ieval g (ISigma.mk i q205) = ibox y) (fun i y => q196 (q206.run i) ⟨q183 (q195.run
        (q206.run i)), q207 i⟩ = { type := q186 (q195.run (q206.run i)), val := y }) (Rep.reidx (Rep.reidx q187 q195) q206) q266 :) :); have q269 := (Transfer.tr_all q38 _ (fun (x : Obj.El q38) => ∃ (y : Obj.El B), ieval g
        (ISigma.mk i x) = ibox y) (fun i x => ∃ y, q196 i ⟨q183 (q195.run i), x⟩ = { type := q186 (q195.run i), val := y }) q204 q268 :); have q290 := (fun (q270 : Reidx q195.stage) (q271 : ∀ (i : ShelfModel.Sample) (x : q180 (q182.run
        (q195.run (q270.run i))) (q183 (q195.run (q270.run i)))), ∃ y, q196 (q270.run i) ⟨q183 (q195.run (q270.run i)), x⟩ = { type := q186 (q195.run (q270.run i)), val := y }) => have q272 := (Transfer.Prog.models_push _ (fun ρ =>
        Type 3) q4 _ I.obj _ (fun i => q174 (q179.run (q182.run (q195.run (q270.run i))))) (@Transfer.Prog.models_empty q270.stage) (Rep.reidx q198 q270) :); have q273 := (Rep.reidx (Rep.reidx (Rep.reidx q181 q182) q195) q270 :);
        have q274 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type u) q13 _ A _ (fun i => q180 (q182.run (q195.run (q270.run i)))) q272 q273 :); have q275 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I.obj _ i _ (fun i => q183
        (q195.run (q270.run i))) q274 (Rep.reidx (Rep.reidx q184 q195) q270) :); have q276 := (Transfer.Prog.models_push _ (fun ρ => Type v) q42 _ B _ (fun i => q186 (q195.run (q270.run i))) q275 (Rep.reidx (Rep.reidx q187 q195) q270) :);
        have q277 := (Transfer.Prog.models_push _ (fun (ρ : @Sigma.{max (max 4 3 (u + 1)) 3, v + 1} (@Sigma.{max 4 3 (u + 1), 3} (@Sigma.{4, max 3 (u + 1)} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun
        (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) => ρ.2 → Type u) fun (ρ : @Sigma.{4, max 3 (u + 1)} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) =>
        Type 3) => ρ.2 → Type u) => ρ.1.2) fun (ρ : @Sigma.{max 4 3 (u + 1), 3} (@Sigma.{4, max 3 (u + 1)} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) =>
        ρ.2 → Type u) fun (ρ : @Sigma.{4, max 3 (u + 1)} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) => ρ.2 → Type u) => ρ.1.2) => Type v) =>
        @Sigma.{3, u} ρ.1.1.1.2 ρ.1.1.2 → GermKit.D.{v}) q25 _ g _ (fun i => q196 (q270.run i)) q276 (@Rep.reidx _ q25 _ g q196 q197 q270) :); have q279 := (@Transfer.Prog.models_assumeProof q270.stage
        (@Sigma.{max (max (max 4 3 (u + 1)) 3) (v + 1), max (max 3 u) (v + 1)} (@Sigma.{max (max 4 3 (u + 1)) 3, v + 1} (@Sigma.{max 4 3 (u + 1), 3} (@Sigma.{4, max 3 (u + 1)} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun
        (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) => ρ.2 → Type u) fun (ρ : @Sigma.{4, max 3 (u + 1)} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) =>
        Type 3) => ρ.2 → Type u) => ρ.1.2) fun (ρ : @Sigma.{max 4 3 (u + 1), 3} (@Sigma.{4, max 3 (u + 1)} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) =>
        ρ.2 → Type u) fun (ρ : @Sigma.{4, max 3 (u + 1)} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) => ρ.2 → Type u) => ρ.1.2) => Type v) fun
        (ρ : @Sigma.{max (max 4 3 (u + 1)) 3, v + 1} (@Sigma.{max 4 3 (u + 1), 3} (@Sigma.{4, max 3 (u + 1)} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) =>
        ρ.2 → Type u) fun (ρ : @Sigma.{4, max 3 (u + 1)} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) => ρ.2 → Type u) => ρ.1.2) fun
        (ρ : @Sigma.{max 4 3 (u + 1), 3} (@Sigma.{4, max 3 (u + 1)} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) => ρ.2 → Type u) fun
        (ρ : @Sigma.{4, max 3 (u + 1)} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) => ρ.2 → Type u) => ρ.1.2) => Type v) =>
        @Sigma.{3, u} ρ.1.1.1.2 ρ.1.1.2 → GermKit.D.{v}) (fun ρ => ∀ (x : ρ.1.1.1.2 ρ.1.1.2), ∃ y, ρ.2 ⟨ρ.1.1.2, x⟩ = { type := ρ.1.2, val := y }) (∀ (x : Obj.El q38), ∃ (y : Obj.El B), ieval g (ISigma.mk i x) = ibox y) q278 h (fun i =>
        ⟨⟨⟨⟨⟨PUnit.unit, q174 (q179.run (q182.run (q195.run (q270.run i))))⟩, q180 (q182.run (q195.run (q270.run i)))⟩, q183 (q195.run (q270.run i))⟩, q186 (q195.run (q270.run i))⟩, q196 (q270.run i)⟩) q271 q277 :);
        have q280 := (@Transfer.tr_std q270.stage (Type (u + 1)) (Type u) :); have q281 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ I.obj _ (fun i => q174 (q179.run (q182.run (q195.run (q270.run i)))))
        (@Transfer.Prog.models_empty q270.stage) (Rep.reidx q198 q270) :); have q282 := (Transfer.Prog.models_push _ (fun ρ => Type (u + 1)) q6 _ q7 _ (fun i => Type u) q281 q280 :); have q283 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → ρ.2) q13 _ A _ (fun i => q180 (q182.run (q195.run (q270.run i)))) q282 q273 :); have q284 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I.obj _ i _ (fun i => q183 (q195.run (q270.run i))) q283 (Rep.reidx
        (Rep.reidx q184 q195) q270) :); have q285 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I.obj q7 A i) _ q284 :); have q286 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ q38 _ (fun i =>
        q180 (q182.run (q195.run (q270.run i))) (q183 (q195.run (q270.run i)))) (@Transfer.Prog.models_empty q270.stage) q285 :); have q287 := (Transfer.Prog.models_push _ (fun ρ => Type v) q42 _ B _ (fun i => q186 (q195.run
        (q270.run i))) q286 (Rep.reidx (Rep.reidx q187 q195) q270) :); have q288 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q287 :); have q289 := (@Transfer.Prog.fits q270.stage
        ({ ρ : (ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u)) × ρ.1.2) × Type v) × (Sigma ρ.1.1.2 → GermKit.D) // ∀ (x : ρ.1.1.1.2 ρ.1.1.2), ∃ (y : ρ.1.2), ρ.2 ⟨ρ.1.1.2, x⟩ = { type := ρ.1.2, val := y } }) (fun ρ =>
        ρ.1.1.1.1.2 ρ.1.1.1.2 → ρ.1.1.2) (fun ρ x => Exists.choose (ρ.2 x)) (Transfer.Prog.assumeProof ((ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u)) × ρ.1.2) × Type v) × (Sigma ρ.1.1.2 → GermKit.D)) (fun ρ =>
        ∀ (x : ρ.1.1.1.2 ρ.1.1.2), ∃ y, ρ.2 ⟨ρ.1.1.2, x⟩ = { type := ρ.1.2, val := y }) (∀ (x : Obj.El q38), ∃ y, ieval g (ISigma.mk i x) = ibox y) q278 h) (Arr q38 B) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q174 (q179.run (q182.run (q195.run
        (q270.run i))))⟩, q180 (q182.run (q195.run (q270.run i)))⟩, q183 (q195.run (q270.run i))⟩, q186 (q195.run (q270.run i))⟩, q196 (q270.run i)⟩, q271 i⟩) q279 q288 :); (Transfer.doneBase q270.stage _ q289 :) :);
        (Transfer.dischargeProof _ _ _ h _ q269 q290 :) :); (Transfer.discharge _ _ q25 _ _ q194 q291 :) :); (Transfer.dischargeFixed _ _ _ _ _ q185 q292 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q175 q179) q293 :) :);
        (Transfer.discharge _ _ q13 _ _ q178 q295 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q173 (Type 4) (Type 3)) q296 :)
      have q324 := fun (q1 : ShelfModel.Stage) => have q322 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 I.obj q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ I.obj _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type (u + 1)) q6 _ q7 _ (fun i => Type u) q5 (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) :); have q9 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q321 := (fun (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → q2 (q10.run i) → Type u) (q12 : Rep q10.stage A q11) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ I.obj _
        (fun i => q2 (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q3 q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type u) q13 _ A _ q11 q14 q12 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Sigma ρ.2) _ _ q15 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type (max u 3)) (GermKit.U.standard (Type (max u 3))) _ q17 _ (fun i => Sigma (q11 i)) (@Transfer.Prog.models_empty q10.stage) q16 :);
        have q19 := (@Transfer.tr_std q10.stage (Type (v + 1)) GermKit.D :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ Dyn _ (fun i => GermKit.D) q18 q19 :);
        have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :); have q320 := (fun (q22 : Reidx q10.stage) (q23 : (i : ShelfModel.Sample) → @Sigma.{3, u} (q2 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q22 i)))
        (q11 (@Reidx.run (@Reidx.stage q1 q10) q22 i)) → GermKit.D.{v}) (q24 : Rep q22.stage g q23) => have q318 := (fun (q26 : Reidx q22.stage) (q27 : (i : ShelfModel.Sample) → q2 (q10.run (q22.run (q26.run i))))
        (q28 : Rep q26.stage i q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ I.obj _ (fun i => q2 (q10.run (q22.run (q26.run i)))) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q10) q22) q26) :); have q30 := (@Transfer.tr_std q26.stage (Type (u + 1)) (Type u) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type (u + 1)) q6 _ q7 _ (fun i => Type u) q29 q30 :);
        have q32 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q13 _ A _ (fun i => q11 (q22.run (q26.run i))) q31 (Rep.reidx (Rep.reidx q12 q22) q26) :); have q33 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) I.obj _ i _ q27 q32 q28 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I.obj q7 A i) _ q33 :); have q317 := (fun (q35 : Reidx q26.stage) (q36 : (i : ShelfModel.Sample) → q11 (q22.run (q26.run
        (q35.run i))) (q27 (q35.run i))) (q37 : Rep q35.stage x q36) => have q39 := (@Transfer.tr_std q35.stage (Type (v + 1)) (Type v) :); have q43 := (@Transfer.tr_std q35.stage (Type (u + 1)) (Type u) :); have q44 := (Rep.reidx
        (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q22) q26) q35 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ I.obj _ (fun i => q2 (q10.run (q22.run (q26.run (q35.run i)))))
        (@Transfer.Prog.models_empty q35.stage) q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type (u + 1)) q6 _ q7 _ (fun i => Type u) q45 q43 :); have q47 := (Rep.reidx (Rep.reidx (Rep.reidx q12 q22) q26) q35 :);
        have q48 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q13 _ A _ (fun i => q11 (q22.run (q26.run (q35.run i)))) q46 q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I.obj _ i _ (fun i => q27
        (q35.run i)) q48 (Rep.reidx q28 q35) :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I.obj q7 A i) _ q49 :); have q316 := (fun (q40 : ShelfModel.Sample → Type v) (q41 : Rep q35.stage B q40) => have q116 := (fun
        (q51 : Obj.El q38) (q52 : Reidx q35.stage) (q53 : (i : ShelfModel.Sample) → q11 (q22.run (q26.run (q35.run (q52.run i)))) (q27 (q35.run (q52.run i)))) (q54 : Rep q52.stage q51 q53) => have q103 := (fun (q68 : ShelfModel.Stage) =>
        have q101 := (fun (q69 : ShelfModel.Sample → Type 3) (q70 : Rep q68 I.obj q69) => have q100 := (fun (q71 : Reidx q68) (q72 : (i : ShelfModel.Sample) → q69 (q71.run i)) (q73 : Rep q71.stage i q72) =>
        have q74 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ I.obj _ (fun i => q69 (q71.run i)) (@Transfer.Prog.models_empty q71.stage) (Rep.reidx q70 q71) :); have q75 := (@Transfer.tr_std q71.stage (Type (u + 1)) (Type u) :);
        have q76 := (Transfer.Prog.models_push _ (fun ρ => Type (u + 1)) q6 _ q7 _ (fun i => Type u) q74 q75 :); have q77 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q76 :); have q99 := (fun (q78 : Reidx q71.stage)
        (q79 : (i : ShelfModel.Sample) → q69 (q71.run (q78.run i)) → Type u) (q80 : Rep q78.stage A q79) => have q81 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ I.obj _ (fun i => q69 (q71.run (q78.run i)))
        (@Transfer.Prog.models_empty q78.stage) (Rep.reidx (Rep.reidx q70 q71) q78) :); have q82 := (@Transfer.tr_std q78.stage (Type (u + 1)) (Type u) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type (u + 1)) q6 _ q7 _ (fun i =>
        Type u) q81 q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q13 _ A _ q79 q83 q80 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I.obj _ i _ (fun i => q72 (q78.run i)) q84
        (Rep.reidx q73 q78) :); have q86 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I.obj q7 A i) _ q85 :); have q98 := (fun (q87 : Reidx q78.stage) (q88 : (i : ShelfModel.Sample) → q79 (q87.run i) (q72 (q78.run (q87.run i))))
        (q89 : Rep q87.stage q51 q88) => have q90 := (Rep.reidx (Rep.reidx (Rep.reidx q70 q71) q78) q87 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ I.obj _ (fun i => q69 (q71.run (q78.run (q87.run i))))
        (@Transfer.Prog.models_empty q87.stage) q90 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type u) q13 _ A _ (fun i => q79 (q87.run i)) q91 (Rep.reidx q80 q87) :); have q93 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2) I.obj _ i _ (fun i => q72 (q78.run (q87.run i))) q92 (Rep.reidx (Rep.reidx q73 q78) q87) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ρ.2) q38 _ q51 _ q88 q93 q89 :); have q95 := (Transfer.Prog.rep_readType _
        (fun ρ => Sigma ρ.2) _ _ q92 :); have q97 := (@Transfer.Prog.fits q87.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u)) × ρ.1.2) × ρ.1.2 ρ.2) (fun ρ => Sigma ρ.1.1.2) (fun ρ => ⟨ρ.1.2, ρ.2⟩) (Transfer.Prog.push
        ((ρ : (ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u)) × ρ.1.2) (fun ρ => ρ.1.2 ρ.2) q38 q96 q51) q17 (fun i => ⟨⟨⟨⟨PUnit.unit, q69 (q71.run (q78.run (q87.run i)))⟩, q79 (q87.run i)⟩, q72 (q78.run (q87.run i))⟩, q88 i⟩) q94 q95 :);
        (Transfer.doneBase q87.stage _ q97 :) :); (Transfer.discharge _ _ q38 _ _ q86 q98 :) :); (Transfer.discharge _ _ q13 _ _ q77 q99 :) :); (Transfer.discharge _ _ _ _ _ q70 q100 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q68 (Type 4) (Type 3)) q101 :) :); have q114 := (fun (q55 : Obj.El B) (q56 : Reidx q52.stage) (q57 : (i : ShelfModel.Sample) → q40 (q52.run (q56.run i))) (q58 : Rep q56.stage q55 q57) =>
        have q59 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ I.obj _ (fun i => q2 (q10.run (q22.run (q26.run (q35.run (q52.run (q56.run i))))))) (@Transfer.Prog.models_empty q56.stage) (@Rep.reidx _ q4 _ I.obj _
        (@Rep.reidx _ q4 _ I.obj _ q44 q52) q56) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type u) q13 _ A _ (fun i => q11 (q22.run (q26.run (q35.run (q52.run (q56.run i)))))) q59 (Rep.reidx
        (@Rep.reidx _ q13 _ A _ q47 q52) q56) :); have q61 := (Transfer.Prog.rep_readType _ (fun ρ => Sigma ρ.2) _ _ q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type (max 3 u)) (GermKit.U.standard (Type (max 3 u))) _ q17 _
        (fun i => Sigma (q11 (q22.run (q26.run (q35.run (q52.run (q56.run i))))))) (@Transfer.Prog.models_empty q56.stage) q61 :); have q63 := (@Transfer.tr_std q56.stage (Type (v + 1)) GermKit.D :); have q64 := (Transfer.Prog.models_push _
        (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ Dyn _ (fun i => GermKit.D) q62 q63 :); have q65 := (Rep.reidx (@Rep.reidx _ q25 _ g _ (@Rep.reidx _ q25 _ g _ (@Rep.reidx _ q25 _ g q23 q24 q26) q35) q52) q56 :);
        have q67 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q66 _ g _ (fun i => q23 (q26.run (q35.run (q52.run (q56.run i))))) q64 q65 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I.obj _ i _ (fun i => q27
        (q35.run (q52.run (q56.run i)))) q60 (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i _ (Rep.reidx q28 q35) q52) q56) :); have q105 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ρ.2) q38 _ q51 _ (fun i => q53 (q56.run i)) q104
        (Rep.reidx q54 q56) :); have q106 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q103) _ q105 :); have q108 := (@Transfer.Prog.models_push q56.stage ((ρ : (_ : (_ : PUnit.{1}) × Type (max 3 u)) × Type
        (v + 1)) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q17 q107 (ISigma.mk i q51) (fun i => ⟨⟨⟨PUnit.unit, Sigma (q11 (q22.run (q26.run (q35.run (q52.run (q56.run i))))))⟩, GermKit.D⟩, q23 (q26.run (q35.run (q52.run (q56.run i))))⟩) (fun i =>
        ⟨q27 (q35.run (q52.run (q56.run i))), q53 (q56.run i)⟩) q67 q106 :); have q109 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q17 Dyn g (ISigma.mk i q51)) _ q108 :); have q110 := (Transfer.Prog.models_push _ (fun ρ =>
        Type v) q42 _ B _ (fun i => q40 (q52.run (q56.run i))) (@Transfer.Prog.models_empty q56.stage) (Rep.reidx (Rep.reidx q41 q52) q56) :); have q111 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) B _ q55 _ q57 q110 q58 :);
        have q112 := (Transfer.Prog.rep_read _ _ _ _ _ (@ibox._proof_1 B q55) _ q111 :); (Transfer.tr_eq _ _ (ieval g (ISigma.mk i q51)) (ibox q55) _ _ q109 q112 :) :); (@Transfer.tr_ex q52.stage B (fun i => q40 (q52.run i)) (fun y =>
        ieval g (ISigma.mk i q51) = ibox y) (fun i y => q23 (q26.run (q35.run (q52.run i))) ⟨q27 (q35.run (q52.run i)), q53 i⟩ = { type := q40 (q52.run i), val := y }) (Rep.reidx q41 q52) q114 :) :); have q117 := (Transfer.tr_all q38 _ (fun
        (x : Obj.El q38) => ∃ (y : Obj.El B), ieval g (ISigma.mk i x) = ibox y) (fun i x => ∃ y, q23 (q26.run (q35.run i)) ⟨q27 (q35.run i), x⟩ = { type := q40 i, val := y }) q50 q116 :); have q315 := (fun (q118 : Reidx q35.stage)
        (q119 : ∀ (i : ShelfModel.Sample) (x : q11 (q22.run (q26.run (q35.run (q118.run i)))) (q27 (q35.run (q118.run i)))), ∃ y, q23 (q26.run (q35.run (q118.run i))) ⟨q27 (q35.run
        (q118.run i)), x⟩ = { type := q40 (q118.run i), val := y }) => let q120 := (q118.stage :); have q121 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ I.obj _ (fun i => q2 (q10.run (q22.run (q26.run (q35.run (q118.run i))))))
        (@Transfer.Prog.models_empty q120) (@Rep.reidx _ q4 _ I.obj _ q44 q118) :); have q122 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type u) q13 _ A _ (fun i => q11 (q22.run (q26.run (q35.run (q118.run i))))) q121
        (Rep.reidx q47 q118) :); have q123 := (Transfer.Prog.rep_readType _ (fun ρ => Sigma ρ.2) _ _ q122 :); have q124 := (Transfer.Prog.models_push _ (fun ρ => Type (max 3 u)) (GermKit.U.standard (Type (max 3 u))) _ q17 _ (fun i => Sigma
        (q11 (q22.run (q26.run (q35.run (q118.run i)))))) (@Transfer.Prog.models_empty q120) q123 :); have q125 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ Dyn _ (fun i => GermKit.D) q124
        (@Transfer.tr_std q120 (Type (v + 1)) GermKit.D) :); have q126 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q66 _ g _ (fun i => q23 (q26.run (q35.run (q118.run i)))) q125 (@Rep.reidx _ q25 _ g _ (@Rep.reidx _ q25 _ g _
        (@Rep.reidx _ q25 _ g q23 q24 q26) q35) q118) :); have q162 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q161) _ (@Transfer.Prog.models_push q120 _ _ q38 q96 x _ _ (@Transfer.Prog.models_push q120 _ _ _ _ i _ _ q122
        (@Rep.reidx _ _ _ i _ (Rep.reidx q28 q35) q118)) (@Rep.reidx _ q38 _ x q36 q37 q118)) :); have q163 := (@Transfer.Prog.models_push q120 ((ρ : (_ : (_ : PUnit.{1}) × Type (max 3 u)) × Type (v + 1)) × (ρ.1.2 → ρ.2)) (fun ρ =>
        ρ.1.1.2) q17 q107 (ISigma.mk i x) (fun i => ⟨⟨⟨PUnit.unit, Sigma (q11 (q22.run (q26.run (q35.run (q118.run i)))))⟩, GermKit.D⟩, q23 (q26.run (q35.run (q118.run i)))⟩) (fun i => ⟨q27 (q35.run (q118.run i)), q36
        (q118.run i)⟩) q126 q162 :); have q164 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q17 Dyn g (ISigma.mk i x)) _ q163 :); have q166 := (Transfer.Prog.models_push _ (fun ρ => Type v) q42 _ B _ (fun i => q40 (q118.run i))
        (@Transfer.Prog.models_empty q120) (Rep.reidx q41 q118) :); have q167 := (Transfer.Prog.models_push _ (fun ρ => Type (u + 1)) q6 _ q7 _ (fun i => Type u) q121 (@Transfer.tr_std q120 (Type (u + 1)) (Type u)) :);
        have q168 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q13 _ A _ (fun i => q11 (q22.run (q26.run (q35.run (q118.run i))))) q167 (Rep.reidx q47 q118) :); have q169 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) I.obj _ i _ (fun i => q27 (q35.run (q118.run i))) q168 (Rep.reidx (Rep.reidx q28 q35) q118) :); have q170 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I.obj q7 A i) _ q169 :);
        have q171 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ q38 _ (fun i => q11 (q22.run (q26.run (q35.run (q118.run i)))) (q27 (q35.run (q118.run i)))) (@Transfer.Prog.models_empty q120) q170 :);
        have q172 := (Transfer.Prog.models_push _ (fun ρ => Type v) q42 _ B _ (fun i => q40 (q118.run i)) q171 (Rep.reidx q41 q118) :); have q299 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ I.obj _ (fun i => q2 (q10.run (q22.run
        (q26.run (q35.run (q118.run i)))))) (@Transfer.Prog.models_empty q120) (@Rep.reidx _ q4 _ I.obj _ q44 q118) :); have q300 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type u) q13 _ A _ (fun i => q11 (q22.run (q26.run (q35.run
        (q118.run i))))) q299 (Rep.reidx q47 q118) :); have q301 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I.obj _ i _ (fun i => q27 (q35.run (q118.run i))) q300 (Rep.reidx (Rep.reidx q28 q35) q118) :);
        have q302 := (Transfer.Prog.models_push _ (fun ρ => Type v) q42 _ B _ (fun i => q40 (q118.run i)) q301 (Rep.reidx q41 q118) :); have q303 := (Transfer.Prog.models_push _ (fun
        (ρ : @Sigma.{max (max 4 3 (u + 1)) 3, v + 1} (@Sigma.{max 4 3 (u + 1), 3} (@Sigma.{4, max 3 (u + 1)} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) =>
        ρ.2 → Type u) fun (ρ : @Sigma.{4, max 3 (u + 1)} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) => ρ.2 → Type u) => ρ.1.2) fun
        (ρ : @Sigma.{max 4 3 (u + 1), 3} (@Sigma.{4, max 3 (u + 1)} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) => ρ.2 → Type u) fun
        (ρ : @Sigma.{4, max 3 (u + 1)} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) => ρ.2 → Type u) => ρ.1.2) => Type v) =>
        @Sigma.{3, u} ρ.1.1.1.2 ρ.1.1.2 → GermKit.D.{v}) q25 _ g _ (fun i => q23 (q26.run (q35.run (q118.run i)))) q302 (@Rep.reidx _ q25 _ g _ (@Rep.reidx _ q25 _ g _ (@Rep.reidx _ q25 _ g q23 q24 q26) q35) q118) :);
        have q304 := (@Transfer.Prog.models_assumeProof q120
        (@Sigma.{max (max (max 4 3 (u + 1)) 3) (v + 1), max (max 3 u) (v + 1)} (@Sigma.{max (max 4 3 (u + 1)) 3, v + 1} (@Sigma.{max 4 3 (u + 1), 3} (@Sigma.{4, max 3 (u + 1)} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun
        (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) => ρ.2 → Type u) fun (ρ : @Sigma.{4, max 3 (u + 1)} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) =>
        Type 3) => ρ.2 → Type u) => ρ.1.2) fun (ρ : @Sigma.{max 4 3 (u + 1), 3} (@Sigma.{4, max 3 (u + 1)} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) =>
        ρ.2 → Type u) fun (ρ : @Sigma.{4, max 3 (u + 1)} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) => ρ.2 → Type u) => ρ.1.2) => Type v) fun
        (ρ : @Sigma.{max (max 4 3 (u + 1)) 3, v + 1} (@Sigma.{max 4 3 (u + 1), 3} (@Sigma.{4, max 3 (u + 1)} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) =>
        ρ.2 → Type u) fun (ρ : @Sigma.{4, max 3 (u + 1)} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) => ρ.2 → Type u) => ρ.1.2) fun
        (ρ : @Sigma.{max 4 3 (u + 1), 3} (@Sigma.{4, max 3 (u + 1)} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) => ρ.2 → Type u) fun
        (ρ : @Sigma.{4, max 3 (u + 1)} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) => ρ.2 → Type u) => ρ.1.2) => Type v) =>
        @Sigma.{3, u} ρ.1.1.1.2 ρ.1.1.2 → GermKit.D.{v}) (fun ρ => ∀ (x : ρ.1.1.1.2 ρ.1.1.2), ∃ y, ρ.2 ⟨ρ.1.1.2, x⟩ = { type := ρ.1.2, val := y }) (∀ (x : Obj.El q38), ∃ (y : Obj.El B), ieval g (ISigma.mk i x) = ibox y) q278 h (fun i =>
        ⟨⟨⟨⟨⟨PUnit.unit, q2 (q10.run (q22.run (q26.run (q35.run (q118.run i)))))⟩, q11 (q22.run (q26.run (q35.run (q118.run i))))⟩, q27 (q35.run (q118.run i))⟩, q40 (q118.run i)⟩, q23 (q26.run (q35.run (q118.run i)))⟩) q119 q303 :);
        have q305 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q298) _ q304 :); have q306 := (@Transfer.Prog.models_push q120 ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => ρ.1.2 → ρ.2) (Arr q38 B) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type u) (fun ρ => Type v) q42 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty q38) B) (unboxMap g i B h) (fun i => ⟨⟨PUnit.unit, q11 (q22.run (q26.run (q35.run
        (q118.run i)))) (q27 (q35.run (q118.run i)))⟩, q40 (q118.run i)⟩) (fun (i : ShelfModel.Sample) (x : q11 (q22.run (q26.run (q35.run (q118.run i)))) (q27 (q35.run (q118.run i)))) => Exists.choose (p := fun (y : q40 (q118.run i)) =>
        q23 (q26.run (q35.run (q118.run i))) (Sigma.mk (β := q11 (q22.run (q26.run (q35.run (q118.run i))))) (q27 (q35.run (q118.run i))) x) = { type := q40 (q118.run i), val := y }) ((⟨Sigma.mk (β := fun
        (ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u)) × ρ.1.2) × Type v) => Sigma.{3, u} (α := ρ.1.1.1.2) ρ.1.1.2 → GermKit.D) (Sigma.mk.{max (max 4 3 (u + 1)) 3, v + 1} (β := fun
        (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u)) × ρ.1.2) => Type v) (Sigma.mk.{max 4 3 (u + 1), 3} (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u)) => ρ.1.2) (Sigma.mk.{4, max 3 (u + 1)} (β := fun
        (ρ : (_ : PUnit.{1}) × Type 3) => ρ.2 → Type u) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type 3) PUnit.unit (q2 (q10.run (q22.run (q26.run (q35.run (q118.run i))))))) (q11 (q22.run (q26.run (q35.run (q118.run i)))))) (q27 (q35.run
        (q118.run i)))) (q40 (q118.run i))) (q23 (q26.run (q35.run
        (q118.run i)))), q119 i⟩ : { ρ : (ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u)) × ρ.1.2) × Type v) × (Sigma.{3, u} (α := ρ.1.1.1.2) ρ.1.1.2 → GermKit.D) // ∀ (x : ρ.1.1.1.2 ρ.1.1.2), ∃ (y : ρ.1.2), ρ.2 (Sigma.mk
                                       (β := ρ.1.1.1.2) ρ.1.1.2 x) = { type := ρ.1.2, val := y : GermKit.D.{v} } }).2 x)) q172 q305 :); have q307 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q38 _ x _ (fun i => q36 (q118.run i)) q306
        (@Rep.reidx _ q38 _ x q36 q37 q118) :); have q308 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q38 B (unboxMap g i B h) x) _ q307 :); have q309 := (@Transfer.Prog.models_push q120 ((_ : PUnit.{1}) × Type v) (fun ρ => ρ.2) B
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type v) q42 Transfer.Prog.empty B) q165 (fun i => ⟨PUnit.unit, q40 (q118.run i)⟩) (fun (i : ShelfModel.Sample) => Exists.choose (p := fun (y : q40 (q118.run i)) => q23 (q26.run (q35.run
        (q118.run i))) (Sigma.mk (β := q11 (q22.run (q26.run (q35.run (q118.run i))))) (q27 (q35.run (q118.run i))) (q36 (q118.run i))) = { type := q40 (q118.run i), val := y }) ((⟨Sigma.mk (β := fun
        (ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u)) × ρ.1.2) × Type v) => Sigma.{3, u} (α := ρ.1.1.1.2) ρ.1.1.2 → GermKit.D) (Sigma.mk.{max (max 4 3 (u + 1)) 3, v + 1} (β := fun
        (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u)) × ρ.1.2) => Type v) (Sigma.mk.{max 4 3 (u + 1), 3} (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u)) => ρ.1.2) (Sigma.mk.{4, max 3 (u + 1)} (β := fun
        (ρ : (_ : PUnit.{1}) × Type 3) => ρ.2 → Type u) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type 3) PUnit.unit (q2 (q10.run (q22.run (q26.run (q35.run (q118.run i))))))) (q11 (q22.run (q26.run (q35.run (q118.run i)))))) (q27 (q35.run
        (q118.run i)))) (q40 (q118.run i))) (q23 (q26.run (q35.run
        (q118.run i)))), q119 i⟩ : { ρ : (ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u)) × ρ.1.2) × Type v) × (Sigma.{3, u} (α := ρ.1.1.1.2) ρ.1.1.2 → GermKit.D) // ∀ (x : ρ.1.1.1.2 ρ.1.1.2), ∃ (y : ρ.1.2), ρ.2 (Sigma.mk
                                       (β := ρ.1.1.1.2) ρ.1.1.2 x) = { type := ρ.1.2, val := y : GermKit.D.{v} } }).2 (q36 (q118.run i)))) q166 q308 :); have q310 := (Transfer.Prog.rep_read _ _ _ _ _ (@ibox._proof_1 B q165) _ q309 :);
        have q311 := (Transfer.tr_eq _ _ (ieval g (ISigma.mk i x)) (ibox q165) _ _ q164 q310 :); have q313 := (fun (q312 : ShelfModel.Sample) => q0 _ _ _ (q36 (q118.run q312)) _ (q119 q312) :); (Transfer.doneBase q120 _
        (Transfer.finish _ _ q311 q313) :) :); (Transfer.dischargeProof _ _ _ h _ q117 q315 :) :); (Transfer.dischargeFixed _ _ _ _ _ q39 q316 :) :); (Transfer.discharge _ _ q38 _ _ q34 q317 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx
        (Rep.reidx q3 q10) q22) q318 :) :); (Transfer.discharge _ _ q25 _ _ q21 q320 :) :); (Transfer.discharge _ _ q13 _ _ q9 q321 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q322 :)
      exact Transfer.doneClose _ _ q324); clear A unboxMap_spec g i B h x; intro capture A g i x B h)
  exact (h x).choose_spec

end

instance testable_prod (A : Obj) (B : Obj) [ha : Testable A] [hb : Testable B] :
    Testable (A ×ᵢ B) := by
  obtain ⟨_,m,h⟩ := ha
  obtain ⟨_,n,k⟩ := hb
  exact ⟨inferInstance,m+n,by
    (suffices q0 : ∀ (A : Type u_1) (capture : ℕ), Nat.card A ≤ capture ^ m → ∀ (B : Type u_2), Nat.card B ≤ capture ^ n → Nat.card (A × B) ≤ capture ^ (m + n) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q41 := fun (q1 : ShelfModel.Stage) => have q39 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 A q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ A _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 A) _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard A) _ (fun i => Nat.card (q2 i))
          (@Transfer.Prog.models_empty q1) q7 :); have q37 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 horizonN q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ horizonN _ q4 q8 q5 :);
          have q10 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2 ^ m) _ _ q9 :); have q36 := (fun (q11 : Reidx q1) (q12 : ∀ (i : ShelfModel.Sample), Nat.card (q2 (q11.run i)) ≤ q4 (q11.run i) ^ m) =>
          have q13 := (@Transfer.tr_std q11.stage (Type (u_2 + 1)) (Type u_2) :); have q35 := (fun (q14 : ShelfModel.Sample → Type u_2) (q15 : Rep q11.stage B q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type u_2)
          (GermKit.U.standard (Type u_2)) _ B _ q14 (@Transfer.Prog.models_empty q11.stage) q15 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 B) _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
          (hcard B) _ (fun i => Nat.card (q14 i)) (@Transfer.Prog.models_empty q11.stage) q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ horizonN _ (fun i => q4 (q11.run i)) q18 (Rep.reidx q5 q11) :);
          have q20 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2 ^ n) _ _ q19 :); have q34 := (fun (q21 : Reidx q11.stage) (q22 : ∀ (i : ShelfModel.Sample), Nat.card (q14 (q21.run i)) ≤ q4 (q11.run (q21.run i)) ^ n) =>
          have q23 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ A _ (fun i => q2 (q11.run (q21.run i))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx q3 q11) q21) :);
          have q24 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ B _ (fun i => q14 (q21.run i)) q23 (Rep.reidx q15 q21) :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q24 :);
          have q26 := (Transfer.Prog.models_push _ (fun ρ => Type (max u_1 u_2)) (GermKit.U.standard (Type (max u_1 u_2))) _ (ProdObj A B) _ (fun i => q2 (q11.run (q21.run i)) × q14 (q21.run i))
          (@Transfer.Prog.models_empty q21.stage) q25 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (ProdObj A B)) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard (ProdObj A B)) _
          (fun i => Nat.card (q2 (q11.run (q21.run i)) × q14 (q21.run i))) (@Transfer.Prog.models_empty q21.stage) q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ horizonN _ (fun i => q4 (q11.run (q21.run i))) q28
          (Rep.reidx (Rep.reidx q5 q11) q21) :); have q30 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2 ^ (m + n)) _ _ q29 :); have q32 := (fun (q31 : ShelfModel.Sample) => q0 _ _ (q12 (q21.run q31)) _ (q22 q31) :);
          have q33 := (Transfer.finish (underN horizonN (hcard (ProdObj A B)) (m + n)) _ q30 q32 :); (Transfer.doneBase q21.stage _ q33 :) :); (Transfer.dischargeProof _ _ _ k _ q20 q34 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ q13 q35 :) :); (Transfer.dischargeProof _ _ _ h _ q10 q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q37 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q39 :)
        exact Transfer.doneClose _ _ q41); rename_i qc1 qc0; clear A B qc1 h qc0 k; intro A capture h B k)
    rw [Nat.card_prod,pow_add]
    exact Nat.mul_le_mul h k⟩

instance testable_sub (A : Obj) (p : IPred A) [ha : Testable A] : Testable (ISub p) := by
  obtain ⟨fin,m,h⟩ := ha
  exact ⟨inferInstance,m,by
    (suffices q0 : ∀ (A : Type u_1), Finite A → ∀ (capture : ℕ), Nat.card A ≤ capture ^ m → ∀ (p : A → Prop), Nat.card (Subtype p) ≤ capture ^ m from (by
        set_option backward.isDefEq.respectTransparency false in
        have q41 := fun (q1 : ShelfModel.Stage) => have q39 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 A q2) => have q4 := (Transfer.tr_fact (IsHFinite A) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
          (PUnit.{1}) _ _ _ A _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q38 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
          (GermKit.U.standard (Type u_1)) _ A _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 A) _ q9 :);
          have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard A) _ (fun i => Nat.card (q2 (q5.run i))) (@Transfer.Prog.models_empty q5.stage) q10 :); have q36 := (fun (q7 : ShelfModel.Sample → ℕ)
          (q8 : Rep q5.stage horizonN q7) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ horizonN _ q7 q11 q8 :); have q13 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2 ^ m) _ _ q12 :); have q35 := (fun
          (q14 : Reidx q5.stage) (q15 : ∀ (i : ShelfModel.Sample), Nat.card (q2 (q5.run (q14.run i))) ≤ q7 (q14.run i) ^ m) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ A _ (fun i => q2
          (q5.run (q14.run i))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx q3 q5) q14) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q16
          (@Transfer.tr_std q14.stage Type Prop) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q17 :); have q34 := (fun (q19 : Reidx q14.stage) (q20 : (i : ShelfModel.Sample) → q2 (q5.run (q14.run
          (q19.run i))) → Prop) (q21 : Rep q19.stage p q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ A _ (fun i => q2 (q5.run (q14.run (q19.run i))))
          (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q14) q19) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred A) _ p _ q20 q22 q21 :); have q24 := (Transfer.Prog.rep_readType _
          (fun ρ => Subtype ρ.2) _ _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ (ISub p) _ (fun i => Subtype (q20 i)) (@Transfer.Prog.models_empty q19.stage) q24 :);
          have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (ISub p)) _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard (ISub p)) _ (fun i => Nat.card (Subtype (q20 i)))
          (@Transfer.Prog.models_empty q19.stage) q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ horizonN _ (fun i => q7 (q14.run (q19.run i))) q27 (Rep.reidx (Rep.reidx q8 q14) q19) :);
          have q29 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2 ^ m) _ _ q28 :); have q32 := (fun (q30 : ShelfModel.Sample) => q0 _ (q6 (q14.run (q19.run q30))) _ (q15 (q19.run q30)) (q20 q30) :); have q33 := (Transfer.finish
          (underN horizonN (hcard (ISub p)) m) _ q29 q32 :); (Transfer.doneBase q19.stage _ q33 :) :); (Transfer.discharge _ _ (IPred A) _ _ q18 q34 :) :); (Transfer.dischargeProof _ _ _ h _ q13 q35 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q5.stage Type ℕ) q36 :) :); (Transfer.dischargeProof _ _ _ fin _ q4 q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q39 :)
        exact Transfer.doneClose _ _ q41); clear A p fin h; intro A fin capture h p)
    exact (Nat.card_le_card_of_injective _ Subtype.val_injective).trans h⟩

instance testable_sigma (I : Obj) (A : I ⟶ᵢ fixed (Type v))
    [ha : Testable I] [hb : ∀ i, Testable (A i)] : Testable (ISigma A) := by
  obtain ⟨fin,m,h⟩ := ha
  have f : ∀ i, HFinite (A i) := fun i => (hb i).finite
  constructor
  · (suffices q0 : ∀ (I : Type u_1), Finite I → ∀ (A : I → Type v), (∀ (i : I), Finite (A i)) → Finite (Sigma A) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q44 := fun (q1 : ShelfModel.Stage) => have q42 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q4 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
          (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q41 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
          (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q8 := (@Transfer.tr_std q5.stage (Type (v + 1)) (Type v) :); have q9 := (Transfer.Prog.models_push _
          (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ (fixed (Type v)) _ (fun i => Type v) q7 q8 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q39 := (fun (q11 : Reidx q5.stage)
          (q12 : (i : ShelfModel.Sample) → q2 (q5.run (q11.run i)) → Type v) (q13 : Rep q11.stage A q12) => have q26 := (fun (q14 : Obj.El I) (q15 : Reidx q11.stage) (q16 : (i : ShelfModel.Sample) → q2 (q5.run (q11.run (q15.run i))))
          (q17 : Rep q15.stage q14 q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q5.run (q11.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx
          (Rep.reidx (Rep.reidx q3 q5) q11) q15) :); have q19 := (@Transfer.tr_std q15.stage (Type (v + 1)) (Type v) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ (fixed
          (Type v)) _ (fun i => Type v) q18 q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed (Type v))) _ A _ (fun i => q12 (q15.run i)) q20 (Rep.reidx q13 q15) :);
          have q22 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q14 _ q16 q21 q17 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed (Type v)) A q14) _ q22 :); have q24 := (Transfer.Prog.models_push _
          (fun ρ => Type v) (GermKit.U.standard (Type v)) _ (ieval A q14) _ (fun i => q12 (q15.run i) (q16 i)) (@Transfer.Prog.models_empty q15.stage) q23 :); have q25 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q24 :);
          (Transfer.tr_fact (IsHFinite (ieval A q14)) _ q25 :) :); have q27 := (@Transfer.tr_all q11.stage I (fun i => q2 (q5.run (q11.run i))) (fun i => HFinite (ieval A i)) (fun i i_1 => Finite (q12 i i_1)) (Rep.reidx
          (Rep.reidx q3 q5) q11) q26 :); have q38 := (fun (q28 : Reidx q11.stage) (q29 : ∀ (i : ShelfModel.Sample) (i_1 : q2 (q5.run (q11.run (q28.run i)))), Finite (q12 (q28.run i) i_1)) => have q30 := (Transfer.Prog.models_push _
          (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q5.run (q11.run (q28.run i)))) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q11) q28) :);
          have q31 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) (Arr I (fixed (Type v))) _ A _ (fun i => q12 (q28.run i)) q30 (Rep.reidx q13 q28) :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Sigma ρ.2) _ _ q31 :);
          have q33 := (Transfer.Prog.models_push _ (fun ρ => Type (max v u_1)) (GermKit.U.standard (Type (max v u_1))) _ (ISigma A) _ (fun i => Sigma (q12 (q28.run i))) (@Transfer.Prog.models_empty q28.stage) q32 :);
          have q34 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q33 :); have q36 := (fun (q35 : ShelfModel.Sample) => q0 _ (q6 (q11.run (q28.run q35))) _ (q29 q35) :); have q37 := (Transfer.finish _ _ (Transfer.tr_fact
          (IsHFinite (ISigma A)) _ q34) q36 :); (Transfer.doneBase q28.stage _ q37 :) :); (Transfer.dischargeProof _ _ _ f _ q27 q38 :) :); (Transfer.discharge _ _ (Arr I (fixed (Type v))) _ _ q10 q39 :) :);
          (Transfer.dischargeProof _ _ _ fin _ q4 q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q42 :)
        exact Transfer.doneClose _ _ q44); clear I A hb fin h f; intro I fin A f)
    let := Fintype.ofFinite I
    let (i : I) := Fintype.ofFinite (A i)
    infer_instance
  by_cases e : Nonempty I
  swap
  · exact ⟨0,by
      (suffices q0 : ∀ (I : Type u_1), ¬Nonempty I → ∀ (A : I → Type v) (capture : ℕ), Nat.card (Sigma A) ≤ capture ^ 0 from (by
          set_option backward.isDefEq.respectTransparency false in
          have q34 := fun (q1 : ShelfModel.Stage) => have q32 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q4 := (Transfer.tr_not _ _ (Transfer.tr_nonempty _ _ q3) :); have q31 := (fun (q5 : Reidx q1)
            (q6 : ∀ (i : ShelfModel.Sample), ¬Nonempty (q2 (q5.run i))) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage)
            (Rep.reidx q3 q5) :); have q8 := (@Transfer.tr_std q5.stage (Type (v + 1)) (Type v) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ (fixed (Type v)) _ (fun i =>
            Type v) q7 q8 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q29 := (fun (q11 : Reidx q5.stage) (q12 : (i : ShelfModel.Sample) → q2 (q5.run (q11.run i)) → Type v)
            (q13 : Rep q11.stage A q12) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q5.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx
            (Rep.reidx q3 q5) q11) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) (Arr I (fixed (Type v))) _ A _ q12 q16 q13 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Sigma ρ.2) _ _ q17 :);
            have q19 := (Transfer.Prog.models_push _ (fun ρ => Type (max v u_1)) (GermKit.U.standard (Type (max v u_1))) _ (ISigma A) _ (fun i => Sigma (q12 i)) (@Transfer.Prog.models_empty q11.stage) q18 :);
            have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (ISigma A)) _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard (ISigma A)) _ (fun i => Nat.card (Sigma (q12 i)))
            (@Transfer.Prog.models_empty q11.stage) q20 :); have q27 := (fun (q14 : ShelfModel.Sample → ℕ) (q15 : Rep q11.stage horizonN q14) => have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ horizonN _ q14 q21 q15 :);
            have q23 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2 ^ 0) _ _ q22 :); have q25 := (fun (q24 : ShelfModel.Sample) => q0 _ (q6 (q11.run q24)) (q12 q24) (q14 q24) :); have q26 := (Transfer.finish (underN horizonN (hcard
            (ISigma A)) 0) _ q23 q25 :); (Transfer.doneBase q11.stage _ q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11.stage Type ℕ) q27 :) :); (Transfer.discharge _ _ (Arr I (fixed (Type v))) _ _ q10 q29 :) :);
            (Transfer.dischargeProof _ _ _ e _ q4 q31 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q32 :)
          exact Transfer.doneClose _ _ q34); clear I A hb fin h f e; intro I e A capture)
      have : IsEmpty (Sigma A) := ⟨fun x => e ⟨x.1⟩⟩
      simp⟩
  obtain ⟨i,g⟩ : ∃ i : I, (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Type _) × ((delta% ρ.2) → Type v)) × (delta% (delta% ρ.1).2)) (fun ρ => Nat.card (Sigma (delta% (delta% ρ.1).2)) ≤ Nat.card
    (delta% (delta% (delta% ρ.1).1).2) * Nat.card ((delta% (delta% ρ.1).2) (delta% ρ.2))) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type _) × ((delta% ρ.2) → Type v)) (fun ρ => (delta% (delta% ρ.1).2)) I (Transfer.Prog.push
    ((_ : PUnit.{1}) × Type _) (fun ρ => (delta% ρ.2) → Type v) (Arr I (fixed (Type v))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I) A) i)) := by
    (suffices q0 : ∀ (I : Type u_1), Finite I → ∀ (A : I → Type v), (∀ (i : I), Finite (A i)) → Nonempty I → ∃ i, Nat.card (Sigma A) ≤ Nat.card I * Nat.card (A i) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q56 := fun (q1 : ShelfModel.Stage) => have q54 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q4 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
          (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q53 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
          (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q8 := (@Transfer.tr_std q5.stage (Type (v + 1)) (Type v) :); have q9 := (Transfer.Prog.models_push _
          (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ (fixed (Type v)) _ (fun i => Type v) q7 q8 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q51 := (fun (q11 : Reidx q5.stage)
          (q12 : (i : ShelfModel.Sample) → q2 (q5.run (q11.run i)) → Type v) (q13 : Rep q11.stage A q12) => have q26 := (fun (q14 : Obj.El I) (q15 : Reidx q11.stage) (q16 : (i : ShelfModel.Sample) → q2 (q5.run (q11.run (q15.run i))))
          (q17 : Rep q15.stage q14 q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q5.run (q11.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx
          (Rep.reidx (Rep.reidx q3 q5) q11) q15) :); have q19 := (@Transfer.tr_std q15.stage (Type (v + 1)) (Type v) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ (fixed
          (Type v)) _ (fun i => Type v) q18 q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed (Type v))) _ A _ (fun i => q12 (q15.run i)) q20 (Rep.reidx q13 q15) :);
          have q22 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q14 _ q16 q21 q17 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed (Type v)) A q14) _ q22 :); have q24 := (Transfer.Prog.models_push _
          (fun ρ => Type v) (GermKit.U.standard (Type v)) _ (ieval A q14) _ (fun i => q12 (q15.run i) (q16 i)) (@Transfer.Prog.models_empty q15.stage) q23 :); have q25 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q24 :);
          (Transfer.tr_fact (IsHFinite (ieval A q14)) _ q25 :) :); have q27 := (@Transfer.tr_all q11.stage I (fun i => q2 (q5.run (q11.run i))) (fun i => HFinite (ieval A i)) (fun i i_1 => Finite (q12 i i_1)) (Rep.reidx
          (Rep.reidx q3 q5) q11) q26 :); have q50 := (fun (q28 : Reidx q11.stage) (q29 : ∀ (i : ShelfModel.Sample) (i_1 : q2 (q5.run (q11.run (q28.run i)))), Finite (q12 (q28.run i) i_1)) => have q30 := (Transfer.tr_nonempty _ _ (Rep.reidx
          (Rep.reidx (Rep.reidx q3 q5) q11) q28) :); have q49 := (fun (q31 : Reidx q28.stage) (q32 : ∀ (i : ShelfModel.Sample), Nonempty (q2 (q5.run (q11.run (q28.run (q31.run i)))))) => have q33 := (Rep.reidx (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q5) q11) q28) q31 :); have q43 := (fun (q34 : Obj.El I) (q35 : Reidx q31.stage) (q36 : (i : ShelfModel.Sample) → q2 (q5.run (q11.run (q28.run (q31.run (q35.run i)))))) (q37 : Rep q35.stage q34 q36) =>
          have q38 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q5.run (q11.run (q28.run (q31.run (q35.run i)))))) (@Transfer.Prog.models_empty q35.stage)
          (@Rep.reidx _ _ _ I _ q33 q35) :); have q39 := (Rep.reidx (@Rep.reidx _ _ _ A _ (@Rep.reidx _ _ _ A q12 q13 q28) q31) q35 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) (Arr I (fixed (Type v))) _ A _
          (fun i => q12 (q28.run (q31.run (q35.run i)))) q38 q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q34 _ q36 q40 q37 :); (Transfer.Prog.tr_readProp _ (fun ρ => Nat.card
          (Sigma ρ.1.2) ≤ Nat.card ρ.1.1.2 * Nat.card (ρ.1.2 ρ.2)) _ _ q41 :) :); have q44 := (@Transfer.tr_ex q31.stage I (fun i => q2 (q5.run (q11.run (q28.run (q31.run i))))) (fun i => Transfer.Prog.readProp
          ((ρ : (ρ : (_ : PUnit.{1}) × Type u_1) × (ρ.2 → Type v)) × ρ.1.2) (fun ρ => Nat.card (Sigma ρ.1.2) ≤ Nat.card ρ.1.1.2 * Nat.card (ρ.1.2 ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type u_1) × (ρ.2 → Type v)) (fun ρ =>
          ρ.1.2) I (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → Type v) (Arr I (fixed (Type v))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) A) i))
          (fun i i_1 => Nat.card (Sigma (q12 (q28.run (q31.run i)))) ≤ Nat.card (q2 (q5.run (q11.run (q28.run (q31.run i))))) * Nat.card (q12 (q28.run (q31.run i)) i_1)) q33 q43 :); have q47 := (fun (q45 : ShelfModel.Sample) => q0 _ (q6
          (q11.run (q28.run (q31.run q45)))) _ (q29 (q31.run q45)) (q32 q45) :); (Transfer.doneBase q31.stage _ (Transfer.finish _ _ q44 q47) :) :); (Transfer.dischargeProof _ _ _ e _ q30 q49 :) :);
          (Transfer.dischargeProof _ _ _ f _ q27 q50 :) :); (Transfer.discharge _ _ (Arr I (fixed (Type v))) _ _ q10 q51 :) :); (Transfer.dischargeProof _ _ _ fin _ q4 q53 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q54 :)
        exact Transfer.doneClose _ _ q56); clear I A hb fin h f e; intro I fin A f e)
    let := Fintype.ofFinite I
    obtain ⟨i,hi⟩ := Finite.exists_max (fun i => Nat.card (A i))
    refine ⟨i, ?_⟩

    rw [Nat.card_sigma]
    calc
      _ ≤ ∑ _j : I, Nat.card (A i) := Finset.sum_le_sum (fun j _ => hi j)
      _ = _ := by simp [Nat.card_eq_fintype_card]
  obtain ⟨n,k⟩ := (hb i).card
  refine ⟨m+n,?_⟩
  (suffices q0 : ∀ (I : Type u_1) (capture : ℕ), Nat.card I ≤ capture ^ m → ∀ (A : I → Type v) (i : I), Nat.card (A i) ≤ capture ^ n → Nat.card (Sigma A) ≤ Nat.card I * Nat.card (A i) → Nat.card (Sigma A) ≤ capture ^ (m + n) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q20 := Arr I (fixed (Type v))
      have q67 := fun (q1 : ShelfModel.Stage) => have q65 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 I) _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard I) _ (fun i => Nat.card (q2 i))
        (@Transfer.Prog.models_empty q1) q7 :); have q63 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 horizonN q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ horizonN _ q4 q8 q5 :);
        have q10 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2 ^ m) _ _ q9 :); have q62 := (fun (q11 : Reidx q1) (q12 : ∀ (i : ShelfModel.Sample), Nat.card (q2 (q11.run i)) ≤ q4 (q11.run i) ^ m) =>
        have q13 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q3 q11) :); have q14 := (@Transfer.tr_std q11.stage
        (Type (v + 1)) (Type v) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ (fixed (Type v)) _ (fun i => Type v) q13 q14 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q15 :); have q61 := (fun (q17 : Reidx q11.stage) (q18 : (i : ShelfModel.Sample) → q2 (q11.run (q17.run i)) → Type v) (q19 : Rep q17.stage A q18) => have q59 := (fun (q21 : Reidx q17.stage)
        (q22 : (i : ShelfModel.Sample) → q2 (q11.run (q17.run (q21.run i)))) (q23 : Rep q21.stage i q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q11.run (q17.run
        (q21.run i)))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q11) q17) q21) :); have q25 := (@Transfer.tr_std q21.stage (Type (v + 1)) (Type v) :); have q26 := (Transfer.Prog.models_push _ (fun ρ =>
        Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ (fixed (Type v)) _ (fun i => Type v) q24 q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q20 _ A _ (fun i => q18 (q21.run i)) q26 (Rep.reidx q19 q21) :);
        have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ q22 q27 q23 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed (Type v)) A i) _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ =>
        Type v) (GermKit.U.standard (Type v)) _ (ieval A i) _ (fun i => q18 (q21.run i) (q22 i)) (@Transfer.Prog.models_empty q21.stage) q29 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (ieval A i)) _ q30 :);
        have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard (ieval A i)) _ (fun i => Nat.card (q18 (q21.run i) (q22 i))) (@Transfer.Prog.models_empty q21.stage) q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ =>
        ℕ) (fixed ℕ) _ horizonN _ (fun i => q4 (q11.run (q17.run (q21.run i)))) q32 (Rep.reidx (Rep.reidx (Rep.reidx q5 q11) q17) q21) :); have q34 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2 ^ n) _ _ q33 :); have q58 := (fun
        (q35 : Reidx q21.stage) (q36 : ∀ (i : ShelfModel.Sample), Nat.card (q18 (q21.run (q35.run i)) (q22 (q35.run i))) ≤ q4 (q11.run (q17.run (q21.run (q35.run i)))) ^ n) => have q37 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q11) q17) q21) q35 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q11.run (q17.run (q21.run (q35.run i)))))
        (@Transfer.Prog.models_empty q35.stage) q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) q20 _ A _ (fun i => q18 (q21.run (q35.run i))) q38 (Rep.reidx (Rep.reidx q19 q21) q35) :);
        have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ (fun i => q22 (q35.run i)) q39 (Rep.reidx q23 q35) :); have q41 := (Transfer.Prog.tr_readProp _ (fun ρ => Nat.card (Sigma ρ.1.2) ≤ Nat.card ρ.1.1.2 * Nat.card
        (ρ.1.2 ρ.2)) _ _ q40 :); have q57 := (fun (q42 : Reidx q35.stage) (q43 : ∀ (i : ShelfModel.Sample), Nat.card (Sigma (q18 (q21.run (q35.run (q42.run i))))) ≤ Nat.card (q2 (q11.run (q17.run (q21.run (q35.run
        (q42.run i)))))) * Nat.card (q18 (q21.run (q35.run (q42.run i))) (q22 (q35.run (q42.run i))))) => have q44 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q11.run (q17.run
        (q21.run (q35.run (q42.run i)))))) (@Transfer.Prog.models_empty q42.stage) (@Rep.reidx _ _ _ I _ q37 q42) :); have q45 := (Rep.reidx (Rep.reidx (Rep.reidx q19 q21) q35) q42 :); have q46 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.2 → Type v) q20 _ A _ (fun i => q18 (q21.run (q35.run (q42.run i)))) q44 q45 :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => Sigma ρ.2) _ _ q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type (max v u_1))
        (GermKit.U.standard (Type (max v u_1))) _ (ISigma A) _ (fun i => Sigma (q18 (q21.run (q35.run (q42.run i))))) (@Transfer.Prog.models_empty q42.stage) q47 :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1
        (ISigma A)) _ q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard (ISigma A)) _ (fun i => Nat.card (Sigma (q18 (q21.run (q35.run (q42.run i)))))) (@Transfer.Prog.models_empty q42.stage) q49 :);
        have q51 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ horizonN _ (fun i => q4 (q11.run (q17.run (q21.run (q35.run (q42.run i)))))) q50 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx
        (Rep.reidx q5 q11) q17) q21) q35) q42) :); have q52 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2 ^ (m + n)) _ _ q51 :); have q55 := (fun (q53 : ShelfModel.Sample) => q0 _ _ (q12 (q17.run (q21.run (q35.run
        (q42.run q53))))) _ _ (q36 (q42.run q53)) (q43 q53) :); have q56 := (Transfer.finish (underN horizonN (hcard (ISigma A)) (m + n)) _ q52 q55 :); (Transfer.doneBase q42.stage _ q56 :) :);
        (Transfer.dischargeProof _ _ _ g _ q41 q57 :) :); (Transfer.dischargeProof _ _ _ k _ q34 q58 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q11) q17) q59 :) :); (Transfer.discharge _ _ q20 _ _ q16 q61 :) :);
        (Transfer.dischargeProof _ _ _ h _ q10 q62 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q63 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q65 :)
      exact Transfer.doneClose _ _ q67); clear I A hb fin h f e i g k; intro I capture h A i k g)
  rw [pow_add]
  exact g.trans (Nat.mul_le_mul h k)

theorem plot_ipack {I : Probe} {A : I → Obj} {B : I → Obj} [∀ i, Testable (A i)]
    {f : ∀ i, A i → B i} (hA : Plot A) (hB : Plot B) (hf : Plot f) :
    Plot (fun i => ipack (f i)) := by
  obtain ⟨A,rfl⟩ := hA.internal
  let z (i) (x) := ibox (f i x)
  have hz : Legal (fun p : ISigma A => z (ISigma.fst p) (ISigma.snd p)) := by
    unfold z
    exact fun I_1 =>
            plot_fun fun J r x a =>
              plot_ibox
                (Plot.app
                  (Plot.app (Plot.asLegal hf J)
                    (Transfer.Prog.plot_read
                      ((ρ : (ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u_1)) × Sigma ρ.2) (fun ρ => ρ.1.1.2)
                      (fun ρ => ρ.2.fst)
                      (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u_1))
                        (fun ρ => Sigma ρ.2)
                        (legal_auto
                          (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → Type u_1)
                            (↑I ⟶ᵢ fixed (Type u_1))
                            (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3))
                              Transfer.Prog.empty ↑I)
                            A)
                          J)
                        ‹Plot x›)))
                  (Transfer.Prog.plot_read
                    ((ρ : (ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u_1)) × Sigma ρ.2)
                    (fun ρ => ρ.1.2 ρ.2.fst) (fun ρ => ρ.2.snd)
                    (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u_1))
                      (fun ρ => Sigma ρ.2)
                      (legal_auto
                        (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → Type u_1)
                          (↑I ⟶ᵢ fixed (Type u_1))
                          (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3))
                            Transfer.Prog.empty ↑I)
                          A)
                        J)
                      ‹Plot x›)))
  obtain ⟨g,hg⟩ := hz.internal
  have spec (i : I) (x : A i) : g (ISigma.mk i x) = ibox (f i x) :=
    (congrFun hg _).symm.trans (ISigma.apply_mk z i x)


  have hw (i : I) (x : A i) : ∃ y : B i, g (ISigma.mk i x) = ibox y := ⟨_,spec i x⟩
  have e : (fun i => ipack (f i)) = fun i => unboxMap g i (B i) (hw i) := by
    funext i
    have eq : f i = unboxMap g i (B i) (hw i) :=
      funext fun x => ibox_inj ((spec i x).symm.trans (unboxMap_spec ..))
    exact arr_ext fun x => (ipack_apply_of_internal ⟨_,eq⟩ x).trans (congrFun eq x)
  rw [e]
  exact Transfer.Prog.plot_read
          { ρ :
            (ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u_1)) × ρ.1.2) × Type u_2) ×
              (Sigma ρ.1.1.2 → GermKit.D) //
            ∀ (x : ρ.1.1.1.2 ρ.1.1.2), ∃ (y : ρ.1.2), ρ.2 ⟨ρ.1.1.2, x⟩ = { type := ρ.1.2, val := y } }
          (fun
              (ρ :
                { ρ :
                  (ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u_1)) × ρ.1.2) × Type u_2) ×
                    (Sigma ρ.1.1.2 → GermKit.D) //
                  ∀ (x : ρ.1.1.1.2 ρ.1.1.2),
                    ∃ (y : ρ.1.2), ρ.2 ⟨ρ.1.1.2, x⟩ = { type := ρ.1.2, val := y } }) =>
            ρ.1.1.1.1.2 ρ.1.1.1.2 → ρ.1.1.2)
          (fun
              (ρ :
                { ρ :
                  (ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u_1)) × ρ.1.2) × Type u_2) ×
                    (Sigma ρ.1.1.2 → GermKit.D) //
                  ∀ (x : ρ.1.1.1.2 ρ.1.1.2),
                    ∃ (y : ρ.1.2), ρ.2 ⟨ρ.1.1.2, x⟩ = { type := ρ.1.2, val := y } })
              (x : ρ.1.1.1.1.2 ρ.1.1.1.2) =>
            Exists.choose
              ((fun
                    (ρ :
                      { ρ :
                        (ρ :
                          (_ : (ρ : (ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u_1)) × ρ.1.2) ×
                            Type u_2) ×
                          (Sigma ρ.1.1.2 → GermKit.D) //
                        ∀ (x : ρ.1.1.1.2 ρ.1.1.2),
                          ∃ (y : ρ.1.2), ρ.2 ⟨ρ.1.1.2, x⟩ = { type := ρ.1.2, val := y } })
                    (x : ρ.1.1.1.1.2 ρ.1.1.1.2) =>
                  ρ.2 x)
                ρ x))
          (Transfer.Prog.plot_assumeProof
            ((ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u_1)) × ρ.1.2) × Type u_2) ×
              (Sigma ρ.1.1.2 → GermKit.D))
            (fun
                (ρ :
                  (ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u_1)) × ρ.1.2) × Type u_2) ×
                    (Sigma ρ.1.1.2 → GermKit.D)) =>
              ∀ (x : ρ.1.1.1.2 ρ.1.1.2), ∃ (y : ρ.1.2), ρ.2 ⟨ρ.1.1.2, x⟩ = { type := ρ.1.2, val := y })
            (Transfer.Prog.plot_push
              ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u_1)) × ρ.1.2) × Type u_2)
              (fun (ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u_1)) × ρ.1.2) × Type u_2) =>
                Sigma ρ.1.1.2 → GermKit.D)
              (Transfer.Prog.plot_push ((ρ : (ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u_1)) × ρ.1.2)
                (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u_1)) × ρ.1.2) => Type u_2)
                (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u_1))
                  (fun (ρ : (ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u_1)) => ρ.1.2)
                  (legal_auto
                    (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3)
                      (fun (ρ : (_ : PUnit.{1}) × Type 3) => ρ.2 → Type u_1) (↑I ⟶ᵢ fixed (Type u_1))
                      (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type 3)
                        (GermKit.U.standard (Type 3)) Transfer.Prog.empty I.1)
                      A)
                    I)
                  (plot_id I))
                hB)
              (legal_auto g I)))


/-- Pack a predicate on an internal type. Junk if not an internal predicate. -/
def ppred {A : Obj} (p : A → Prop) : IPred A :=
  ipack (fun x => std (p x))

theorem mem_ppred {A : Obj} [Testable A] {p : A → Prop}
    (hp : Legal p) (a : A) : a ∈ ppred p ↔ p a := by
  unfold ppred
  change Truth _ ↔ _
  rw [ipack_apply (by exact fun I => plot_fun fun J r x a => Plot.app (legal_std_prop J) (Plot.app (hp J) ‹Plot x›)),truth_std]

theorem plot_ppred {I : Probe} {A : I → Obj} [∀ i, Testable (A i)]
    {p : ∀ i, A i → Prop} (hA : Plot A) (hp : Plot p) :
    Plot (fun i => ppred (p i)) := by unfold ppred; exact plot_ipack hA (legal_auto (fixed Prop) I) (plot_fun fun J r x a => Plot.app (legal_std_prop J) (Plot.app (Plot.app (Plot.asLegal hp J) (Plot.app (legal_ieval_const r J)
      (plot_id J))) ‹Plot x›))

section


def iAll {A : Obj} (p : IPred A) : Prop := Transfer.Prog.readProp ((ρ : (_ : PUnit.{1}) × Type _) × ((delta% ρ.2) → Prop)) (fun ρ => ∀ (x : (delta% (delta% ρ.1).2)), (delta% ρ.2) x) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ =>
  (delta% ρ.2) → Prop) (IPred A) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty A) p)

theorem iAll_iff {A : Obj} (p : IPred A) : iAll p ↔ ∀ x, x ∈ p := by
  (suffices q0 : ∀ {A : Type u_1} (p : A → Prop), (∀ (x : A), p x) ↔ ∀ (x : A), p x from (by
      set_option backward.isDefEq.respectTransparency false in
      have q32 := fun (q1 : ShelfModel.Stage) => have q30 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 A q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ A _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q4 (@Transfer.tr_std q1 Type Prop) :);
        have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q29 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → Prop) (q9 : Rep q7.stage p q8) => have q10 := (Transfer.Prog.models_push _
        (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ A _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop)
        (IPred A) _ p _ q8 q10 q9 :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (x : ρ.1.2), ρ.2 x) _ _ q11 :); have q24 := (fun (q13 : Obj.El A) (q14 : Reidx q7.stage) (q15 : (i : ShelfModel.Sample) → q2 (q7.run (q14.run i)))
        (q16 : Rep q14.stage q13 q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ A _ (fun i => q2 (q7.run (q14.run i))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx
        (Rep.reidx q3 q7) q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q17 (@Transfer.tr_std q14.stage Type Prop) :); have q19 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.2 → ρ.2) (Arr A (fixed Prop)) _ p _ (fun i => q8 (q14.run i)) q18 (Rep.reidx q9 q14) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ q13 _ q15 q19 q16 :);
        have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A (fixed Prop) p q13) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval p q13) _ (fun i => q8 (q14.run i) (q15 i))
        (@Transfer.Prog.models_empty q14.stage) q21 :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q22 :) :); have q25 := (Transfer.tr_all _ _ (fun x => x ∈ p) _ (Rep.reidx q3 q7) q24 :); have q27 := (fun (q26 : ShelfModel.Sample) =>
        @q0 (q2 (q7.run q26)) (q8 q26) :); have q28 := (Transfer.finish _ _ (Transfer.tr_iff (iAll p) _ _ _ q12 q25) q27 :); (Transfer.doneBase q7.stage _ q28 :) :); (Transfer.discharge _ _ (IPred A) _ _ q6 q29 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q30 :)
      exact Transfer.doneClose _ _ q32); clear A p; intro A p)
  rfl

variable {I : Probe} {A : I → Obj} [∀ i, Testable (A i)] {p : ∀ i, A i → Prop}

theorem plot_internal_forall (hA : Plot A) (hp : Plot p) :
    Plot (fun i => ∀ x, p i x) := by
  have e : (fun i => ∀ x, p i x) = fun i => iAll (ppred (p i)) :=
    funext fun i => propext ((iAll_iff _).trans
      (forall_congr' fun _ => mem_ppred (hp.legal i) _)).symm
  rw [e]
  exact Transfer.Prog.plot_readProp ((ρ : (_ : PUnit.{1}) × Type u_1) × (ρ.2 → Prop))
          (fun ρ => ∀ (x : ρ.1.2), ρ.2 x)
          (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → Prop)
            (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type u_1) (legal_auto Transfer.Prog.empty I) hA)
            (plot_ppred hA hp))


theorem plot_internal_exists (hA : Plot A) (hp : Plot p) :
    Plot (fun i => ∃ x, p i x) := by
  have e : (fun i => ∃ x, p i x) = (fun i => ¬ ∀ x, ¬p i x) := by simp
  rw [e]
  exact Plot.app (legal_not I)
          (plot_internal_forall hA
            (plot_fun fun J r x a =>
              Plot.app (legal_not J)
                (Plot.app (Plot.app (Plot.asLegal hp J) (Plot.app (legal_ieval_const r J) (plot_id J)))
                  ‹Plot x›)))

end
theorem legal_truthData : Legal truthData := by
  unfold truthData
  exact fun I => plot_fun fun J r x a => Plot.app (legal_std_prop J) ‹Plot x›

end OAI.NumberTheory.RankCircuits.NSA
