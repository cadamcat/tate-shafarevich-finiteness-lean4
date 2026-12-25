-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.NSA.Internal
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Internal equivalences and permutations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w

/-- Internal equivalences -/
def HEquiv (A : Obj.{u}) (B : Obj.{v}) : Obj := Transfer.Prog.readType ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => (delta% (delta% ρ.1).2) ≃ (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type v)
  (GermKit.U.standard (Type v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty A) B)

/-- Internal permutations -/
abbrev HPerm (A : Obj.{u}) : Obj := HEquiv A A

variable {A : Obj.{u}} {B : Obj.{v}} {C : Obj.{w}}

def HEquiv.eval (f : HEquiv A B) (x : A) : B := Transfer.Prog.read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × ((delta% (delta% ρ.1).2) ≃ (delta% ρ.2))) × (delta% (delta% (delta% ρ.1).1).2)) (fun ρ =>
  (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => DFunLike.coe (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × ((delta% (delta% ρ.1).2) ≃ (delta% ρ.2))) (fun ρ =>
  (delta% (delta% (delta% ρ.1).1).2)) A (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => (delta% (delta% ρ.1).2) ≃ (delta% ρ.2)) (HEquiv A B) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type v)
  (GermKit.U.standard (Type v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty A) B) f) x) B (by
                                                    (set_option backward.isDefEq.respectTransparency false in
                                                     have q27 := fun (q1 : ShelfModel.Stage) => have q25 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 A q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type u)
                                                       (GermKit.U.standard (Type u)) _ A _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q23 := (fun (q4 : ShelfModel.Sample → Type v) (q5 : Rep q1 B q4) =>
                                                       have q7 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ B _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q7 :);
                                                       have q22 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) ≃ q4 (q9.run i)) (q11 : Rep q9.stage f q10) => have q20 := (fun (q12 : Reidx q9.stage)
                                                       (q13 : (i : ShelfModel.Sample) → q2 (q9.run (q12.run i))) (q14 : Rep q12.stage x q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _
                                                       (fun i => q2 (q9.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q9) q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type v)
                                                       (GermKit.U.standard (Type v)) _ B _ (fun i => q4 (q9.run (q12.run i))) q15 (Rep.reidx (Rep.reidx q5 q9) q12) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.2)
                                                       (HEquiv A B) _ f _ (fun i => q10 (q12.run i)) q16 (Rep.reidx q11 q12) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ x _ q13 q17 q14 :);
                                                       have q19 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.2) (fun ρ => DFunLike.coe ρ.1.2 ρ.2) _ B _ q18 (Rep.reidx (Rep.reidx q5 q9) q12) :); (Transfer.doneBase q12.stage _ q19 :) :);
                                                       (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q9) q20 :) :); (Transfer.discharge _ _ (HEquiv A B) _ _ q8 q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (v + 1))
                                                       (Type v)) q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q25 :)
                                                     exact Transfer.doneClose _ _ q27))

instance : CoeFun (HEquiv A B) (fun _ => A → B) := ⟨HEquiv.eval⟩

def hsymm (f : HEquiv A B) : HEquiv B A := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × ((delta% (delta% ρ.1).2) ≃ (delta% ρ.2))) (fun ρ => (delta% (delta% ρ.1).2) ≃ (delta% (delta% (delta% ρ.1).1).2)) (fun ρ =>
  Equiv.symm (delta% ρ.2)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => (delta% (delta% ρ.1).2) ≃ (delta% ρ.2)) (HEquiv A B) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type v) (GermKit.U.standard
  (Type v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty A) B) f) (HEquiv B A) (by
                                               (set_option backward.isDefEq.respectTransparency false in
                                                have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 A q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type u)
                                                  (GermKit.U.standard (Type u)) _ A _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q20 := (fun (q4 : ShelfModel.Sample → Type v) (q5 : Rep q1 B q4) =>
                                                  have q7 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ B _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q7 :);
                                                  have q19 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) ≃ q4 (q9.run i)) (q11 : Rep q9.stage f q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type u)
                                                  (GermKit.U.standard (Type u)) _ A _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type v)
                                                  (GermKit.U.standard (Type v)) _ B _ (fun i => q4 (q9.run i)) q12 (Rep.reidx q5 q9) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv A B) _ f _ q10 q13 q11 :);
                                                  have q15 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ B _ (fun i => q4 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q5 q9) :);
                                                  have q16 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q2 (q9.run i)) q15 (Rep.reidx q3 q9) :); have q17 := (Transfer.Prog.rep_readType _
                                                  (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q16 :); have q18 := (@Transfer.Prog.fits q9.stage ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.2 ≃ ρ.1.1.2) (fun ρ =>
                                                  Equiv.symm ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv A B) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type v)
                                                  (GermKit.U.standard (Type v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty A) B) f) (HEquiv B A) (fun i => ⟨⟨⟨PUnit.unit, q2
                                                  (q9.run i)⟩, q4 (q9.run i)⟩, q10 i⟩) q14 q17 :); (Transfer.doneBase q9.stage _ q18 :) :); (Transfer.discharge _ _ (HEquiv A B) _ _ q8 q19 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                  (@Transfer.tr_std q1 (Type (v + 1)) (Type v)) q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q22 :)
                                                exact Transfer.doneClose _ _ q24))
def hetrans (f : HEquiv A B) (g : HEquiv B C) : HEquiv A C := Transfer.Prog.read
  ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × Type w) × ((delta% (delta% (delta% ρ.1).1).2) ≃ (delta% (delta% ρ.1).2))) × ((delta% (delta% (delta% ρ.1).1).2) ≃ (delta% (delta% ρ.1).2))) (fun ρ =>
  (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) ≃ (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Equiv.trans (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
  ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × Type w) × ((delta% (delta% (delta% ρ.1).1).2) ≃ (delta% (delta% ρ.1).2))) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) ≃ (delta% (delta% ρ.1).2)) (HEquiv B C) (Transfer.Prog.push
  ((_ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × Type w) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) ≃ (delta% (delta% ρ.1).2)) (HEquiv A B) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => Type w)
  (GermKit.U.standard (Type w)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type v) (GermKit.U.standard (Type v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty A) B) C) f) g)
  (HEquiv A C) (by
                                                                  (set_option backward.isDefEq.respectTransparency false in
                                                                   have q36 := fun (q1 : ShelfModel.Stage) => have q34 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 A q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type u)
                                                                     (GermKit.U.standard (Type u)) _ A _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q32 := (fun (q4 : ShelfModel.Sample → Type v) (q5 : Rep q1 B q4) =>
                                                                     have q7 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ B _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                     ρ.1.2 ≃ ρ.2) _ _ q7 :); have q31 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) ≃ q4 (q9.run i)) (q11 : Rep q9.stage f q10) =>
                                                                     have q12 := (@Transfer.tr_std q9.stage (Type (w + 1)) (Type w) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ B _ (fun i =>
                                                                     q4 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q5 q9) :); have q30 := (fun (q13 : ShelfModel.Sample → Type w) (q14 : Rep q9.stage C q13) =>
                                                                     have q16 := (Transfer.Prog.models_push _ (fun ρ => Type w) (GermKit.U.standard (Type w)) _ C _ q13 q15 q14 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                     ρ.1.2 ≃ ρ.2) _ _ q16 :); have q29 := (fun (q18 : Reidx q9.stage) (q19 : (i : ShelfModel.Sample) → q4 (q9.run (q18.run i)) ≃ q13 (q18.run i)) (q20 : Rep q18.stage g q19) =>
                                                                     have q21 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q2 (q9.run (q18.run i))) (@Transfer.Prog.models_empty q18.stage)
                                                                     (Rep.reidx (Rep.reidx q3 q9) q18) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ B _ (fun i => q4 (q9.run (q18.run i))) q21
                                                                     (Rep.reidx (Rep.reidx q5 q9) q18) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type w) (GermKit.U.standard (Type w)) _ C _ (fun i => q13 (q18.run i)) q22
                                                                     (Rep.reidx q14 q18) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 ≃ ρ.1.2) (HEquiv A B) _ f _ (fun i => q10 (q18.run i)) q23 (Rep.reidx q11 q18) :);
                                                                     have q25 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 ≃ ρ.1.2) (HEquiv B C) _ g _ q19 q24 q20 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type w)
                                                                     (GermKit.U.standard (Type w)) _ C _ (fun i => q13 (q18.run i)) q21 (Rep.reidx q14 q18) :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q26 :);
                                                                     have q28 := (@Transfer.Prog.fits q18.stage ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × Type w) × (ρ.1.1.2 ≃ ρ.1.2)) × (ρ.1.1.2 ≃ ρ.1.2)) (fun ρ =>
                                                                     ρ.1.1.1.1.2 ≃ ρ.1.1.2) (fun ρ => Equiv.trans ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × Type w) × (ρ.1.1.2 ≃ ρ.1.2)) (fun ρ =>
                                                                     ρ.1.1.2 ≃ ρ.1.2) (HEquiv B C) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × Type w) (fun ρ => ρ.1.1.2 ≃ ρ.1.2) (HEquiv A B) (Transfer.Prog.push
                                                                     ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => Type w) (GermKit.U.standard (Type w)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type v)
                                                                     (GermKit.U.standard (Type v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty A) B) C) f) g) (HEquiv A C) (fun i =>
                                                                     ⟨⟨⟨⟨⟨PUnit.unit, q2 (q9.run (q18.run i))⟩, q4 (q9.run (q18.run i))⟩, q13 (q18.run i)⟩, q10 (q18.run i)⟩, q19 i⟩) q25 q27 :); (Transfer.doneBase q18.stage _ q28 :) :);
                                                                     (Transfer.discharge _ _ (HEquiv B C) _ _ q17 q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ q12 q30 :) :); (Transfer.discharge _ _ (HEquiv A B) _ _ q8 q31 :) :);
                                                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (v + 1)) (Type v)) q32 :) :);
                                                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q34 :)
                                                                   exact Transfer.doneClose _ _ q36))

@[simp] theorem hsymm_symm (f : HEquiv A B) : hsymm (hsymm f) = f := by (suffices q0 : ∀ {A : Type u} {B : Type v} (f : A ≃ B), Equiv.symm (Equiv.symm f) = f from (by
                                                                            set_option backward.isDefEq.respectTransparency false in
                                                                            have q35 := fun (q12 : ShelfModel.Stage) => have q33 := (fun (q13 : ShelfModel.Sample → Type v) (q14 : Rep q12 B q13) => have q17 := (Transfer.Prog.models_push _
                                                                              (fun ρ => Type v) (GermKit.U.standard (Type v)) _ B _ q13 (@Transfer.Prog.models_empty q12) q14 :); have q31 := (fun (q15 : ShelfModel.Sample → Type u)
                                                                              (q16 : Rep q12 A q15) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ q15 q17 q16 :);
                                                                              have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q18 :); have q30 := (fun (q20 : Reidx q12) (q21 : (i : ShelfModel.Sample) → q13
                                                                              (q20.run i) ≃ q15 (q20.run i)) (q22 : Rep q20.stage (hsymm f) q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard
                                                                              (Type v)) _ B _ (fun i => q13 (q20.run i)) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx q14 q20) :); have q24 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                              Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q15 (q20.run i)) q23 (Rep.reidx q16 q20) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.2)
                                                                              (HEquiv B A) _ (hsymm f) _ q21 q24 q22 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q15
                                                                              (q20.run i)) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx q16 q20) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard
                                                                              (Type v)) _ B _ (fun i => q13 (q20.run i)) q26 (Rep.reidx q14 q20) :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q27 :);
                                                                              have q29 := (@Transfer.Prog.fits q20.stage ((ρ : (_ : (_ : PUnit.{1}) × Type v) × Type u) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.2 ≃ ρ.1.1.2) (fun ρ => Equiv.symm ρ.2)
                                                                              (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type v) × Type u) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv B A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type v) (fun ρ => Type u)
                                                                              (GermKit.U.standard (Type u)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type v) (GermKit.U.standard (Type v)) Transfer.Prog.empty B) A) (hsymm f)) (HEquiv A B)
                                                                              (fun i => ⟨⟨⟨PUnit.unit, q13 (q20.run i)⟩, q15 (q20.run i)⟩, q21 i⟩) q25 q28 :); (Transfer.doneBase q20.stage _ q29 :) :); (Transfer.discharge _ _
                                                                              (HEquiv B A) _ _ q19 q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 (Type (u + 1)) (Type u)) q31 :) :);
                                                                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 (Type (v + 1)) (Type v)) q33 :)
                                                                            have q59 := fun (q36 : ShelfModel.Stage) => have q57 := (fun (q37 : ShelfModel.Sample → Type u) (q38 : Rep q36 A q37) => have q41 := (Transfer.Prog.models_push _
                                                                              (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ q37 (@Transfer.Prog.models_empty q36) q38 :); have q55 := (fun (q39 : ShelfModel.Sample → Type v)
                                                                              (q40 : Rep q36 B q39) => have q42 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ B _ q39 q41 q40 :);
                                                                              have q43 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q42 :); have q54 := (fun (q44 : Reidx q36) (q45 : (i : ShelfModel.Sample) → q37
                                                                              (q44.run i) ≃ q39 (q44.run i)) (q46 : Rep q44.stage f q45) => have q47 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _
                                                                              (fun i => q37 (q44.run i)) (@Transfer.Prog.models_empty q44.stage) (Rep.reidx q38 q44) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type v)
                                                                              (GermKit.U.standard (Type v)) _ B _ (fun i => q39 (q44.run i)) q47 (Rep.reidx q40 q44) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.2)
                                                                              (HEquiv A B) _ f _ q45 q48 q46 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ B _ (fun i => q39 (q44.run i))
                                                                              (@Transfer.Prog.models_empty q44.stage) (Rep.reidx q40 q44) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _
                                                                              (fun i => q37 (q44.run i)) q50 (Rep.reidx q38 q44) :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q51 :);
                                                                              have q53 := (@Transfer.Prog.fits q44.stage ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.2 ≃ ρ.1.1.2) (fun ρ => Equiv.symm ρ.2)
                                                                              (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv A B) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type v)
                                                                              (GermKit.U.standard (Type v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty A) B) f) (HEquiv B A) (fun i =>
                                                                              ⟨⟨⟨PUnit.unit, q37 (q44.run i)⟩, q39 (q44.run i)⟩, q45 i⟩) q49 q52 :); (Transfer.doneBase q44.stage _ q53 :) :); (Transfer.discharge _ _
                                                                              (HEquiv A B) _ _ q43 q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q36 (Type (v + 1)) (Type v)) q55 :) :);
                                                                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q36 (Type (u + 1)) (Type u)) q57 :)
                                                                            have q78 := fun (q1 : ShelfModel.Stage) => have q76 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 A q2) => have q6 := (Transfer.Prog.models_push _
                                                                              (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q74 := (fun (q4 : ShelfModel.Sample → Type v)
                                                                              (q5 : Rep q1 B q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ B _ q4 q6 q5 :);
                                                                              have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q7 :); have q73 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) ≃ q4
                                                                              (q9.run i)) (q11 : Rep q9.stage f q10) => have q60 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q2 (q9.run i))
                                                                              (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ B _
                                                                              (fun i => q4 (q9.run i)) q60 (Rep.reidx q5 q9) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv A B) _ f _ q10 q61 q11 :);
                                                                              have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q59) _ q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type v)
                                                                              (GermKit.U.standard (Type v)) _ B _ (fun i => q4 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q5 q9) :); have q65 := (Transfer.Prog.models_push _
                                                                              (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q2 (q9.run i)) q64 (Rep.reidx q3 q9) :); have q66 := (@Transfer.Prog.models_push q9.stage
                                                                              ((_ : (_ : PUnit.{1}) × Type v) × Type u) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv B A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type v) (fun ρ => Type u) (GermKit.U.standard
                                                                              (Type u)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type v) (GermKit.U.standard (Type v)) Transfer.Prog.empty B) A) (hsymm f) (fun i => ⟨⟨PUnit.unit, q4
                                                                              (q9.run i)⟩, q2 (q9.run i)⟩) (fun i => Equiv.symm (q10 i)) q65 q63 :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q35) _ q66 :);
                                                                              have q68 := (Transfer.tr_eq _ _ (hsymm (hsymm f)) _ _ _ q67 q11 :); have q71 := (fun (q69 : ShelfModel.Sample) => @q0 (q2 (q9.run q69)) (q4 (q9.run q69))
                                                                              (q10 q69) :); (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q68 q71) :) :); (Transfer.discharge _ _ (HEquiv A B) _ _ q8 q73 :) :);
                                                                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (v + 1)) (Type v)) q74 :) :);
                                                                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q76 :)
                                                                            exact Transfer.doneClose _ _ q78); clear A B hsymm_symm f; intro A B f); rfl

@[simp] theorem hsymm_apply_apply (f : HEquiv A B) (x : A) : hsymm f (f x) = x := by
  (suffices q0 : ∀ {A : Type u} {B : Type v} (f : A ≃ B) (x : A), DFunLike.coe (Equiv.symm f) (DFunLike.coe f x) = x from (by
      set_option backward.isDefEq.respectTransparency false in
      have q41 := fun (q15 : ShelfModel.Stage) => have q39 := (fun (q16 : ShelfModel.Sample → Type v) (q17 : Rep q15 B q16) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ B _ q16
        (@Transfer.Prog.models_empty q15) q17 :); have q37 := (fun (q18 : ShelfModel.Sample → Type u) (q19 : Rep q15 A q18) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ q18 q20 q19 :);
        have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q21 :); have q36 := (fun (q23 : Reidx q15) (q24 : (i : ShelfModel.Sample) → q16 (q23.run i) ≃ q18 (q23.run i)) (q25 : Rep q23.stage (hsymm f) q24) =>
        have q34 := (fun (q26 : Reidx q23.stage) (q27 : (i : ShelfModel.Sample) → q16 (q23.run (q26.run i))) (q28 : Rep q26.stage (HEquiv.eval f x) q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard
        (Type v)) _ B _ (fun i => q16 (q23.run (q26.run i))) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx q17 q23) q26) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _
        (fun i => q18 (q23.run (q26.run i))) q29 (Rep.reidx (Rep.reidx q19 q23) q26) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv B A) _ (hsymm f) _ (fun i => q24 (q26.run i)) q30 (Rep.reidx q25 q26) :);
        have q32 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) B _ (HEquiv.eval f x) _ q27 q31 q28 :); have q33 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.2) (fun ρ => DFunLike.coe ρ.1.2 ρ.2) _ A _ q32 (Rep.reidx
        (Rep.reidx q19 q23) q26) :); (Transfer.doneBase q26.stage _ q33 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q17 q23) q34 :) :); (Transfer.discharge _ _ (HEquiv B A) _ _ q22 q36 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q15 (Type (u + 1)) (Type u)) q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15 (Type (v + 1)) (Type v)) q39 :)
      have q67 := fun (q44 : ShelfModel.Stage) => have q65 := (fun (q45 : ShelfModel.Sample → Type u) (q46 : Rep q44 A q45) => have q49 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ q45
        (@Transfer.Prog.models_empty q44) q46 :); have q63 := (fun (q47 : ShelfModel.Sample → Type v) (q48 : Rep q44 B q47) => have q50 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ B _ q47 q49 q48 :);
        have q51 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q50 :); have q62 := (fun (q52 : Reidx q44) (q53 : (i : ShelfModel.Sample) → q45 (q52.run i) ≃ q47 (q52.run i)) (q54 : Rep q52.stage f q53) =>
        have q55 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q45 (q52.run i)) (@Transfer.Prog.models_empty q52.stage) (Rep.reidx q46 q52) :); have q56 := (Transfer.Prog.models_push _
        (fun ρ => Type v) (GermKit.U.standard (Type v)) _ B _ (fun i => q47 (q52.run i)) q55 (Rep.reidx q48 q52) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv A B) _ f _ q53 q56 q54 :);
        have q58 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ B _ (fun i => q47 (q52.run i)) (@Transfer.Prog.models_empty q52.stage) (Rep.reidx q48 q52) :); have q59 := (Transfer.Prog.models_push _
        (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q45 (q52.run i)) q58 (Rep.reidx q46 q52) :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q59 :); have q61 := (@Transfer.Prog.fits q52.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.2 ≃ ρ.1.1.2) (fun ρ => Equiv.symm ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv A B)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type v) (GermKit.U.standard (Type v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty A) B) f) (HEquiv B A) (fun i =>
        ⟨⟨⟨PUnit.unit, q45 (q52.run i)⟩, q47 (q52.run i)⟩, q53 i⟩) q57 q60 :); (Transfer.doneBase q52.stage _ q61 :) :); (Transfer.discharge _ _ (HEquiv A B) _ _ q51 q62 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q44 (Type
        (v + 1)) (Type v)) q63 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q44 (Type (u + 1)) (Type u)) q65 :)
      have q96 := fun (q70 : ShelfModel.Stage) => have q94 := (fun (q71 : ShelfModel.Sample → Type u) (q72 : Rep q70 A q71) => have q75 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ q71
        (@Transfer.Prog.models_empty q70) q72 :); have q92 := (fun (q73 : ShelfModel.Sample → Type v) (q74 : Rep q70 B q73) => have q76 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ B _ q73 q75 q74 :);
        have q77 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q76 :); have q91 := (fun (q78 : Reidx q70) (q79 : (i : ShelfModel.Sample) → q71 (q78.run i) ≃ q73 (q78.run i)) (q80 : Rep q78.stage f q79) => have q89 := (fun
        (q81 : Reidx q78.stage) (q82 : (i : ShelfModel.Sample) → q71 (q78.run (q81.run i))) (q83 : Rep q81.stage x q82) => have q84 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q71 (q78.run
        (q81.run i))) (@Transfer.Prog.models_empty q81.stage) (Rep.reidx (Rep.reidx q72 q78) q81) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ B _ (fun i => q73 (q78.run (q81.run i))) q84
        (Rep.reidx (Rep.reidx q74 q78) q81) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv A B) _ f _ (fun i => q79 (q81.run i)) q85 (Rep.reidx q80 q81) :); have q87 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) A _ x _ q82 q86 q83 :); have q88 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.2) (fun ρ => DFunLike.coe ρ.1.2 ρ.2) _ B _ q87 (Rep.reidx (Rep.reidx q74 q78) q81) :); (Transfer.doneBase q81.stage _ q88 :) :);
        (Transfer.discharge _ _ _ _ _ (Rep.reidx q72 q78) q89 :) :); (Transfer.discharge _ _ (HEquiv A B) _ _ q77 q91 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q70 (Type (v + 1)) (Type v)) q92 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q70 (Type (u + 1)) (Type u)) q94 :)
      have q116 := fun (q1 : ShelfModel.Stage) => have q114 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 A q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q112 := (fun (q4 : ShelfModel.Sample → Type v) (q5 : Rep q1 B q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ B _ q4 q6 q5 :);
        have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q7 :); have q111 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) ≃ q4 (q9.run i)) (q11 : Rep q9.stage f q10) => have q109 := (fun
        (q12 : Reidx q9.stage) (q13 : (i : ShelfModel.Sample) → q2 (q9.run (q12.run i))) (q14 : Rep q12.stage x q13) => have q42 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ B _ (fun i => q4 (q9.run
        (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q5 q9) q12) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q2 (q9.run (q12.run i))) q42
        (Rep.reidx (Rep.reidx q3 q9) q12) :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q67) _ (@Transfer.Prog.models_push _ _ _ _ _ f _ _ (@Transfer.Prog.models_push _ _ _ _ _ B _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ A _ _ (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q9) q12)) (Rep.reidx (Rep.reidx q5 q9) q12)) (@Rep.reidx _ _ _ f q10 q11 q12)) :); have q69 := (@Transfer.Prog.models_push q12.stage
        ((_ : (_ : PUnit.{1}) × Type v) × Type u) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv B A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type v) (fun ρ => Type u) (GermKit.U.standard (Type u)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type v)
        (GermKit.U.standard (Type v)) Transfer.Prog.empty B) A) (hsymm f) (fun i => ⟨⟨PUnit.unit, q4 (q9.run (q12.run i))⟩, q2 (q9.run (q12.run i))⟩) (fun i => Equiv.symm (q10 (q12.run i))) q43 q68 :);
        have q97 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q2 (q9.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q9) q12) :);
        have q98 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ B _ (fun i => q4 (q9.run (q12.run i))) q97 (Rep.reidx (Rep.reidx q5 q9) q12) :); have q99 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 ≃ ρ.2) (HEquiv A B) _ f _ (fun i => q10 (q12.run i)) q98 (Rep.reidx q11 q12) :); have q100 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ x _ q13 q99 q14 :); have q101 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q96) _ q100 :); have q102 := (@Transfer.Prog.models_push q12.stage ((ρ : (_ : (_ : PUnit.{1}) × Type v) × Type u) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) B (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type v) × Type u) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv B A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type v) (fun ρ => Type u) (GermKit.U.standard (Type u)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type v)
        (GermKit.U.standard (Type v)) Transfer.Prog.empty B) A) (hsymm f)) (HEquiv.eval f x) (fun i => ⟨⟨⟨PUnit.unit, q4 (q9.run (q12.run i))⟩, q2 (q9.run (q12.run i))⟩, Equiv.symm (q10 (q12.run i))⟩) (fun i => DFunLike.coe (q10
        (q12.run i)) (q13 i)) q69 q101 :); have q103 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q41) _ q102 :); have q104 := (Transfer.tr_eq _ _ (HEquiv.eval (hsymm f) (HEquiv.eval f x)) _ _ _ q103 q14 :);
        have q107 := (fun (q105 : ShelfModel.Sample) => @q0 (q2 (q9.run (q12.run q105))) (q4 (q9.run (q12.run q105))) (q10 (q12.run q105)) (q13 q105) :); (Transfer.doneBase q12.stage _ (Transfer.finish _ _ q104 q107) :) :);
        (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q9) q109 :) :); (Transfer.discharge _ _ (HEquiv A B) _ _ q8 q111 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (v + 1)) (Type v)) q112 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q114 :)
      exact Transfer.doneClose _ _ q116); clear A B hsymm_apply_apply f x; intro A B f x); simp

@[simp] theorem happly_symm_apply (f : HEquiv A B) (y : B) : f (hsymm f y) = y := by
  (suffices q0 : ∀ {B : Type v} {A : Type u} (f : A ≃ B) (y : B), DFunLike.coe f (DFunLike.coe (Equiv.symm f) y) = y from (by
      set_option backward.isDefEq.respectTransparency false in
      let q12 := HEquiv A B
      let q30 := HEquiv.eval (hsymm f) y
      have q43 := fun (q16 : ShelfModel.Stage) => have q41 := (fun (q17 : ShelfModel.Sample → Type u) (q18 : Rep q16 A q17) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ q17
        (@Transfer.Prog.models_empty q16) q18 :); have q39 := (fun (q19 : ShelfModel.Sample → Type v) (q20 : Rep q16 B q19) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ B _ q19 q21 q20 :);
        have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q22 :); have q38 := (fun (q24 : Reidx q16) (q25 : (i : ShelfModel.Sample) → q17 (q24.run i) ≃ q19 (q24.run i)) (q26 : Rep q24.stage f q25) => have q36 := (fun
        (q27 : Reidx q24.stage) (q28 : (i : ShelfModel.Sample) → q17 (q24.run (q27.run i))) (q29 : Rep q27.stage q30 q28) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q17
        (q24.run (q27.run i))) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx (Rep.reidx q18 q24) q27) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ B _ (fun i => q19 (q24.run
        (q27.run i))) q31 (Rep.reidx (Rep.reidx q20 q24) q27) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.2) q12 _ f _ (fun i => q25 (q27.run i)) q32 (Rep.reidx q26 q27) :); have q34 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.2) A _ q30 _ q28 q33 q29 :); have q35 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.2) (fun ρ => DFunLike.coe ρ.1.2 ρ.2) _ B _ q34 (Rep.reidx (Rep.reidx q20 q24) q27) :); (Transfer.doneBase q27.stage _ q35 :) :);
        (Transfer.discharge _ _ _ _ _ (Rep.reidx q18 q24) q36 :) :); (Transfer.discharge _ _ q12 _ _ q23 q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 (Type (v + 1)) (Type v)) q39 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 (Type (u + 1)) (Type u)) q41 :)
      have q73 := fun (q47 : ShelfModel.Stage) => have q71 := (fun (q48 : ShelfModel.Sample → Type v) (q49 : Rep q47 B q48) => have q52 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ B _ q48
        (@Transfer.Prog.models_empty q47) q49 :); have q69 := (fun (q50 : ShelfModel.Sample → Type u) (q51 : Rep q47 A q50) => have q53 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ q50 q52 q51 :);
        have q54 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q53 :); have q68 := (fun (q55 : Reidx q47) (q56 : (i : ShelfModel.Sample) → q48 (q55.run i) ≃ q50 (q55.run i)) (q57 : Rep q55.stage (hsymm f) q56) =>
        have q66 := (fun (q58 : Reidx q55.stage) (q59 : (i : ShelfModel.Sample) → q48 (q55.run (q58.run i))) (q60 : Rep q58.stage y q59) => have q61 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ B _
        (fun i => q48 (q55.run (q58.run i))) (@Transfer.Prog.models_empty q58.stage) (Rep.reidx (Rep.reidx q49 q55) q58) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q50
        (q55.run (q58.run i))) q61 (Rep.reidx (Rep.reidx q51 q55) q58) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv B A) _ (hsymm f) _ (fun i => q56 (q58.run i)) q62 (Rep.reidx q57 q58) :);
        have q64 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) B _ y _ q59 q63 q60 :); have q65 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.2) (fun ρ => DFunLike.coe ρ.1.2 ρ.2) _ A _ q64 (Rep.reidx (Rep.reidx q51 q55) q58) :);
        (Transfer.doneBase q58.stage _ q65 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q49 q55) q66 :) :); (Transfer.discharge _ _ (HEquiv B A) _ _ q54 q68 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q47 (Type (u + 1))
        (Type u)) q69 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q47 (Type (v + 1)) (Type v)) q71 :)
      have q97 := fun (q74 : ShelfModel.Stage) => have q95 := (fun (q75 : ShelfModel.Sample → Type u) (q76 : Rep q74 A q75) => have q79 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ q75
        (@Transfer.Prog.models_empty q74) q76 :); have q93 := (fun (q77 : ShelfModel.Sample → Type v) (q78 : Rep q74 B q77) => have q80 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ B _ q77 q79 q78 :);
        have q81 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q80 :); have q92 := (fun (q82 : Reidx q74) (q83 : (i : ShelfModel.Sample) → q75 (q82.run i) ≃ q77 (q82.run i)) (q84 : Rep q82.stage f q83) =>
        have q85 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q75 (q82.run i)) (@Transfer.Prog.models_empty q82.stage) (Rep.reidx q76 q82) :); have q86 := (Transfer.Prog.models_push _
        (fun ρ => Type v) (GermKit.U.standard (Type v)) _ B _ (fun i => q77 (q82.run i)) q85 (Rep.reidx q78 q82) :); have q87 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.2) q12 _ f _ q83 q86 q84 :);
        have q88 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ B _ (fun i => q77 (q82.run i)) (@Transfer.Prog.models_empty q82.stage) (Rep.reidx q78 q82) :); have q89 := (Transfer.Prog.models_push _
        (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q75 (q82.run i)) q88 (Rep.reidx q76 q82) :); have q90 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q89 :); have q91 := (@Transfer.Prog.fits q82.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.2 ≃ ρ.1.1.2) (fun ρ => Equiv.symm ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => ρ.1.2 ≃ ρ.2) q12 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type u) (fun ρ => Type v) (GermKit.U.standard (Type v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty A) B) f) (HEquiv B A) (fun i => ⟨⟨⟨PUnit.unit, q75
        (q82.run i)⟩, q77 (q82.run i)⟩, q83 i⟩) q87 q90 :); (Transfer.doneBase q82.stage _ q91 :) :); (Transfer.discharge _ _ q12 _ _ q81 q92 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q74 (Type (v + 1))
        (Type v)) q93 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q74 (Type (u + 1)) (Type u)) q95 :)
      have q118 := fun (q1 : ShelfModel.Stage) => have q116 := (fun (q2 : ShelfModel.Sample → Type v) (q3 : Rep q1 B q2) => have q114 := (fun (q4 : ShelfModel.Sample → Type u) (q5 : Rep q1 A q4) => have q6 := (Transfer.Prog.models_push _
        (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ B _ q2 q6 q3 :);
        have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q7 :); have q113 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q4 (q9.run i) ≃ q2 (q9.run i)) (q11 : Rep q9.stage f q10) => have q111 := (fun
        (q13 : Reidx q9.stage) (q14 : (i : ShelfModel.Sample) → q2 (q9.run (q13.run i))) (q15 : Rep q13.stage y q14) => have q44 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q4 (q9.run
        (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q5 q9) q13) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ B _ (fun i => q2 (q9.run (q13.run i))) q44
        (Rep.reidx (Rep.reidx q3 q9) q13) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.2) q12 _ f _ (fun i => q10 (q13.run i)) q45 (Rep.reidx q11 q13) :); have q98 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q97) _ q46 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ B _ (fun i => q2 (q9.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx
        (Rep.reidx q3 q9) q13) :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q4 (q9.run (q13.run i))) q99 (Rep.reidx (Rep.reidx q5 q9) q13) :);
        have q101 := (@Transfer.Prog.models_push q13.stage ((_ : (_ : PUnit.{1}) × Type v) × Type u) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv B A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type v) (fun ρ => Type u) (GermKit.U.standard (Type u))
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type v) (GermKit.U.standard (Type v)) Transfer.Prog.empty B) A) (hsymm f) (fun i => ⟨⟨PUnit.unit, q2 (q9.run (q13.run i))⟩, q4 (q9.run (q13.run i))⟩) (fun i => Equiv.symm (q10
        (q13.run i))) q100 q98 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) B _ y _ q14 q101 q15 :); have q103 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q73) _ q102 :);
        have q104 := (@Transfer.Prog.models_push q13.stage ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) A (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => ρ.1.2 ≃ ρ.2) q12
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type v) (GermKit.U.standard (Type v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty A) B) f) q30 (fun i =>
        ⟨⟨⟨PUnit.unit, q4 (q9.run (q13.run i))⟩, q2 (q9.run (q13.run i))⟩, q10 (q13.run i)⟩) (fun i => DFunLike.coe (Equiv.symm (q10 (q13.run i))) (q14 i)) q46 q103 :); have q105 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q43) _ q104 :); have q106 := (Transfer.tr_eq _ _ (HEquiv.eval f q30) _ _ _ q105 q15 :); have q109 := (fun (q107 : ShelfModel.Sample) => @q0 (q2 (q9.run (q13.run q107))) (q4 (q9.run (q13.run q107))) (q10
        (q13.run q107)) (q14 q107) :); (Transfer.doneBase q13.stage _ (Transfer.finish _ _ q106 q109) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q9) q111 :) :); (Transfer.discharge _ _ q12 _ _ q8 q113 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q114 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (v + 1)) (Type v)) q116 :)
      exact Transfer.doneClose _ _ q118); clear A B happly_symm_apply f y; intro B A f y); simp

@[simp] theorem hetrans_apply (f : HEquiv A B) (g : HEquiv B C) (x : A) :
    hetrans f g x = g (f x) := by (suffices q0 : ∀ {C : Type w} {A : Type u} {B : Type v} (f : A ≃ B) (g : B ≃ C) (x : A), DFunLike.coe (Equiv.trans f g) x = DFunLike.coe g (DFunLike.coe f x) from (by
                                      set_option backward.isDefEq.respectTransparency false in
                                      let q14 := HEquiv A B
                                      let q21 := HEquiv B C
                                      have q51 := fun (q25 : ShelfModel.Stage) => have q49 := (fun (q26 : ShelfModel.Sample → Type u) (q27 : Rep q25 A q26) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
                                        (Type u)) _ A _ q26 (@Transfer.Prog.models_empty q25) q27 :); have q47 := (fun (q28 : ShelfModel.Sample → Type w) (q29 : Rep q25 C q28) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Type w)
                                        (GermKit.U.standard (Type w)) _ C _ q28 q30 q29 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q31 :); have q46 := (fun (q33 : Reidx q25) (q34 : (i : ShelfModel.Sample) → q26
                                        (q33.run i) ≃ q28 (q33.run i)) (q35 : Rep q33.stage (hetrans f g) q34) => have q44 := (fun (q36 : Reidx q33.stage) (q37 : (i : ShelfModel.Sample) → q26 (q33.run (q36.run i)))
                                        (q38 : Rep q36.stage x q37) => have q39 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q26 (q33.run (q36.run i)))
                                        (@Transfer.Prog.models_empty q36.stage) (Rep.reidx (Rep.reidx q27 q33) q36) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type w) (GermKit.U.standard (Type w)) _ C _ (fun i => q28 (q33.run
                                        (q36.run i))) q39 (Rep.reidx (Rep.reidx q29 q33) q36) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv A C) _ (hetrans f g) _ (fun i => q34 (q36.run i)) q40
                                        (Rep.reidx q35 q36) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ x _ q37 q41 q38 :); have q43 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.2) (fun ρ =>
                                        DFunLike.coe ρ.1.2 ρ.2) _ C _ q42 (Rep.reidx (Rep.reidx q29 q33) q36) :); (Transfer.doneBase q36.stage _ q43 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q27 q33) q44 :) :); (Transfer.discharge _ _
                                        (HEquiv A C) _ _ q32 q46 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25 (Type (w + 1)) (Type w)) q47 :) :);
                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25 (Type (u + 1)) (Type u)) q49 :)
                                      have q87 := fun (q52 : ShelfModel.Stage) => have q85 := (fun (q53 : ShelfModel.Sample → Type u) (q54 : Rep q52 A q53) => have q57 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
                                        (Type u)) _ A _ q53 (@Transfer.Prog.models_empty q52) q54 :); have q83 := (fun (q55 : ShelfModel.Sample → Type v) (q56 : Rep q52 B q55) => have q58 := (Transfer.Prog.models_push _ (fun ρ => Type v)
                                        (GermKit.U.standard (Type v)) _ B _ q55 q57 q56 :); have q59 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q58 :); have q82 := (fun (q60 : Reidx q52) (q61 : (i : ShelfModel.Sample) → q53
                                        (q60.run i) ≃ q55 (q60.run i)) (q62 : Rep q60.stage f q61) => have q63 := (@Transfer.tr_std q60.stage (Type (w + 1)) (Type w) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Type v)
                                        (GermKit.U.standard (Type v)) _ B _ (fun i => q55 (q60.run i)) (@Transfer.Prog.models_empty q60.stage) (Rep.reidx q56 q60) :); have q81 := (fun (q64 : ShelfModel.Sample → Type w)
                                        (q65 : Rep q60.stage C q64) => have q67 := (Transfer.Prog.models_push _ (fun ρ => Type w) (GermKit.U.standard (Type w)) _ C _ q64 q66 q65 :); have q68 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                        ρ.1.2 ≃ ρ.2) _ _ q67 :); have q80 := (fun (q69 : Reidx q60.stage) (q70 : (i : ShelfModel.Sample) → q55 (q60.run (q69.run i)) ≃ q64 (q69.run i)) (q71 : Rep q69.stage g q70) =>
                                        have q72 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q53 (q60.run (q69.run i))) (@Transfer.Prog.models_empty q69.stage) (Rep.reidx
                                        (Rep.reidx q54 q60) q69) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ B _ (fun i => q55 (q60.run (q69.run i))) q72 (Rep.reidx
                                        (Rep.reidx q56 q60) q69) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Type w) (GermKit.U.standard (Type w)) _ C _ (fun i => q64 (q69.run i)) q73 (Rep.reidx q65 q69) :);
                                        have q75 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 ≃ ρ.1.2) q14 _ f _ (fun i => q61 (q69.run i)) q74 (Rep.reidx q62 q69) :); have q76 := (Transfer.Prog.models_push _ (fun ρ =>
                                        ρ.1.1.2 ≃ ρ.1.2) q21 _ g _ q70 q75 q71 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Type w) (GermKit.U.standard (Type w)) _ C _ (fun i => q64 (q69.run i)) q72 (Rep.reidx q65 q69) :);
                                        have q78 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q77 :); have q79 := (@Transfer.Prog.fits q69.stage
                                        ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × Type w) × (ρ.1.1.2 ≃ ρ.1.2)) × (ρ.1.1.2 ≃ ρ.1.2)) (fun ρ => ρ.1.1.1.1.2 ≃ ρ.1.1.2) (fun ρ => Equiv.trans ρ.1.2 ρ.2) (Transfer.Prog.push
                                        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × Type w) × (ρ.1.1.2 ≃ ρ.1.2)) (fun ρ => ρ.1.1.2 ≃ ρ.1.2) q21 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × Type w) (fun ρ =>
                                        ρ.1.1.2 ≃ ρ.1.2) q14 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => Type w) (GermKit.U.standard (Type w)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type v)
                                        (GermKit.U.standard (Type v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty A) B) C) f) g) (HEquiv A C) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q53 (q60.run
                                        (q69.run i))⟩, q55 (q60.run (q69.run i))⟩, q64 (q69.run i)⟩, q61 (q69.run i)⟩, q70 i⟩) q76 q78 :); (Transfer.doneBase q69.stage _ q79 :) :); (Transfer.discharge _ _ q21 _ _ q68 q80 :) :);
                                        (Transfer.dischargeFixed _ _ _ _ _ q63 q81 :) :); (Transfer.discharge _ _ q14 _ _ q59 q82 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q52 (Type (v + 1)) (Type v)) q83 :) :);
                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q52 (Type (u + 1)) (Type u)) q85 :)
                                      have q124 := fun (q98 : ShelfModel.Stage) => have q122 := (fun (q99 : ShelfModel.Sample → Type v) (q100 : Rep q98 B q99) => have q103 := (Transfer.Prog.models_push _ (fun ρ => Type v)
                                        (GermKit.U.standard (Type v)) _ B _ q99 (@Transfer.Prog.models_empty q98) q100 :); have q120 := (fun (q101 : ShelfModel.Sample → Type w) (q102 : Rep q98 C q101) =>
                                        have q104 := (Transfer.Prog.models_push _ (fun ρ => Type w) (GermKit.U.standard (Type w)) _ C _ q101 q103 q102 :); have q105 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q104 :);
                                        have q119 := (fun (q106 : Reidx q98) (q107 : (i : ShelfModel.Sample) → q99 (q106.run i) ≃ q101 (q106.run i)) (q108 : Rep q106.stage g q107) => have q117 := (fun (q109 : Reidx q106.stage)
                                        (q110 : (i : ShelfModel.Sample) → q99 (q106.run (q109.run i))) (q111 : Rep q109.stage (HEquiv.eval f x) q110) => have q112 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard
                                        (Type v)) _ B _ (fun i => q99 (q106.run (q109.run i))) (@Transfer.Prog.models_empty q109.stage) (Rep.reidx (Rep.reidx q100 q106) q109) :); have q113 := (Transfer.Prog.models_push _ (fun ρ => Type w)
                                        (GermKit.U.standard (Type w)) _ C _ (fun i => q101 (q106.run (q109.run i))) q112 (Rep.reidx (Rep.reidx q102 q106) q109) :); have q114 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.2) q21 _ g _
                                        (fun i => q107 (q109.run i)) q113 (Rep.reidx q108 q109) :); have q115 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) B _ (HEquiv.eval f x) _ q110 q114 q111 :); have q116 := (Transfer.Prog.fits _
                                        (fun ρ => ρ.1.1.2) (fun ρ => DFunLike.coe ρ.1.2 ρ.2) _ C _ q115 (Rep.reidx (Rep.reidx q102 q106) q109) :); (Transfer.doneBase q109.stage _ q116 :) :); (Transfer.discharge _ _ _ _ _
                                        (Rep.reidx q100 q106) q117 :) :); (Transfer.discharge _ _ q21 _ _ q105 q119 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q98 (Type (w + 1)) (Type w)) q120 :) :);
                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q98 (Type (v + 1)) (Type v)) q122 :)
                                      have q151 := fun (q125 : ShelfModel.Stage) => have q149 := (fun (q126 : ShelfModel.Sample → Type u) (q127 : Rep q125 A q126) => have q130 := (Transfer.Prog.models_push _ (fun ρ => Type u)
                                        (GermKit.U.standard (Type u)) _ A _ q126 (@Transfer.Prog.models_empty q125) q127 :); have q147 := (fun (q128 : ShelfModel.Sample → Type v) (q129 : Rep q125 B q128) =>
                                        have q131 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ B _ q128 q130 q129 :); have q132 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q131 :);
                                        have q146 := (fun (q133 : Reidx q125) (q134 : (i : ShelfModel.Sample) → q126 (q133.run i) ≃ q128 (q133.run i)) (q135 : Rep q133.stage f q134) => have q144 := (fun (q136 : Reidx q133.stage)
                                        (q137 : (i : ShelfModel.Sample) → q126 (q133.run (q136.run i))) (q138 : Rep q136.stage x q137) => have q139 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _
                                        (fun i => q126 (q133.run (q136.run i))) (@Transfer.Prog.models_empty q136.stage) (Rep.reidx (Rep.reidx q127 q133) q136) :); have q140 := (Transfer.Prog.models_push _ (fun ρ => Type v)
                                        (GermKit.U.standard (Type v)) _ B _ (fun i => q128 (q133.run (q136.run i))) q139 (Rep.reidx (Rep.reidx q129 q133) q136) :); have q141 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.2) q14 _ f _
                                        (fun i => q134 (q136.run i)) q140 (Rep.reidx q135 q136) :); have q142 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ x _ q137 q141 q138 :); have q143 := (Transfer.Prog.fits _ (fun ρ =>
                                        ρ.1.1.2) (fun ρ => DFunLike.coe ρ.1.2 ρ.2) _ B _ q142 (Rep.reidx (Rep.reidx q129 q133) q136) :); (Transfer.doneBase q136.stage _ q143 :) :); (Transfer.discharge _ _ _ _ _
                                        (Rep.reidx q127 q133) q144 :) :); (Transfer.discharge _ _ q14 _ _ q132 q146 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q125 (Type (v + 1)) (Type v)) q147 :) :);
                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q125 (Type (u + 1)) (Type u)) q149 :)
                                      have q176 := fun (q1 : ShelfModel.Stage) => have q174 := (fun (q2 : ShelfModel.Sample → Type w) (q3 : Rep q1 C q2) => have q172 := (fun (q4 : ShelfModel.Sample → Type u) (q5 : Rep q1 A q4) =>
                                        have q8 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q170 := (fun (q6 : ShelfModel.Sample → Type v)
                                        (q7 : Rep q1 B q6) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ B _ q6 q8 q7 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                        ρ.1.2 ≃ ρ.2) _ _ q9 :); have q169 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → q4 (q11.run i) ≃ q6 (q11.run i)) (q13 : Rep q11.stage f q12) => have q15 := (Transfer.Prog.models_push _
                                        (fun ρ => Type v) (GermKit.U.standard (Type v)) _ B _ (fun i => q6 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q7 q11) :); have q16 := (Transfer.Prog.models_push _ (fun ρ =>
                                        Type w) (GermKit.U.standard (Type w)) _ C _ (fun i => q2 (q11.run i)) q15 (Rep.reidx q3 q11) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q16 :); have q168 := (fun
                                        (q18 : Reidx q11.stage) (q19 : (i : ShelfModel.Sample) → q6 (q11.run (q18.run i)) ≃ q2 (q11.run (q18.run i))) (q20 : Rep q18.stage g q19) => have q166 := (fun (q22 : Reidx q18.stage)
                                        (q23 : (i : ShelfModel.Sample) → q4 (q11.run (q18.run (q22.run i)))) (q24 : Rep q22.stage x q23) => have q88 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _
                                        (fun i => q4 (q11.run (q18.run (q22.run i)))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx (Rep.reidx q5 q11) q18) q22) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Type v)
                                        (GermKit.U.standard (Type v)) _ B _ (fun i => q6 (q11.run (q18.run (q22.run i)))) q88 (Rep.reidx (Rep.reidx (Rep.reidx q7 q11) q18) q22) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Type w)
                                        (GermKit.U.standard (Type w)) _ C _ (fun i => q2 (q11.run (q18.run (q22.run i)))) q89 (Rep.reidx (Rep.reidx (Rep.reidx q3 q11) q18) q22) :); have q91 := (Transfer.Prog.models_push _ (fun ρ =>
                                        ρ.1.1.2 ≃ ρ.1.2) q14 _ f _ (fun i => q12 (q18.run (q22.run i))) q90 (@Rep.reidx _ q14 _ f _ (@Rep.reidx _ q14 _ f q12 q13 q18) q22) :); have q92 := (Transfer.Prog.models_push _ (fun ρ =>
                                        ρ.1.1.2 ≃ ρ.1.2) q21 _ g _ (fun i => q19 (q22.run i)) q91 (@Rep.reidx _ q21 _ g q19 q20 q22) :); have q93 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q87) _ q92 :);
                                        have q94 := (Transfer.Prog.models_push _ (fun ρ => Type w) (GermKit.U.standard (Type w)) _ C _ (fun i => q2 (q11.run (q18.run (q22.run i)))) q88 (Rep.reidx (Rep.reidx (Rep.reidx q3 q11) q18) q22) :);
                                        have q95 := (@Transfer.Prog.models_push q22.stage ((_ : (_ : PUnit.{1}) × Type u) × Type w) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv A C) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type w)
                                        (GermKit.U.standard (Type w)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty A) C) (hetrans f g) (fun i => ⟨⟨PUnit.unit, q4 (q11.run (q18.run
                                        (q22.run i)))⟩, q2 (q11.run (q18.run (q22.run i)))⟩) (fun i => Equiv.trans (q12 (q18.run (q22.run i))) (q19 (q22.run i))) q94 q93 :); have q96 := (Transfer.Prog.models_push _ (fun ρ =>
                                        ρ.1.1.2) A _ x _ q23 q95 q24 :); have q97 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q51) _ q96 :); have q152 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.2) q14 _ f _
                                        (fun i => q12 (q18.run (q22.run i))) q89 (@Rep.reidx _ q14 _ f _ (@Rep.reidx _ q14 _ f q12 q13 q18) q22) :); have q153 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ x _ q23 q152 q24 :);
                                        have q154 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q151) _ q153 :); have q155 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ B _ (fun i => q6
                                        (q11.run (q18.run (q22.run i)))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx (Rep.reidx q7 q11) q18) q22) :); have q156 := (Transfer.Prog.models_push _ (fun ρ => Type w)
                                        (GermKit.U.standard (Type w)) _ C _ (fun i => q2 (q11.run (q18.run (q22.run i)))) q155 (Rep.reidx (Rep.reidx (Rep.reidx q3 q11) q18) q22) :); have q157 := (Transfer.Prog.models_push _ (fun ρ =>
                                        ρ.1.2 ≃ ρ.2) q21 _ g _ (fun i => q19 (q22.run i)) q156 (Rep.reidx q20 q22) :); have q158 := (@Transfer.Prog.models_push q22.stage ((ρ : (_ : (_ : PUnit.{1}) × Type v) × Type w) × (ρ.1.2 ≃ ρ.2))
                                        (fun ρ => ρ.1.1.2) B (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type v) × Type w) (fun ρ => ρ.1.2 ≃ ρ.2) q21 (Transfer.Prog.push ((_ : PUnit.{1}) × Type v) (fun ρ => Type w) (GermKit.U.standard
                                        (Type w)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type v) (GermKit.U.standard (Type v)) Transfer.Prog.empty B) C) g) (HEquiv.eval f x) (fun i => ⟨⟨⟨PUnit.unit, q6 (q11.run (q18.run (q22.run i)))⟩, q2
                                        (q11.run (q18.run (q22.run i)))⟩, q19 (q22.run i)⟩) (fun i => DFunLike.coe (q12 (q18.run (q22.run i))) (q23 i)) q157 q154 :); have q159 := (Transfer.Prog.rep_read _ _ _ _ _
                                        (Transfer.doneClose _ _ q124) _ q158 :); have q160 := (Transfer.tr_eq _ _ (HEquiv.eval (hetrans f g) x) (HEquiv.eval g (HEquiv.eval f x)) _ _ q97 q159 :);
                                        have q164 : (∀ (q161 : ShelfModel.Sample), DFunLike.coe (Equiv.trans (q12 (q18.run (q22.run q161))) (q19 (q22.run q161))) (q23 q161) = DFunLike.coe (q19 (q22.run q161)) (DFunLike.coe (q12 (q18.run
                                          (q22.run q161))) (q23 q161))) := (fun (q161 : ShelfModel.Sample) => let q162 := (q11.run (q18.run (q22.run q161)) :); (@q0 (q2 q162) (q4 q162) (q6 q162) (q12 (q18.run (q22.run q161))) (q19
                                        (q22.run q161)) (q23 q161) :) :); (Transfer.doneBase q22.stage _ (Transfer.finish _ _ q160 q164) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q5 q11) q18) q166 :) :);
                                        (Transfer.discharge _ _ q21 _ _ q17 q168 :) :); (Transfer.discharge _ _ q14 _ _ q10 q169 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (v + 1)) (Type v)) q170 :) :);
                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q172 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (w + 1)) (Type w)) q174 :)
                                      exact Transfer.doneClose _ _ q176); clear A B C hetrans_apply f g x; intro C A B f g x); rfl

def HEquiv.equiv (f : HEquiv A B) : A ≃ B where
  toFun := f
  invFun := hsymm f
  left_inv := hsymm_apply_apply f
  right_inv := happly_symm_apply f

theorem HEquiv.ext {f g : HEquiv A B} : (∀ x, f x = g x) → f = g := by
  (suffices q0 : ∀ {A : Type u} {B : Type v} {f g : A ≃ B}, (∀ (x : A), DFunLike.coe f x = DFunLike.coe g x) → f = g from (by
      set_option backward.isDefEq.respectTransparency false in
      let q12 := HEquiv A B
      have q99 := fun (q1 : ShelfModel.Stage) => have q97 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 A q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q95 := (fun (q4 : ShelfModel.Sample → Type v) (q5 : Rep q1 B q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ B _ q4 q6 q5 :);
        have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q7 :); have q94 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) ≃ q4 (q9.run i)) (q11 : Rep q9.stage f q10) =>
        have q13 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q14 := (Transfer.Prog.models_push _ (fun ρ =>
        Type v) (GermKit.U.standard (Type v)) _ B _ (fun i => q4 (q9.run i)) q13 (Rep.reidx q5 q9) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q14 :); have q93 := (fun (q16 : Reidx q9.stage)
        (q17 : (i : ShelfModel.Sample) → q2 (q9.run (q16.run i)) ≃ q4 (q9.run (q16.run i))) (q18 : Rep q16.stage g q17) => have q86 := (fun (q19 : Obj.El A) (q20 : Reidx q16.stage) (q21 : (i : ShelfModel.Sample) → q2 (q9.run (q16.run
        (q20.run i)))) (q22 : Rep q20.stage q19 q21) => have q49 := (fun (q23 : ShelfModel.Stage) => have q47 := (fun (q24 : ShelfModel.Sample → Type u) (q25 : Rep q23 A q24) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Type u)
        (GermKit.U.standard (Type u)) _ A _ q24 (@Transfer.Prog.models_empty q23) q25 :); have q45 := (fun (q26 : ShelfModel.Sample → Type v) (q27 : Rep q23 B q26) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type v)
        (GermKit.U.standard (Type v)) _ B _ q26 q28 q27 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q29 :); have q44 := (fun (q31 : Reidx q23) (q32 : (i : ShelfModel.Sample) → q24 (q31.run i) ≃ q26 (q31.run i))
        (q33 : Rep q31.stage f q32) => have q42 := (fun (q34 : Reidx q31.stage) (q35 : (i : ShelfModel.Sample) → q24 (q31.run (q34.run i))) (q36 : Rep q34.stage q19 q35) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Type u)
        (GermKit.U.standard (Type u)) _ A _ (fun i => q24 (q31.run (q34.run i))) (@Transfer.Prog.models_empty q34.stage) (Rep.reidx (Rep.reidx q25 q31) q34) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard
        (Type v)) _ B _ (fun i => q26 (q31.run (q34.run i))) q37 (Rep.reidx (Rep.reidx q27 q31) q34) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.2) q12 _ f _ (fun i => q32 (q34.run i)) q38 (Rep.reidx q33 q34) :);
        have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ q19 _ q35 q39 q36 :); have q41 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.2) (fun ρ => DFunLike.coe ρ.1.2 ρ.2) _ B _ q40 (Rep.reidx (Rep.reidx q27 q31) q34) :);
        (Transfer.doneBase q34.stage _ q41 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q25 q31) q42 :) :); (Transfer.discharge _ _ q12 _ _ q30 q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23 (Type (v + 1))
        (Type v)) q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23 (Type (u + 1)) (Type u)) q47 :) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q2 (q9.run
        (q16.run (q20.run i)))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q16) q20) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ B _ (fun i => q4
        (q9.run (q16.run (q20.run i)))) q50 (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q16) q20) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.2) q12 _ f _ (fun i => q10 (q16.run (q20.run i))) q51 (Rep.reidx
        (Rep.reidx q11 q16) q20) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ q19 _ q21 q52 q22 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q49) _ q53 :); have q81 := (fun
        (q55 : ShelfModel.Stage) => have q79 := (fun (q56 : ShelfModel.Sample → Type u) (q57 : Rep q55 A q56) => have q60 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ q56
        (@Transfer.Prog.models_empty q55) q57 :); have q77 := (fun (q58 : ShelfModel.Sample → Type v) (q59 : Rep q55 B q58) => have q61 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ B _ q58 q60 q59 :);
        have q62 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q61 :); have q76 := (fun (q63 : Reidx q55) (q64 : (i : ShelfModel.Sample) → q56 (q63.run i) ≃ q58 (q63.run i)) (q65 : Rep q63.stage g q64) => have q74 := (fun
        (q66 : Reidx q63.stage) (q67 : (i : ShelfModel.Sample) → q56 (q63.run (q66.run i))) (q68 : Rep q66.stage q19 q67) => have q69 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q56
        (q63.run (q66.run i))) (@Transfer.Prog.models_empty q66.stage) (Rep.reidx (Rep.reidx q57 q63) q66) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ B _ (fun i => q58 (q63.run
        (q66.run i))) q69 (Rep.reidx (Rep.reidx q59 q63) q66) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.2) q12 _ g _ (fun i => q64 (q66.run i)) q70 (Rep.reidx q65 q66) :); have q72 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.2) A _ q19 _ q67 q71 q68 :); have q73 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.2) (fun ρ => DFunLike.coe ρ.1.2 ρ.2) _ B _ q72 (Rep.reidx (Rep.reidx q59 q63) q66) :); (Transfer.doneBase q66.stage _ q73 :) :);
        (Transfer.discharge _ _ _ _ _ (Rep.reidx q57 q63) q74 :) :); (Transfer.discharge _ _ q12 _ _ q62 q76 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q55 (Type (v + 1)) (Type v)) q77 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q55 (Type (u + 1)) (Type u)) q79 :) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.2) q12 _ g _ (fun i => q17 (q20.run i)) q51
        (@Rep.reidx _ q12 _ g q17 q18 q20) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ q19 _ q21 q82 q22 :); have q84 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q81) _ q83 :); (Transfer.tr_eq _ _
        (eval f q19) (eval g q19) _ _ q54 q84 :) :); have q87 := (@Transfer.tr_all q16.stage A (fun i => q2 (q9.run (q16.run i))) (fun x => eval f x = eval g x) (fun i x => DFunLike.coe (q10 (q16.run i)) x = DFunLike.coe (q17 i) x)
        (Rep.reidx (Rep.reidx q3 q9) q16) q86 :); have q88 := (Transfer.tr_arrow _ _ _ _ q87 (@Transfer.tr_eq _ q12 _ f g _ q17 (Rep.reidx q11 q16) q18) :); have q91 := (fun (q89 : ShelfModel.Sample) => @q0 (q2 (q9.run (q16.run q89))) (q4
        (q9.run (q16.run q89))) (q10 (q16.run q89)) (q17 q89) :); (Transfer.doneBase q16.stage _ (Transfer.finish _ _ q88 q91) :) :); (Transfer.discharge _ _ q12 _ _ q15 q93 :) :); (Transfer.discharge _ _ q12 _ _ q8 q94 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (v + 1)) (Type v)) q95 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q97 :)
      exact Transfer.doneClose _ _ q99); clear A B ext f g; intro A B f g); exact Equiv.ext

instance : One (HPerm A) := ⟨(Transfer.Prog.read ((_ : PUnit.{1}) × Type u) (fun ρ => (delta% ρ.2) ≃ (delta% ρ.2)) (fun ρ => Equiv.refl (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard
  (Type u)) Transfer.Prog.empty A) (HPerm A) (by
                                 (set_option backward.isDefEq.respectTransparency false in
                                  have q10 := fun (q1 : ShelfModel.Stage) => have q8 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 A q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
                                    (Type u)) _ A _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ q2 q4 q3 :);
                                    have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q5 :); have q7 := (@Transfer.Prog.fits q1 ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2 ≃ ρ.2) (fun ρ => Equiv.refl ρ.2)
                                    (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty A) (HPerm A) (fun i => ⟨PUnit.unit, q2 i⟩) q4 q6 :); (Transfer.doneBase q1 _ q7 :) :);
                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q8 :)
                                  exact Transfer.doneClose _ _ q10)))⟩
instance : Mul (HPerm A) := ⟨fun f g => hetrans g f⟩
instance : Inv (HPerm A) := ⟨hsymm⟩

/-- Note: group powers not defined for transfer. -/
instance : Group (HPerm A) where
  one_mul := by (suffices q0 : ∀ {A : Type u} (a : A ≃ A), Equiv.trans a (Equiv.refl A) = a from (by
                    set_option backward.isDefEq.respectTransparency false in
                    let q22 := HEquiv A A
                    have q61 := fun (q52 : ShelfModel.Stage) => have q59 := (fun (q53 : ShelfModel.Sample → Type u) (q54 : Rep q52 A q53) => have q55 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ q53
                      (@Transfer.Prog.models_empty q52) q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ q53 q55 q54 :); have q57 := (Transfer.Prog.rep_readType _ (fun ρ =>
                      ρ.1.2 ≃ ρ.2) _ _ q56 :); have q58 := (@Transfer.Prog.fits q52 ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2 ≃ ρ.2) (fun ρ => Equiv.refl ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard
                      (Type u)) Transfer.Prog.empty A) (HPerm A) (fun i => ⟨PUnit.unit, q53 i⟩) q55 q57 :); (Transfer.doneBase q52 _ q58 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q52 (Type (u + 1)) (Type u)) q59 :)
                    have q71 := fun (q1 : ShelfModel.Stage) => have q69 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 A q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ q2
                      (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ =>
                      ρ.1.2 ≃ ρ.2) _ _ q5 :); have q65 := (fun (q7 : Obj.El (HPerm A)) (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → q2 (q8.run i) ≃ q2 (q8.run i)) (q10 : Rep q8.stage q7 q9) => have q47 := (fun (q11 : ShelfModel.Stage) =>
                      have q45 := (fun (q12 : ShelfModel.Sample → Type u) (q13 : Rep q11 A q12) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ q12 (@Transfer.Prog.models_empty q11) q13 :);
                      have q43 := (fun (q14 : ShelfModel.Sample → Type u) (q15 : Rep q11 A q14) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ q14 q16 q15 :);
                      have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q17 :); have q42 := (fun (q19 : Reidx q11) (q20 : (i : ShelfModel.Sample) → q12 (q19.run i) ≃ q14 (q19.run i)) (q21 : Rep q19.stage q7 q20) =>
                      have q23 := (@Transfer.tr_std q19.stage (Type (u + 1)) (Type u) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q14 (q19.run i))
                      (@Transfer.Prog.models_empty q19.stage) (Rep.reidx q15 q19) :); have q41 := (fun (q24 : ShelfModel.Sample → Type u) (q25 : Rep q19.stage A q24) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Type u)
                      (GermKit.U.standard (Type u)) _ A _ q24 q26 q25 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q27 :); have q40 := (fun (q29 : Reidx q19.stage) (q30 : (i : ShelfModel.Sample) → q14 (q19.run
                      (q29.run i)) ≃ q24 (q29.run i)) (q31 : @Rep q29.stage q22 (fun i => q14 (q19.run (q29.run i)) ≃ q24 (q29.run i)) 1 q30) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _
                      (fun i => q12 (q19.run (q29.run i))) (@Transfer.Prog.models_empty q29.stage) (Rep.reidx (Rep.reidx q13 q19) q29) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _
                      (fun i => q14 (q19.run (q29.run i))) q32 (Rep.reidx (Rep.reidx q15 q19) q29) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q24 (q29.run i)) q33
                      (Rep.reidx q25 q29) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 ≃ ρ.1.2) q22 _ q7 _ (fun i => q20 (q29.run i)) q34 (Rep.reidx q21 q29) :); have q36 := (Transfer.Prog.models_push _ (fun ρ =>
                      ρ.1.1.2 ≃ ρ.1.2) q22 _ 1 _ q30 q35 q31 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q24 (q29.run i)) q32 (Rep.reidx q25 q29) :);
                      have q38 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q37 :); have q39 := (@Transfer.Prog.fits q29.stage
                      ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type u) × Type u) × Type u) × (ρ.1.1.2 ≃ ρ.1.2)) × (ρ.1.1.2 ≃ ρ.1.2)) (fun ρ => ρ.1.1.1.1.2 ≃ ρ.1.1.2) (fun ρ => Equiv.trans ρ.1.2 ρ.2) (Transfer.Prog.push
                      ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type u) × Type u) × Type u) × (ρ.1.1.2 ≃ ρ.1.2)) (fun ρ => ρ.1.1.2 ≃ ρ.1.2) q22 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type u) × Type u) × Type u) (fun ρ =>
                      ρ.1.1.2 ≃ ρ.1.2) q22 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type u) (fun ρ => Type u) (GermKit.U.standard (Type u)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type u) (GermKit.U.standard
                      (Type u)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty A) A) A) q7) 1) q22 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q12 (q19.run (q29.run i))⟩, q14 (q19.run (q29.run i))⟩, q24
                      (q29.run i)⟩, q20 (q29.run i)⟩, q30 i⟩) q36 q38 :); (Transfer.doneBase q29.stage _ q39 :) :); (Transfer.discharge _ _ q22 _ _ q28 q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ q23 q41 :) :);
                      (Transfer.discharge _ _ q22 _ _ q18 q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 (Type (u + 1)) (Type u)) q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 (Type (u + 1))
                      (Type u)) q45 :) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :);
                      have q49 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q2 (q8.run i)) q48 (Rep.reidx q3 q8) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type u)
                      (GermKit.U.standard (Type u)) _ A _ (fun i => q2 (q8.run i)) q49 (Rep.reidx q3 q8) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 ≃ ρ.1.2) q22 _ q7 _ q9 q50 q10 :);
                      have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q61) _ q48 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 ≃ ρ.1.2) q22 _ 1 _ (fun i => Equiv.refl (q2 (q8.run i))) q51 q62 :);
                      have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q47) _ q63 :); (Transfer.tr_eq _ _ (1 * q7) _ _ _ q64 q10 :) :); have q66 := (@Transfer.tr_all q1 (HPerm A) (fun i => q2 i ≃ q2 i) (fun a =>
                      1 * a = a) (fun i a => Equiv.trans a (Equiv.refl (q2 i)) = a) q6 q65 :); have q68 := (Transfer.finish _ _ q66 (fun (q67 : ShelfModel.Sample) => @q0 (q2 q67)) :); (Transfer.doneBase q1 _ q68 :) :);
                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q69 :)
                    exact Transfer.doneClose _ _ q71); clear A instGroupElHPerm; intro A); intro; rfl
  mul_one := by (suffices q0 : ∀ {A : Type u} (a : A ≃ A), Equiv.trans (Equiv.refl A) a = a from (by
                    set_option backward.isDefEq.respectTransparency false in
                    let q22 := HEquiv A A
                    have q60 := fun (q51 : ShelfModel.Stage) => have q58 := (fun (q52 : ShelfModel.Sample → Type u) (q53 : Rep q51 A q52) => have q54 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ q52
                      (@Transfer.Prog.models_empty q51) q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ q52 q54 q53 :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ =>
                      ρ.1.2 ≃ ρ.2) _ _ q55 :); have q57 := (@Transfer.Prog.fits q51 ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2 ≃ ρ.2) (fun ρ => Equiv.refl ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard
                      (Type u)) Transfer.Prog.empty A) (HPerm A) (fun i => ⟨PUnit.unit, q52 i⟩) q54 q56 :); (Transfer.doneBase q51 _ q57 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q51 (Type (u + 1)) (Type u)) q58 :)
                    have q71 := fun (q1 : ShelfModel.Stage) => have q69 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 A q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ q2
                      (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ =>
                      ρ.1.2 ≃ ρ.2) _ _ q5 :); have q65 := (fun (q7 : Obj.El (HPerm A)) (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → q2 (q8.run i) ≃ q2 (q8.run i)) (q10 : Rep q8.stage q7 q9) => have q47 := (fun (q11 : ShelfModel.Stage) =>
                      have q45 := (fun (q12 : ShelfModel.Sample → Type u) (q13 : Rep q11 A q12) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ q12 (@Transfer.Prog.models_empty q11) q13 :);
                      have q43 := (fun (q14 : ShelfModel.Sample → Type u) (q15 : Rep q11 A q14) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ q14 q16 q15 :);
                      have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q17 :); have q42 := (fun (q19 : Reidx q11) (q20 : (i : ShelfModel.Sample) → q12 (q19.run i) ≃ q14 (q19.run i)) (q21 : @Rep q19.stage q22 (fun i =>
                      q12 (q19.run i) ≃ q14 (q19.run i)) 1 q20) => have q23 := (@Transfer.tr_std q19.stage (Type (u + 1)) (Type u) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i =>
                      q14 (q19.run i)) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx q15 q19) :); have q41 := (fun (q24 : ShelfModel.Sample → Type u) (q25 : Rep q19.stage A q24) => have q27 := (Transfer.Prog.models_push _ (fun ρ =>
                      Type u) (GermKit.U.standard (Type u)) _ A _ q24 q26 q25 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q27 :); have q40 := (fun (q29 : Reidx q19.stage) (q30 : (i : ShelfModel.Sample) → q14
                      (q19.run (q29.run i)) ≃ q24 (q29.run i)) (q31 : Rep q29.stage q7 q30) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q12 (q19.run (q29.run i)))
                      (@Transfer.Prog.models_empty q29.stage) (Rep.reidx (Rep.reidx q13 q19) q29) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q14 (q19.run (q29.run i))) q32
                      (Rep.reidx (Rep.reidx q15 q19) q29) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q24 (q29.run i)) q33 (Rep.reidx q25 q29) :);
                      have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 ≃ ρ.1.2) q22 _ 1 _ (fun i => q20 (q29.run i)) q34 (Rep.reidx q21 q29) :); have q36 := (Transfer.Prog.models_push _ (fun ρ =>
                      ρ.1.1.2 ≃ ρ.1.2) q22 _ q7 _ q30 q35 q31 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q24 (q29.run i)) q32 (Rep.reidx q25 q29) :);
                      have q38 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q37 :); have q39 := (@Transfer.Prog.fits q29.stage
                      ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type u) × Type u) × Type u) × (ρ.1.1.2 ≃ ρ.1.2)) × (ρ.1.1.2 ≃ ρ.1.2)) (fun ρ => ρ.1.1.1.1.2 ≃ ρ.1.1.2) (fun ρ => Equiv.trans ρ.1.2 ρ.2) (Transfer.Prog.push
                      ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type u) × Type u) × Type u) × (ρ.1.1.2 ≃ ρ.1.2)) (fun ρ => ρ.1.1.2 ≃ ρ.1.2) q22 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type u) × Type u) × Type u) (fun ρ =>
                      ρ.1.1.2 ≃ ρ.1.2) q22 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type u) (fun ρ => Type u) (GermKit.U.standard (Type u)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type u) (GermKit.U.standard
                      (Type u)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty A) A) A) 1) q7) q22 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q12 (q19.run (q29.run i))⟩, q14 (q19.run (q29.run i))⟩, q24
                      (q29.run i)⟩, q20 (q29.run i)⟩, q30 i⟩) q36 q38 :); (Transfer.doneBase q29.stage _ q39 :) :); (Transfer.discharge _ _ q22 _ _ q28 q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ q23 q41 :) :);
                      (Transfer.discharge _ _ q22 _ _ q18 q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 (Type (u + 1)) (Type u)) q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 (Type (u + 1))
                      (Type u)) q45 :) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :);
                      have q49 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q2 (q8.run i)) q48 (Rep.reidx q3 q8) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type u)
                      (GermKit.U.standard (Type u)) _ A _ (fun i => q2 (q8.run i)) q49 (Rep.reidx q3 q8) :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q60) _ q48 :); have q62 := (Transfer.Prog.models_push _
                      (fun ρ => ρ.1.1.2 ≃ ρ.1.2) q22 _ 1 _ (fun i => Equiv.refl (q2 (q8.run i))) q50 q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 ≃ ρ.1.2) q22 _ q7 _ q9 q62 q10 :);
                      have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q47) _ q63 :); (Transfer.tr_eq _ _ (q7 * 1) _ _ _ q64 q10 :) :); have q66 := (@Transfer.tr_all q1 (HPerm A) (fun i => q2 i ≃ q2 i) (fun a =>
                      a * 1 = a) (fun i a => Equiv.trans (Equiv.refl (q2 i)) a = a) q6 q65 :); have q68 := (Transfer.finish _ _ q66 (fun (q67 : ShelfModel.Sample) => @q0 (q2 q67)) :); (Transfer.doneBase q1 _ q68 :) :);
                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q69 :)
                    exact Transfer.doneClose _ _ q71); clear A instGroupElHPerm; intro A); intro; rfl
  mul_assoc := by (suffices q0 : ∀ {A : Type u} (a b c : A ≃ A), Equiv.trans c (Equiv.trans b a) = Equiv.trans (Equiv.trans c b) a from (by
                      set_option backward.isDefEq.respectTransparency false in
                      let q4 := GermKit.U.standard (Type u)
                      let q37 := HEquiv A A
                      have q193 := fun (q1 : ShelfModel.Stage) => have q191 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 A q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ A _ q2
                        (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ A _ q2 q5 q3 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q6 :); have q187 := (fun
                        (q8 : Obj.El (HPerm A)) (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) ≃ q2 (q9.run i)) (q11 : Rep q9.stage q8 q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ A _ (fun i => q2
                        (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ A _ (fun i => q2 (q9.run i)) q12 (Rep.reidx q3 q9) :);
                        have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q13 :); have q185 := (fun (q15 : Obj.El (HPerm A)) (q16 : Reidx q9.stage) (q17 : (i : ShelfModel.Sample) → q2 (q9.run (q16.run i)) ≃ q2 (q9.run
                        (q16.run i))) (q18 : Rep q16.stage q15 q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ A _ (fun i => q2 (q9.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx
                        (Rep.reidx q3 q9) q16) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ A _ (fun i => q2 (q9.run (q16.run i))) q19 (Rep.reidx (Rep.reidx q3 q9) q16) :); have q21 := (Transfer.Prog.rep_readType _
                        (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q20 :); have q102 := (fun (q67 : ShelfModel.Stage) => have q100 := (fun (q68 : ShelfModel.Sample → Type u) (q69 : Rep q67 A q68) => have q72 := (Transfer.Prog.models_push _ (fun ρ =>
                        Type u) q4 _ A _ q68 (@Transfer.Prog.models_empty q67) q69 :); have q98 := (fun (q70 : ShelfModel.Sample → Type u) (q71 : Rep q67 A q70) => have q73 := (Transfer.Prog.models_push _ (fun ρ =>
                        Type u) q4 _ A _ q70 q72 q71 :); have q74 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q73 :); have q97 := (fun (q75 : Reidx q67) (q76 : (i : ShelfModel.Sample) → q68 (q75.run i) ≃ q70 (q75.run i))
                        (q77 : Rep q75.stage q15 q76) => have q78 := (@Transfer.tr_std q75.stage (Type (u + 1)) (Type u) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ A _ (fun i => q70 (q75.run i))
                        (@Transfer.Prog.models_empty q75.stage) (Rep.reidx q71 q75) :); have q96 := (fun (q79 : ShelfModel.Sample → Type u) (q80 : Rep q75.stage A q79) => have q82 := (Transfer.Prog.models_push _ (fun ρ =>
                        Type u) q4 _ A _ q79 q81 q80 :); have q83 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q82 :); have q95 := (fun (q84 : Reidx q75.stage) (q85 : (i : ShelfModel.Sample) → q70 (q75.run (q84.run i)) ≃ q79
                        (q84.run i)) (q86 : Rep q84.stage q8 q85) => have q87 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ A _ (fun i => q68 (q75.run (q84.run i))) (@Transfer.Prog.models_empty q84.stage) (Rep.reidx
                        (Rep.reidx q69 q75) q84) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ A _ (fun i => q70 (q75.run (q84.run i))) q87 (Rep.reidx (Rep.reidx q71 q75) q84) :);
                        have q89 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ A _ (fun i => q79 (q84.run i)) q88 (Rep.reidx q80 q84) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 ≃ ρ.1.2) q37 _ q15 _ (fun i => q76
                        (q84.run i)) q89 (Rep.reidx q77 q84) :); have q91 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 ≃ ρ.1.2) q37 _ q8 _ q85 q90 q86 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ A _ (fun i =>
                        q79 (q84.run i)) q87 (Rep.reidx q80 q84) :); have q93 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q92 :); have q94 := (@Transfer.Prog.fits q84.stage
                        ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type u) × Type u) × Type u) × (ρ.1.1.2 ≃ ρ.1.2)) × (ρ.1.1.2 ≃ ρ.1.2)) (fun ρ => ρ.1.1.1.1.2 ≃ ρ.1.1.2) (fun ρ => Equiv.trans ρ.1.2 ρ.2) (Transfer.Prog.push
                        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type u) × Type u) × Type u) × (ρ.1.1.2 ≃ ρ.1.2)) (fun ρ => ρ.1.1.2 ≃ ρ.1.2) q37 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type u) × Type u) × Type u) (fun ρ =>
                        ρ.1.1.2 ≃ ρ.1.2) q37 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type u) (fun ρ => Type u) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type u) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                        Type u) q4 Transfer.Prog.empty A) A) A) q15) q8) q37 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q68 (q75.run (q84.run i))⟩, q70 (q75.run (q84.run i))⟩, q79 (q84.run i)⟩, q76 (q84.run i)⟩, q85 i⟩) q91 q93 :);
                        (Transfer.doneBase q84.stage _ q94 :) :); (Transfer.discharge _ _ q37 _ _ q83 q95 :) :); (Transfer.dischargeFixed _ _ _ _ _ q78 q96 :) :); (Transfer.discharge _ _ q37 _ _ q74 q97 :) :);
                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q67 (Type (u + 1)) (Type u)) q98 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q67 (Type (u + 1)) (Type u)) q100 :) :); have q183 := (fun
                        (q22 : Obj.El (HPerm A)) (q23 : Reidx q16.stage) (q24 : (i : ShelfModel.Sample) → q2 (q9.run (q16.run (q23.run i))) ≃ q2 (q9.run (q16.run (q23.run i)))) (q25 : Rep q23.stage q22 q24) => have q62 := (fun
                        (q26 : ShelfModel.Stage) => have q60 := (fun (q27 : ShelfModel.Sample → Type u) (q28 : Rep q26 A q27) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ A _ q27
                        (@Transfer.Prog.models_empty q26) q28 :); have q58 := (fun (q29 : ShelfModel.Sample → Type u) (q30 : Rep q26 A q29) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ A _ q29 q31 q30 :);
                        have q33 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q32 :); have q57 := (fun (q34 : Reidx q26) (q35 : (i : ShelfModel.Sample) → q27 (q34.run i) ≃ q29 (q34.run i)) (q36 : Rep q34.stage q22 q35) =>
                        have q38 := (@Transfer.tr_std q34.stage (Type (u + 1)) (Type u) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ A _ (fun i => q29 (q34.run i)) (@Transfer.Prog.models_empty q34.stage)
                        (Rep.reidx q30 q34) :); have q56 := (fun (q39 : ShelfModel.Sample → Type u) (q40 : Rep q34.stage A q39) => have q42 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ A _ q39 q41 q40 :);
                        have q43 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q42 :); have q55 := (fun (q44 : Reidx q34.stage) (q45 : (i : ShelfModel.Sample) → q29 (q34.run (q44.run i)) ≃ q39 (q44.run i)) (q46 : Rep q44.stage
                        (q8 * q15) q45) => have q47 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ A _ (fun i => q27 (q34.run (q44.run i))) (@Transfer.Prog.models_empty q44.stage) (Rep.reidx (Rep.reidx q28 q34) q44) :);
                        have q48 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ A _ (fun i => q29 (q34.run (q44.run i))) q47 (Rep.reidx (Rep.reidx q30 q34) q44) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ A _
                        (fun i => q39 (q44.run i)) q48 (Rep.reidx q40 q44) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 ≃ ρ.1.2) q37 _ q22 _ (fun i => q35 (q44.run i)) q49 (Rep.reidx q36 q44) :);
                        have q51 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 ≃ ρ.1.2) q37 _ (q8 * q15) _ q45 q50 q46 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ A _ (fun i => q39 (q44.run i)) q47
                        (Rep.reidx q40 q44) :); have q53 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q52 :); have q54 := (@Transfer.Prog.fits q44.stage
                        ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type u) × Type u) × Type u) × (ρ.1.1.2 ≃ ρ.1.2)) × (ρ.1.1.2 ≃ ρ.1.2)) (fun ρ => ρ.1.1.1.1.2 ≃ ρ.1.1.2) (fun ρ => Equiv.trans ρ.1.2 ρ.2) (Transfer.Prog.push
                        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type u) × Type u) × Type u) × (ρ.1.1.2 ≃ ρ.1.2)) (fun ρ => ρ.1.1.2 ≃ ρ.1.2) q37 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type u) × Type u) × Type u) (fun ρ =>
                        ρ.1.1.2 ≃ ρ.1.2) q37 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type u) (fun ρ => Type u) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type u) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                        Type u) q4 Transfer.Prog.empty A) A) A) q22) (q8 * q15)) q37 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q27 (q34.run (q44.run i))⟩, q29 (q34.run (q44.run i))⟩, q39 (q44.run i)⟩, q35 (q44.run i)⟩, q45 i⟩) q51 q53 :);
                        (Transfer.doneBase q44.stage _ q54 :) :); (Transfer.discharge _ _ q37 _ _ q43 q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ q38 q56 :) :); (Transfer.discharge _ _ q37 _ _ q33 q57 :) :);
                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 (Type (u + 1)) (Type u)) q58 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 (Type (u + 1)) (Type u)) q60 :) :);
                        have q63 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ A _ (fun i => q2 (q9.run (q16.run (q23.run i)))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q16) q23) :);
                        have q64 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ A _ (fun i => q2 (q9.run (q16.run (q23.run i)))) q63 (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q16) q23) :); have q65 := (Transfer.Prog.models_push _
                        (fun ρ => Type u) q4 _ A _ (fun i => q2 (q9.run (q16.run (q23.run i)))) q64 (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q16) q23) :); have q66 := (Transfer.Prog.models_push _ (fun ρ =>
                        ρ.1.1.2 ≃ ρ.1.2) q37 _ q22 _ q24 q65 q25 :); have q103 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q102) _ (@Transfer.Prog.models_push _ _ _ q37 _ q8 _ _
                        (@Transfer.Prog.models_push _ _ _ q37 _ q15 _ _ q65 (@Rep.reidx _ _ _ q15 q17 q18 q23)) (@Rep.reidx _ _ _ q8 _ (@Rep.reidx _ _ _ q8 q10 q11 q16) q23)) :); have q104 := (@Transfer.Prog.models_push q23.stage
                        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type u) × Type u) × Type u) × (ρ.1.1.2 ≃ ρ.1.2)) (fun ρ => ρ.1.1.2 ≃ ρ.1.2) q37 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type u) × Type u) × Type u) (fun ρ =>
                        ρ.1.1.2 ≃ ρ.1.2) q37 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type u) (fun ρ => Type u) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type u) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                        Type u) q4 Transfer.Prog.empty A) A) A) q22) (q8 * q15) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q9.run (q16.run (q23.run i)))⟩, q2 (q9.run (q16.run (q23.run i)))⟩, q2 (q9.run (q16.run (q23.run i)))⟩, q24 i⟩) (fun i =>
                        Equiv.trans (q17 (q23.run i)) (q10 (q16.run (q23.run i)))) q66 q103 :); have q105 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q62) _ q104 :); have q141 := (fun (q106 : ShelfModel.Stage) =>
                        have q139 := (fun (q107 : ShelfModel.Sample → Type u) (q108 : Rep q106 A q107) => have q111 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ A _ q107 (@Transfer.Prog.models_empty q106) q108 :);
                        have q137 := (fun (q109 : ShelfModel.Sample → Type u) (q110 : Rep q106 A q109) => have q112 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ A _ q109 q111 q110 :); have q113 := (Transfer.Prog.rep_readType _
                        (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q112 :); have q136 := (fun (q114 : Reidx q106) (q115 : (i : ShelfModel.Sample) → q107 (q114.run i) ≃ q109 (q114.run i)) (q116 : Rep q114.stage (q15 * q22) q115) =>
                        have q117 := (@Transfer.tr_std q114.stage (Type (u + 1)) (Type u) :); have q120 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ A _ (fun i => q109 (q114.run i)) (@Transfer.Prog.models_empty q114.stage)
                        (Rep.reidx q110 q114) :); have q135 := (fun (q118 : ShelfModel.Sample → Type u) (q119 : Rep q114.stage A q118) => have q121 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ A _ q118 q120 q119 :);
                        have q122 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q121 :); have q134 := (fun (q123 : Reidx q114.stage) (q124 : (i : ShelfModel.Sample) → q109 (q114.run (q123.run i)) ≃ q118 (q123.run i))
                        (q125 : Rep q123.stage q8 q124) => have q126 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ A _ (fun i => q107 (q114.run (q123.run i))) (@Transfer.Prog.models_empty q123.stage) (Rep.reidx
                        (Rep.reidx q108 q114) q123) :); have q127 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ A _ (fun i => q109 (q114.run (q123.run i))) q126 (Rep.reidx (Rep.reidx q110 q114) q123) :);
                        have q128 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ A _ (fun i => q118 (q123.run i)) q127 (Rep.reidx q119 q123) :); have q129 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 ≃ ρ.1.2) q37 _
                        (q15 * q22) _ (fun i => q115 (q123.run i)) q128 (Rep.reidx q116 q123) :); have q130 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 ≃ ρ.1.2) q37 _ q8 _ q124 q129 q125 :); have q131 := (Transfer.Prog.models_push _
                        (fun ρ => Type u) q4 _ A _ (fun i => q118 (q123.run i)) q126 (Rep.reidx q119 q123) :); have q132 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q131 :); have q133 := (@Transfer.Prog.fits q123.stage
                        ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type u) × Type u) × Type u) × (ρ.1.1.2 ≃ ρ.1.2)) × (ρ.1.1.2 ≃ ρ.1.2)) (fun ρ => ρ.1.1.1.1.2 ≃ ρ.1.1.2) (fun ρ => Equiv.trans ρ.1.2 ρ.2) (Transfer.Prog.push
                        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type u) × Type u) × Type u) × (ρ.1.1.2 ≃ ρ.1.2)) (fun ρ => ρ.1.1.2 ≃ ρ.1.2) q37 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type u) × Type u) × Type u) (fun ρ =>
                        ρ.1.1.2 ≃ ρ.1.2) q37 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type u) (fun ρ => Type u) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type u) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                        Type u) q4 Transfer.Prog.empty A) A) A) (q15 * q22)) q8) q37 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q107 (q114.run (q123.run i))⟩, q109 (q114.run (q123.run i))⟩, q118 (q123.run i)⟩, q115 (q123.run i)⟩, q124 i⟩) q130 q132 :);
                        (Transfer.doneBase q123.stage _ q133 :) :); (Transfer.discharge _ _ q37 _ _ q122 q134 :) :); (Transfer.dischargeFixed _ _ _ _ _ q117 q135 :) :); (Transfer.discharge _ _ q37 _ _ q113 q136 :) :);
                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q106 (Type (u + 1)) (Type u)) q137 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q106 (Type (u + 1)) (Type u)) q139 :) :); have q177 := (fun
                        (q142 : ShelfModel.Stage) => have q175 := (fun (q143 : ShelfModel.Sample → Type u) (q144 : Rep q142 A q143) => have q147 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ A _ q143
                        (@Transfer.Prog.models_empty q142) q144 :); have q173 := (fun (q145 : ShelfModel.Sample → Type u) (q146 : Rep q142 A q145) => have q148 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ A _ q145 q147 q146 :);
                        have q149 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q148 :); have q172 := (fun (q150 : Reidx q142) (q151 : (i : ShelfModel.Sample) → q143 (q150.run i) ≃ q145 (q150.run i))
                        (q152 : Rep q150.stage q22 q151) => have q153 := (@Transfer.tr_std q150.stage (Type (u + 1)) (Type u) :); have q156 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ A _ (fun i => q145 (q150.run i))
                        (@Transfer.Prog.models_empty q150.stage) (Rep.reidx q146 q150) :); have q171 := (fun (q154 : ShelfModel.Sample → Type u) (q155 : Rep q150.stage A q154) => have q157 := (Transfer.Prog.models_push _ (fun ρ =>
                        Type u) q4 _ A _ q154 q156 q155 :); have q158 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q157 :); have q170 := (fun (q159 : Reidx q150.stage) (q160 : (i : ShelfModel.Sample) → q145 (q150.run
                        (q159.run i)) ≃ q154 (q159.run i)) (q161 : Rep q159.stage q15 q160) => have q162 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ A _ (fun i => q143 (q150.run (q159.run i)))
                        (@Transfer.Prog.models_empty q159.stage) (Rep.reidx (Rep.reidx q144 q150) q159) :); have q163 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ A _ (fun i => q145 (q150.run (q159.run i))) q162 (Rep.reidx
                        (Rep.reidx q146 q150) q159) :); have q164 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ A _ (fun i => q154 (q159.run i)) q163 (Rep.reidx q155 q159) :); have q165 := (Transfer.Prog.models_push _ (fun ρ =>
                        ρ.1.1.2 ≃ ρ.1.2) q37 _ q22 _ (fun i => q151 (q159.run i)) q164 (Rep.reidx q152 q159) :); have q166 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 ≃ ρ.1.2) q37 _ q15 _ q160 q165 q161 :);
                        have q167 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ A _ (fun i => q154 (q159.run i)) q162 (Rep.reidx q155 q159) :); have q168 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q167 :);
                        have q169 := (@Transfer.Prog.fits q159.stage ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type u) × Type u) × Type u) × (ρ.1.1.2 ≃ ρ.1.2)) × (ρ.1.1.2 ≃ ρ.1.2)) (fun ρ => ρ.1.1.1.1.2 ≃ ρ.1.1.2) (fun ρ =>
                        Equiv.trans ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type u) × Type u) × Type u) × (ρ.1.1.2 ≃ ρ.1.2)) (fun ρ => ρ.1.1.2 ≃ ρ.1.2) q37 (Transfer.Prog.push
                        ((_ : (_ : (_ : PUnit.{1}) × Type u) × Type u) × Type u) (fun ρ => ρ.1.1.2 ≃ ρ.1.2) q37 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type u) (fun ρ => Type u) q4 (Transfer.Prog.push
                        ((_ : PUnit.{1}) × Type u) (fun ρ => Type u) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) q4 Transfer.Prog.empty A) A) A) q22) q15) q37 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q143 (q150.run (q159.run i))⟩, q145 (q150.run
                        (q159.run i))⟩, q154 (q159.run i)⟩, q151 (q159.run i)⟩, q160 i⟩) q166 q168 :); (Transfer.doneBase q159.stage _ q169 :) :); (Transfer.discharge _ _ q37 _ _ q158 q170 :) :);
                        (Transfer.dischargeFixed _ _ _ _ _ q153 q171 :) :); (Transfer.discharge _ _ q37 _ _ q149 q172 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q142 (Type (u + 1)) (Type u)) q173 :) :);
                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q142 (Type (u + 1)) (Type u)) q175 :) :); have q178 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q177) _
                        (@Transfer.Prog.models_push _ _ _ q37 _ q15 _ _ q66 (@Rep.reidx _ _ _ q15 q17 q18 q23)) :); have q179 := (@Transfer.Prog.models_push q23.stage ((_ : (_ : (_ : PUnit.{1}) × Type u) × Type u) × Type u) (fun ρ =>
                        ρ.1.1.2 ≃ ρ.1.2) q37 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type u) (fun ρ => Type u) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type u) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                        Type u) q4 Transfer.Prog.empty A) A) A) (q15 * q22) (fun i => ⟨⟨⟨PUnit.unit, q2 (q9.run (q16.run (q23.run i)))⟩, q2 (q9.run (q16.run (q23.run i)))⟩, q2 (q9.run (q16.run (q23.run i)))⟩) (fun i => Equiv.trans (q24 i)
                        (q17 (q23.run i))) q65 q178 :); have q180 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 ≃ ρ.1.2) q37 _ q8 _ (fun i => q10 (q16.run (q23.run i))) q179 (@Rep.reidx _ _ _ q8 _
                        (@Rep.reidx _ _ _ q8 q10 q11 q16) q23) :); have q181 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q141) _ q180 :); (Transfer.tr_eq _ _ (q8 * q15 * q22) (q8 * (q15 * q22)) _ _ q105 q181 :) :);
                        (@Transfer.tr_all q16.stage (HPerm A) (fun i => q2 (q9.run (q16.run i)) ≃ q2 (q9.run (q16.run i))) (fun c => q8 * q15 * c = q8 * (q15 * c)) (fun i c => Equiv.trans c (Equiv.trans (q17 i) (q10
                        (q16.run i))) = Equiv.trans (Equiv.trans c (q17 i)) (q10 (q16.run i))) q21 q183 :) :); (Transfer.tr_all (HPerm A) _ (fun b => ∀ (c : Obj.El (HPerm A)), q8 * b * c = q8 * (b * c)) (fun i b => ∀ (c : q2 (q9.run i) ≃ q2
                        (q9.run i)), Equiv.trans c (Equiv.trans b (q10 i)) = Equiv.trans (Equiv.trans c b) (q10 i)) q14 q185 :) :); have q188 := (Transfer.tr_all (HPerm A) _ (fun a => ∀ (b c : Obj.El (HPerm A)), a * b * c = a * (b * c))
                        (fun i a => ∀ (b c : q2 i ≃ q2 i), Equiv.trans c (Equiv.trans b a) = Equiv.trans (Equiv.trans c b) a) q7 q187 :); have q190 := (Transfer.finish _ _ q188 (fun (q189 : ShelfModel.Sample) => @q0 (q2 q189)) :);
                        (Transfer.doneBase q1 _ q190 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q191 :)
                      exact Transfer.doneClose _ _ q193); clear A instGroupElHPerm; intro A); intros; rfl
  inv_mul_cancel := by (suffices q0 : ∀ {A : Type u} (a : A ≃ A), Equiv.trans a (Equiv.symm a) = Equiv.refl A from (by
                           set_option backward.isDefEq.respectTransparency false in
                           let q22 := HEquiv A A
                           have q88 := fun (q79 : ShelfModel.Stage) => have q86 := (fun (q80 : ShelfModel.Sample → Type u) (q81 : Rep q79 A q80) => have q82 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
                             (Type u)) _ A _ q80 (@Transfer.Prog.models_empty q79) q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ q80 q82 q81 :);
                             have q84 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q83 :); have q85 := (@Transfer.Prog.fits q79 ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2 ≃ ρ.2) (fun ρ => Equiv.refl ρ.2)
                             (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty A) (HPerm A) (fun i => ⟨PUnit.unit, q80 i⟩) q82 q84 :); (Transfer.doneBase q79 _ q85 :) :);
                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q79 (Type (u + 1)) (Type u)) q86 :)
                           have q96 := fun (q1 : ShelfModel.Stage) => have q94 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 A q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ q2
                             (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ =>
                             ρ.1.2 ≃ ρ.2) _ _ q5 :); have q90 := (fun (q7 : Obj.El (HPerm A)) (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → q2 (q8.run i) ≃ q2 (q8.run i)) (q10 : Rep q8.stage q7 q9) => have q47 := (fun
                             (q11 : ShelfModel.Stage) => have q45 := (fun (q12 : ShelfModel.Sample → Type u) (q13 : Rep q11 A q12) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ q12
                             (@Transfer.Prog.models_empty q11) q13 :); have q43 := (fun (q14 : ShelfModel.Sample → Type u) (q15 : Rep q11 A q14) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
                             (Type u)) _ A _ q14 q16 q15 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q17 :); have q42 := (fun (q19 : Reidx q11) (q20 : (i : ShelfModel.Sample) → q12 (q19.run i) ≃ q14 (q19.run i))
                             (q21 : Rep q19.stage q7 q20) => have q23 := (@Transfer.tr_std q19.stage (Type (u + 1)) (Type u) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q14
                             (q19.run i)) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx q15 q19) :); have q41 := (fun (q24 : ShelfModel.Sample → Type u) (q25 : Rep q19.stage A q24) => have q27 := (Transfer.Prog.models_push _ (fun ρ =>
                             Type u) (GermKit.U.standard (Type u)) _ A _ q24 q26 q25 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q27 :); have q40 := (fun (q29 : Reidx q19.stage)
                             (q30 : (i : ShelfModel.Sample) → q14 (q19.run (q29.run i)) ≃ q24 (q29.run i)) (q31 : Rep q29.stage q7⁻¹ q30) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _
                             (fun i => q12 (q19.run (q29.run i))) (@Transfer.Prog.models_empty q29.stage) (Rep.reidx (Rep.reidx q13 q19) q29) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _
                             (fun i => q14 (q19.run (q29.run i))) q32 (Rep.reidx (Rep.reidx q15 q19) q29) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q24 (q29.run i)) q33
                             (Rep.reidx q25 q29) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 ≃ ρ.1.2) q22 _ q7 _ (fun i => q20 (q29.run i)) q34 (Rep.reidx q21 q29) :); have q36 := (Transfer.Prog.models_push _ (fun ρ =>
                             ρ.1.1.2 ≃ ρ.1.2) q22 _ (q7⁻¹) _ q30 q35 q31 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q24 (q29.run i)) q32 (Rep.reidx q25 q29) :);
                             have q38 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q37 :); have q39 := (@Transfer.Prog.fits q29.stage
                             ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type u) × Type u) × Type u) × (ρ.1.1.2 ≃ ρ.1.2)) × (ρ.1.1.2 ≃ ρ.1.2)) (fun ρ => ρ.1.1.1.1.2 ≃ ρ.1.1.2) (fun ρ => Equiv.trans ρ.1.2 ρ.2) (Transfer.Prog.push
                             ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type u) × Type u) × Type u) × (ρ.1.1.2 ≃ ρ.1.2)) (fun ρ => ρ.1.1.2 ≃ ρ.1.2) q22 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type u) × Type u) × Type u) (fun ρ =>
                             ρ.1.1.2 ≃ ρ.1.2) q22 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type u) (fun ρ => Type u) (GermKit.U.standard (Type u)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type u)
                             (GermKit.U.standard (Type u)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty A) A) A) q7) q7⁻¹) q22 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q12 (q19.run (q29.run i))⟩, q14
                             (q19.run (q29.run i))⟩, q24 (q29.run i)⟩, q20 (q29.run i)⟩, q30 i⟩) q36 q38 :); (Transfer.doneBase q29.stage _ q39 :) :); (Transfer.discharge _ _ q22 _ _ q28 q40 :) :);
                             (Transfer.dischargeFixed _ _ _ _ _ q23 q41 :) :); (Transfer.discharge _ _ q22 _ _ q18 q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 (Type (u + 1)) (Type u)) q43 :) :);
                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 (Type (u + 1)) (Type u)) q45 :) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q2
                             (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q2 (q8.run i)) q48
                             (Rep.reidx q3 q8) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q2 (q8.run i)) q49 (Rep.reidx q3 q8) :); have q51 := (Transfer.Prog.models_push _
                             (fun ρ => ρ.1.1.2 ≃ ρ.1.2) q22 _ q7 _ q9 q50 q10 :); have q75 := (fun (q52 : ShelfModel.Stage) => have q73 := (fun (q53 : ShelfModel.Sample → Type u) (q54 : Rep q52 A q53) =>
                             have q57 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ q53 (@Transfer.Prog.models_empty q52) q54 :); have q71 := (fun (q55 : ShelfModel.Sample → Type u)
                             (q56 : Rep q52 A q55) => have q58 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ q55 q57 q56 :); have q59 := (Transfer.Prog.rep_readType _ (fun ρ =>
                             ρ.1.2 ≃ ρ.2) _ _ q58 :); have q70 := (fun (q60 : Reidx q52) (q61 : (i : ShelfModel.Sample) → q53 (q60.run i) ≃ q55 (q60.run i)) (q62 : Rep q60.stage q7 q61) => have q63 := (Transfer.Prog.models_push _ (fun ρ =>
                             Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q53 (q60.run i)) (@Transfer.Prog.models_empty q60.stage) (Rep.reidx q54 q60) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type u)
                             (GermKit.U.standard (Type u)) _ A _ (fun i => q55 (q60.run i)) q63 (Rep.reidx q56 q60) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.2) q22 _ q7 _ q61 q64 q62 :);
                             have q66 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q55 (q60.run i)) (@Transfer.Prog.models_empty q60.stage) (Rep.reidx q56 q60) :);
                             have q67 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q53 (q60.run i)) q66 (Rep.reidx q54 q60) :); have q68 := (Transfer.Prog.rep_readType _ (fun ρ =>
                             ρ.1.2 ≃ ρ.2) _ _ q67 :); have q69 := (@Transfer.Prog.fits q60.stage ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type u) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.2 ≃ ρ.1.1.2) (fun ρ => Equiv.symm ρ.2) (Transfer.Prog.push
                             ((_ : (_ : PUnit.{1}) × Type u) × Type u) (fun ρ => ρ.1.2 ≃ ρ.2) q22 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type u) (GermKit.U.standard (Type u)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u)
                             (GermKit.U.standard (Type u)) Transfer.Prog.empty A) A) q7) q22 (fun i => ⟨⟨⟨PUnit.unit, q53 (q60.run i)⟩, q55 (q60.run i)⟩, q61 i⟩) q65 q68 :); (Transfer.doneBase q60.stage _ q69 :) :);
                             (Transfer.discharge _ _ q22 _ _ q59 q70 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q52 (Type (u + 1)) (Type u)) q71 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q52 (Type (u + 1))
                             (Type u)) q73 :) :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q75) _ (@Transfer.Prog.models_push _ _ _ q22 _ q7 _ q9 q49 q10) :); have q77 := (@Transfer.Prog.models_push q8.stage
                             ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type u) × Type u) × Type u) × (ρ.1.1.2 ≃ ρ.1.2)) (fun ρ => ρ.1.1.2 ≃ ρ.1.2) q22 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type u) × Type u) × Type u) (fun ρ =>
                             ρ.1.1.2 ≃ ρ.1.2) q22 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type u) (fun ρ => Type u) (GermKit.U.standard (Type u)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type u)
                             (GermKit.U.standard (Type u)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty A) A) A) q7) (q7⁻¹) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q8.run i)⟩, q2 (q8.run i)⟩, q2
                             (q8.run i)⟩, q9 i⟩) (fun i => Equiv.symm (q9 i)) q51 q76 :); have q78 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q47) _ q77 :); have q89 := (Transfer.Prog.rep_read _ _ _ _ _
                             (Transfer.doneClose _ _ q88) _ q48 :); (Transfer.tr_eq _ _ (q7⁻¹ * q7) _ _ _ q78 q89 :) :); have q91 := (@Transfer.tr_all q1 (HPerm A) (fun i => q2 i ≃ q2 i) (fun a => a⁻¹ * a = 1) (fun i a => Equiv.trans a
                             (Equiv.symm a) = Equiv.refl (q2 i)) q6 q90 :); have q93 := (Transfer.finish _ _ q91 (fun (q92 : ShelfModel.Sample) => @q0 (q2 q92)) :); (Transfer.doneBase q1 _ q93 :) :);
                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q94 :)
                           exact Transfer.doneClose _ _ q96); clear A instGroupElHPerm; intro A); simp

@[simp] theorem HPerm.one_apply (x : A) : (1 : HPerm A) x = x := by (suffices q0 : ∀ {A : Type u} (x : A), DFunLike.coe (Equiv.refl A) x = x from (by
                                                                        set_option backward.isDefEq.respectTransparency false in
                                                                        have q33 := fun (q7 : ShelfModel.Stage) => have q31 := (fun (q8 : ShelfModel.Sample → Type u) (q9 : Rep q7 A q8) => have q12 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                          Type u) (GermKit.U.standard (Type u)) _ A _ q8 (@Transfer.Prog.models_empty q7) q9 :); have q29 := (fun (q10 : ShelfModel.Sample → Type u) (q11 : Rep q7 A q10) =>
                                                                          have q13 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ q10 q12 q11 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                          ρ.1.2 ≃ ρ.2) _ _ q13 :); have q28 := (fun (q15 : Reidx q7) (q16 : (i : ShelfModel.Sample) → q8 (q15.run i) ≃ q10 (q15.run i)) (q17 : @Rep q15.stage (HEquiv A A)
                                                                          (fun i => q8 (q15.run i) ≃ q10 (q15.run i)) 1 q16) => have q26 := (fun (q18 : Reidx q15.stage) (q19 : (i : ShelfModel.Sample) → q8 (q15.run (q18.run i)))
                                                                          (q20 : Rep q18.stage x q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q8 (q15.run (q18.run i)))
                                                                          (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx q9 q15) q18) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
                                                                          (Type u)) _ A _ (fun i => q10 (q15.run (q18.run i))) q21 (Rep.reidx (Rep.reidx q11 q15) q18) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.2)
                                                                          (HEquiv A A) _ 1 _ (fun i => q16 (q18.run i)) q22 (Rep.reidx q17 q18) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ x _ q19 q23 q20 :);
                                                                          have q25 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.2) (fun ρ => DFunLike.coe ρ.1.2 ρ.2) _ A _ q24 (Rep.reidx (Rep.reidx q11 q15) q18) :);
                                                                          (Transfer.doneBase q18.stage _ q25 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q9 q15) q26 :) :); (Transfer.discharge _ _ (HEquiv A A) _ _ q14 q28 :) :);
                                                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 (Type (u + 1)) (Type u)) q29 :) :);
                                                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 (Type (u + 1)) (Type u)) q31 :)
                                                                        have q43 := fun (q34 : ShelfModel.Stage) => have q41 := (fun (q35 : ShelfModel.Sample → Type u) (q36 : Rep q34 A q35) => have q37 := (Transfer.Prog.models_push _
                                                                          (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ q35 (@Transfer.Prog.models_empty q34) q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type u)
                                                                          (GermKit.U.standard (Type u)) _ A _ q35 q37 q36 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q38 :); have q40 := (@Transfer.Prog.fits q34
                                                                          ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2 ≃ ρ.2) (fun ρ => Equiv.refl ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard
                                                                          (Type u)) Transfer.Prog.empty A) (HPerm A) (fun i => ⟨PUnit.unit, q35 i⟩) q37 q39 :); (Transfer.doneBase q34 _ q40 :) :);
                                                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q34 (Type (u + 1)) (Type u)) q41 :)
                                                                        have q57 := fun (q1 : ShelfModel.Stage) => have q55 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 A q2) => have q54 := (fun (q4 : Reidx q1)
                                                                          (q5 : (i : ShelfModel.Sample) → q2 (q4.run i)) (q6 : Rep q4.stage x q5) => have q44 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
                                                                          (Type u)) _ A _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                          (Transfer.doneClose _ _ q43) _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q2 (q4.run i)) q44
                                                                          (Rep.reidx q3 q4) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv A A) _ 1 _ (fun i => Equiv.refl (q2 (q4.run i))) q46 q45 :);
                                                                          have q48 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ x _ q5 q47 q6 :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q33) _ q48 :);
                                                                          have q50 := (Transfer.tr_eq _ _ (HEquiv.eval 1 x) _ _ _ q49 q6 :); have q52 := (fun (q51 : ShelfModel.Sample) => @q0 (q2 (q4.run q51)) (q5 q51) :);
                                                                          (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q50 q52) :) :); (Transfer.discharge _ _ _ _ _ q3 q54 :) :);
                                                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q55 :)
                                                                        exact Transfer.doneClose _ _ q57); clear A one_apply x; intro A x); rfl

@[simp] theorem HPerm.mul_apply (f g : HPerm A) (x : A) :
    (f * g) x = f (g x) := hetrans_apply ..

@[simp] theorem HPerm.apply_inv_self (f : HPerm A) (x : A) :
    f (f⁻¹ x) = x := happly_symm_apply ..

@[simp] theorem HPerm.inv_apply_self (f : HPerm A) (x : A) :
    f⁻¹ (f x) = x := hsymm_apply_apply ..

theorem HPerm.hsymm_eq_inv (f : HPerm A) : hsymm f = f⁻¹ := rfl

instance [a : HFinite A] [b : HFinite B] : HFinite (HEquiv A B) := by
  (suffices q0 : ∀ {A : Type u} [a : Finite A] {B : Type v} [b : Finite B], Finite (A ≃ B) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q26 := fun (q1 : ShelfModel.Stage) => have q24 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 A q2) => have q4 := (Transfer.tr_fact (IsHFinite A) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ A _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q23 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q7 := (@Transfer.tr_std q5.stage (Type (v + 1)) (Type v) :);
        have q22 := (fun (q8 : ShelfModel.Sample → Type v) (q9 : Rep q5.stage B q8) => have q10 := (Transfer.tr_fact (IsHFinite B) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ B _ q8
        (@Transfer.Prog.models_empty _) q9)) :); have q21 := (fun (q11 : Reidx q5.stage) (q12 : ∀ (i : ShelfModel.Sample), Finite (q8 (q11.run i))) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
        (Type u)) _ A _ (fun i => q2 (q5.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q5) q11) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ B _
        (fun i => q8 (q11.run i)) q13 (Rep.reidx q9 q11) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type (max v u)) (GermKit.U.standard (Type
        (max v u))) _ (HEquiv A B) _ (fun i => q2 (q5.run (q11.run i)) ≃ q8 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) q15 :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q16 :); have q19 := (fun
        (q18 : ShelfModel.Sample) => @q0 _ (q6 (q11.run q18)) _ (q12 q18) :); have q20 := (Transfer.finish _ _ (Transfer.tr_fact (IsHFinite (HEquiv A B)) _ q17) q19 :); (Transfer.doneBase q11.stage _ q20 :) :);
        (Transfer.dischargeProof _ _ _ b _ q10 q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ q7 q22 :) :); (Transfer.dischargeProof _ _ _ a _ q4 q23 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q24 :)
      exact Transfer.doneClose _ _ q26); clear A B instHFiniteHEquiv a b; intro A a B b)
  infer_instance

end OAI.NumberTheory.RankCircuits.NSA
