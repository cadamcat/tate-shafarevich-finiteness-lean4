-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import Mathlib.SetTheory.Cardinal.Finite
public import OAI.NumberTheory.RankCircuits.NSA.Transfer

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter

/-!
# Some common internal types and operations
-/

scoped notation "ℕˢ" => fixed Nat
scoped notation "ℤˢ" => fixed Int

def Arr (A : Obj.{u}) (B : Obj.{v}) : Obj := Transfer.Prog.readType ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => (delta% (delta% ρ.1).2) → (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type v)
  (GermKit.U.standard (Type v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty A) B)
scoped infixr:25 " ⟶ᵢ " => Arr

section
variable {A : Obj.{u}} {B : Obj.{v}} {C : Obj.{w}}

def ieval (f : A ⟶ᵢ B) (x : A) : B := Transfer.Prog.read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × ((delta% (delta% ρ.1).2) → (delta% ρ.2))) × (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => (delta% (delta% (delta% ρ.1).1).2))
  (fun ρ => (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × ((delta% (delta% ρ.1).2) → (delta% ρ.2))) (fun ρ => (delta% (delta% (delta% ρ.1).1).2)) A (Transfer.Prog.push
  ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => (delta% (delta% ρ.1).2) → (delta% ρ.2)) (Arr A B) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type v) (GermKit.U.standard (Type v)) (Transfer.Prog.push PUnit.{1} (fun ρ =>
  Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty A) B) f) x) B (by
                                          (set_option backward.isDefEq.respectTransparency false in
                                           have q27 := fun (q1 : ShelfModel.Stage) => have q25 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 A q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
                                             (Type u)) _ A _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q23 := (fun (q4 : ShelfModel.Sample → Type v) (q5 : Rep q1 B q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type v)
                                             (GermKit.U.standard (Type v)) _ B _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q22 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2
                                             (q9.run i) → q4 (q9.run i)) (q11 : Rep q9.stage f q10) => have q20 := (fun (q12 : Reidx q9.stage) (q13 : (i : ShelfModel.Sample) → q2 (q9.run (q12.run i))) (q14 : Rep q12.stage x q13) =>
                                             have q15 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q2 (q9.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx
                                             (Rep.reidx q3 q9) q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ B _ (fun i => q4 (q9.run (q12.run i))) q15 (Rep.reidx
                                             (Rep.reidx q5 q9) q12) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr A B) _ f _ (fun i => q10 (q12.run i)) q16 (Rep.reidx q11 q12) :);
                                             have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ x _ q13 q17 q14 :); have q19 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) _ B _ q18 (Rep.reidx
                                             (Rep.reidx q5 q9) q12) :); (Transfer.doneBase q12.stage _ q19 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q9) q20 :) :); (Transfer.discharge _ _ (Arr A B) _ _ q8 q22 :) :);
                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (v + 1)) (Type v)) q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q25 :)
                                           exact Transfer.doneClose _ _ q27))

instance : CoeFun (A ⟶ᵢ B) (fun _ => A → B) := ⟨ieval⟩

theorem arr_ext {f g : A ⟶ᵢ B} : (∀ x, f x = g x) → f = g := by
  (suffices q0 : ∀ {A : Type u} {B : Type v} {f g : A → B}, (∀ (x : A), f x = g x) → f = g from (by
      set_option backward.isDefEq.respectTransparency false in
      let q12 := Arr A B
      have q99 := fun (q1 : ShelfModel.Stage) => have q97 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 A q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q95 := (fun (q4 : ShelfModel.Sample → Type v) (q5 : Rep q1 B q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ B _ q4 q6 q5 :);
        have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q94 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) → q4 (q9.run i)) (q11 : Rep q9.stage f q10) =>
        have q13 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q14 := (Transfer.Prog.models_push _ (fun ρ =>
        Type v) (GermKit.U.standard (Type v)) _ B _ (fun i => q4 (q9.run i)) q13 (Rep.reidx q5 q9) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q14 :); have q93 := (fun (q16 : Reidx q9.stage)
        (q17 : (i : ShelfModel.Sample) → q2 (q9.run (q16.run i)) → q4 (q9.run (q16.run i))) (q18 : Rep q16.stage g q17) => have q86 := (fun (q19 : Obj.El A) (q20 : Reidx q16.stage) (q21 : (i : ShelfModel.Sample) → q2 (q9.run (q16.run
        (q20.run i)))) (q22 : Rep q20.stage q19 q21) => have q49 := (fun (q23 : ShelfModel.Stage) => have q47 := (fun (q24 : ShelfModel.Sample → Type u) (q25 : Rep q23 A q24) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Type u)
        (GermKit.U.standard (Type u)) _ A _ q24 (@Transfer.Prog.models_empty q23) q25 :); have q45 := (fun (q26 : ShelfModel.Sample → Type v) (q27 : Rep q23 B q26) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type v)
        (GermKit.U.standard (Type v)) _ B _ q26 q28 q27 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q29 :); have q44 := (fun (q31 : Reidx q23) (q32 : (i : ShelfModel.Sample) → q24 (q31.run i) → q26 (q31.run i))
        (q33 : Rep q31.stage f q32) => have q42 := (fun (q34 : Reidx q31.stage) (q35 : (i : ShelfModel.Sample) → q24 (q31.run (q34.run i))) (q36 : Rep q34.stage q19 q35) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Type u)
        (GermKit.U.standard (Type u)) _ A _ (fun i => q24 (q31.run (q34.run i))) (@Transfer.Prog.models_empty q34.stage) (Rep.reidx (Rep.reidx q25 q31) q34) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard
        (Type v)) _ B _ (fun i => q26 (q31.run (q34.run i))) q37 (Rep.reidx (Rep.reidx q27 q31) q34) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q12 _ f _ (fun i => q32 (q34.run i)) q38 (Rep.reidx q33 q34) :);
        have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ q19 _ q35 q39 q36 :); have q41 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) _ B _ q40 (Rep.reidx (Rep.reidx q27 q31) q34) :);
        (Transfer.doneBase q34.stage _ q41 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q25 q31) q42 :) :); (Transfer.discharge _ _ q12 _ _ q30 q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23 (Type (v + 1))
        (Type v)) q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23 (Type (u + 1)) (Type u)) q47 :) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q2 (q9.run
        (q16.run (q20.run i)))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q16) q20) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ B _ (fun i => q4
        (q9.run (q16.run (q20.run i)))) q50 (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q16) q20) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q12 _ f _ (fun i => q10 (q16.run (q20.run i))) q51 (Rep.reidx
        (Rep.reidx q11 q16) q20) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ q19 _ q21 q52 q22 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q49) _ q53 :); have q81 := (fun
        (q55 : ShelfModel.Stage) => have q79 := (fun (q56 : ShelfModel.Sample → Type u) (q57 : Rep q55 A q56) => have q60 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ q56
        (@Transfer.Prog.models_empty q55) q57 :); have q77 := (fun (q58 : ShelfModel.Sample → Type v) (q59 : Rep q55 B q58) => have q61 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ B _ q58 q60 q59 :);
        have q62 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q61 :); have q76 := (fun (q63 : Reidx q55) (q64 : (i : ShelfModel.Sample) → q56 (q63.run i) → q58 (q63.run i)) (q65 : Rep q63.stage g q64) => have q74 := (fun
        (q66 : Reidx q63.stage) (q67 : (i : ShelfModel.Sample) → q56 (q63.run (q66.run i))) (q68 : Rep q66.stage q19 q67) => have q69 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q56
        (q63.run (q66.run i))) (@Transfer.Prog.models_empty q66.stage) (Rep.reidx (Rep.reidx q57 q63) q66) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ B _ (fun i => q58 (q63.run
        (q66.run i))) q69 (Rep.reidx (Rep.reidx q59 q63) q66) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q12 _ g _ (fun i => q64 (q66.run i)) q70 (Rep.reidx q65 q66) :); have q72 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.2) A _ q19 _ q67 q71 q68 :); have q73 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) _ B _ q72 (Rep.reidx (Rep.reidx q59 q63) q66) :); (Transfer.doneBase q66.stage _ q73 :) :);
        (Transfer.discharge _ _ _ _ _ (Rep.reidx q57 q63) q74 :) :); (Transfer.discharge _ _ q12 _ _ q62 q76 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q55 (Type (v + 1)) (Type v)) q77 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q55 (Type (u + 1)) (Type u)) q79 :) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q12 _ g _ (fun i => q17 (q20.run i)) q51
        (@Rep.reidx _ q12 _ g q17 q18 q20) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ q19 _ q21 q82 q22 :); have q84 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q81) _ q83 :); (Transfer.tr_eq _ _
        (ieval f q19) (ieval g q19) _ _ q54 q84 :) :); have q87 := (@Transfer.tr_all q16.stage A (fun i => q2 (q9.run (q16.run i))) (fun x => ieval f x = ieval g x) (fun i x => q10 (q16.run i) x = q17 i x) (Rep.reidx
        (Rep.reidx q3 q9) q16) q86 :); have q88 := (Transfer.tr_arrow _ _ _ _ q87 (@Transfer.tr_eq _ q12 _ f g _ q17 (Rep.reidx q11 q16) q18) :); have q91 := (fun (q89 : ShelfModel.Sample) => @q0 (q2 (q9.run (q16.run q89))) (q4 (q9.run
        (q16.run q89))) (q10 (q16.run q89)) (q17 q89) :); (Transfer.doneBase q16.stage _ (Transfer.finish _ _ q88 q91) :) :); (Transfer.discharge _ _ q12 _ _ q15 q93 :) :); (Transfer.discharge _ _ q12 _ _ q8 q94 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (v + 1)) (Type v)) q95 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q97 :)
      exact Transfer.doneClose _ _ q99); clear A B arr_ext f g; intro A B f g)
  exact fun h => funext h

set_option maxHeartbeats 4000000 in
set_option autoImplicit true in
def iid (A : Obj.{u_1}) : A ⟶ᵢ A := Transfer.Prog.read ((_ : PUnit.{1}) × Type u_1) (fun ρ => (delta% ρ.2) → (delta% ρ.2)) (fun ρ => id) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard
  (Type u_1)) Transfer.Prog.empty A) (Arr A A) (by
                                        (set_option backward.isDefEq.respectTransparency false in
                                         have q10 := fun (q1 : ShelfModel.Stage) => have q8 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 A q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
                                           (Type u_1)) _ A _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ A _ q2 q4 q3 :);
                                           have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q7 := (@Transfer.Prog.fits q1 ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → ρ.2) (fun ρ => id)
                                           (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty A) (Arr A A) (fun i => ⟨PUnit.unit, q2 i⟩) q4 q6 :); (Transfer.doneBase q1 _ q7 :) :);
                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q8 :)
                                         exact Transfer.doneClose _ _ q10))

def icomp (g : B ⟶ᵢ C) (f : A ⟶ᵢ B) : A ⟶ᵢ C := Transfer.Prog.read
  ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × Type w) × ((delta% (delta% ρ.1).2) → (delta% ρ.2))) × ((delta% (delta% (delta% (delta% ρ.1).1).1).2) → (delta% (delta% (delta% ρ.1).1).2))) (fun ρ =>
  (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) → (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => (delta% (delta% ρ.1).2) ∘ (delta% ρ.2)) (Transfer.Prog.push
  ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × Type w) × ((delta% (delta% ρ.1).2) → (delta% ρ.2))) (fun ρ => (delta% (delta% (delta% (delta% ρ.1).1).1).2) → (delta% (delta% (delta% ρ.1).1).2)) (Arr A B) (Transfer.Prog.push
  ((_ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × Type w) (fun ρ => (delta% (delta% ρ.1).2) → (delta% ρ.2)) (Arr B C) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => Type w) (GermKit.U.standard (Type w))
  (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type v) (GermKit.U.standard (Type v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty A) B) C) g) f) (Arr A C) (by
                                                    (set_option backward.isDefEq.respectTransparency false in
                                                     have q36 := fun (q1 : ShelfModel.Stage) => have q34 := (fun (q2 : ShelfModel.Sample → Type v) (q3 : Rep q1 B q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type v)
                                                       (GermKit.U.standard (Type v)) _ B _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q32 := (fun (q4 : ShelfModel.Sample → Type w) (q5 : Rep q1 C q4) =>
                                                       have q7 := (Transfer.Prog.models_push _ (fun ρ => Type w) (GermKit.U.standard (Type w)) _ C _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :);
                                                       have q31 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) → q4 (q9.run i)) (q11 : Rep q9.stage g q10) => have q12 := (@Transfer.tr_std q9.stage (Type (u + 1))
                                                       (Type u) :); have q30 := (fun (q13 : ShelfModel.Sample → Type u) (q14 : Rep q9.stage A q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
                                                       (Type u)) _ A _ q13 (@Transfer.Prog.models_empty q9.stage) q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ B _ (fun i => q2
                                                       (q9.run i)) q15 (Rep.reidx q3 q9) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q16 :); have q29 := (fun (q18 : Reidx q9.stage)
                                                       (q19 : (i : ShelfModel.Sample) → q13 (q18.run i) → q2 (q9.run (q18.run i))) (q20 : Rep q18.stage f q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
                                                       (Type u)) _ A _ (fun i => q13 (q18.run i)) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx q14 q18) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard
                                                       (Type v)) _ B _ (fun i => q2 (q9.run (q18.run i))) q21 (Rep.reidx (Rep.reidx q3 q9) q18) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type w) (GermKit.U.standard
                                                       (Type w)) _ C _ (fun i => q4 (q9.run (q18.run i))) q22 (Rep.reidx (Rep.reidx q5 q9) q18) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr B C) _ g _ (fun i =>
                                                       q10 (q18.run i)) q23 (Rep.reidx q11 q18) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr A B) _ f _ q19 q24 q20 :);
                                                       have q26 := (Transfer.Prog.models_push _ (fun ρ => Type w) (GermKit.U.standard (Type w)) _ C _ (fun i => q4 (q9.run (q18.run i))) q21 (Rep.reidx (Rep.reidx q5 q9) q18) :);
                                                       have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q26 :); have q28 := (@Transfer.Prog.fits q18.stage
                                                       ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × Type w) × (ρ.1.2 → ρ.2)) × (ρ.1.1.1.2 → ρ.1.1.2)) (fun ρ => ρ.1.1.1.1.2 → ρ.1.1.2) (fun ρ => ρ.1.2 ∘ ρ.2) (Transfer.Prog.push
                                                       ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × Type w) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr A B) (Transfer.Prog.push
                                                       ((_ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × Type w) (fun ρ => ρ.1.2 → ρ.2) (Arr B C) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => Type w)
                                                       (GermKit.U.standard (Type w)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type v) (GermKit.U.standard (Type v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u)
                                                       (GermKit.U.standard (Type u)) Transfer.Prog.empty A) B) C) g) f) (Arr A C) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q13 (q18.run i)⟩, q2 (q9.run (q18.run i))⟩, q4 (q9.run (q18.run i))⟩, q10
                                                       (q18.run i)⟩, q19 i⟩) q25 q27 :); (Transfer.doneBase q18.stage _ q28 :) :); (Transfer.discharge _ _ (Arr A B) _ _ q17 q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ q12 q30 :) :);
                                                       (Transfer.discharge _ _ (Arr B C) _ _ q8 q31 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (w + 1)) (Type w)) q32 :) :);
                                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (v + 1)) (Type v)) q34 :)
                                                     exact Transfer.doneClose _ _ q36))

set_option maxHeartbeats 4000000 in
set_option autoImplicit true in
def iconst (A : Obj.{u_1}) (y : B) : A ⟶ᵢ B := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type v) × (delta% ρ.2)) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% ρ.1).2)) (fun ρ x => (delta% ρ.2))
  (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u_1) × Type v) (fun ρ => (delta% ρ.2)) B (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type v) (GermKit.U.standard (Type v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1)
  (GermKit.U.standard (Type u_1)) Transfer.Prog.empty A) B) y) (Arr A B) (by
                                                   (set_option backward.isDefEq.respectTransparency false in
                                                    have q19 := fun (q1 : ShelfModel.Stage) => have q17 := (fun (q2 : ShelfModel.Sample → Type v) (q3 : Rep q1 B q2) => have q16 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → q2
                                                      (q4.run i)) (q6 : Rep q4.stage y q5) => have q7 := (@Transfer.tr_std q4.stage (Type (u_1 + 1)) (Type u_1) :); have q15 := (fun (q8 : ShelfModel.Sample → Type u_1)
                                                      (q9 : Rep q4.stage A q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ A _ q8 (@Transfer.Prog.models_empty q4.stage) q9 :);
                                                      have q11 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ B _ (fun i => q2 (q4.run i)) q10 (Rep.reidx q3 q4) :); have q12 := (Transfer.Prog.models_push _
                                                      (fun ρ => ρ.2) B _ y _ q5 q11 q6 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q14 := (@Transfer.Prog.fits q4.stage
                                                      ((ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type v) × ρ.2) (fun ρ => ρ.1.1.2 → ρ.1.2) (fun ρ x => ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u_1) × Type v) (fun ρ => ρ.2) B
                                                      (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type v) (GermKit.U.standard (Type v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard
                                                      (Type u_1)) Transfer.Prog.empty A) B) y) (Arr A B) (fun i => ⟨⟨⟨PUnit.unit, q8 i⟩, q2 (q4.run i)⟩, q5 i⟩) q12 q13 :); (Transfer.doneBase q4.stage _ q14 :) :);
                                                      (Transfer.dischargeFixed _ _ _ _ _ q7 q15 :) :); (Transfer.discharge _ _ _ _ _ q3 q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (v + 1)) (Type v)) q17 :)
                                                    exact Transfer.doneClose _ _ q19))

@[simp] theorem iid_apply (x : A) : iid A x = x := by (suffices q0 : ∀ {A : Type u} (x : A), id x = x from (by
                                                          set_option backward.isDefEq.respectTransparency false in
                                                          let q4 := GermKit.U.standard (Type u)
                                                          have q34 := fun (q8 : ShelfModel.Stage) => have q32 := (fun (q9 : ShelfModel.Sample → Type u) (q10 : Rep q8 A q9) => have q13 := (Transfer.Prog.models_push _ (fun ρ =>
                                                            Type u) q4 _ A _ q9 (@Transfer.Prog.models_empty q8) q10 :); have q30 := (fun (q11 : ShelfModel.Sample → Type u) (q12 : Rep q8 A q11) => have q14 := (Transfer.Prog.models_push _
                                                            (fun ρ => Type u) q4 _ A _ q11 q13 q12 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q14 :); have q29 := (fun (q16 : Reidx q8)
                                                            (q17 : (i : ShelfModel.Sample) → q9 (q16.run i) → q11 (q16.run i)) (q18 : Rep q16.stage (iid A) q17) => have q27 := (fun (q19 : Reidx q16.stage) (q20 : (i : ShelfModel.Sample) → q9
                                                            (q16.run (q19.run i))) (q21 : Rep q19.stage x q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ A _ (fun i => q9 (q16.run (q19.run i)))
                                                            (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx q10 q16) q19) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ A _ (fun i => q11 (q16.run
                                                            (q19.run i))) q22 (Rep.reidx (Rep.reidx q12 q16) q19) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr A A) _ (iid A) _ (fun i => q17 (q19.run i)) q23
                                                            (Rep.reidx q18 q19) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ x _ q20 q24 q21 :); have q26 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.2) (fun ρ =>
                                                            ρ.1.2 ρ.2) _ A _ q25 (Rep.reidx (Rep.reidx q12 q16) q19) :); (Transfer.doneBase q19.stage _ q26 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q10 q16) q27 :) :);
                                                            (Transfer.discharge _ _ (Arr A A) _ _ q15 q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 (Type (u + 1)) (Type u)) q30 :) :);
                                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 (Type (u + 1)) (Type u)) q32 :)
                                                          have q44 := fun (q35 : ShelfModel.Stage) => have q42 := (fun (q36 : ShelfModel.Sample → Type u) (q37 : Rep q35 A q36) => have q38 := (Transfer.Prog.models_push _ (fun ρ =>
                                                            Type u) q4 _ A _ q36 (@Transfer.Prog.models_empty q35) q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ A _ q36 q38 q37 :);
                                                            have q40 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q39 :); have q41 := (@Transfer.Prog.fits q35 ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2 → ρ.2) (fun ρ => id)
                                                            (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) q4 Transfer.Prog.empty A) (Arr A A) (fun i => ⟨PUnit.unit, q36 i⟩) q38 q40 :); (Transfer.doneBase q35 _ q41 :) :);
                                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q35 (Type (u + 1)) (Type u)) q42 :)
                                                          have q58 := fun (q1 : ShelfModel.Stage) => have q56 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 A q2) => have q55 := (fun (q5 : Reidx q1)
                                                            (q6 : (i : ShelfModel.Sample) → q2 (q5.run i)) (q7 : Rep q5.stage x q6) => have q45 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ A _ (fun i => q2 (q5.run i))
                                                            (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q44) _ q45 :);
                                                            have q47 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ A _ (fun i => q2 (q5.run i)) q45 (Rep.reidx q3 q5) :); have q48 := (@Transfer.Prog.models_push q5.stage
                                                            ((_ : (_ : PUnit.{1}) × Type u) × Type u) (fun ρ => ρ.1.2 → ρ.2) (Arr A A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type u) q4
                                                            (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) q4 Transfer.Prog.empty A) A) (iid A) (fun i => ⟨⟨PUnit.unit, q2 (q5.run i)⟩, q2 (q5.run i)⟩) (fun i => id) q47 q46 :);
                                                            have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ x _ q6 q48 q7 :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q34) _ q49 :);
                                                            have q51 := (Transfer.tr_eq _ _ (ieval (iid A) x) _ _ _ q50 q7 :); have q53 := (fun (q52 : ShelfModel.Sample) => @q0 (q2 (q5.run q52)) (q6 q52) :); (Transfer.doneBase q5.stage _
                                                            (Transfer.finish _ _ q51 q53) :) :); (Transfer.discharge _ _ _ _ _ q3 q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q56 :)
                                                          exact Transfer.doneClose _ _ q58); clear A iid_apply x; intro A x); rfl

@[simp] theorem icomp_apply (g : B ⟶ᵢ C) (f : A ⟶ᵢ B) (x : A) :
    icomp g f x = g (f x) := by (suffices q0 : ∀ {C : Type w} {A : Type u} {B : Type v} (g : B → C) (f : A → B) (x : A), (g ∘ f) x = g (f x) from (by
                                    set_option backward.isDefEq.respectTransparency false in
                                    let q4 := GermKit.U.standard (Type w)
                                    let q7 := GermKit.U.standard (Type u)
                                    let q10 := GermKit.U.standard (Type v)
                                    let q17 := Arr B C
                                    let q24 := Arr A B
                                    have q54 := fun (q28 : ShelfModel.Stage) => have q52 := (fun (q29 : ShelfModel.Sample → Type u) (q30 : Rep q28 A q29) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Type u) q7 _ A _ q29
                                      (@Transfer.Prog.models_empty q28) q30 :); have q50 := (fun (q31 : ShelfModel.Sample → Type w) (q32 : Rep q28 C q31) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Type w) q4 _ C _ q31 q33 q32 :);
                                      have q35 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q34 :); have q49 := (fun (q36 : Reidx q28) (q37 : (i : ShelfModel.Sample) → q29 (q36.run i) → q31 (q36.run i)) (q38 : Rep q36.stage
                                      (icomp g f) q37) => have q47 := (fun (q39 : Reidx q36.stage) (q40 : (i : ShelfModel.Sample) → q29 (q36.run (q39.run i))) (q41 : Rep q39.stage x q40) => have q42 := (Transfer.Prog.models_push _ (fun ρ =>
                                      Type u) q7 _ A _ (fun i => q29 (q36.run (q39.run i))) (@Transfer.Prog.models_empty q39.stage) (Rep.reidx (Rep.reidx q30 q36) q39) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type w) q4 _ C _
                                      (fun i => q31 (q36.run (q39.run i))) q42 (Rep.reidx (Rep.reidx q32 q36) q39) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr A C) _ (icomp g f) _ (fun i => q37 (q39.run i)) q43
                                      (Rep.reidx q38 q39) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ x _ q40 q44 q41 :); have q46 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) _ C _ q45 (Rep.reidx
                                      (Rep.reidx q32 q36) q39) :); (Transfer.doneBase q39.stage _ q46 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q30 q36) q47 :) :); (Transfer.discharge _ _ (Arr A C) _ _ q35 q49 :) :);
                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28 (Type (w + 1)) (Type w)) q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28 (Type (u + 1)) (Type u)) q52 :)
                                    have q92 := fun (q57 : ShelfModel.Stage) => have q90 := (fun (q58 : ShelfModel.Sample → Type v) (q59 : Rep q57 B q58) => have q62 := (Transfer.Prog.models_push _ (fun ρ => Type v) q10 _ B _ q58
                                      (@Transfer.Prog.models_empty q57) q59 :); have q88 := (fun (q60 : ShelfModel.Sample → Type w) (q61 : Rep q57 C q60) => have q63 := (Transfer.Prog.models_push _ (fun ρ => Type w) q4 _ C _ q60 q62 q61 :);
                                      have q64 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q63 :); have q87 := (fun (q65 : Reidx q57) (q66 : (i : ShelfModel.Sample) → q58 (q65.run i) → q60 (q65.run i))
                                      (q67 : Rep q65.stage g q66) => have q68 := (@Transfer.tr_std q65.stage (Type (u + 1)) (Type u) :); have q86 := (fun (q69 : ShelfModel.Sample → Type u) (q70 : Rep q65.stage A q69) =>
                                      have q71 := (Transfer.Prog.models_push _ (fun ρ => Type u) q7 _ A _ q69 (@Transfer.Prog.models_empty q65.stage) q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Type v) q10 _ B _ (fun i => q58
                                      (q65.run i)) q71 (Rep.reidx q59 q65) :); have q73 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q72 :); have q85 := (fun (q74 : Reidx q65.stage) (q75 : (i : ShelfModel.Sample) → q69
                                      (q74.run i) → q58 (q65.run (q74.run i))) (q76 : Rep q74.stage f q75) => have q77 := (Transfer.Prog.models_push _ (fun ρ => Type u) q7 _ A _ (fun i => q69 (q74.run i))
                                      (@Transfer.Prog.models_empty q74.stage) (Rep.reidx q70 q74) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Type v) q10 _ B _ (fun i => q58 (q65.run (q74.run i))) q77 (Rep.reidx
                                      (Rep.reidx q59 q65) q74) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Type w) q4 _ C _ (fun i => q60 (q65.run (q74.run i))) q78 (Rep.reidx (Rep.reidx q61 q65) q74) :);
                                      have q80 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q17 _ g _ (fun i => q66 (q74.run i)) q79 (Rep.reidx q67 q74) :); have q81 := (Transfer.Prog.models_push _ (fun ρ =>
                                      ρ.1.1.1.2 → ρ.1.1.2) q24 _ f _ q75 q80 q76 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Type w) q4 _ C _ (fun i => q60 (q65.run (q74.run i))) q77 (Rep.reidx (Rep.reidx q61 q65) q74) :);
                                      have q83 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q82 :); have q84 := (@Transfer.Prog.fits q74.stage
                                      ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × Type w) × (ρ.1.2 → ρ.2)) × (ρ.1.1.1.2 → ρ.1.1.2)) (fun ρ => ρ.1.1.1.1.2 → ρ.1.1.2) (fun ρ => ρ.1.2 ∘ ρ.2) (Transfer.Prog.push
                                      ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × Type w) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) q24 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × Type w) (fun ρ =>
                                      ρ.1.2 → ρ.2) q17 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => Type w) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type v) q10
                                      (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) q7 Transfer.Prog.empty A) B) C) g) f) (Arr A C) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q69 (q74.run i)⟩, q58 (q65.run (q74.run i))⟩, q60 (q65.run (q74.run i))⟩, q66
                                      (q74.run i)⟩, q75 i⟩) q81 q83 :); (Transfer.doneBase q74.stage _ q84 :) :); (Transfer.discharge _ _ q24 _ _ q73 q85 :) :); (Transfer.dischargeFixed _ _ _ _ _ q68 q86 :) :);
                                      (Transfer.discharge _ _ q17 _ _ q64 q87 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q57 (Type (w + 1)) (Type w)) q88 :) :);
                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q57 (Type (v + 1)) (Type v)) q90 :)
                                    have q127 := fun (q101 : ShelfModel.Stage) => have q125 := (fun (q102 : ShelfModel.Sample → Type v) (q103 : Rep q101 B q102) => have q106 := (Transfer.Prog.models_push _ (fun ρ => Type v) q10 _ B _ q102
                                      (@Transfer.Prog.models_empty q101) q103 :); have q123 := (fun (q104 : ShelfModel.Sample → Type w) (q105 : Rep q101 C q104) => have q107 := (Transfer.Prog.models_push _ (fun ρ =>
                                      Type w) q4 _ C _ q104 q106 q105 :); have q108 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q107 :); have q122 := (fun (q109 : Reidx q101) (q110 : (i : ShelfModel.Sample) → q102
                                      (q109.run i) → q104 (q109.run i)) (q111 : Rep q109.stage g q110) => have q120 := (fun (q112 : Reidx q109.stage) (q113 : (i : ShelfModel.Sample) → q102 (q109.run (q112.run i))) (q114 : Rep q112.stage
                                      (ieval f x) q113) => have q115 := (Transfer.Prog.models_push _ (fun ρ => Type v) q10 _ B _ (fun i => q102 (q109.run (q112.run i))) (@Transfer.Prog.models_empty q112.stage) (Rep.reidx
                                      (Rep.reidx q103 q109) q112) :); have q116 := (Transfer.Prog.models_push _ (fun ρ => Type w) q4 _ C _ (fun i => q104 (q109.run (q112.run i))) q115 (Rep.reidx (Rep.reidx q105 q109) q112) :);
                                      have q117 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q17 _ g _ (fun i => q110 (q112.run i)) q116 (Rep.reidx q111 q112) :); have q118 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) B _
                                      (ieval f x) _ q113 q117 q114 :); have q119 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) _ C _ q118 (Rep.reidx (Rep.reidx q105 q109) q112) :);
                                      (Transfer.doneBase q112.stage _ q119 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q103 q109) q120 :) :); (Transfer.discharge _ _ q17 _ _ q108 q122 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                      (@Transfer.tr_std q101 (Type (w + 1)) (Type w)) q123 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q101 (Type (v + 1)) (Type v)) q125 :)
                                    have q154 := fun (q128 : ShelfModel.Stage) => have q152 := (fun (q129 : ShelfModel.Sample → Type u) (q130 : Rep q128 A q129) => have q133 := (Transfer.Prog.models_push _ (fun ρ => Type u) q7 _ A _ q129
                                      (@Transfer.Prog.models_empty q128) q130 :); have q150 := (fun (q131 : ShelfModel.Sample → Type v) (q132 : Rep q128 B q131) => have q134 := (Transfer.Prog.models_push _ (fun ρ =>
                                      Type v) q10 _ B _ q131 q133 q132 :); have q135 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q134 :); have q149 := (fun (q136 : Reidx q128) (q137 : (i : ShelfModel.Sample) → q129
                                      (q136.run i) → q131 (q136.run i)) (q138 : Rep q136.stage f q137) => have q147 := (fun (q139 : Reidx q136.stage) (q140 : (i : ShelfModel.Sample) → q129 (q136.run (q139.run i)))
                                      (q141 : Rep q139.stage x q140) => have q142 := (Transfer.Prog.models_push _ (fun ρ => Type u) q7 _ A _ (fun i => q129 (q136.run (q139.run i))) (@Transfer.Prog.models_empty q139.stage) (Rep.reidx
                                      (Rep.reidx q130 q136) q139) :); have q143 := (Transfer.Prog.models_push _ (fun ρ => Type v) q10 _ B _ (fun i => q131 (q136.run (q139.run i))) q142 (Rep.reidx (Rep.reidx q132 q136) q139) :);
                                      have q144 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q24 _ f _ (fun i => q137 (q139.run i)) q143 (Rep.reidx q138 q139) :); have q145 := (Transfer.Prog.models_push _ (fun ρ =>
                                      ρ.1.1.2) A _ x _ q140 q144 q141 :); have q146 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) _ B _ q145 (Rep.reidx (Rep.reidx q132 q136) q139) :);
                                      (Transfer.doneBase q139.stage _ q146 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q130 q136) q147 :) :); (Transfer.discharge _ _ q24 _ _ q135 q149 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                      (@Transfer.tr_std q128 (Type (v + 1)) (Type v)) q150 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q128 (Type (u + 1)) (Type u)) q152 :)
                                    have q179 := fun (q1 : ShelfModel.Stage) => have q177 := (fun (q2 : ShelfModel.Sample → Type w) (q3 : Rep q1 C q2) => have q175 := (fun (q5 : ShelfModel.Sample → Type u) (q6 : Rep q1 A q5) =>
                                      have q173 := (fun (q8 : ShelfModel.Sample → Type v) (q9 : Rep q1 B q8) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type v) q10 _ B _ q8 (@Transfer.Prog.models_empty q1) q9 :);
                                      have q12 := (Transfer.Prog.models_push _ (fun ρ => Type w) q4 _ C _ q2 q11 q3 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q12 :); have q172 := (fun (q14 : Reidx q1)
                                      (q15 : (i : ShelfModel.Sample) → q8 (q14.run i) → q2 (q14.run i)) (q16 : Rep q14.stage g q15) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type u) q7 _ A _ (fun i => q5 (q14.run i))
                                      (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q6 q14) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type v) q10 _ B _ (fun i => q8 (q14.run i)) q18 (Rep.reidx q9 q14) :);
                                      have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :); have q171 := (fun (q21 : Reidx q14.stage) (q22 : (i : ShelfModel.Sample) → q5 (q14.run (q21.run i)) → q8 (q14.run
                                      (q21.run i))) (q23 : Rep q21.stage f q22) => have q169 := (fun (q25 : Reidx q21.stage) (q26 : (i : ShelfModel.Sample) → q5 (q14.run (q21.run (q25.run i)))) (q27 : Rep q25.stage x q26) =>
                                      have q55 := (Transfer.Prog.models_push _ (fun ρ => Type u) q7 _ A _ (fun i => q5 (q14.run (q21.run (q25.run i)))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx
                                      (Rep.reidx q6 q14) q21) q25) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type w) q4 _ C _ (fun i => q2 (q14.run (q21.run (q25.run i)))) q55 (Rep.reidx (Rep.reidx
                                      (Rep.reidx q3 q14) q21) q25) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Type v) q10 _ B _ (fun i => q8 (q14.run (q21.run (q25.run i)))) q55 (Rep.reidx (Rep.reidx
                                      (Rep.reidx q9 q14) q21) q25) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Type w) q4 _ C _ (fun i => q2 (q14.run (q21.run (q25.run i)))) q93 (Rep.reidx (Rep.reidx
                                      (Rep.reidx q3 q14) q21) q25) :); have q95 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q17 _ g _ (fun i => q15 (q21.run (q25.run i))) q94 (@Rep.reidx _ q17 _ g _
                                      (@Rep.reidx _ q17 _ g q15 q16 q21) q25) :); have q96 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) q24 _ f _ (fun i => q22 (q25.run i)) q95 (@Rep.reidx _ q24 _ f q22 q23 q25) :);
                                      have q97 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q92) _ q96 :); have q98 := (@Transfer.Prog.models_push q25.stage ((_ : (_ : PUnit.{1}) × Type u) × Type w) (fun ρ => ρ.1.2 → ρ.2)
                                      (Arr A C) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type w) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) q7 Transfer.Prog.empty A) C) (icomp g f) (fun i => ⟨⟨PUnit.unit, q5 (q14.run
                                      (q21.run (q25.run i)))⟩, q2 (q14.run (q21.run (q25.run i)))⟩) (fun i => q15 (q21.run (q25.run i)) ∘ q22 (q25.run i)) q56 q97 :); have q99 := (Transfer.Prog.models_push _ (fun ρ =>
                                      ρ.1.1.2) A _ x _ q26 q98 q27 :); have q100 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q54) _ q99 :); have q155 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q24 _ f _
                                      (fun i => q22 (q25.run i)) q93 (@Rep.reidx _ q24 _ f q22 q23 q25) :); have q156 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ x _ q26 q155 q27 :); have q157 := (Transfer.Prog.rep_read _ _ _ _ _
                                      (Transfer.doneClose _ _ q154) _ q156 :); have q158 := (Transfer.Prog.models_push _ (fun ρ => Type v) q10 _ B _ (fun i => q8 (q14.run (q21.run (q25.run i)))) (@Transfer.Prog.models_empty q25.stage)
                                      (Rep.reidx (Rep.reidx (Rep.reidx q9 q14) q21) q25) :); have q159 := (Transfer.Prog.models_push _ (fun ρ => Type w) q4 _ C _ (fun i => q2 (q14.run (q21.run (q25.run i)))) q158 (Rep.reidx (Rep.reidx
                                      (Rep.reidx q3 q14) q21) q25) :); have q160 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q17 _ g _ (fun i => q15 (q21.run (q25.run i))) q159 (Rep.reidx (Rep.reidx q16 q21) q25) :);
                                      have q161 := (@Transfer.Prog.models_push q25.stage ((ρ : (_ : (_ : PUnit.{1}) × Type v) × Type w) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) B (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type v) × Type w)
                                      (fun ρ => ρ.1.2 → ρ.2) q17 (Transfer.Prog.push ((_ : PUnit.{1}) × Type v) (fun ρ => Type w) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type v) q10 Transfer.Prog.empty B) C) g) (ieval f x) (fun i =>
                                      ⟨⟨⟨PUnit.unit, q8 (q14.run (q21.run (q25.run i)))⟩, q2 (q14.run (q21.run (q25.run i)))⟩, q15 (q21.run (q25.run i))⟩) (fun i => q22 (q25.run i) (q26 i)) q160 q157 :);
                                      have q162 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q127) _ q161 :); have q163 := (Transfer.tr_eq _ _ (ieval (icomp g f) x) (ieval g (ieval f x)) _ _ q100 q162 :);
                                      have q167 : (∀ (q164 : ShelfModel.Sample), (q15 (q21.run (q25.run q164)) ∘ q22 (q25.run q164)) (q26 q164) = q15 (q21.run (q25.run q164)) (q22 (q25.run q164) (q26 q164))) := (fun
                                      (q164 : ShelfModel.Sample) => let q165 := (q14.run (q21.run (q25.run q164)) :); (@q0 (q2 q165) (q5 q165) (q8 q165) (q15 (q21.run (q25.run q164))) (q22 (q25.run q164)) (q26 q164) :) :);
                                      (Transfer.doneBase q25.stage _ (Transfer.finish _ _ q163 q167) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q6 q14) q21) q169 :) :); (Transfer.discharge _ _ q24 _ _ q20 q171 :) :);
                                      (Transfer.discharge _ _ q17 _ _ q13 q172 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (v + 1)) (Type v)) q173 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type
                                      (u + 1)) (Type u)) q175 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (w + 1)) (Type w)) q177 :)
                                    exact Transfer.doneClose _ _ q179); clear A B C icomp_apply g f x; intro C A B g f x); rfl

@[simp] theorem iconst_apply (y : B) (x : A) : iconst A y x = y := by (suffices q0 : ∀ {B : Type v} {A : Type u} (y : B) (x : A), (fun x => y) x = y from (by
                                                                          set_option backward.isDefEq.respectTransparency false in
                                                                          have q38 := fun (q12 : ShelfModel.Stage) => have q36 := (fun (q13 : ShelfModel.Sample → Type u) (q14 : Rep q12 A q13) => have q17 := (Transfer.Prog.models_push _
                                                                            (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ q13 (@Transfer.Prog.models_empty q12) q14 :); have q34 := (fun (q15 : ShelfModel.Sample → Type v)
                                                                            (q16 : Rep q12 B q15) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ B _ q15 q17 q16 :);
                                                                            have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q18 :); have q33 := (fun (q20 : Reidx q12) (q21 : (i : ShelfModel.Sample) → q13
                                                                            (q20.run i) → q15 (q20.run i)) (q22 : Rep q20.stage (iconst A y) q21) => have q31 := (fun (q23 : Reidx q20.stage) (q24 : (i : ShelfModel.Sample) → q13 (q20.run
                                                                            (q23.run i))) (q25 : Rep q23.stage x q24) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q13 (q20.run
                                                                            (q23.run i))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx q14 q20) q23) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type v)
                                                                            (GermKit.U.standard (Type v)) _ B _ (fun i => q15 (q20.run (q23.run i))) q26 (Rep.reidx (Rep.reidx q16 q20) q23) :); have q28 := (Transfer.Prog.models_push _
                                                                            (fun ρ => ρ.1.2 → ρ.2) (Arr A B) _ (iconst A y) _ (fun i => q21 (q23.run i)) q27 (Rep.reidx q22 q23) :); have q29 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                            ρ.1.1.2) A _ x _ q24 q28 q25 :); have q30 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) _ B _ q29 (Rep.reidx (Rep.reidx q16 q20) q23) :);
                                                                            (Transfer.doneBase q23.stage _ q30 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q14 q20) q31 :) :); (Transfer.discharge _ _ (Arr A B) _ _ q19 q33 :) :);
                                                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 (Type (v + 1)) (Type v)) q34 :) :);
                                                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 (Type (u + 1)) (Type u)) q36 :)
                                                                          let q52 := Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type v) (GermKit.U.standard (Type v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u)
                                                                            (GermKit.U.standard (Type u)) Transfer.Prog.empty A) B
                                                                          have q58 := fun (q39 : ShelfModel.Stage) => have q56 := (fun (q40 : ShelfModel.Sample → Type v) (q41 : Rep q39 B q40) => have q55 := (fun (q42 : Reidx q39)
                                                                            (q43 : (i : ShelfModel.Sample) → q40 (q42.run i)) (q44 : Rep q42.stage y q43) => have q45 := (@Transfer.tr_std q42.stage (Type (u + 1)) (Type u) :);
                                                                            have q54 := (fun (q46 : ShelfModel.Sample → Type u) (q47 : Rep q42.stage A q46) => have q48 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
                                                                            (Type u)) _ A _ q46 (@Transfer.Prog.models_empty q42.stage) q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ B _
                                                                            (fun i => q40 (q42.run i)) q48 (Rep.reidx q41 q42) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) B _ y _ q43 q49 q44 :);
                                                                            have q51 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q49 :); have q53 := (@Transfer.Prog.fits q42.stage
                                                                            ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × ρ.2) (fun ρ => ρ.1.1.2 → ρ.1.2) (fun ρ x => ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type v)
                                                                            (fun ρ => ρ.2) B q52 y) (Arr A B) (fun i => ⟨⟨⟨PUnit.unit, q46 i⟩, q40 (q42.run i)⟩, q43 i⟩) q50 q51 :); (Transfer.doneBase q42.stage _ q53 :) :);
                                                                            (Transfer.dischargeFixed _ _ _ _ _ q45 q54 :) :); (Transfer.discharge _ _ _ _ _ q41 q55 :) :);
                                                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q39 (Type (v + 1)) (Type v)) q56 :)
                                                                          have q78 := fun (q1 : ShelfModel.Stage) => have q76 := (fun (q2 : ShelfModel.Sample → Type v) (q3 : Rep q1 B q2) => have q74 := (fun (q4 : ShelfModel.Sample → Type u)
                                                                            (q5 : Rep q1 A q4) => have q73 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → q2 (q6.run i)) (q8 : Rep q6.stage y q7) => have q71 := (fun
                                                                            (q9 : Reidx q6.stage) (q10 : (i : ShelfModel.Sample) → q4 (q6.run (q9.run i))) (q11 : Rep q9.stage x q10) => have q59 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                            Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q4 (q6.run (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q5 q6) q9) :);
                                                                            have q60 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ B _ (fun i => q2 (q6.run (q9.run i))) q59 (Rep.reidx
                                                                            (Rep.reidx q3 q6) q9) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) B _ y _ (fun i => q7 (q9.run i)) q60 (Rep.reidx q8 q9) :);
                                                                            have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q58) _ q61 :); have q63 := (@Transfer.Prog.models_push q9.stage
                                                                            ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => ρ.1.2 → ρ.2) (Arr A B) q52 (iconst A y) (fun i => ⟨⟨PUnit.unit, q4 (q6.run (q9.run i))⟩, q2 (q6.run
                                                                            (q9.run i))⟩) (fun i x => q7 (q9.run i)) q60 q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ x _ q10 q63 q11 :);
                                                                            have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q38) _ q64 :); have q66 := (Transfer.tr_eq _ _ (ieval (iconst A y) x) _ _ _ q65
                                                                            (Rep.reidx q8 q9) :); have q69 := (fun (q67 : ShelfModel.Sample) => @q0 (q2 (q6.run (q9.run q67))) (q4 (q6.run (q9.run q67))) (q7 (q9.run q67)) (q10 q67) :);
                                                                            (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q66 q69) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q5 q6) q71 :) :);
                                                                            (Transfer.discharge _ _ _ _ _ q3 q73 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q74 :) :);
                                                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (v + 1)) (Type v)) q76 :)
                                                                          exact Transfer.doneClose _ _ q78); clear A B iconst_apply y x; intro B A y x); rfl

end


def ProdObj (A : Obj.{u}) (B : Obj.{v}) : Obj := Transfer.Prog.readType ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => (delta% (delta% ρ.1).2) × (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type v)
  (GermKit.U.standard (Type v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty A) B)
scoped infixr:35 " ×ᵢ " => ProdObj

section
variable {A : Obj.{u}} {B : Obj.{v}}

def ipair (x : A) (y : B) : A ×ᵢ B := Transfer.Prog.read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × (delta% (delta% ρ.1).2)) × (delta% (delta% ρ.1).2)) (fun ρ =>
  (delta% (delta% (delta% (delta% ρ.1).1).1).2) × (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => ((delta% (delta% ρ.1).2), (delta% ρ.2))) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × (delta% (delta% ρ.1).2)) (fun ρ =>
  (delta% (delta% ρ.1).2)) B (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => (delta% (delta% ρ.1).2)) A (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type v) (GermKit.U.standard (Type v))
  (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty A) B) x) y) (ProdObj A B) (by
                                          (set_option backward.isDefEq.respectTransparency false in
                                           have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 A q2) => have q21 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → q2 (q4.run i))
                                             (q6 : Rep q4.stage x q5) => have q7 := (@Transfer.tr_std q4.stage (Type (v + 1)) (Type v) :); have q20 := (fun (q8 : ShelfModel.Sample → Type v) (q9 : Rep q4.stage B q8) => have q19 := (fun
                                             (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → q8 (q10.run i)) (q12 : Rep q10.stage y q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
                                             (Type u)) _ A _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type v)
                                             (GermKit.U.standard (Type v)) _ B _ (fun i => q8 (q10.run i)) q13 (Rep.reidx q9 q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) A _ x _ (fun i => q5 (q10.run i)) q14
                                             (Rep.reidx q6 q10) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) B _ y _ q11 q15 q12 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q14 :);
                                             have q18 := (@Transfer.Prog.fits q10.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.push
                                             ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × ρ.1.2) (fun ρ => ρ.1.2) B (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => ρ.1.2) A (Transfer.Prog.push
                                             ((_ : PUnit.{1}) × Type u) (fun ρ => Type v) (GermKit.U.standard (Type v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty A) B) x) y)
                                             (ProdObj A B) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run i))⟩, q8 (q10.run i)⟩, q5 (q10.run i)⟩, q11 i⟩) q16 q17 :); (Transfer.doneBase q10.stage _ q18 :) :);
                                             (Transfer.discharge _ _ _ _ _ q9 q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ q7 q20 :) :); (Transfer.discharge _ _ _ _ _ q3 q21 :) :);
                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q22 :)
                                           exact Transfer.doneClose _ _ q24))
def ifst (z : A ×ᵢ B) : A := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × (delta% (delta% ρ.1).2) × (delta% ρ.2)) (fun ρ => (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => (delta% (delta% ρ.2).1)) (Transfer.Prog.push
  ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => (delta% (delta% ρ.1).2) × (delta% ρ.2)) (ProdObj A B) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type v) (GermKit.U.standard (Type v))
  (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty A) B) z) A (by
                                 (set_option backward.isDefEq.respectTransparency false in
                                  have q21 := fun (q1 : ShelfModel.Stage) => have q19 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 A q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
                                    (Type u)) _ A _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q17 := (fun (q4 : ShelfModel.Sample → Type v) (q5 : Rep q1 B q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type v)
                                    (GermKit.U.standard (Type v)) _ B _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q7 :); have q16 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2
                                    (q9.run i) × q4 (q9.run i)) (q11 : Rep q9.stage z q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q2 (q9.run i))
                                    (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ B _ (fun i => q4 (q9.run i)) q12
                                    (Rep.reidx q5 q9) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 × ρ.2) (ProdObj A B) _ z _ q10 q13 q11 :); have q15 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) _ A _ q14
                                    (Rep.reidx q3 q9) :); (Transfer.doneBase q9.stage _ q15 :) :); (Transfer.discharge _ _ (ProdObj A B) _ _ q8 q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (v + 1))
                                    (Type v)) q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q19 :)
                                  exact Transfer.doneClose _ _ q21))
def isnd (z : A ×ᵢ B) : B := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × (delta% (delta% ρ.1).2) × (delta% ρ.2)) (fun ρ => (delta% (delta% ρ.1).2)) (fun ρ => (delta% (delta% ρ.2).2)) (Transfer.Prog.push
  ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => (delta% (delta% ρ.1).2) × (delta% ρ.2)) (ProdObj A B) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type v) (GermKit.U.standard (Type v))
  (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty A) B) z) B (by
                                 (set_option backward.isDefEq.respectTransparency false in
                                  have q21 := fun (q1 : ShelfModel.Stage) => have q19 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 A q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
                                    (Type u)) _ A _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q17 := (fun (q4 : ShelfModel.Sample → Type v) (q5 : Rep q1 B q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type v)
                                    (GermKit.U.standard (Type v)) _ B _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q7 :); have q16 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2
                                    (q9.run i) × q4 (q9.run i)) (q11 : Rep q9.stage z q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q2 (q9.run i))
                                    (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ B _ (fun i => q4 (q9.run i)) q12
                                    (Rep.reidx q5 q9) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 × ρ.2) (ProdObj A B) _ z _ q10 q13 q11 :); have q15 := (Transfer.Prog.fits _ (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) _ B _ q14
                                    (Rep.reidx q5 q9) :); (Transfer.doneBase q9.stage _ q15 :) :); (Transfer.discharge _ _ (ProdObj A B) _ _ q8 q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (v + 1))
                                    (Type v)) q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q19 :)
                                  exact Transfer.doneClose _ _ q21))

@[simp] theorem ifst_ipair (x : A) (y : B) : ifst (ipair x y) = x := by (suffices q0 : ∀ {A : Type u} {B : Type v} (x : A) (y : B), (x, y).1 = x from (by
                                                                            set_option backward.isDefEq.respectTransparency false in
                                                                            have q32 := fun (q12 : ShelfModel.Stage) => have q30 := (fun (q13 : ShelfModel.Sample → Type u) (q14 : Rep q12 A q13) => have q17 := (Transfer.Prog.models_push _
                                                                              (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ q13 (@Transfer.Prog.models_empty q12) q14 :); have q28 := (fun (q15 : ShelfModel.Sample → Type v)
                                                                              (q16 : Rep q12 B q15) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ B _ q15 q17 q16 :);
                                                                              have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q18 :); have q27 := (fun (q20 : Reidx q12) (q21 : (i : ShelfModel.Sample) → q13
                                                                              (q20.run i) × q15 (q20.run i)) (q22 : Rep q20.stage (ipair x y) q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
                                                                              (Type u)) _ A _ (fun i => q13 (q20.run i)) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx q14 q20) :); have q24 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                              Type v) (GermKit.U.standard (Type v)) _ B _ (fun i => q15 (q20.run i)) q23 (Rep.reidx q16 q20) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 × ρ.2)
                                                                              (ProdObj A B) _ (ipair x y) _ q21 q24 q22 :); have q26 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) _ A _ q25 (Rep.reidx q14 q20) :);
                                                                              (Transfer.doneBase q20.stage _ q26 :) :); (Transfer.discharge _ _ (ProdObj A B) _ _ q19 q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 (Type
                                                                              (v + 1)) (Type v)) q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 (Type (u + 1)) (Type u)) q30 :)
                                                                            let q52 := Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type v) (GermKit.U.standard (Type v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u)
                                                                              (GermKit.U.standard (Type u)) Transfer.Prog.empty A) B
                                                                            have q59 := fun (q35 : ShelfModel.Stage) => have q57 := (fun (q36 : ShelfModel.Sample → Type u) (q37 : Rep q35 A q36) => have q56 := (fun (q38 : Reidx q35)
                                                                              (q39 : (i : ShelfModel.Sample) → q36 (q38.run i)) (q40 : Rep q38.stage x q39) => have q41 := (@Transfer.tr_std q38.stage (Type (v + 1)) (Type v) :);
                                                                              have q55 := (fun (q42 : ShelfModel.Sample → Type v) (q43 : Rep q38.stage B q42) => have q54 := (fun (q44 : Reidx q38.stage) (q45 : (i : ShelfModel.Sample) → q42
                                                                              (q44.run i)) (q46 : Rep q44.stage y q45) => have q47 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q36 (q38.run
                                                                              (q44.run i))) (@Transfer.Prog.models_empty q44.stage) (Rep.reidx (Rep.reidx q37 q38) q44) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type v)
                                                                              (GermKit.U.standard (Type v)) _ B _ (fun i => q42 (q44.run i)) q47 (Rep.reidx q43 q44) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) A _ x _
                                                                              (fun i => q39 (q44.run i)) q48 (Rep.reidx q40 q44) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) B _ y _ q45 q49 q46 :);
                                                                              have q51 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q48 :); have q53 := (@Transfer.Prog.fits q44.stage
                                                                              ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.push
                                                                              ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × ρ.1.2) (fun ρ => ρ.1.2) B (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ =>
                                                                              ρ.1.2) A q52 x) y) (ProdObj A B) (fun i => ⟨⟨⟨⟨PUnit.unit, q36 (q38.run (q44.run i))⟩, q42 (q44.run i)⟩, q39 (q44.run i)⟩, q45 i⟩) q50 q51 :);
                                                                              (Transfer.doneBase q44.stage _ q53 :) :); (Transfer.discharge _ _ _ _ _ q43 q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ q41 q55 :) :);
                                                                              (Transfer.discharge _ _ _ _ _ q37 q56 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q35 (Type (u + 1)) (Type u)) q57 :)
                                                                            have q77 := fun (q1 : ShelfModel.Stage) => have q75 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 A q2) => have q73 := (fun
                                                                              (q4 : ShelfModel.Sample → Type v) (q5 : Rep q1 B q4) => have q72 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → q2 (q6.run i))
                                                                              (q8 : Rep q6.stage x q7) => have q70 := (fun (q9 : Reidx q6.stage) (q10 : (i : ShelfModel.Sample) → q4 (q6.run (q9.run i))) (q11 : Rep q9.stage y q10) =>
                                                                              have q33 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q2 (q6.run (q9.run i)))
                                                                              (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q3 q6) q9) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard
                                                                              (Type v)) _ B _ (fun i => q4 (q6.run (q9.run i))) q33 (Rep.reidx (Rep.reidx q5 q6) q9) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) A _ x _
                                                                              (fun i => q7 (q9.run i)) q34 (Rep.reidx q8 q9) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) B _ y _ q10 q60 q11 :);
                                                                              have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q59) _ q61 :); have q63 := (@Transfer.Prog.models_push q9.stage
                                                                              ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => ρ.1.2 × ρ.2) (ProdObj A B) q52 (ipair x y) (fun i => ⟨⟨PUnit.unit, q2 (q6.run (q9.run i))⟩, q4 (q6.run
                                                                              (q9.run i))⟩) (fun i => (q7 (q9.run i), q10 i)) q34 q62 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q32) _ q63 :);
                                                                              have q65 := (Transfer.tr_eq _ _ (ifst (ipair x y)) _ _ _ q64 (Rep.reidx q8 q9) :); have q68 := (fun (q66 : ShelfModel.Sample) => @q0 (q2 (q6.run (q9.run q66)))
                                                                              (q4 (q6.run (q9.run q66))) (q7 (q9.run q66)) (q10 q66) :); (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q65 q68) :) :); (Transfer.discharge _ _ _ _ _
                                                                              (Rep.reidx q5 q6) q70 :) :); (Transfer.discharge _ _ _ _ _ q3 q72 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (v + 1))
                                                                              (Type v)) q73 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q75 :)
                                                                            exact Transfer.doneClose _ _ q77); clear A B ifst_ipair x y; intro A B x y); rfl
@[simp] theorem isnd_ipair (x : A) (y : B) : isnd (ipair x y) = y := by (suffices q0 : ∀ {B : Type v} {A : Type u} (x : A) (y : B), (x, y).2 = y from (by
                                                                            set_option backward.isDefEq.respectTransparency false in
                                                                            have q32 := fun (q12 : ShelfModel.Stage) => have q30 := (fun (q13 : ShelfModel.Sample → Type u) (q14 : Rep q12 A q13) => have q17 := (Transfer.Prog.models_push _
                                                                              (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ q13 (@Transfer.Prog.models_empty q12) q14 :); have q28 := (fun (q15 : ShelfModel.Sample → Type v)
                                                                              (q16 : Rep q12 B q15) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ B _ q15 q17 q16 :);
                                                                              have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q18 :); have q27 := (fun (q20 : Reidx q12) (q21 : (i : ShelfModel.Sample) → q13
                                                                              (q20.run i) × q15 (q20.run i)) (q22 : Rep q20.stage (ipair x y) q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
                                                                              (Type u)) _ A _ (fun i => q13 (q20.run i)) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx q14 q20) :); have q24 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                              Type v) (GermKit.U.standard (Type v)) _ B _ (fun i => q15 (q20.run i)) q23 (Rep.reidx q16 q20) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 × ρ.2)
                                                                              (ProdObj A B) _ (ipair x y) _ q21 q24 q22 :); have q26 := (Transfer.Prog.fits _ (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) _ B _ q25 (Rep.reidx q16 q20) :);
                                                                              (Transfer.doneBase q20.stage _ q26 :) :); (Transfer.discharge _ _ (ProdObj A B) _ _ q19 q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 (Type
                                                                              (v + 1)) (Type v)) q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 (Type (u + 1)) (Type u)) q30 :)
                                                                            let q52 := Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type v) (GermKit.U.standard (Type v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u)
                                                                              (GermKit.U.standard (Type u)) Transfer.Prog.empty A) B
                                                                            have q59 := fun (q35 : ShelfModel.Stage) => have q57 := (fun (q36 : ShelfModel.Sample → Type u) (q37 : Rep q35 A q36) => have q56 := (fun (q38 : Reidx q35)
                                                                              (q39 : (i : ShelfModel.Sample) → q36 (q38.run i)) (q40 : Rep q38.stage x q39) => have q41 := (@Transfer.tr_std q38.stage (Type (v + 1)) (Type v) :);
                                                                              have q55 := (fun (q42 : ShelfModel.Sample → Type v) (q43 : Rep q38.stage B q42) => have q54 := (fun (q44 : Reidx q38.stage) (q45 : (i : ShelfModel.Sample) → q42
                                                                              (q44.run i)) (q46 : Rep q44.stage y q45) => have q47 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q36 (q38.run
                                                                              (q44.run i))) (@Transfer.Prog.models_empty q44.stage) (Rep.reidx (Rep.reidx q37 q38) q44) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type v)
                                                                              (GermKit.U.standard (Type v)) _ B _ (fun i => q42 (q44.run i)) q47 (Rep.reidx q43 q44) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) A _ x _
                                                                              (fun i => q39 (q44.run i)) q48 (Rep.reidx q40 q44) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) B _ y _ q45 q49 q46 :);
                                                                              have q51 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q48 :); have q53 := (@Transfer.Prog.fits q44.stage
                                                                              ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.push
                                                                              ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × ρ.1.2) (fun ρ => ρ.1.2) B (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ =>
                                                                              ρ.1.2) A q52 x) y) (ProdObj A B) (fun i => ⟨⟨⟨⟨PUnit.unit, q36 (q38.run (q44.run i))⟩, q42 (q44.run i)⟩, q39 (q44.run i)⟩, q45 i⟩) q50 q51 :);
                                                                              (Transfer.doneBase q44.stage _ q53 :) :); (Transfer.discharge _ _ _ _ _ q43 q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ q41 q55 :) :);
                                                                              (Transfer.discharge _ _ _ _ _ q37 q56 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q35 (Type (u + 1)) (Type u)) q57 :)
                                                                            have q77 := fun (q1 : ShelfModel.Stage) => have q75 := (fun (q2 : ShelfModel.Sample → Type v) (q3 : Rep q1 B q2) => have q73 := (fun
                                                                              (q4 : ShelfModel.Sample → Type u) (q5 : Rep q1 A q4) => have q72 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → q4 (q6.run i))
                                                                              (q8 : Rep q6.stage x q7) => have q70 := (fun (q9 : Reidx q6.stage) (q10 : (i : ShelfModel.Sample) → q2 (q6.run (q9.run i))) (q11 : Rep q9.stage y q10) =>
                                                                              have q33 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q4 (q6.run (q9.run i)))
                                                                              (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q5 q6) q9) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard
                                                                              (Type v)) _ B _ (fun i => q2 (q6.run (q9.run i))) q33 (Rep.reidx (Rep.reidx q3 q6) q9) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) A _ x _
                                                                              (fun i => q7 (q9.run i)) q34 (Rep.reidx q8 q9) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) B _ y _ q10 q60 q11 :);
                                                                              have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q59) _ q61 :); have q63 := (@Transfer.Prog.models_push q9.stage
                                                                              ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => ρ.1.2 × ρ.2) (ProdObj A B) q52 (ipair x y) (fun i => ⟨⟨PUnit.unit, q4 (q6.run (q9.run i))⟩, q2 (q6.run
                                                                              (q9.run i))⟩) (fun i => (q7 (q9.run i), q10 i)) q34 q62 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q32) _ q63 :);
                                                                              have q65 := (Transfer.tr_eq _ _ (isnd (ipair x y)) _ _ _ q64 q11 :); have q68 := (fun (q66 : ShelfModel.Sample) => @q0 (q2 (q6.run (q9.run q66))) (q4 (q6.run
                                                                              (q9.run q66))) (q7 (q9.run q66)) (q10 q66) :); (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q65 q68) :) :); (Transfer.discharge _ _ _ _ _
                                                                              (Rep.reidx q3 q6) q70 :) :); (Transfer.discharge _ _ _ _ _ q5 q72 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1))
                                                                              (Type u)) q73 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (v + 1)) (Type v)) q75 :)
                                                                            exact Transfer.doneClose _ _ q77); clear A B isnd_ipair x y; intro B A x y); rfl

@[simp] theorem ipair_eta (z : A ×ᵢ B) : ipair (ifst z) (isnd z) = z := by (suffices q0 : ∀ {A : Type u} {B : Type v} (z : A × B), (z.1, z.2) = z from (by
                                                                               set_option backward.isDefEq.respectTransparency false in
                                                                               let q4 := GermKit.U.standard (Type u)
                                                                               let q7 := GermKit.U.standard (Type v)
                                                                               let q14 := ProdObj A B
                                                                               let q32 := Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type v) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) q4 Transfer.Prog.empty A) B
                                                                               let q33 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => ρ.1.2) A q32 (ifst z)
                                                                               have q40 := fun (q15 : ShelfModel.Stage) => have q38 := (fun (q16 : ShelfModel.Sample → Type u) (q17 : Rep q15 A q16) => have q37 := (fun (q18 : Reidx q15)
                                                                                 (q19 : (i : ShelfModel.Sample) → q16 (q18.run i)) (q20 : Rep q18.stage (ifst z) q19) => have q21 := (@Transfer.tr_std q18.stage (Type (v + 1)) (Type v) :);
                                                                                 have q36 := (fun (q22 : ShelfModel.Sample → Type v) (q23 : Rep q18.stage B q22) => have q35 := (fun (q24 : Reidx q18.stage)
                                                                                 (q25 : (i : ShelfModel.Sample) → q22 (q24.run i)) (q26 : Rep q24.stage (isnd z) q25) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ A _
                                                                                 (fun i => q16 (q18.run (q24.run i))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx q17 q18) q24) :); have q28 := (Transfer.Prog.models_push _
                                                                                 (fun ρ => Type v) q7 _ B _ (fun i => q22 (q24.run i)) q27 (Rep.reidx q23 q24) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) A _ (ifst z) _
                                                                                 (fun i => q19 (q24.run i)) q28 (Rep.reidx q20 q24) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) B _ (isnd z) _ q25 q29 q26 :);
                                                                                 have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q28 :); have q34 := (@Transfer.Prog.fits q24.stage
                                                                                 ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.push
                                                                                 ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × ρ.1.2) (fun ρ => ρ.1.2) B q33 (isnd z)) q14 (fun i => ⟨⟨⟨⟨PUnit.unit, q16 (q18.run (q24.run i))⟩, q22
                                                                                 (q24.run i)⟩, q19 (q24.run i)⟩, q25 i⟩) q30 q31 :); (Transfer.doneBase q24.stage _ q34 :) :); (Transfer.discharge _ _ _ _ _ q23 q35 :) :);
                                                                                 (Transfer.dischargeFixed _ _ _ _ _ q21 q36 :) :); (Transfer.discharge _ _ _ _ _ q17 q37 :) :);
                                                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15 (Type (u + 1)) (Type u)) q38 :)
                                                                               have q61 := fun (q41 : ShelfModel.Stage) => have q59 := (fun (q42 : ShelfModel.Sample → Type u) (q43 : Rep q41 A q42) => have q46 := (Transfer.Prog.models_push _
                                                                                 (fun ρ => Type u) q4 _ A _ q42 (@Transfer.Prog.models_empty q41) q43 :); have q57 := (fun (q44 : ShelfModel.Sample → Type v) (q45 : Rep q41 B q44) =>
                                                                                 have q47 := (Transfer.Prog.models_push _ (fun ρ => Type v) q7 _ B _ q44 q46 q45 :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                                 ρ.1.2 × ρ.2) _ _ q47 :); have q56 := (fun (q49 : Reidx q41) (q50 : (i : ShelfModel.Sample) → q42 (q49.run i) × q44 (q49.run i)) (q51 : Rep q49.stage z q50) =>
                                                                                 have q52 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ A _ (fun i => q42 (q49.run i)) (@Transfer.Prog.models_empty q49.stage) (Rep.reidx q43 q49) :);
                                                                                 have q53 := (Transfer.Prog.models_push _ (fun ρ => Type v) q7 _ B _ (fun i => q44 (q49.run i)) q52 (Rep.reidx q45 q49) :);
                                                                                 have q54 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 × ρ.2) q14 _ z _ q50 q53 q51 :); have q55 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.2) (fun ρ =>
                                                                                 ρ.2.1) _ A _ q54 (Rep.reidx q43 q49) :); (Transfer.doneBase q49.stage _ q55 :) :); (Transfer.discharge _ _ q14 _ _ q48 q56 :) :);
                                                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q41 (Type (v + 1)) (Type v)) q57 :) :);
                                                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q41 (Type (u + 1)) (Type u)) q59 :)
                                                                               have q87 := fun (q67 : ShelfModel.Stage) => have q85 := (fun (q68 : ShelfModel.Sample → Type u) (q69 : Rep q67 A q68) => have q72 := (Transfer.Prog.models_push _
                                                                                 (fun ρ => Type u) q4 _ A _ q68 (@Transfer.Prog.models_empty q67) q69 :); have q83 := (fun (q70 : ShelfModel.Sample → Type v) (q71 : Rep q67 B q70) =>
                                                                                 have q73 := (Transfer.Prog.models_push _ (fun ρ => Type v) q7 _ B _ q70 q72 q71 :); have q74 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                                 ρ.1.2 × ρ.2) _ _ q73 :); have q82 := (fun (q75 : Reidx q67) (q76 : (i : ShelfModel.Sample) → q68 (q75.run i) × q70 (q75.run i)) (q77 : Rep q75.stage z q76) =>
                                                                                 have q78 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ A _ (fun i => q68 (q75.run i)) (@Transfer.Prog.models_empty q75.stage) (Rep.reidx q69 q75) :);
                                                                                 have q79 := (Transfer.Prog.models_push _ (fun ρ => Type v) q7 _ B _ (fun i => q70 (q75.run i)) q78 (Rep.reidx q71 q75) :);
                                                                                 have q80 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 × ρ.2) q14 _ z _ q76 q79 q77 :); have q81 := (Transfer.Prog.fits _ (fun ρ => ρ.1.2) (fun ρ =>
                                                                                 ρ.2.2) _ B _ q80 (Rep.reidx q71 q75) :); (Transfer.doneBase q75.stage _ q81 :) :); (Transfer.discharge _ _ q14 _ _ q74 q82 :) :);
                                                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q67 (Type (v + 1)) (Type v)) q83 :) :);
                                                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q67 (Type (u + 1)) (Type u)) q85 :)
                                                                               have q101 := fun (q1 : ShelfModel.Stage) => have q99 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 A q2) => have q8 := (Transfer.Prog.models_push _
                                                                                 (fun ρ => Type u) q4 _ A _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q97 := (fun (q5 : ShelfModel.Sample → Type v) (q6 : Rep q1 B q5) =>
                                                                                 have q9 := (Transfer.Prog.models_push _ (fun ρ => Type v) q7 _ B _ q5 q8 q6 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q9 :);
                                                                                 have q96 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → q2 (q11.run i) × q5 (q11.run i)) (q13 : Rep q11.stage z q12) =>
                                                                                 have q62 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ A _ (fun i => q2 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q3 q11) :);
                                                                                 have q63 := (Transfer.Prog.models_push _ (fun ρ => Type v) q7 _ B _ (fun i => q5 (q11.run i)) q62 (Rep.reidx q6 q11) :);
                                                                                 have q64 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 × ρ.2) q14 _ z _ q12 q63 q13 :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                 (Transfer.doneClose _ _ q61) _ q64 :); have q66 := (@Transfer.Prog.models_push q11.stage ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => ρ.1.2) A q32
                                                                                 (ifst z) (fun i => ⟨⟨PUnit.unit, q2 (q11.run i)⟩, q5 (q11.run i)⟩) (fun i => (q12 i).1) q63 q65 :); have q88 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                 (Transfer.doneClose _ _ q87) _ q64 :); have q89 := (@Transfer.Prog.models_push q11.stage ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × ρ.1.2) (fun ρ =>
                                                                                 ρ.1.2) B q33 (isnd z) (fun i => ⟨⟨⟨PUnit.unit, q2 (q11.run i)⟩, q5 (q11.run i)⟩, (q12 i).1⟩) (fun i => (q12 i).2) q66 q88 :);
                                                                                 have q90 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q40) _ q89 :); have q91 := (Transfer.tr_eq _ _ (ipair (ifst z)
                                                                                 (isnd z)) _ _ _ q90 q13 :); have q94 := (fun (q92 : ShelfModel.Sample) => @q0 (q2 (q11.run q92)) (q5 (q11.run q92)) (q12 q92) :);
                                                                                 (Transfer.doneBase q11.stage _ (Transfer.finish _ _ q91 q94) :) :); (Transfer.discharge _ _ q14 _ _ q10 q96 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                                 (@Transfer.tr_std q1 (Type (v + 1)) (Type v)) q97 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q99 :)
                                                                               exact Transfer.doneClose _ _ q101); clear A B ipair_eta z; intro A B z); rfl

def prodEquiv : (A × B) ≃ (A ×ᵢ B) where
  toFun z := ipair z.1 z.2
  invFun z := (ifst z,isnd z)
  left_inv _ := by simp
  right_inv _ := by simp

end

def Truth (p : Hy Prop) : Prop := Transfer.Prog.readProp ((_ : PUnit.{1}) × Prop) (fun ρ => (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Prop) (fixed Prop) Transfer.Prog.empty p)

@[simp] theorem truth_std (p : Prop) : Truth (std p) ↔ p := by
  change _ ↔ Transfer.Use p
  (suffices q0 : p ↔ p from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := Transfer.tr_iff (Truth (std p)) (Transfer.Use p) _ _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Transfer.tr_std _ Prop p)))
        (@Transfer.tr_const ShelfModel.Stage.first p)
      exact Transfer.finish _ _ q1 (fun (q2 : ShelfModel.Sample) => q0)))
  exact .rfl


theorem truth_ext {p q : Hy Prop} : (Truth p ↔ Truth q) → p=q := by
  (suffices qqq0 : ∀ {p q : Prop}, (p ↔ q) → p = q from (by
      set_option backward.isDefEq.respectTransparency false in
      have qq15 := fun (qq1 : ShelfModel.Stage) => have qq13 := (fun (qq2 : ShelfModel.Sample → Prop) (qq3 : Rep qq1 p qq2) => have qq11 := (fun (qq4 : ShelfModel.Sample → Prop) (qq5 : Rep qq1 q qq4) => have qq6 := (Transfer.tr_iff
        (Truth p) (Truth q) _ _ (@Transfer.Prog.tr_readProp qq1 _ _ _ _ (@Transfer.Prog.models_push qq1 (PUnit.{1}) _ _ _ p _ qq2 (@Transfer.Prog.models_empty qq1) qq3)) (@Transfer.Prog.tr_readProp qq1 _ _ _ _
        (@Transfer.Prog.models_push qq1 (PUnit.{1}) _ _ _ q _ qq4 (@Transfer.Prog.models_empty qq1) qq5)) :); have qq7 := (Transfer.tr_arrow _ _ _ _ qq6 (Transfer.tr_eq _ _ _ _ _ _ qq3 qq5) :); have qq9 := (fun (qq8 : ShelfModel.Sample) =>
        @qqq0 (qq2 qq8) (qq4 qq8) :); (Transfer.doneBase qq1 _ (Transfer.finish _ _ qq7 qq9) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type Prop) qq11 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type Prop) qq13 :)
      exact Transfer.doneClose _ _ qq15); clear p q; intro p q)
  exact propext

@[simp] theorem std_truth (p : Hy Prop) : std (Truth p) = p :=
  truth_ext (truth_std _)

abbrev IPred (A : Obj) : Obj := A ⟶ᵢ fixed Prop

instance {A : Obj} : Membership A (IPred A) := ⟨fun p x => Truth (p x)⟩

/-- Membership in an internal predicate transfers to function application. -/
theorem ipred_ext {A : Obj} {p q : IPred A} : (∀ x, x ∈ p ↔ x ∈ q) → p=q := by
  (suffices qqq0 : ∀ {A : Type u_1} {p q : A → Prop}, (∀ (x : A), p x ↔ q x) → p = q from (by
      set_option backward.isDefEq.respectTransparency false in
      let qq5 := fixed Prop
      let qq33 := Arr A qq5
      have qq101 := fun (qq1 : ShelfModel.Stage) => have qq99 := (fun (qq2 : ShelfModel.Sample → Type u_1) (qq3 : Rep qq1 A qq2) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ A _ qq2
        (@Transfer.Prog.models_empty qq1) qq3 :); have qq6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq5 _ (fun i => Prop) qq4 (@Transfer.tr_std qq1 Type Prop) :); have qq7 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ qq6 :); have qq98 := (fun (qq8 : Reidx qq1) (qq9 : (i : ShelfModel.Sample) → qq2 (qq8.run i) → Prop) (qq10 : Rep qq8.stage p qq9) => have qq11 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
        (GermKit.U.standard (Type u_1)) _ A _ (fun i => qq2 (qq8.run i)) (@Transfer.Prog.models_empty qq8.stage) (Rep.reidx qq3 qq8) :); have qq12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq5 _ (fun i =>
        Prop) qq11 (@Transfer.tr_std qq8.stage Type Prop) :); have qq13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq12 :); have qq97 := (fun (qq14 : Reidx qq8.stage) (qq15 : (i : ShelfModel.Sample) → qq2 (qq8.run
        (qq14.run i)) → Prop) (qq16 : Rep qq14.stage q qq15) => have qq90 := (fun (qq17 : Obj.El A) (qq18 : Reidx qq14.stage) (qq19 : (i : ShelfModel.Sample) → qq2 (qq8.run (qq14.run (qq18.run i)))) (qq20 : Rep qq18.stage qq17 qq19) =>
        have qq48 := (fun (qq21 : ShelfModel.Stage) => have qq22 := (@Transfer.tr_std qq21 (Type (u_1 + 1)) (Type u_1) :); have qq47 := (fun (qq23 : ShelfModel.Sample → Type u_1) (qq24 : Rep qq21 A qq23) =>
        have qq27 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ A _ qq23 (@Transfer.Prog.models_empty qq21) qq24 :); have qq45 := (fun (qq25 : ShelfModel.Sample → Type) (qq26 : Rep qq21 qq5 qq25) =>
        have qq28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq5 _ qq25 qq27 qq26 :); have qq29 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq28 :); have qq44 := (fun (qq30 : Reidx qq21)
        (qq31 : (i : ShelfModel.Sample) → qq23 (qq30.run i) → qq25 (qq30.run i)) (qq32 : Rep qq30.stage p qq31) => have qq42 := (fun (qq34 : Reidx qq30.stage) (qq35 : (i : ShelfModel.Sample) → qq23 (qq30.run (qq34.run i)))
        (qq36 : Rep qq34.stage qq17 qq35) => have qq37 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ A _ (fun i => qq23 (qq30.run (qq34.run i))) (@Transfer.Prog.models_empty qq34.stage) (Rep.reidx
        (Rep.reidx qq24 qq30) qq34) :); have qq38 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq5 _ (fun i => qq25 (qq30.run (qq34.run i))) qq37 (Rep.reidx (Rep.reidx qq26 qq30) qq34) :);
        have qq39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) qq33 _ p _ (fun i => qq31 (qq34.run i)) qq38 (Rep.reidx qq32 qq34) :); have qq40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ qq17 _ qq35 qq39 qq36 :);
        have qq41 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) _ qq5 _ qq40 (Rep.reidx (Rep.reidx qq26 qq30) qq34) :); (Transfer.doneBase qq34.stage _ qq41 :) :); (Transfer.discharge _ _ _ _ _
        (Rep.reidx qq24 qq30) qq42 :) :); (Transfer.discharge _ _ qq33 _ _ qq29 qq44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq21 (Type 1) Type) qq45 :) :); (Transfer.dischargeFixed _ _ _ _ _ qq22 qq47 :) :);
        have qq49 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq8) qq14) qq18 :); have qq50 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ A _ (fun i => qq2 (qq8.run (qq14.run (qq18.run i))))
        (@Transfer.Prog.models_empty qq18.stage) qq49 :); have qq51 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq5 _ (fun i => Prop) qq50 (@Transfer.tr_std qq18.stage Type Prop) :);
        have qq52 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) qq33 _ p _ (fun i => qq9 (qq14.run (qq18.run i))) qq51 (Rep.reidx (Rep.reidx qq10 qq14) qq18) :); have qq53 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) A _ qq17 _ qq19 qq52 qq20 :); have qq54 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ qq48) _ qq53 :); have qq55 := (Transfer.Prog.models_push _ (fun ρ => Prop) qq5 _ (ieval p qq17) _ (fun i => qq9 (qq14.run
        (qq18.run i)) (qq19 i)) (@Transfer.Prog.models_empty qq18.stage) qq54 :); have qq56 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ qq55 :); have qq83 := (fun (qq57 : ShelfModel.Stage) => have qq58 := (@Transfer.tr_std qq57 (Type
        (u_1 + 1)) (Type u_1) :); have qq82 := (fun (qq59 : ShelfModel.Sample → Type u_1) (qq60 : Rep qq57 A qq59) => have qq63 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ A _ qq59
        (@Transfer.Prog.models_empty qq57) qq60 :); have qq80 := (fun (qq61 : ShelfModel.Sample → Type) (qq62 : Rep qq57 qq5 qq61) => have qq64 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ qq5 _ qq61 qq63 qq62 :); have qq65 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq64 :); have qq79 := (fun (qq66 : Reidx qq57) (qq67 : (i : ShelfModel.Sample) → qq59 (qq66.run i) → qq61
        (qq66.run i)) (qq68 : Rep qq66.stage q qq67) => have qq77 := (fun (qq69 : Reidx qq66.stage) (qq70 : (i : ShelfModel.Sample) → qq59 (qq66.run (qq69.run i))) (qq71 : Rep qq69.stage qq17 qq70) =>
        have qq72 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ A _ (fun i => qq59 (qq66.run (qq69.run i))) (@Transfer.Prog.models_empty qq69.stage) (Rep.reidx (Rep.reidx qq60 qq66) qq69) :);
        have qq73 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq5 _ (fun i => qq61 (qq66.run (qq69.run i))) qq72 (Rep.reidx (Rep.reidx qq62 qq66) qq69) :); have qq74 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → ρ.2) qq33 _ q _ (fun i => qq67 (qq69.run i)) qq73 (Rep.reidx qq68 qq69) :); have qq75 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ qq17 _ qq70 qq74 qq71 :); have qq76 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.2)
        (fun ρ => ρ.1.2 ρ.2) _ qq5 _ qq75 (Rep.reidx (Rep.reidx qq62 qq66) qq69) :); (Transfer.doneBase qq69.stage _ qq76 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx qq60 qq66) qq77 :) :);
        (Transfer.discharge _ _ qq33 _ _ qq65 qq79 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq57 (Type 1) Type) qq80 :) :); (Transfer.dischargeFixed _ _ _ _ _ qq58 qq82 :) :); have qq84 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.2 → ρ.2) qq33 _ q _ (fun i => qq15 (qq18.run i)) qq51 (Rep.reidx qq16 qq18) :); have qq85 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ qq17 _ qq19 qq84 qq20 :); have qq86 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ qq83) _ qq85 :); have qq87 := (Transfer.Prog.models_push _ (fun ρ => Prop) qq5 _ (ieval q qq17) _ (fun i => qq15 (qq18.run i) (qq19 i)) (@Transfer.Prog.models_empty qq18.stage) qq86 :);
        have qq88 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ qq87 :); (Transfer.tr_iff (qq17 ∈ p) (qq17 ∈ q) _ _ qq56 qq88 :) :); have qq91 := (@Transfer.tr_all qq14.stage A (fun i => qq2 (qq8.run (qq14.run i))) (fun x =>
        x ∈ p ↔ x ∈ q) (fun i x => qq9 (qq14.run i) x ↔ qq15 i x) (Rep.reidx (Rep.reidx qq3 qq8) qq14) qq90 :); have qq92 := (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx qq10 qq14) qq16 :); have qq95 := (fun (qq93 : ShelfModel.Sample) => @qqq0
        (qq2 (qq8.run (qq14.run qq93))) (qq9 (qq14.run qq93)) (qq15 qq93) :); have qq96 := (Transfer.finish _ _ (Transfer.tr_arrow _ _ _ _ qq91 qq92) qq95 :); (Transfer.doneBase qq14.stage _ qq96 :) :); (Transfer.discharge _ _
        (IPred A) _ _ qq13 qq97 :) :); (Transfer.discharge _ _ (IPred A) _ _ qq7 qq98 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type (u_1 + 1)) (Type u_1)) qq99 :)
      exact Transfer.doneClose _ _ qq101); clear A p q; intro A p q)
  intro h
  exact funext fun x => propext (h x)

/-- Internal finiteness; as a class via Fact. -/
def IsHFinite (A : Obj) : Prop := Transfer.Prog.readProp ((_ : PUnit.{1}) × Type _) (fun ρ => Finite (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty A)
abbrev HFinite (A : Obj) := Fact (IsHFinite A)

instance (α : Type u) [Finite α] : HFinite (fixed α) := by
  (suffices q0 : Finite α from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
      have q2 := @Transfer.tr_std ShelfModel.Stage.first (Type u) α
      have q3 := Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ (fixed α) _ (fun i => α) q1 q2
      have q4 := Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q3
      exact Transfer.finish _ _ (Transfer.tr_fact (IsHFinite (fixed α)) _ q4) (fun (q5 : ShelfModel.Sample) => q0)))
  infer_instance

instance {A : Obj.{u}} {B : Obj.{v}} [a : HFinite A] [b : HFinite B] : HFinite (A ×ᵢ B) := by
  (suffices q0 : ∀ {A : Type u} [a : Finite A] {B : Type v} [b : Finite B], Finite (A × B) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q26 := fun (q1 : ShelfModel.Stage) => have q24 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 A q2) => have q4 := (Transfer.tr_fact (IsHFinite A) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ A _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q23 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q7 := (@Transfer.tr_std q5.stage (Type (v + 1)) (Type v) :);
        have q22 := (fun (q8 : ShelfModel.Sample → Type v) (q9 : Rep q5.stage B q8) => have q10 := (Transfer.tr_fact (IsHFinite B) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ B _ q8
        (@Transfer.Prog.models_empty _) q9)) :); have q21 := (fun (q11 : Reidx q5.stage) (q12 : ∀ (i : ShelfModel.Sample), Finite (q8 (q11.run i))) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
        (Type u)) _ A _ (fun i => q2 (q5.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q5) q11) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ B _
        (fun i => q8 (q11.run i)) q13 (Rep.reidx q9 q11) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type (max v u)) (GermKit.U.standard (Type
        (max v u))) _ (ProdObj A B) _ (fun i => q2 (q5.run (q11.run i)) × q8 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) q15 :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q16 :); have q19 := (fun
        (q18 : ShelfModel.Sample) => @q0 _ (q6 (q11.run q18)) _ (q12 q18) :); have q20 := (Transfer.finish _ _ (Transfer.tr_fact (IsHFinite (ProdObj A B)) _ q17) q19 :); (Transfer.doneBase q11.stage _ q20 :) :);
        (Transfer.dischargeProof _ _ _ b _ q10 q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ q7 q22 :) :); (Transfer.dischargeProof _ _ _ a _ q4 q23 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q24 :)
      exact Transfer.doneClose _ _ q26); clear A B a b; intro A a B b)
  infer_instance

instance {A : Obj.{u}} {B : Obj.{v}} [a : HFinite A] [b : HFinite B] : HFinite (A ⟶ᵢ B) := by
  (suffices q0 : ∀ {A : Type u} [a : Finite A] {B : Type v} [b : Finite B], Finite (A → B) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q26 := fun (q1 : ShelfModel.Stage) => have q24 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 A q2) => have q4 := (Transfer.tr_fact (IsHFinite A) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ A _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q23 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q7 := (@Transfer.tr_std q5.stage (Type (v + 1)) (Type v) :);
        have q22 := (fun (q8 : ShelfModel.Sample → Type v) (q9 : Rep q5.stage B q8) => have q10 := (Transfer.tr_fact (IsHFinite B) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ B _ q8
        (@Transfer.Prog.models_empty _) q9)) :); have q21 := (fun (q11 : Reidx q5.stage) (q12 : ∀ (i : ShelfModel.Sample), Finite (q8 (q11.run i))) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
        (Type u)) _ A _ (fun i => q2 (q5.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q5) q11) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ B _
        (fun i => q8 (q11.run i)) q13 (Rep.reidx q9 q11) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type (max v u)) (GermKit.U.standard (Type
        (max v u))) _ (Arr A B) _ (fun i => q2 (q5.run (q11.run i)) → q8 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) q15 :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q16 :); have q19 := (fun
        (q18 : ShelfModel.Sample) => @q0 _ (q6 (q11.run q18)) _ (q12 q18) :); have q20 := (Transfer.finish _ _ (Transfer.tr_fact (IsHFinite (Arr A B)) _ q17) q19 :); (Transfer.doneBase q11.stage _ q20 :) :);
        (Transfer.dischargeProof _ _ _ b _ q10 q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ q7 q22 :) :); (Transfer.dischargeProof _ _ _ a _ q4 q23 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q24 :)
      exact Transfer.doneClose _ _ q26); clear A B a b; intro A a B b)
  infer_instance


def hcard (A : Obj) : ℕˢ := Transfer.Prog.read ((_ : PUnit.{1}) × Type _) (fun ρ => ℕ) (fun ρ => Nat.card (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty A) (fixed ℕ) (by
                                (set_option backward.isDefEq.respectTransparency false in
                                 have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Type _) (q3 : Rep q1 A q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard
                                   (Type _)) _ A _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Nat.card ρ.2) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :);
                                   (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (_ + 1)) (Type _)) q6 :)
                                 exact Transfer.doneClose _ _ q8))

section
variable {A : Obj}

def ISub (p : IPred A) : Obj := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Type _) × ((delta% ρ.2) → Prop)) (fun ρ => Subtype (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ => (delta% ρ.2) → Prop) (IPred A)
  (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty A) p)

instance [h : HFinite A] (p : IPred A) : HFinite (ISub p) := by
  (suffices q0 : ∀ {A : Type u_1} [h : Finite A] (p : A → Prop), Finite (Subtype p) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q25 := fun (q1 : ShelfModel.Stage) => have q23 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 A q2) => have q4 := (Transfer.tr_fact (IsHFinite A) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ A _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q22 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
        (GermKit.U.standard (Type u_1)) _ A _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i =>
        Prop) q7 (@Transfer.tr_std q5.stage Type Prop) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q21 := (fun (q10 : Reidx q5.stage) (q11 : (i : ShelfModel.Sample) → q2 (q5.run (q10.run i)) → Prop)
        (q12 : Rep q10.stage p q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ A _ (fun i => q2 (q5.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx
        (Rep.reidx q3 q5) q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred A) _ p _ q11 q13 q12 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q14 :);
        have q16 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ (ISub p) _ (fun i => Subtype (q11 i)) (@Transfer.Prog.models_empty q10.stage) q15 :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        Finite ρ.2) _ _ q16 :); have q19 := (fun (q18 : ShelfModel.Sample) => @q0 _ (q6 (q10.run q18)) (q11 q18) :); have q20 := (Transfer.finish _ _ (Transfer.tr_fact (IsHFinite (ISub p)) _ q17) q19 :);
        (Transfer.doneBase q10.stage _ q20 :) :); (Transfer.discharge _ _ (IPred A) _ _ q9 q21 :) :); (Transfer.dischargeProof _ _ _ h _ q4 q22 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q23 :)
      exact Transfer.doneClose _ _ q25); clear A instHFiniteISub h p; intro A h p)
  infer_instance

variable {p : IPred A}

def ival (x : ISub p) : A := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type _) × ((delta% ρ.2) → Prop)) × Subtype (delta% ρ.2)) (fun ρ => (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => (delta% ρ.2).val) (Transfer.Prog.push
  ((ρ : (_ : PUnit.{1}) × Type _) × ((delta% ρ.2) → Prop)) (fun ρ => Subtype (delta% ρ.2)) (ISub p) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ => (delta% ρ.2) → Prop) (IPred A) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _)
  (GermKit.U.standard (Type _)) Transfer.Prog.empty A) p) x) A (by
                                 (set_option backward.isDefEq.respectTransparency false in
                                  have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → Type _) (q3 : Rep q1 A q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard
                                    (Type _)) _ A _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q4
                                    (@Transfer.tr_std q1 Type Prop) :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q21 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → Prop)
                                    (q9 : Rep q7.stage p q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ A _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage)
                                    (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred A) _ p _ q8 q10 q9 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q11 :);
                                    have q20 := (fun (q13 : Reidx q7.stage) (q14 : (i : ShelfModel.Sample) → Subtype (q8 (q13.run i))) (q15 : Rep q13.stage x q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type _)
                                    (GermKit.U.standard (Type _)) _ A _ (fun i => q2 (q7.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q7) q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ =>
                                    ρ.2 → Prop) (IPred A) _ p _ (fun i => q8 (q13.run i)) q16 (Rep.reidx q9 q13) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Subtype ρ.2) (ISub p) _ x _ q14 q17 q15 :);
                                    have q19 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.val) _ A _ q18 (Rep.reidx (Rep.reidx q3 q7) q13) :); (Transfer.doneBase q13.stage _ q19 :) :); (Transfer.discharge _ _
                                    (ISub p) _ _ q12 q20 :) :); (Transfer.discharge _ _ (IPred A) _ _ q6 q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (_ + 1)) (Type _)) q22 :)
                                  exact Transfer.doneClose _ _ q24))

theorem ival_mem (x : ISub p) : ival x ∈ p := by
  (suffices q0 : ∀ {A : Type u_1} {p : A → Prop} (x : Subtype p), p x.val from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard (Type u_1)
      let q6 := fixed Prop
      let q29 := Arr A q6
      have q45 := fun (q18 : ShelfModel.Stage) => have q43 := (fun (q19 : ShelfModel.Sample → Type u_1) (q20 : Rep q18 A q19) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ A _ q19
        (@Transfer.Prog.models_empty q18) q20 :); have q41 := (fun (q21 : ShelfModel.Sample → Type) (q22 : Rep q18 q6 q21) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q6 _ q21 q23 q22 :);
        have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q24 :); have q40 := (fun (q26 : Reidx q18) (q27 : (i : ShelfModel.Sample) → q19 (q26.run i) → q21 (q26.run i)) (q28 : Rep q26.stage p q27) => have q38 := (fun
        (q30 : Reidx q26.stage) (q31 : (i : ShelfModel.Sample) → q19 (q26.run (q30.run i))) (q32 : Rep q30.stage (ival x) q31) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ A _ (fun i => q19 (q26.run (q30.run i)))
        (@Transfer.Prog.models_empty q30.stage) (Rep.reidx (Rep.reidx q20 q26) q30) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q6 _ (fun i => q21 (q26.run (q30.run i))) q33 (Rep.reidx
        (Rep.reidx q22 q26) q30) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q29 _ p _ (fun i => q27 (q30.run i)) q34 (Rep.reidx q28 q30) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _
        (ival x) _ q31 q35 q32 :); have q37 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) _ q6 _ q36 (Rep.reidx (Rep.reidx q22 q26) q30) :); (Transfer.doneBase q30.stage _ q37 :) :); (Transfer.discharge _ _ _ _ _
        (Rep.reidx q20 q26) q38 :) :); (Transfer.discharge _ _ q29 _ _ q25 q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 (Type 1) Type) q41 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 (Type (u_1 + 1)) (Type u_1)) q43 :)
      have q72 := fun (q49 : ShelfModel.Stage) => have q70 := (fun (q50 : ShelfModel.Sample → Type u_1) (q51 : Rep q49 A q50) => have q52 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ A _ q50
        (@Transfer.Prog.models_empty q49) q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q6 _ (fun i => Prop) q52 (@Transfer.tr_std q49 Type Prop) :); have q54 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q53 :); have q69 := (fun (q55 : Reidx q49) (q56 : (i : ShelfModel.Sample) → q50 (q55.run i) → Prop) (q57 : Rep q55.stage p q56) => have q58 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ A _
        (fun i => q50 (q55.run i)) (@Transfer.Prog.models_empty q55.stage) (Rep.reidx q51 q55) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred A) _ p _ q56 q58 q57 :); have q60 := (Transfer.Prog.rep_readType _
        (fun ρ => Subtype ρ.2) _ _ q59 :); have q68 := (fun (q61 : Reidx q55.stage) (q62 : (i : ShelfModel.Sample) → Subtype (q56 (q61.run i))) (q63 : Rep q61.stage x q62) => have q64 := (Transfer.Prog.models_push _ (fun ρ =>
        Type u_1) q4 _ A _ (fun i => q50 (q55.run (q61.run i))) (@Transfer.Prog.models_empty q61.stage) (Rep.reidx (Rep.reidx q51 q55) q61) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred A) _ p _ (fun i => q56
        (q61.run i)) q64 (Rep.reidx q57 q61) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Subtype ρ.2) (ISub p) _ x _ q62 q65 q63 :); have q67 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.val) _ A _ q66 (Rep.reidx
        (Rep.reidx q51 q55) q61) :); (Transfer.doneBase q61.stage _ q67 :) :); (Transfer.discharge _ _ (ISub p) _ _ q60 q68 :) :); (Transfer.discharge _ _ (IPred A) _ _ q54 q69 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q49 (Type (u_1 + 1)) (Type u_1)) q70 :)
      have q86 := fun (q1 : ShelfModel.Stage) => have q84 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 A q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ A _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q6 _ (fun i => Prop) q5 (@Transfer.tr_std q1 Type Prop) :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :);
        have q83 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) → Prop) (q11 : Rep q9.stage p q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ A _ (fun i => q2 (q9.run i))
        (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred A) _ p _ q10 q12 q11 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q13 :);
        have q82 := (fun (q15 : Reidx q9.stage) (q16 : (i : ShelfModel.Sample) → Subtype (q10 (q15.run i))) (q17 : Rep q15.stage x q16) => have q46 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ A _ (fun i => q2 (q9.run
        (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q9) q15) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q6 _ (fun i => Prop) q46
        (@Transfer.tr_std q15.stage Type Prop) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q29 _ p _ (fun i => q10 (q15.run i)) q47 (Rep.reidx q11 q15) :); have q73 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q72) _ (@Transfer.Prog.models_push _ _ _ _ _ x _ q16 (@Transfer.Prog.models_push _ _ _ _ _ p _ _ q46 (Rep.reidx q11 q15)) q17) :); have q74 := (@Transfer.Prog.models_push q15.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) A (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u_1) × Type) (fun ρ => ρ.1.2 → ρ.2) q29 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ =>
        Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty A) q6) p) (ival x) (fun i => ⟨⟨⟨PUnit.unit, q2 (q9.run (q15.run i))⟩, Prop⟩, q10 (q15.run i)⟩) (fun i =>
        (q16 i).val) q48 q73 :); have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q45) _ q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Prop) q6 _ (ieval p (ival x)) _ (fun i => q10 (q15.run i) (q16 i).val)
        (@Transfer.Prog.models_empty q15.stage) q75 :); have q77 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q76 :); have q80 := (fun (q78 : ShelfModel.Sample) => @q0 (q2 (q9.run (q15.run q78))) (q10 (q15.run q78)) (q16 q78) :);
        (Transfer.doneBase q15.stage _ (Transfer.finish (ival x ∈ p) _ q77 q80) :) :); (Transfer.discharge _ _ (ISub p) _ _ q14 q82 :) :); (Transfer.discharge _ _ (IPred A) _ _ q8 q83 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q84 :)
      exact Transfer.doneClose _ _ q86); clear A p ival_mem x; intro A p x)
  exact x.property

theorem ival_inj {x y : ISub p} : ival x = ival y → x = y := by
  (suffices q0 : ∀ {A : Type u_1} {p : A → Prop} {x y : Subtype p}, x.val = y.val → x = y from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard (Type u_1)
      have q46 := fun (q23 : ShelfModel.Stage) => have q44 := (fun (q24 : ShelfModel.Sample → Type u_1) (q25 : Rep q23 A q24) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ A _ q24
        (@Transfer.Prog.models_empty q23) q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q26 (@Transfer.tr_std q23 Type Prop) :);
        have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q27 :); have q43 := (fun (q29 : Reidx q23) (q30 : (i : ShelfModel.Sample) → q24 (q29.run i) → Prop) (q31 : Rep q29.stage p q30) =>
        have q32 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ A _ (fun i => q24 (q29.run i)) (@Transfer.Prog.models_empty q29.stage) (Rep.reidx q25 q29) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop)
        (IPred A) _ p _ q30 q32 q31 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q33 :); have q42 := (fun (q35 : Reidx q29.stage) (q36 : (i : ShelfModel.Sample) → Subtype (q30 (q35.run i)))
        (q37 : Rep q35.stage x q36) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ A _ (fun i => q24 (q29.run (q35.run i))) (@Transfer.Prog.models_empty q35.stage) (Rep.reidx (Rep.reidx q25 q29) q35) :);
        have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred A) _ p _ (fun i => q30 (q35.run i)) q38 (Rep.reidx q31 q35) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Subtype ρ.2) (ISub p) _ x _ q36 q39 q37 :);
        have q41 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.val) _ A _ q40 (Rep.reidx (Rep.reidx q25 q29) q35) :); (Transfer.doneBase q35.stage _ q41 :) :); (Transfer.discharge _ _ (ISub p) _ _ q34 q42 :) :);
        (Transfer.discharge _ _ (IPred A) _ _ q28 q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23 (Type (u_1 + 1)) (Type u_1)) q44 :)
      have q74 := fun (q51 : ShelfModel.Stage) => have q72 := (fun (q52 : ShelfModel.Sample → Type u_1) (q53 : Rep q51 A q52) => have q54 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ A _ q52
        (@Transfer.Prog.models_empty q51) q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q54 (@Transfer.tr_std q51 Type Prop) :);
        have q56 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q55 :); have q71 := (fun (q57 : Reidx q51) (q58 : (i : ShelfModel.Sample) → q52 (q57.run i) → Prop) (q59 : Rep q57.stage p q58) =>
        have q60 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ A _ (fun i => q52 (q57.run i)) (@Transfer.Prog.models_empty q57.stage) (Rep.reidx q53 q57) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop)
        (IPred A) _ p _ q58 q60 q59 :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q61 :); have q70 := (fun (q63 : Reidx q57.stage) (q64 : (i : ShelfModel.Sample) → Subtype (q58 (q63.run i)))
        (q65 : Rep q63.stage y q64) => have q66 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ A _ (fun i => q52 (q57.run (q63.run i))) (@Transfer.Prog.models_empty q63.stage) (Rep.reidx (Rep.reidx q53 q57) q63) :);
        have q67 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred A) _ p _ (fun i => q58 (q63.run i)) q66 (Rep.reidx q59 q63) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Subtype ρ.2) (ISub p) _ y _ q64 q67 q65 :);
        have q69 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.val) _ A _ q68 (Rep.reidx (Rep.reidx q53 q57) q63) :); (Transfer.doneBase q63.stage _ q69 :) :); (Transfer.discharge _ _ (ISub p) _ _ q62 q70 :) :);
        (Transfer.discharge _ _ (IPred A) _ _ q56 q71 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q51 (Type (u_1 + 1)) (Type u_1)) q72 :)
      have q87 := fun (q1 : ShelfModel.Stage) => have q85 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 A q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ A _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q5 (@Transfer.tr_std q1 Type Prop) :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :);
        have q84 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → q2 (q8.run i) → Prop) (q10 : Rep q8.stage p q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ A _ (fun i => q2 (q8.run i))
        (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred A) _ p _ q9 q11 q10 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q12 :);
        have q83 := (fun (q14 : Reidx q8.stage) (q15 : (i : ShelfModel.Sample) → Subtype (q9 (q14.run i))) (q16 : Rep q14.stage x q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ A _ (fun i => q2 (q8.run
        (q14.run i))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx q3 q8) q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred A) _ p _ (fun i => q9 (q14.run i)) q17 (Rep.reidx q10 q14) :);
        have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q18 :); have q82 := (fun (q20 : Reidx q14.stage) (q21 : (i : ShelfModel.Sample) → Subtype (q9 (q14.run (q20.run i)))) (q22 : Rep q20.stage y q21) =>
        have q47 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ A _ (fun i => q2 (q8.run (q14.run (q20.run i)))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q14) q20) :);
        have q48 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred A) _ p _ (fun i => q9 (q14.run (q20.run i))) q47 (Rep.reidx (Rep.reidx q10 q14) q20) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Subtype ρ.2)
        (ISub p) _ x _ (fun i => q15 (q20.run i)) q48 (Rep.reidx q16 q20) :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q46) _ q49 :); have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q74) _
        (@Transfer.Prog.models_push _ _ _ _ _ y _ q21 q48 q22) :); have q76 := (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx q16 q20) q22 :); have q77 := (Transfer.tr_arrow _ _ _ _ (Transfer.tr_eq _ _ (ival x) (ival y) _ _ q50 q75) q76 :);
        have q80 := (fun (q78 : ShelfModel.Sample) => @q0 (q2 (q8.run (q14.run (q20.run q78)))) (q9 (q14.run (q20.run q78))) (q15 (q20.run q78)) (q21 q78) :); (Transfer.doneBase q20.stage _ (Transfer.finish _ _ q77 q80) :) :);
        (Transfer.discharge _ _ (ISub p) _ _ q19 q82 :) :); (Transfer.discharge _ _ (ISub p) _ _ q13 q83 :) :); (Transfer.discharge _ _ (IPred A) _ _ q7 q84 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q85 :)
      exact Transfer.doneClose _ _ q87); clear A p ival_inj x y; intro A p x y)
  exact fun h => Subtype.ext h

def isub (x : A) (h : x ∈ p) : ISub p := Transfer.Prog.read { ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type _) × ((delta% ρ.2) → Prop)) × (delta% (delta% ρ.1).2) // (delta% (delta% ρ.1).2) (delta% ρ.2) } (fun
  (ρ : { ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type _) × ((delta% ρ.2) → Prop)) × (delta% (delta% ρ.1).2) // (delta% (delta% ρ.1).2) (delta% ρ.2) }) => Subtype (delta% (delta% (delta% ρ.1).1).2)) (fun
  (ρ : { ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type _) × ((delta% ρ.2) → Prop)) × (delta% (delta% ρ.1).2) // (delta% (delta% ρ.1).2) (delta% ρ.2) }) => ⟨(delta% (delta% ρ.1).2), ((fun hpb0 => (by
                                             (set_option backward.isDefEq.respectTransparency false in
                                              exact @Subtype.property ((ρ : (ρ : (_ : PUnit.{1}) × Type _) × (ρ.2 → Prop)) × ρ.1.2) (fun ρ =>
                                                ρ.1.2 ρ.2) hpb0))) : ∀ (ρ : { ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type _) × ((delta% ρ.2) → Prop)) × (delta% (delta% ρ.1).2) // (delta% (delta% ρ.1).2) (delta% ρ.2) }), (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2)) ρ⟩) (Transfer.Prog.assumeProof ((ρ : (ρ : (_ : PUnit.{1}) × Type _) × ((delta% ρ.2) → Prop)) × (delta% (delta% ρ.1).2)) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type _) × ((delta% ρ.2) → Prop)) × (delta% (delta% ρ.1).2)) => (delta% (delta% ρ.1).2) (delta% ρ.2)) (x ∈ p) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type _) × ((delta% ρ.2) → Prop)) (fun (ρ : (ρ : (_ : PUnit.{1}) × Type _) × ((delta% ρ.2) → Prop)) => (delta% (delta% ρ.1).2)) A (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun (ρ : (_ : PUnit.{1}) × Type _) => (delta% ρ.2) → Prop) (IPred A) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty A) p) x) h) (ISub p) (by
                                             (set_option backward.isDefEq.respectTransparency false in
                                              have q40 := fun (q13 : ShelfModel.Stage) => have q38 := (fun (q14 : ShelfModel.Sample → Type _) (q15 : Rep q13 A q14) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type _)
                                                (GermKit.U.standard (Type _)) _ A _ q14 (@Transfer.Prog.models_empty q13) q15 :); have q36 := (fun (q16 : ShelfModel.Sample → Type) (q17 : Rep q13 (fixed Prop) q16) =>
                                                have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ q16 q18 q17 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :);
                                                have q34 := (fun (q21 : Reidx q13) (q22 : (i : ShelfModel.Sample) → q14 (q21.run i) → q16 (q21.run i)) (q23 : Rep q21.stage p q22) => have q32 := (fun (q24 : Reidx q21.stage)
                                                (q25 : (i : ShelfModel.Sample) → q14 (q21.run (q24.run i))) (q26 : Rep q24.stage x q25) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ A _
                                                (fun i => q14 (q21.run (q24.run i))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx q15 q21) q24) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => q16 (q21.run (q24.run i))) q27 (Rep.reidx (Rep.reidx q17 q21) q24) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2)
                                                (Arr A (fixed Prop)) _ p _ (fun i => q22 (q24.run i)) q28 (Rep.reidx q23 q24) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ x _ q25 q29 q26 :);
                                                have q31 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) _ (fixed Prop) _ q30 (Rep.reidx (Rep.reidx q17 q21) q24) :); (Transfer.doneBase q24.stage _ q31 :) :);
                                                (Transfer.discharge _ _ _ _ _ (Rep.reidx q15 q21) q32 :) :); (Transfer.discharge _ _ (Arr A (fixed Prop)) _ _ q20 q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13
                                                (Type 1) Type) q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13 (Type (_ + 1)) (Type _)) q38 :)
                                              have q61 := fun (q1 : ShelfModel.Stage) => have q59 := (fun (q2 : ShelfModel.Sample → Type _) (q3 : Rep q1 A q2) => have q58 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → q2
                                                (q4.run i)) (q6 : Rep q4.stage x q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ A _ (fun i => q2 (q4.run i))
                                                (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q7
                                                (@Transfer.tr_std q4.stage Type Prop) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q57 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → q2
                                                (q4.run (q10.run i)) → Prop) (q12 : Rep q10.stage p q11) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ A _ (fun i => q2 (q4.run (q10.run i)))
                                                (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i =>
                                                Prop) q41 (@Transfer.tr_std q10.stage Type Prop) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr A (fixed Prop)) _ p _ q11 q42 q12 :);
                                                have q44 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ x _ (fun i => q5 (q10.run i)) q43 (Rep.reidx q6 q10) :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _
                                                (Transfer.doneClose _ _ q40) _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval p x) _ (fun i => q11 i (q5 (q10.run i)))
                                                (@Transfer.Prog.models_empty q10.stage) q45 :); have q47 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q46 :); have q56 := (fun (q48 : Reidx q10.stage)
                                                (q49 : ∀ (i : ShelfModel.Sample), q11 (q48.run i) (q5 (q10.run (q48.run i)))) => have q50 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ A _ (fun i => q2
                                                (q4.run (q10.run (q48.run i)))) (@Transfer.Prog.models_empty q48.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q48) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop)
                                                (IPred A) _ p _ (fun i => q11 (q48.run i)) q50 (Rep.reidx q12 q48) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) A _ x _ (fun i => q5 (q10.run (q48.run i))) q51 (Rep.reidx
                                                (Rep.reidx q6 q10) q48) :); have q53 := (@Transfer.Prog.models_assumeProof q48.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type _) × (ρ.2 → Prop)) × ρ.1.2) (fun ρ => ρ.1.2 ρ.2) (x ∈ p)
                                                (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type _) × (ρ.2 → Prop)) (fun ρ => ρ.1.2) A (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ => ρ.2 → Prop) (IPred A)
                                                (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty A) p) x) h (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run (q48.run i)))⟩, q11 (q48.run i)⟩, q5
                                                (q10.run (q48.run i))⟩) q49 q52 :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q51 :); have q55 := (@Transfer.Prog.fits q48.stage
                                                ({ ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type _) × (ρ.2 → Prop)) × ρ.1.2 // ρ.1.2 ρ.2 }) (fun ρ => Subtype ρ.1.1.2) (fun ρ => ⟨ρ.1.2, ρ.2⟩) (Transfer.Prog.assumeProof
                                                ((ρ : (ρ : (_ : PUnit.{1}) × Type _) × (ρ.2 → Prop)) × ρ.1.2) (fun ρ => ρ.1.2 ρ.2) (x ∈ p) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type _) × (ρ.2 → Prop)) (fun ρ => ρ.1.2) A
                                                (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ => ρ.2 → Prop) (IPred A) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty A) p) x) h)
                                                (ISub p) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run (q48.run i)))⟩, q11 (q48.run i)⟩, q5 (q10.run (q48.run i))⟩, q49 i⟩) q53 q54 :); (Transfer.doneBase q48.stage _ q55 :) :);
                                                (Transfer.dischargeProof _ _ _ h _ q47 q56 :) :); (Transfer.discharge _ _ (IPred A) _ _ q9 q57 :) :); (Transfer.discharge _ _ _ _ _ q3 q58 :) :);
                                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (_ + 1)) (Type _)) q59 :)
                                              exact Transfer.doneClose _ _ q61))

@[simp] theorem ival_isub (x : A) (h : x ∈ p) : ival (isub x h) = x := by
  (suffices q0 : ∀ {A : Type u_1} {p : A → Prop} (x : A) (h : p x), Subtype.val (p := p) (⟨x, isub._proof_1.{u_1} (⟨Sigma.mk (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type u_1) × (ρ.2 → Prop)) => ρ.1.2) (Sigma.mk (β := fun
     (ρ : (_ : PUnit.{1}) × Type u_1) => ρ.2 → Prop) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type u_1) PUnit.unit A) p) x, h⟩ : { ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type u_1) × (ρ.2 → Prop)) × ρ.1.2 // ρ.1.2 ρ.2 })⟩ : Subtype p) = x from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard (Type u_1)
      let q6 := fixed Prop
      let q26 := Arr A q6
      have q42 := fun (q15 : ShelfModel.Stage) => have q40 := (fun (q16 : ShelfModel.Sample → Type u_1) (q17 : Rep q15 A q16) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ A _ q16
        (@Transfer.Prog.models_empty q15) q17 :); have q38 := (fun (q18 : ShelfModel.Sample → Type) (q19 : Rep q15 q6 q18) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q6 _ q18 q20 q19 :);
        have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q21 :); have q37 := (fun (q23 : Reidx q15) (q24 : (i : ShelfModel.Sample) → q16 (q23.run i) → q18 (q23.run i)) (q25 : Rep q23.stage p q24) => have q35 := (fun
        (q27 : Reidx q23.stage) (q28 : (i : ShelfModel.Sample) → q16 (q23.run (q27.run i))) (q29 : Rep q27.stage x q28) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ A _ (fun i => q16 (q23.run (q27.run i)))
        (@Transfer.Prog.models_empty q27.stage) (Rep.reidx (Rep.reidx q17 q23) q27) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q6 _ (fun i => q18 (q23.run (q27.run i))) q30 (Rep.reidx
        (Rep.reidx q19 q23) q27) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q26 _ p _ (fun i => q24 (q27.run i)) q31 (Rep.reidx q25 q27) :); have q33 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) A _ x _ q28 q32 q29 :); have q34 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) _ q6 _ q33 (Rep.reidx (Rep.reidx q19 q23) q27) :); (Transfer.doneBase q27.stage _ q34 :) :); (Transfer.discharge _ _ _ _ _
        (Rep.reidx q17 q23) q35 :) :); (Transfer.discharge _ _ q26 _ _ q22 q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15 (Type 1) Type) q38 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15 (Type (u_1 + 1)) (Type u_1)) q40 :)
      have q75 := fun (q52 : ShelfModel.Stage) => have q73 := (fun (q53 : ShelfModel.Sample → Type u_1) (q54 : Rep q52 A q53) => have q55 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ A _ q53
        (@Transfer.Prog.models_empty q52) q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q6 _ (fun i => Prop) q55 (@Transfer.tr_std q52 Type Prop) :); have q57 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q56 :); have q72 := (fun (q58 : Reidx q52) (q59 : (i : ShelfModel.Sample) → q53 (q58.run i) → Prop) (q60 : Rep q58.stage p q59) => have q61 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ A _
        (fun i => q53 (q58.run i)) (@Transfer.Prog.models_empty q58.stage) (Rep.reidx q54 q58) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred A) _ p _ q59 q61 q60 :); have q63 := (Transfer.Prog.rep_readType _
        (fun ρ => Subtype ρ.2) _ _ q62 :); have q71 := (fun (q64 : Reidx q58.stage) (q65 : (i : ShelfModel.Sample) → Subtype (q59 (q64.run i))) (q66 : Rep q64.stage (isub x h) q65) => have q67 := (Transfer.Prog.models_push _ (fun ρ =>
        Type u_1) q4 _ A _ (fun i => q53 (q58.run (q64.run i))) (@Transfer.Prog.models_empty q64.stage) (Rep.reidx (Rep.reidx q54 q58) q64) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred A) _ p _ (fun i => q59
        (q64.run i)) q67 (Rep.reidx q60 q64) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Subtype ρ.2) (ISub p) _ (isub x h) _ q65 q68 q66 :); have q70 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.val) _ A _ q69
        (Rep.reidx (Rep.reidx q54 q58) q64) :); (Transfer.doneBase q64.stage _ q70 :) :); (Transfer.discharge _ _ (ISub p) _ _ q63 q71 :) :); (Transfer.discharge _ _ (IPred A) _ _ q57 q72 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q52 (Type (u_1 + 1)) (Type u_1)) q73 :)
      let q101 := Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → Prop) (IPred A) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty A) p
      let q102 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type u_1) × (ρ.2 → Prop)) (fun ρ => ρ.1.2) A q101 x
      have q111 := fun (q76 : ShelfModel.Stage) => have q109 := (fun (q77 : ShelfModel.Sample → Type u_1) (q78 : Rep q76 A q77) => have q108 := (fun (q79 : Reidx q76) (q80 : (i : ShelfModel.Sample) → q77 (q79.run i))
        (q81 : Rep q79.stage x q80) => have q82 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ A _ (fun i => q77 (q79.run i)) (@Transfer.Prog.models_empty q79.stage) (Rep.reidx q78 q79) :); have q83 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ q6 _ (fun i => Prop) q82 (@Transfer.tr_std q79.stage Type Prop) :); have q84 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q83 :); have q107 := (fun (q85 : Reidx q79.stage)
        (q86 : (i : ShelfModel.Sample) → q77 (q79.run (q85.run i)) → Prop) (q87 : Rep q85.stage p q86) => have q88 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ A _ (fun i => q77 (q79.run (q85.run i)))
        (@Transfer.Prog.models_empty q85.stage) (Rep.reidx (Rep.reidx q78 q79) q85) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q6 _ (fun i => Prop) q88 (@Transfer.tr_std q85.stage Type Prop) :);
        have q90 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q26 _ p _ q86 q89 q87 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ x _ (fun i => q80 (q85.run i)) q90 (Rep.reidx q81 q85) :);
        have q92 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q42) _ q91 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Prop) q6 _ (ieval p x) _ (fun i => q86 i (q80 (q85.run i)))
        (@Transfer.Prog.models_empty q85.stage) q92 :); have q94 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q93 :); have q106 := (fun (q95 : Reidx q85.stage) (q96 : ∀ (i : ShelfModel.Sample), q86 (q95.run i) (q80 (q85.run
        (q95.run i)))) => have q97 := (Rep.reidx (Rep.reidx (Rep.reidx q78 q79) q85) q95 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ A _ (fun i => q77 (q79.run (q85.run (q95.run i))))
        (@Transfer.Prog.models_empty q95.stage) q97 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred A) _ p _ (fun i => q86 (q95.run i)) q98 (Rep.reidx q87 q95) :); have q100 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.2) A _ x _ (fun i => q80 (q85.run (q95.run i))) q99 (Rep.reidx (Rep.reidx q81 q85) q95) :); have q103 := (@Transfer.Prog.models_assumeProof q95.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type u_1) × (ρ.2 → Prop)) × ρ.1.2)
        (fun ρ => ρ.1.2 ρ.2) (x ∈ p) q102 h (fun i => ⟨⟨⟨PUnit.unit, q77 (q79.run (q85.run (q95.run i)))⟩, q86 (q95.run i)⟩, q80 (q85.run (q95.run i))⟩) q96 q100 :); have q104 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Subtype ρ.2) _ _ q99 :); have q105 := (@Transfer.Prog.fits q95.stage ({ ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type u_1) × (ρ.2 → Prop)) × ρ.1.2 // ρ.1.2 ρ.2 }) (fun ρ => Subtype ρ.1.1.2) (fun ρ => ⟨ρ.1.2, ρ.2⟩) (Transfer.Prog.assumeProof
        ((ρ : (ρ : (_ : PUnit.{1}) × Type u_1) × (ρ.2 → Prop)) × ρ.1.2) (fun ρ => ρ.1.2 ρ.2) (x ∈ p) q102 h) (ISub p) (fun i => ⟨⟨⟨⟨PUnit.unit, q77 (q79.run (q85.run (q95.run i)))⟩, q86 (q95.run i)⟩, q80 (q85.run
        (q95.run i))⟩, q96 i⟩) q103 q104 :); (Transfer.doneBase q95.stage _ q105 :) :); (Transfer.dischargeProof _ _ _ h _ q94 q106 :) :); (Transfer.discharge _ _ (IPred A) _ _ q84 q107 :) :); (Transfer.discharge _ _ _ _ _ q78 q108 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q76 (Type (u_1 + 1)) (Type u_1)) q109 :)
      have q129 := fun (q1 : ShelfModel.Stage) => have q127 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 A q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ A _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q6 _ (fun i => Prop) q5 (@Transfer.tr_std q1 Type Prop) :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :);
        have q126 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) → Prop) (q11 : Rep q9.stage p q10) => have q124 := (fun (q12 : Reidx q9.stage) (q13 : (i : ShelfModel.Sample) → q2 (q9.run (q12.run i)))
        (q14 : Rep q12.stage x q13) => have q43 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ A _ (fun i => q2 (q9.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q9) q12) :);
        have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q6 _ (fun i => Prop) q43 (@Transfer.tr_std q12.stage Type Prop) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q26 _ p _
        (fun i => q10 (q12.run i)) q44 (Rep.reidx q11 q12) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ x _ q13 q45 q14 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q42) _ q46 :);
        have q48 := (Transfer.Prog.models_push _ (fun ρ => Prop) q6 _ (ieval p x) _ (fun i => q10 (q12.run i) (q13 i)) (@Transfer.Prog.models_empty q12.stage) q47 :); have q49 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q48 :);
        have q123 := (fun (q50 : Reidx q12.stage) (q51 : ∀ (i : ShelfModel.Sample), q10 (q12.run (q50.run i)) (q13 (q50.run i))) => have q112 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ A _ (fun i => q2 (q9.run (q12.run
        (q50.run i)))) (@Transfer.Prog.models_empty q50.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q12) q50) :); have q113 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred A) _ p _ (fun i => q10 (q12.run (q50.run i))) q112
        (Rep.reidx (Rep.reidx q11 q12) q50) :); have q114 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) A _ x _ (fun i => q13 (q50.run i)) q113 (Rep.reidx q14 q50) :); have q115 := (@Transfer.Prog.models_assumeProof q50.stage
        ((ρ : (ρ : (_ : PUnit.{1}) × Type u_1) × (ρ.2 → Prop)) × ρ.1.2) (fun ρ => ρ.1.2 ρ.2) (x ∈ p) q102 h (fun i => ⟨⟨⟨PUnit.unit, q2 (q9.run (q12.run (q50.run i)))⟩, q10 (q12.run (q50.run i))⟩, q13 (q50.run i)⟩) q51 q114 :);
        have q116 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q111) _ q115 :); have q117 := (@Transfer.Prog.models_push q50.stage ((ρ : (_ : PUnit.{1}) × Type u_1) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (ISub p) q101
        (isub x h) (fun i => ⟨⟨PUnit.unit, q2 (q9.run (q12.run (q50.run i)))⟩, q10 (q12.run (q50.run i))⟩) (fun (i : ShelfModel.Sample) => @Subtype.mk (q2 (q9.run (q12.run (q50.run i)))) (q10 (q12.run (q50.run i))) (q13 (q50.run i))
        ((@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u_1) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u_1) => ρ.2 → Prop) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u_1) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u_1) => ρ.2 → Prop) => ρ.1.2) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u_1) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u_1) => ρ.2 → Prop)
        fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u_1) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u_1) => ρ.2 → Prop) => ρ.1.2) => ρ.1.2 ρ.2) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Type u_1) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u_1) => ρ.2 → Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u_1) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u_1) => ρ.2 → Prop) =>
        ρ.1.2) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u_1) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u_1) => ρ.2 → Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type u_1) PUnit.unit (q2 (@Reidx.run q1 q9
        (@Reidx.run (@Reidx.stage q1 q9) q12 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q9) q12) q50 i))))) (q10 (@Reidx.run (@Reidx.stage q1 q9) q12 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q9) q12) q50 i)))) (q13 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q9) q12) q50 i))) (q51 i)).2)) q113 q116 :); have q118 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q75) _ q117 :); have q119 := (Transfer.tr_eq _ _ (ival (isub x h)) _ _ _ q118
        (Rep.reidx q14 q50) :); have q121 := (fun (q120 : ShelfModel.Sample) => q0 _ (q51 q120) :); (Transfer.doneBase q50.stage _ (Transfer.finish _ _ q119 q121) :) :); (Transfer.dischargeProof _ _ _ h _ q49 q123 :) :);
        (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q9) q124 :) :); (Transfer.discharge _ _ (IPred A) _ _ q8 q126 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q127 :)
      exact Transfer.doneClose _ _ q129); clear A p ival_isub x h; intro A p x h)
  rfl

def subEquiv (p : IPred A) : {x : A // x ∈ p} ≃ (ISub p) where
  toFun x := isub _ x.2
  invFun y := ⟨_, ival_mem y⟩
  left_inv _ := Subtype.ext (ival_isub ..)
  right_inv _ := ival_inj (ival_isub ..)

end


def HFin (n : ℕˢ) : Obj := Transfer.Prog.readType ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n)
def hval {n : ℕˢ} (x : HFin n) : ℕˢ := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin (delta% ρ.2)) (fun ρ => ℕ) (fun ρ => (delta% ρ.2).val) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin (delta% ρ.2)) (HFin n)
  (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) x) (fixed ℕ) (by
                                           (set_option backward.isDefEq.respectTransparency false in
                                            have q15 := fun (q1 : ShelfModel.Stage) => have q13 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                                              (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q12 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → Fin (q2
                                              (q6.run i))) (q8 : Rep q6.stage x q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage)
                                              (Rep.reidx q3 q6) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ x _ q7 q9 q8 :); have q11 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.val) _ (fixed ℕ) _ q10
                                              (@Transfer.tr_std q6.stage Type ℕ) :); (Transfer.doneBase q6.stage _ q11 :) :); (Transfer.discharge _ _ (HFin n) _ _ q5 q12 :) :);
                                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q13 :)
                                            exact Transfer.doneClose _ _ q15))

instance (n : ℕˢ) : HFinite (HFin n) := by (suffices q0 : ∀ (n : ℕ), Finite (Fin n) from (by
                                               set_option backward.isDefEq.respectTransparency false in
                                               have q12 := fun (q1 : ShelfModel.Stage) => have q10 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                                                 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                 (GermKit.U.standard Type) _ (HFin n) _ (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q6 :);
                                                 have q9 := (Transfer.finish _ _ (Transfer.tr_fact (IsHFinite (HFin n)) _ q7) (fun (q8 : ShelfModel.Sample) => q0 (q2 q8)) :); (Transfer.doneBase q1 _ q9 :) :);
                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q10 :)
                                               exact Transfer.doneClose _ _ q12); clear n; intro n); infer_instance

@[simp] theorem hcard_hFin (n : ℕˢ) : hcard (HFin n) = n := by
  (suffices q0 : ∀ (n : ℕ), Nat.card (Fin n) = n from (by
      set_option backward.isDefEq.respectTransparency false in
      have q11 := fun (q4 : ShelfModel.Stage) => have q9 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q4 (HFin n) q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin n) _ q5
        (@Transfer.Prog.models_empty q4) q6 :); have q8 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Nat.card ρ.2) _ (fixed ℕ) _ q7 (@Transfer.tr_std q4 Type ℕ) :); (Transfer.doneBase q4 _ q8 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 (Type 1) Type) q9 :)
      have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin n) _ (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q13 :);
        have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q11) _ q14 :); have q17 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (hcard (HFin n)) _ _ _ q15 q3) (fun (q16 : ShelfModel.Sample) => q0 (q2 q16)) :);
        (Transfer.doneBase q1 _ q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q18 :)
      exact Transfer.doneClose _ _ q20); clear n; intro n)
  simp

section
variable {A : Obj.{u}}

def DArr (B : A ⟶ᵢ fixed (Type v)) : Obj := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Type u) × ((delta% ρ.2) → Type v)) (fun ρ => (x : (delta% (delta% ρ.1).2)) → (delta% ρ.2) x) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ =>
  (delta% ρ.2) → Type v) (Arr A (fixed (Type v))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty A) B)

variable {B : A ⟶ᵢ fixed (Type v)}

def deval (f : DArr B) (x : A) : B x := Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type u) × ((delta% ρ.2) → Type v)) × ((x : (delta% (delta% ρ.1).2)) → (delta% ρ.2) x)) × (delta% (delta% (delta% ρ.1).1).2)) (fun ρ =>
  (delta% (delta% (delta% ρ.1).1).2) (delta% ρ.2)) (fun ρ => (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × ((delta% ρ.2) → Type v)) × ((x : (delta% (delta% ρ.1).2)) → (delta% ρ.2) x))
  (fun ρ => (delta% (delta% (delta% ρ.1).1).2)) A (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type u) × ((delta% ρ.2) → Type v)) (fun ρ => (x : (delta% (delta% ρ.1).2)) → (delta% ρ.2) x) (DArr B) (Transfer.Prog.push
  ((_ : PUnit.{1}) × Type u) (fun ρ => (delta% ρ.2) → Type v) (Arr A (fixed (Type v))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty A) B) f) x) (ieval B x) (by
                                            (set_option backward.isDefEq.respectTransparency false in
                                             let q10 := Arr A (fixed (Type v))
                                             have q50 := fun (q24 : ShelfModel.Stage) => have q27 := (@Transfer.tr_std q24 (Type (v + 2)) (Type (v + 1)) :); have q48 := (fun (q25 : ShelfModel.Sample → Type u) (q26 : Rep q24 A q25) =>
                                               have q30 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ q25 (@Transfer.Prog.models_empty q24) q26 :); have q47 := (fun (q28 : ShelfModel.Sample → Type
                                               (v + 1)) (q29 : Rep q24 (fixed (Type v)) q28) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ (fixed (Type v)) _ q28 q30 q29 :);
                                               have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q31 :); have q46 := (fun (q33 : Reidx q24) (q34 : (i : ShelfModel.Sample) → q25 (q33.run i) → q28 (q33.run i))
                                               (q35 : Rep q33.stage B q34) => have q44 := (fun (q36 : Reidx q33.stage) (q37 : (i : ShelfModel.Sample) → q25 (q33.run (q36.run i))) (q38 : Rep q36.stage x q37) =>
                                               have q39 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q25 (q33.run (q36.run i))) (@Transfer.Prog.models_empty q36.stage) (Rep.reidx
                                               (Rep.reidx q26 q33) q36) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ (fixed (Type v)) _ (fun i => q28 (q33.run (q36.run i))) q39
                                               (Rep.reidx (Rep.reidx q29 q33) q36) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q10 _ B _ (fun i => q34 (q36.run i)) q40 (Rep.reidx q35 q36) :);
                                               have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ x _ q37 q41 q38 :); have q43 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) _ (fixed (Type v)) _ q42 (Rep.reidx
                                               (Rep.reidx q29 q33) q36) :); (Transfer.doneBase q36.stage _ q43 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q26 q33) q44 :) :); (Transfer.discharge _ _ q10 _ _ q32 q46 :) :);
                                               (Transfer.dischargeFixed _ _ _ _ _ q27 q47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24 (Type (u + 1)) (Type u)) q48 :)
                                             have q63 := fun (q1 : ShelfModel.Stage) => have q61 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 A q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
                                               (Type u)) _ A _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ (fixed (Type v)) _ (fun i =>
                                               Type v) q4 (@Transfer.tr_std q1 (Type (v + 1)) (Type v)) :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q60 := (fun (q7 : Reidx q1)
                                               (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → Type v) (q9 : Rep q7.stage B q8) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q2
                                               (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) q10 _ B _ q8 q11 q9 :);
                                               have q13 := (Transfer.Prog.rep_readType _ (fun ρ => (x : ρ.1.2) → ρ.2 x) _ _ q12 :); have q59 := (fun (q14 : Reidx q7.stage) (q15 : (i : ShelfModel.Sample) → (x : q2 (q7.run (q14.run i))) → q8
                                               (q14.run i) x) (q16 : Rep q14.stage f q15) => have q57 := (fun (q17 : Reidx q14.stage) (q18 : (i : ShelfModel.Sample) → q2 (q7.run (q14.run (q17.run i)))) (q19 : Rep q17.stage x q18) =>
                                               have q20 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q2 (q7.run (q14.run (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx
                                               (Rep.reidx (Rep.reidx q3 q7) q14) q17) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) q10 _ B _ (fun i => q8 (q14.run (q17.run i))) q20 (Rep.reidx
                                               (Rep.reidx q9 q14) q17) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => (x : ρ.1.2) → ρ.2 x) (DArr B) _ f _ (fun i => q15 (q17.run i)) q21 (Rep.reidx q16 q17) :);
                                               have q23 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ x _ q18 q22 q19 :); have q51 := (@Transfer.tr_std q17.stage (Type (v + 1)) (Type v) :); have q52 := (Transfer.Prog.models_push _
                                               (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ (fixed (Type v)) _ (fun i => Type v) q20 q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q10 _ B _
                                               (fun i => q8 (q14.run (q17.run i))) q52 (Rep.reidx (Rep.reidx q9 q14) q17) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ x _ q18 q53 q19 :);
                                               have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q50) _ q54 :); have q56 := (@Transfer.Prog.fits q17.stage
                                               ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) × ((x : ρ.1.2) → ρ.2 x)) × ρ.1.1.2) (fun ρ => ρ.1.1.2 ρ.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.push
                                               ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) × ((x : ρ.1.2) → ρ.2 x)) (fun ρ => ρ.1.1.2) A (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) (fun ρ =>
                                               (x : ρ.1.2) → ρ.2 x) (DArr B) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2 → Type v) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard
                                               (Type u)) Transfer.Prog.empty A) B) f) x) (ieval B x) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q7.run (q14.run (q17.run i)))⟩, q8 (q14.run (q17.run i))⟩, q15 (q17.run i)⟩, q18 i⟩) q23 q55 :);
                                               (Transfer.doneBase q17.stage _ q56 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q7) q14) q57 :) :); (Transfer.discharge _ _ (DArr B) _ _ q13 q59 :) :);
                                               (Transfer.discharge _ _ q10 _ _ q6 q60 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q61 :)
                                             exact Transfer.doneClose _ _ q63))

instance : CoeFun (DArr B) (fun _ => ∀ x, B x) := ⟨deval⟩

theorem darr_ext {f g : DArr B} : (∀ x, f x = g x) → f=g := by
  (suffices q0 : ∀ {A : Type u} {B : A → Type v} {f g : (x : A) → B x}, (∀ (x : A), f x = g x) → f = g from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard (Type u)
      let q6 := fixed (Type v)
      let q12 := Arr A q6
      let q84 := Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2 → Type v) q12 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) q4 Transfer.Prog.empty A) B
      have q152 := fun (q1 : ShelfModel.Stage) => have q150 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 A q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ A _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q7 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q6 _ (fun i => Type v) q5 (@Transfer.tr_std q1 (Type (v + 1)) (Type v)) :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q7 :); have q149 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) → Type v) (q11 : Rep q9.stage B q10) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ A _ (fun i => q2
        (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) q12 _ B _ q10 q13 q11 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ =>
        (x : ρ.1.2) → ρ.2 x) _ _ q14 :); have q148 := (fun (q16 : Reidx q9.stage) (q17 : (i : ShelfModel.Sample) → (x : q2 (q9.run (q16.run i))) → q10 (q16.run i) x) (q18 : Rep q16.stage f q17) => have q19 := (Transfer.Prog.models_push _
        (fun ρ => Type u) q4 _ A _ (fun i => q2 (q9.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q3 q9) q16) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) q12 _ B _ (fun i => q10
        (q16.run i)) q19 (Rep.reidx q11 q16) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => (x : ρ.1.2) → ρ.2 x) _ _ q20 :); have q147 := (fun (q22 : Reidx q16.stage) (q23 : (i : ShelfModel.Sample) → (x : q2 (q9.run (q16.run
        (q22.run i)))) → q10 (q16.run (q22.run i)) x) (q24 : Rep q22.stage g q23) => have q140 := (fun (q25 : Obj.El A) (q26 : Reidx q22.stage) (q27 : (i : ShelfModel.Sample) → q2 (q9.run (q16.run (q22.run (q26.run i)))))
        (q28 : Rep q26.stage q25 q27) => have q78 := (fun (q52 : ShelfModel.Stage) => have q55 := (@Transfer.tr_std q52 (Type (v + 2)) (Type (v + 1)) :); have q76 := (fun (q53 : ShelfModel.Sample → Type u) (q54 : Rep q52 A q53) =>
        have q58 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ A _ q53 (@Transfer.Prog.models_empty q52) q54 :); have q75 := (fun (q56 : ShelfModel.Sample → Type (v + 1)) (q57 : Rep q52 q6 q56) =>
        have q59 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q6 _ q56 q58 q57 :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q59 :); have q74 := (fun
        (q61 : Reidx q52) (q62 : (i : ShelfModel.Sample) → q53 (q61.run i) → q56 (q61.run i)) (q63 : Rep q61.stage B q62) => have q72 := (fun (q64 : Reidx q61.stage) (q65 : (i : ShelfModel.Sample) → q53 (q61.run (q64.run i)))
        (q66 : Rep q64.stage q25 q65) => have q67 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ A _ (fun i => q53 (q61.run (q64.run i))) (@Transfer.Prog.models_empty q64.stage) (Rep.reidx (Rep.reidx q54 q61) q64) :);
        have q68 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q6 _ (fun i => q56 (q61.run (q64.run i))) q67 (Rep.reidx (Rep.reidx q57 q61) q64) :); have q69 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.2 → ρ.2) q12 _ B _ (fun i => q62 (q64.run i)) q68 (Rep.reidx q63 q64) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ q25 _ q65 q69 q66 :); have q71 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.2)
        (fun ρ => ρ.1.2 ρ.2) _ q6 _ q70 (Rep.reidx (Rep.reidx q57 q61) q64) :); (Transfer.doneBase q64.stage _ q71 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q54 q61) q72 :) :); (Transfer.discharge _ _ q12 _ _ q60 q74 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ q55 q75 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q52 (Type (u + 1)) (Type u)) q76 :) :); have q92 := (fun (q29 : ShelfModel.Stage) => have q90 := (fun
        (q30 : ShelfModel.Sample → Type u) (q31 : Rep q29 A q30) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ A _ q30 (@Transfer.Prog.models_empty q29) q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type
        (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q6 _ (fun i => Type v) q32 (@Transfer.tr_std q29 (Type (v + 1)) (Type v)) :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q33 :); have q89 := (fun
        (q35 : Reidx q29) (q36 : (i : ShelfModel.Sample) → q30 (q35.run i) → Type v) (q37 : Rep q35.stage B q36) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ A _ (fun i => q30 (q35.run i))
        (@Transfer.Prog.models_empty q35.stage) (Rep.reidx q31 q35) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) q12 _ B _ q36 q38 q37 :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ =>
        (x : ρ.1.2) → ρ.2 x) _ _ q39 :); have q88 := (fun (q41 : Reidx q35.stage) (q42 : (i : ShelfModel.Sample) → (x : q30 (q35.run (q41.run i))) → q36 (q41.run i) x) (q43 : Rep q41.stage f q42) => have q86 := (fun (q44 : Reidx q41.stage)
        (q45 : (i : ShelfModel.Sample) → q30 (q35.run (q41.run (q44.run i)))) (q46 : Rep q44.stage q25 q45) => have q47 := (Rep.reidx (Rep.reidx (Rep.reidx q31 q35) q41) q44 :); have q48 := (Transfer.Prog.models_push _ (fun ρ =>
        Type u) q4 _ A _ (fun i => q30 (q35.run (q41.run (q44.run i)))) (@Transfer.Prog.models_empty q44.stage) q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) q12 _ B _ (fun i => q36 (q41.run (q44.run i))) q48
        (Rep.reidx (Rep.reidx q37 q41) q44) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => (x : ρ.1.2) → ρ.2 x) (DArr B) _ f _ (fun i => q42 (q44.run i)) q49 (Rep.reidx q43 q44) :); have q51 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) A _ q25 _ q45 q50 q46 :); have q79 := (@Transfer.tr_std q44.stage (Type (v + 1)) (Type v) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q6 _ (fun i =>
        Type v) q48 q79 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q12 _ B _ (fun i => q36 (q41.run (q44.run i))) q80 (Rep.reidx (Rep.reidx q37 q41) q44) :); have q82 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) A _ q25 _ q45 q81 q46 :); have q83 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q78) _ q82 :); have q85 := (@Transfer.Prog.fits q44.stage
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) × ((x : ρ.1.2) → ρ.2 x)) × ρ.1.1.2) (fun ρ => ρ.1.1.2 ρ.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) × ((x : ρ.1.2) → ρ.2 x)) (fun ρ => ρ.1.1.2) A (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) (fun ρ => (x : ρ.1.2) → ρ.2 x) (DArr B) q84 f) q25)
        (ieval B q25) (fun i => ⟨⟨⟨⟨PUnit.unit, q30 (q35.run (q41.run (q44.run i)))⟩, q36 (q41.run (q44.run i))⟩, q42 (q44.run i)⟩, q45 i⟩) q51 q83 :); (Transfer.doneBase q44.stage _ q85 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx
        (Rep.reidx q31 q35) q41) q86 :) :); (Transfer.discharge _ _ (DArr B) _ _ q40 q88 :) :); (Transfer.discharge _ _ q12 _ _ q34 q89 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29 (Type (u + 1)) (Type u)) q90 :) :);
        have q93 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q16) q22) q26 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ A _ (fun i => q2 (q9.run (q16.run (q22.run (q26.run i)))))
        (@Transfer.Prog.models_empty q26.stage) q93 :); have q95 := (Rep.reidx (Rep.reidx (Rep.reidx q11 q16) q22) q26 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) q12 _ B _ (fun i => q10 (q16.run (q22.run
        (q26.run i)))) q94 q95 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => (x : ρ.1.2) → ρ.2 x) (DArr B) _ f _ (fun i => q17 (q22.run (q26.run i))) q96 (Rep.reidx (@Rep.reidx _ _ _ f q17 q18 q22) q26) :);
        have q98 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ q25 _ q27 q97 q28 :); have q99 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q92) _ q98 :); have q135 := (fun (q100 : ShelfModel.Stage) =>
        have q133 := (fun (q101 : ShelfModel.Sample → Type u) (q102 : Rep q100 A q101) => have q103 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ A _ q101 (@Transfer.Prog.models_empty q100) q102 :);
        have q104 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q6 _ (fun i => Type v) q103 (@Transfer.tr_std q100 (Type (v + 1)) (Type v)) :); have q105 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q104 :); have q132 := (fun (q106 : Reidx q100) (q107 : (i : ShelfModel.Sample) → q101 (q106.run i) → Type v) (q108 : Rep q106.stage B q107) => have q109 := (Transfer.Prog.models_push _ (fun ρ =>
        Type u) q4 _ A _ (fun i => q101 (q106.run i)) (@Transfer.Prog.models_empty q106.stage) (Rep.reidx q102 q106) :); have q110 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) q12 _ B _ q107 q109 q108 :);
        have q111 := (Transfer.Prog.rep_readType _ (fun ρ => (x : ρ.1.2) → ρ.2 x) _ _ q110 :); have q131 := (fun (q112 : Reidx q106.stage) (q113 : (i : ShelfModel.Sample) → (x : q101 (q106.run (q112.run i))) → q107 (q112.run i) x)
        (q114 : Rep q112.stage g q113) => have q129 := (fun (q115 : Reidx q112.stage) (q116 : (i : ShelfModel.Sample) → q101 (q106.run (q112.run (q115.run i)))) (q117 : Rep q115.stage q25 q116) => have q118 := (Rep.reidx (Rep.reidx
        (Rep.reidx q102 q106) q112) q115 :); have q119 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ A _ (fun i => q101 (q106.run (q112.run (q115.run i)))) (@Transfer.Prog.models_empty q115.stage) q118 :);
        have q120 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) q12 _ B _ (fun i => q107 (q112.run (q115.run i))) q119 (Rep.reidx (Rep.reidx q108 q112) q115) :); have q121 := (Transfer.Prog.models_push _ (fun ρ =>
        (x : ρ.1.2) → ρ.2 x) (DArr B) _ g _ (fun i => q113 (q115.run i)) q120 (Rep.reidx q114 q115) :); have q122 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ q25 _ q116 q121 q117 :); have q123 := (@Transfer.tr_std q115.stage
        (Type (v + 1)) (Type v) :); have q124 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ q6 _ (fun i => Type v) q119 q123 :); have q125 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → ρ.2) q12 _ B _ (fun i => q107 (q112.run (q115.run i))) q124 (Rep.reidx (Rep.reidx q108 q112) q115) :); have q126 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ q25 _ q116 q125 q117 :);
        have q127 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q78) _ q126 :); have q128 := (@Transfer.Prog.fits q115.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) × ((x : ρ.1.2) → ρ.2 x)) × ρ.1.1.2)
        (fun ρ => ρ.1.1.2 ρ.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) × ((x : ρ.1.2) → ρ.2 x)) (fun ρ => ρ.1.1.2) A (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) (fun ρ => (x : ρ.1.2) → ρ.2 x) (DArr B) q84 g) q25) (ieval B q25) (fun i => ⟨⟨⟨⟨PUnit.unit, q101 (q106.run (q112.run (q115.run i)))⟩, q107 (q112.run (q115.run i))⟩, q113
        (q115.run i)⟩, q116 i⟩) q122 q127 :); (Transfer.doneBase q115.stage _ q128 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q102 q106) q112) q129 :) :); (Transfer.discharge _ _ (DArr B) _ _ q111 q131 :) :);
        (Transfer.discharge _ _ q12 _ _ q105 q132 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q100 (Type (u + 1)) (Type u)) q133 :) :); have q136 := (Transfer.Prog.models_push _ (fun ρ => (x : ρ.1.2) → ρ.2 x) (DArr B) _ g _
        (fun i => q23 (q26.run i)) q96 (@Rep.reidx _ _ _ g q23 q24 q26) :); have q137 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ q25 _ q27 q136 q28 :); have q138 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q135) _ q137 :); (Transfer.tr_eq _ _ (deval f q25) (deval g q25) _ _ q99 q138 :) :); have q141 := (@Transfer.tr_all q22.stage A (fun i => q2 (q9.run (q16.run (q22.run i)))) (fun x => deval f x = deval g x)
        (fun i x => q17 (q22.run i) x = q23 i x) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q16) q22) q140 :); have q142 := (Transfer.tr_arrow _ _ _ _ q141 (@Transfer.tr_eq _ _ _ f g _ q23 (@Rep.reidx _ _ _ f q17 q18 q22) q24) :);
        have q145 := (fun (q143 : ShelfModel.Sample) => @q0 (q2 (q9.run (q16.run (q22.run q143)))) (q10 (q16.run (q22.run q143))) (q17 (q22.run q143)) (q23 q143) :); (Transfer.doneBase q22.stage _ (Transfer.finish _ _ q142 q145) :) :);
        (Transfer.discharge _ _ (DArr B) _ _ q21 q147 :) :); (Transfer.discharge _ _ (DArr B) _ _ q15 q148 :) :); (Transfer.discharge _ _ q12 _ _ q8 q149 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q150 :)
      exact Transfer.doneClose _ _ q152); clear A B darr_ext f g; intro A B f g)
  exact fun h => funext h

end

instance (α : Type u) [Nonempty α] : Nonempty (Hy α) := by
  (suffices q0 : Nonempty α from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @Transfer.tr_std ShelfModel.Stage.first (Type u) α
      exact Transfer.finish _ _ (Transfer.tr_nonempty _ _ q1) (fun (q2 : ShelfModel.Sample) => q0)))
  infer_instance

def itransport (A B : Obj) (h : A=B) (x : A) : B := Transfer.Prog.read ((ρ : { ρ : (_ : (_ : PUnit.{1}) × Type _) × Type _ // (delta% (delta% ρ.1).2) = (delta% ρ.2) }) × (delta% (delta% (delta% ρ.1).1).2)) (fun
  (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type _) × Type _ // (delta% (delta% ρ.1).2) = (delta% ρ.2) }) × (delta% (delta% (delta% ρ.1).1).2)) => (delta% (delta% (delta% ρ.1).1).2)) (fun
  (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type _) × Type _ // (delta% (delta% ρ.1).2) = (delta% ρ.2) }) × (delta% (delta% (delta% ρ.1).1).2)) => cast (((fun hpb0 => (by
                                                        (set_option backward.isDefEq.respectTransparency false in
                                                         exact @Subtype.property ((_ : (_ : PUnit.{1}) × Type _) × Type _) (fun ρ =>
                                                           ρ.1.2 = ρ.2) hpb0.fst))) : ∀ (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type _) × Type _ // (delta% (delta% ρ.1).2) = (delta% ρ.2) }) × (delta% (delta% (delta% ρ.1).1).2)), (delta% (delta% (delta% (delta% ρ.1).1).1).2) = (delta% (delta% (delta% ρ.1).1).2)) ρ) (delta% ρ.2)) (Transfer.Prog.push { ρ : (_ : (_ : PUnit.{1}) × Type _) × Type _ // (delta% (delta% ρ.1).2) = (delta% ρ.2) } (fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type _) × Type _ // (delta% (delta% ρ.1).2) = (delta% ρ.2) }) => (delta% (delta% (delta% ρ.1).1).2)) A (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × Type _) × Type _) (fun (ρ : (_ : (_ : PUnit.{1}) × Type _) × Type _) => (delta% (delta% ρ.1).2) = (delta% ρ.2)) (A = B) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun (ρ : (_ : PUnit.{1}) × Type _) => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty A) B) h) x) B (by
                                                        (set_option backward.isDefEq.respectTransparency false in
                                                         have q23 := fun (q1 : ShelfModel.Stage) => have q21 := (fun (q2 : ShelfModel.Sample → Type _) (q3 : Rep q1 A q2) => have q19 := (fun (q4 : ShelfModel.Sample → Type _)
                                                           (q5 : Rep q1 B q4) => have q17 := (fun (q6 : Reidx q1) (q7 : ∀ (i : ShelfModel.Sample), q2 (q6.run i) = q4 (q6.run i)) => have q15 := (fun (q8 : Reidx q6.stage)
                                                           (q9 : (i : ShelfModel.Sample) → q2 (q6.run (q8.run i))) (q10 : Rep q8.stage x q9) => have q12 := (@Transfer.Prog.models_assumeProof q8.stage
                                                           ((_ : (_ : PUnit.{1}) × Type _) × Type _) (fun ρ => ρ.1.2 = ρ.2) (A = B) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ => Type _) (GermKit.U.standard (Type _))
                                                           (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty A) B) h (fun i => ⟨⟨PUnit.unit, q2 (q6.run (q8.run i))⟩, q4 (q6.run (q8.run i))⟩)
                                                           (fun (q11 : ShelfModel.Sample) => q7 (q8.run q11)) (@Transfer.Prog.models_push _ _ _ _ _ B _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ A _ _ (@Transfer.Prog.models_empty _)
                                                           (@Rep.reidx _ _ _ A _ (Rep.reidx q3 q6) q8)) (@Rep.reidx _ _ _ B _ (@Rep.reidx q1 _ _ B q4 q5 q6) q8)) :); have q13 := (Transfer.Prog.models_push _ (fun ρ =>
                                                           ρ.1.1.2) A _ x _ q9 q12 q10 :); have q14 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.2) (fun ρ => cast ρ.1.2 ρ.2) _ B _ q13 (Rep.reidx (Rep.reidx q5 q6) q8) :);
                                                           (Transfer.doneBase q8.stage _ q14 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q6) q15 :) :); (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_eq _ _ _ _ _ _ q3 q5) q17 :) :);
                                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (_ + 1)) (Type _)) q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (_ + 1)) (Type _)) q21 :)
                                                         exact Transfer.doneClose _ _ q23))

theorem itransport_eq (A B : Obj) (h : A=B) (x : A) :
    itransport A B h x = (h ▸ x : B) := by
  subst B
  change itransport A A rfl x = x
  (suffices q0 : ∀ (A : Type u_1) (capture : A = A) (x : A), cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, A⟩, A⟩, capture⟩, x⟩) x = x from (by
      set_option backward.isDefEq.respectTransparency false in
      let q21 := Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty A) A
      have q33 := fun (q9 : ShelfModel.Stage) => have q31 := (fun (q10 : ShelfModel.Sample → Type u_1) (q11 : Rep q9 A q10) => have q29 := (fun (q12 : ShelfModel.Sample → Type u_1) (q13 : Rep q9 A q12) => have q27 := (fun (q14 : Reidx q9)
        (q15 : ∀ (i : ShelfModel.Sample), q10 (q14.run i) = q12 (q14.run i)) => have q25 := (fun (q16 : Reidx q14.stage) (q17 : (i : ShelfModel.Sample) → q10 (q14.run (q16.run i))) (q18 : Rep q16.stage x q17) => have q20 := (fun
        (q19 : ShelfModel.Sample) => q15 (q16.run q19) :); have q22 := (@Transfer.Prog.models_assumeProof q16.stage ((_ : (_ : PUnit.{1}) × Type u_1) × Type u_1) (fun ρ => ρ.1.2 = ρ.2) (A = A) q21 (@rfl Obj A) (fun i => ⟨⟨PUnit.unit, q10
        (q14.run (q16.run i))⟩, q12 (q14.run (q16.run i))⟩) q20 (@Transfer.Prog.models_push _ _ _ _ _ A _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ A _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ A _
        (Rep.reidx q11 q14) q16)) (@Rep.reidx _ _ _ A _ (@Rep.reidx q9 _ _ A q12 q13 q14) q16)) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ x _ q17 q22 q18 :); have q24 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.2)
        (fun ρ => cast ρ.1.2 ρ.2) _ A _ q23 (Rep.reidx (Rep.reidx q13 q14) q16) :); (Transfer.doneBase q16.stage _ q24 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q11 q14) q25 :) :); (Transfer.dischargeProof _ _ _ (@rfl Obj A) _
        (Transfer.tr_eq _ _ _ _ _ _ q11 q13) q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9 (Type (u_1 + 1)) (Type u_1)) q29 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9 (Type (u_1 + 1)) (Type u_1)) q31 :)
      have q38 := @rfl Obj A
      have q49 := fun (q1 : ShelfModel.Stage) => have q47 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 A q2) => have q45 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) => have q43 := (fun
        (q6 : Reidx q4.stage) (q7 : (i : ShelfModel.Sample) → q2 (q4.run (q6.run i))) (q8 : Rep q6.stage x q7) => have q35 := (@Transfer.Prog.models_assumeProof q6.stage ((_ : (_ : PUnit.{1}) × Type u_1) × Type u_1) (fun ρ => ρ.1.2 = ρ.2)
        (A = A) q21 (@rfl Obj A) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q6.run i))⟩, q2 (q4.run (q6.run i))⟩) (fun (q34 : ShelfModel.Sample) => q5 (q6.run q34)) (@Transfer.Prog.models_push _ _ _ _ _ A _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ A _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ A _ (Rep.reidx q3 q4) q6)) (@Rep.reidx _ _ _ A _ (Rep.reidx q3 q4) q6)) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ x _ q7 q35 q8 :);
        have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q33) _ q36 :); have q39 := (Transfer.tr_eq _ _ (itransport A A q38 x) _ _ _ q37 q8 :); have q41 := (fun (q40 : ShelfModel.Sample) => q0 _ (q5 (q6.run q40))
        (q7 q40) :); (Transfer.doneBase q6.stage _ (Transfer.finish _ _ q39 q41) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q4) q43 :) :); (Transfer.dischargeProof _ _ _ (id (@rfl Obj A)) _
        (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q47 :)
      exact Transfer.doneClose _ _ q49); clear A x; intro A capture x)
  rfl


open Classical in
def icond {A : Obj} (p : Hy Prop) (x y : A) : A := Transfer.Prog.read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type _) × Prop) × (delta% (delta% ρ.1).2)) × (delta% (delta% (delta% ρ.1).1).2)) (fun ρ =>
  (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (fun ρ => if (delta% (delta% (delta% ρ.1).1).2) then (delta% (delta% ρ.1).2) else (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type _) × Prop) × (delta% (delta% ρ.1).2))
  (fun ρ => (delta% (delta% (delta% ρ.1).1).2)) A (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type _) × Prop) (fun ρ => (delta% (delta% ρ.1).2)) A (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ => Prop) (fixed Prop)
  (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty A) p) x) y) A (by
                                                       (set_option backward.isDefEq.respectTransparency false in
                                                        have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → Prop) (q3 : Rep q1 p q2) => have q20 := (fun (q4 : ShelfModel.Sample → Type _)
                                                          (q5 : Rep q1 A q4) => have q19 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → q4 (q6.run i)) (q8 : Rep q6.stage x q7) => have q17 := (fun (q9 : Reidx q6.stage)
                                                          (q10 : (i : ShelfModel.Sample) → q4 (q6.run (q9.run i))) (q11 : Rep q9.stage y q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ A _
                                                          (fun i => q4 (q6.run (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q5 q6) q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Prop)
                                                          (fixed Prop) _ p _ (fun i => q2 (q6.run (q9.run i))) q12 (Rep.reidx (Rep.reidx q3 q6) q9) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) A _ x _ (fun i => q7
                                                          (q9.run i)) q13 (Rep.reidx q8 q9) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ y _ q10 q14 q11 :); have q16 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.1.2)
                                                          (fun ρ => if ρ.1.1.2 then ρ.1.2 else ρ.2) _ A _ q15 (Rep.reidx (Rep.reidx q5 q6) q9) :); (Transfer.doneBase q9.stage _ q16 :) :); (Transfer.discharge _ _ _ _ _
                                                          (Rep.reidx q5 q6) q17 :) :); (Transfer.discharge _ _ _ _ _ q5 q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (_ + 1)) (Type _)) q20 :) :);
                                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Prop) q22 :)
                                                        exact Transfer.doneClose _ _ q24))

theorem ite_internal {A : Obj} (p : Prop) [Decidable p] (x y : A) :
    (if p then x else y) = icond (truthData p) x y := by
  change _ = icond (std p) x y
  split
  · rename_i h
    (suffices q0 : ∀ {x7 : Type u_1}, ∀ (x8 : x7), ∀ (x9 : x7), @Eq x7 x8 (@ite x7 p (Classical.propDecidable p) x8 x9) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q33 := fun (q10 : ShelfModel.Stage) => have q31 := (fun (q11 : ShelfModel.Sample → Prop) (q12 : Rep q10 (std p) q11) => have q29 := (fun (q13 : ShelfModel.Sample → Type u_1) (q14 : Rep q10 A q13) => have q28 := (fun
          (q15 : Reidx q10) (q16 : (i : ShelfModel.Sample) → q13 (q15.run i)) (q17 : Rep q15.stage x q16) => have q26 := (fun (q18 : Reidx q15.stage) (q19 : (i : ShelfModel.Sample) → q13 (q15.run (q18.run i))) (q20 : Rep q18.stage y q19) =>
          have q21 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ A _ (fun i => q13 (q15.run (q18.run i))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx q14 q15) q18) :);
          have q22 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (std p) _ (fun i => q11 (q15.run (q18.run i))) q21 (Rep.reidx (Rep.reidx q12 q15) q18) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) A _ x _
          (fun i => q16 (q18.run i)) q22 (Rep.reidx q17 q18) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ y _ q19 q23 q20 :); have q25 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.1.2) (fun
          (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Prop) × ρ.1.2) × ρ.1.1.2) => @ite ρ.1.1.1.2 ρ.1.1.2 (Classical.propDecidable ρ.1.1.2) ρ.1.2 ρ.2) _ A _ q24 (Rep.reidx (Rep.reidx q14 q15) q18) :);
          (Transfer.doneBase q18.stage _ q25 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q14 q15) q26 :) :); (Transfer.discharge _ _ _ _ _ q14 q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 (Type (u_1 + 1))
          (Type u_1)) q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 Type Prop) q31 :)
        have q49 := fun (q1 : ShelfModel.Stage) => have q47 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 A q2) => have q46 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → q2 (q4.run i)) (q6 : Rep q4.stage x q5) =>
          have q44 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → q2 (q4.run (q7.run i))) (q9 : Rep q7.stage y q8) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ A _
          (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (std p) _ (fun i => p) q34
          (@Transfer.tr_std q7.stage Prop p) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) A _ x _ (fun i => q5 (q7.run i)) q35 (Rep.reidx q6 q7) :); have q37 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.1.2) A _ y _ q8 q36 q9 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q33) _ q37 :); have q39 := (Transfer.tr_eq _ _ _ (icond (std p) x y) _ _ (Rep.reidx q6 q7) q38 :); have q42 := (fun
          (q40 : ShelfModel.Sample) => @q0 (q2 (q4.run (q7.run q40))) (q5 (q7.run q40)) (q8 q40) :); (Transfer.doneBase q7.stage _ (Transfer.finish _ _ q39 q42) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q4) q44 :) :);
          (Transfer.discharge _ _ _ _ _ q3 q46 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q47 :)
        exact Transfer.doneClose _ _ q49); clear A x y; intro A x y)
    exact (if_pos h).symm
  · rename_i h
    (suffices q0 : ∀ {x7 : Type u_1}, ∀ (x8 : x7), ∀ (x9 : x7), @Eq x7 x8 (@ite x7 p (Classical.propDecidable p) x9 x8) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q33 := fun (q10 : ShelfModel.Stage) => have q31 := (fun (q11 : ShelfModel.Sample → Prop) (q12 : Rep q10 (std p) q11) => have q29 := (fun (q13 : ShelfModel.Sample → Type u_1) (q14 : Rep q10 A q13) => have q28 := (fun
          (q15 : Reidx q10) (q16 : (i : ShelfModel.Sample) → q13 (q15.run i)) (q17 : Rep q15.stage x q16) => have q26 := (fun (q18 : Reidx q15.stage) (q19 : (i : ShelfModel.Sample) → q13 (q15.run (q18.run i))) (q20 : Rep q18.stage y q19) =>
          have q21 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ A _ (fun i => q13 (q15.run (q18.run i))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx q14 q15) q18) :);
          have q22 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (std p) _ (fun i => q11 (q15.run (q18.run i))) q21 (Rep.reidx (Rep.reidx q12 q15) q18) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) A _ x _
          (fun i => q16 (q18.run i)) q22 (Rep.reidx q17 q18) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ y _ q19 q23 q20 :); have q25 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.1.2) (fun
          (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Prop) × ρ.1.2) × ρ.1.1.2) => @ite ρ.1.1.1.2 ρ.1.1.2 (Classical.propDecidable ρ.1.1.2) ρ.1.2 ρ.2) _ A _ q24 (Rep.reidx (Rep.reidx q14 q15) q18) :);
          (Transfer.doneBase q18.stage _ q25 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q14 q15) q26 :) :); (Transfer.discharge _ _ _ _ _ q14 q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 (Type (u_1 + 1))
          (Type u_1)) q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 Type Prop) q31 :)
        have q49 := fun (q1 : ShelfModel.Stage) => have q47 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 A q2) => have q46 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → q2 (q4.run i)) (q6 : Rep q4.stage y q5) =>
          have q44 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → q2 (q4.run (q7.run i))) (q9 : Rep q7.stage x q8) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ A _
          (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (std p) _ (fun i => p) q34
          (@Transfer.tr_std q7.stage Prop p) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) A _ x _ q8 q35 q9 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ y _ (fun i => q5 (q7.run i)) q36
          (Rep.reidx q6 q7) :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q33) _ q37 :); have q39 := (Transfer.tr_eq _ _ _ (icond (std p) x y) _ _ (Rep.reidx q6 q7) q38 :); have q42 := (fun
          (q40 : ShelfModel.Sample) => @q0 (q2 (q4.run (q7.run q40))) (q5 (q7.run q40)) (q8 q40) :); (Transfer.doneBase q7.stage _ (Transfer.finish _ _ q39 q42) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q4) q44 :) :);
          (Transfer.discharge _ _ _ _ _ q3 q46 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q47 :)
        exact Transfer.doneClose _ _ q49); clear A x y; intro A y x)
    exact (if_neg h).symm

end OAI.NumberTheory.RankCircuits.NSA
