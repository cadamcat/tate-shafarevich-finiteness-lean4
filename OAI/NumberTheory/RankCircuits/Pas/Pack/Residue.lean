-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
import OAI.NumberTheory.RankCircuits.NSA.RSum
public import OAI.NumberTheory.RankCircuits.NSA.MeasureOps
public import OAI.NumberTheory.RankCircuits.Pas.Pack.Quant
import Mathlib.Analysis.SpecialFunctions.Log.Base
public import OAI.NumberTheory.RankCircuits.NSA.Analytic
public import OAI.NumberTheory.RankCircuits.NSA.REval
public import OAI.NumberTheory.RankCircuits.HPerm

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth

/-- Log-cardinality budget for packing at scale z. -/
def PackLog {g : Scale} (z : g.R) (A : Obj.{0}) : Prop :=
  hlog (hcard A) ≼ₐ[z.val] 1

variable {A I : Obj.{0}}

def hsplice (p : A ⟶ᵢ fixed Bool) (f g : A ⟶ᵢ I) :
    A ⟶ᵢ I := Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ((delta% (delta% ρ.1).2) → Bool)) × ((delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% ρ.1).2))) × ((delta% (delta% (delta% (delta% ρ.1).1).1).2) → (delta% (delta% (delta% ρ.1).1).2)))
      (fun ρ => (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) → (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (fun ρ => splice (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
      ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ((delta% (delta% ρ.1).2) → Bool)) × ((delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% ρ.1).2))) (fun ρ =>
      (delta% (delta% (delta% (delta% ρ.1).1).1).2) → (delta% (delta% (delta% ρ.1).1).2)) (Arr A I) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ((delta% (delta% ρ.1).2) → Bool)) (fun ρ =>
      (delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% ρ.1).2)) (Arr A I) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => (delta% (delta% ρ.1).2) → Bool) (Arr A (fixed Bool)) (Transfer.Prog.push
      ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) I) p) f) g) (Arr A I) (by
                  (set_option backward.isDefEq.respectTransparency false in
                   let q4 := GermKit.U.standard Type
                   let q19 := Arr A I
                   have q41 := fun (q1 : ShelfModel.Stage) => have q39 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                     have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Bool) _ (fun i => Bool) q5 (@Transfer.tr_std q1 Type Bool) :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :);
                     have q37 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → q2 (q8.run i) → Bool) (q10 : Rep q8.stage p q9) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q8.run i))
                     (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :); have q35 := (fun (q11 : ShelfModel.Sample → Type) (q12 : Rep q8.stage I q11) => have q14 := (Transfer.Prog.models_push _ (fun ρ =>
                     Type) q4 _ I _ q11 q13 q12 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q14 :); have q34 := (fun (q16 : Reidx q8.stage) (q17 : (i : ShelfModel.Sample) → q2 (q8.run (q16.run i)) → q11
                     (q16.run i)) (q18 : Rep q16.stage f q17) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q8.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx
                     (Rep.reidx q3 q8) q16) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q11 (q16.run i)) q20 (Rep.reidx q12 q16) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ =>
                     ρ.1.2 → ρ.2) _ _ q21 :); have q33 := (fun (q23 : Reidx q16.stage) (q24 : (i : ShelfModel.Sample) → q2 (q8.run (q16.run (q23.run i))) → q11 (q16.run (q23.run i))) (q25 : Rep q23.stage g q24) =>
                     have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q8.run (q16.run (q23.run i)))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q16) q23) :);
                     have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q11 (q16.run (q23.run i))) q26 (Rep.reidx (Rep.reidx q12 q16) q23) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Bool) (Arr A
                     (fixed Bool)) _ p _ (fun i => q9 (q16.run (q23.run i))) q27 (Rep.reidx (Rep.reidx q10 q16) q23) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.1.2) q19 _ f _ (fun i => q17 (q23.run i)) q28
                     (@Rep.reidx _ q19 _ f q17 q18 q23) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) q19 _ g _ q24 q29 q25 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q27 :);
                     have q32 := (@Transfer.Prog.fits q23.stage ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → Bool)) × (ρ.1.1.2 → ρ.1.2)) × (ρ.1.1.1.2 → ρ.1.1.2)) (fun ρ => ρ.1.1.1.1.2 → ρ.1.1.1.2) (fun ρ =>
                     splice ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → Bool)) × (ρ.1.1.2 → ρ.1.2)) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) q19 (Transfer.Prog.push
                     ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → Bool)) (fun ρ => ρ.1.1.2 → ρ.1.2) q19 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → Bool) (Arr A (fixed Bool)) (Transfer.Prog.push
                     ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty A) I) p) f) g) q19 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q8.run (q16.run (q23.run i)))⟩, q11 (q16.run
                     (q23.run i))⟩, q9 (q16.run (q23.run i))⟩, q17 (q23.run i)⟩, q24 i⟩) q30 q31 :); (Transfer.doneBase q23.stage _ q32 :) :); (Transfer.discharge _ _ q19 _ _ q22 q33 :) :); (Transfer.discharge _ _ q19 _ _ q15 q34 :) :);
                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8.stage (Type 1) Type) q35 :) :); (Transfer.discharge _ _ (Arr A (fixed Bool)) _ _ q7 q37 :) :);
                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q39 :)
                   exact Transfer.doneClose _ _ q41))

def hrotate (σ : HPerm A) (f : A ⟶ᵢ I) :
    A ⟶ᵢ I := Transfer.Prog.read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ((delta% (delta% ρ.1).2) → (delta% ρ.2))) × ((delta% (delta% (delta% ρ.1).1).2) ≃ (delta% (delta% (delta% ρ.1).1).2))) (fun ρ =>
      (delta% (delta% (delta% (delta% ρ.1).1).1).2) → (delta% (delta% (delta% ρ.1).1).2)) (fun ρ a => (delta% (delta% ρ.1).2) (DFunLike.coe (delta% ρ.2) a)) (Transfer.Prog.push
      ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ((delta% (delta% ρ.1).2) → (delta% ρ.2))) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) ≃ (delta% (delta% (delta% ρ.1).1).2)) (HPerm A) (Transfer.Prog.push
      ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => (delta% (delta% ρ.1).2) → (delta% ρ.2)) (Arr A I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
      (GermKit.U.standard Type) Transfer.Prog.empty A) I) f) σ) (Arr A I) (by
                  (set_option backward.isDefEq.respectTransparency false in
                   have q30 := fun (q1 : ShelfModel.Stage) => have q28 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ q2
                     (@Transfer.Prog.models_empty q1) q3 :); have q26 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 I q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q4 q6 q5 :);
                     have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q25 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) → q4 (q9.run i)) (q11 : Rep q9.stage f q10) =>
                     have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q13 := (Transfer.Prog.models_push _
                     (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q9.run i)) q12 (Rep.reidx q3 q9) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q13 :); have q24 := (fun (q15 : Reidx q9.stage)
                     (q16 : (i : ShelfModel.Sample) → q2 (q9.run (q15.run i)) ≃ q2 (q9.run (q15.run i))) (q17 : Rep q15.stage σ q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2
                     (q9.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q9) q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q4 (q9.run
                     (q15.run i))) q18 (Rep.reidx (Rep.reidx q5 q9) q15) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr A I) _ f _ (fun i => q10 (q15.run i)) q19 (Rep.reidx q11 q15) :);
                     have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 ≃ ρ.1.1.2) (HPerm A) _ σ _ q16 q20 q17 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :);
                     have q23 := (@Transfer.Prog.fits q15.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × (ρ.1.1.2 ≃ ρ.1.1.2)) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (fun ρ a => ρ.1.2 (DFunLike.coe ρ.2 a))
                     (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2 ≃ ρ.1.1.2) (HPerm A) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr A I)
                     (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) I) f) σ) (Arr A I) (fun i =>
                     ⟨⟨⟨⟨PUnit.unit, q2 (q9.run (q15.run i))⟩, q4 (q9.run (q15.run i))⟩, q10 (q15.run i)⟩, q16 i⟩) q21 q22 :); (Transfer.doneBase q15.stage _ q23 :) :); (Transfer.discharge _ _ (HPerm A) _ _ q14 q24 :) :);
                     (Transfer.discharge _ _ (Arr A I) _ _ q8 q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q28 :)
                   exact Transfer.doneClose _ _ q30))


lemma hsplice_apply (p : A ⟶ᵢ fixed Bool) (f g : A ⟶ᵢ I) (a : A) :
    hsplice p f g a = if p a = std true then g a else f a := by
  (suffices q0 : ∀ {x7 : Type}, ∀ {x8 : Type}, ∀ (x9 : x8 → Bool), ∀ (x10 : x8 → x7), ∀ (x11 : x8 → x7), ∀ (x12 : x8), @Eq x7 (splice x9 x10 x11 x12) (@ite x7 (x9 x12 = true) (Classical.propDecidable (x9 x12 = true)) (x11 x12)
     (x10 x12)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q12 := Arr A (fixed Bool)
      let q19 := Arr A I
      have q67 := fun (q29 : ShelfModel.Stage) => have q65 := (fun (q30 : ShelfModel.Sample → Type) (q31 : Rep q29 A q30) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ q30
        (@Transfer.Prog.models_empty q29) q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Bool) _ (fun i => Bool) q32 (@Transfer.tr_std q29 Type Bool) :);
        have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q33 :); have q64 := (fun (q35 : Reidx q29) (q36 : (i : ShelfModel.Sample) → q30 (q35.run i) → Bool) (q37 : Rep q35.stage p q36) =>
        have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q30 (q35.run i)) (@Transfer.Prog.models_empty q35.stage) (Rep.reidx q31 q35) :); have q62 := (fun (q38 : ShelfModel.Sample → Type)
        (q39 : Rep q35.stage I q38) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q38 q40 q39 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q41 :); have q61 := (fun
        (q43 : Reidx q35.stage) (q44 : (i : ShelfModel.Sample) → q30 (q35.run (q43.run i)) → q38 (q43.run i)) (q45 : Rep q43.stage f q44) => have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i =>
        q30 (q35.run (q43.run i))) (@Transfer.Prog.models_empty q43.stage) (Rep.reidx (Rep.reidx q31 q35) q43) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q38 (q43.run i)) q46
        (Rep.reidx q39 q43) :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q47 :); have q60 := (fun (q49 : Reidx q43.stage) (q50 : (i : ShelfModel.Sample) → q30 (q35.run (q43.run (q49.run i))) → q38 (q43.run
        (q49.run i))) (q51 : Rep q49.stage g q50) => have q52 := (Rep.reidx (Rep.reidx (Rep.reidx q31 q35) q43) q49 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q30 (q35.run (q43.run
        (q49.run i)))) (@Transfer.Prog.models_empty q49.stage) q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q38 (q43.run (q49.run i))) q53 (Rep.reidx (Rep.reidx q39 q43) q49) :);
        have q55 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Bool) q12 _ p _ (fun i => q36 (q43.run (q49.run i))) q54 (Rep.reidx (Rep.reidx q37 q43) q49) :); have q56 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2 → ρ.1.2) q19 _ f _ (fun i => q44 (q49.run i)) q55 (@Rep.reidx _ q19 _ f q44 q45 q49) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) q19 _ g _ q50 q56 q51 :);
        have q58 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q54 :); have q59 := (@Transfer.Prog.fits q49.stage
        ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → Bool)) × (ρ.1.1.2 → ρ.1.2)) × (ρ.1.1.1.2 → ρ.1.1.2)) (fun ρ => ρ.1.1.1.1.2 → ρ.1.1.1.2) (fun ρ => splice ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → Bool)) × (ρ.1.1.2 → ρ.1.2)) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) q19 (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → Bool)) (fun ρ =>
        ρ.1.1.2 → ρ.1.2) q19 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → Bool) q12 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) I) p) f) g) q19 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q30 (q35.run (q43.run (q49.run i)))⟩, q38 (q43.run (q49.run i))⟩, q36 (q43.run
        (q49.run i))⟩, q44 (q49.run i)⟩, q50 i⟩) q57 q58 :); (Transfer.doneBase q49.stage _ q59 :) :); (Transfer.discharge _ _ q19 _ _ q48 q60 :) :); (Transfer.discharge _ _ q19 _ _ q42 q61 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q35.stage (Type 1) Type) q62 :) :); (Transfer.discharge _ _ q12 _ _ q34 q64 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29 (Type 1) Type) q65 :)
      have q80 := @ite_internal I (ieval p a = std true) (LinearOrder.toDecidableEq (ieval p a) (std true)) (ieval g a) (ieval f a)
      have q81 := @icond._proof_1 I (truthData (ieval p a = std true)) (ieval g a) (ieval f a)
      have q113 := fun (q1 : ShelfModel.Stage) => have q111 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q109 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 A q4) => have q6 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ A _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Bool) _ (fun i => Bool) q6
        (@Transfer.tr_std q1 Type Bool) :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q108 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q4 (q9.run i) → Bool) (q11 : Rep q9.stage p q10) =>
        have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q4 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q5 q9) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ I _ (fun i => q2 (q9.run i)) q13 (Rep.reidx q3 q9) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q14 :); have q107 := (fun (q16 : Reidx q9.stage)
        (q17 : (i : ShelfModel.Sample) → q4 (q9.run (q16.run i)) → q2 (q9.run (q16.run i))) (q18 : Rep q16.stage f q17) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q4 (q9.run
        (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q5 q9) q16) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q9.run (q16.run i))) q20 (Rep.reidx
        (Rep.reidx q3 q9) q16) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q21 :); have q106 := (fun (q23 : Reidx q16.stage) (q24 : (i : ShelfModel.Sample) → q4 (q9.run (q16.run (q23.run i))) → q2 (q9.run
        (q16.run (q23.run i)))) (q25 : Rep q23.stage g q24) => have q104 := (fun (q26 : Reidx q23.stage) (q27 : (i : ShelfModel.Sample) → q4 (q9.run (q16.run (q23.run (q26.run i))))) (q28 : Rep q26.stage a q27) => have q68 := (Rep.reidx
        (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q16) q23) q26 :); have q69 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q16) q23) q26 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _
        (fun i => q4 (q9.run (q16.run (q23.run (q26.run i))))) (@Transfer.Prog.models_empty q26.stage) q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q9.run (q16.run (q23.run
        (q26.run i))))) q70 q68 :); have q72 := (Rep.reidx (Rep.reidx (Rep.reidx q11 q16) q23) q26 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Bool) q12 _ p _ (fun i => q10 (q16.run (q23.run (q26.run i)))) q71 q72 :);
        have q74 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.1.2) q19 _ f _ (fun i => q17 (q23.run (q26.run i))) q73 (@Rep.reidx _ q19 _ f _ (@Rep.reidx _ q19 _ f q17 q18 q23) q26) :); have q75 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) q19 _ g _ (fun i => q24 (q26.run i)) q74 (@Rep.reidx _ q19 _ g q24 q25 q26) :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q67) _ q75 :);
        have q77 := (@Transfer.Prog.models_push q26.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q19 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) I) (hsplice p f g) (fun i => ⟨⟨PUnit.unit, q4 (q9.run (q16.run (q23.run (q26.run i))))⟩, q2 (q9.run (q16.run (q23.run (q26.run i))))⟩)
        (fun i => splice (q10 (q16.run (q23.run (q26.run i)))) (q17 (q23.run (q26.run i))) (q24 (q26.run i))) q71 q76 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ a _ q27 q77 q28 :);
        have q79 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A I (hsplice p f g) a) _ q78 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Bool) _ (fun i => Bool) q70
        (@Transfer.tr_std q26.stage Type Bool) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q12 _ p _ (fun i => q10 (q16.run (q23.run (q26.run i)))) q82 q72 :); have q84 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) A _ a _ q27 q83 q28 :); have q85 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A (fixed Bool) p a) _ q84 :); have q86 := (Transfer.tr_eq _ _ (ieval p a) _ _ _ q85 (@Transfer.tr_std q26.stage Bool true) :);
        have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q9.run (q16.run (q23.run (q26.run i))))) (@Transfer.Prog.models_empty q26.stage) q68 :); have q88 := (Transfer.Prog.models_push _
        (fun ρ => Prop) (fixed Prop) _ (truthData (ieval p a = std true)) _ (fun i => q10 (q16.run (q23.run (q26.run i))) (q27 i) = true) q87 (Transfer.rep_truthData _ _ q86) :); have q89 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → ρ.2) q19 _ g _ (fun i => q24 (q26.run i)) q71 (@Rep.reidx _ q19 _ g q24 q25 q26) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ a _ q27 q89 q28 :); have q91 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 A I g a) _ q90 :); have q92 := (@Transfer.Prog.models_push q26.stage ((_ : (_ : PUnit.{1}) × Type) × Prop) (fun ρ => ρ.1.2) I (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Prop) (fixed Prop)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (truthData (ieval p a = std true))) (ieval g a) (fun i => ⟨⟨PUnit.unit, q2 (q9.run (q16.run (q23.run (q26.run i))))⟩, q10 (q16.run
        (q23.run (q26.run i))) (q27 i) = true⟩) (fun i => q24 (q26.run i) (q27 i)) q88 q91 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q19 _ f _ (fun i => q17 (q23.run (q26.run i))) q71 (@Rep.reidx _ q19 _ f _
        (@Rep.reidx _ q19 _ f q17 q18 q23) q26) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ a _ q27 q93 q28 :); have q95 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A I f a) _ q94 :);
        have q96 := (@Transfer.Prog.models_push q26.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Prop) × ρ.1.2) (fun ρ => ρ.1.1.2) I (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Prop) (fun ρ => ρ.1.2) I (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Prop) (fixed Prop) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (truthData (ieval p a = std true))) (ieval g a)) (ieval f a) (fun i =>
        ⟨⟨⟨PUnit.unit, q2 (q9.run (q16.run (q23.run (q26.run i))))⟩, q10 (q16.run (q23.run (q26.run i))) (q27 i) = true⟩, q24 (q26.run i) (q27 i)⟩) (fun i => q17 (q23.run (q26.run i)) (q27 i)) q92 q95 :);
        have q97 := (Transfer.rep_rewrite _ _ _ q80 _ _ (Transfer.Prog.rep_read _ _ _ _ _ q81 _ q96) :); have q98 := (Transfer.tr_eq _ _ (ieval (hsplice p f g) a) _ _ _ q79 q97 :);
        have q102 : (∀ (q99 : ShelfModel.Sample), @Eq (q2 (q9.run (q16.run (q23.run (q26.run q99))))) (splice (q10 (q16.run (q23.run (q26.run q99)))) (q17 (q23.run (q26.run q99))) (q24 (q26.run q99)) (q27 q99)) (@ite (q2 (q9.run (q16.run
          (q23.run (q26.run q99))))) (q10 (q16.run (q23.run (q26.run q99))) (q27 q99) = true) (Classical.propDecidable (q10 (q16.run (q23.run (q26.run q99))) (q27 q99) = true)) (q24 (q26.run q99) (q27 q99)) (q17 (q23.run (q26.run q99))
          (q27 q99)))) := (fun (q99 : ShelfModel.Sample) => let q100 := (q16.run (q23.run (q26.run q99)) :); (@q0 (q2 (q9.run q100)) (q4 (q9.run q100)) (q10 q100) (q17 (q23.run (q26.run q99))) (q24 (q26.run q99)) (q27 q99) :) :);
        (Transfer.doneBase q26.stage _ (Transfer.finish _ _ q98 q102) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q16) q23) q104 :) :); (Transfer.discharge _ _ q19 _ _ q22 q106 :) :);
        (Transfer.discharge _ _ q19 _ _ q15 q107 :) :); (Transfer.discharge _ _ q12 _ _ q8 q108 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q109 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q111 :)
      exact Transfer.doneClose _ _ q113); clear A I hsplice_apply p f g a; intro I A p f g a)
  cases hp : p a <;> simp [splice, hp]

lemma hrotate_apply (σ : HPerm A) (f : A ⟶ᵢ I) (a : A) :
    hrotate σ f a = f (σ a) := by (suffices q0 : ∀ {I A : Type} (f : A → I) (σ : A ≃ A) (a : A), (fun a => f (DFunLike.coe σ a)) a = f (DFunLike.coe σ a) from (by
                                      set_option backward.isDefEq.respectTransparency false in
                                      let q4 := GermKit.U.standard Type
                                      let q13 := Arr A I
                                      let q47 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty A) I
                                      let q48 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q13 q47 f
                                      have q56 := fun (q25 : ShelfModel.Stage) => have q54 := (fun (q26 : ShelfModel.Sample → Type) (q27 : Rep q25 A q26) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q26
                                        (@Transfer.Prog.models_empty q25) q27 :); have q52 := (fun (q28 : ShelfModel.Sample → Type) (q29 : Rep q25 I q28) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q28 q30 q29 :);
                                        have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q31 :); have q51 := (fun (q33 : Reidx q25) (q34 : (i : ShelfModel.Sample) → q26 (q33.run i) → q28 (q33.run i))
                                        (q35 : Rep q33.stage f q34) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q26 (q33.run i)) (@Transfer.Prog.models_empty q33.stage) (Rep.reidx q27 q33) :);
                                        have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q26 (q33.run i)) q36 (Rep.reidx q27 q33) :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q37 :);
                                        have q50 := (fun (q39 : Reidx q33.stage) (q40 : (i : ShelfModel.Sample) → q26 (q33.run (q39.run i)) ≃ q26 (q33.run (q39.run i))) (q41 : Rep q39.stage σ q40) => have q42 := (Transfer.Prog.models_push _
                                        (fun ρ => Type) q4 _ A _ (fun i => q26 (q33.run (q39.run i))) (@Transfer.Prog.models_empty q39.stage) (Rep.reidx (Rep.reidx q27 q33) q39) :); have q43 := (Transfer.Prog.models_push _ (fun ρ =>
                                        Type) q4 _ I _ (fun i => q28 (q33.run (q39.run i))) q42 (Rep.reidx (Rep.reidx q29 q33) q39) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q13 _ f _ (fun i => q34 (q39.run i)) q43
                                        (Rep.reidx q35 q39) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 ≃ ρ.1.1.2) (HPerm A) _ σ _ q40 q44 q41 :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                        ρ.1.2 → ρ.2) _ _ q43 :); have q49 := (@Transfer.Prog.fits q39.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × (ρ.1.1.2 ≃ ρ.1.1.2)) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (fun ρ a =>
                                        ρ.1.2 (DFunLike.coe ρ.2 a)) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2 ≃ ρ.1.1.2) (HPerm A) q48 σ) q13 (fun i => ⟨⟨⟨⟨PUnit.unit, q26 (q33.run
                                        (q39.run i))⟩, q28 (q33.run (q39.run i))⟩, q34 (q39.run i)⟩, q40 i⟩) q45 q46 :); (Transfer.doneBase q39.stage _ q49 :) :); (Transfer.discharge _ _ (HPerm A) _ _ q38 q50 :) :);
                                        (Transfer.discharge _ _ q13 _ _ q32 q51 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25 (Type 1) Type) q52 :) :);
                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25 (Type 1) Type) q54 :)
                                      have q82 := fun (q1 : ShelfModel.Stage) => have q80 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q78 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 A q5) =>
                                        have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q2 q7 q3 :);
                                        have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q77 := (fun (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → q5 (q10.run i) → q2 (q10.run i))
                                        (q12 : Rep q10.stage f q11) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q6 q10) :);
                                        have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q10.run i)) q14 (Rep.reidx q6 q10) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q15 :);
                                        have q76 := (fun (q17 : Reidx q10.stage) (q18 : (i : ShelfModel.Sample) → q5 (q10.run (q17.run i)) ≃ q5 (q10.run (q17.run i))) (q19 : Rep q17.stage σ q18) => have q74 := (fun (q20 : Reidx q17.stage)
                                        (q21 : (i : ShelfModel.Sample) → q5 (q10.run (q17.run (q20.run i)))) (q22 : Rep q20.stage a q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q10.run (q17.run
                                        (q20.run i)))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx (Rep.reidx q6 q10) q17) q20) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q10.run
                                        (q17.run (q20.run i)))) q23 (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q17) q20) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q13 _ f _ (fun i => q11 (q17.run (q20.run i))) q24
                                        (@Rep.reidx _ q13 _ f _ (@Rep.reidx _ q13 _ f q11 q12 q17) q20) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 ≃ ρ.1.1.2) (HPerm A) _ σ _ (fun i => q18 (q20.run i)) q57
                                        (Rep.reidx q19 q20) :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q56) _ q58 :); have q60 := (@Transfer.Prog.models_push q20.stage ((_ : (_ : PUnit.{1}) × Type) × Type)
                                        (fun ρ => ρ.1.2 → ρ.2) q13 q47 (hrotate σ f) (fun i => ⟨⟨PUnit.unit, q5 (q10.run (q17.run (q20.run i)))⟩, q2 (q10.run (q17.run (q20.run i)))⟩) (fun i a => q11 (q17.run (q20.run i)) (DFunLike.coe (q18
                                        (q20.run i)) a)) q24 q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ a _ q21 q60 q22 :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A I
                                        (hrotate σ f) a) _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q10.run (q17.run (q20.run i)))) q23 (Rep.reidx (Rep.reidx (Rep.reidx q6 q10) q17) q20) :);
                                        have q64 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv A A) _ σ _ (fun i => q18 (q20.run i)) q63 (Rep.reidx q19 q20) :); have q65 := (Transfer.Prog.models_push _ (fun ρ =>
                                        ρ.1.1.2) A _ a _ q21 q64 q22 :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 A A σ a) _ q65 :); have q67 := (@Transfer.Prog.models_push q20.stage
                                        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) A q48 (HEquiv.eval σ a) (fun i => ⟨⟨⟨PUnit.unit, q5 (q10.run (q17.run (q20.run i)))⟩, q2 (q10.run (q17.run
                                        (q20.run i)))⟩, q11 (q17.run (q20.run i))⟩) (fun i => DFunLike.coe (q18 (q20.run i)) (q21 i)) q57 q66 :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A I f
                                        (HEquiv.eval σ a)) _ q67 :); have q69 := (Transfer.tr_eq _ _ (ieval (hrotate σ f) a) (ieval f (HEquiv.eval σ a)) _ _ q62 q68 :); have q72 := (fun (q70 : ShelfModel.Sample) => @q0 (q2 (q10.run (q17.run
                                        (q20.run q70)))) (q5 (q10.run (q17.run (q20.run q70)))) (q11 (q17.run (q20.run q70))) (q18 (q20.run q70)) (q21 q70) :); (Transfer.doneBase q20.stage _ (Transfer.finish _ _ q69 q72) :) :);
                                        (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q6 q10) q17) q74 :) :); (Transfer.discharge _ _ (HPerm A) _ _ q16 q76 :) :); (Transfer.discharge _ _ q13 _ _ q9 q77 :) :);
                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q78 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q80 :)
                                      exact Transfer.doneClose _ _ q82); clear A I hrotate_apply σ f a; intro I A f σ a); rfl

private lemma pack_hyper [ha : HFinite A] [hne : Nonempty A] (f : A ⟶ᵢ I) :
    ∃ S : HFinset (A ⟶ᵢ I),
      (HFinset.card S : ℝˢ) ≤ 2*((hcard A : ℝˢ)+1)*hcard A+1 ∧
      f ∈ S ∧ (∀ a, iconst A (f a) ∈ S) ∧
      ∀ (F : (A ⟶ᵢ I) ⟶ᵢ fixed ℝ) (ε : ℝˢ), 0 ≤ ε →
      (∀ σ, hrotate σ f ∈ S → |F (hrotate σ f) - F f| ≤ ε) →
      (∀ p g h, g ∈ S → h ∈ S → hsplice p g h ∈ S → hsplice p h g ∈ S →
        |(F (hsplice p g h) + F (hsplice p h g)) - (F g + F h)| ≤ ε) →
      |F f - hexpect (HDist.unif A) (fun a => F (iconst A (f a)))| ≤
        (hlog (hcard A) / std (Real.log 2) + 2)*ε := by
  (suffices q0 : ∀ {x6 : Type}, ∀ [x7 : Finite x6], ∀ [x8 : Nonempty x6], ∀ {x9 : Type}, ∀ (x10 : x6 → x9), ∀ (capture : @Exists x6 (fun (i : x6) => @Membership.mem x6 (Finset x6) _ (@Finset.univ x6 (@Fintype.ofFinite x6
     (HFinset.univ._proof_1 ⟨⟨PUnit.unit, x6⟩, x7⟩))) i)), @Exists (Finset (x6 → x9)) (fun (S : Finset (x6 → x9)) => @And (@LE.le ℝ _ (Nat.cast (Finset.card S)) (Nat.cast (nat_lit 2) * (Nat.cast (Nat.card x6) + OfNat.ofNat
     (nat_lit 1)) * Nat.cast (Nat.card x6) + OfNat.ofNat (nat_lit 1))) (@And (x10 ∈ S) (@And (∀ (a : x6), (fun x => x10 a) ∈ S) (∀ (F : (x6 → x9) → ℝ), ∀ (ε : ℝ), (0 ≤ ε) → (∀ (σ : x6 ≃ x6), ((fun a => x10
     (DFunLike.coe σ a)) ∈ S) → @LE.le ℝ _ (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ ((F fun a => x10
     (DFunLike.coe σ a)) - F x10)) ε) → (∀ (p : x6 → Bool), ∀ (g : x6 → x9), ∀ (h : x6 → x9), (g ∈ S) → (h ∈ S) → (splice p g h ∈ S) → (splice p h g ∈ S) → @LE.le ℝ _ (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ (F (splice p g h) + F
     (splice p h g) - (F g + F h))) ε) → @LE.le ℝ _ (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ (@HSub.hSub ℝ ℝ ℝ _ (F x10) (@FMeasure.eval x6 (@FProb.toFMeasure x6 (@FProb.uniform x6 (@Finset.univ x6 (@Fintype.ofFinite x6
     (HFinset.univ._proof_1 ⟨⟨PUnit.unit, x6⟩, x7⟩))) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, x6⟩)
     (@Finset.univ x6 (@Fintype.ofFinite x6 (HFinset.univ._proof_1 ⟨⟨PUnit.unit, x6⟩, x7⟩)))) capture)))) (fun a => F fun x => x10 a)))) ((Real.log (Nat.cast (Nat.card x6)) / Real.log (OfNat.ofNat (nat_lit 2)) + Nat.cast
     (nat_lit 2)) * ε))))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q18 := Arr A I
      let q25 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty A
      let q44 := HFinset q18
      let q57 := fixed ℝ
      have q59 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q60 : (Hy ℝ) := hnatCast (hcard A)
      let q61 := q60 + 1
      let q62 := 2 * q61
      let q63 := q62 * q60
      let q102 := Arr q18 q57
      let q192 := Arr A (fixed Bool)
      let q373 := HDist.measure (HDist.unif A)
      have q375 := HDist.uniform._proof_2 _ (@HDist.unif._proof_1 _ ha hne)
      let q416 := hlog q60 / std (Real.log 2)
      let q417 := q416 + 2
      have q418 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hlog q60) (std (Real.log 2))
      have q454 := fun (q1 : ShelfModel.Stage) => have q452 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q5 := (Transfer.tr_fact (IsHFinite A) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ q4 _ A _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q451 := (fun (q6 : Reidx q1) (q7 : ∀ (i : ShelfModel.Sample), Finite (q2 (q6.run i))) => have q449 := (fun (q8 : Reidx q6.stage)
        (q9 : ∀ (i : ShelfModel.Sample), Nonempty (q2 (q6.run (q8.run i)))) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q6.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx
        (Rep.reidx q3 q6) q8) :); have q447 := (fun (q10 : ShelfModel.Sample → Type) (q11 : Rep q8.stage I q10) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q10 q12 q11 :); have q14 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q446 := (fun (q15 : Reidx q8.stage) (q16 : (i : ShelfModel.Sample) → q2 (q6.run (q8.run (q15.run i))) → q10 (q15.run i)) (q17 : Rep q15.stage f q16) => have q33 := (fun (q19 : Obj.El A)
        (q20 : Reidx q15.stage) (q21 : (i : ShelfModel.Sample) → q2 (q6.run (q8.run (q15.run (q20.run i))))) (q22 : Rep q20.stage q19 q21) => have q24 := (fun (q23 : ShelfModel.Sample) => q7 (q8.run (q15.run (q20.run q23))) :);
        have q26 := (@Transfer.Prog.models_assumeProof q20.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ q25 ha (fun i => ⟨PUnit.unit, q2 (q6.run (q8.run (q15.run (q20.run i))))⟩) q24 (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q4 _ A _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ A _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q8) q15) q20)) :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ ha) _ q26 :);
        have q28 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q8) q15) q20 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q6.run (q8.run (q15.run (q20.run i)))))
        (@Transfer.Prog.models_empty q20.stage) q28 :); have q30 := (@Transfer.Prog.models_push q20.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset A) q25 (HFinset.univ A) (fun i => ⟨PUnit.unit, q2 (q6.run (q8.run (q15.run
        (q20.run i))))⟩) (fun (i : ShelfModel.Sample) => @Finset.univ (q2 (q6.run (q8.run (q15.run (q20.run i))))) (Fintype.ofFinite (q2 (q6.run (q8.run (q15.run (q20.run i))))))) q29 q27 :); have q31 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.2) A _ q19 _ q21 q30 q22 :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q31 :) :); have q34 := (@Transfer.tr_ex q15.stage A (fun i => q2 (q6.run (q8.run (q15.run i)))) (fun i => i ∈ HFinset.univ A) (fun
        (i : ShelfModel.Sample) => fun (x28 : q2 (q6.run (q8.run (q15.run i)))) => @Membership.mem (q2 (q6.run (q8.run (q15.run i)))) (Finset (q2 (q6.run (q8.run (q15.run i))))) _ (@Finset.univ (q2 (q6.run (q8.run (q15.run i))))
        (Fintype.ofFinite (q2 (q6.run (q8.run (q15.run i)))))) x28) (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q8) q15) q33 :); have q444 := (fun (q35 : Reidx q15.stage) (q36 : ∀ (i : ShelfModel.Sample), @Exists (q2 (q6.run (q8.run (q15.run
        (q35.run i))))) (fun (x30 : q2 (q6.run (q8.run (q15.run (q35.run i))))) => @Membership.mem (q2 (q6.run (q8.run (q15.run (q35.run i))))) (Finset (q2 (q6.run (q8.run (q15.run (q35.run i)))))) _ (@Finset.univ (q2 (q6.run (q8.run
        (q15.run (q35.run i))))) (Fintype.ofFinite (q2 (q6.run (q8.run (q15.run (q35.run i))))))) x30)) => have q37 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q8) q15) q35 :); have q38 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ A _ (fun i => q2 (q6.run (q8.run (q15.run (q35.run i))))) (@Transfer.Prog.models_empty q35.stage) q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q10 (q15.run (q35.run i))) q38
        (Rep.reidx (Rep.reidx q11 q15) q35) :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q18 _ (fun i => q2 (q6.run (q8.run (q15.run
        (q35.run i)))) → q10 (q15.run (q35.run i))) (@Transfer.Prog.models_empty q35.stage) q40 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q41 :); have q438 := (fun (q43 : Obj.El q44) (q45 : Reidx q35.stage)
        (q46 : (i : ShelfModel.Sample) → Finset (q2 (q6.run (q8.run (q15.run (q35.run (q45.run i))))) → q10 (q15.run (q35.run (q45.run i))))) (q47 : Rep q45.stage q43 q46) => have q48 := (@hnatCast._proof_1 ℝ Real.instNatCast
        (HFinset.card q43) :); have q49 := (Rep.reidx (Rep.reidx (Rep.reidx q11 q15) q35) q45 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q6.run (q8.run (q15.run (q35.run (q45.run i))))))
        (@Transfer.Prog.models_empty q45.stage) (@Rep.reidx _ q4 _ A _ q37 q45) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q10 (q15.run (q35.run (q45.run i)))) q50 q49 :);
        have q52 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q18 _ (fun i => q2 (q6.run (q8.run (q15.run (q35.run (q45.run i))))) → q10 (q15.run (q35.run
        (q45.run i)))) (@Transfer.Prog.models_empty q45.stage) q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q44 _ q43 _ q46 q53 q47 :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _
        (@HFinset.card._proof_1 q18 q43) _ q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HFinset.card q43) _ (fun i => Finset.card (q46 i)) (@Transfer.Prog.models_empty q45.stage) q55 :);
        have q58 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q57 _ (hnatCast (HFinset.card q43)) _ (fun i => Nat.cast (Finset.card (q46 i))) (@Transfer.Prog.models_empty q45.stage) (Transfer.Prog.rep_read _ _ _ _ _ q48 _ q56) :);
        have q64 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q57 _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q45.stage) (@Transfer.tr_std q45.stage ℝ (Nat.cast 2)) :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _
        (hcard._proof_1 A) _ q50 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard A) _ (fun i => Nat.card (q2 (q6.run (q8.run (q15.run (q35.run (q45.run i))))))) (@Transfer.Prog.models_empty q45.stage) q65 :);
        have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hcard A)) _ q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q57 _ q60 _ (fun i => Nat.cast (Nat.card (q2 (q6.run (q8.run (q15.run
        (q35.run (q45.run i)))))))) (@Transfer.Prog.models_empty q45.stage) q67 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q57 _ 1 _ (fun i => 1) q68 (@Transfer.tr_std q45.stage ℝ 1) :);
        have q70 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q60 1) _ q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q57 _ q61 _ (fun i => Nat.cast (Nat.card (q2 (q6.run (q8.run (q15.run (q35.run
        (q45.run i))))))) + 1) q64 q70 :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul 2 q61) _ q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q57 _ q62 _ (fun i => Nat.cast 2 * (Nat.cast
        (Nat.card (q2 (q6.run (q8.run (q15.run (q35.run (q45.run i))))))) + 1)) (@Transfer.Prog.models_empty q45.stage) q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q57 _ q60 _ (fun i => Nat.cast (Nat.card (q2 (q6.run
        (q8.run (q15.run (q35.run (q45.run i)))))))) q73 q67 :); have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q62 q60) _ q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q57 _ q63 _
        (fun i => Nat.cast 2 * (Nat.cast (Nat.card (q2 (q6.run (q8.run (q15.run (q35.run (q45.run i))))))) + 1) * Nat.cast (Nat.card (q2 (q6.run (q8.run (q15.run (q35.run (q45.run i)))))))) (@Transfer.Prog.models_empty q45.stage) q75 :);
        have q77 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q57 _ 1 _ (fun i => 1) q76 (@Transfer.tr_std q45.stage ℝ 1) :); have q78 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q63 1) _ q77 :);
        have q79 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q57 _ (q63 + 1) _ (fun i => Nat.cast 2 * (Nat.cast (Nat.card (q2 (q6.run (q8.run (q15.run (q35.run (q45.run i))))))) + 1) * Nat.cast (Nat.card (q2 (q6.run (q8.run (q15.run
        (q35.run (q45.run i))))))) + 1) q58 q78 :); have q80 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q79 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q18 _ f _ (fun i => q16 (q35.run (q45.run i))) q54
        (@Rep.reidx _ q18 _ f _ (@Rep.reidx _ q18 _ f q16 q17 q35) q45) :); have q82 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q81 :); have q99 := (fun (q83 : Obj.El A) (q84 : Reidx q45.stage)
        (q85 : (i : ShelfModel.Sample) → q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q84.run i))))))) (q86 : Rep q84.stage q83 q85) => have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q6.run (q8.run
        (q15.run (q35.run (q45.run (q84.run i))))))) (@Transfer.Prog.models_empty q84.stage) (@Rep.reidx _ q4 _ A _ (@Rep.reidx _ q4 _ A _ q37 q45) q84) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q10
        (q15.run (q35.run (q45.run (q84.run i))))) q87 (Rep.reidx q49 q84) :); have q89 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q88 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q18 _ (fun i => q2
        (q6.run (q8.run (q15.run (q35.run (q45.run (q84.run i)))))) → q10 (q15.run (q35.run (q45.run (q84.run i))))) (@Transfer.Prog.models_empty q84.stage) q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q44 _ q43 _
        (fun i => q46 (q84.run i)) q90 (@Rep.reidx _ q44 _ q43 q46 q47 q84) :); have q92 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q18 _ f _ (fun i => q16 (q35.run (q45.run (q84.run i)))) q88 (@Rep.reidx _ q18 _ f _
        (@Rep.reidx _ q18 _ f _ (@Rep.reidx _ q18 _ f q16 q17 q35) q45) q84) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ q83 _ q85 q92 q86 :); have q94 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 A I f q83) _ q93 :); have q95 := (Transfer.Prog.models_push _ _ _ _ (ieval f q83) _ _ q88 q94 :); have q96 := (Transfer.Prog.rep_read _ _ _ _ _ (@iconst._proof_1 I A (ieval f q83)) _ q95 :);
        have q97 := (@Transfer.Prog.models_push q84.stage ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ρ.1.2) q18 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) q44 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty q18) q43) (iconst A (ieval f q83)) (fun i => ⟨⟨PUnit.unit, q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q84.run i)))))) → q10 (q15.run (q35.run (q45.run (q84.run i))))⟩, q46 (q84.run i)⟩) (fun i x =>
        q16 (q35.run (q45.run (q84.run i))) (q85 i)) q91 q96 :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q97 :) :); have q100 := (Transfer.tr_all _ _ (fun a => iconst A (ieval f a) ∈ q43) (fun i a => (fun x => q16 (q35.run
        (q45.run i)) a) ∈ q46 i) (@Rep.reidx _ q4 _ A _ q37 q45) q99 :); have q435 : (∀ (q101 : Obj.El q102), ∀ (q103 : Reidx q45.stage), ∀ (q104 : (i : ShelfModel.Sample) → (q2 (q6.run (q8.run (q15.run (q35.run (q45.run
                                                                           (q103.run i)))))) → q10 (q15.run (q35.run (q45.run (q103.run i))))) → ℝ), (Rep q103.stage q101 q104) → @Transfer.Tr q103.stage
                                                                           (∀ (x : Obj.El q57), 0 ≤ x → (∀ (σ : Obj.El (HPerm A)), hrotate σ f ∈ q43 → |ieval q101 (hrotate σ f) - ieval q101 f| ≤ x) → (∀ (p : Obj.El q192)
                                                                           (g h : Obj.El q18), g ∈ q43 → h ∈ q43 → hsplice p g h ∈ q43 → hsplice p h g ∈ q43 → |ieval q101 (hsplice p g h) + ieval q101
                                                                           (hsplice p h g) - (ieval q101 g + ieval q101 h)| ≤ x) → |ieval q101 f - hexpect (HDist.unif A) fun a => ieval q101 (iconst A (ieval f a))| ≤ q417 * x) (fun
                                                                           (i : ShelfModel.Sample) => ∀ (y : ℝ), (0 ≤ y) → (∀ (σ : q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run i)))))) ≃ q2 (q6.run (q8.run (q15.run (q35.run
                                                                           (q45.run (q103.run i))))))), (fun a => q16 (q35.run (q45.run (q103.run i))) (DFunLike.coe σ a)) ∈ q46 (q103.run i) → |(q104 i fun a => q16 (q35.run (q45.run
                                                                           (q103.run i))) (DFunLike.coe σ a)) - q104 i (q16 (q35.run (q45.run (q103.run i))))| ≤ y) → (∀ (p : q2 (q6.run (q8.run (q15.run (q35.run (q45.run
                                                                           (q103.run i)))))) → Bool) (g h : q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run i)))))) → q10 (q15.run (q35.run (q45.run (q103.run i))))), g ∈ q46
                                                                           (q103.run i) → h ∈ q46 (q103.run i) → splice p g h ∈ q46 (q103.run i) → splice p h g ∈ q46 (q103.run i) → |q104 i (splice p g h) + q104 i
                                                                           (splice p h g) - (q104 i g + q104 i h)| ≤ y) → @LE.le ℝ _ (@abs ℝ _ _ (@HSub.hSub ℝ ℝ ℝ _ (q104 i (q16 (q35.run (q45.run (q103.run i))))) (@FMeasure.eval (q2 (q6.run
                                                                           (q8.run (q15.run (q35.run (q45.run (q103.run i))))))) (@FProb.toFMeasure (q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run i))))))) (@FProb.uniform (q2
                                                                           (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run i))))))) (@Finset.univ (q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run i))))))) (Fintype.ofFinite (q2
                                                                           (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run i))))))))) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ =>
                                                                           ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run i))))))⟩) (@Finset.univ
                                                                           (q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run i))))))) (Fintype.ofFinite (q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run i)))))))))) (q36
                                                                           (q45.run (q103.run i))))))) (fun a => q104 i fun x => q16 (q35.run (q45.run (q103.run i))) a)))) ((Real.log (Nat.cast (Nat.card (q2 (q6.run (q8.run (q15.run (q35.run
                                                                           (q45.run (q103.run i))))))))) / Real.log 2 + Nat.cast 2) * y))) := (fun (q101 : Obj.El q102) (q103 : Reidx q45.stage) (q104 : (i : ShelfModel.Sample) → (q2 (q6.run
        (q8.run (q15.run (q35.run (q45.run (q103.run i)))))) → q10 (q15.run (q35.run (q45.run (q103.run i))))) → ℝ) (q105 : Rep q103.stage q101 q104) => let q167 := (ieval q101 f :); let q358 := (hexpect (HDist.unif A) fun a => ieval q101
        (iconst A (ieval f a)) :); let q359 := (q167 - q358 :); have q364 := (fun (q355 : ShelfModel.Stage) => have q362 := (fun (q356 : ShelfModel.Sample → ℝ) (q357 : Rep q355 q359 q356) => have q360 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q57 _ q359 _ q356 (@Transfer.Prog.models_empty q355) q357 :); have q361 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q57 _ q360 (@Transfer.tr_std q355 Type ℝ) :); (Transfer.doneBase q355 _ q361 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q355 Type ℝ) q362 :) :); let q374 := (opackOn (HFinset.pred (HMeasure.supp q373)) fun a => ieval q101 (iconst A (ieval f a)) :); have q432 := (fun (q106 : Obj.El q57)
        (q107 : Reidx q103.stage) (q108 : ShelfModel.Sample → ℝ) => let q110 := (q107.stage :); fun (q109 : Rep q110 q106 q108) => have q111 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q57 _ 0 _ (fun i => 0)
        (@Transfer.Prog.models_empty q110) (@Transfer.tr_std q110 ℝ 0) :); have q112 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q57 _ q106 _ q108 q111 q109 :); have q113 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q112 :);
        have q114 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run i)))))))) (@Transfer.Prog.models_empty q110) (@Rep.reidx _ q4 _ A _
        (@Rep.reidx _ q4 _ A _ (@Rep.reidx _ q4 _ A _ q37 q45) q103) q107) :); have q115 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run i)))))))) q114
        (@Rep.reidx _ q4 _ A _ (@Rep.reidx _ q4 _ A _ (@Rep.reidx _ q4 _ A _ q37 q45) q103) q107) :); have q116 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q115 :); have q157 := (Rep.reidx (@Rep.reidx _ q18 _ f _
        (@Rep.reidx _ q18 _ f _ (@Rep.reidx _ q18 _ f q16 q17 q35) q45) q103) q107 :); have q189 : (∀ (q117 : Obj.El (HPerm A)) (q118 : Reidx q110) (q119 : (i : ShelfModel.Sample) → q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run
                                                                                         (q107.run (q118.run i)))))))) ≃ q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run (q118.run i))))))))), Rep q118.stage (α := fun
                                                                                         (i : ShelfModel.Sample) => q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run (q118.run i)))))))) ≃ q2 (q6.run (q8.run (q15.run (q35.run
                                                                                         (q45.run (q103.run (q107.run (q118.run i))))))))) q117 q119 → Transfer.Tr q118.stage (Transfer.Prog.readProp
                                                                                         ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) × ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd
                                                                                         (β := fun (x : PUnit.{1}) => Type))).snd (β := fun (x : PUnit.{1}) => Type)) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd (β := fun
                                                                                         (x : PUnit.{1}) => Type))) × ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))).snd (β := fun
                                                                                         (x : PUnit.{1}) => Type)) => ρ.snd (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) => ρ.fst (β := fun
                                                                                         (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))).snd (β := fun (x : PUnit.{1}) => Type)) ∈ ρ.fst (β := fun
                                                                                         (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd
                                                                                         (β := fun (x : PUnit.{1}) => Type))).snd (β := fun (x : PUnit.{1}) => Type)).snd (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun
                                                                                         (x : PUnit.{1}) => Type)))) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) (fun
                                                                                         (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd
                                                                                         (β := fun (x : PUnit.{1}) => Type))).snd (β := fun (x : PUnit.{1}) => Type)) q18 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun
                                                                                         (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) q44 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) =>
                                                                                         Type) q4 Transfer.Prog.empty q18) q43) (hrotate q117 f)) → Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ) (fun (ρ : (_ : (_ : Unit) × ℝ) × ℝ) =>
                                                                                         ρ.fst (β := fun (ρ : (_ : Unit) × ℝ) => ℝ).snd (β := fun (ρ : Unit) => ℝ) ≤ ρ.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ)) (Transfer.Prog.push
                                                                                         ((_ : Unit) × ℝ) (fun (ρ : (_ : Unit) × ℝ) => ℝ) q57 (Transfer.Prog.push Unit (fun (ρ : Unit) => ℝ) q57 Transfer.Prog.empty |ieval q101
                                                                                         (hrotate q117 f) - q167|) q106)) fun (i : ShelfModel.Sample) => Membership.mem (α := Sigma.snd (β := fun (x : PUnit.{1}) => Type) (Sigma.fst (β := fun
                                                                                         (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) (Sigma.fst (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset
                                                                                         (ρ.snd (β := fun (x : PUnit.{1}) => Type))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))).snd
                                                                                         (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) => ρ.fst
                                                                                         (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk
                                                                                         (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit
                                                                                         (q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run (q118.run i)))))))) → q10 (q15.run (q35.run (q45.run (q103.run (q107.run
                                                                                         (q118.run i)))))))) (q46 (q103.run (q107.run (q118.run i))))) fun (a : q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run
                                                                                         (q118.run i))))))))) => q16 (q35.run (q45.run (q103.run (q107.run (q118.run i))))) (DFunLike.coe (β := fun (x : q2 (q6.run (q8.run (q15.run (q35.run
                                                                                         (q45.run (q103.run (q107.run (q118.run i))))))))) => q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run (q118.run i)))))))))
                                                                                         (q119 i) a))))) (γ := Finset (Sigma.snd (β := fun (x : PUnit.{1}) => Type) (Sigma.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun
                                                                                         (x : PUnit.{1}) => Type))) (Sigma.fst (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) => ρ.fst
                                                                                         (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk
                                                                                         (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) =>
                                                                                         Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset
                                                                                         (ρ.snd (β := fun (x : PUnit.{1}) => Type))) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (q2 (q6.run (q8.run (q15.run (q35.run (q45.run
                                                                                         (q103.run (q107.run (q118.run i)))))))) → q10 (q15.run (q35.run (q45.run (q103.run (q107.run (q118.run i)))))))) (q46 (q103.run (q107.run
                                                                                         (q118.run i))))) fun (a : q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run (q118.run i))))))))) => q16 (q35.run (q45.run (q103.run
                                                                                         (q107.run (q118.run i))))) (DFunLike.coe (β := fun (x : q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run (q118.run i))))))))) => q2
                                                                                         (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run (q118.run i))))))))) (q119 i) a)))))) (Sigma.snd (β := fun
                                                                                         (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) (Sigma.fst (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset
                                                                                         (ρ.snd (β := fun (x : PUnit.{1}) => Type))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))).snd
                                                                                         (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) => ρ.fst
                                                                                         (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk
                                                                                         (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit
                                                                                         (q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run (q118.run i)))))))) → q10 (q15.run (q35.run (q45.run (q103.run (q107.run
                                                                                         (q118.run i)))))))) (q46 (q103.run (q107.run (q118.run i))))) fun (a : q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run
                                                                                         (q118.run i))))))))) => q16 (q35.run (q45.run (q103.run (q107.run (q118.run i))))) (DFunLike.coe (β := fun (x : q2 (q6.run (q8.run (q15.run (q35.run
                                                                                         (q45.run (q103.run (q107.run (q118.run i))))))))) => q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run (q118.run i)))))))))
                                                                                         (q119 i) a))) : Finset (Sigma.snd (β := fun (x : PUnit.{1}) => Type) (Sigma.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun
                                                                                         (x : PUnit.{1}) => Type))) (Sigma.fst (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) => ρ.fst
                                                                                         (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk
                                                                                         (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) =>
                                                                                         Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset
                                                                                         (ρ.snd (β := fun (x : PUnit.{1}) => Type))) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (q2 (q6.run (q8.run (q15.run (q35.run (q45.run
                                                                                         (q103.run (q107.run (q118.run i)))))))) → q10 (q15.run (q35.run (q45.run (q103.run (q107.run (q118.run i)))))))) (q46 (q103.run (q107.run
                                                                                         (q118.run i))))) fun (a : q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run (q118.run i))))))))) => q16 (q35.run (q45.run (q103.run
                                                                                         (q107.run (q118.run i))))) (DFunLike.coe (β := fun (x : q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run (q118.run i))))))))) => q2
                                                                                         (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run (q118.run i))))))))) (q119 i) a)))))) (Sigma.snd (β := fun
                                                                                         (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd
                                                                                         (β := fun (x : PUnit.{1}) => Type))).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd
                                                                                         (β := fun (x : PUnit.{1}) => Type))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))).snd
                                                                                         (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) (Sigma.mk
                                                                                         (β := fun (x : PUnit.{1}) => Type) PUnit.unit (q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run (q118.run i)))))))) → q10 (q15.run
                                                                                         (q35.run (q45.run (q103.run (q107.run (q118.run i)))))))) (q46 (q103.run (q107.run (q118.run i))))) fun (a : q2 (q6.run (q8.run (q15.run (q35.run
                                                                                         (q45.run (q103.run (q107.run (q118.run i))))))))) => q16 (q35.run (q45.run (q103.run (q107.run (q118.run i))))) (DFunLike.coe (β := fun (x : q2 (q6.run
                                                                                         (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run (q118.run i))))))))) => q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run
                                                                                         (q118.run i))))))))) (q119 i) a)) : Sigma.snd (β := fun (x : PUnit.{1}) => Type) (Sigma.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd
                                                                                         (β := fun (x : PUnit.{1}) => Type))) (Sigma.fst (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) =>
                                                                                         ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk
                                                                                         (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) =>
                                                                                         Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset
                                                                                         (ρ.snd (β := fun (x : PUnit.{1}) => Type))) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (q2 (q6.run (q8.run (q15.run (q35.run (q45.run
                                                                                         (q103.run (q107.run (q118.run i)))))))) → q10 (q15.run (q35.run (q45.run (q103.run (q107.run (q118.run i)))))))) (q46 (q103.run (q107.run
                                                                                         (q118.run i))))) fun (a : q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run (q118.run i))))))))) => q16 (q35.run (q45.run (q103.run
                                                                                         (q107.run (q118.run i))))) (DFunLike.coe (β := fun (x : q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run (q118.run i))))))))) => q2
                                                                                         (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run (q118.run i))))))))) (q119 i) a))))) → LE.le (α := ℝ) (Sigma.snd (β := fun (ρ : Unit) =>
                                                                                         ℝ) (Sigma.fst (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () |(q104
                                                                                         (q107.run (q118.run i)) fun (a : q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run (q118.run i))))))))) => q16 (q35.run (q45.run
                                                                                         (q103.run (q107.run (q118.run i))))) (DFunLike.coe (β := fun (x : q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run
                                                                                         (q118.run i))))))))) => q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run (q118.run i))))))))) (q119 i) a)) - q104 (q107.run
                                                                                         (q118.run i)) (q16 (q35.run (q45.run (q103.run (q107.run (q118.run i))))))|) (q108 (q118.run i)))) : ℝ) (Sigma.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ)
                                                                                         (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () |(q104 (q107.run (q118.run i)) fun (a : q2 (q6.run (q8.run
                                                                                         (q15.run (q35.run (q45.run (q103.run (q107.run (q118.run i))))))))) => q16 (q35.run (q45.run (q103.run (q107.run (q118.run i))))) (DFunLike.coe
                                                                                         (β := fun (x : q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run (q118.run i))))))))) => q2 (q6.run (q8.run (q15.run (q35.run (q45.run
                                                                                         (q103.run (q107.run (q118.run i))))))))) (q119 i) a)) - q104 (q107.run (q118.run i)) (q16 (q35.run (q45.run (q103.run (q107.run (q118.run i))))))|)
                                                                                         (q108 (q118.run i))) : ℝ)) := (fun (q117 : Obj.El (HPerm A)) (q118 : Reidx q110) (q119 : (i : ShelfModel.Sample) → q2 (q6.run (q8.run (q15.run (q35.run
        (q45.run (q103.run (q107.run (q118.run i)))))))) ≃ q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run (q118.run i))))))))) (q120 : Rep q118.stage q117 q119) => have q121 := (Rep.reidx (@Rep.reidx _ q4 _ A _
        (@Rep.reidx _ q4 _ A _ (@Rep.reidx _ q4 _ A _ q37 q45) q103) q107) q118 :); have q122 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run
        (q118.run i))))))))) (@Transfer.Prog.models_empty q118.stage) q121 :); have q123 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q10 (q15.run (q35.run (q45.run (q103.run (q107.run (q118.run i))))))) q122
        (@Rep.reidx q110 q4 _ I _ (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ q49 q103) q107) q118) :); have q124 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q123 :); have q125 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q18 _ (fun i => q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run (q118.run i)))))))) → q10 (q15.run (q35.run (q45.run (q103.run (q107.run (q118.run i)))))))
        (@Transfer.Prog.models_empty q118.stage) q124 :); have q126 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q44 _ q43 _ (fun i => q46 (q103.run (q107.run (q118.run i)))) q125 (@Rep.reidx q110 q44 _ q43 _
        (@Rep.reidx _ q44 _ q43 _ (@Rep.reidx _ q44 _ q43 q46 q47 q103) q107) q118) :); have q156 := (fun (q127 : ShelfModel.Stage) => have q154 := (fun (q128 : ShelfModel.Sample → Type) (q129 : Rep q127 A q128) =>
        have q132 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q128 (@Transfer.Prog.models_empty q127) q129 :); have q152 := (fun (q130 : ShelfModel.Sample → Type) (q131 : Rep q127 I q130) =>
        have q133 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q130 q132 q131 :); have q134 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q133 :); have q151 := (fun (q135 : Reidx q127)
        (q136 : (i : ShelfModel.Sample) → q128 (q135.run i) → q130 (q135.run i)) (q137 : Rep q135.stage f q136) => have q138 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q128 (q135.run i))
        (@Transfer.Prog.models_empty q135.stage) (Rep.reidx q129 q135) :); have q139 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q128 (q135.run i)) q138 (Rep.reidx q129 q135) :);
        have q140 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q139 :); have q150 := (fun (q141 : Reidx q135.stage) (q142 : (i : ShelfModel.Sample) → q128 (q135.run (q141.run i)) ≃ q128 (q135.run (q141.run i)))
        (q143 : Rep q141.stage q117 q142) => have q144 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q128 (q135.run (q141.run i))) (@Transfer.Prog.models_empty q141.stage) (Rep.reidx (Rep.reidx q129 q135) q141) :);
        have q145 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q130 (q135.run (q141.run i))) q144 (Rep.reidx (Rep.reidx q131 q135) q141) :); have q146 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q18 _ f _
        (fun i => q136 (q141.run i)) q145 (Rep.reidx q137 q141) :); have q147 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 ≃ ρ.1.1.2) (HPerm A) _ q117 _ q142 q146 q143 :); have q148 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q145 :); have q149 := (@Transfer.Prog.fits q141.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × (ρ.1.1.2 ≃ ρ.1.1.2)) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (fun ρ a => ρ.1.2 (DFunLike.coe ρ.2 a))
        (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2 ≃ ρ.1.1.2) (HPerm A) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q18 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 q25 I) f) q117) q18 (fun i => ⟨⟨⟨⟨PUnit.unit, q128 (q135.run (q141.run i))⟩, q130 (q135.run (q141.run i))⟩, q136 (q141.run i)⟩, q142 i⟩) q147 q148 :);
        (Transfer.doneBase q141.stage _ q149 :) :); (Transfer.discharge _ _ (HPerm A) _ _ q140 q150 :) :); (Transfer.discharge _ _ q18 _ _ q134 q151 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q127 (Type 1) Type) q152 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q127 (Type 1) Type) q154 :) :); have q158 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q18 _ f _ (fun i => q16 (q35.run (q45.run (q103.run (q107.run
        (q118.run i)))))) q123 (Rep.reidx q157 q118) :); have q159 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 ≃ ρ.1.1.2) (HPerm A) _ q117 _ q119 q158 q120 :); have q160 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q156) _ q159 :); let q161 := (hrotate q117 f :); have q162 := (@Transfer.Prog.models_push q118.stage ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ρ.1.2) q18 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) q44 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q18) q43) q161 (fun i => ⟨⟨PUnit.unit, q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run
        (q118.run i)))))))) → q10 (q15.run (q35.run (q45.run (q103.run (q107.run (q118.run i))))))⟩, q46 (q103.run (q107.run (q118.run i)))⟩) (fun i a => q16 (q35.run (q45.run (q103.run (q107.run (q118.run i))))) (DFunLike.coe
        (q119 i) a)) q126 q160 :); have q163 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q162 :); let q168 := (ieval q101 q161 - q167 :); have q173 := (fun (q164 : ShelfModel.Stage) => have q171 := (fun
        (q165 : ShelfModel.Sample → ℝ) (q166 : Rep q164 q168 q165) => have q169 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q57 _ q168 _ q165 (@Transfer.Prog.models_empty q164) q166 :); have q170 := (Transfer.Prog.fits _ (fun ρ => ℝ)
        (fun ρ => |ρ.2|) _ q57 _ q169 (@Transfer.tr_std q164 Type ℝ) :); (Transfer.doneBase q164 _ q170 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q164 Type ℝ) q171 :) :); have q174 := (@instSubHy._proof_1 ℝ Real.instSub
        (ieval q101 q161) q167 :); have q175 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q57 _ (fun i => ℝ) q125 (@Transfer.tr_std q118.stage Type ℝ) :); have q176 := (Rep.reidx (@Rep.reidx _ q102 _ q101 q104 q105 q107) q118 :);
        have q177 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q102 _ q101 _ (fun i => q104 (q107.run (q118.run i))) q175 q176 :); have q178 := (@Transfer.Prog.models_push q118.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q18 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q102 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q18) q57) q101) q161 (fun i => ⟨⟨⟨PUnit.unit, q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run (q118.run i)))))))) → q10 (q15.run (q35.run
        (q45.run (q103.run (q107.run (q118.run i))))))⟩, ℝ⟩, q104 (q107.run (q118.run i))⟩) (fun i a => q16 (q35.run (q45.run (q103.run (q107.run (q118.run i))))) (DFunLike.coe (q119 i) a)) q177 q160 :);
        have q179 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q18 q57 q101 q161) _ q178 :); have q180 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q57 _ (ieval q101 q161) _ (fun i => q104 (q107.run (q118.run i)) fun a => q16
        (q35.run (q45.run (q103.run (q107.run (q118.run i))))) (DFunLike.coe (q119 i) a)) (@Transfer.Prog.models_empty q118.stage) q179 :); have q181 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q18 q57 q101 f) _
        (@Transfer.Prog.models_push _ _ _ q18 _ f _ _ q177 (Rep.reidx q157 q118)) :); have q182 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q57 _ q167 _ (fun i => q104 (q107.run (q118.run i)) (q16 (q35.run (q45.run (q103.run (q107.run
        (q118.run i))))))) q180 q181 :); have q183 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q57 _ q168 _ (fun i => (q104 (q107.run (q118.run i)) fun a => q16 (q35.run (q45.run (q103.run (q107.run (q118.run i))))) (DFunLike.coe
        (q119 i) a)) - q104 (q107.run (q118.run i)) (q16 (q35.run (q45.run (q103.run (q107.run (q118.run i))))))) (@Transfer.Prog.models_empty q118.stage) (Transfer.Prog.rep_read _ _ _ _ _ q174 _ q182) :);
        have q184 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q173) _ q183 :); have q185 := (Transfer.rep_rewrite _ _ _ (@internal_abs ℝ _ _ _) _ _ q184 :); have q186 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q57 _
        (|q168|) _ (fun i => |(q104 (q107.run (q118.run i)) fun a => q16 (q35.run (q45.run (q103.run (q107.run (q118.run i))))) (DFunLike.coe (q119 i) a)) - q104 (q107.run (q118.run i)) (q16 (q35.run (q45.run (q103.run (q107.run
        (q118.run i))))))|) (@Transfer.Prog.models_empty q118.stage) q185 :); have q187 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q57 _ q106 _ (fun i => q108 (q118.run i)) q186 (Rep.reidx q109 q118) :);
        have q188 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q187 :); (Transfer.tr_arrow _ _ _ _ q163 q188 :) :); have q190 := (@Transfer.tr_all q110 (HPerm A) (fun i => q2 (q6.run (q8.run (q15.run (q35.run (q45.run
        (q103.run (q107.run i))))))) ≃ q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run i)))))))) (fun σ => hrotate σ f ∈ q43 → |ieval q101 (hrotate σ f) - q167| ≤ q106) (fun i σ => (fun a => q16 (q35.run (q45.run (q103.run
        (q107.run i)))) (DFunLike.coe σ a)) ∈ q46 (q103.run (q107.run i)) → |(q104 (q107.run i) fun a => q16 (q35.run (q45.run (q103.run (q107.run i)))) (DFunLike.coe σ a)) - q104 (q107.run i) (q16 (q35.run (q45.run (q103.run
        (q107.run i)))))| ≤ q108 i) q116 q189 :); have q353 := (fun (q191 : Obj.El q192) (q193 : Reidx q110) (q194 : (i : ShelfModel.Sample) → q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run (q193.run i)))))))) → Bool)
        (q195 : Rep q193.stage q191 q194) => have q196 := (Rep.reidx (@Rep.reidx _ q4 _ A _ (@Rep.reidx _ q4 _ A _ (@Rep.reidx _ q4 _ A _ q37 q45) q103) q107) q193 :); have q197 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _
        (fun i => q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run (q193.run i))))))))) (@Transfer.Prog.models_empty q193.stage) q196 :); have q198 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q10
        (q15.run (q35.run (q45.run (q103.run (q107.run (q193.run i))))))) q197 (@Rep.reidx q110 q4 _ I _ (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ q49 q103) q107) q193) :); have q199 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q198 :); have q351 := (fun (q200 : Obj.El q18) (q201 : Reidx q193.stage) (q202 : (i : ShelfModel.Sample) → q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run (q193.run (q201.run i))))))))) → q10
        (q15.run (q35.run (q45.run (q103.run (q107.run (q193.run (q201.run i)))))))) (q203 : Rep q201.stage q200 q202) => have q204 := (Rep.reidx (@Rep.reidx q110 q4 _ I _ (@Rep.reidx _ q4 _ I _
        (@Rep.reidx _ q4 _ I _ q49 q103) q107) q193) q201 :); have q205 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run (q193.run (q201.run i))))))))))
        (@Transfer.Prog.models_empty q201.stage) (@Rep.reidx _ q4 _ A _ q196 q201) :); have q206 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q10 (q15.run (q35.run (q45.run (q103.run (q107.run (q193.run
        (q201.run i)))))))) q205 q204 :); have q207 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q206 :); have q216 := (Rep.reidx (@Rep.reidx q110 q44 _ q43 _ (@Rep.reidx _ q44 _ q43 _
        (@Rep.reidx _ q44 _ q43 q46 q47 q103) q107) q193) q201 :); have q349 : (∀ (q208 : Obj.El q18) (q209 : Reidx q201.stage) (q210 : (i : ShelfModel.Sample) → q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run (q193.run
                                                                     (q201.run (q209.run i)))))))))) → q10 (q15.run (q35.run (q45.run (q103.run (q107.run (q193.run (q201.run (q209.run i))))))))), Rep q209.stage (α := fun
                                                                     (i : ShelfModel.Sample) => q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run (q193.run (q201.run (q209.run i)))))))))) → q10 (q15.run (q35.run (q45.run
                                                                     (q103.run (q107.run (q193.run (q201.run (q209.run i))))))))) q208 q210 → Transfer.Tr q209.stage (Transfer.Prog.readProp ((ρ : (ρ : (_ : Unit) × Type) × Finset (ρ.snd
                                                                     (β := fun (ρ : Unit) => Type))) × ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Finset (ρ.snd (β := fun (ρ : Unit) => Type))).snd (β := fun (ρ : Unit) => Type)) (fun
                                                                     (ρ : (ρ : (ρ : (_ : Unit) × Type) × Finset (ρ.snd (β := fun (ρ : Unit) => Type))) × ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Finset (ρ.snd (β := fun (ρ : Unit) =>
                                                                     Type))).snd (β := fun (ρ : Unit) => Type)) => ρ.snd (β := fun (ρ : (ρ : (_ : Unit) × Type) × Finset (ρ.snd (β := fun (ρ : Unit) => Type))) => ρ.fst (β := fun
                                                                     (ρ : (_ : Unit) × Type) => Finset (ρ.snd (β := fun (ρ : Unit) => Type))).snd (β := fun (ρ : Unit) => Type)) ∈ ρ.fst (β := fun (ρ : (ρ : (_ : Unit) × Type) × Finset (ρ.snd
                                                                     (β := fun (ρ : Unit) => Type))) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Finset (ρ.snd (β := fun (ρ : Unit) => Type))).snd (β := fun (ρ : Unit) => Type)).snd
                                                                     (β := fun (ρ : (_ : Unit) × Type) => Finset (ρ.snd (β := fun (ρ : Unit) => Type)))) (Transfer.Prog.push ((ρ : (_ : Unit) × Type) × Finset (ρ.snd (β := fun (ρ : Unit) =>
                                                                     Type))) (fun (ρ : (ρ : (_ : Unit) × Type) × Finset (ρ.snd (β := fun (ρ : Unit) => Type))) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Finset (ρ.snd (β := fun
                                                                     (ρ : Unit) => Type))).snd (β := fun (ρ : Unit) => Type)) q18 (Transfer.Prog.push ((_ : Unit) × Type) (fun (ρ : (_ : Unit) × Type) => Finset (ρ.snd (β := fun (ρ : Unit) =>
                                                                     Type))) q44 (Transfer.Prog.push Unit (fun (ρ : Unit) => Type) q4 Transfer.Prog.empty q18) q43) q200) → Transfer.Prog.readProp ((ρ : (ρ : (_ : Unit) × Type) × Finset (ρ.snd
                                                                     (β := fun (ρ : Unit) => Type))) × ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Finset (ρ.snd (β := fun (ρ : Unit) => Type))).snd (β := fun (ρ : Unit) => Type)) (fun
                                                                     (ρ : (ρ : (ρ : (_ : Unit) × Type) × Finset (ρ.snd (β := fun (ρ : Unit) => Type))) × ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Finset (ρ.snd (β := fun (ρ : Unit) =>
                                                                     Type))).snd (β := fun (ρ : Unit) => Type)) => ρ.snd (β := fun (ρ : (ρ : (_ : Unit) × Type) × Finset (ρ.snd (β := fun (ρ : Unit) => Type))) => ρ.fst (β := fun
                                                                     (ρ : (_ : Unit) × Type) => Finset (ρ.snd (β := fun (ρ : Unit) => Type))).snd (β := fun (ρ : Unit) => Type)) ∈ ρ.fst (β := fun (ρ : (ρ : (_ : Unit) × Type) × Finset (ρ.snd
                                                                     (β := fun (ρ : Unit) => Type))) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Finset (ρ.snd (β := fun (ρ : Unit) => Type))).snd (β := fun (ρ : Unit) => Type)).snd
                                                                     (β := fun (ρ : (_ : Unit) × Type) => Finset (ρ.snd (β := fun (ρ : Unit) => Type)))) (Transfer.Prog.push ((ρ : (_ : Unit) × Type) × Finset (ρ.snd (β := fun (ρ : Unit) =>
                                                                     Type))) (fun (ρ : (ρ : (_ : Unit) × Type) × Finset (ρ.snd (β := fun (ρ : Unit) => Type))) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Finset (ρ.snd (β := fun
                                                                     (ρ : Unit) => Type))).snd (β := fun (ρ : Unit) => Type)) q18 (Transfer.Prog.push ((_ : Unit) × Type) (fun (ρ : (_ : Unit) × Type) => Finset (ρ.snd (β := fun (ρ : Unit) =>
                                                                     Type))) q44 (Transfer.Prog.push Unit (fun (ρ : Unit) => Type) q4 Transfer.Prog.empty q18) q43) q208) → Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset
                                                                     (ρ.snd (β := fun (x : PUnit.{1}) => Type))) × ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))).snd (β := fun
                                                                     (x : PUnit.{1}) => Type)) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) × ρ.fst (β := fun
                                                                     (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))).snd (β := fun (x : PUnit.{1}) => Type)) => ρ.snd (β := fun
                                                                     (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun
                                                                     (x : PUnit.{1}) => Type))).snd (β := fun (x : PUnit.{1}) => Type)) ∈ ρ.fst (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd (β := fun (x : PUnit.{1}) =>
                                                                     Type))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))).snd (β := fun (x : PUnit.{1}) => Type)).snd (β := fun
                                                                     (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type)))) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd (β := fun
                                                                     (x : PUnit.{1}) => Type))) (fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) =>
                                                                     Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))).snd (β := fun (x : PUnit.{1}) => Type)) q18 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun
                                                                     (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) q44 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) =>
                                                                     Type) q4 Transfer.Prog.empty q18) q43) (hsplice q191 q200 q208)) → Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd (β := fun (x : PUnit.{1}) =>
                                                                     Type))) × ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))).snd (β := fun (x : PUnit.{1}) => Type)) (fun
                                                                     (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) × ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun
                                                                     (x : PUnit.{1}) => Type))).snd (β := fun (x : PUnit.{1}) => Type)) => ρ.snd (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd (β := fun (x : PUnit.{1}) =>
                                                                     Type))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))).snd (β := fun (x : PUnit.{1}) => Type)) ∈ ρ.fst (β := fun
                                                                     (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun
                                                                     (x : PUnit.{1}) => Type))).snd (β := fun (x : PUnit.{1}) => Type)).snd (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))))
                                                                     (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) (fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd (β := fun
                                                                     (x : PUnit.{1}) => Type))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))).snd (β := fun (x : PUnit.{1}) =>
                                                                     Type)) q18 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) q44
                                                                     (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) q4 Transfer.Prog.empty q18) q43) (hsplice q191 q208 q200)) → Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ)
                                                                     (fun (ρ : (_ : (_ : Unit) × ℝ) × ℝ) => ρ.fst (β := fun (ρ : (_ : Unit) × ℝ) => ℝ).snd (β := fun (ρ : Unit) => ℝ) ≤ ρ.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ))
                                                                     (Transfer.Prog.push ((_ : Unit) × ℝ) (fun (ρ : (_ : Unit) × ℝ) => ℝ) q57 (Transfer.Prog.push Unit (fun (ρ : Unit) => ℝ) q57 Transfer.Prog.empty |ieval q101
                                                                     (hsplice q191 q200 q208) + ieval q101 (hsplice q191 q208 q200) - (ieval q101 q200 + ieval q101 q208)|) q106)) fun (i : ShelfModel.Sample) => Membership.mem (α := Sigma.snd
                                                                     (β := fun (ρ : Unit) => Type) (Sigma.fst (β := fun (ρ : (_ : Unit) × Type) => Finset (ρ.snd (β := fun (ρ : Unit) => Type))) (Sigma.fst (β := fun
                                                                     (ρ : (ρ : (_ : Unit) × Type) × Finset (ρ.snd (β := fun (ρ : Unit) => Type))) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Finset (ρ.snd (β := fun (ρ : Unit) =>
                                                                     Type))).snd (β := fun (ρ : Unit) => Type)) (Sigma.mk (β := fun (ρ : (ρ : (_ : Unit) × Type) × Finset (ρ.snd (β := fun (ρ : Unit) => Type))) => ρ.fst (β := fun
                                                                     (ρ : (_ : Unit) × Type) => Finset (ρ.snd (β := fun (ρ : Unit) => Type))).snd (β := fun (ρ : Unit) => Type)) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type) => Finset (ρ.snd
                                                                     (β := fun (ρ : Unit) => Type))) (Sigma.mk (β := fun (ρ : Unit) => Type) () (q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run (q193.run (q201.run
                                                                     (q209.run i)))))))))) → q10 (q15.run (q35.run (q45.run (q103.run (q107.run (q193.run (q201.run (q209.run i)))))))))) (q46 (q103.run (q107.run (q193.run (q201.run
                                                                     (q209.run i))))))) (q202 (q209.run i)))))) (γ := Finset (Sigma.snd (β := fun (ρ : Unit) => Type) (Sigma.fst (β := fun (ρ : (_ : Unit) × Type) => Finset (ρ.snd (β := fun
                                                                     (ρ : Unit) => Type))) (Sigma.fst (β := fun (ρ : (ρ : (_ : Unit) × Type) × Finset (ρ.snd (β := fun (ρ : Unit) => Type))) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) =>
                                                                     Finset (ρ.snd (β := fun (ρ : Unit) => Type))).snd (β := fun (ρ : Unit) => Type)) (Sigma.mk (β := fun (ρ : (ρ : (_ : Unit) × Type) × Finset (ρ.snd (β := fun (ρ : Unit) =>
                                                                     Type))) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Finset (ρ.snd (β := fun (ρ : Unit) => Type))).snd (β := fun (ρ : Unit) => Type)) (Sigma.mk (β := fun
                                                                     (ρ : (_ : Unit) × Type) => Finset (ρ.snd (β := fun (ρ : Unit) => Type))) (Sigma.mk (β := fun (ρ : Unit) => Type) () (q2 (q6.run (q8.run (q15.run (q35.run (q45.run
                                                                     (q103.run (q107.run (q193.run (q201.run (q209.run i)))))))))) → q10 (q15.run (q35.run (q45.run (q103.run (q107.run (q193.run (q201.run (q209.run i)))))))))) (q46 (q103.run
                                                                     (q107.run (q193.run (q201.run (q209.run i))))))) (q202 (q209.run i))))))) (Sigma.snd (β := fun (ρ : (_ : Unit) × Type) => Finset (ρ.snd (β := fun (ρ : Unit) => Type)))
                                                                     (Sigma.fst (β := fun (ρ : (ρ : (_ : Unit) × Type) × Finset (ρ.snd (β := fun (ρ : Unit) => Type))) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Finset (ρ.snd (β := fun
                                                                     (ρ : Unit) => Type))).snd (β := fun (ρ : Unit) => Type)) (Sigma.mk (β := fun (ρ : (ρ : (_ : Unit) × Type) × Finset (ρ.snd (β := fun (ρ : Unit) => Type))) => ρ.fst
                                                                     (β := fun (ρ : (_ : Unit) × Type) => Finset (ρ.snd (β := fun (ρ : Unit) => Type))).snd (β := fun (ρ : Unit) => Type)) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type) => Finset
                                                                     (ρ.snd (β := fun (ρ : Unit) => Type))) (Sigma.mk (β := fun (ρ : Unit) => Type) () (q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run (q193.run (q201.run
                                                                     (q209.run i)))))))))) → q10 (q15.run (q35.run (q45.run (q103.run (q107.run (q193.run (q201.run (q209.run i)))))))))) (q46 (q103.run (q107.run (q193.run (q201.run
                                                                     (q209.run i))))))) (q202 (q209.run i)))) : Finset (Sigma.snd (β := fun (ρ : Unit) => Type) (Sigma.fst (β := fun (ρ : (_ : Unit) × Type) => Finset (ρ.snd (β := fun
                                                                     (ρ : Unit) => Type))) (Sigma.fst (β := fun (ρ : (ρ : (_ : Unit) × Type) × Finset (ρ.snd (β := fun (ρ : Unit) => Type))) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) =>
                                                                     Finset (ρ.snd (β := fun (ρ : Unit) => Type))).snd (β := fun (ρ : Unit) => Type)) (Sigma.mk (β := fun (ρ : (ρ : (_ : Unit) × Type) × Finset (ρ.snd (β := fun (ρ : Unit) =>
                                                                     Type))) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Finset (ρ.snd (β := fun (ρ : Unit) => Type))).snd (β := fun (ρ : Unit) => Type)) (Sigma.mk (β := fun
                                                                     (ρ : (_ : Unit) × Type) => Finset (ρ.snd (β := fun (ρ : Unit) => Type))) (Sigma.mk (β := fun (ρ : Unit) => Type) () (q2 (q6.run (q8.run (q15.run (q35.run (q45.run
                                                                     (q103.run (q107.run (q193.run (q201.run (q209.run i)))))))))) → q10 (q15.run (q35.run (q45.run (q103.run (q107.run (q193.run (q201.run (q209.run i)))))))))) (q46 (q103.run
                                                                     (q107.run (q193.run (q201.run (q209.run i))))))) (q202 (q209.run i))))))) (Sigma.snd (β := fun (ρ : (ρ : (_ : Unit) × Type) × Finset (ρ.snd (β := fun (ρ : Unit) =>
                                                                     Type))) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Finset (ρ.snd (β := fun (ρ : Unit) => Type))).snd (β := fun (ρ : Unit) => Type)) (Sigma.mk (β := fun
                                                                     (ρ : (ρ : (_ : Unit) × Type) × Finset (ρ.snd (β := fun (ρ : Unit) => Type))) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Finset (ρ.snd (β := fun (ρ : Unit) =>
                                                                     Type))).snd (β := fun (ρ : Unit) => Type)) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type) => Finset (ρ.snd (β := fun (ρ : Unit) => Type))) (Sigma.mk (β := fun (ρ : Unit) =>
                                                                     Type) () (q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run (q193.run (q201.run (q209.run i)))))))))) → q10 (q15.run (q35.run (q45.run (q103.run (q107.run
                                                                     (q193.run (q201.run (q209.run i)))))))))) (q46 (q103.run (q107.run (q193.run (q201.run (q209.run i))))))) (q202 (q209.run i))) : Sigma.snd (β := fun (ρ : Unit) => Type)
                                                                     (Sigma.fst (β := fun (ρ : (_ : Unit) × Type) => Finset (ρ.snd (β := fun (ρ : Unit) => Type))) (Sigma.fst (β := fun (ρ : (ρ : (_ : Unit) × Type) × Finset (ρ.snd (β := fun
                                                                     (ρ : Unit) => Type))) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Finset (ρ.snd (β := fun (ρ : Unit) => Type))).snd (β := fun (ρ : Unit) => Type)) (Sigma.mk (β := fun
                                                                     (ρ : (ρ : (_ : Unit) × Type) × Finset (ρ.snd (β := fun (ρ : Unit) => Type))) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Finset (ρ.snd (β := fun (ρ : Unit) =>
                                                                     Type))).snd (β := fun (ρ : Unit) => Type)) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type) => Finset (ρ.snd (β := fun (ρ : Unit) => Type))) (Sigma.mk (β := fun (ρ : Unit) =>
                                                                     Type) () (q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run (q193.run (q201.run (q209.run i)))))))))) → q10 (q15.run (q35.run (q45.run (q103.run (q107.run
                                                                     (q193.run (q201.run (q209.run i)))))))))) (q46 (q103.run (q107.run (q193.run (q201.run (q209.run i))))))) (q202 (q209.run i)))))) → Membership.mem (α := Sigma.snd
                                                                     (β := fun (ρ : Unit) => Type) (Sigma.fst (β := fun (ρ : (_ : Unit) × Type) => Finset (ρ.snd (β := fun (ρ : Unit) => Type))) (Sigma.fst (β := fun
                                                                     (ρ : (ρ : (_ : Unit) × Type) × Finset (ρ.snd (β := fun (ρ : Unit) => Type))) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Finset (ρ.snd (β := fun (ρ : Unit) =>
                                                                     Type))).snd (β := fun (ρ : Unit) => Type)) (Sigma.mk (β := fun (ρ : (ρ : (_ : Unit) × Type) × Finset (ρ.snd (β := fun (ρ : Unit) => Type))) => ρ.fst (β := fun
                                                                     (ρ : (_ : Unit) × Type) => Finset (ρ.snd (β := fun (ρ : Unit) => Type))).snd (β := fun (ρ : Unit) => Type)) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type) => Finset (ρ.snd
                                                                     (β := fun (ρ : Unit) => Type))) (Sigma.mk (β := fun (ρ : Unit) => Type) () (q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run (q193.run (q201.run
                                                                     (q209.run i)))))))))) → q10 (q15.run (q35.run (q45.run (q103.run (q107.run (q193.run (q201.run (q209.run i)))))))))) (q46 (q103.run (q107.run (q193.run (q201.run
                                                                     (q209.run i))))))) (q210 i))))) (γ := Finset (Sigma.snd (β := fun (ρ : Unit) => Type) (Sigma.fst (β := fun (ρ : (_ : Unit) × Type) => Finset (ρ.snd (β := fun (ρ : Unit) =>
                                                                     Type))) (Sigma.fst (β := fun (ρ : (ρ : (_ : Unit) × Type) × Finset (ρ.snd (β := fun (ρ : Unit) => Type))) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Finset (ρ.snd
                                                                     (β := fun (ρ : Unit) => Type))).snd (β := fun (ρ : Unit) => Type)) (Sigma.mk (β := fun (ρ : (ρ : (_ : Unit) × Type) × Finset (ρ.snd (β := fun (ρ : Unit) => Type))) =>
                                                                     ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Finset (ρ.snd (β := fun (ρ : Unit) => Type))).snd (β := fun (ρ : Unit) => Type)) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type) =>
                                                                     Finset (ρ.snd (β := fun (ρ : Unit) => Type))) (Sigma.mk (β := fun (ρ : Unit) => Type) () (q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run (q193.run
                                                                     (q201.run (q209.run i)))))))))) → q10 (q15.run (q35.run (q45.run (q103.run (q107.run (q193.run (q201.run (q209.run i)))))))))) (q46 (q103.run (q107.run (q193.run (q201.run
                                                                     (q209.run i))))))) (q210 i)))))) (Sigma.snd (β := fun (ρ : (_ : Unit) × Type) => Finset (ρ.snd (β := fun (ρ : Unit) => Type))) (Sigma.fst (β := fun
                                                                     (ρ : (ρ : (_ : Unit) × Type) × Finset (ρ.snd (β := fun (ρ : Unit) => Type))) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Finset (ρ.snd (β := fun (ρ : Unit) =>
                                                                     Type))).snd (β := fun (ρ : Unit) => Type)) (Sigma.mk (β := fun (ρ : (ρ : (_ : Unit) × Type) × Finset (ρ.snd (β := fun (ρ : Unit) => Type))) => ρ.fst (β := fun
                                                                     (ρ : (_ : Unit) × Type) => Finset (ρ.snd (β := fun (ρ : Unit) => Type))).snd (β := fun (ρ : Unit) => Type)) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type) => Finset (ρ.snd
                                                                     (β := fun (ρ : Unit) => Type))) (Sigma.mk (β := fun (ρ : Unit) => Type) () (q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run (q193.run (q201.run
                                                                     (q209.run i)))))))))) → q10 (q15.run (q35.run (q45.run (q103.run (q107.run (q193.run (q201.run (q209.run i)))))))))) (q46 (q103.run (q107.run (q193.run (q201.run
                                                                     (q209.run i))))))) (q210 i))) : Finset (Sigma.snd (β := fun (ρ : Unit) => Type) (Sigma.fst (β := fun (ρ : (_ : Unit) × Type) => Finset (ρ.snd (β := fun (ρ : Unit) =>
                                                                     Type))) (Sigma.fst (β := fun (ρ : (ρ : (_ : Unit) × Type) × Finset (ρ.snd (β := fun (ρ : Unit) => Type))) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Finset (ρ.snd
                                                                     (β := fun (ρ : Unit) => Type))).snd (β := fun (ρ : Unit) => Type)) (Sigma.mk (β := fun (ρ : (ρ : (_ : Unit) × Type) × Finset (ρ.snd (β := fun (ρ : Unit) => Type))) =>
                                                                     ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Finset (ρ.snd (β := fun (ρ : Unit) => Type))).snd (β := fun (ρ : Unit) => Type)) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type) =>
                                                                     Finset (ρ.snd (β := fun (ρ : Unit) => Type))) (Sigma.mk (β := fun (ρ : Unit) => Type) () (q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run (q193.run
                                                                     (q201.run (q209.run i)))))))))) → q10 (q15.run (q35.run (q45.run (q103.run (q107.run (q193.run (q201.run (q209.run i)))))))))) (q46 (q103.run (q107.run (q193.run (q201.run
                                                                     (q209.run i))))))) (q210 i)))))) (Sigma.snd (β := fun (ρ : (ρ : (_ : Unit) × Type) × Finset (ρ.snd (β := fun (ρ : Unit) => Type))) => ρ.fst (β := fun
                                                                     (ρ : (_ : Unit) × Type) => Finset (ρ.snd (β := fun (ρ : Unit) => Type))).snd (β := fun (ρ : Unit) => Type)) (Sigma.mk (β := fun (ρ : (ρ : (_ : Unit) × Type) × Finset
                                                                     (ρ.snd (β := fun (ρ : Unit) => Type))) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Finset (ρ.snd (β := fun (ρ : Unit) => Type))).snd (β := fun (ρ : Unit) => Type))
                                                                     (Sigma.mk (β := fun (ρ : (_ : Unit) × Type) => Finset (ρ.snd (β := fun (ρ : Unit) => Type))) (Sigma.mk (β := fun (ρ : Unit) => Type) () (q2 (q6.run (q8.run (q15.run
                                                                     (q35.run (q45.run (q103.run (q107.run (q193.run (q201.run (q209.run i)))))))))) → q10 (q15.run (q35.run (q45.run (q103.run (q107.run (q193.run (q201.run
                                                                     (q209.run i)))))))))) (q46 (q103.run (q107.run (q193.run (q201.run (q209.run i))))))) (q210 i)) : Sigma.snd (β := fun (ρ : Unit) => Type) (Sigma.fst (β := fun
                                                                     (ρ : (_ : Unit) × Type) => Finset (ρ.snd (β := fun (ρ : Unit) => Type))) (Sigma.fst (β := fun (ρ : (ρ : (_ : Unit) × Type) × Finset (ρ.snd (β := fun (ρ : Unit) =>
                                                                     Type))) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Finset (ρ.snd (β := fun (ρ : Unit) => Type))).snd (β := fun (ρ : Unit) => Type)) (Sigma.mk (β := fun
                                                                     (ρ : (ρ : (_ : Unit) × Type) × Finset (ρ.snd (β := fun (ρ : Unit) => Type))) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Finset (ρ.snd (β := fun (ρ : Unit) =>
                                                                     Type))).snd (β := fun (ρ : Unit) => Type)) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type) => Finset (ρ.snd (β := fun (ρ : Unit) => Type))) (Sigma.mk (β := fun (ρ : Unit) =>
                                                                     Type) () (q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run (q193.run (q201.run (q209.run i)))))))))) → q10 (q15.run (q35.run (q45.run (q103.run (q107.run
                                                                     (q193.run (q201.run (q209.run i)))))))))) (q46 (q103.run (q107.run (q193.run (q201.run (q209.run i))))))) (q210 i))))) → Membership.mem (α := Sigma.snd (β := fun
                                                                     (x : PUnit.{1}) => Type) (Sigma.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) (Sigma.fst (β := fun
                                                                     (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun
                                                                     (x : PUnit.{1}) => Type))).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd (β := fun (x : PUnit.{1}) =>
                                                                     Type))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun
                                                                     (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (q2 (q6.run (q8.run (q15.run
                                                                     (q35.run (q45.run (q103.run (q107.run (q193.run (q201.run (q209.run i)))))))))) → q10 (q15.run (q35.run (q45.run (q103.run (q107.run (q193.run (q201.run
                                                                     (q209.run i)))))))))) (q46 (q103.run (q107.run (q193.run (q201.run (q209.run i))))))) (splice (q194 (q201.run (q209.run i))) (q202 (q209.run i)) (q210 i)))))) (γ := Finset
                                                                     (Sigma.snd (β := fun (x : PUnit.{1}) => Type) (Sigma.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) (Sigma.fst (β := fun
                                                                     (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun
                                                                     (x : PUnit.{1}) => Type))).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd (β := fun (x : PUnit.{1}) =>
                                                                     Type))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun
                                                                     (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (q2 (q6.run (q8.run (q15.run
                                                                     (q35.run (q45.run (q103.run (q107.run (q193.run (q201.run (q209.run i)))))))))) → q10 (q15.run (q35.run (q45.run (q103.run (q107.run (q193.run (q201.run
                                                                     (q209.run i)))))))))) (q46 (q103.run (q107.run (q193.run (q201.run (q209.run i))))))) (splice (q194 (q201.run (q209.run i))) (q202 (q209.run i)) (q210 i))))))) (Sigma.snd
                                                                     (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) (Sigma.fst (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd
                                                                     (β := fun (x : PUnit.{1}) => Type))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))).snd (β := fun (x : PUnit.{1}) =>
                                                                     Type)) (Sigma.mk (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset
                                                                     (ρ.snd (β := fun (x : PUnit.{1}) => Type))).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun
                                                                     (x : PUnit.{1}) => Type))) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run (q193.run (q201.run
                                                                     (q209.run i)))))))))) → q10 (q15.run (q35.run (q45.run (q103.run (q107.run (q193.run (q201.run (q209.run i)))))))))) (q46 (q103.run (q107.run (q193.run (q201.run
                                                                     (q209.run i))))))) (splice (q194 (q201.run (q209.run i))) (q202 (q209.run i)) (q210 i)))) : Finset (Sigma.snd (β := fun (x : PUnit.{1}) => Type) (Sigma.fst (β := fun
                                                                     (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) (Sigma.fst (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd (β := fun
                                                                     (x : PUnit.{1}) => Type))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))).snd (β := fun (x : PUnit.{1}) => Type))
                                                                     (Sigma.mk (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd
                                                                     (β := fun (x : PUnit.{1}) => Type))).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) =>
                                                                     Type))) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run (q193.run (q201.run
                                                                     (q209.run i)))))))))) → q10 (q15.run (q35.run (q45.run (q103.run (q107.run (q193.run (q201.run (q209.run i)))))))))) (q46 (q103.run (q107.run (q193.run (q201.run
                                                                     (q209.run i))))))) (splice (q194 (q201.run (q209.run i))) (q202 (q209.run i)) (q210 i))))))) (Sigma.snd (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd
                                                                     (β := fun (x : PUnit.{1}) => Type))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))).snd (β := fun (x : PUnit.{1}) =>
                                                                     Type)) (Sigma.mk (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset
                                                                     (ρ.snd (β := fun (x : PUnit.{1}) => Type))).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun
                                                                     (x : PUnit.{1}) => Type))) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run (q193.run (q201.run
                                                                     (q209.run i)))))))))) → q10 (q15.run (q35.run (q45.run (q103.run (q107.run (q193.run (q201.run (q209.run i)))))))))) (q46 (q103.run (q107.run (q193.run (q201.run
                                                                     (q209.run i))))))) (splice (q194 (q201.run (q209.run i))) (q202 (q209.run i)) (q210 i))) : Sigma.snd (β := fun (x : PUnit.{1}) => Type) (Sigma.fst (β := fun
                                                                     (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) (Sigma.fst (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd (β := fun
                                                                     (x : PUnit.{1}) => Type))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))).snd (β := fun (x : PUnit.{1}) => Type))
                                                                     (Sigma.mk (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd
                                                                     (β := fun (x : PUnit.{1}) => Type))).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) =>
                                                                     Type))) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run (q193.run (q201.run
                                                                     (q209.run i)))))))))) → q10 (q15.run (q35.run (q45.run (q103.run (q107.run (q193.run (q201.run (q209.run i)))))))))) (q46 (q103.run (q107.run (q193.run (q201.run
                                                                     (q209.run i))))))) (splice (q194 (q201.run (q209.run i))) (q202 (q209.run i)) (q210 i)))))) → Membership.mem (α := Sigma.snd (β := fun (x : PUnit.{1}) => Type) (Sigma.fst
                                                                     (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) (Sigma.fst (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd
                                                                     (β := fun (x : PUnit.{1}) => Type))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))).snd (β := fun (x : PUnit.{1}) =>
                                                                     Type)) (Sigma.mk (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset
                                                                     (ρ.snd (β := fun (x : PUnit.{1}) => Type))).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun
                                                                     (x : PUnit.{1}) => Type))) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run (q193.run (q201.run
                                                                     (q209.run i)))))))))) → q10 (q15.run (q35.run (q45.run (q103.run (q107.run (q193.run (q201.run (q209.run i)))))))))) (q46 (q103.run (q107.run (q193.run (q201.run
                                                                     (q209.run i))))))) (splice (q194 (q201.run (q209.run i))) (q210 i) (q202 (q209.run i))))))) (γ := Finset (Sigma.snd (β := fun (x : PUnit.{1}) => Type) (Sigma.fst (β := fun
                                                                     (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) (Sigma.fst (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd (β := fun
                                                                     (x : PUnit.{1}) => Type))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))).snd (β := fun (x : PUnit.{1}) => Type))
                                                                     (Sigma.mk (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd
                                                                     (β := fun (x : PUnit.{1}) => Type))).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) =>
                                                                     Type))) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run (q193.run (q201.run
                                                                     (q209.run i)))))))))) → q10 (q15.run (q35.run (q45.run (q103.run (q107.run (q193.run (q201.run (q209.run i)))))))))) (q46 (q103.run (q107.run (q193.run (q201.run
                                                                     (q209.run i))))))) (splice (q194 (q201.run (q209.run i))) (q210 i) (q202 (q209.run i)))))))) (Sigma.snd (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun
                                                                     (x : PUnit.{1}) => Type))) (Sigma.fst (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) => ρ.fst (β := fun
                                                                     (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun
                                                                     (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun
                                                                     (x : PUnit.{1}) => Type))).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type)))
                                                                     (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run (q193.run (q201.run (q209.run i)))))))))) → q10
                                                                     (q15.run (q35.run (q45.run (q103.run (q107.run (q193.run (q201.run (q209.run i)))))))))) (q46 (q103.run (q107.run (q193.run (q201.run (q209.run i))))))) (splice (q194
                                                                     (q201.run (q209.run i))) (q210 i) (q202 (q209.run i))))) : Finset (Sigma.snd (β := fun (x : PUnit.{1}) => Type) (Sigma.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset
                                                                     (ρ.snd (β := fun (x : PUnit.{1}) => Type))) (Sigma.fst (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) => ρ.fst (β := fun
                                                                     (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun
                                                                     (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun
                                                                     (x : PUnit.{1}) => Type))).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type)))
                                                                     (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run (q193.run (q201.run (q209.run i)))))))))) → q10
                                                                     (q15.run (q35.run (q45.run (q103.run (q107.run (q193.run (q201.run (q209.run i)))))))))) (q46 (q103.run (q107.run (q193.run (q201.run (q209.run i))))))) (splice (q194
                                                                     (q201.run (q209.run i))) (q210 i) (q202 (q209.run i)))))))) (Sigma.snd (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) =>
                                                                     ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun
                                                                     (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun
                                                                     (x : PUnit.{1}) => Type))).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type)))
                                                                     (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run (q193.run (q201.run (q209.run i)))))))))) → q10
                                                                     (q15.run (q35.run (q45.run (q103.run (q107.run (q193.run (q201.run (q209.run i)))))))))) (q46 (q103.run (q107.run (q193.run (q201.run (q209.run i))))))) (splice (q194
                                                                     (q201.run (q209.run i))) (q210 i) (q202 (q209.run i)))) : Sigma.snd (β := fun (x : PUnit.{1}) => Type) (Sigma.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd
                                                                     (β := fun (x : PUnit.{1}) => Type))) (Sigma.fst (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) => ρ.fst (β := fun
                                                                     (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun
                                                                     (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type))) => ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun
                                                                     (x : PUnit.{1}) => Type))).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => Finset (ρ.snd (β := fun (x : PUnit.{1}) => Type)))
                                                                     (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run (q193.run (q201.run (q209.run i)))))))))) → q10
                                                                     (q15.run (q35.run (q45.run (q103.run (q107.run (q193.run (q201.run (q209.run i)))))))))) (q46 (q103.run (q107.run (q193.run (q201.run (q209.run i))))))) (splice (q194
                                                                     (q201.run (q209.run i))) (q210 i) (q202 (q209.run i))))))) → LE.le (α := ℝ) (Sigma.snd (β := fun (ρ : Unit) => ℝ) (Sigma.fst (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk
                                                                     (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () |q104 (q107.run (q193.run (q201.run (q209.run i)))) (splice (q194 (q201.run (q209.run i)))
                                                                     (q202 (q209.run i)) (q210 i)) + q104 (q107.run (q193.run (q201.run (q209.run i)))) (splice (q194 (q201.run (q209.run i))) (q210 i) (q202 (q209.run i))) - (q104 (q107.run
                                                                     (q193.run (q201.run (q209.run i)))) (q202 (q209.run i)) + q104 (q107.run (q193.run (q201.run (q209.run i)))) (q210 i))|) (q108 (q193.run (q201.run (q209.run i)))))) : ℝ)
                                                                     (Sigma.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () |q104 (q107.run (q193.run (q201.run
                                                                     (q209.run i)))) (splice (q194 (q201.run (q209.run i))) (q202 (q209.run i)) (q210 i)) + q104 (q107.run (q193.run (q201.run (q209.run i)))) (splice (q194 (q201.run
                                                                     (q209.run i))) (q210 i) (q202 (q209.run i))) - (q104 (q107.run (q193.run (q201.run (q209.run i)))) (q202 (q209.run i)) + q104 (q107.run (q193.run (q201.run (q209.run i))))
                                                                     (q210 i))|) (q108 (q193.run (q201.run (q209.run i))))) : ℝ)) := (fun (q208 : Obj.El q18) (q209 : Reidx q201.stage) (q210 : (i : ShelfModel.Sample) → q2 (q6.run (q8.run
        (q15.run (q35.run (q45.run (q103.run (q107.run (q193.run (q201.run (q209.run i)))))))))) → q10 (q15.run (q35.run (q45.run (q103.run (q107.run (q193.run (q201.run (q209.run i))))))))) (q211 : Rep q209.stage q208 q210) =>
        have q212 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run (q193.run (q201.run (q209.run i))))))))))) (@Transfer.Prog.models_empty q209.stage)
        (@Rep.reidx _ q4 _ A _ (@Rep.reidx _ q4 _ A _ q196 q201) q209) :); have q213 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q10 (q15.run (q35.run (q45.run (q103.run (q107.run (q193.run (q201.run
        (q209.run i))))))))) q212 (Rep.reidx q204 q209) :); have q214 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q213 :); have q215 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q18 _ (fun i => q2 (q6.run (q8.run
        (q15.run (q35.run (q45.run (q103.run (q107.run (q193.run (q201.run (q209.run i)))))))))) → q10 (q15.run (q35.run (q45.run (q103.run (q107.run (q193.run (q201.run (q209.run i))))))))) (@Transfer.Prog.models_empty q209.stage) q214 :);
        have q217 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q44 _ q43 _ (fun i => q46 (q103.run (q107.run (q193.run (q201.run (q209.run i)))))) q215 (Rep.reidx q216 q209) :); have q218 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2) q18 _ q200 _ (fun i => q202 (q209.run i)) q217 (@Rep.reidx _ q18 _ q200 q202 q203 q209) :); have q219 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q218 :); have q258 := (fun (q220 : ShelfModel.Stage) =>
        have q256 := (fun (q221 : ShelfModel.Sample → Type) (q222 : Rep q220 A q221) => have q223 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q221 (@Transfer.Prog.models_empty q220) q222 :);
        have q224 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Bool) _ (fun i => Bool) q223 (@Transfer.tr_std q220 Type Bool) :); have q225 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q224 :);
        have q255 := (fun (q226 : Reidx q220) (q227 : (i : ShelfModel.Sample) → q221 (q226.run i) → Bool) (q228 : Rep q226.stage q191 q227) => have q231 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q221 (q226.run i))
        (@Transfer.Prog.models_empty q226.stage) (Rep.reidx q222 q226) :); have q253 := (fun (q229 : ShelfModel.Sample → Type) (q230 : Rep q226.stage I q229) => have q232 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ I _ q229 q231 q230 :); have q233 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q232 :); have q252 := (fun (q234 : Reidx q226.stage) (q235 : (i : ShelfModel.Sample) → q221 (q226.run (q234.run i)) → q229
        (q234.run i)) (q236 : Rep q234.stage q200 q235) => have q237 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q221 (q226.run (q234.run i))) (@Transfer.Prog.models_empty q234.stage) (Rep.reidx
        (Rep.reidx q222 q226) q234) :); have q238 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q229 (q234.run i)) q237 (Rep.reidx q230 q234) :); have q239 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q238 :); have q251 := (fun (q240 : Reidx q234.stage) (q241 : (i : ShelfModel.Sample) → q221 (q226.run (q234.run (q240.run i))) → q229 (q234.run (q240.run i))) (q242 : Rep q240.stage q208 q241) =>
        have q243 := (Rep.reidx (Rep.reidx (Rep.reidx q222 q226) q234) q240 :); have q244 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q221 (q226.run (q234.run (q240.run i))))
        (@Transfer.Prog.models_empty q240.stage) q243 :); have q245 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q229 (q234.run (q240.run i))) q244 (Rep.reidx (Rep.reidx q230 q234) q240) :);
        have q246 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Bool) q192 _ q191 _ (fun i => q227 (q234.run (q240.run i))) q245 (Rep.reidx (Rep.reidx q228 q234) q240) :); have q247 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2 → ρ.1.2) q18 _ q200 _ (fun i => q235 (q240.run i)) q246 (@Rep.reidx _ q18 _ q200 q235 q236 q240) :); have q248 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) q18 _ q208 _ q241 q247 q242 :);
        have q249 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q245 :); have q250 := (@Transfer.Prog.fits q240.stage
        ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → Bool)) × (ρ.1.1.2 → ρ.1.2)) × (ρ.1.1.1.2 → ρ.1.1.2)) (fun ρ => ρ.1.1.1.1.2 → ρ.1.1.1.2) (fun ρ => splice ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → Bool)) × (ρ.1.1.2 → ρ.1.2)) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) q18 (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → Bool)) (fun ρ =>
        ρ.1.1.2 → ρ.1.2) q18 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → Bool) q192 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 q25 I) q191) q200) q208) q18 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q221
        (q226.run (q234.run (q240.run i)))⟩, q229 (q234.run (q240.run i))⟩, q227 (q234.run (q240.run i))⟩, q235 (q240.run i)⟩, q241 i⟩) q248 q249 :); (Transfer.doneBase q240.stage _ q250 :) :);
        (Transfer.discharge _ _ q18 _ _ q239 q251 :) :); (Transfer.discharge _ _ q18 _ _ q233 q252 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q226.stage (Type 1) Type) q253 :) :);
        (Transfer.discharge _ _ q192 _ _ q225 q255 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q220 (Type 1) Type) q256 :) :); have q259 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Bool) q192 _ q191 _ (fun i => q194
        (q201.run (q209.run i))) q213 (@Rep.reidx _ q192 _ q191 _ (@Rep.reidx _ q192 _ q191 q194 q195 q201) q209) :); have q260 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.1.2) q18 _ q200 _ (fun i => q202 (q209.run i)) q259
        (Rep.reidx q203 q209) :); have q261 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) q18 _ q208 _ q210 q260 q211 :); have q262 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q258) _ q261 :);
        have q263 := (@Transfer.Prog.models_push q209.stage ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ρ.1.2) q18 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) q44 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty q18) q43) (hsplice q191 q200 q208) (fun i => ⟨⟨PUnit.unit, q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run (q193.run (q201.run (q209.run i)))))))))) → q10 (q15.run (q35.run (q45.run
        (q103.run (q107.run (q193.run (q201.run (q209.run i))))))))⟩, q46 (q103.run (q107.run (q193.run (q201.run (q209.run i)))))⟩) (fun i => splice (q194 (q201.run (q209.run i))) (q202 (q209.run i)) (q210 i)) q217 q262 :);
        have q264 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q263 :); have q303 := (fun (q265 : ShelfModel.Stage) => have q301 := (fun (q266 : ShelfModel.Sample → Type) (q267 : Rep q265 A q266) =>
        have q268 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q266 (@Transfer.Prog.models_empty q265) q267 :); have q269 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Bool) _ (fun i => Bool) q268
        (@Transfer.tr_std q265 Type Bool) :); have q270 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q269 :); have q300 := (fun (q271 : Reidx q265) (q272 : (i : ShelfModel.Sample) → q266 (q271.run i) → Bool)
        (q273 : Rep q271.stage q191 q272) => have q276 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q266 (q271.run i)) (@Transfer.Prog.models_empty q271.stage) (Rep.reidx q267 q271) :); have q298 := (fun
        (q274 : ShelfModel.Sample → Type) (q275 : Rep q271.stage I q274) => have q277 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q274 q276 q275 :); have q278 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q277 :);
        have q297 := (fun (q279 : Reidx q271.stage) (q280 : (i : ShelfModel.Sample) → q266 (q271.run (q279.run i)) → q274 (q279.run i)) (q281 : Rep q279.stage q208 q280) => have q282 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _
        (fun i => q266 (q271.run (q279.run i))) (@Transfer.Prog.models_empty q279.stage) (Rep.reidx (Rep.reidx q267 q271) q279) :); have q283 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q274 (q279.run i)) q282
        (Rep.reidx q275 q279) :); have q284 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q283 :); have q296 := (fun (q285 : Reidx q279.stage) (q286 : (i : ShelfModel.Sample) → q266 (q271.run (q279.run (q285.run i))) → q274
        (q279.run (q285.run i))) (q287 : Rep q285.stage q200 q286) => have q288 := (Rep.reidx (Rep.reidx (Rep.reidx q267 q271) q279) q285 :); have q289 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q266 (q271.run
        (q279.run (q285.run i)))) (@Transfer.Prog.models_empty q285.stage) q288 :); have q290 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q274 (q279.run (q285.run i))) q289 (Rep.reidx (Rep.reidx q275 q279) q285) :);
        have q291 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Bool) q192 _ q191 _ (fun i => q272 (q279.run (q285.run i))) q290 (Rep.reidx (Rep.reidx q273 q279) q285) :); have q292 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2 → ρ.1.2) q18 _ q208 _ (fun i => q280 (q285.run i)) q291 (@Rep.reidx _ q18 _ q208 q280 q281 q285) :); have q293 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) q18 _ q200 _ q286 q292 q287 :);
        have q294 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q290 :); have q295 := (@Transfer.Prog.fits q285.stage
        ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → Bool)) × (ρ.1.1.2 → ρ.1.2)) × (ρ.1.1.1.2 → ρ.1.1.2)) (fun ρ => ρ.1.1.1.1.2 → ρ.1.1.1.2) (fun ρ => splice ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → Bool)) × (ρ.1.1.2 → ρ.1.2)) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) q18 (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → Bool)) (fun ρ =>
        ρ.1.1.2 → ρ.1.2) q18 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → Bool) q192 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 q25 I) q191) q208) q200) q18 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q266
        (q271.run (q279.run (q285.run i)))⟩, q274 (q279.run (q285.run i))⟩, q272 (q279.run (q285.run i))⟩, q280 (q285.run i)⟩, q286 i⟩) q293 q294 :); (Transfer.doneBase q285.stage _ q295 :) :);
        (Transfer.discharge _ _ q18 _ _ q284 q296 :) :); (Transfer.discharge _ _ q18 _ _ q278 q297 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q271.stage (Type 1) Type) q298 :) :);
        (Transfer.discharge _ _ q192 _ _ q270 q300 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q265 (Type 1) Type) q301 :) :); have q304 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q303) _
        (@Transfer.Prog.models_push _ _ _ q18 _ q200 _ _ (@Transfer.Prog.models_push _ _ _ q18 _ q208 _ q210 q259 q211) (Rep.reidx q203 q209)) :); have q305 := (@Transfer.Prog.models_push q209.stage
        ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ρ.1.2) q18 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) q44 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q18) q43)
        (hsplice q191 q208 q200) (fun i => ⟨⟨PUnit.unit, q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run (q193.run (q201.run (q209.run i)))))))))) → q10 (q15.run (q35.run (q45.run (q103.run (q107.run (q193.run (q201.run
        (q209.run i))))))))⟩, q46 (q103.run (q107.run (q193.run (q201.run (q209.run i)))))⟩) (fun i => splice (q194 (q201.run (q209.run i))) (q210 i) (q202 (q209.run i))) q217 q304 :); have q306 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.2 ∈ ρ.1.2) _ _ q305 :); let q310 := (ieval q101 (hsplice q191 q200 q208) :); let q311 := (ieval q101 (hsplice q191 q208 q200) :); let q312 := (q310 + q311 :); let q313 := (ieval q101 q200 + ieval q101 q208 :);
        let q314 := (q312 - q313 :); have q319 := (fun (q307 : ShelfModel.Stage) => have q317 := (fun (q308 : ShelfModel.Sample → ℝ) (q309 : Rep q307 q314 q308) => have q315 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q57 _ q314 _ q308
        (@Transfer.Prog.models_empty q307) q309 :); have q316 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q57 _ q315 (@Transfer.tr_std q307 Type ℝ) :); (Transfer.doneBase q307 _ q316 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q307 Type ℝ) q317 :) :); have q320 := (@ieval._proof_1 q18 q57 q101 (hsplice q191 q200 q208) :); have q321 := (Rep.reidx (@Rep.reidx _ q102 _ q101 _ (@Rep.reidx q110 q102 _ q101 _
        (@Rep.reidx _ q102 _ q101 q104 q105 q107) q193) q201) q209 :); have q322 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q57 _ (fun i => ℝ) q215 (@Transfer.tr_std q209.stage Type ℝ) :); have q323 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.2 → ρ.2) q102 _ q101 _ (fun i => q104 (q107.run (q193.run (q201.run (q209.run i))))) q322 q321 :); have q324 := (@Transfer.Prog.models_push q209.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2))
        (fun ρ => ρ.1.1.2) q18 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q102 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty q18) q57) q101) (hsplice q191 q200 q208) (fun i => ⟨⟨⟨PUnit.unit, q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run (q193.run (q201.run (q209.run i)))))))))) → q10 (q15.run (q35.run
        (q45.run (q103.run (q107.run (q193.run (q201.run (q209.run i))))))))⟩, ℝ⟩, q104 (q107.run (q193.run (q201.run (q209.run i))))⟩) (fun i => splice (q194 (q201.run (q209.run i))) (q202 (q209.run i)) (q210 i)) q323 q262 :);
        have q325 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q57 _ q310 _ (fun i => q104 (q107.run (q193.run (q201.run (q209.run i)))) (splice (q194 (q201.run (q209.run i))) (q202 (q209.run i)) (q210 i)))
        (@Transfer.Prog.models_empty q209.stage) (Transfer.Prog.rep_read _ _ _ _ _ q320 _ q324) :); have q326 := (@ieval._proof_1 q18 q57 q101 (hsplice q191 q208 q200) :); have q327 := (Transfer.Prog.rep_read _ _ _ _ _ q326 _
        (@Transfer.Prog.models_push _ _ _ q18 _ _ _ _ q323 q304) :); have q328 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q57 _ q311 _ (fun i => q104 (q107.run (q193.run (q201.run (q209.run i)))) (splice (q194 (q201.run (q209.run i)))
        (q210 i) (q202 (q209.run i)))) q325 q327 :); have q329 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q310 q311) _ q328 :); have q330 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q57 _ q312 _ (fun i => q104
        (q107.run (q193.run (q201.run (q209.run i)))) (splice (q194 (q201.run (q209.run i))) (q202 (q209.run i)) (q210 i)) + q104 (q107.run (q193.run (q201.run (q209.run i)))) (splice (q194 (q201.run (q209.run i))) (q210 i) (q202
        (q209.run i)))) (@Transfer.Prog.models_empty q209.stage) q329 :); have q331 := (@instAddHy._proof_1 ℝ Real.instAdd (ieval q101 q200) (ieval q101 q208) :); have q332 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 q18 q57 q101 q200) _ (@Transfer.Prog.models_push _ _ _ q18 _ q200 _ _ q323 (Rep.reidx q203 q209)) :); have q333 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q57 _ (ieval q101 q200) _ (fun i => q104 (q107.run
        (q193.run (q201.run (q209.run i)))) (q202 (q209.run i))) (@Transfer.Prog.models_empty q209.stage) q332 :); have q334 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q18 q57 q101 q208) _
        (@Transfer.Prog.models_push _ _ _ q18 _ q208 _ q210 q323 q211) :); have q335 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q57 _ (ieval q101 q208) _ (fun i => q104 (q107.run (q193.run (q201.run (q209.run i)))) (q210 i)) q333 q334 :);
        have q336 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q57 _ q313 _ (fun i => q104 (q107.run (q193.run (q201.run (q209.run i)))) (q202 (q209.run i)) + q104 (q107.run (q193.run (q201.run (q209.run i)))) (q210 i)) q330
        (Transfer.Prog.rep_read _ _ _ _ _ q331 _ q335) :); have q337 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℝ Real.instSub q312 q313) _ q336 :); have q338 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q57 _ q314 _
        (fun i => q104 (q107.run (q193.run (q201.run (q209.run i)))) (splice (q194 (q201.run (q209.run i))) (q202 (q209.run i)) (q210 i)) + q104 (q107.run (q193.run (q201.run (q209.run i)))) (splice (q194 (q201.run (q209.run i))) (q210 i)
        (q202 (q209.run i))) - (q104 (q107.run (q193.run (q201.run (q209.run i)))) (q202 (q209.run i)) + q104 (q107.run (q193.run (q201.run (q209.run i)))) (q210 i))) (@Transfer.Prog.models_empty q209.stage) q337 :);
        have q339 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q319) _ q338 :); have q340 := (Transfer.rep_rewrite _ _ _ (@internal_abs ℝ _ _ _) _ _ q339 :); have q341 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q57 _
        (|q314|) _ (fun i => |q104 (q107.run (q193.run (q201.run (q209.run i)))) (splice (q194 (q201.run (q209.run i))) (q202 (q209.run i)) (q210 i)) + q104 (q107.run (q193.run (q201.run (q209.run i)))) (splice (q194 (q201.run
        (q209.run i))) (q210 i) (q202 (q209.run i))) - (q104 (q107.run (q193.run (q201.run (q209.run i)))) (q202 (q209.run i)) + q104 (q107.run (q193.run (q201.run (q209.run i)))) (q210 i))|)
        (@Transfer.Prog.models_empty q209.stage) q340 :); have q342 := (Rep.reidx (Rep.reidx (Rep.reidx q109 q193) q201) q209 :); have q343 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q57 _ q106 _ (fun i => q108 (q193.run (q201.run
        (q209.run i)))) q341 q342 :); have q344 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q343 :); have q345 := (Transfer.tr_arrow _ _ _ _ q264 (Transfer.tr_arrow _ _ _ _ q306 q344) :);
        have q346 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q18 _ q208 _ q210 q217 q211 :); have q347 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q346 :); (Transfer.tr_arrow _ _ _ _ q219
        (Transfer.tr_arrow _ _ _ _ q347 q345) :) :); (Transfer.tr_all q18 _ (fun h => q200 ∈ q43 → h ∈ q43 → hsplice q191 q200 h ∈ q43 → hsplice q191 h q200 ∈ q43 → |ieval q101 (hsplice q191 q200 h) + ieval q101
        (hsplice q191 h q200) - (ieval q101 q200 + ieval q101 h)| ≤ q106) (fun i h => q202 i ∈ q46 (q103.run (q107.run (q193.run (q201.run i)))) → h ∈ q46 (q103.run (q107.run (q193.run (q201.run i)))) → splice (q194 (q201.run i))
        (q202 i) h ∈ q46 (q103.run (q107.run (q193.run (q201.run i)))) → splice (q194 (q201.run i)) h (q202 i) ∈ q46 (q103.run (q107.run (q193.run (q201.run i)))) → |q104 (q107.run (q193.run (q201.run i))) (splice (q194 (q201.run i))
        (q202 i) h) + q104 (q107.run (q193.run (q201.run i))) (splice (q194 (q201.run i)) h (q202 i)) - (q104 (q107.run (q193.run (q201.run i))) (q202 i) + q104 (q107.run (q193.run (q201.run i))) h)| ≤ q108 (q193.run
        (q201.run i))) q207 q349 :) :); (Transfer.tr_all q18 _ (fun g => ∀ (h : Obj.El q18), g ∈ q43 → h ∈ q43 → hsplice q191 g h ∈ q43 → hsplice q191 h g ∈ q43 → |ieval q101 (hsplice q191 g h) + ieval q101
        (hsplice q191 h g) - (ieval q101 g + ieval q101 h)| ≤ q106) (fun i g => ∀ (h : q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run (q193.run i)))))))) → q10 (q15.run (q35.run (q45.run (q103.run (q107.run
        (q193.run i))))))), g ∈ q46 (q103.run (q107.run (q193.run i))) → h ∈ q46 (q103.run (q107.run (q193.run i))) → splice (q194 i) g h ∈ q46 (q103.run (q107.run (q193.run i))) → splice (q194 i) h g ∈ q46 (q103.run (q107.run
        (q193.run i))) → |q104 (q107.run (q193.run i)) (splice (q194 i) g h) + q104 (q107.run (q193.run i)) (splice (q194 i) h g) - (q104 (q107.run (q193.run i)) g + q104 (q107.run (q193.run i)) h)| ≤ q108 (q193.run i)) q199 q351 :) :);
        have q354 := (Transfer.tr_all q192 _ (fun p => ∀ (g h : Obj.El q18), g ∈ q43 → h ∈ q43 → hsplice p g h ∈ q43 → hsplice p h g ∈ q43 → |ieval q101 (hsplice p g h) + ieval q101 (hsplice p h g) - (ieval q101 g + ieval q101 h)| ≤ q106)
        (fun i p => ∀ (g h : q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run i))))))) → q10 (q15.run (q35.run (q45.run (q103.run (q107.run i)))))), g ∈ q46 (q103.run (q107.run i)) → h ∈ q46 (q103.run
        (q107.run i)) → splice p g h ∈ q46 (q103.run (q107.run i)) → splice p h g ∈ q46 (q103.run (q107.run i)) → |q104 (q107.run i) (splice p g h) + q104 (q107.run i) (splice p h g) - (q104 (q107.run i) g + q104 (q107.run i) h)| ≤ q108 i)
        (@Transfer.Prog.rep_readType q110 _ _ _ _ (@Transfer.Prog.models_push q110 _ _ q4 q25 _ _ _ q114 (@Transfer.tr_std q110 Type Bool))) q353 :); have q365 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q10 (q15.run
        (q35.run (q45.run (q103.run (q107.run i)))))) q114 (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ q49 q103) q107) :); have q366 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q365 :);
        have q367 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q18 _ (fun i => q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run i))))))) → q10 (q15.run (q35.run (q45.run (q103.run (q107.run i))))))
        (@Transfer.Prog.models_empty q110) q366 :); have q368 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q57 _ (fun i => ℝ) q367 (@Transfer.tr_std q110 Type ℝ) :); have q369 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → ρ.2) q102 _ q101 _ (fun i => q104 (q107.run i)) q368 (@Rep.reidx _ q102 _ q101 q104 q105 q107) :); have q370 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q18 _ f _ (fun i => q16 (q35.run (q45.run (q103.run
        (q107.run i))))) q369 q157 :); have q371 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q18 q57 q101 f) _ q370 :); have q372 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q57 _ q167 _ (fun i => q104 (q107.run i) (q16 (q35.run
        (q45.run (q103.run (q107.run i)))))) (@Transfer.Prog.models_empty q110) q371 :); have q377 := (fun (q376 : ShelfModel.Sample) => q36 (q45.run (q103.run (q107.run q376))) :); have q380 := (fun (q378 : ShelfModel.Sample) => q7 (q8.run
        (q15.run (q35.run (q45.run (q103.run (q107.run q378)))))) :); have q381 := (@Transfer.Prog.models_assumeProof q110 ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ q25 ha (fun i => ⟨PUnit.unit, q2 (q6.run (q8.run (q15.run (q35.run
        (q45.run (q103.run (q107.run i)))))))⟩) q380 q114 :); have q382 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ ha) _ q381 :); have q383 := (@Transfer.Prog.models_push q110 ((_ : PUnit.{1}) × Type) (fun ρ =>
        Finset ρ.2) (HFinset A) q25 (HFinset.univ A) (fun i => ⟨PUnit.unit, q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run i)))))))⟩) (fun (i : ShelfModel.Sample) => @Finset.univ (q2 (q6.run (q8.run (q15.run (q35.run
        (q45.run (q103.run (q107.run i)))))))) (Fintype.ofFinite (q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run i)))))))))) q114 q382 :); have q384 := (@Transfer.Prog.models_assumeProof q110
        ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (∃ i, i ∈ HFinset.univ A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset A) q25 (HFinset.univ A)) (@HDist.unif._proof_1 _ ha hne) (fun
        (i : ShelfModel.Sample) => @Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run i)))))))⟩) (@Finset.univ (q2 (q6.run (q8.run (q15.run (q35.run
        (q45.run (q103.run (q107.run i)))))))) (Fintype.ofFinite (q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run i))))))))))) q377 q383 :); have q385 := (@Transfer.Prog.models_push q110 ((_ : PUnit.{1}) × Type) (fun ρ =>
        FProb ρ.2) (HDist A) q25 (HDist.unif A) (fun i => ⟨PUnit.unit, q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run i)))))))⟩) (fun (i : ShelfModel.Sample) => @FProb.uniform (q2 (q6.run (q8.run (q15.run (q35.run
        (q45.run (q103.run (q107.run i)))))))) (@Finset.univ (q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run i)))))))) (Fintype.ofFinite (q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run i))))))))))
        (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, q2 (q6.run (q8.run (q15.run (q35.run (q45.run
        (q103.run (q107.run i)))))))⟩) (@Finset.univ (q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run i)))))))) (Fintype.ofFinite (q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run i))))))))))) (q36
        (q45.run (q103.run (q107.run i))))))) q114 (Transfer.Prog.rep_read _ _ _ _ _ q375 _ q384) :); have q386 := (Transfer.Prog.rep_read _ _ _ _ _ (@HDist.measure._proof_1 A (HDist.unif A)) _ q385 :);
        have q387 := (@Transfer.Prog.models_push q110 ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (HMeasure A) q25 q373 (fun i => ⟨PUnit.unit, q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run i)))))))⟩) (fun
        (i : ShelfModel.Sample) => @FProb.toFMeasure (q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run i)))))))) (@FProb.uniform (q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run i)))))))) (@Finset.univ (q2
        (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run i)))))))) (Fintype.ofFinite (q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run i)))))))))) (@HDist.uniform._proof_1 (@Subtype.mk
        ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run i)))))))⟩) (@Finset.univ
        (q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run i)))))))) (Fintype.ofFinite (q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run i))))))))))) (q36 (q45.run (q103.run (q107.run i)))))))) q114 q386 :);
        have q406 := (fun (q388 : Obj.El A) (q389 : Reidx q110) (q390 : (i : ShelfModel.Sample) → q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run (q389.run i))))))))) (q391 : Rep q389.stage q388 q390) =>
        have q392 := (@ieval._proof_1 q18 q57 q101 (iconst A (ieval f q388)) :); have q393 := (Rep.reidx (@Rep.reidx _ q4 _ A _ (@Rep.reidx _ q4 _ A _ (@Rep.reidx _ q4 _ A _ q37 q45) q103) q107) q389 :);
        have q394 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run (q389.run i))))))))) (@Transfer.Prog.models_empty q389.stage) q393 :);
        have q395 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q10 (q15.run (q35.run (q45.run (q103.run (q107.run (q389.run i))))))) q394 (@Rep.reidx q110 q4 _ I _ (@Rep.reidx _ q4 _ I _
        (@Rep.reidx _ q4 _ I _ q49 q103) q107) q389) :); have q396 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q395 :); have q397 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q18 _ (fun i => q2 (q6.run (q8.run
        (q15.run (q35.run (q45.run (q103.run (q107.run (q389.run i)))))))) → q10 (q15.run (q35.run (q45.run (q103.run (q107.run (q389.run i))))))) (@Transfer.Prog.models_empty q389.stage) q396 :); have q398 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ q57 _ (fun i => ℝ) q397 (@Transfer.tr_std q389.stage Type ℝ) :); have q399 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q102 _ q101 _ (fun i => q104 (q107.run (q389.run i))) q398
        (@Rep.reidx q110 q102 _ q101 _ (@Rep.reidx _ q102 _ q101 q104 q105 q107) q389) :); have q400 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q18 _ f _ (fun i => q16 (q35.run (q45.run (q103.run (q107.run (q389.run i)))))) q395
        (@Rep.reidx q110 q18 _ f _ q157 q389) :); have q401 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ q388 _ q390 q400 q391 :); have q402 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A I f q388) _ q401 :);
        have q403 := (Transfer.Prog.models_push _ _ _ _ (ieval f q388) _ _ q395 q402 :); have q404 := (Transfer.Prog.rep_read _ _ _ _ _ (@iconst._proof_1 I A (ieval f q388)) _ q403 :); have q405 := (@Transfer.Prog.models_push q389.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q18 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q102 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q18) q57) q101) (iconst A (ieval f q388)) (fun i => ⟨⟨⟨PUnit.unit, q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run (q389.run i)))))))) → q10
        (q15.run (q35.run (q45.run (q103.run (q107.run (q389.run i))))))⟩, ℝ⟩, q104 (q107.run (q389.run i))⟩) (fun i x => q16 (q35.run (q45.run (q103.run (q107.run (q389.run i))))) (q390 i)) q399 q404 :);
        (Transfer.Prog.rep_read _ _ _ _ _ q392 _ q405 :) :); have q407 := (opackOn_rep _ _ (fun a => ieval q101 (iconst A (ieval f a))) _ _ (fun i a => q104 (q107.run i) fun x => q16 (q35.run (q45.run (q103.run (q107.run i)))) a)
        (@Rep.reidx _ q4 _ A _ (@Rep.reidx _ q4 _ A _ (@Rep.reidx _ q4 _ A _ q37 q45) q103) q107) (@Transfer.tr_std q110 Type ℝ) q406 (HFinset.pred (HMeasure.supp q373)) :); have q408 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ)
        (Arr A q57) _ q374 _ (fun i a => q104 (q107.run i) fun x => q16 (q35.run (q45.run (q103.run (q107.run i)))) a) q387 q407 :); have q409 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.eval._proof_1 A q373 q374) _ q408 :);
        have q410 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q57 _ q358 _ (fun (i : ShelfModel.Sample) => @FMeasure.eval (q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run i)))))))) (@FProb.toFMeasure (q2 (q6.run (q8.run
        (q15.run (q35.run (q45.run (q103.run (q107.run i)))))))) (@FProb.uniform (q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run i)))))))) (@Finset.univ (q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run
        (q107.run i)))))))) (Fintype.ofFinite (q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run i)))))))))) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2)
        (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run i)))))))⟩) (@Finset.univ (q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run
        (q107.run i)))))))) (Fintype.ofFinite (q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run i))))))))))) (q36 (q45.run (q103.run (q107.run i)))))))) (fun a => q104 (q107.run i) fun x => q16 (q35.run (q45.run (q103.run
        (q107.run i)))) a)) q372 q409 :); have q411 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℝ Real.instSub q167 q358) _ q410 :); have q412 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q57 _ q359 _ (fun
        (i : ShelfModel.Sample) => @HSub.hSub ℝ ℝ ℝ _ (q104 (q107.run i) (q16 (q35.run (q45.run (q103.run (q107.run i)))))) (@FMeasure.eval (q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run i)))))))) (@FProb.toFMeasure (q2
        (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run i)))))))) (@FProb.uniform (q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run i)))))))) (@Finset.univ (q2 (q6.run (q8.run (q15.run (q35.run (q45.run
        (q103.run (q107.run i)))))))) (Fintype.ofFinite (q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run i)))))))))) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2)
        (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run i)))))))⟩) (@Finset.univ (q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run
        (q107.run i)))))))) (Fintype.ofFinite (q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run i))))))))))) (q36 (q45.run (q103.run (q107.run i)))))))) (fun a => q104 (q107.run i) fun x => q16 (q35.run (q45.run (q103.run
        (q107.run i)))) a))) (@Transfer.Prog.models_empty q110) q411 :); have q413 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q364) _ q412 :); have q414 := (Transfer.rep_rewrite _ _ _ (@internal_abs ℝ _ _ _) _ _ q413 :);
        have q415 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q57 _ (|q359|) _ (fun (i : ShelfModel.Sample) => @abs ℝ _ _ (@HSub.hSub ℝ ℝ ℝ _ (q104 (q107.run i) (q16 (q35.run (q45.run (q103.run (q107.run i)))))) (@FMeasure.eval (q2 (q6.run
        (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run i)))))))) (@FProb.toFMeasure (q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run i)))))))) (@FProb.uniform (q2 (q6.run (q8.run (q15.run (q35.run (q45.run
        (q103.run (q107.run i)))))))) (@Finset.univ (q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run i)))))))) (Fintype.ofFinite (q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run i))))))))))
        (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, q2 (q6.run (q8.run (q15.run (q35.run (q45.run
        (q103.run (q107.run i)))))))⟩) (@Finset.univ (q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run i)))))))) (Fintype.ofFinite (q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run i))))))))))) (q36
        (q45.run (q103.run (q107.run i)))))))) (fun a => q104 (q107.run i) fun x => q16 (q35.run (q45.run (q103.run (q107.run i)))) a)))) (@Transfer.Prog.models_empty q110) q414 :); have q419 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q57 _ q60 _ (fun i => Nat.cast (Nat.card (q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run i)))))))))) (@Transfer.Prog.models_empty q110) (@Transfer.Prog.rep_read q110 _ _ _ _ q57
        (@hnatCast._proof_1 ℝ Real.instNatCast (hcard A)) _ (@Transfer.Prog.models_push q110 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q110) (@Transfer.Prog.rep_read q110 _ _ _ q25 _ (hcard._proof_1 A) _ q114))) :);
        have q420 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q60) _ q419 :); have q421 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q57 _ (hlog q60) _ (fun i => Real.log (Nat.cast (Nat.card (q2 (q6.run (q8.run (q15.run (q35.run
        (q45.run (q103.run (q107.run i))))))))))) (@Transfer.Prog.models_empty q110) q420 :); have q422 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q57 _ (std (Real.log 2)) _ (fun i => Real.log 2) q421 (@Transfer.tr_std q110 ℝ
        (Real.log 2)) :); have q423 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q57 _ q416 _ (fun i => Real.log (Nat.cast (Nat.card (q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run i)))))))))) / Real.log 2)
        (@Transfer.Prog.models_empty q110) (Transfer.Prog.rep_read _ _ _ _ _ q418 _ q422) :); have q424 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q57 _ 2 _ (fun i => Nat.cast 2) q423 (@Transfer.tr_std q110 ℝ (Nat.cast 2)) :);
        have q425 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q416 2) _ q424 :); have q426 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q57 _ q417 _ (fun i => Real.log (Nat.cast (Nat.card (q2 (q6.run (q8.run
        (q15.run (q35.run (q45.run (q103.run (q107.run i)))))))))) / Real.log 2 + Nat.cast 2) (@Transfer.Prog.models_empty q110) q425 :); have q427 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q57 _ q106 _ q108 q426 q109 :);
        have q428 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q417 q106) _ q427 :); have q429 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q57 _ (q417 * q106) _ (fun i => (Real.log (Nat.cast (Nat.card (q2
        (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run (q107.run i)))))))))) / Real.log 2 + Nat.cast 2) * q108 i) q415 q428 :); have q430 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q429 :);
        have q431 := (Transfer.tr_arrow _ _ _ _ q190 (Transfer.tr_arrow _ _ _ _ q354 q430) :); (Transfer.tr_arrow _ _ _ _ q113 q431 :) :); have q433 := (@Transfer.tr_std q103.stage Type ℝ :); (@Transfer.tr_all.{0} q103.stage q57 (fun i =>
        ℝ) (fun ε => 0 ≤ ε → (∀ (σ : Obj.El (HPerm A)), hrotate σ f ∈ q43 → |ieval q101 (hrotate σ f) - q167| ≤ ε) → (∀ (p : Obj.El q192) (g h : Obj.El q18), g ∈ q43 → h ∈ q43 → hsplice p g h ∈ q43 → hsplice p h g ∈ q43 → |ieval q101
        (hsplice p g h) + ieval q101 (hsplice p h g) - (ieval q101 g + ieval q101 h)| ≤ ε) → |q359| ≤ q417 * ε) (fun (i : ShelfModel.Sample) => fun (ε : ℝ) => (0 ≤ ε) → (∀ (σ : q2 (q6.run (q8.run (q15.run (q35.run (q45.run
        (q103.run i)))))) ≃ q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run i))))))), (fun a => q16 (q35.run (q45.run (q103.run i))) (DFunLike.coe σ a)) ∈ q46 (q103.run i) → |(q104 i fun a => q16 (q35.run (q45.run (q103.run i)))
        (DFunLike.coe σ a)) - q104 i (q16 (q35.run (q45.run (q103.run i))))| ≤ ε) → (∀ (p : q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run i)))))) → Bool) (g h : q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run i)))))) → q10
        (q15.run (q35.run (q45.run (q103.run i))))), g ∈ q46 (q103.run i) → h ∈ q46 (q103.run i) → splice p g h ∈ q46 (q103.run i) → splice p h g ∈ q46 (q103.run i) → |q104 i (splice p g h) + q104 i
        (splice p h g) - (q104 i g + q104 i h)| ≤ ε) → @LE.le ℝ _ (@abs ℝ _ _ (@HSub.hSub ℝ ℝ ℝ _ (q104 i (q16 (q35.run (q45.run (q103.run i))))) (@FMeasure.eval (q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run i)))))))
        (@FProb.toFMeasure (q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run i))))))) (@FProb.uniform (q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run i))))))) (@Finset.univ (q2 (q6.run (q8.run (q15.run (q35.run (q45.run
        (q103.run i))))))) (Fintype.ofFinite (q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run i))))))))) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk
        ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run i))))))⟩) (@Finset.univ (q2 (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run i))))))) (Fintype.ofFinite (q2
        (q6.run (q8.run (q15.run (q35.run (q45.run (q103.run i)))))))))) (q36 (q45.run (q103.run i))))))) (fun a => q104 i fun x => q16 (q35.run (q45.run (q103.run i))) a)))) ((Real.log (Nat.cast (Nat.card (q2 (q6.run (q8.run (q15.run
        (q35.run (q45.run (q103.run i))))))))) / Real.log 2 + Nat.cast 2) * ε)) (@Transfer.tr_std q103.stage Type ℝ) q432 :) :); have q436 := (Transfer.tr_all q102 _ (fun F => ∀ (ε : Obj.El q57), 0 ≤ ε → (∀ (σ : Obj.El
        (HPerm A)), hrotate σ f ∈ q43 → |ieval F (hrotate σ f) - ieval F f| ≤ ε) → (∀ (p : Obj.El q192) (g h : Obj.El q18), g ∈ q43 → h ∈ q43 → hsplice p g h ∈ q43 → hsplice p h g ∈ q43 → |ieval F (hsplice p g h) + ieval F
        (hsplice p h g) - (ieval F g + ieval F h)| ≤ ε) → |ieval F f - hexpect (HDist.unif A) fun a => ieval F (iconst A (ieval f a))| ≤ q417 * ε) (fun (i : ShelfModel.Sample) => fun (F : (q2 (q6.run (q8.run (q15.run (q35.run
        (q45.run i))))) → q10 (q15.run (q35.run (q45.run i)))) → ℝ) => ∀ (ε : ℝ), (0 ≤ ε) → (∀ (σ : q2 (q6.run (q8.run (q15.run (q35.run (q45.run i))))) ≃ q2 (q6.run (q8.run (q15.run (q35.run (q45.run i)))))), (fun a => q16 (q35.run
        (q45.run i)) (DFunLike.coe σ a)) ∈ q46 i → |(F fun a => q16 (q35.run (q45.run i)) (DFunLike.coe σ a)) - F (q16 (q35.run (q45.run i)))| ≤ ε) → (∀ (p : q2 (q6.run (q8.run (q15.run (q35.run (q45.run i))))) → Bool) (g h : q2 (q6.run
        (q8.run (q15.run (q35.run (q45.run i))))) → q10 (q15.run (q35.run (q45.run i)))), g ∈ q46 i → h ∈ q46 i → splice p g h ∈ q46 i → splice p h g ∈ q46 i → |F (splice p g h) + F (splice p h g) - (F g + F h)| ≤ ε) → @LE.le ℝ _
        (@abs ℝ _ _ (@HSub.hSub ℝ ℝ ℝ _ (F (q16 (q35.run (q45.run i)))) (@FMeasure.eval (q2 (q6.run (q8.run (q15.run (q35.run (q45.run i)))))) (@FProb.toFMeasure (q2 (q6.run (q8.run (q15.run (q35.run (q45.run i)))))) (@FProb.uniform (q2
        (q6.run (q8.run (q15.run (q35.run (q45.run i)))))) (@Finset.univ (q2 (q6.run (q8.run (q15.run (q35.run (q45.run i)))))) (Fintype.ofFinite (q2 (q6.run (q8.run (q15.run (q35.run (q45.run i)))))))) (@HDist.uniform._proof_1 (@Subtype.mk
        ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, q2 (q6.run (q8.run (q15.run (q35.run (q45.run i)))))⟩) (@Finset.univ (q2 (q6.run (q8.run
        (q15.run (q35.run (q45.run i)))))) (Fintype.ofFinite (q2 (q6.run (q8.run (q15.run (q35.run (q45.run i))))))))) (q36 (q45.run i)))))) (fun a => F fun x => q16 (q35.run (q45.run i)) a)))) ((Real.log (Nat.cast (Nat.card (q2 (q6.run
        (q8.run (q15.run (q35.run (q45.run i)))))))) / Real.log 2 + Nat.cast 2) * ε)) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ q57 _ _ q53 (@Transfer.tr_std _ Type ℝ))) q435 :);
        have q437 := (Transfer.tr_and _ _ _ _ q82 (Transfer.tr_and _ _ _ _ q100 q436) :); (Transfer.tr_and _ _ _ _ q80 q437 :) :); have q439 := (Transfer.tr_ex q44 _ (fun S => hnatCast
        (HFinset.card S) ≤ q63 + 1 ∧ f ∈ S ∧ (∀ (a : Obj.El A), iconst A (ieval f a) ∈ S) ∧ ∀ (F : Obj.El q102) (ε : Obj.El q57), 0 ≤ ε → (∀ (σ : Obj.El (HPerm A)), hrotate σ f ∈ S → |ieval F
        (hrotate σ f) - ieval F f| ≤ ε) → (∀ (p : Obj.El q192) (g h : Obj.El q18), g ∈ S → h ∈ S → hsplice p g h ∈ S → hsplice p h g ∈ S → |ieval F (hsplice p g h) + ieval F
        (hsplice p h g) - (ieval F g + ieval F h)| ≤ ε) → |ieval F f - hexpect (HDist.unif A) fun a => ieval F (iconst A (ieval f a))| ≤ q417 * ε) (fun (i : ShelfModel.Sample) => fun (S : Finset (q2 (q6.run (q8.run (q15.run
        (q35.run i)))) → q10 (q15.run (q35.run i)))) => @And (@LE.le ℝ _ (Nat.cast (Finset.card S)) (Nat.cast 2 * (Nat.cast (Nat.card (q2 (q6.run (q8.run (q15.run (q35.run i)))))) + 1) * Nat.cast (Nat.card (q2 (q6.run (q8.run (q15.run
        (q35.run i)))))) + 1)) (@And (q16 (q35.run i) ∈ S) (@And (∀ (a : q2 (q6.run (q8.run (q15.run (q35.run i))))), (fun x => q16 (q35.run i) a) ∈ S) (∀ (F : (q2 (q6.run (q8.run (q15.run (q35.run i)))) → q10 (q15.run
        (q35.run i))) → ℝ), ∀ (ε : ℝ), (0 ≤ ε) → (∀ (σ : q2 (q6.run (q8.run (q15.run (q35.run i)))) ≃ q2 (q6.run (q8.run (q15.run (q35.run i))))), (fun a => q16 (q35.run i) (DFunLike.coe σ a)) ∈ S → |(F fun a => q16 (q35.run i)
        (DFunLike.coe σ a)) - F (q16 (q35.run i))| ≤ ε) → (∀ (p : q2 (q6.run (q8.run (q15.run (q35.run i)))) → Bool) (g h : q2 (q6.run (q8.run (q15.run (q35.run i)))) → q10 (q15.run
        (q35.run i))), g ∈ S → h ∈ S → splice p g h ∈ S → splice p h g ∈ S → |F (splice p g h) + F (splice p h g) - (F g + F h)| ≤ ε) → @LE.le ℝ _ (@abs ℝ _ _ (@HSub.hSub ℝ ℝ ℝ _ (F (q16 (q35.run i))) (@FMeasure.eval (q2 (q6.run (q8.run
        (q15.run (q35.run i))))) (@FProb.toFMeasure (q2 (q6.run (q8.run (q15.run (q35.run i))))) (@FProb.uniform (q2 (q6.run (q8.run (q15.run (q35.run i))))) (@Finset.univ (q2 (q6.run (q8.run (q15.run (q35.run i))))) (Fintype.ofFinite (q2
        (q6.run (q8.run (q15.run (q35.run i))))))) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, q2 (q6.run
        (q8.run (q15.run (q35.run i))))⟩) (@Finset.univ (q2 (q6.run (q8.run (q15.run (q35.run i))))) (Fintype.ofFinite (q2 (q6.run (q8.run (q15.run (q35.run i)))))))) (q36 i))))) (fun a => F fun x => q16 (q35.run i) a)))) ((Real.log
        (Nat.cast (Nat.card (q2 (q6.run (q8.run (q15.run (q35.run i))))))) / Real.log 2 + Nat.cast 2) * ε))))) q42 q438 :); have q442 := (fun (q440 : ShelfModel.Sample) => @q0 _ (q7 (q8.run (q15.run (q35.run q440)))) (q9 (q15.run
        (q35.run q440))) (q10 (q15.run (q35.run q440))) (q16 (q35.run q440)) (q36 q440) :); (Transfer.doneBase q35.stage _ (Transfer.finish _ _ q439 q442) :) :); (Transfer.dischargeProof _ _ _ (id
        (@HDist.unif._proof_1 _ ha hne)) _ q34 q444 :) :); (Transfer.discharge _ _ q18 _ _ q14 q446 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8.stage (Type 1) Type) q447 :) :); (Transfer.dischargeProof _ _ _ hne _
        (Transfer.tr_nonempty _ _ (Rep.reidx q3 q6)) q449 :) :); (Transfer.dischargeProof _ _ _ ha _ q5 q451 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q452 :)
      exact Transfer.doneClose _ _ q454); clear A I pack_hyper ha hne f; intro A ha hne I f capture)
  let := Fintype.ofFinite A
  have hc := Fintype.card_pos (α := A)
  obtain ⟨S,c,u,v,q⟩ := pack_support f
  refine ⟨S, ?_, u, v, ?_⟩
  · rw [Nat.card_eq_fintype_card]
    exact_mod_cast c
  intro F ε hε hp hs
  have h := q F ε hp hs
  rw [FProb.eval_uniform]
  rw [Finset.expect_eq_sum_div_card] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ hε)
  rw [← Real.natCeil_logb_natCast, Nat.card_eq_fintype_card]
  norm_num
  have hn : (1:ℝ) ≤ Fintype.card A := by exact_mod_cast hc
  have k := Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num : (1:ℝ)<2) hn)
  unfold Real.logb at *
  linarith only [k]

variable {g : Scale} [HFinite A] [Nonempty A]

open HMeasure
variable [Testable A]

set_option maxHeartbeats 4000000 in
/-- Packing identity. Input tables need only range in some internal alphabet `I`. -/
theorem pack {z : g.R} (ha : PackLog z A) {F : (A ⟶ᵢ I) → g.R} (hf : Legal F)
    (hp : ∀ σ f, F (hrotate σ f) =ₐ[z] F f)
    (hs : ∀ p g h, F (hsplice p g h) + F (hsplice p h g) =ₐ[z] F g + F h)
    (f : A ⟶ᵢ I) :
    F f =ₐ[z] rexpect (HDist.unif A) (fun a => F (iconst A (f a))) := by
  obtain ⟨S,c,u,v,q⟩ := pack_hyper f
  have : SlimSupport (count S) := by
    rw [slim_iff, supp_count]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qqi1
     let qq2 : (Hy ℝ) := hnatCast (HFinset.card S)
     have qq4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let qq5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq4 }
     let qq6 := Tropic.Step.one qq5
     have qq8 := fun (qq3 : Tropic.Good qq5 false false qq6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true qq3)
     let qq9 : (Hy ℝ) := hnatCast (hcard A)
     have qq10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let qq11 := qq9 + 1
     let qq12 := 2 * qq11
     let qq13 := qq12 * qq9
     let qq14 := Tropic.Op.sub qq5 qq2 (qq13 + 1)
     let qq15 : (Tropic.Basis qq5) := { base := 15, env := Tropic.fork qq5 3 (Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => qq6) fun h => qq2) (Tropic.fork qq5 2 (fun h => qq9) fun h => qq12)) (Tropic.fork qq5 5 (Tropic.fork qq5 4
       (fun h => qq13) fun h => qq13 + 1) (Tropic.fork qq5 6 (fun h => qq14) fun h => qq11)) }
     have qq16 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq5 qq15 0 qq6 15 rfl rfl)
     have qq17 := Tropic.Mag.ofUnit _ _ horizonH _ (Tropic.Mag.negUnit _ _ _ qq16)
     have qq20 := Tropic.Lin.ofZero _ _ true qq2 _ (@Tropic.Lin.rzPlus qq5 qq15 _ (@Tropic.Lin.radd qq5 qq15 qq13 _ (@Tropic.spot_intro qq5 qq15 4 qq13 15 rfl rfl) qq6 _ (Tropic.spot_intro qq5 qq15 0 qq6 15 rfl rfl) _ _
       (@Tropic.spot_intro qq5 qq15 5 _ 15 rfl rfl) rfl) _ (@Tropic.Lin.radd qq5 qq15 qq14 _ (@Tropic.spot_intro qq5 qq15 6 qq14 15 rfl rfl) _ _ (@Tropic.spot_intro qq5 qq15 5 _ 15 rfl rfl) qq2 _
       (Tropic.spot_intro qq5 qq15 1 qq2 15 rfl rfl) (@Tropic.Op.subRow qq5 qq2 _)))
     let qq22 := Tropic.Step.two qq5
     have qq28 := @Iff.mp _ (Tropic.Good qq5 true true qq14) (@Tropic.Op.leSub qq5 qq2 _) c
     have qq29 := Tropic.Lin.ofGood _ _ _ qq2 _ _ _ (Tropic.spot_intro qq5 qq15 6 qq14 15 rfl rfl) qq28
     have qq44 := Tropic.Op.scaleMul qq5 2 qq11 qq12 1 2 rfl (Tropic.Op.castRow qq5 2)
     have qq45 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro qq5 qq15 3 qq12 15 rfl rfl) _ _ (Tropic.spot_intro qq5 qq15 7 qq11 15 rfl rfl) _ _ qq44
     have qq46 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes qq5 qq15 _ (@Tropic.Lin.radd qq5 qq15 qq9 _ (Tropic.spot_intro qq5 qq15 2 qq9 15 rfl rfl) qq6 _ (Tropic.spot_intro qq5 qq15 0 qq6 15 rfl rfl) qq11 _
       (@Tropic.spot_intro qq5 qq15 7 qq11 15 rfl rfl) rfl) 2) _ (Tropic.Lin.rzNeg _ _ _ qq45)
     have qq69 := Tropic.checked qq5 qq15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 15 0))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) 2)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3))
       (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))))))) 15 rfl rfl
     have qq71 := fun (qq1 : ¬Grow horizonH qq2 1) => have qq24 := (fun (qq21 : Tropic.Cmp qq5 qq22 qq2 qq6) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut qq5 qq15 _ _ qq6 _ (Tropic.spot_intro qq5 qq15 0 qq6 15 rfl rfl) qq2 _
       (Tropic.spot_intro qq5 qq15 1 qq2 15 rfl rfl) qq1 qq8 _ (@Tropic.Mag.weak qq5 qq15 _ qq22 qq2 _ (Tropic.spot_intro qq5 qq15 1 qq2 15 rfl rfl) qq6 _ (Tropic.spot_intro qq5 qq15 0 qq6 15 rfl rfl) qq21
       (@Tropic.Step.cmp_z qq5 _ qq2 qq6 qq1) (@Tropic.Mag.twoMark qq5 _)) (@Tropic.checked qq5 qq15 _ 15 rfl rfl)) :); have qq25 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq5 qq15 0 qq6 15 rfl rfl) qq24 :);
       have qq26 := (Tropic.Lin.plus _ _ _ _ _ qq20 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) qq25 :); have qq33 := (fun (qq31 : Tropic.Good qq5 true true qq2) => have qq32 := (Tropic.Step.sign_zero qq5 qq2 (trop_hnatCast
       (HFinset.card S)) qq31 :); (Tropic.Step.cmp_z qq5 horizonH qq2 qq6 qq1 qq32 :) :); have qq35 := (fun (qq19 : ¬Tropic.Promo qq5 true qq2 qq13) => have qq27 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
       (Tropic.spot_intro qq5 qq15 4 qq13 15 rfl rfl) qq19 :); have qq30 := (Tropic.Lin.plus qq5 qq15 true qq2 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) qq27 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) qq29 :);
       (Tropic.Lin.finish qq5 qq15 true qq2 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro qq5 qq15 1 qq2 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 15 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))
       (Tropic.Lin.plus _ _ _ _ _ qq26 _ qq30) 0 (@Tropic.checked qq5 qq15 _ 15 rfl rfl) qq33 :) :); have qq36 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq35) :); have qq39 := (fun
       (qq18 : Tropic.Good qq5 false false qq9) => have qq37 := (Tropic.Step.prod_right qq5 qq12 qq9 qq13 rfl qq18 :); (Tropic.Step.cmp_link _ qq22 _ _ qq36 (Tropic.Step.cmp_z qq5 horizonH qq2 qq6 qq1) qq37 :) :);
       have qq40 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq15 2 qq9 15 rfl rfl) _ _ (Tropic.spot_intro qq5 qq15 0 qq6 15 rfl rfl) (@testable_card _ qqi1) qq39 (Tropic.Mag.rootMark qq5 horizonH) :);
       have qq41 := (Tropic.Mag.plus _ _ _ _ qq17 _ (Tropic.Mag.times _ _ _ _ qq40 2) :); have qq42 := (Tropic.Mag.weak _ _ _ qq22 _ _ (Tropic.spot_intro qq5 qq15 1 qq2 15 rfl rfl) _ _ (Tropic.spot_intro qq5 qq15 4 qq13 15 rfl rfl) qq36
       (Tropic.Step.cmp_z qq5 horizonH qq2 qq6 qq1) (Tropic.Mag.twoMark qq5 horizonH) :); have qq50 := (fun (qq48 : Tropic.Good qq5 false false qq12) => Tropic.Step.cmp_link _ qq22 _ _ qq36 (Tropic.Step.cmp_z qq5 horizonH qq2 qq6 qq1)
       (Tropic.Step.prod_left qq5 qq12 qq9 qq13 rfl qq48) :); have qq55 := (fun (qq47 : Tropic.Cmp qq5 qq22 qq12 qq6) => have qq51 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq15 3 qq12 15 rfl rfl) _ _
       (Tropic.spot_intro qq5 qq15 0 qq6 15 rfl rfl) qq47 qq50 (Tropic.Mag.twoMark qq5 horizonH) :); have qq52 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq5 qq15 _ _ (@Tropic.Mag.ofMul qq5 qq15 qq12 _
       (Tropic.spot_intro qq5 qq15 3 qq12 15 rfl rfl) qq9 _ (Tropic.spot_intro qq5 qq15 2 qq9 15 rfl rfl) qq13 _ (Tropic.spot_intro qq5 qq15 4 qq13 15 rfl rfl) rfl (@Tropic.Step.cmp_link qq5 qq22 qq2 qq13 qq36
       (Tropic.Step.cmp_z qq5 horizonH qq2 qq6 qq1)))) _ (Tropic.Mag.plus _ _ _ _ qq42 _ qq51) :); have qq53 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq5 qq15 _ _ qq17 _ qq40) _ qq52 :); have qq54 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro qq5 qq15 0 qq6 15 rfl rfl) _ _ (Tropic.spot_intro qq5 qq15 1 qq2 15 rfl rfl) qq1 qq8 _ qq53 (@Tropic.checked qq5 qq15 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ qq54 :) :);
       have qq56 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq5 qq15 0 qq6 15 rfl rfl) qq55 :); have qq57 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) qq56 2 :); have qq64 := (fun
       (qq61 : Tropic.Good qq5 true true qq12) => have qq62 := (Tropic.Step.prod_sign qq5 qq12 qq9 qq13 rfl true false qq61 (trop_hnatCast (hcard A)) :); (Tropic.Step.promo_sign qq5 qq2 qq13 true (Classical.byContradiction qq35) qq62 :) :);
       have qq66 := (fun (qq43 : ¬Tropic.Cmp qq5 qq22 qq12 qq9) => have qq58 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq5 qq15 2 qq9 15 rfl rfl) qq43 :); have qq59 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 15 2))) qq58 2 :); have qq60 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq12 _ qq46) _ (Tropic.Lin.plus _ _ _ _ _ qq57 _ qq59) :); (Tropic.Lin.finish qq5 qq15 true qq12 true (Tropic.Pack.spot
       (Nat.pow 15 3)) (Tropic.spot_intro qq5 qq15 3 qq12 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 0)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 7)) 2)))))
       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) 2))) qq60 0 (@Tropic.checked qq5 qq15 _ 15 rfl rfl) qq64 :) :);
       have qq67 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq15 3 qq12 15 rfl rfl) _ _ (Tropic.spot_intro qq5 qq15 2 qq9 15 rfl rfl) (Classical.byContradiction qq66) qq50 (Tropic.Mag.twoMark qq5 horizonH) :);
       have qq68 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq5 qq15 _ _ (@Tropic.Mag.ofMul qq5 qq15 qq12 _ (@Tropic.spot_intro qq5 qq15 3 qq12 15 rfl rfl) qq9 _ (Tropic.spot_intro qq5 qq15 2 qq9 15 rfl rfl) qq13 _
       (Tropic.spot_intro qq5 qq15 4 qq13 15 rfl rfl) rfl (@Tropic.Step.cmp_link qq5 qq22 qq2 qq13 qq36 (Tropic.Step.cmp_z qq5 horizonH qq2 qq6 qq1)))) _ (Tropic.Mag.plus _ _ _ _ qq42 _ qq67) :);
       have qq70 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq5 qq15 0 qq6 15 rfl rfl) _ _ (Tropic.spot_intro qq5 qq15 1 qq2 15 rfl rfl) qq1 qq8 _ (Tropic.Mag.plus _ _ _ _ qq41 _ qq68) qq69 :); (Tropic.Mag.finish _ _ qq70 :)
     exact Classical.byContradiction qq71)
  obtain ⟨G,hG⟩ := hf.approxRes_on (count S)
  rw [supp_count] at hG
  have p : G f =ₐ[z.val] hexpect (HDist.unif A) (fun a => G (iconst A (f a))) := by
    let B := hlog (hcard A) / std (Real.log 2) + 2
    have h2 : 0 < std (Real.log 2) := by (suffices qqq0 : 0 < Real.log 2 from (by
                                             set_option backward.isDefEq.respectTransparency false in
                                             have qq1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                             have qq2 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) qq1 (@Transfer.tr_std ShelfModel.Stage.first ℝ 0)
                                             have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                             have qq4 := @Transfer.tr_std ShelfModel.Stage.first ℝ (Real.log 2)
                                             have qq5 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std (Real.log 2)) _ (fun i => Real.log 2) qq2 qq4
                                             have qq6 := Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ qq5
                                             exact Transfer.finish _ _ qq6 (fun (qq7 : ShelfModel.Sample) => qqq0))); exact Real.log_pos (by norm_num)
    have hb : B ≼ₐ[z.val] 1 := by unfold PackLog at ha; unfold B; (set_option backward.isDefEq.respectTransparency false in
                                                                   have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                   let qq3 := std (Real.log 2)
                                                                   let qq4 := hlog (hnatCast (hcard A)) / qq3
                                                                   let qq5 := qq4 + 2
                                                                   have qq7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                   let qq8 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq7 }
                                                                   let qq9 := Tropic.Op.inv qq8 qq3
                                                                   have qq13 := fun (qq6 : Tropic.Good qq8 false false qq3) => have qq10 := (Iff.mpr (Tropic.Step.inv_good qq8 qq3 qq9 rfl false false) qq6 :); have qq11 := (Iff.mp
                                                                     (Tropic.Step.inv_good qq8 qq3 qq9 rfl true true) (Tropic.Step.of_zero _ _ true qq10) :);
                                                                     (@Iff.mp (0 < qq3) (¬Tropic.Good qq8 true true qq3) (Tropic.Op.ltNot qq8 (Tropic.Step.zero qq8) qq3) h2 qq11 :)
                                                                   let qq14 := Tropic.Step.two qq8
                                                                   let qq15 := Tropic.Step.one qq8
                                                                   have qq16 := Tropic.Step.cmp_link qq8 qq14 qq3 qq15 (@And.left _ _ (@trop_std _)) qq13
                                                                   let qq17 : (Tropic.Basis qq8) := { base := 15, env := Tropic.fork qq8 2 (Tropic.fork qq8 0 (fun h => qq15) (Tropic.fork qq8 1 (fun h => qq5) fun h => qq3))
                                                                                                        (Tropic.fork qq8 4 (Tropic.fork qq8 3 (fun h => qq9) fun h => hlog (hnatCast (hcard A))) (Tropic.fork qq8 5 (fun h => qq4) fun h =>
                                                                     2)) }
                                                                   have qq18 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro qq8 qq17 2 qq3 15 rfl rfl) _ _ (Tropic.spot_intro qq8 qq17 3 qq9 15 rfl rfl) (@Eq.refl (Obj.El (fixed ℝ)) qq9) qq13
                                                                   have qq19 := Tropic.Mag.ofUnit _ _ (Scale.R.val z) _ (Tropic.Mag.negUnit _ _ _ qq18)
                                                                   have qq20 := Tropic.spot_intro qq8 qq17 4 (hlog (hnatCast (hcard A))) 15 rfl rfl
                                                                   have qq21 := Tropic.Op.divRow qq8 (hlog (hnatCast (hcard A))) qq3
                                                                   have qq23 := Tropic.Lin.rscale qq8 qq17 2 (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.spot_intro qq8 qq17 6 2 15 rfl rfl) qq15 (Tropic.Pack.spot (Nat.pow 15 0))
                                                                     (Tropic.spot_intro qq8 qq17 0 qq15 15 rfl rfl) 1 2 (Tropic.Op.castRow qq8 2)
                                                                   have qq24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq8 qq17 5 qq4 15 rfl rfl) _ _ (Tropic.spot_intro qq8 qq17 6 2 15 rfl rfl) _ _
                                                                     (Tropic.spot_intro qq8 qq17 1 qq5 15 rfl rfl) rfl
                                                                   have qq25 := Tropic.Lin.rzPlus _ _ _ qq23 _ (Tropic.Lin.rzNeg _ _ _ qq24)
                                                                   have qq46 := Tropic.Mag.weak _ _ _ qq14 _ _ (Tropic.spot_intro qq8 qq17 0 qq15 15 rfl rfl) _ _ (Tropic.spot_intro qq8 qq17 2 qq3 15 rfl rfl) (@Tropic.Op.orElim _ _
                                                                     (@And.right _ _ (@trop_std _)) qq13) qq16 (Tropic.Mag.twoMark qq8 (Scale.R.val z))
                                                                   have qq49 := Tropic.checked qq8 qq17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2))
                                                                     (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap
                                                                     (Tropic.Pack.spot (Nat.pow 15 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                     (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))))) 15 rfl rfl
                                                                   have qq51 := fun (qq1 : ¬Grow (Scale.R.val z) qq5 1) => have qq28 := (fun (qq26 : Tropic.Cmp qq8 qq14 qq5 qq15) => Tropic.Mag.finish _ _
                                                                     (@Tropic.Mag.forceOut qq8 qq17 _ _ qq15 _ (Tropic.spot_intro qq8 qq17 0 qq15 15 rfl rfl) qq5 _ (Tropic.spot_intro qq8 qq17 1 qq5 15 rfl rfl) qq1 qq16 _
                                                                     (@Tropic.Mag.weak qq8 qq17 _ qq14 qq5 _ (Tropic.spot_intro qq8 qq17 1 qq5 15 rfl rfl) qq15 _ (Tropic.spot_intro qq8 qq17 0 qq15 15 rfl rfl) qq26
                                                                     (@Tropic.Step.cmp_z qq8 _ qq5 qq15 qq1) (@Tropic.Mag.twoMark qq8 _)) (@Tropic.checked qq8 qq17 _ 15 rfl rfl)) :); have qq29 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                     (Tropic.spot_intro qq8 qq17 0 qq15 15 rfl rfl) qq28 :); have qq30 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 0)) qq29 2 :);
                                                                     have qq34 := (Tropic.Step.cmp_z qq8 (Scale.R.val z) qq5 qq15 qq1 :); have qq36 := (fun (qq22 : ¬Tropic.Cmp qq8 qq14 qq5 qq4) =>
                                                                     have qq31 := (Tropic.Lin.ofSmall qq8 qq17 false qq5 false qq4 (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.spot_intro qq8 qq17 5 qq4 15 rfl rfl) qq22 :);
                                                                     have qq32 := (Tropic.Lin.plus qq8 qq17 false qq5 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 0)) 2) qq30 (Tropic.Pack.spot (Nat.pow 15 5)) qq31 :);
                                                                     have qq33 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false qq5 _ qq25) _ qq32 :); (Tropic.Lin.finish qq8 qq17 false qq5 false (Tropic.Pack.spot (Nat.pow 15 1))
                                                                     (Tropic.spot_intro qq8 qq17 1 qq5 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 6)) 1)
                                                                     (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 0)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5))
                                                                     (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 0)) 2)
                                                                     (Tropic.Pack.spot (Nat.pow 15 5)))) qq33 0 (@Tropic.checked qq8 qq17 _ 15 rfl rfl) qq34 :) :); have qq37 := (Tropic.Step.cmp_link _ _ _ _
                                                                     (Classical.byContradiction qq36) qq34 :); have qq38 := (Tropic.Mag.ofMul _ _ _ _ qq20 _ _ (Tropic.spot_intro qq8 qq17 3 qq9 15 rfl rfl) _ _
                                                                     (Tropic.spot_intro qq8 qq17 5 qq4 15 rfl rfl) qq21 qq37 :); have qq39 := (Tropic.Mag.ofUnit _ _ (Scale.R.val z) _ qq38 :); have qq40 := (Tropic.Mag.plus _ _ _ _
                                                                     (@Tropic.Mag.ofUnit qq8 _ _ _ (@Tropic.Mag.ofOne qq8 _ _ (@Tropic.spot_intro qq8 _ 0 qq15 15 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ qq19 _ qq39) :); have qq44 := (fun
                                                                     (qq41 : Tropic.Good qq8 false false (hlog (hnatCast (hcard A)))) => have qq42 := (Tropic.Step.prod_left qq8 (hlog (hnatCast (hcard A))) qq9 qq4 qq21 qq41 :);
                                                                     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq36) qq34 qq42 :) :); have qq45 := (Tropic.Mag.weak _ _ _ _ _ _ qq20 _ _
                                                                     (Tropic.spot_intro qq8 qq17 0 qq15 15 rfl rfl) ha qq44 (Tropic.Mag.rootMark qq8 (Scale.R.val z)) :); have qq47 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                     (Tropic.spot_intro qq8 qq17 1 qq5 15 rfl rfl) _ _ (Tropic.spot_intro qq8 qq17 5 qq4 15 rfl rfl) (Classical.byContradiction qq36) qq34 (Tropic.Mag.twoMark qq8
                                                                     (Scale.R.val z)) :); have qq48 := (Tropic.Mag.plus _ _ _ _ qq45 _ (Tropic.Mag.plus _ _ _ _ qq46 _ qq47) :); have qq50 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                     (Tropic.spot_intro qq8 qq17 0 qq15 15 rfl rfl) _ _ (Tropic.spot_intro qq8 qq17 1 qq5 15 rfl rfl) qq1 qq16 _ (Tropic.Mag.plus _ _ _ _ qq40 _ qq48) qq49 :);
                                                                     (Tropic.Mag.finish _ _ qq50 :)
                                                                   exact Classical.byContradiction qq51)
    unfold AlmostEq
    set D := G f - _
    by_contra hn
    let ε := |D| / max 1 B / 2
    have he : 0 < ε ∧ 1 ≼ₐ[z.val] ε := by unfold ε; (set_option backward.isDefEq.respectTransparency false in
                                                     let qq2 := max 1 B
                                                     let qq3 := |D| / qq2
                                                     have qq4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                     let qq5 := qq3 / 2
                                                     have qq7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     let qq8 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq7 }
                                                     let qq9 := Tropic.Op.neg qq8 D
                                                     let qq10 := Tropic.Op.sub qq8 |D| qq9
                                                     let qq11 := Tropic.Op.sub qq8 |D| D
                                                     let qq12 := Tropic.Step.one qq8
                                                     let qq13 := Tropic.Op.sub qq8 qq2 qq12
                                                     let qq14 := Tropic.Op.inv qq8 2
                                                     let qq15 := Tropic.Op.inv qq8 qq2
                                                     let qq16 : (Tropic.Basis qq8) := { base := 23, env := Tropic.fork qq8 6 (Tropic.fork qq8 2 (Tropic.fork qq8 0 (fun h => qq9) (Tropic.fork qq8 1 (fun h => D) fun h =>
                                                                                          Tropic.Step.zero qq8)) (Tropic.fork qq8 4 (Tropic.fork qq8 3 (fun h => qq11) fun h => |D|) (Tropic.fork qq8 5 (fun h => qq10) fun h => qq13)))
                                                                                          (Tropic.fork qq8 10 (Tropic.fork qq8 8 (Tropic.fork qq8 7 (fun h => qq12) fun h => qq2) (Tropic.fork qq8 9 (fun h => qq14) fun h => qq5))
                                                       (Tropic.fork qq8 12 (Tropic.fork qq8 11 (fun h => qq3) fun h => qq15) (Tropic.fork qq8 13 (fun h => Tropic.Op.sub qq8 qq2 B) fun h => B))) }
                                                     have qq17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq8 qq16 3 qq11 23 rfl rfl) _ _ (Tropic.spot_intro qq8 qq16 1 D 23 rfl rfl) _ _ (Tropic.spot_intro qq8 qq16 4 (|D|) 23 rfl rfl)
                                                       (Tropic.Op.subRow qq8 (|D|) D)
                                                     have qq18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq8 qq16 5 qq10 23 rfl rfl) _ _ (Tropic.spot_intro qq8 qq16 0 qq9 23 rfl rfl) _ _ (Tropic.spot_intro qq8 qq16 4 (|D|) 23 rfl rfl)
                                                       (Tropic.Op.subRow qq8 (|D|) qq9)
                                                     have qq19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq17) _ (Tropic.Lin.rzNeg _ _ _ qq18)
                                                     have qq20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq8 _ qq9 _ (@Tropic.spot_intro qq8 _ 0 qq9 23 rfl rfl) D _ (@Tropic.spot_intro qq8 _ 1 D 23 rfl rfl) _ _
                                                       (@Tropic.spot_intro qq8 _ 2 _ 23 rfl rfl) (@Tropic.Op.negRow qq8 D)) _ qq19
                                                     have qq21 := Tropic.spot_intro qq8 qq16 2 (Tropic.Step.zero qq8) 23 rfl rfl
                                                     have qq22 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero qq8)
                                                     have qq23 := Tropic.Lin.ofGood _ _ _ qq10 _ _ _ qq21 (Tropic.Step.of_zero _ _ false qq22)
                                                     have qq24 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq10 _ qq20) (Tropic.Pack.spot (Nat.pow 23 2)) qq23
                                                     have qq27 := Tropic.Lin.ofGood _ _ true qq10 false _ _ (Tropic.spot_intro qq8 qq16 3 qq11 23 rfl rfl) (Tropic.Op.maxX qq8 D qq9)
                                                     let qq31 := Tropic.Step.two qq8
                                                     have qq32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq8 qq16 _ (@Tropic.Lin.radd qq8 qq16 qq9 _ (Tropic.spot_intro qq8 qq16 0 qq9 23 rfl rfl) D _
                                                       (Tropic.spot_intro qq8 qq16 1 D 23 rfl rfl) _ _ qq21 (@Tropic.Op.negRow qq8 D))) _ (@Tropic.Lin.rzPlus qq8 qq16 _ (Tropic.Lin.rzNeg _ _ _ qq17) _ qq18)
                                                     have qq33 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false D _ qq32) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Lin.ofGood _ _ false D true _ _ qq21 rfl)
                                                     have qq37 := fun (qq35 : ¬Tropic.Cmp qq8 (Scale.R.val z) qq12 D) => @Iff.mp _ (¬¬Grow (Scale.R.val z) 1 D) (Iff.refl (¬Much (Scale.R.val z) D 1)) hn (@Iff.mpr _ _ (@Iff.refl _) qq35)
                                                     have qq40 := fun (qq38 : Tropic.Good qq8 false false qq12) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true qq38)
                                                     have qq41 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq37) qq40
                                                     have qq47 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow qq8 2)
                                                     have qq48 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro qq8 qq16 9 qq14 23 rfl rfl) _ _ (Tropic.spot_intro qq8 qq16 7 qq12 23 rfl rfl) _ _ qq47
                                                     have qq49 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq8 qq16 _ (@Tropic.Lin.radd qq8 qq16 qq13 _ (@Tropic.spot_intro qq8 qq16 6 qq13 23 rfl rfl) qq12 _
                                                       (@Tropic.spot_intro qq8 qq16 7 qq12 23 rfl rfl) qq2 _ (@Tropic.spot_intro qq8 qq16 8 qq2 23 rfl rfl) (@Tropic.Op.subRow qq8 qq2 qq12))) _ (Tropic.Lin.rzNeg _ _ _ qq48)
                                                     have qq51 := Tropic.Lin.ofGood _ _ true qq14 false _ _ (Tropic.spot_intro qq8 qq16 6 qq13 23 rfl rfl) (Tropic.Op.maxX qq8 qq12 B)
                                                     have qq55 := fun (qq46 : ¬Tropic.Promo qq8 true qq14 qq2) => have qq50 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq8 qq16 8 qq2 23 rfl rfl) qq46 :);
                                                       have qq52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) qq50 (Tropic.Pack.spot (Nat.pow 23 6)) qq51 :); have qq53 := (Tropic.Lin.plus _ _ _ _ _
                                                       (Tropic.Lin.ofZero _ _ true qq14 _ qq49) _ qq52 :); (Tropic.Lin.finish qq8 qq16 true qq14 true (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.spot_intro qq8 qq16 9 qq14 23 rfl rfl)
                                                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6))
                                                                                                              (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                              (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 9)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                              (Nat.pow 23 7)) 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.spot
                                                                                                              (Nat.pow 23 6)))) qq53 1 (@Tropic.checked qq8 qq16 _ 23 rfl rfl) (Tropic.Op.scalePos _ _ _ _ qq47) :)
                                                     have qq56 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq55)
                                                     have qq59 := fun (qq57 : Tropic.Good qq8 false false qq14) => Tropic.Op.scalePos _ _ _ _ qq47 (Tropic.Step.of_zero _ _ true qq57)
                                                     have qq61 := fun (qq45 : Tropic.Good qq8 false false qq15) => Tropic.Step.cmp_link _ qq31 _ _ qq56 qq59 (@Iff.mp _ _ (@Tropic.Step.inv_good qq8 qq2 qq15 rfl _ _) qq45)
                                                     have qq65 := Tropic.Op.flipMul qq8 qq3 qq14 qq5 (Tropic.Op.divRow qq8 qq3 2)
                                                     have qq66 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro qq8 qq16 10 qq5 23 rfl rfl) _ _ (Tropic.spot_intro qq8 qq16 11 qq3 23 rfl rfl) _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ qq65 qq47)
                                                     have qq86 := Tropic.Lin.ofGood _ _ true qq11 false _ _ (Tropic.spot_intro qq8 qq16 5 qq10 23 rfl rfl) (Tropic.Op.maxY qq8 D qq9)
                                                     have qq88 := Tropic.Lin.ofGood _ _ _ qq11 _ _ _ qq21 (Tropic.Step.of_zero _ _ false qq22)
                                                     have qq89 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq8 qq16 _ qq11 _ qq20) (Tropic.Pack.spot (Nat.pow 23 2)) qq88
                                                     have qq99 := fun (qq97 : ¬Tropic.Good qq8 true false qq15) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction qq55) (@Iff.mp _ _ (@Tropic.Step.inv_good qq8 qq2 qq15 rfl _ _)
                                                       (@Tropic.Step.sign_cover qq8 qq15 qq97))
                                                     have qq112 := Tropic.checked qq8 qq16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 10)) 2) (Tropic.Pack.swap
                                                       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 11)) 1)))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 10)) 2)) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                       (Nat.pow 23 11)) 1))) 23 rfl rfl
                                                     have qq116 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq8 qq16 7 qq12 23 rfl rfl)
                                                     have qq117 := Tropic.Mag.ofUnit _ _ (Scale.R.val z) _ (Tropic.Mag.negUnit _ _ _ qq116)
                                                     have qq118 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro qq8 qq16 8 qq2 23 rfl rfl) _ _ (Tropic.spot_intro qq8 qq16 12 qq15 23 rfl rfl) rfl (Tropic.Step.cmp_link _ qq31 _ _ qq56 qq59)
                                                     have qq119 := Tropic.Mag.ofUnit _ _ (Scale.R.val z) _ qq118
                                                     have qq120 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq8 qq16 7 qq12 23 rfl rfl) _ _ (Tropic.spot_intro qq8 qq16 1 D 23 rfl rfl) (Classical.byContradiction qq37) qq40
                                                       (Tropic.Mag.rootMark qq8 (Scale.R.val z))
                                                     have qq125 := Tropic.Lin.ofZero _ _ true qq2 _ (@Tropic.Lin.rzPlus qq8 qq16 _ (@Tropic.Lin.radd qq8 qq16 qq13 _ (Tropic.spot_intro qq8 qq16 6 qq13 23 rfl rfl) qq12 _
                                                       (Tropic.spot_intro qq8 qq16 7 qq12 23 rfl rfl) qq2 _ (Tropic.spot_intro qq8 qq16 8 qq2 23 rfl rfl) (@Tropic.Op.subRow qq8 qq2 qq12)) _ qq48)
                                                     have qq129 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq8 qq16 _ (@Tropic.Lin.radd qq8 qq16 qq13 _ (Tropic.spot_intro qq8 qq16 6 qq13 23 rfl rfl) qq12 _
                                                       (Tropic.spot_intro qq8 qq16 7 qq12 23 rfl rfl) qq2 _ (Tropic.spot_intro qq8 qq16 8 qq2 23 rfl rfl) (@Tropic.Op.subRow qq8 qq2 qq12))) _ (@Tropic.Lin.rzPlus qq8 qq16 _
                                                       (@Tropic.Lin.radd qq8 qq16 _ _ (@Tropic.spot_intro qq8 qq16 13 _ 23 rfl rfl) B _ (@Tropic.spot_intro qq8 qq16 14 B 23 rfl rfl) qq2 _ (Tropic.spot_intro qq8 qq16 8 qq2 23 rfl rfl)
                                                       (@Tropic.Op.subRow qq8 qq2 B)) _ (Tropic.Lin.rzNeg _ _ _ qq48))
                                                     have qq179 := Tropic.spot_intro qq8 qq16 13 (Tropic.Op.sub qq8 qq2 B) 23 rfl rfl
                                                     have qq184 := fun (qq182 : ¬Tropic.Good qq8 true false qq14) => Tropic.Op.scalePos _ _ _ _ qq47 (Tropic.Step.sign_cover _ _ qq182)
                                                     have qq185 := Tropic.Lin.ofGood _ _ _ qq13 _ _ _ (Tropic.spot_intro qq8 qq16 9 qq14 23 rfl rfl) (Classical.byContradiction qq184)
                                                     have qq186 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 9)) qq185 2
                                                     have qq205 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction qq55)
                                                     have qq294 := Tropic.checked qq8 qq16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 9)) 2) (Tropic.Pack.swap
                                                       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 7)) 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 23 9))) 2))) 23 rfl rfl
                                                     have qq296 := fun (qq291 : ¬Tropic.Cmp qq8 qq31 qq14 qq12) => have qq292 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq8 qq16 7 qq12 23 rfl rfl) qq291 :);
                                                       have qq293 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq8 qq16 _ qq14 _ (Tropic.Lin.rzNeg _ _ _ qq48)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) qq292 :);
                                                       (Tropic.Lin.finish qq8 qq16 true qq14 true (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.spot_intro qq8 qq16 9 qq14 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 9)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 7)) 1)))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                          (Nat.pow 23 7)))) qq293 1 qq294 (Tropic.Op.scalePos _ _ _ _ qq47) :)
                                                     have qq297 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq8 qq16 9 qq14 23 rfl rfl) _ _ (Tropic.spot_intro qq8 qq16 7 qq12 23 rfl rfl) (Classical.byContradiction qq296) qq59
                                                       (Tropic.Mag.twoMark qq8 (Scale.R.val z))
                                                     have qq350 := fun (qq1 : ¬(0 < qq5 ∧ Grow (Scale.R.val z) 1 qq5)) => have qq273 := (fun (qq130 : Tropic.Promo qq8 true qq14 B) => have qq169 := (Tropic.Step.cmp_link _ qq31 _ _
                                                       (Tropic.Step.promo_cmp _ _ _ _ qq130) qq59 :); have qq170 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq8 qq16 14 B 23 rfl rfl) _ _
                                                       (Tropic.spot_intro qq8 qq16 7 qq12 23 rfl rfl) hb qq169 (Tropic.Mag.rootMark qq8 (Scale.R.val z)) :); have qq212 := (fun (qq140 : Tropic.Cmp qq8 qq31 D qq11) => have qq150 := (fun
                                                       (qq148 : Tropic.Good qq8 true true qq11) => have qq149 := (Tropic.Step.sign_zero _ qq11 (Tropic.Op.maxX qq8 D qq9) qq148 :); (Tropic.Step.cmp_link _ _ _ _ qq140 qq41 qq149 :) :);
                                                       have qq152 := (fun (qq144 : ¬Tropic.Promo qq8 true qq11 |D|) => have qq145 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq8 qq16 4 (|D|) 23 rfl rfl) qq144 :);
                                                       have qq146 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) qq145 2 :); have qq147 := (Tropic.Lin.plus _ _ _ _ _ qq146 (Tropic.Pack.spot
                                                       (Nat.pow 23 5)) qq86 :); (Tropic.Lin.finish qq8 qq16 true qq11 true (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.spot_intro qq8 qq16 3 qq11 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))
                                                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 23 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 23 4))))))) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) 2) (Tropic.Pack.spot (Nat.pow 23 5))))
                                                       (Tropic.Lin.plus _ _ _ _ _ qq89 _ qq147) 0 (@Tropic.checked qq8 qq16 _ 23 rfl rfl) qq150 :) :); have qq153 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq152) :);
                                                       have qq154 := (Tropic.Step.cmp_link _ qq31 _ _ qq153 (Tropic.Step.cmp_link _ _ _ _ qq140 qq41) :); have qq157 := (fun (qq155 : ¬Tropic.Good qq8 true false |D|) =>
                                                       Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction qq152) (Tropic.Step.sign_cover _ _ qq155) :); have qq158 := (Tropic.Step.prod_sign _ _ _ _ (Tropic.Op.divRow qq8 (|D|) qq2) _ _
                                                       (Classical.byContradiction qq157) (Classical.byContradiction qq99) :); have qq160 := (fun (qq143 : Tropic.Good qq8 true true qq3) => Tropic.Step.prod_nz _ _ _ _ (Tropic.Op.divRow qq8
                                                       (|D|) qq2) qq154 qq61 (Tropic.Step.sign_zero _ _ qq158 qq143) :); have qq162 := (fun (qq142 : ¬Tropic.Promo qq8 true qq3 qq5) => Tropic.Lin.finish qq8 qq16 true qq3 true
                                                       (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.spot_intro qq8 qq16 11 qq3 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 10)) 2)
                                                       (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 11)) 1))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) 2))
                                                       (@Tropic.Lin.plus qq8 qq16 _ qq3 _ (Tropic.Lin.ofZero _ _ true qq3 _ qq66) _ (@Tropic.Lin.times qq8 qq16 _ qq3 _ (@Tropic.Lin.ofNotPromo qq8 qq16 qq3 _ qq5 _
                                                       (Tropic.spot_intro qq8 qq16 10 qq5 23 rfl rfl) qq142) 2)) 0 (@Tropic.checked qq8 qq16 _ 23 rfl rfl) qq160 :); have qq163 := (Tropic.Step.promo_sign _ _ _ _
                                                       (Classical.byContradiction qq162) :); have qq164 := (@Iff.mpr (0 < qq5) (¬Tropic.Good qq8 true true qq5) (Tropic.Op.ltNot qq8 (Tropic.Step.zero qq8) qq5) qq163 :); have qq166 := (fun
                                                       (qq141 : Tropic.Cmp qq8 (Scale.R.val z) qq12 qq5) => have qq165 := (@And.intro _ (Grow (Scale.R.val z) 1 qq5) qq164 qq141 :); (qq1 qq165 :) :);
                                                       have qq167 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq162) :); have qq168 := (Tropic.Step.prod_nz _ _ _ _ (Tropic.Op.divRow qq8 (|D|) qq2) qq154 qq61 :);
                                                       have qq171 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq8 qq16 _ _ (@Tropic.Mag.negUnit qq8 qq16 _ (@Tropic.Mag.ofMul qq8 qq16 _ _ (Tropic.spot_intro qq8 qq16 4
                                                       (|D|) 23 rfl rfl) qq15 _ (Tropic.spot_intro qq8 qq16 12 qq15 23 rfl rfl) qq3 _ (Tropic.spot_intro qq8 qq16 11 qq3 23 rfl rfl) (Tropic.Op.divRow qq8 (|D|) qq2) qq168))) _
                                                       (Tropic.Mag.plus _ _ _ _ qq120 _ qq170) :); have qq172 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq117 _ qq119) _ qq171 :); have qq173 := (Tropic.Mag.weak _ _ _ qq31 _ _
                                                       (Tropic.spot_intro qq8 qq16 3 qq11 23 rfl rfl) _ _ (Tropic.spot_intro qq8 qq16 4 (|D|) 23 rfl rfl) qq153 (Tropic.Step.cmp_link _ _ _ _ qq140 qq41) (Tropic.Mag.twoMark qq8
                                                       (Scale.R.val z)) :); have qq174 := (Tropic.Mag.weak _ _ _ qq31 _ _ (Tropic.spot_intro qq8 qq16 11 qq3 23 rfl rfl) _ _ (Tropic.spot_intro qq8 qq16 10 qq5 23 rfl rfl) qq167 qq168
                                                       (Tropic.Mag.twoMark qq8 (Scale.R.val z)) :); have qq200 := (fun (qq176 : Tropic.Cmp qq8 qq31 qq2 qq13) => have qq177 := (Tropic.Mag.weak _ _ _ _ _ _
                                                       (Tropic.spot_intro qq8 qq16 8 qq2 23 rfl rfl) _ _ (Tropic.spot_intro qq8 qq16 6 qq13 23 rfl rfl) qq176 (Tropic.Step.cmp_link _ qq31 _ _ qq56 qq59) (Tropic.Mag.twoMark qq8
                                                       (Scale.R.val z)) :); have qq180 := (Tropic.Step.cmp_link _ _ _ _ qq176 (Tropic.Step.cmp_link _ qq31 _ _ qq56 qq59) :); have qq181 := (Tropic.Step.of_zero _
                                                       (Tropic.Op.sub qq8 qq2 B) true (Tropic.Op.maxComp qq8 qq12 B qq180) :); have qq187 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13)))
                                                       (Tropic.Lin.ofGood _ _ _ qq13 _ _ _ qq179 qq181) _ qq186 :); have qq193 := (fun (qq190 : Tropic.Good qq8 true true qq13) => have qq191 := (Tropic.Step.sign_zero _ qq13
                                                       (Tropic.Op.maxX qq8 qq12 B) qq190 :); (Tropic.Step.cmp_link _ _ _ _ qq176 (Tropic.Step.cmp_link _ qq31 _ _ qq56 qq59) qq191 :) :); have qq195 := (fun
                                                       (qq178 : ¬Tropic.Cmp qq8 qq31 qq13 B) => have qq188 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq8 qq16 14 B 23 rfl rfl) qq178 :);
                                                       have qq189 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq8 qq16 _ qq13 _ qq129) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))) qq188 :);
                                                       (Tropic.Lin.finish qq8 qq16 true qq13 true (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.spot_intro qq8 qq16 6 qq13 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))))
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))
                                                       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 9)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 7)) 1))))))
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 9)) 2)))
                                                       (Tropic.Lin.plus _ _ _ _ _ qq189 _ qq187) 0 (@Tropic.checked qq8 qq16 _ 23 rfl rfl) qq193 :) :); have qq196 := (Tropic.Mag.weak _ _ _ _ _ _
                                                       (Tropic.spot_intro qq8 qq16 6 qq13 23 rfl rfl) _ _ (Tropic.spot_intro qq8 qq16 14 B 23 rfl rfl) (Classical.byContradiction qq195) qq180 (Tropic.Mag.twoMark qq8 (Scale.R.val z)) :);
                                                       have qq197 := (Tropic.Mag.plus _ _ _ _ qq174 _ (Tropic.Mag.plus _ _ _ _ qq177 _ qq196) :); have qq198 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq8 qq16 _ _
                                                       (@Tropic.Mag.weak qq8 qq16 _ qq31 D _ (Tropic.spot_intro qq8 qq16 1 D 23 rfl rfl) qq11 _ (Tropic.spot_intro qq8 qq16 3 qq11 23 rfl rfl) qq140 qq41 (Tropic.Mag.twoMark qq8
                                                       (Scale.R.val z))) _ qq173) _ qq197 :); have qq199 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq8 qq16 10 qq5 23 rfl rfl) _ _
                                                       (Tropic.spot_intro qq8 qq16 7 qq12 23 rfl rfl) qq166 (Tropic.Step.cmp_link _ qq31 _ _ qq167 qq168) _ (Tropic.Mag.plus _ _ _ _ qq172 _ qq198) (@Tropic.checked qq8 qq16 _ 23 rfl rfl) :);
                                                       (Tropic.Mag.finish _ _ qq199 :) :); have qq201 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq8 qq16 6 qq13 23 rfl rfl) qq200 :); have qq207 := (fun
                                                       (qq175 : ¬Tropic.Cmp qq8 qq31 qq2 qq14) => have qq202 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq8 qq16 9 qq14 23 rfl rfl) qq175 :);
                                                       have qq203 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) qq202 2 :); have qq204 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 23 6))) qq201 _ qq203 :); (Tropic.Lin.finish qq8 qq16 true qq2 true (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.spot_intro qq8 qq16 8 qq2 23 rfl rfl) (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))
                                                       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 9)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 7)) 1)))) (Tropic.Pack.plus
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) 2))) (Tropic.Lin.plus _ _ _ _ _ qq125 _ qq204) 0
                                                       (@Tropic.checked qq8 qq16 _ 23 rfl rfl) qq205 :) :); have qq208 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq8 qq16 8 qq2 23 rfl rfl) _ _
                                                       (Tropic.spot_intro qq8 qq16 9 qq14 23 rfl rfl) (Classical.byContradiction qq207) (Tropic.Step.cmp_link _ qq31 _ _ qq56 qq59) (Tropic.Mag.twoMark qq8 (Scale.R.val z)) :);
                                                       have qq209 := (Tropic.Mag.plus _ _ _ _ qq173 _ (Tropic.Mag.plus _ _ _ _ qq174 _ qq208) :); have qq210 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq8 qq16 _ _
                                                       (@Tropic.Mag.weak qq8 qq16 _ qq31 qq14 _ (Tropic.spot_intro qq8 qq16 9 qq14 23 rfl rfl) B _ (Tropic.spot_intro qq8 qq16 14 B 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq130) qq59
                                                       (Tropic.Mag.twoMark qq8 (Scale.R.val z))) _ (@Tropic.Mag.weak qq8 qq16 _ qq31 D _ (Tropic.spot_intro qq8 qq16 1 D 23 rfl rfl) qq11 _
                                                       (Tropic.spot_intro qq8 qq16 3 qq11 23 rfl rfl) qq140 qq41 (Tropic.Mag.twoMark qq8 (Scale.R.val z)))) _ qq209 :); have qq211 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                       (Tropic.spot_intro qq8 qq16 10 qq5 23 rfl rfl) _ _ (Tropic.spot_intro qq8 qq16 7 qq12 23 rfl rfl) qq166 (Tropic.Step.cmp_link _ qq31 _ _ qq167 qq168) _
                                                       (Tropic.Mag.plus _ _ _ _ qq172 _ qq210) (@Tropic.checked qq8 qq16 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ qq211 :) :); have qq213 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                       (Tropic.spot_intro qq8 qq16 3 qq11 23 rfl rfl) qq212 :); have qq217 := (fun (qq139 : ¬Tropic.Cmp qq8 qq31 D qq10) => have qq214 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                       (Tropic.spot_intro qq8 qq16 5 qq10 23 rfl rfl) qq139 :); have qq215 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 3)) qq213 (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 23 5))) qq214 :); (Tropic.Lin.finish qq8 qq16 false D true (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.spot_intro qq8 qq16 1 D 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 23 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))))
                                                       (Tropic.Lin.plus _ _ _ _ _ qq33 _ qq215) 1 (@Tropic.checked qq8 qq16 _ 23 rfl rfl) qq41 :) :); have qq220 := (fun (qq138 : Tropic.Good qq8 true true qq10) =>
                                                       have qq218 := (Tropic.Step.sign_zero _ qq10 (Tropic.Op.maxY qq8 D qq9) qq138 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq217) qq41 qq218 :) :); have qq222 := (fun
                                                       (qq134 : ¬Tropic.Promo qq8 true qq10 |D|) => have qq135 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq8 qq16 4 (|D|) 23 rfl rfl) qq134 :);
                                                       have qq136 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) qq135 2 :); have qq137 := (Tropic.Lin.plus _ _ _ _ _ qq136 (Tropic.Pack.spot
                                                       (Nat.pow 23 3)) qq27 :); (Tropic.Lin.finish qq8 qq16 true qq10 true (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.spot_intro qq8 qq16 5 qq10 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))
                                                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 23 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 23 4))))))) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) 2) (Tropic.Pack.spot (Nat.pow 23 3))))
                                                       (Tropic.Lin.plus _ _ _ _ _ qq24 _ qq137) 0 (@Tropic.checked qq8 qq16 _ 23 rfl rfl) qq220 :) :); have qq223 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq222) :);
                                                       have qq224 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq217) qq41 :); have qq227 := (fun (qq225 : ¬Tropic.Good qq8 true false |D|) => Tropic.Step.promo_sign _ _ _ _
                                                       (Classical.byContradiction qq222) (Tropic.Step.sign_cover _ _ qq225) :); have qq228 := (Tropic.Step.prod_sign _ _ _ _ (Tropic.Op.divRow qq8 (|D|) qq2) _ _
                                                       (Classical.byContradiction qq227) (Classical.byContradiction qq99) :); have qq230 := (fun (qq133 : Tropic.Good qq8 true true qq3) => Tropic.Step.prod_nz _ _ _ _ (Tropic.Op.divRow qq8
                                                       (|D|) qq2) (Tropic.Step.cmp_link _ qq31 _ _ qq223 qq224) qq61 (Tropic.Step.sign_zero _ _ qq228 qq133) :); have qq232 := (fun (qq132 : ¬Tropic.Promo qq8 true qq3 qq5) =>
                                                       Tropic.Lin.finish qq8 qq16 true qq3 true (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.spot_intro qq8 qq16 11 qq3 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                       (Tropic.Pack.spot (Nat.pow 23 10)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 11)) 1))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 23 10))) 2)) (@Tropic.Lin.plus qq8 qq16 _ qq3 _ (Tropic.Lin.ofZero _ _ true qq3 _ qq66) _ (@Tropic.Lin.times qq8 qq16 _ qq3 _ (@Tropic.Lin.ofNotPromo qq8 qq16 qq3 _ qq5 _
                                                       (Tropic.spot_intro qq8 qq16 10 qq5 23 rfl rfl) qq132) 2)) 0 (@Tropic.checked qq8 qq16 _ 23 rfl rfl) qq230 :); have qq233 := (Tropic.Step.promo_sign _ _ _ _
                                                       (Classical.byContradiction qq232) :); have qq234 := (@Iff.mpr (0 < qq5) (¬Tropic.Good qq8 true true qq5) (Tropic.Op.ltNot qq8 (Tropic.Step.zero qq8) qq5) qq233 :); have qq236 := (fun
                                                       (qq131 : Tropic.Cmp qq8 (Scale.R.val z) qq12 qq5) => have qq235 := (@And.intro _ (Grow (Scale.R.val z) 1 qq5) qq234 qq131 :); (qq1 qq235 :) :);
                                                       have qq237 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq232) :); have qq238 := (Tropic.Step.prod_nz _ _ _ _ (Tropic.Op.divRow qq8 (|D|) qq2)
                                                       (Tropic.Step.cmp_link _ qq31 _ _ qq223 qq224) qq61 :); have qq239 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq8 qq16 _ _ (@Tropic.Mag.negUnit qq8 qq16 _
                                                       (@Tropic.Mag.ofMul qq8 qq16 _ _ (Tropic.spot_intro qq8 qq16 4 (|D|) 23 rfl rfl) qq15 _ (Tropic.spot_intro qq8 qq16 12 qq15 23 rfl rfl) qq3 _
                                                       (Tropic.spot_intro qq8 qq16 11 qq3 23 rfl rfl) (Tropic.Op.divRow qq8 (|D|) qq2) qq238))) _ (Tropic.Mag.plus _ _ _ _ qq120 _ qq170) :); have qq240 := (Tropic.Mag.plus _ _ _ _
                                                       (Tropic.Mag.plus _ _ _ _ qq117 _ qq119) _ qq239 :); have qq241 := (Tropic.Mag.weak _ _ _ qq31 _ _ (Tropic.spot_intro qq8 qq16 11 qq3 23 rfl rfl) _ _
                                                       (Tropic.spot_intro qq8 qq16 10 qq5 23 rfl rfl) qq237 qq238 (Tropic.Mag.twoMark qq8 (Scale.R.val z)) :); have qq258 := (Tropic.Mag.weak _ _ _ qq31 _ _
                                                       (Tropic.spot_intro qq8 qq16 5 qq10 23 rfl rfl) _ _ (Tropic.spot_intro qq8 qq16 4 (|D|) 23 rfl rfl) qq223 qq224 (Tropic.Mag.twoMark qq8 (Scale.R.val z)) :); have qq262 := (fun
                                                       (qq243 : Tropic.Cmp qq8 qq31 qq2 qq13) => have qq244 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq8 qq16 8 qq2 23 rfl rfl) _ _
                                                       (Tropic.spot_intro qq8 qq16 6 qq13 23 rfl rfl) qq243 (Tropic.Step.cmp_link _ qq31 _ _ qq56 qq59) (Tropic.Mag.twoMark qq8 (Scale.R.val z)) :);
                                                       have qq246 := (Tropic.Step.cmp_link _ _ _ _ qq243 (Tropic.Step.cmp_link _ qq31 _ _ qq56 qq59) :); have qq247 := (Tropic.Step.of_zero _ (Tropic.Op.sub qq8 qq2 B) true
                                                       (Tropic.Op.maxComp qq8 qq12 B qq246) :); have qq248 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13)))
                                                       (Tropic.Lin.ofGood _ _ _ qq13 _ _ _ qq179 qq247) _ qq186 :); have qq254 := (fun (qq251 : Tropic.Good qq8 true true qq13) => have qq252 := (Tropic.Step.sign_zero _ qq13
                                                       (Tropic.Op.maxX qq8 qq12 B) qq251 :); (Tropic.Step.cmp_link _ _ _ _ qq243 (Tropic.Step.cmp_link _ qq31 _ _ qq56 qq59) qq252 :) :); have qq256 := (fun
                                                       (qq245 : ¬Tropic.Cmp qq8 qq31 qq13 B) => have qq249 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq8 qq16 14 B 23 rfl rfl) qq245 :);
                                                       have qq250 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq8 qq16 _ qq13 _ qq129) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))) qq249 :);
                                                       (Tropic.Lin.finish qq8 qq16 true qq13 true (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.spot_intro qq8 qq16 6 qq13 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))))
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))
                                                       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 9)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 7)) 1))))))
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 9)) 2)))
                                                       (Tropic.Lin.plus _ _ _ _ _ qq250 _ qq248) 0 (@Tropic.checked qq8 qq16 _ 23 rfl rfl) qq254 :) :); have qq257 := (Tropic.Mag.weak _ _ _ _ _ _
                                                       (Tropic.spot_intro qq8 qq16 6 qq13 23 rfl rfl) _ _ (Tropic.spot_intro qq8 qq16 14 B 23 rfl rfl) (Classical.byContradiction qq256) qq246 (Tropic.Mag.twoMark qq8 (Scale.R.val z)) :);
                                                       have qq259 := (Tropic.Mag.plus _ _ _ _ qq244 _ (Tropic.Mag.plus _ _ _ _ qq257 _ qq258) :); have qq260 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq8 qq16 _ _
                                                       (@Tropic.Mag.weak qq8 qq16 _ qq31 D _ (Tropic.spot_intro qq8 qq16 1 D 23 rfl rfl) qq10 _ (Tropic.spot_intro qq8 qq16 5 qq10 23 rfl rfl) (Classical.byContradiction qq217) qq41
                                                       (Tropic.Mag.twoMark qq8 (Scale.R.val z))) _ qq241) _ qq259 :); have qq261 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq8 qq16 10 qq5 23 rfl rfl) _ _
                                                       (Tropic.spot_intro qq8 qq16 7 qq12 23 rfl rfl) qq236 (Tropic.Step.cmp_link _ qq31 _ _ qq237 qq238) _ (Tropic.Mag.plus _ _ _ _ qq240 _ qq260) (@Tropic.checked qq8 qq16 _ 23 rfl rfl) :);
                                                       (Tropic.Mag.finish _ _ qq261 :) :); have qq263 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq8 qq16 6 qq13 23 rfl rfl) qq262 :); have qq268 := (fun
                                                       (qq242 : ¬Tropic.Cmp qq8 qq31 qq2 qq14) => have qq264 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq8 qq16 9 qq14 23 rfl rfl) qq242 :);
                                                       have qq265 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) qq264 2 :); have qq266 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 23 6))) qq263 _ qq265 :); (Tropic.Lin.finish qq8 qq16 true qq2 true (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.spot_intro qq8 qq16 8 qq2 23 rfl rfl) (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))
                                                       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 9)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 7)) 1)))) (Tropic.Pack.plus
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) 2))) (Tropic.Lin.plus _ _ _ _ _ qq125 _ qq266) 0
                                                       (@Tropic.checked qq8 qq16 _ 23 rfl rfl) qq205 :) :); have qq269 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq8 qq16 8 qq2 23 rfl rfl) _ _
                                                       (Tropic.spot_intro qq8 qq16 9 qq14 23 rfl rfl) (Classical.byContradiction qq268) (Tropic.Step.cmp_link _ qq31 _ _ qq56 qq59) (Tropic.Mag.twoMark qq8 (Scale.R.val z)) :);
                                                       have qq270 := (Tropic.Mag.plus _ _ _ _ qq241 _ (Tropic.Mag.plus _ _ _ _ qq269 _ qq258) :); have qq271 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq8 qq16 _ _
                                                       (@Tropic.Mag.weak qq8 qq16 _ qq31 qq14 _ (Tropic.spot_intro qq8 qq16 9 qq14 23 rfl rfl) B _ (Tropic.spot_intro qq8 qq16 14 B 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq130) qq59
                                                       (Tropic.Mag.twoMark qq8 (Scale.R.val z))) _ (@Tropic.Mag.weak qq8 qq16 _ qq31 D _ (Tropic.spot_intro qq8 qq16 1 D 23 rfl rfl) qq10 _ (Tropic.spot_intro qq8 qq16 5 qq10 23 rfl rfl)
                                                       (Classical.byContradiction qq217) qq41 (Tropic.Mag.twoMark qq8 (Scale.R.val z)))) _ qq270 :); have qq272 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                       (Tropic.spot_intro qq8 qq16 10 qq5 23 rfl rfl) _ _ (Tropic.spot_intro qq8 qq16 7 qq12 23 rfl rfl) qq236 (Tropic.Step.cmp_link _ qq31 _ _ qq237 qq238) _
                                                       (Tropic.Mag.plus _ _ _ _ qq240 _ qq271) (@Tropic.checked qq8 qq16 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ qq272 :) :); have qq274 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                       (Tropic.spot_intro qq8 qq16 14 B 23 rfl rfl) qq273 :); have qq275 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq14 _ qq129) (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 23 14))) qq274 :); have qq279 := (fun (qq128 : ¬Tropic.Cmp qq8 qq31 qq14 (Tropic.Op.sub qq8 qq2 B)) => have qq276 := (Tropic.Lin.ofSmall _ _ true _ true _ _ qq179 qq128 :);
                                                       have qq277 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 6)) qq51 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))) qq276 :); (Tropic.Lin.finish qq8 qq16 true qq14 true
                                                       (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.spot_intro qq8 qq16 9 qq14 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 9)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 7)) 1)))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 23 14)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))))) (Tropic.Lin.plus _ _ _ _ _ qq275 _ qq277) 1
                                                       (@Tropic.checked qq8 qq16 _ 23 rfl rfl) (Tropic.Op.scalePos _ _ _ _ qq47) :) :); have qq281 := (fun (qq127 : ¬Tropic.Good qq8 false false qq13) => Tropic.Step.cmp_link _ _ _ _
                                                       (Classical.byContradiction qq279) qq59 (Tropic.Op.maxComp qq8 qq12 B qq127) :); have qq283 := (fun (qq126 : Tropic.Cmp qq8 qq31 qq2 qq13) => Tropic.Step.cmp_link _ _ _ _ qq126
                                                       (Tropic.Step.cmp_link _ qq31 _ _ qq56 qq59) (Classical.byContradiction qq281) :); have qq284 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                       (Tropic.spot_intro qq8 qq16 6 qq13 23 rfl rfl) qq283 :); have qq289 := (fun (qq124 : ¬Tropic.Cmp qq8 qq31 qq2 qq14) => have qq285 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                       (Tropic.spot_intro qq8 qq16 9 qq14 23 rfl rfl) qq124 :); have qq286 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) qq285 2 :);
                                                       have qq287 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) qq284 _ qq286 :); (Tropic.Lin.finish qq8 qq16 true qq2 true (Tropic.Pack.spot (Nat.pow 23 8))
                                                       (Tropic.spot_intro qq8 qq16 8 qq2 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot
                                                       (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 9)) 2) (Tropic.Pack.swap (Tropic.Pack.times
                                                       (Tropic.Pack.spot (Nat.pow 23 7)) 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 23 9))) 2))) (Tropic.Lin.plus _ _ _ _ _ qq125 _ qq287) 0 (@Tropic.checked qq8 qq16 _ 23 rfl rfl) qq205 :) :); have qq290 := (Tropic.Mag.weak _ _ _ _ _ _
                                                       (Tropic.spot_intro qq8 qq16 8 qq2 23 rfl rfl) _ _ (Tropic.spot_intro qq8 qq16 9 qq14 23 rfl rfl) (Classical.byContradiction qq289) (Tropic.Step.cmp_link _ qq31 _ _ qq56 qq59)
                                                       (Tropic.Mag.twoMark qq8 (Scale.R.val z)) :); have qq325 := (fun (qq62 : ¬Tropic.Good qq8 false false qq3) => have qq114 := (fun (qq108 : ¬Tropic.Cmp qq8 qq31 qq3 qq5) =>
                                                       have qq109 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq8 qq16 10 qq5 23 rfl rfl) qq108 :); have qq110 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot
                                                       (Nat.pow 23 10)) qq109 2 :); have qq111 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq8 qq16 _ qq3 _ (@Tropic.Lin.rzNeg qq8 qq16 _ qq66)) _ qq110 :);
                                                       (Tropic.Lin.finish qq8 qq16 false qq3 false (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.spot_intro qq8 qq16 11 qq3 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 10)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 11)) 1)))) (Tropic.Pack.times (Tropic.Pack.spot
                                                       (Nat.pow 23 10)) 2)) qq111 0 qq112 qq62 :) :); have qq115 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq114) qq62 :); have qq121 := (Tropic.Mag.plus _ _ _ _
                                                       (@Tropic.Mag.ofUnit qq8 qq16 _ _ (@Tropic.Mag.negUnit qq8 qq16 _ (@Tropic.Mag.ofMul qq8 qq16 _ _ (Tropic.spot_intro qq8 qq16 4 (|D|) 23 rfl rfl) qq15 _
                                                       (Tropic.spot_intro qq8 qq16 12 qq15 23 rfl rfl) qq3 _ (Tropic.spot_intro qq8 qq16 11 qq3 23 rfl rfl) (Tropic.Op.divRow qq8 (|D|) qq2) qq62))) _ qq120 :);
                                                       have qq122 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq117 _ qq119) _ qq121 :); have qq123 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq8 qq16 11 qq3 23 rfl rfl) _ _
                                                       (Tropic.spot_intro qq8 qq16 10 qq5 23 rfl rfl) (Classical.byContradiction qq114) qq62 (Tropic.Mag.twoMark qq8 (Scale.R.val z)) :); have qq298 := (Tropic.Mag.plus _ _ _ _ qq123 _
                                                       (Tropic.Mag.plus _ _ _ _ qq290 _ qq297) :); have qq301 := (fun (qq78 : Tropic.Cmp qq8 qq31 D qq11) => have qq92 := (fun (qq90 : Tropic.Good qq8 true true qq11) =>
                                                       have qq91 := (Tropic.Step.sign_zero _ qq11 (Tropic.Op.maxX qq8 D qq9) qq90 :); (Tropic.Step.cmp_link _ _ _ _ qq78 qq41 qq91 :) :); have qq94 := (fun
                                                       (qq83 : ¬Tropic.Promo qq8 true qq11 |D|) => have qq84 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq8 qq16 4 (|D|) 23 rfl rfl) qq83 :);
                                                       have qq85 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) qq84 2 :); have qq87 := (Tropic.Lin.plus _ _ _ _ _ qq85 (Tropic.Pack.spot
                                                       (Nat.pow 23 5)) qq86 :); (Tropic.Lin.finish qq8 qq16 true qq11 true (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.spot_intro qq8 qq16 3 qq11 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))
                                                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 23 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 23 4))))))) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) 2) (Tropic.Pack.spot (Nat.pow 23 5))))
                                                       (Tropic.Lin.plus _ _ _ _ _ qq89 _ qq87) 0 (@Tropic.checked qq8 qq16 _ 23 rfl rfl) qq92 :) :); have qq96 := (fun (qq82 : ¬Tropic.Good qq8 true false |D|) =>
                                                       Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction qq94) (Tropic.Step.sign_cover _ _ qq82) :); have qq100 := (Tropic.Step.prod_sign _ _ _ _ (Tropic.Op.divRow qq8 (|D|) qq2) _ _
                                                       (Classical.byContradiction qq96) (Classical.byContradiction qq99) :); have qq101 := (fun (qq81 : Tropic.Good qq8 true true qq3) => qq62 (Tropic.Step.sign_zero _ _ qq100 qq81) :);
                                                       have qq103 := (fun (qq80 : ¬Tropic.Promo qq8 true qq3 qq5) => Tropic.Lin.finish qq8 qq16 true qq3 true (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.spot_intro qq8 qq16 11 qq3 23 rfl rfl)
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 10)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 11)) 1)))
                                                       (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) 2)) (@Tropic.Lin.plus qq8 qq16 _ qq3 _ (Tropic.Lin.ofZero _ _ true qq3 _ qq66) _
                                                       (@Tropic.Lin.times qq8 qq16 _ qq3 _ (@Tropic.Lin.ofNotPromo qq8 qq16 qq3 _ qq5 _ (Tropic.spot_intro qq8 qq16 10 qq5 23 rfl rfl) qq80) 2)) 0
                                                       (@Tropic.checked qq8 qq16 _ 23 rfl rfl) qq101 :); have qq104 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction qq103) :); have qq105 := (@Iff.mpr (0 < qq5)
                                                       (¬Tropic.Good qq8 true true qq5) (Tropic.Op.ltNot qq8 (Tropic.Step.zero qq8) qq5) qq104 :); have qq107 := (fun (qq79 : Tropic.Cmp qq8 (Scale.R.val z) qq12 qq5) =>
                                                       have qq106 := (@And.intro _ (Grow (Scale.R.val z) 1 qq5) qq105 qq79 :); (qq1 qq106 :) :); have qq299 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq8 qq16 _ _
                                                       (@Tropic.Mag.weak qq8 qq16 _ qq31 D _ (Tropic.spot_intro qq8 qq16 1 D 23 rfl rfl) qq11 _ (Tropic.spot_intro qq8 qq16 3 qq11 23 rfl rfl) qq78 qq41 (@Tropic.Mag.twoMark qq8 _)) _
                                                       (@Tropic.Mag.weak qq8 qq16 _ qq31 qq11 _ (Tropic.spot_intro qq8 qq16 3 qq11 23 rfl rfl) _ _ (Tropic.spot_intro qq8 qq16 4 (|D|) 23 rfl rfl) (@Tropic.Step.promo_cmp qq8 qq11 _ _
                                                       (Classical.byContradiction qq94)) (@Tropic.Step.cmp_link qq8 qq31 D qq11 qq78 qq41) (@Tropic.Mag.twoMark qq8 _))) _ qq298 :); have qq300 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                       (Tropic.spot_intro qq8 qq16 10 qq5 23 rfl rfl) _ _ (Tropic.spot_intro qq8 qq16 7 qq12 23 rfl rfl) qq107 qq115 _ (Tropic.Mag.plus _ _ _ _ qq122 _ qq299)
                                                       (@Tropic.checked qq8 qq16 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ qq300 :) :); have qq302 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                       (Tropic.spot_intro qq8 qq16 3 qq11 23 rfl rfl) qq301 :); have qq306 := (fun (qq77 : ¬Tropic.Cmp qq8 qq31 D qq10) => have qq303 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                       (Tropic.spot_intro qq8 qq16 5 qq10 23 rfl rfl) qq77 :); have qq304 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 3)) qq302 (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 23 5))) qq303 :); (Tropic.Lin.finish qq8 qq16 false D true (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.spot_intro qq8 qq16 1 D 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 23 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))))
                                                       (Tropic.Lin.plus _ _ _ _ _ qq33 _ qq304) 1 (@Tropic.checked qq8 qq16 _ 23 rfl rfl) qq41 :) :); have qq309 := (fun (qq76 : Tropic.Good qq8 true true qq10) =>
                                                       have qq307 := (Tropic.Step.sign_zero _ qq10 (Tropic.Op.maxY qq8 D qq9) qq76 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq306) qq41 qq307 :) :); have qq311 := (fun
                                                       (qq72 : ¬Tropic.Promo qq8 true qq10 |D|) => have qq73 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq8 qq16 4 (|D|) 23 rfl rfl) qq72 :);
                                                       have qq74 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) qq73 2 :); have qq75 := (Tropic.Lin.plus _ _ _ _ _ qq74 (Tropic.Pack.spot
                                                       (Nat.pow 23 3)) qq27 :); (Tropic.Lin.finish qq8 qq16 true qq10 true (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.spot_intro qq8 qq16 5 qq10 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))
                                                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 23 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 23 4))))))) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) 2) (Tropic.Pack.spot (Nat.pow 23 3))))
                                                       (Tropic.Lin.plus _ _ _ _ _ qq24 _ qq75) 0 (@Tropic.checked qq8 qq16 _ 23 rfl rfl) qq309 :) :); have qq313 := (fun (qq71 : ¬Tropic.Good qq8 true false |D|) =>
                                                       Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction qq311) (Tropic.Step.sign_cover _ _ qq71) :); have qq314 := (Tropic.Step.prod_sign _ _ _ _ (Tropic.Op.divRow qq8 (|D|) qq2) _ _
                                                       (Classical.byContradiction qq313) (Classical.byContradiction qq99) :); have qq315 := (fun (qq70 : Tropic.Good qq8 true true qq3) => qq62 (Tropic.Step.sign_zero _ _ qq314 qq70) :);
                                                       have qq317 := (fun (qq64 : ¬Tropic.Promo qq8 true qq3 qq5) => have qq67 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq8 qq16 10 qq5 23 rfl rfl) qq64 :);
                                                       have qq68 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) qq67 2 :); have qq69 := (Tropic.Lin.plus _ _ _ _ _
                                                       (Tropic.Lin.ofZero _ _ true qq3 _ qq66) _ qq68 :); (Tropic.Lin.finish qq8 qq16 true qq3 true (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.spot_intro qq8 qq16 11 qq3 23 rfl rfl)
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 10)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 11)) 1)))
                                                       (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) 2)) qq69 0 (@Tropic.checked qq8 qq16 _ 23 rfl rfl) qq315 :) :); have qq318 := (Tropic.Step.promo_sign _ _ _ _
                                                       (Classical.byContradiction qq317) :); have qq319 := (@Iff.mpr (0 < qq5) (¬Tropic.Good qq8 true true qq5) (Tropic.Op.ltNot qq8 (Tropic.Step.zero qq8) qq5) qq318 :); have qq321 := (fun
                                                       (qq63 : Tropic.Cmp qq8 (Scale.R.val z) qq12 qq5) => have qq320 := (@And.intro _ (Grow (Scale.R.val z) 1 qq5) qq319 qq63 :); (qq1 qq320 :) :);
                                                       have qq322 := (Tropic.Mag.plus _ _ _ _ qq290 _ (@Tropic.Mag.plus qq8 qq16 _ _ (@Tropic.Mag.weak qq8 qq16 _ qq31 qq10 _ (Tropic.spot_intro qq8 qq16 5 qq10 23 rfl rfl) _ _
                                                       (Tropic.spot_intro qq8 qq16 4 (|D|) 23 rfl rfl) (@Tropic.Step.promo_cmp qq8 qq10 _ _ (Classical.byContradiction qq311)) (@Tropic.Step.cmp_link qq8 qq31 D qq10
                                                       (Classical.byContradiction qq306) qq41) (Tropic.Mag.twoMark qq8 (Scale.R.val z))) _ qq297) :); have qq323 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq8 qq16 _ _
                                                       (@Tropic.Mag.weak qq8 qq16 _ qq31 D _ (Tropic.spot_intro qq8 qq16 1 D 23 rfl rfl) qq10 _ (Tropic.spot_intro qq8 qq16 5 qq10 23 rfl rfl) (Classical.byContradiction qq306) qq41
                                                       (Tropic.Mag.twoMark qq8 (Scale.R.val z))) _ qq123) _ qq322 :); have qq324 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq8 qq16 10 qq5 23 rfl rfl) _ _
                                                       (Tropic.spot_intro qq8 qq16 7 qq12 23 rfl rfl) qq321 qq115 _ (Tropic.Mag.plus _ _ _ _ qq122 _ qq323) (@Tropic.checked qq8 qq16 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ qq324 :) :);
                                                       have qq327 := (fun (qq44 : ¬Tropic.Good qq8 false false |D|) => Tropic.Step.prod_nz _ _ _ _ (Tropic.Op.divRow qq8 (|D|) qq2) qq44 qq61 (Classical.byContradiction qq325) :);
                                                       have qq328 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction qq327) :); have qq329 := (fun (qq43 : Tropic.Promo qq8 true qq11 |D|) =>
                                                       Tropic.Step.promo_sign _ _ _ _ qq43 qq328 :); have qq330 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq8 qq16 4 (|D|) 23 rfl rfl) qq329 :);
                                                       have qq331 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) qq330 2 :); have qq332 := (Tropic.Lin.plus _ _ _ _ _ qq331 (Tropic.Pack.spot
                                                       (Nat.pow 23 5)) qq86 :); have qq334 := (fun (qq42 : ¬Tropic.Good qq8 true true qq11) => Tropic.Lin.finish qq8 qq16 true qq11 true (Tropic.Pack.spot (Nat.pow 23 3))
                                                       (Tropic.spot_intro qq8 qq16 3 qq11 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0))
                                                       (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                       (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                       (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))))) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.plus (Tropic.Pack.times
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) 2) (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Lin.plus _ _ _ _ _ qq89 _ qq332) 0 (@Tropic.checked qq8 qq16 _ 23 rfl rfl) qq42 :);
                                                       have qq335 := (Tropic.Step.sign_zero _ qq11 (Tropic.Op.maxX qq8 D qq9) (Classical.byContradiction qq334) :); have qq336 := (fun (qq34 : Tropic.Cmp qq8 qq31 D qq11) =>
                                                       Tropic.Step.cmp_link _ _ _ _ qq34 qq41 qq335 :); have qq337 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq8 qq16 3 qq11 23 rfl rfl) qq336 :); have qq341 := (fun
                                                       (qq30 : ¬Tropic.Cmp qq8 qq31 D qq10) => have qq338 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro qq8 qq16 5 qq10 23 rfl rfl) qq30 :);
                                                       have qq339 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 3)) qq337 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) qq338 :); (Tropic.Lin.finish qq8 qq16 false D true
                                                       (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.spot_intro qq8 qq16 1 D 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Lin.plus _ _ _ _ _ qq33 _ qq339) 1
                                                       (@Tropic.checked qq8 qq16 _ 23 rfl rfl) qq41 :) :); have qq344 := (fun (qq29 : Tropic.Good qq8 true true qq10) => have qq342 := (Tropic.Step.sign_zero _ qq10
                                                       (Tropic.Op.maxY qq8 D qq9) qq29 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq341) qq41 qq342 :) :); have qq346 := (fun (qq6 : ¬Tropic.Promo qq8 true qq10 |D|) =>
                                                       have qq25 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq8 qq16 4 (|D|) 23 rfl rfl) qq6 :); have qq26 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 23 4))) qq25 2 :); have qq28 := (Tropic.Lin.plus _ _ _ _ _ qq26 (Tropic.Pack.spot (Nat.pow 23 3)) qq27 :); (Tropic.Lin.finish qq8 qq16 true qq10 true (Tropic.Pack.spot
                                                       (Nat.pow 23 5)) (@Tropic.spot_intro qq8 _ 5 qq10 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0))
                                                       (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                       (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                       (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))))) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.plus (Tropic.Pack.times
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) 2) (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Lin.plus _ _ _ _ _ qq24 _ qq28) 0
                                                       (@Tropic.checked qq8 qq16 _ 23 rfl rfl) qq344 :) :); have qq347 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq346) :); have qq348 := (Tropic.Step.cmp_link _ _ _ _
                                                       (Classical.byContradiction qq341) qq41 :); (Tropic.Step.cmp_link _ qq31 _ _ qq347 qq348 (Classical.byContradiction qq327) :)
                                                     exact Classical.byContradiction qq350)
    have e : |D| ≤ B * ε := by
      refine q G ε he.1.le ?_ ?_
      · intro σ h
        (set_option backward.isDefEq.respectTransparency false in
         let qq2 := ieval G (hrotate σ f)
         let qq3 := qq2 - ieval G f
         let qq4 := |qq3|
         have qq5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
         let qq6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq5 }
         let qq7 := Tropic.Op.sub qq6 qq4 qq3
         let qq8 := Scale.R.val (F (hrotate σ f))
         let qq9 := qq8 - Scale.R.val (F f)
         let qq10 := qq2 - qq8
         let qq11 := ieval G f - Scale.R.val (F f)
         let qq12 := Tropic.Step.zero qq6
         let qq13 := Tropic.Op.sub qq6 qq4 (Tropic.Op.neg qq6 qq3)
         let qq14 := Tropic.Step.one qq6
         let qq15 := Tropic.Step.cost qq6 (Scale.R.val z)
         let qq16 : (Tropic.Basis qq6) := { base := 29, env := Tropic.fork qq6 8 (Tropic.fork qq6 3 (Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => qq3) fun h => ieval G f) (Tropic.fork qq6 2 (fun h => qq2) fun h => qq7)) (Tropic.fork qq6 5
                                              (Tropic.fork qq6 4 (fun h => qq4) fun h => Tropic.Op.sub qq6 qq4 ε) (Tropic.fork qq6 6 (fun h => ε) (Tropic.fork qq6 7 (fun h => qq9) fun h => Scale.R.val (F f))))) (Tropic.fork qq6 12
           (Tropic.fork qq6 10 (Tropic.fork qq6 9 (fun h => qq8) fun h => qq10) (Tropic.fork qq6 11 (fun h => qq11) fun h => Tropic.Op.neg qq6 qq3)) (Tropic.fork qq6 14 (Tropic.fork qq6 13 (fun h => qq12) fun h => qq13) (Tropic.fork qq6 15
           (fun h => qq14) (Tropic.fork qq6 16 (fun h => qq15) fun h => Scale.R.val z)))) }
         have qq17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq6 qq16 3 qq7 29 rfl rfl) _ _ (Tropic.spot_intro qq6 qq16 0 qq3 29 rfl rfl) _ _ (Tropic.spot_intro qq6 qq16 4 qq4 29 rfl rfl) (Tropic.Op.subRow qq6 qq4 qq3)
         have qq18 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd qq6 qq16 _ _ (@Tropic.spot_intro qq6 qq16 5 _ 29 rfl rfl) ε _ (@Tropic.spot_intro qq6 qq16 6 ε 29 rfl rfl) qq4 _ (Tropic.spot_intro qq6 qq16 4 qq4 29 rfl rfl)
           (@Tropic.Op.subRow qq6 qq4 ε))
         have qq19 := Tropic.spot_intro qq6 qq16 1 (ieval G f) 29 rfl rfl
         have qq20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq6 qq16 0 qq3 29 rfl rfl) _ _ qq19 _ _ (Tropic.spot_intro qq6 qq16 2 qq2 29 rfl rfl) (Tropic.Op.subRow qq6 qq2 (ieval G f))
         have qq21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq20) _ (Tropic.Lin.rzPlus _ _ _ qq17 _ qq18)
         have qq22 := Tropic.spot_intro qq6 qq16 8 (Scale.R.val (F f)) 29 rfl rfl
         have qq23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq6 qq16 7 qq9 29 rfl rfl) _ _ qq22 _ _ (Tropic.spot_intro qq6 qq16 9 qq8 29 rfl rfl) (Tropic.Op.subRow qq6 qq8 (Scale.R.val (F f)))
         have qq24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq6 qq16 10 qq10 29 rfl rfl) _ _ (Tropic.spot_intro qq6 qq16 9 qq8 29 rfl rfl) _ _ (Tropic.spot_intro qq6 qq16 2 qq2 29 rfl rfl) (Tropic.Op.subRow qq6 qq2 qq8)
         have qq25 := Tropic.Lin.rzPlus _ _ _ qq24 _ (@Tropic.Lin.rzNeg qq6 qq16 _ (@Tropic.Lin.radd qq6 qq16 qq11 _ (@Tropic.spot_intro qq6 qq16 11 qq11 29 rfl rfl) _ _ qq22 _ _ qq19 (@Tropic.Op.subRow qq6 _ _)))
         have qq26 := Tropic.Lin.rzPlus _ _ _ qq21 _ (Tropic.Lin.rzPlus _ _ _ qq23 _ qq25)
         have qq28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq6 qq16 _ (@Tropic.Lin.radd qq6 qq16 _ _ (@Tropic.spot_intro qq6 qq16 12 _ 29 rfl rfl) qq3 _ (Tropic.spot_intro qq6 qq16 0 qq3 29 rfl rfl) qq12 _
           (@Tropic.spot_intro qq6 qq16 13 qq12 29 rfl rfl) (@Tropic.Op.negRow qq6 qq3))) _ (@Tropic.Lin.radd qq6 qq16 qq13 _ (@Tropic.spot_intro qq6 qq16 14 qq13 29 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq16 12 _ 29 rfl rfl) qq4 _
           (Tropic.spot_intro qq6 qq16 4 qq4 29 rfl rfl) (@Tropic.Op.subRow qq6 qq4 _))
         have qq29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus qq6 qq16 _ qq18 _ (@Tropic.Lin.rzNeg qq6 qq16 _ qq23)) _ (@Tropic.Lin.rzPlus qq6 qq16 _ (@Tropic.Lin.rzNeg qq6 qq16 _ qq24) _ (@Tropic.Lin.radd qq6 qq16 qq11 _
           (@Tropic.spot_intro qq6 qq16 11 qq11 29 rfl rfl) _ _ qq22 _ _ qq19 (@Tropic.Op.subRow qq6 _ _)))
         have qq30 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq20 _ qq28) _ qq29
         have qq31 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) qq12)
         have qq32 := Tropic.Lin.ofGood _ _ _ ε _ _ _ (Tropic.spot_intro qq6 qq16 13 qq12 29 rfl rfl) qq31
         have qq44 := fun (qq42 : Tropic.Cmp qq6 (Scale.R.val z) qq14 qq9) => Iff.mp (@Iff.refl _) (hp σ f) (@Iff.mpr _ _ (@RTrop.grow g z _ _) qq42)
         have qq47 := fun (qq45 : Tropic.Good qq6 false false ε) => @Iff.mp (0 < ε) (¬Tropic.Good qq6 true true ε) (Tropic.Op.ltNot qq6 qq12 ε) (And.left he) (Tropic.Step.of_zero qq6 ε true qq45)
         let qq48 := Tropic.Step.two qq6
         have qq50 := @Iff.mp _ (¬Tropic.Cmp qq6 (Scale.v g) qq14 qq11) (@Iff.refl _) (hG _ u)
         have qq51 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq16 15 qq14 29 rfl rfl) _ _ (Tropic.spot_intro qq6 qq16 6 ε 29 rfl rfl) (And.right he) (Tropic.Step.cmp_z _ _ _ _ qq50) (Tropic.Mag.rootMark qq6 (Scale.R.val z))
         have qq54 := fun (qq41 : Tropic.Promo qq6 false ε qq9) => have qq49 := (Tropic.Step.cmp_link _ qq48 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq41) qq47 :); have qq52 := (Tropic.Mag.weak _ _ _ qq48 _ _
           (Tropic.spot_intro qq6 qq16 6 ε 29 rfl rfl) _ _ (Tropic.spot_intro qq6 qq16 7 qq9 29 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq41) qq47 (Tropic.Mag.twoMark qq6 (Scale.R.val z)) :); have qq53 := (Tropic.Mag.forceOut _ _ _ _ _ _
           (Tropic.spot_intro qq6 qq16 7 qq9 29 rfl rfl) _ _ (Tropic.spot_intro qq6 qq16 15 qq14 29 rfl rfl) qq44 qq49 _ (Tropic.Mag.plus _ _ _ _ qq51 _ qq52) (@Tropic.checked qq6 qq16 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ qq53 :)
         have qq55 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq6 qq16 7 qq9 29 rfl rfl) qq54
         have qq58 := @Iff.mp _ (¬Tropic.Cmp qq6 (Scale.v g) qq14 qq10) (@Iff.refl _) (hG _ h)
         have qq60 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq6 qq16 15 qq14 29 rfl rfl)
         have qq61 := Tropic.Mag.ofUnit _ _ (Scale.v g) _ (Tropic.Mag.negUnit _ _ _ qq60)
         have qq62 := Tropic.spot_intro qq6 qq16 17 (Scale.R.val z) 29 rfl rfl
         have qq66 := fun (qq64 : Tropic.Good qq6 false false qq15) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq64)
         have qq80 := fun (qq57 : Tropic.Promo qq6 false ε qq10) => have qq59 := (Tropic.Step.cmp_link _ qq48 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq57) qq47 :); have qq70 := (Tropic.Mag.weak _ _ _ qq48 _ _
           (Tropic.spot_intro qq6 qq16 6 ε 29 rfl rfl) _ _ (Tropic.spot_intro qq6 qq16 10 qq10 29 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq57) qq47 (Tropic.Mag.twoMark qq6 (Scale.v g)) :); have qq72 := (fun
           (qq63 : Tropic.Cmp qq6 qq48 qq15 qq14) => have qq67 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq16 16 qq15 29 rfl rfl) _ _ (Tropic.spot_intro qq6 qq16 15 qq14 29 rfl rfl) qq63 qq66 (Tropic.Mag.twoMark qq6
           (Scale.v g)) :); have qq68 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq6 qq16 16 qq15 29 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq61 _ qq67) (@Tropic.checked qq6 qq16 _ 29 rfl rfl) :);
           have qq69 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq16 15 qq14 29 rfl rfl) _ _ (Tropic.spot_intro qq6 qq16 6 ε 29 rfl rfl) (And.right he) (Tropic.Step.cmp_z _ _ _ _ qq50) qq68 :);
           have qq71 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq16 10 qq10 29 rfl rfl) _ _ (Tropic.spot_intro qq6 qq16 15 qq14 29 rfl rfl) qq58 qq59 _ (Tropic.Mag.plus _ _ _ _ qq69 _ qq70)
           (@Tropic.checked qq6 qq16 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ qq71 :) :); have qq73 := (Tropic.Mag.weak _ _ _ qq48 _ _ (Tropic.spot_intro qq6 qq16 16 qq15 29 rfl rfl) _ _ qq62 (Tropic.Step.cost_ub _ _ qq72) qq66
           (Tropic.Mag.twoMark qq6 (Scale.v g)) :); have qq74 := (Tropic.Step.cmp_link _ qq48 _ _ (Tropic.Step.cost_ub _ _ qq72) qq66 :); have qq75 := (Tropic.Mag.weak _ _ _ _ _ _ qq62 _ _ (Tropic.spot_intro qq6 qq16 15 qq14 29 rfl rfl)
           (@Scale.R.mod g z) qq74 (Tropic.Mag.rootMark qq6 (Scale.v g)) :); have qq76 := (Tropic.Mag.plus _ _ _ _ qq61 _ (Tropic.Mag.plus _ _ _ _ qq73 _ qq75) :); have qq77 := (Tropic.Mag.forceMark _ _ _ _ _
           (Tropic.spot_intro qq6 qq16 16 qq15 29 rfl rfl) _ qq76 (@Tropic.checked qq6 qq16 _ 29 rfl rfl) :); have qq78 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq16 15 qq14 29 rfl rfl) _ _
           (Tropic.spot_intro qq6 qq16 6 ε 29 rfl rfl) (And.right he) (Tropic.Step.cmp_z _ _ _ _ qq50) qq77 :); have qq79 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq16 10 qq10 29 rfl rfl) _ _
           (Tropic.spot_intro qq6 qq16 15 qq14 29 rfl rfl) qq58 qq59 _ (Tropic.Mag.plus _ _ _ _ qq78 _ qq70) (@Tropic.checked qq6 qq16 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ qq79 :)
         have qq81 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq6 qq16 10 qq10 29 rfl rfl) qq80
         have qq96 := fun (qq82 : Tropic.Promo qq6 true ε qq11) => have qq83 := (Tropic.Step.cmp_link _ qq48 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq82) qq47 :); have qq86 := (Tropic.Mag.weak _ _ _ qq48 _ _
           (Tropic.spot_intro qq6 qq16 6 ε 29 rfl rfl) _ _ (Tropic.spot_intro qq6 qq16 11 qq11 29 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq82) qq47 (Tropic.Mag.twoMark qq6 (Scale.v g)) :); have qq88 := (fun
           (qq84 : Tropic.Cmp qq6 qq48 qq15 qq14) => have qq85 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq16 15 qq14 29 rfl rfl) _ _ (Tropic.spot_intro qq6 qq16 6 ε 29 rfl rfl) (And.right he) (Tropic.Step.cmp_z _ _ _ _ qq50)
           (@Tropic.Mag.forceMark qq6 qq16 _ _ _ (Tropic.spot_intro qq6 qq16 16 qq15 29 rfl rfl) _ (@Tropic.Mag.plus qq6 qq16 _ _ qq61 _ (@Tropic.Mag.weak qq6 qq16 _ qq48 qq15 _ (Tropic.spot_intro qq6 qq16 16 qq15 29 rfl rfl) qq14 _
           (Tropic.spot_intro qq6 qq16 15 qq14 29 rfl rfl) qq84 qq66 (Tropic.Mag.twoMark qq6 (Scale.v g)))) (@Tropic.checked qq6 qq16 _ 29 rfl rfl)) :); have qq87 := (Tropic.Mag.forceOut _ _ _ _ _ _
           (Tropic.spot_intro qq6 qq16 11 qq11 29 rfl rfl) _ _ (Tropic.spot_intro qq6 qq16 15 qq14 29 rfl rfl) qq50 qq83 _ (Tropic.Mag.plus _ _ _ _ qq85 _ qq86) (@Tropic.checked qq6 qq16 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ qq87 :) :);
           have qq89 := (Tropic.Mag.weak _ _ _ qq48 _ _ (Tropic.spot_intro qq6 qq16 16 qq15 29 rfl rfl) _ _ qq62 (Tropic.Step.cost_ub _ _ qq88) qq66 (Tropic.Mag.twoMark qq6 (Scale.v g)) :); have qq90 := (Tropic.Step.cmp_link _ qq48 _ _
           (Tropic.Step.cost_ub _ _ qq88) qq66 :); have qq91 := (Tropic.Mag.weak _ _ _ _ _ _ qq62 _ _ (Tropic.spot_intro qq6 qq16 15 qq14 29 rfl rfl) (@Scale.R.mod g z) qq90 (Tropic.Mag.rootMark qq6 (Scale.v g)) :);
           have qq92 := (Tropic.Mag.plus _ _ _ _ qq61 _ (Tropic.Mag.plus _ _ _ _ qq89 _ qq91) :); have qq93 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq6 qq16 16 qq15 29 rfl rfl) _ qq92
           (@Tropic.checked qq6 qq16 _ 29 rfl rfl) :); have qq94 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq16 15 qq14 29 rfl rfl) _ _ (Tropic.spot_intro qq6 qq16 6 ε 29 rfl rfl) (And.right he)
           (Tropic.Step.cmp_z _ _ _ _ qq50) qq93 :); have qq95 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq16 11 qq11 29 rfl rfl) _ _ (Tropic.spot_intro qq6 qq16 15 qq14 29 rfl rfl) qq50 qq83 _
           (Tropic.Mag.plus _ _ _ _ qq94 _ qq86) (@Tropic.checked qq6 qq16 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ qq95 :)
         have qq97 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq6 qq16 11 qq11 29 rfl rfl) qq96
         have qq98 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 10)) qq81 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11))) qq97
         have qq100 := @Iff.mp (0 < ε) (¬Tropic.Good qq6 true true ε) (Tropic.Op.ltNot qq6 qq12 ε) (And.left he)
         have qq110 := fun (qq107 : Tropic.Promo qq6 true ε qq9) => have qq108 := (Tropic.Step.cmp_link _ qq48 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq107) qq47 :); have qq109 := (Tropic.Mag.forceOut _ _ _ _ _ _
           (Tropic.spot_intro qq6 qq16 7 qq9 29 rfl rfl) _ _ (Tropic.spot_intro qq6 qq16 15 qq14 29 rfl rfl) qq44 qq108 _ (@Tropic.Mag.plus qq6 qq16 _ _ qq51 _ (@Tropic.Mag.weak qq6 qq16 _ qq48 ε _
           (Tropic.spot_intro qq6 qq16 6 ε 29 rfl rfl) qq9 _ (Tropic.spot_intro qq6 qq16 7 qq9 29 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq107) qq47 (Tropic.Mag.twoMark qq6 (Scale.R.val z)))) (@Tropic.checked qq6 qq16 _ 29 rfl rfl) :);
           (Tropic.Mag.finish _ _ qq109 :)
         have qq111 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq6 qq16 7 qq9 29 rfl rfl) qq110
         have qq126 := fun (qq112 : Tropic.Promo qq6 true ε qq10) => have qq113 := (Tropic.Step.cmp_link _ qq48 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq112) qq47 :); have qq116 := (Tropic.Mag.weak _ _ _ qq48 _ _
           (Tropic.spot_intro qq6 qq16 6 ε 29 rfl rfl) _ _ (Tropic.spot_intro qq6 qq16 10 qq10 29 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq112) qq47 (Tropic.Mag.twoMark qq6 (Scale.v g)) :); have qq118 := (fun
           (qq114 : Tropic.Cmp qq6 qq48 qq15 qq14) => have qq115 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq16 15 qq14 29 rfl rfl) _ _ (Tropic.spot_intro qq6 qq16 6 ε 29 rfl rfl) (And.right he) (Tropic.Step.cmp_z _ _ _ _ qq50)
           (@Tropic.Mag.forceMark qq6 qq16 _ _ _ (Tropic.spot_intro qq6 qq16 16 qq15 29 rfl rfl) _ (@Tropic.Mag.plus qq6 qq16 _ _ qq61 _ (@Tropic.Mag.weak qq6 qq16 _ qq48 qq15 _ (Tropic.spot_intro qq6 qq16 16 qq15 29 rfl rfl) qq14 _
           (Tropic.spot_intro qq6 qq16 15 qq14 29 rfl rfl) qq114 qq66 (Tropic.Mag.twoMark qq6 (Scale.v g)))) (@Tropic.checked qq6 qq16 _ 29 rfl rfl)) :); have qq117 := (Tropic.Mag.forceOut _ _ _ _ _ _
           (Tropic.spot_intro qq6 qq16 10 qq10 29 rfl rfl) _ _ (Tropic.spot_intro qq6 qq16 15 qq14 29 rfl rfl) qq58 qq113 _ (Tropic.Mag.plus _ _ _ _ qq115 _ qq116) (@Tropic.checked qq6 qq16 _ 29 rfl rfl) :);
           (Tropic.Mag.finish _ _ qq117 :) :); have qq119 := (Tropic.Mag.weak _ _ _ qq48 _ _ (Tropic.spot_intro qq6 qq16 16 qq15 29 rfl rfl) _ _ qq62 (Tropic.Step.cost_ub _ _ qq118) qq66 (Tropic.Mag.twoMark qq6 (Scale.v g)) :);
           have qq120 := (Tropic.Step.cmp_link _ qq48 _ _ (Tropic.Step.cost_ub _ _ qq118) qq66 :); have qq121 := (Tropic.Mag.weak _ _ _ _ _ _ qq62 _ _ (Tropic.spot_intro qq6 qq16 15 qq14 29 rfl rfl) (@Scale.R.mod g z) qq120
           (Tropic.Mag.rootMark qq6 (Scale.v g)) :); have qq122 := (Tropic.Mag.plus _ _ _ _ qq61 _ (Tropic.Mag.plus _ _ _ _ qq119 _ qq121) :); have qq123 := (Tropic.Mag.forceMark _ _ _ _ _
           (Tropic.spot_intro qq6 qq16 16 qq15 29 rfl rfl) _ qq122 (@Tropic.checked qq6 qq16 _ 29 rfl rfl) :); have qq124 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq16 15 qq14 29 rfl rfl) _ _
           (Tropic.spot_intro qq6 qq16 6 ε 29 rfl rfl) (And.right he) (Tropic.Step.cmp_z _ _ _ _ qq50) qq123 :); have qq125 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq16 10 qq10 29 rfl rfl) _ _
           (Tropic.spot_intro qq6 qq16 15 qq14 29 rfl rfl) qq58 qq113 _ (Tropic.Mag.plus _ _ _ _ qq124 _ qq116) (@Tropic.checked qq6 qq16 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ qq125 :)
         have qq127 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq6 qq16 10 qq10 29 rfl rfl) qq126
         have qq142 := fun (qq128 : Tropic.Promo qq6 false ε qq11) => have qq129 := (Tropic.Step.cmp_link _ qq48 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq128) qq47 :); have qq132 := (Tropic.Mag.weak _ _ _ qq48 _ _
           (Tropic.spot_intro qq6 qq16 6 ε 29 rfl rfl) _ _ (Tropic.spot_intro qq6 qq16 11 qq11 29 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq128) qq47 (Tropic.Mag.twoMark qq6 (Scale.v g)) :); have qq134 := (fun
           (qq130 : Tropic.Cmp qq6 qq48 qq15 qq14) => have qq131 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq16 15 qq14 29 rfl rfl) _ _ (Tropic.spot_intro qq6 qq16 6 ε 29 rfl rfl) (And.right he) (Tropic.Step.cmp_z _ _ _ _ qq50)
           (@Tropic.Mag.forceMark qq6 qq16 _ _ _ (Tropic.spot_intro qq6 qq16 16 qq15 29 rfl rfl) _ (@Tropic.Mag.plus qq6 qq16 _ _ qq61 _ (@Tropic.Mag.weak qq6 qq16 _ qq48 qq15 _ (Tropic.spot_intro qq6 qq16 16 qq15 29 rfl rfl) qq14 _
           (Tropic.spot_intro qq6 qq16 15 qq14 29 rfl rfl) qq130 qq66 (Tropic.Mag.twoMark qq6 (Scale.v g)))) (@Tropic.checked qq6 qq16 _ 29 rfl rfl)) :); have qq133 := (Tropic.Mag.forceOut _ _ _ _ _ _
           (Tropic.spot_intro qq6 qq16 11 qq11 29 rfl rfl) _ _ (Tropic.spot_intro qq6 qq16 15 qq14 29 rfl rfl) qq50 qq129 _ (Tropic.Mag.plus _ _ _ _ qq131 _ qq132) (@Tropic.checked qq6 qq16 _ 29 rfl rfl) :);
           (Tropic.Mag.finish _ _ qq133 :) :); have qq135 := (Tropic.Mag.weak _ _ _ qq48 _ _ (Tropic.spot_intro qq6 qq16 16 qq15 29 rfl rfl) _ _ qq62 (Tropic.Step.cost_ub _ _ qq134) qq66 (Tropic.Mag.twoMark qq6 (Scale.v g)) :);
           have qq136 := (Tropic.Step.cmp_link _ qq48 _ _ (Tropic.Step.cost_ub _ _ qq134) qq66 :); have qq137 := (Tropic.Mag.weak _ _ _ _ _ _ qq62 _ _ (Tropic.spot_intro qq6 qq16 15 qq14 29 rfl rfl) (@Scale.R.mod g z) qq136
           (Tropic.Mag.rootMark qq6 (Scale.v g)) :); have qq138 := (Tropic.Mag.plus _ _ _ _ qq61 _ (Tropic.Mag.plus _ _ _ _ qq135 _ qq137) :); have qq139 := (Tropic.Mag.forceMark _ _ _ _ _
           (Tropic.spot_intro qq6 qq16 16 qq15 29 rfl rfl) _ qq138 (@Tropic.checked qq6 qq16 _ 29 rfl rfl) :); have qq140 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq16 15 qq14 29 rfl rfl) _ _
           (Tropic.spot_intro qq6 qq16 6 ε 29 rfl rfl) (And.right he) (Tropic.Step.cmp_z _ _ _ _ qq50) qq139 :); have qq141 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq16 11 qq11 29 rfl rfl) _ _
           (Tropic.spot_intro qq6 qq16 15 qq14 29 rfl rfl) qq50 qq129 _ (Tropic.Mag.plus _ _ _ _ qq140 _ qq132) (@Tropic.checked qq6 qq16 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ qq141 :)
         have qq143 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq6 qq16 11 qq11 29 rfl rfl) qq142
         have qq144 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10))) qq127 (Tropic.Pack.spot (Nat.pow 29 11)) qq143
         have qq145 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))) qq111 _ qq144
         have qq146 := Tropic.checked qq6 qq16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0))
           (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 0)))
           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 29 4))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9)))) (Tropic.Pack.plus
           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
           (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) (Tropic.Pack.spot
           (Nat.pow 29 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Pack.spot (Nat.pow 29 11))))) (Tropic.Pack.swap
           (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))) 1))) 29 rfl rfl
         have qq148 := fun (qq1 : ¬qq4 ≤ ε) => have qq39 := (fun (qq37 : ¬Tropic.Good qq6 true false (Tropic.Op.sub qq6 qq4 ε)) => qq1 (@Iff.mpr _ _ (@Tropic.Op.leSub qq6 qq4 ε) (@Tropic.Step.sign_cover qq6 _ qq37)) :);
           have qq40 := (Tropic.Lin.ofGood _ _ _ ε _ _ _ (@Tropic.spot_intro qq6 qq16 5 _ 29 rfl rfl) (Classical.byContradiction qq39) :); have qq56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 5)) qq40 (Tropic.Pack.spot
           (Nat.pow 29 7)) qq55 :); have qq102 := (fun (qq27 : ¬Tropic.Good qq6 false false qq7) => have qq33 := (Tropic.Step.of_zero _ qq13 true (@Tropic.Op.maxComp qq6 qq3 _ qq27) :);
           have qq34 := (Tropic.Lin.ofGood qq6 qq16 true ε true qq13 (Tropic.Pack.spot (Nat.pow 29 14)) (Tropic.spot_intro qq6 qq16 14 qq13 29 rfl rfl) qq33 :); have qq35 := (Tropic.Lin.plus qq6 qq16 true ε (Tropic.Pack.swap
           (Tropic.Pack.spot (Nat.pow 29 13))) qq32 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 14))) qq34 :); have qq36 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true ε _ qq30) _ qq35 :);
           have qq99 := (Tropic.Lin.plus _ _ _ _ _ qq36 _ (Tropic.Lin.plus _ _ _ _ _ qq56 _ qq98) :); (Tropic.Lin.finish qq6 qq16 true ε true (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.spot_intro qq6 qq16 6 ε 29 rfl rfl) (Tropic.Pack.plus
           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))
           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))))) (Tropic.Pack.plus
           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 14)) (Tropic.Pack.spot (Nat.pow 29 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7))
           (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.spot
           (Nat.pow 29 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 29 1))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5))
           (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11)))))) qq99 0 (@Tropic.checked qq6 qq16 _ 29 rfl rfl) qq100 :) :);
           have qq103 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction qq102) :); have qq104 := (Tropic.Lin.ofGood _ _ _ ε _ _ _ (Tropic.spot_intro qq6 qq16 3 qq7 29 rfl rfl) qq103 :); have qq105 := (Tropic.Lin.plus _ _ _ _
           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) qq104 (Tropic.Pack.spot (Nat.pow 29 5)) qq40 :); have qq106 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true ε _ qq26) _ qq105 :);
           (Tropic.Lin.finish qq6 qq16 true ε true (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.spot_intro qq6 qq16 6 ε 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
              (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot
              (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap
              (Tropic.Pack.spot (Nat.pow 29 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))
              (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))))))) (Tropic.Pack.plus (Tropic.Pack.swap
              (Tropic.Pack.spot (Nat.pow 29 3))) (Tropic.Pack.spot (Nat.pow 29 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10)))
              (Tropic.Pack.spot (Nat.pow 29 11))))) (Tropic.Lin.plus _ _ _ _ _ qq106 _ qq145) 0 qq146 qq100 :)
         exact Classical.byContradiction qq148)
      · intro p x y hx hy ha hb
        (set_option backward.isDefEq.respectTransparency false in
         let qq2 := ieval G (hsplice p x y)
         let qq3 := ieval G (hsplice p y x)
         let qq4 := qq2 + qq3
         let qq5 := qq4 - (ieval G x + ieval G y)
         let qq6 := |qq5|
         have qq7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
         let qq8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq7 }
         let qq9 := Tropic.Step.one qq8
         let qq10 := qq3 - Scale.R.val (F (hsplice p y x))
         have qq11 := @Iff.mp _ (¬Tropic.Cmp qq8 (Scale.v g) qq9 qq10) (@Iff.refl _) (hG _ hb)
         let qq13 := Tropic.Op.neg qq8 qq5
         let qq14 := Tropic.Step.zero qq8
         let qq15 := Scale.R.val (F (hsplice p x y) + F (hsplice p y x)) - Scale.R.val (F x + F y)
         let qq16 := ieval G x - Scale.R.val (F x)
         let qq17 := ieval G y - Scale.R.val (F y)
         let qq18 := qq2 - Scale.R.val (F (hsplice p x y))
         let qq19 := Tropic.Step.cost qq8 (Scale.R.val z)
         let qq20 : (Tropic.Basis qq8) := { base := 49, env := Tropic.fork qq8 13 (Tropic.fork qq8 6 (Tropic.fork qq8 2 (Tropic.fork qq8 0 (fun h => qq2) (Tropic.fork qq8 1 (fun h => qq3) fun h => qq4)) (Tropic.fork qq8 4 (Tropic.fork qq8 3
                                              (fun h => ieval G x) fun h => ieval G y) (Tropic.fork qq8 5 (fun h => ieval G x + ieval G y) fun h => qq5))) (Tropic.fork qq8 9 (Tropic.fork qq8 7 (fun h => qq13) (Tropic.fork qq8 8 (fun h =>
                                              qq14) fun h => Tropic.Op.sub qq8 qq6 qq13)) (Tropic.fork qq8 11 (Tropic.fork qq8 10 (fun h => qq6) fun h => Tropic.Op.sub qq8 qq6 ε) (Tropic.fork qq8 12 (fun h => ε) fun h => Scale.R.val (F
                                              (hsplice p x y)))))) (Tropic.fork qq8 20 (Tropic.fork qq8 16 (Tropic.fork qq8 14 (fun h => Scale.R.val (F (hsplice p y x))) (Tropic.fork qq8 15 (fun h => Scale.R.val (F
           (hsplice p x y)) + Scale.R.val (F (hsplice p y x))) fun h => Scale.R.val (F x))) (Tropic.fork qq8 18 (Tropic.fork qq8 17 (fun h => Scale.R.val (F y)) fun h => Scale.R.val (F x) + Scale.R.val (F y)) (Tropic.fork qq8 19 (fun h =>
           qq15) fun h => qq16))) (Tropic.fork qq8 23 (Tropic.fork qq8 21 (fun h => qq17) (Tropic.fork qq8 22 (fun h => qq18) fun h => qq10)) (Tropic.fork qq8 25 (Tropic.fork qq8 24 (fun h => Tropic.Op.sub qq8 qq6 qq5) fun h => qq9)
           (Tropic.fork qq8 26 (fun h => qq19) fun h => Scale.R.val z)))) }
         have qq21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq8 qq20 0 qq2 49 rfl rfl) _ _ (Tropic.spot_intro qq8 qq20 1 qq3 49 rfl rfl) _ _ (Tropic.spot_intro qq8 qq20 2 qq4 49 rfl rfl) (@Eq.refl (Hy ℝ) qq4)
         have qq22 := Tropic.spot_intro qq8 qq20 3 (ieval G x) 49 rfl rfl
         have qq23 := Tropic.spot_intro qq8 qq20 4 (ieval G y) 49 rfl rfl
         have qq24 := Tropic.spot_intro qq8 qq20 5 (ieval G x + ieval G y) 49 rfl rfl
         have qq25 := Tropic.Lin.radd _ _ _ _ qq22 _ _ qq23 _ _ qq24 rfl
         have qq26 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq8 qq20 6 qq5 49 rfl rfl) _ _ qq24 _ _ (Tropic.spot_intro qq8 qq20 2 qq4 49 rfl rfl) (Tropic.Op.subRow qq8 qq4 (ieval G x + ieval G y))
         have qq27 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq21) _ (Tropic.Lin.rzPlus _ _ _ qq25 _ qq26)
         have qq28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq8 qq20 _ _ (@Tropic.spot_intro qq8 qq20 9 _ 49 rfl rfl) qq13 _ (@Tropic.spot_intro qq8 qq20 7 qq13 49 rfl rfl) qq6 _ (@Tropic.spot_intro qq8 qq20 10 qq6 49 rfl rfl)
           (@Tropic.Op.subRow qq8 qq6 qq13)) _ (@Tropic.Lin.rzNeg qq8 qq20 _ (@Tropic.Lin.radd qq8 qq20 _ _ (@Tropic.spot_intro qq8 qq20 11 _ 49 rfl rfl) ε _ (@Tropic.spot_intro qq8 qq20 12 ε 49 rfl rfl) qq6 _
           (@Tropic.spot_intro qq8 qq20 10 qq6 49 rfl rfl) (@Tropic.Op.subRow qq8 qq6 ε)))
         have qq29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq8 qq20 _ (@Tropic.Lin.radd qq8 qq20 qq13 _ (@Tropic.spot_intro qq8 qq20 7 qq13 49 rfl rfl) qq5 _ (Tropic.spot_intro qq8 qq20 6 qq5 49 rfl rfl) qq14 _
           (@Tropic.spot_intro qq8 qq20 8 qq14 49 rfl rfl) (@Tropic.Op.negRow qq8 qq5))) _ qq28
         have qq30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq8 qq20 _ (@Tropic.Lin.radd qq8 qq20 _ _ (@Tropic.spot_intro qq8 qq20 16 _ 49 rfl rfl) _ _ (@Tropic.spot_intro qq8 qq20 17 _ 49 rfl rfl) _ _
           (@Tropic.spot_intro qq8 qq20 18 _ 49 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg qq8 qq20 _ (@Tropic.Lin.radd qq8 qq20 qq15 _ (@Tropic.spot_intro qq8 qq20 19 qq15 49 rfl rfl) _ _ (@Tropic.spot_intro qq8 qq20 18 _ 49 rfl rfl) _ _
           (@Tropic.spot_intro qq8 qq20 15 _ 49 rfl rfl) (@Tropic.Op.subRow qq8 _ _)))
         have qq31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq8 qq20 _ _ (@Tropic.spot_intro qq8 qq20 13 _ 49 rfl rfl) _ _ (@Tropic.spot_intro qq8 qq20 14 _ 49 rfl rfl) _ _ (@Tropic.spot_intro qq8 qq20 15 _ 49 rfl rfl) rfl) _ qq30
         have qq32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq8 qq20 _ (@Tropic.Lin.radd qq8 qq20 qq18 _ (@Tropic.spot_intro qq8 qq20 22 qq18 49 rfl rfl) _ _ (@Tropic.spot_intro qq8 qq20 13 _ 49 rfl rfl) qq2 _
           (Tropic.spot_intro qq8 qq20 0 qq2 49 rfl rfl) (@Tropic.Op.subRow qq8 qq2 _))) _ (@Tropic.Lin.rzNeg qq8 qq20 _ (@Tropic.Lin.radd qq8 qq20 qq10 _ (@Tropic.spot_intro qq8 qq20 23 qq10 49 rfl rfl) _ _
           (@Tropic.spot_intro qq8 qq20 14 _ 49 rfl rfl) qq3 _ (Tropic.spot_intro qq8 qq20 1 qq3 49 rfl rfl) (@Tropic.Op.subRow qq8 qq3 _)))
         have qq33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus qq8 qq20 _ (@Tropic.Lin.radd qq8 qq20 qq16 _ (@Tropic.spot_intro qq8 qq20 20 qq16 49 rfl rfl) _ _ (@Tropic.spot_intro qq8 qq20 16 _ 49 rfl rfl) _ _ qq22
           (@Tropic.Op.subRow qq8 _ _)) _ (@Tropic.Lin.radd qq8 qq20 qq17 _ (@Tropic.spot_intro qq8 qq20 21 qq17 49 rfl rfl) _ _ (@Tropic.spot_intro qq8 qq20 17 _ 49 rfl rfl) _ _ qq23 (@Tropic.Op.subRow qq8 _ _))) _ qq32
         have qq34 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq27 _ qq29) _ (Tropic.Lin.rzPlus _ _ _ qq31 _ qq33)
         have qq35 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) qq14)
         have qq36 := Tropic.Lin.ofGood _ _ _ ε _ _ _ (Tropic.spot_intro qq8 qq20 8 qq14 49 rfl rfl) qq35
         have qq37 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true ε _ qq34) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 8))) qq36
         let qq39 := Tropic.Step.two qq8
         have qq40 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq8 qq20 _ (@Tropic.Lin.radd qq8 qq20 _ _ (@Tropic.spot_intro qq8 qq20 11 _ 49 rfl rfl) ε _ (Tropic.spot_intro qq8 qq20 12 ε 49 rfl rfl) qq6 _
           (@Tropic.spot_intro qq8 qq20 10 qq6 49 rfl rfl) (@Tropic.Op.subRow qq8 qq6 ε))) _ (@Tropic.Lin.rzNeg qq8 qq20 _ (@Tropic.Lin.radd qq8 qq20 _ _ (@Tropic.spot_intro qq8 qq20 13 _ 49 rfl rfl) _ _
           (@Tropic.spot_intro qq8 qq20 14 _ 49 rfl rfl) _ _ (@Tropic.spot_intro qq8 qq20 15 _ 49 rfl rfl) rfl))
         have qq41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq8 qq20 _ _ (@Tropic.spot_intro qq8 qq20 24 _ 49 rfl rfl) qq5 _ (Tropic.spot_intro qq8 qq20 6 qq5 49 rfl rfl) qq6 _ (@Tropic.spot_intro qq8 qq20 10 qq6 49 rfl rfl)
           (@Tropic.Op.subRow qq8 qq6 qq5)) _ qq40
         have qq42 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus qq8 qq20 _ qq21 _ (@Tropic.Lin.rzPlus qq8 qq20 _ (@Tropic.Lin.rzNeg qq8 qq20 _ qq25) _ (@Tropic.Lin.rzNeg qq8 qq20 _ qq26))) _ qq41
         have qq43 := Tropic.spot_intro qq8 qq20 16 (Scale.R.val (F x)) 49 rfl rfl
         have qq44 := Tropic.spot_intro qq8 qq20 17 (Scale.R.val (F y)) 49 rfl rfl
         have qq45 := Tropic.spot_intro qq8 qq20 18 (Scale.R.val (F x) + Scale.R.val (F y)) 49 rfl rfl
         have qq46 := Tropic.Lin.radd _ _ _ _ qq43 _ _ qq44 _ _ qq45 rfl
         have qq47 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq8 qq20 qq15 _ (@Tropic.spot_intro qq8 qq20 19 qq15 49 rfl rfl) _ _ qq45 _ _ (@Tropic.spot_intro qq8 qq20 15 _ 49 rfl rfl) (@Tropic.Op.subRow qq8 _ _)) _
           (@Tropic.Lin.rzNeg qq8 qq20 _ (@Tropic.Lin.radd qq8 qq20 qq16 _ (@Tropic.spot_intro qq8 qq20 20 qq16 49 rfl rfl) _ _ qq43 _ _ qq22 (@Tropic.Op.subRow qq8 _ _)))
         have qq48 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq8 qq20 _ (@Tropic.Lin.radd qq8 qq20 qq17 _ (@Tropic.spot_intro qq8 qq20 21 qq17 49 rfl rfl) _ _ qq44 _ _ qq23 (@Tropic.Op.subRow qq8 _ _))) _ (@Tropic.Lin.rzPlus qq8 qq20 _
           (@Tropic.Lin.radd qq8 qq20 qq18 _ (@Tropic.spot_intro qq8 qq20 22 qq18 49 rfl rfl) _ _ (@Tropic.spot_intro qq8 qq20 13 _ 49 rfl rfl) qq2 _ (Tropic.spot_intro qq8 qq20 0 qq2 49 rfl rfl) (@Tropic.Op.subRow qq8 qq2 _)) _
           (@Tropic.Lin.radd qq8 qq20 qq10 _ (@Tropic.spot_intro qq8 qq20 23 qq10 49 rfl rfl) _ _ (@Tropic.spot_intro qq8 qq20 14 _ 49 rfl rfl) qq3 _ (Tropic.spot_intro qq8 qq20 1 qq3 49 rfl rfl) (@Tropic.Op.subRow qq8 qq3 _)))
         have qq49 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq46 _ qq47) _ qq48
         have qq50 := Tropic.Lin.ofZero _ _ true ε _ (Tropic.Lin.rzPlus _ _ _ qq42 _ qq49)
         have qq60 := fun (qq58 : Tropic.Cmp qq8 (Scale.R.val z) qq9 qq15) => Iff.mp (@Iff.refl _) (hs p x y) (@Iff.mpr _ _ (@RTrop.grow g z _ _) qq58)
         have qq63 := fun (qq61 : Tropic.Good qq8 false false ε) => @Iff.mp (0 < ε) (¬Tropic.Good qq8 true true ε) (Tropic.Op.ltNot qq8 qq14 ε) (And.left he) (Tropic.Step.of_zero qq8 ε true qq61)
         have qq66 := fun (qq57 : Tropic.Promo qq8 true ε qq15) => have qq64 := (Tropic.Step.cmp_link _ qq39 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq57) qq63 :); have qq65 := (Tropic.Mag.forceOut _ _ _ _ _ _
           (Tropic.spot_intro qq8 qq20 19 qq15 49 rfl rfl) _ _ (Tropic.spot_intro qq8 qq20 25 qq9 49 rfl rfl) qq60 qq64 _ (@Tropic.Mag.plus qq8 qq20 _ _ (@Tropic.Mag.weak qq8 qq20 _ _ qq9 _ (Tropic.spot_intro qq8 qq20 25 qq9 49 rfl rfl) ε _
           (Tropic.spot_intro qq8 qq20 12 ε 49 rfl rfl) (@And.right _ _ he) (@Tropic.Step.cmp_z qq8 _ qq9 qq10 qq11) (@Tropic.Mag.rootMark qq8 _)) _ (@Tropic.Mag.weak qq8 qq20 _ qq39 ε _ (Tropic.spot_intro qq8 qq20 12 ε 49 rfl rfl) qq15 _
           (Tropic.spot_intro qq8 qq20 19 qq15 49 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq57) qq63 (@Tropic.Mag.twoMark qq8 _))) (@Tropic.checked qq8 qq20 _ 49 rfl rfl) :); (Tropic.Mag.finish _ _ qq65 :)
         have qq67 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq8 qq20 19 qq15 49 rfl rfl) qq66
         have qq70 := @Iff.mp _ (¬Tropic.Cmp qq8 (Scale.v g) qq9 qq16) (@Iff.refl _) (hG _ hx)
         have qq72 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq8 qq20 25 qq9 49 rfl rfl)
         have qq73 := Tropic.Mag.ofUnit _ _ (Scale.v g) _ (Tropic.Mag.negUnit _ _ _ qq72)
         have qq74 := Tropic.spot_intro qq8 qq20 27 (Scale.R.val z) 49 rfl rfl
         have qq78 := fun (qq76 : Tropic.Good qq8 false false qq19) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq76)
         have qq92 := fun (qq69 : Tropic.Promo qq8 false ε qq16) => have qq71 := (Tropic.Step.cmp_link _ qq39 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq69) qq63 :); have qq82 := (Tropic.Mag.weak _ _ _ qq39 _ _
           (Tropic.spot_intro qq8 qq20 12 ε 49 rfl rfl) _ _ (Tropic.spot_intro qq8 qq20 20 qq16 49 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq69) qq63 (Tropic.Mag.twoMark qq8 (Scale.v g)) :); have qq84 := (fun
           (qq75 : Tropic.Cmp qq8 qq39 qq19 qq9) => have qq79 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq8 qq20 26 qq19 49 rfl rfl) _ _ (Tropic.spot_intro qq8 qq20 25 qq9 49 rfl rfl) qq75 qq78 (Tropic.Mag.twoMark qq8
           (Scale.v g)) :); have qq80 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq8 qq20 26 qq19 49 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq73 _ qq79) (@Tropic.checked qq8 qq20 _ 49 rfl rfl) :);
           have qq81 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq8 qq20 25 qq9 49 rfl rfl) _ _ (Tropic.spot_intro qq8 qq20 12 ε 49 rfl rfl) (And.right he) (Tropic.Step.cmp_z _ _ _ _ qq11) qq80 :);
           have qq83 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq8 qq20 20 qq16 49 rfl rfl) _ _ (Tropic.spot_intro qq8 qq20 25 qq9 49 rfl rfl) qq70 qq71 _ (Tropic.Mag.plus _ _ _ _ qq81 _ qq82)
           (@Tropic.checked qq8 qq20 _ 49 rfl rfl) :); (Tropic.Mag.finish _ _ qq83 :) :); have qq85 := (Tropic.Mag.weak _ _ _ qq39 _ _ (Tropic.spot_intro qq8 qq20 26 qq19 49 rfl rfl) _ _ qq74 (Tropic.Step.cost_ub _ _ qq84) qq78
           (Tropic.Mag.twoMark qq8 (Scale.v g)) :); have qq86 := (Tropic.Step.cmp_link _ qq39 _ _ (Tropic.Step.cost_ub _ _ qq84) qq78 :); have qq87 := (Tropic.Mag.weak _ _ _ _ _ _ qq74 _ _ (Tropic.spot_intro qq8 qq20 25 qq9 49 rfl rfl)
           (@Scale.R.mod g z) qq86 (Tropic.Mag.rootMark qq8 (Scale.v g)) :); have qq88 := (Tropic.Mag.plus _ _ _ _ qq73 _ (Tropic.Mag.plus _ _ _ _ qq85 _ qq87) :); have qq89 := (Tropic.Mag.forceMark _ _ _ _ _
           (Tropic.spot_intro qq8 qq20 26 qq19 49 rfl rfl) _ qq88 (@Tropic.checked qq8 qq20 _ 49 rfl rfl) :); have qq90 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq8 qq20 25 qq9 49 rfl rfl) _ _
           (Tropic.spot_intro qq8 qq20 12 ε 49 rfl rfl) (And.right he) (Tropic.Step.cmp_z _ _ _ _ qq11) qq89 :); have qq91 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq8 qq20 20 qq16 49 rfl rfl) _ _
           (Tropic.spot_intro qq8 qq20 25 qq9 49 rfl rfl) qq70 qq71 _ (Tropic.Mag.plus _ _ _ _ qq90 _ qq82) (@Tropic.checked qq8 qq20 _ 49 rfl rfl) :); (Tropic.Mag.finish _ _ qq91 :)
         have qq93 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq8 qq20 20 qq16 49 rfl rfl) qq92
         have qq95 := @Iff.mp _ (¬Tropic.Cmp qq8 (Scale.v g) qq9 qq17) (@Iff.refl _) (hG _ hy)
         have qq109 := fun (qq94 : Tropic.Promo qq8 false ε qq17) => have qq96 := (Tropic.Step.cmp_link _ qq39 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq94) qq63 :); have qq99 := (Tropic.Mag.weak _ _ _ qq39 _ _
           (Tropic.spot_intro qq8 qq20 12 ε 49 rfl rfl) _ _ (Tropic.spot_intro qq8 qq20 21 qq17 49 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq94) qq63 (Tropic.Mag.twoMark qq8 (Scale.v g)) :); have qq101 := (fun
           (qq97 : Tropic.Cmp qq8 qq39 qq19 qq9) => have qq98 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq8 qq20 25 qq9 49 rfl rfl) _ _ (Tropic.spot_intro qq8 qq20 12 ε 49 rfl rfl) (And.right he) (Tropic.Step.cmp_z _ _ _ _ qq11)
           (@Tropic.Mag.forceMark qq8 qq20 _ _ _ (Tropic.spot_intro qq8 qq20 26 qq19 49 rfl rfl) _ (@Tropic.Mag.plus qq8 qq20 _ _ qq73 _ (@Tropic.Mag.weak qq8 qq20 _ qq39 qq19 _ (Tropic.spot_intro qq8 qq20 26 qq19 49 rfl rfl) qq9 _
           (Tropic.spot_intro qq8 qq20 25 qq9 49 rfl rfl) qq97 qq78 (Tropic.Mag.twoMark qq8 (Scale.v g)))) (@Tropic.checked qq8 qq20 _ 49 rfl rfl)) :); have qq100 := (Tropic.Mag.forceOut _ _ _ _ _ _
           (Tropic.spot_intro qq8 qq20 21 qq17 49 rfl rfl) _ _ (Tropic.spot_intro qq8 qq20 25 qq9 49 rfl rfl) qq95 qq96 _ (Tropic.Mag.plus _ _ _ _ qq98 _ qq99) (@Tropic.checked qq8 qq20 _ 49 rfl rfl) :); (Tropic.Mag.finish _ _ qq100 :) :);
           have qq102 := (Tropic.Mag.weak _ _ _ qq39 _ _ (Tropic.spot_intro qq8 qq20 26 qq19 49 rfl rfl) _ _ qq74 (Tropic.Step.cost_ub _ _ qq101) qq78 (Tropic.Mag.twoMark qq8 (Scale.v g)) :); have qq103 := (Tropic.Step.cmp_link _ qq39 _ _
           (Tropic.Step.cost_ub _ _ qq101) qq78 :); have qq104 := (Tropic.Mag.weak _ _ _ _ _ _ qq74 _ _ (Tropic.spot_intro qq8 qq20 25 qq9 49 rfl rfl) (@Scale.R.mod g z) qq103 (Tropic.Mag.rootMark qq8 (Scale.v g)) :);
           have qq105 := (Tropic.Mag.plus _ _ _ _ qq73 _ (Tropic.Mag.plus _ _ _ _ qq102 _ qq104) :); have qq106 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq8 qq20 26 qq19 49 rfl rfl) _ qq105
           (@Tropic.checked qq8 qq20 _ 49 rfl rfl) :); have qq107 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq8 qq20 25 qq9 49 rfl rfl) _ _ (Tropic.spot_intro qq8 qq20 12 ε 49 rfl rfl) (And.right he)
           (Tropic.Step.cmp_z _ _ _ _ qq11) qq106 :); have qq108 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq8 qq20 21 qq17 49 rfl rfl) _ _ (Tropic.spot_intro qq8 qq20 25 qq9 49 rfl rfl) qq95 qq96 _
           (Tropic.Mag.plus _ _ _ _ qq107 _ qq99) (@Tropic.checked qq8 qq20 _ 49 rfl rfl) :); (Tropic.Mag.finish _ _ qq108 :)
         have qq110 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq8 qq20 21 qq17 49 rfl rfl) qq109
         have qq111 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 49 20)) qq93 (Tropic.Pack.spot (Nat.pow 49 21)) qq110
         have qq113 := @Iff.mp _ (¬Tropic.Cmp qq8 (Scale.v g) qq9 qq18) (@Iff.refl _) (hG _ ha)
         have qq127 := fun (qq112 : Tropic.Promo qq8 true ε qq18) => have qq114 := (Tropic.Step.cmp_link _ qq39 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq112) qq63 :); have qq117 := (Tropic.Mag.weak _ _ _ qq39 _ _
           (Tropic.spot_intro qq8 qq20 12 ε 49 rfl rfl) _ _ (Tropic.spot_intro qq8 qq20 22 qq18 49 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq112) qq63 (Tropic.Mag.twoMark qq8 (Scale.v g)) :); have qq119 := (fun
           (qq115 : Tropic.Cmp qq8 qq39 qq19 qq9) => have qq116 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq8 qq20 25 qq9 49 rfl rfl) _ _ (Tropic.spot_intro qq8 qq20 12 ε 49 rfl rfl) (And.right he) (Tropic.Step.cmp_z _ _ _ _ qq11)
           (@Tropic.Mag.forceMark qq8 qq20 _ _ _ (Tropic.spot_intro qq8 qq20 26 qq19 49 rfl rfl) _ (@Tropic.Mag.plus qq8 qq20 _ _ qq73 _ (@Tropic.Mag.weak qq8 qq20 _ qq39 qq19 _ (Tropic.spot_intro qq8 qq20 26 qq19 49 rfl rfl) qq9 _
           (Tropic.spot_intro qq8 qq20 25 qq9 49 rfl rfl) qq115 qq78 (Tropic.Mag.twoMark qq8 (Scale.v g)))) (@Tropic.checked qq8 qq20 _ 49 rfl rfl)) :); have qq118 := (Tropic.Mag.forceOut _ _ _ _ _ _
           (Tropic.spot_intro qq8 qq20 22 qq18 49 rfl rfl) _ _ (Tropic.spot_intro qq8 qq20 25 qq9 49 rfl rfl) qq113 qq114 _ (Tropic.Mag.plus _ _ _ _ qq116 _ qq117) (@Tropic.checked qq8 qq20 _ 49 rfl rfl) :);
           (Tropic.Mag.finish _ _ qq118 :) :); have qq120 := (Tropic.Mag.weak _ _ _ qq39 _ _ (Tropic.spot_intro qq8 qq20 26 qq19 49 rfl rfl) _ _ qq74 (Tropic.Step.cost_ub _ _ qq119) qq78 (Tropic.Mag.twoMark qq8 (Scale.v g)) :);
           have qq121 := (Tropic.Step.cmp_link _ qq39 _ _ (Tropic.Step.cost_ub _ _ qq119) qq78 :); have qq122 := (Tropic.Mag.weak _ _ _ _ _ _ qq74 _ _ (Tropic.spot_intro qq8 qq20 25 qq9 49 rfl rfl) (@Scale.R.mod g z) qq121
           (Tropic.Mag.rootMark qq8 (Scale.v g)) :); have qq123 := (Tropic.Mag.plus _ _ _ _ qq73 _ (Tropic.Mag.plus _ _ _ _ qq120 _ qq122) :); have qq124 := (Tropic.Mag.forceMark _ _ _ _ _
           (Tropic.spot_intro qq8 qq20 26 qq19 49 rfl rfl) _ qq123 (@Tropic.checked qq8 qq20 _ 49 rfl rfl) :); have qq125 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq8 qq20 25 qq9 49 rfl rfl) _ _
           (Tropic.spot_intro qq8 qq20 12 ε 49 rfl rfl) (And.right he) (Tropic.Step.cmp_z _ _ _ _ qq11) qq124 :); have qq126 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq8 qq20 22 qq18 49 rfl rfl) _ _
           (Tropic.spot_intro qq8 qq20 25 qq9 49 rfl rfl) qq113 qq114 _ (Tropic.Mag.plus _ _ _ _ qq125 _ qq117) (@Tropic.checked qq8 qq20 _ 49 rfl rfl) :); (Tropic.Mag.finish _ _ qq126 :)
         have qq128 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq8 qq20 22 qq18 49 rfl rfl) qq127
         have qq143 := fun (qq129 : Tropic.Promo qq8 true ε qq10) => have qq130 := (Tropic.Step.cmp_link _ qq39 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq129) qq63 :); have qq133 := (Tropic.Mag.weak _ _ _ qq39 _ _
           (Tropic.spot_intro qq8 qq20 12 ε 49 rfl rfl) _ _ (Tropic.spot_intro qq8 qq20 23 qq10 49 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq129) qq63 (Tropic.Mag.twoMark qq8 (Scale.v g)) :); have qq135 := (fun
           (qq131 : Tropic.Cmp qq8 qq39 qq19 qq9) => have qq132 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq8 qq20 25 qq9 49 rfl rfl) _ _ (Tropic.spot_intro qq8 qq20 12 ε 49 rfl rfl) (And.right he) (Tropic.Step.cmp_z _ _ _ _ qq11)
           (@Tropic.Mag.forceMark qq8 qq20 _ _ _ (Tropic.spot_intro qq8 qq20 26 qq19 49 rfl rfl) _ (@Tropic.Mag.plus qq8 qq20 _ _ qq73 _ (@Tropic.Mag.weak qq8 qq20 _ qq39 qq19 _ (Tropic.spot_intro qq8 qq20 26 qq19 49 rfl rfl) qq9 _
           (Tropic.spot_intro qq8 qq20 25 qq9 49 rfl rfl) qq131 qq78 (Tropic.Mag.twoMark qq8 (Scale.v g)))) (@Tropic.checked qq8 qq20 _ 49 rfl rfl)) :); have qq134 := (Tropic.Mag.forceOut _ _ _ _ _ _
           (Tropic.spot_intro qq8 qq20 23 qq10 49 rfl rfl) _ _ (Tropic.spot_intro qq8 qq20 25 qq9 49 rfl rfl) qq11 qq130 _ (Tropic.Mag.plus _ _ _ _ qq132 _ qq133) (@Tropic.checked qq8 qq20 _ 49 rfl rfl) :);
           (Tropic.Mag.finish _ _ qq134 :) :); have qq136 := (Tropic.Mag.weak _ _ _ qq39 _ _ (Tropic.spot_intro qq8 qq20 26 qq19 49 rfl rfl) _ _ qq74 (Tropic.Step.cost_ub _ _ qq135) qq78 (Tropic.Mag.twoMark qq8 (Scale.v g)) :);
           have qq137 := (Tropic.Step.cmp_link _ qq39 _ _ (Tropic.Step.cost_ub _ _ qq135) qq78 :); have qq138 := (Tropic.Mag.weak _ _ _ _ _ _ qq74 _ _ (Tropic.spot_intro qq8 qq20 25 qq9 49 rfl rfl) (@Scale.R.mod g z) qq137
           (Tropic.Mag.rootMark qq8 (Scale.v g)) :); have qq139 := (Tropic.Mag.plus _ _ _ _ qq73 _ (Tropic.Mag.plus _ _ _ _ qq136 _ qq138) :); have qq140 := (Tropic.Mag.forceMark _ _ _ _ _
           (Tropic.spot_intro qq8 qq20 26 qq19 49 rfl rfl) _ qq139 (@Tropic.checked qq8 qq20 _ 49 rfl rfl) :); have qq141 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq8 qq20 25 qq9 49 rfl rfl) _ _
           (Tropic.spot_intro qq8 qq20 12 ε 49 rfl rfl) (And.right he) (Tropic.Step.cmp_z _ _ _ _ qq11) qq140 :); have qq142 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq8 qq20 23 qq10 49 rfl rfl) _ _
           (Tropic.spot_intro qq8 qq20 25 qq9 49 rfl rfl) qq11 qq130 _ (Tropic.Mag.plus _ _ _ _ qq141 _ qq133) (@Tropic.checked qq8 qq20 _ 49 rfl rfl) :); (Tropic.Mag.finish _ _ qq142 :)
         have qq144 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq8 qq20 23 qq10 49 rfl rfl) qq143
         have qq145 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 22))) qq128 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 23))) qq144
         have qq147 := @Iff.mp (0 < ε) (¬Tropic.Good qq8 true true ε) (Tropic.Op.ltNot qq8 qq14 ε) (And.left he)
         have qq157 := fun (qq154 : Tropic.Promo qq8 false ε qq15) => have qq155 := (Tropic.Step.cmp_link _ qq39 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq154) qq63 :); have qq156 := (Tropic.Mag.forceOut _ _ _ _ _ _
           (Tropic.spot_intro qq8 qq20 19 qq15 49 rfl rfl) _ _ (Tropic.spot_intro qq8 qq20 25 qq9 49 rfl rfl) qq60 qq155 _ (@Tropic.Mag.plus qq8 qq20 _ _ (@Tropic.Mag.weak qq8 qq20 _ _ qq9 _
           (Tropic.spot_intro qq8 qq20 25 qq9 49 rfl rfl) ε _ (Tropic.spot_intro qq8 qq20 12 ε 49 rfl rfl) (And.right he) (Tropic.Step.cmp_z _ _ _ _ qq11) (@Tropic.Mag.rootMark qq8 _)) _ (@Tropic.Mag.weak qq8 qq20 _ qq39 ε _
           (Tropic.spot_intro qq8 qq20 12 ε 49 rfl rfl) qq15 _ (Tropic.spot_intro qq8 qq20 19 qq15 49 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq154) qq63 (@Tropic.Mag.twoMark qq8 _))) (@Tropic.checked qq8 qq20 _ 49 rfl rfl) :);
           (Tropic.Mag.finish _ _ qq156 :)
         have qq158 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq8 qq20 19 qq15 49 rfl rfl) qq157
         have qq173 := fun (qq159 : Tropic.Promo qq8 true ε qq16) => have qq160 := (Tropic.Step.cmp_link _ qq39 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq159) qq63 :); have qq163 := (Tropic.Mag.weak _ _ _ qq39 _ _
           (Tropic.spot_intro qq8 qq20 12 ε 49 rfl rfl) _ _ (Tropic.spot_intro qq8 qq20 20 qq16 49 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq159) qq63 (Tropic.Mag.twoMark qq8 (Scale.v g)) :); have qq165 := (fun
           (qq161 : Tropic.Cmp qq8 qq39 qq19 qq9) => have qq162 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq8 qq20 25 qq9 49 rfl rfl) _ _ (Tropic.spot_intro qq8 qq20 12 ε 49 rfl rfl) (And.right he) (Tropic.Step.cmp_z _ _ _ _ qq11)
           (@Tropic.Mag.forceMark qq8 qq20 _ _ _ (Tropic.spot_intro qq8 qq20 26 qq19 49 rfl rfl) _ (@Tropic.Mag.plus qq8 qq20 _ _ qq73 _ (@Tropic.Mag.weak qq8 qq20 _ qq39 qq19 _ (Tropic.spot_intro qq8 qq20 26 qq19 49 rfl rfl) qq9 _
           (Tropic.spot_intro qq8 qq20 25 qq9 49 rfl rfl) qq161 qq78 (Tropic.Mag.twoMark qq8 (Scale.v g)))) (@Tropic.checked qq8 qq20 _ 49 rfl rfl)) :); have qq164 := (Tropic.Mag.forceOut _ _ _ _ _ _
           (Tropic.spot_intro qq8 qq20 20 qq16 49 rfl rfl) _ _ (Tropic.spot_intro qq8 qq20 25 qq9 49 rfl rfl) qq70 qq160 _ (Tropic.Mag.plus _ _ _ _ qq162 _ qq163) (@Tropic.checked qq8 qq20 _ 49 rfl rfl) :);
           (Tropic.Mag.finish _ _ qq164 :) :); have qq166 := (Tropic.Mag.weak _ _ _ qq39 _ _ (Tropic.spot_intro qq8 qq20 26 qq19 49 rfl rfl) _ _ qq74 (Tropic.Step.cost_ub _ _ qq165) qq78 (Tropic.Mag.twoMark qq8 (Scale.v g)) :);
           have qq167 := (Tropic.Step.cmp_link _ qq39 _ _ (Tropic.Step.cost_ub _ _ qq165) qq78 :); have qq168 := (Tropic.Mag.weak _ _ _ _ _ _ qq74 _ _ (Tropic.spot_intro qq8 qq20 25 qq9 49 rfl rfl) (@Scale.R.mod g z) qq167
           (Tropic.Mag.rootMark qq8 (Scale.v g)) :); have qq169 := (Tropic.Mag.plus _ _ _ _ qq73 _ (Tropic.Mag.plus _ _ _ _ qq166 _ qq168) :); have qq170 := (Tropic.Mag.forceMark _ _ _ _ _
           (Tropic.spot_intro qq8 qq20 26 qq19 49 rfl rfl) _ qq169 (@Tropic.checked qq8 qq20 _ 49 rfl rfl) :); have qq171 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq8 qq20 25 qq9 49 rfl rfl) _ _
           (Tropic.spot_intro qq8 qq20 12 ε 49 rfl rfl) (And.right he) (Tropic.Step.cmp_z _ _ _ _ qq11) qq170 :); have qq172 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq8 qq20 20 qq16 49 rfl rfl) _ _
           (Tropic.spot_intro qq8 qq20 25 qq9 49 rfl rfl) qq70 qq160 _ (Tropic.Mag.plus _ _ _ _ qq171 _ qq163) (@Tropic.checked qq8 qq20 _ 49 rfl rfl) :); (Tropic.Mag.finish _ _ qq172 :)
         have qq174 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq8 qq20 20 qq16 49 rfl rfl) qq173
         have qq175 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 49 19)) qq158 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 20))) qq174
         have qq190 := fun (qq176 : Tropic.Promo qq8 true ε qq17) => have qq177 := (Tropic.Step.cmp_link _ qq39 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq176) qq63 :); have qq180 := (Tropic.Mag.weak _ _ _ qq39 _ _
           (Tropic.spot_intro qq8 qq20 12 ε 49 rfl rfl) _ _ (Tropic.spot_intro qq8 qq20 21 qq17 49 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq176) qq63 (Tropic.Mag.twoMark qq8 (Scale.v g)) :); have qq182 := (fun
           (qq178 : Tropic.Cmp qq8 qq39 qq19 qq9) => have qq179 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq8 qq20 25 qq9 49 rfl rfl) _ _ (Tropic.spot_intro qq8 qq20 12 ε 49 rfl rfl) (And.right he) (Tropic.Step.cmp_z _ _ _ _ qq11)
           (@Tropic.Mag.forceMark qq8 qq20 _ _ _ (Tropic.spot_intro qq8 qq20 26 qq19 49 rfl rfl) _ (@Tropic.Mag.plus qq8 qq20 _ _ qq73 _ (@Tropic.Mag.weak qq8 qq20 _ qq39 qq19 _ (Tropic.spot_intro qq8 qq20 26 qq19 49 rfl rfl) qq9 _
           (Tropic.spot_intro qq8 qq20 25 qq9 49 rfl rfl) qq178 qq78 (Tropic.Mag.twoMark qq8 (Scale.v g)))) (@Tropic.checked qq8 qq20 _ 49 rfl rfl)) :); have qq181 := (Tropic.Mag.forceOut _ _ _ _ _ _
           (Tropic.spot_intro qq8 qq20 21 qq17 49 rfl rfl) _ _ (Tropic.spot_intro qq8 qq20 25 qq9 49 rfl rfl) qq95 qq177 _ (Tropic.Mag.plus _ _ _ _ qq179 _ qq180) (@Tropic.checked qq8 qq20 _ 49 rfl rfl) :);
           (Tropic.Mag.finish _ _ qq181 :) :); have qq183 := (Tropic.Mag.weak _ _ _ qq39 _ _ (Tropic.spot_intro qq8 qq20 26 qq19 49 rfl rfl) _ _ qq74 (Tropic.Step.cost_ub _ _ qq182) qq78 (Tropic.Mag.twoMark qq8 (Scale.v g)) :);
           have qq184 := (Tropic.Step.cmp_link _ qq39 _ _ (Tropic.Step.cost_ub _ _ qq182) qq78 :); have qq185 := (Tropic.Mag.weak _ _ _ _ _ _ qq74 _ _ (Tropic.spot_intro qq8 qq20 25 qq9 49 rfl rfl) (@Scale.R.mod g z) qq184
           (Tropic.Mag.rootMark qq8 (Scale.v g)) :); have qq186 := (Tropic.Mag.plus _ _ _ _ qq73 _ (Tropic.Mag.plus _ _ _ _ qq183 _ qq185) :); have qq187 := (Tropic.Mag.forceMark _ _ _ _ _
           (Tropic.spot_intro qq8 qq20 26 qq19 49 rfl rfl) _ qq186 (@Tropic.checked qq8 qq20 _ 49 rfl rfl) :); have qq188 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq8 qq20 25 qq9 49 rfl rfl) _ _
           (Tropic.spot_intro qq8 qq20 12 ε 49 rfl rfl) (And.right he) (Tropic.Step.cmp_z _ _ _ _ qq11) qq187 :); have qq189 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq8 qq20 21 qq17 49 rfl rfl) _ _
           (Tropic.spot_intro qq8 qq20 25 qq9 49 rfl rfl) qq95 qq177 _ (Tropic.Mag.plus _ _ _ _ qq188 _ qq180) (@Tropic.checked qq8 qq20 _ 49 rfl rfl) :); (Tropic.Mag.finish _ _ qq189 :)
         have qq191 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq8 qq20 21 qq17 49 rfl rfl) qq190
         have qq206 := fun (qq192 : Tropic.Promo qq8 false ε qq18) => have qq193 := (Tropic.Step.cmp_link _ qq39 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq192) qq63 :); have qq196 := (Tropic.Mag.weak _ _ _ qq39 _ _
           (Tropic.spot_intro qq8 qq20 12 ε 49 rfl rfl) _ _ (Tropic.spot_intro qq8 qq20 22 qq18 49 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq192) qq63 (Tropic.Mag.twoMark qq8 (Scale.v g)) :); have qq198 := (fun
           (qq194 : Tropic.Cmp qq8 qq39 qq19 qq9) => have qq195 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq8 qq20 25 qq9 49 rfl rfl) _ _ (Tropic.spot_intro qq8 qq20 12 ε 49 rfl rfl) (And.right he) (Tropic.Step.cmp_z _ _ _ _ qq11)
           (@Tropic.Mag.forceMark qq8 qq20 _ _ _ (Tropic.spot_intro qq8 qq20 26 qq19 49 rfl rfl) _ (@Tropic.Mag.plus qq8 qq20 _ _ qq73 _ (@Tropic.Mag.weak qq8 qq20 _ qq39 qq19 _ (Tropic.spot_intro qq8 qq20 26 qq19 49 rfl rfl) qq9 _
           (Tropic.spot_intro qq8 qq20 25 qq9 49 rfl rfl) qq194 qq78 (Tropic.Mag.twoMark qq8 (Scale.v g)))) (@Tropic.checked qq8 qq20 _ 49 rfl rfl)) :); have qq197 := (Tropic.Mag.forceOut _ _ _ _ _ _
           (Tropic.spot_intro qq8 qq20 22 qq18 49 rfl rfl) _ _ (Tropic.spot_intro qq8 qq20 25 qq9 49 rfl rfl) qq113 qq193 _ (Tropic.Mag.plus _ _ _ _ qq195 _ qq196) (@Tropic.checked qq8 qq20 _ 49 rfl rfl) :);
           (Tropic.Mag.finish _ _ qq197 :) :); have qq199 := (Tropic.Mag.weak _ _ _ qq39 _ _ (Tropic.spot_intro qq8 qq20 26 qq19 49 rfl rfl) _ _ qq74 (Tropic.Step.cost_ub _ _ qq198) qq78 (Tropic.Mag.twoMark qq8 (Scale.v g)) :);
           have qq200 := (Tropic.Step.cmp_link _ qq39 _ _ (Tropic.Step.cost_ub _ _ qq198) qq78 :); have qq201 := (Tropic.Mag.weak _ _ _ _ _ _ qq74 _ _ (Tropic.spot_intro qq8 qq20 25 qq9 49 rfl rfl) (@Scale.R.mod g z) qq200
           (Tropic.Mag.rootMark qq8 (Scale.v g)) :); have qq202 := (Tropic.Mag.plus _ _ _ _ qq73 _ (Tropic.Mag.plus _ _ _ _ qq199 _ qq201) :); have qq203 := (Tropic.Mag.forceMark _ _ _ _ _
           (Tropic.spot_intro qq8 qq20 26 qq19 49 rfl rfl) _ qq202 (@Tropic.checked qq8 qq20 _ 49 rfl rfl) :); have qq204 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq8 qq20 25 qq9 49 rfl rfl) _ _
           (Tropic.spot_intro qq8 qq20 12 ε 49 rfl rfl) (And.right he) (Tropic.Step.cmp_z _ _ _ _ qq11) qq203 :); have qq205 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq8 qq20 22 qq18 49 rfl rfl) _ _
           (Tropic.spot_intro qq8 qq20 25 qq9 49 rfl rfl) qq113 qq193 _ (Tropic.Mag.plus _ _ _ _ qq204 _ qq196) (@Tropic.checked qq8 qq20 _ 49 rfl rfl) :); (Tropic.Mag.finish _ _ qq205 :)
         have qq207 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq8 qq20 22 qq18 49 rfl rfl) qq206
         have qq226 := Tropic.checked qq8 qq20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 25)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 23)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
           (Nat.pow 49 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 25)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 23)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 12)))))) 49 rfl rfl
         have qq228 := fun (qq1 : ¬qq6 ≤ ε) => have qq55 := (fun (qq53 : ¬Tropic.Good qq8 true false (Tropic.Op.sub qq8 qq6 ε)) => qq1 (@Iff.mpr _ _ (@Tropic.Op.leSub qq8 qq6 ε) (@Tropic.Step.sign_cover qq8 _ qq53)) :);
           have qq56 := (Tropic.Lin.ofGood _ _ _ ε _ _ _ (@Tropic.spot_intro qq8 qq20 11 _ 49 rfl rfl) (Classical.byContradiction qq55) :); have qq68 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 49 11)) qq56 (Tropic.Pack.swap
           (Tropic.Pack.spot (Nat.pow 49 19))) qq67 :); have qq149 := (fun (qq38 : ¬Tropic.Cmp qq8 qq39 ε (Tropic.Op.sub qq8 qq6 qq5)) => have qq51 := (Tropic.Lin.ofSmall _ _ true _ true _ _
           (@Tropic.spot_intro qq8 qq20 24 _ 49 rfl rfl) qq38 :); have qq52 := (Tropic.Lin.plus _ _ _ _ _ qq50 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 24))) qq51 :); have qq146 := (Tropic.Lin.plus _ _ _ _ _
           (Tropic.Lin.plus _ _ _ _ _ qq52 _ qq68) _ (Tropic.Lin.plus _ _ _ _ _ qq111 _ qq145) :); (Tropic.Lin.finish qq8 qq20 true ε true (Tropic.Pack.spot (Nat.pow 49 12)) (Tropic.spot_intro qq8 qq20 12 ε 49 rfl rfl) (Tropic.Pack.plus
           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 0)) (Tropic.Pack.spot (Nat.pow 49 1))) (Tropic.Pack.swap
           (Tropic.Pack.spot (Nat.pow 49 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 3)) (Tropic.Pack.spot (Nat.pow 49 4))) (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 49 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 6)) (Tropic.Pack.spot (Nat.pow 49 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 2))))))) (Tropic.Pack.plus
           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 24)) (Tropic.Pack.spot (Nat.pow 49 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 11)) (Tropic.Pack.spot (Nat.pow 49 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 10))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
           (Nat.pow 49 13)) (Tropic.Pack.spot (Nat.pow 49 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 15)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 16))
           (Tropic.Pack.spot (Nat.pow 49 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 18)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 19)) (Tropic.Pack.spot (Nat.pow 49 18)))
           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 20)) (Tropic.Pack.spot (Nat.pow 49 16))) (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 49 3))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 21)) (Tropic.Pack.spot (Nat.pow 49 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 4)))))
           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 22)) (Tropic.Pack.spot (Nat.pow 49 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
           (Tropic.Pack.spot (Nat.pow 49 23)) (Tropic.Pack.spot (Nat.pow 49 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 1)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 24)))) (Tropic.Pack.plus (Tropic.Pack.spot
           (Nat.pow 49 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 19))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 20)) (Tropic.Pack.spot (Nat.pow 49 21))) (Tropic.Pack.plus (Tropic.Pack.swap
           (Tropic.Pack.spot (Nat.pow 49 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 23)))))) qq146 0 (@Tropic.checked qq8 qq20 _ 49 rfl rfl) qq147 :) :); have qq150 := (Tropic.Step.cmp_link _ _ _ _
           (Classical.byContradiction qq149) qq63 :); have qq151 := (Tropic.Step.of_zero _ (Tropic.Op.sub qq8 qq6 qq13) true (Tropic.Op.maxComp qq8 qq5 qq13 qq150) :); have qq152 := (Tropic.Lin.ofGood _ _ _ ε _ _ _
           (@Tropic.spot_intro qq8 qq20 9 _ 49 rfl rfl) qq151 :); have qq153 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 9))) qq152 (Tropic.Pack.spot (Nat.pow 49 11)) qq56 :); have qq213 := (fun
           (qq12 : ¬Tropic.Promo qq8 false ε qq10) => have qq208 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq8 qq20 23 qq10 49 rfl rfl) qq12 :); have qq209 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 49 22)) qq207
           (Tropic.Pack.spot (Nat.pow 49 23)) qq208 :); have qq210 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 21))) qq191 _ qq209 :); have qq211 := (Tropic.Lin.plus _ _ _ _ _
           (Tropic.Lin.plus _ _ _ _ _ qq37 _ qq153) _ (Tropic.Lin.plus _ _ _ _ _ qq175 _ qq210) :); (Tropic.Lin.finish qq8 qq20 true ε true (Tropic.Pack.spot (Nat.pow 49 12)) (@Tropic.spot_intro qq8 _ 12 ε 49 rfl rfl) (Tropic.Pack.plus
           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 0)) (Tropic.Pack.spot (Nat.pow 49 1)))
           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 3)) (Tropic.Pack.spot (Nat.pow 49 4))) (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 49 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 6)) (Tropic.Pack.spot (Nat.pow 49 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap
           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 7)) (Tropic.Pack.spot (Nat.pow 49 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
           (Tropic.Pack.spot (Nat.pow 49 9)) (Tropic.Pack.spot (Nat.pow 49 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 11))
           (Tropic.Pack.spot (Nat.pow 49 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 10)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 13)) (Tropic.Pack.spot
           (Nat.pow 49 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 16)) (Tropic.Pack.spot (Nat.pow 49 17)))
           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 18))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 19)) (Tropic.Pack.spot (Nat.pow 49 18))) (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 49 15))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 20)) (Tropic.Pack.spot (Nat.pow 49 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 3))))
           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 21)) (Tropic.Pack.spot (Nat.pow 49 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 22)) (Tropic.Pack.spot (Nat.pow 49 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 0))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
           (Nat.pow 49 23)) (Tropic.Pack.spot (Nat.pow 49 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 1))))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 49 9))) (Tropic.Pack.spot (Nat.pow 49 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 20)))) (Tropic.Pack.plus (Tropic.Pack.swap
           (Tropic.Pack.spot (Nat.pow 49 21))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 22)) (Tropic.Pack.spot (Nat.pow 49 23)))))) qq211 0 (@Tropic.checked qq8 qq20 _ 49 rfl rfl) qq147 :) :);
           have qq214 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq213) :); have qq217 := (Tropic.Mag.weak _ _ _ qq39 _ _ (Tropic.spot_intro qq8 qq20 12 ε 49 rfl rfl) _ _
           (Tropic.spot_intro qq8 qq20 23 qq10 49 rfl rfl) qq214 qq63 (Tropic.Mag.twoMark qq8 (Scale.v g)) :); have qq219 := (fun (qq215 : Tropic.Cmp qq8 qq39 qq19 qq9) => have qq216 := (Tropic.Mag.weak _ _ _ _ _ _
           (Tropic.spot_intro qq8 qq20 25 qq9 49 rfl rfl) _ _ (Tropic.spot_intro qq8 qq20 12 ε 49 rfl rfl) (And.right he) (Tropic.Step.cmp_z _ _ _ _ qq11) (@Tropic.Mag.forceMark qq8 qq20 _ _ _
           (Tropic.spot_intro qq8 qq20 26 qq19 49 rfl rfl) _ (@Tropic.Mag.plus qq8 qq20 _ _ qq73 _ (@Tropic.Mag.weak qq8 qq20 _ qq39 qq19 _ (Tropic.spot_intro qq8 qq20 26 qq19 49 rfl rfl) qq9 _
           (Tropic.spot_intro qq8 qq20 25 qq9 49 rfl rfl) qq215 qq78 (Tropic.Mag.twoMark qq8 (Scale.v g)))) (@Tropic.checked qq8 qq20 _ 49 rfl rfl)) :); have qq218 := (Tropic.Mag.forceOut _ _ _ _ _ _
           (Tropic.spot_intro qq8 qq20 23 qq10 49 rfl rfl) _ _ (Tropic.spot_intro qq8 qq20 25 qq9 49 rfl rfl) qq11 (Tropic.Step.cmp_link _ qq39 _ _ qq214 qq63) _ (Tropic.Mag.plus _ _ _ _ qq216 _ qq217)
           (@Tropic.checked qq8 qq20 _ 49 rfl rfl) :); (Tropic.Mag.finish _ _ qq218 :) :); have qq220 := (Tropic.Mag.weak _ _ _ qq39 _ _ (Tropic.spot_intro qq8 qq20 26 qq19 49 rfl rfl) _ _ qq74 (Tropic.Step.cost_ub _ _ qq219) qq78
           (Tropic.Mag.twoMark qq8 (Scale.v g)) :); have qq221 := (Tropic.Step.cmp_link _ qq39 _ _ (Tropic.Step.cost_ub _ _ qq219) qq78 :); have qq222 := (Tropic.Mag.weak _ _ _ _ _ _ qq74 _ _ (Tropic.spot_intro qq8 qq20 25 qq9 49 rfl rfl)
           (@Scale.R.mod g z) qq221 (Tropic.Mag.rootMark qq8 (Scale.v g)) :); have qq223 := (Tropic.Mag.plus _ _ _ _ qq73 _ (Tropic.Mag.plus _ _ _ _ qq220 _ qq222) :); have qq224 := (Tropic.Mag.forceMark _ _ _ _ _
           (Tropic.spot_intro qq8 qq20 26 qq19 49 rfl rfl) _ qq223 (@Tropic.checked qq8 qq20 _ 49 rfl rfl) :); have qq225 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq8 qq20 25 qq9 49 rfl rfl) _ _
           (Tropic.spot_intro qq8 qq20 12 ε 49 rfl rfl) (And.right he) (Tropic.Step.cmp_z _ _ _ _ qq11) qq224 :); have qq227 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq8 qq20 23 qq10 49 rfl rfl) _ _
           (Tropic.spot_intro qq8 qq20 25 qq9 49 rfl rfl) qq11 (Tropic.Step.cmp_link _ qq39 _ _ qq214 qq63) _ (Tropic.Mag.plus _ _ _ _ qq225 _ qq217) qq226 :); (Tropic.Mag.finish _ _ qq227 :)
         exact Classical.byContradiction qq228)
    have m : 0 < max 1 B := lt_of_lt_of_le zero_lt_one (le_max_left ..)
    have t : 2 * (max 1 B * ε) = |D| := by unfold ε; field_simp
    (set_option backward.isDefEq.respectTransparency false in
     have qq2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let qq3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 }
     have qq4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let qq5 := max 1 B
     let qq6 := qq5 * ε
     let qq7 := B - qq5
     let qq8 : (Tropic.Basis qq3) := { base := 23, env := Tropic.fork qq3 6 (Tropic.fork qq3 2 (Tropic.fork qq3 0 (fun h => 2 * qq6) (Tropic.fork qq3 1 (fun h => qq6) fun h => Tropic.Op.sub qq3 (2 * qq6) |D|)) (Tropic.fork qq3 4
                                         (Tropic.fork qq3 3 (fun h => |D|) fun h => Tropic.Op.sub qq3 |D| (B * ε)) (Tropic.fork qq3 5 (fun h => B * ε) fun h => Tropic.Op.mul qq3 ε qq5))) (Tropic.fork qq3 9 (Tropic.fork qq3 7 (fun h =>
       Tropic.Op.mul qq3 ε B) (Tropic.fork qq3 8 (fun h => qq7 * ε) fun h => Tropic.Op.mul qq3 qq7 ε)) (Tropic.fork qq3 11 (Tropic.fork qq3 10 (fun h => Tropic.Op.sub qq3 qq5 B) fun h => B) (Tropic.fork qq3 12 (fun h => qq5) fun h =>
       qq7))) }
     have qq9 := Tropic.Op.scaleMul qq3 2 qq6 (2 * qq6) 1 2 rfl (Tropic.Op.castRow qq3 2)
     have qq10 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro qq3 qq8 0 (2 * qq6) 23 rfl rfl) _ _ (Tropic.spot_intro qq3 qq8 1 qq6 23 rfl rfl) _ _ qq9
     have qq11 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq3 qq8 _ _ (@Tropic.spot_intro qq3 qq8 2 _ 23 rfl rfl) _ _ (@Tropic.spot_intro qq3 qq8 3 _ 23 rfl rfl) _ _ (Tropic.spot_intro qq3 qq8 0 (2 * qq6) 23 rfl rfl)
       (@Tropic.Op.subRow qq3 _ _)) _ (@Tropic.Lin.radd qq3 qq8 _ _ (@Tropic.spot_intro qq3 qq8 4 _ 23 rfl rfl) _ _ (@Tropic.spot_intro qq3 qq8 5 _ 23 rfl rfl) _ _ (@Tropic.spot_intro qq3 qq8 3 _ 23 rfl rfl) (@Tropic.Op.subRow qq3 _ _))
     have qq12 := Tropic.spot_intro qq3 qq8 7 (Tropic.Op.mul qq3 ε B) 23 rfl rfl
     have qq13 := Tropic.Expand.root qq3 B ε (B * ε) (Tropic.Op.mul qq3 ε B) rfl (Tropic.Expand.insComm qq3 B ε)
     have qq14 := Tropic.Lin.req _ _ _ _ (Tropic.spot_intro qq3 qq8 5 (B * ε) 23 rfl rfl) _ _ qq12 qq13
     have qq15 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.req qq3 qq8 qq6 _ (Tropic.spot_intro qq3 qq8 1 qq6 23 rfl rfl) _ _ (@Tropic.spot_intro qq3 qq8 6 _ 23 rfl rfl) (@Tropic.Expand.root qq3 qq5 ε qq6 _ rfl
       (@Tropic.Expand.insComm qq3 qq5 ε))) _ (Tropic.Lin.rzNeg _ _ _ qq14)
     have qq16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.req qq3 qq8 _ _ (@Tropic.spot_intro qq3 qq8 8 _ 23 rfl rfl) _ _ (@Tropic.spot_intro qq3 qq8 9 _ 23 rfl rfl) (@Tropic.Expand.root qq3 qq7 ε _ _ rfl rfl)) _ (@Tropic.Lin.radd qq3 qq8 _ _
       (@Tropic.spot_intro qq3 qq8 9 _ 23 rfl rfl) _ _ (@Tropic.spot_intro qq3 qq8 6 _ 23 rfl rfl) _ _ qq12 (@Tropic.Expand.sub qq3 B qq5 qq7 ε _ _ (@Tropic.Op.subRow qq3 B qq5) (Tropic.Expand.insComm qq3 B ε)
       (@Tropic.Expand.insComm qq3 qq5 ε)))
     have qq17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq10 _ qq11) _ (Tropic.Lin.rzPlus _ _ _ qq15 _ qq16)
     have qq18 := Tropic.spot_intro qq3 qq8 2 (Tropic.Op.sub qq3 (2 * qq6) |D|) 23 rfl rfl
     have qq19 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub qq3 _ _) t)
     have qq20 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq6 _ qq17) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Lin.ofGood _ _ _ qq6 _ _ _ qq18 qq19)
     have qq23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq3 qq8 _ (@Tropic.Lin.radd qq3 qq8 _ _ (@Tropic.spot_intro qq3 qq8 10 _ 23 rfl rfl) B _ (@Tropic.spot_intro qq3 qq8 11 B 23 rfl rfl) qq5 _
       (@Tropic.spot_intro qq3 qq8 12 qq5 23 rfl rfl) (@Tropic.Op.subRow qq3 qq5 B))) _ (@Tropic.Lin.rzNeg qq3 qq8 _ (@Tropic.Lin.radd qq3 qq8 qq7 _ (Tropic.spot_intro qq3 qq8 13 qq7 23 rfl rfl) qq5 _
       (@Tropic.spot_intro qq3 qq8 12 qq5 23 rfl rfl) B _ (@Tropic.spot_intro qq3 qq8 11 B 23 rfl rfl) (@Tropic.Op.subRow qq3 B qq5)))
     have qq24 := Tropic.Lin.ofGood _ _ true qq7 false _ _ (@Tropic.spot_intro qq3 qq8 10 _ 23 rfl rfl) (Tropic.Op.maxY qq3 (Tropic.Step.one qq3) B)
     have qq25 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq7 _ qq23) (Tropic.Pack.spot (Nat.pow 23 10)) qq24
     have qq27 := fun (qq22 : ¬Tropic.Good qq3 true true qq7) => Tropic.Lin.finish qq3 qq8 true qq7 true (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.spot_intro qq3 qq8 13 qq7 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11)))))) (Tropic.Pack.spot (Nat.pow 23 10))) qq25 0 (@Tropic.checked qq3 qq8 _ 23 rfl rfl) qq22
     let qq29 := Tropic.Step.zero qq3
     have qq31 := fun (qq28 : ¬Tropic.Good qq3 true false ε) => @Iff.mp (0 < ε) (¬Tropic.Good qq3 true true ε) (Tropic.Op.ltNot qq3 qq29 ε) (And.left he) (Tropic.Step.sign_cover _ _ qq28)
     have qq32 := Tropic.Step.prod_sign qq3 qq7 ε (qq7 * ε) rfl true false (Classical.byContradiction qq27) (Classical.byContradiction qq31)
     have qq33 := fun (qq21 : Tropic.Promo qq3 true qq6 (qq7 * ε)) => Tropic.Step.promo_sign _ _ _ _ qq21 qq32
     have qq34 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq3 qq8 8 (qq7 * ε) 23 rfl rfl) qq33
     have qq35 := Tropic.spot_intro qq3 qq8 4 (Tropic.Op.sub qq3 |D| (B * ε)) 23 rfl rfl
     have qq36 := @Iff.mp _ (Tropic.Good qq3 true true (Tropic.Op.sub qq3 |D| (B * ε))) (Tropic.Op.leSub qq3 (|D|) (B * ε)) e
     have qq37 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Lin.ofGood _ _ _ qq6 _ _ _ qq35 qq36) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) qq34
     have qq41 := fun (qq39 : Tropic.Good qq3 false false qq5) => @Iff.mp (0 < qq5) (¬Tropic.Good qq3 true true qq5) (Tropic.Op.ltNot qq3 qq29 qq5) m (Tropic.Step.of_zero qq3 qq5 true qq39)
     have qq44 := fun (qq42 : Tropic.Good qq3 false false ε) => @Iff.mp (0 < ε) (¬Tropic.Good qq3 true true ε) (Tropic.Op.ltNot qq3 qq29 ε) (And.left he) (Tropic.Step.of_zero qq3 ε true qq42)
     have qq47 := fun (qq45 : ¬Tropic.Good qq3 true false qq5) => @Iff.mp (0 < qq5) (¬Tropic.Good qq3 true true qq5) (Tropic.Op.ltNot qq3 qq29 qq5) m (Tropic.Step.sign_cover _ _ qq45)
     have qq48 := Tropic.Step.prod_sign qq3 qq5 ε qq6 rfl false false (Classical.byContradiction qq47) (Classical.byContradiction qq31)
     have qq50 := fun (qq38 : Tropic.Good qq3 true true qq6) => Tropic.Step.prod_nz qq3 qq5 ε qq6 rfl qq41 qq44 (Tropic.Step.sign_zero _ _ qq48 qq38)
     have qq51 := Tropic.Lin.finish qq3 qq8 true qq6 true (Tropic.Pack.spot (Nat.pow 23 1)) (@Tropic.spot_intro _ _ 1 _ 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.spot (Nat.pow 23 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot
       (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 23 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9))
       (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))) (Tropic.Lin.plus _ _ _ _ _ qq20 _ qq37) 0 (@Tropic.checked qq3 qq8 _ 23 rfl rfl) qq50
     exact Classical.byContradiction (fun (qq1 : ¬False) => qq51))
  have m : hexpect (HDist.unif A) (fun a => G (iconst A (f a))) =ₐ[g.v]
      (rexpect (HDist.unif A) (fun a => F (iconst A (f a)))).val :=
    reval_approx (HDist.measure (HDist.unif A))
      (f := fun a => F (iconst A (f a)))
      (g := fun a => G (iconst A (f a)))
      (by exact fun I_1 => plot_fun fun J r x a => Plot.app (legal_ieval_const G J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.2) (fun ρ => ρ.1.1.2 → ρ.1.2) (fun ρ x => ρ.2) (Transfer.Prog.plot_push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty A) I) J) (Plot.app (legal_ieval_const f J) ‹Plot x›)))) (fun a => hG _ (v a))
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qqi1 qqi2 _
   let qq2 := rexpect (HDist.unif A) fun a => F (iconst A (ieval f a))
   have qq3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let qq4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq3 }
   let qq5 := Tropic.Step.one qq4
   let qq6 := ieval G f - Scale.R.val (F f)
   have qq7 := @Iff.mp _ (¬Tropic.Cmp qq4 (Scale.v g) qq5 qq6) (@Iff.refl _) (hG _ u)
   let qq9 := Tropic.Step.two qq4
   let qq10 := Scale.R.val qq2
   let qq11 := Scale.R.val (F f) - qq10
   let qq12 := Tropic.Step.cost qq4 (Scale.R.val z)
   let qq13 := hexpect (HDist.unif A) fun a => ieval G (iconst A (ieval f a))
   let qq14 := ieval G f - qq13
   let qq15 := qq13 - qq10
   let qq16 : (Tropic.Basis qq4) := { base := 17, env := Tropic.fork qq4 4 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq12) fun h => qq5) (Tropic.fork qq4 2 (fun h => Scale.R.val z) (Tropic.fork qq4 3 (fun h => qq6) fun h => qq11)))
                                        (Tropic.fork qq4 7 (Tropic.fork qq4 5 (fun h => qq10) (Tropic.fork qq4 6 (fun h => Scale.R.val (F f)) fun h => qq14)) (Tropic.fork qq4 8 (fun h => qq13) (Tropic.fork qq4 9 (fun h => ieval G f)
     fun h => qq15))) }
   have qq17 := Tropic.spot_intro qq4 qq16 6 (Scale.R.val (F f)) 17 rfl rfl
   have qq18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq4 qq16 4 qq11 17 rfl rfl) _ _ (Tropic.spot_intro qq4 qq16 5 qq10 17 rfl rfl) _ _ qq17 (Tropic.Op.subRow qq4 (Scale.R.val (F f)) qq10)
   have qq19 := Tropic.spot_intro qq4 qq16 9 (ieval G f) 17 rfl rfl
   have qq20 := Tropic.Lin.radd qq4 qq16 qq14 (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.spot_intro qq4 qq16 7 qq14 17 rfl rfl) qq13 (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.spot_intro qq4 qq16 8 qq13 17 rfl rfl) (ieval G f)
     (Tropic.Pack.spot (Nat.pow 17 9)) qq19 (Tropic.Op.subRow qq4 (ieval G f) qq13)
   have qq21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq18) _ qq20
   have qq22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq4 qq16 10 qq15 17 rfl rfl) _ _ (Tropic.spot_intro qq4 qq16 5 qq10 17 rfl rfl) _ _ (Tropic.spot_intro qq4 qq16 8 qq13 17 rfl rfl) (Tropic.Op.subRow qq4 qq13 qq10)
   have qq23 := Tropic.Lin.rzPlus _ _ _ qq22 _ (@Tropic.Lin.rzNeg qq4 qq16 _ (@Tropic.Lin.radd qq4 qq16 qq6 _ (@Tropic.spot_intro qq4 qq16 3 qq6 17 rfl rfl) _ _ qq17 _ _ qq19 (@Tropic.Op.subRow qq4 _ _)))
   have qq24 := Tropic.Lin.ofZero _ _ false qq11 _ (Tropic.Lin.rzPlus _ _ _ qq21 _ qq23)
   have qq35 := Tropic.Mag.ofOne qq4 qq16 (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.spot_intro qq4 qq16 1 qq5 17 rfl rfl)
   have qq36 := Tropic.Mag.negUnit qq4 qq16 (Tropic.Pack.spot (Nat.pow 17 1)) qq35
   have qq37 := Tropic.Mag.ofUnit qq4 qq16 (Scale.v g) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1))) qq36
   have qq38 := Tropic.spot_intro qq4 qq16 2 (Scale.R.val z) 17 rfl rfl
   have qq42 := fun (qq40 : Tropic.Good qq4 false false qq12) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq40)
   have qq55 := @Iff.mp _ (¬Tropic.Cmp qq4 (Scale.v g) qq5 qq15) (@Iff.refl _) m
   have qq56 := Tropic.checked qq4 qq16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))))) 17 rfl rfl
   have qq77 := fun (qq1 : ¬AlmostEq z (F f) qq2) => have qq27 := (fun (qq26 : ¬Grow z 1 (F f - qq2)) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq26) :); have qq28 := (@Iff.mp _ (Tropic.Cmp qq4 (Scale.R.val z) qq5 qq11) (@RTrop.grow g z _ _)
     (Classical.byContradiction qq27) :); have qq29 := (Tropic.Step.cmp_link _ _ _ _ qq28 (Tropic.Step.cmp_z _ _ _ _ qq7) :); have qq31 := (fun (qq25 : Tropic.Cmp qq4 qq9 qq11 qq14) => have qq30 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro qq4 qq16 7 qq14 17 rfl rfl) _ _ (Tropic.spot_intro qq4 qq16 1 qq5 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) p) (Tropic.Step.cmp_link _ _ _ _ qq25 qq29) _ (@Tropic.Mag.plus qq4 qq16 _ _
     (@Tropic.Mag.weak qq4 qq16 _ _ qq5 _ (Tropic.spot_intro qq4 qq16 1 qq5 17 rfl rfl) qq11 _ (Tropic.spot_intro qq4 qq16 4 qq11 17 rfl rfl) qq28 (Tropic.Step.cmp_z _ _ _ _ qq7) (@Tropic.Mag.rootMark qq4 _)) _
     (@Tropic.Mag.weak qq4 qq16 _ qq9 qq11 _ (Tropic.spot_intro qq4 qq16 4 qq11 17 rfl rfl) qq14 _ (Tropic.spot_intro qq4 qq16 7 qq14 17 rfl rfl) qq25 qq29 (@Tropic.Mag.twoMark qq4 _))) (@Tropic.checked qq4 qq16 _ 17 rfl rfl) :);
     (Tropic.Mag.finish _ _ qq30 :) :); have qq32 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro qq4 qq16 7 qq14 17 rfl rfl) qq31 :); have qq33 := (Tropic.Lin.plus _ _ _ _ _ qq24 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 7))) qq32 :); have qq58 := (fun (qq34 : Tropic.Cmp qq4 qq9 qq11 qq15) => have qq46 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq16 4 qq11 17 rfl rfl) _ _ (Tropic.spot_intro qq4 qq16 10 qq15 17 rfl rfl) qq34 qq29
     (Tropic.Mag.twoMark qq4 (Scale.v g)) :); have qq48 := (fun (qq39 : Tropic.Cmp qq4 qq9 qq12 qq5) => have qq43 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq16 0 qq12 17 rfl rfl) _ _
     (Tropic.spot_intro qq4 qq16 1 qq5 17 rfl rfl) qq39 qq42 (Tropic.Mag.twoMark qq4 (Scale.v g)) :); have qq44 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq4 qq16 0 qq12 17 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq37 _ qq43)
     (@Tropic.checked qq4 qq16 _ 17 rfl rfl) :); have qq45 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq16 1 qq5 17 rfl rfl) _ _ (Tropic.spot_intro qq4 qq16 4 qq11 17 rfl rfl) qq28 (Tropic.Step.cmp_z _ _ _ _ qq7) qq44 :);
     have qq47 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq4 qq16 10 qq15 17 rfl rfl) _ _ (Tropic.spot_intro qq4 qq16 1 qq5 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) m) (Tropic.Step.cmp_link _ _ _ _ qq34 qq29) _
     (Tropic.Mag.plus _ _ _ _ qq45 _ qq46) (@Tropic.checked qq4 qq16 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ qq47 :) :); have qq49 := (Tropic.Mag.weak qq4 qq16 (Scale.v g) qq9 qq12 (Tropic.Pack.spot (Nat.pow 17 0))
     (Tropic.spot_intro qq4 qq16 0 qq12 17 rfl rfl) (Scale.R.val z) (Tropic.Pack.spot (Nat.pow 17 2)) qq38 (Tropic.Step.cost_ub _ _ qq48) qq42 (Tropic.Mag.twoMark qq4 (Scale.v g)) :); have qq50 := (Tropic.Step.cmp_link _ qq9 _ _
     (Tropic.Step.cost_ub _ _ qq48) qq42 :); have qq51 := (Tropic.Mag.weak _ _ _ _ _ _ qq38 _ _ (Tropic.spot_intro qq4 qq16 1 qq5 17 rfl rfl) (@Scale.R.mod g z) qq50 (Tropic.Mag.rootMark qq4 (Scale.v g)) :);
     have qq52 := (Tropic.Mag.plus _ _ _ _ qq37 _ (Tropic.Mag.plus _ _ _ _ qq49 _ qq51) :); have qq53 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq4 qq16 0 qq12 17 rfl rfl) _ qq52 (@Tropic.checked qq4 qq16 _ 17 rfl rfl) :);
     have qq54 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq16 1 qq5 17 rfl rfl) _ _ (Tropic.spot_intro qq4 qq16 4 qq11 17 rfl rfl) qq28 (Tropic.Step.cmp_z _ _ _ _ qq7) qq53 :); have qq57 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro qq4 qq16 10 qq15 17 rfl rfl) _ _ (Tropic.spot_intro qq4 qq16 1 qq5 17 rfl rfl) qq55 (Tropic.Step.cmp_link _ _ _ _ qq34 qq29) _ (Tropic.Mag.plus _ _ _ _ qq54 _ qq46) qq56 :); (Tropic.Mag.finish _ _ qq57 :) :);
     have qq59 := (Tropic.Lin.ofSmall qq4 qq16 false qq11 true qq15 (Tropic.Pack.spot (Nat.pow 17 10)) (Tropic.spot_intro qq4 qq16 10 qq15 17 rfl rfl) qq58 :); have qq63 := (fun (qq8 : ¬Tropic.Cmp qq4 qq9 qq11 qq6) =>
     have qq60 := (Tropic.Lin.ofSmall qq4 qq16 false qq11 false qq6 (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.spot_intro qq4 qq16 3 qq6 17 rfl rfl) qq8 :); have qq61 := (Tropic.Lin.plus qq4 qq16 false qq11 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 17 10))) qq59 (Tropic.Pack.spot (Nat.pow 17 3)) qq60 :); (Tropic.Lin.finish qq4 qq16 false qq11 true (Tropic.Pack.spot (Nat.pow 17 4)) (@Tropic.spot_intro qq4 _ 4 qq11 17 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 17 10)) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 6)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 10))) (Tropic.Pack.spot (Nat.pow 17 3))))
     (Tropic.Lin.plus _ _ _ _ _ qq33 _ qq61) 0 (@Tropic.checked qq4 qq16 _ 17 rfl rfl) qq29 :) :); have qq64 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq63) qq29 :); have qq67 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro qq4 qq16 4 qq11 17 rfl rfl) _ _ (Tropic.spot_intro qq4 qq16 3 qq6 17 rfl rfl) (Classical.byContradiction qq63) qq29 (Tropic.Mag.twoMark qq4 (Scale.v g)) :); have qq69 := (fun (qq65 : Tropic.Cmp qq4 qq9 qq12 qq5) =>
     have qq66 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq16 1 qq5 17 rfl rfl) _ _ (Tropic.spot_intro qq4 qq16 4 qq11 17 rfl rfl) qq28 (Tropic.Step.cmp_z _ _ _ _ qq7) (@Tropic.Mag.forceMark qq4 qq16 _ _ _
     (Tropic.spot_intro qq4 qq16 0 qq12 17 rfl rfl) _ (@Tropic.Mag.plus qq4 qq16 _ _ qq37 _ (@Tropic.Mag.weak qq4 qq16 _ qq9 qq12 _ (Tropic.spot_intro qq4 qq16 0 qq12 17 rfl rfl) qq5 _ (Tropic.spot_intro qq4 qq16 1 qq5 17 rfl rfl) qq65 qq42
     (Tropic.Mag.twoMark qq4 (Scale.v g)))) (@Tropic.checked qq4 qq16 _ 17 rfl rfl)) :); have qq68 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq4 qq16 3 qq6 17 rfl rfl) _ _
     (Tropic.spot_intro qq4 qq16 1 qq5 17 rfl rfl) qq7 qq64 _ (Tropic.Mag.plus _ _ _ _ qq66 _ qq67) (@Tropic.checked qq4 qq16 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ qq68 :) :); have qq70 := (Tropic.Mag.weak _ _ _ qq9 _ _
     (Tropic.spot_intro qq4 qq16 0 qq12 17 rfl rfl) _ _ qq38 (Tropic.Step.cost_ub _ _ qq69) qq42 (Tropic.Mag.twoMark qq4 (Scale.v g)) :); have qq71 := (Tropic.Step.cmp_link _ qq9 _ _ (Tropic.Step.cost_ub _ _ qq69) qq42 :);
     have qq72 := (Tropic.Mag.weak _ _ _ _ _ _ qq38 _ _ (Tropic.spot_intro qq4 qq16 1 qq5 17 rfl rfl) (@Scale.R.mod g z) qq71 (Tropic.Mag.rootMark qq4 (Scale.v g)) :); have qq73 := (Tropic.Mag.plus _ _ _ _ qq37 _
     (Tropic.Mag.plus _ _ _ _ qq70 _ qq72) :); have qq74 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq4 qq16 0 qq12 17 rfl rfl) _ qq73 (@Tropic.checked qq4 qq16 _ 17 rfl rfl) :); have qq75 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro qq4 qq16 1 qq5 17 rfl rfl) _ _ (Tropic.spot_intro qq4 qq16 4 qq11 17 rfl rfl) qq28 (Tropic.Step.cmp_z _ _ _ _ qq7) qq74 :); have qq76 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 3 _ 17 rfl rfl) _ _
     (@Tropic.spot_intro _ _ 1 _ 17 rfl rfl) qq7 qq64 _ (Tropic.Mag.plus _ _ _ _ qq75 _ qq67) (@Tropic.checked qq4 qq16 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ qq76 :)
   exact Classical.byContradiction qq77)

set_option maxHeartbeats 4000000 in
theorem pack_exact (ha : g.Mod (hlog (hcard A))) {F : (A ⟶ᵢ I) → g.R} (hf : Legal F)
    (hp : ∀ σ f, F (hrotate σ f) = F f)
    (hs : ∀ p g h, F (hsplice p g h) + F (hsplice p h g) = F g + F h)
    (f : A ⟶ᵢ I) :
    F f = rexpect (HDist.unif A) (fun a => F (iconst A (f a))) := by
  have hL : PackLog (g.res g.v) A := by unfold PackLog; (set_option backward.isDefEq.respectTransparency false in
                                                         let q2 := Scale.R.val (Scale.res g (Scale.v g))
                                                         let q3 := hlog (hnatCast (hcard A))
                                                         have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                         let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                         let q7 := Tropic.Step.one q6
                                                         let q10 := Tropic.Step.two q6
                                                         let q11 := Tropic.Step.cost q6 (Scale.v g)
                                                         let q12 := Scale.v g - q2
                                                         let q13 : (Tropic.Basis q6) := { base := 9, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q12) (Tropic.fork q6 1 (fun h => q7) fun h => q11)) (Tropic.fork q6 4 (Tropic.fork q6 3
                                                           (fun h => Scale.v g) fun h => q3) (Tropic.fork q6 5 (fun h => q2) fun h => Tropic.Step.cost q6 q2)) }
                                                         have q14 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q13 1 q7 9 rfl rfl)
                                                         have q15 := Tropic.Mag.ofUnit _ _ q2 _ (Tropic.Mag.negUnit _ _ _ q14)
                                                         have q18 := fun (q16 : Tropic.Good q6 false false q11) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q16)
                                                         have q22 := Tropic.checked q6 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus
                                                           (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))))) 9 rfl rfl
                                                         have q35 := Tropic.spot_intro q6 q13 6 (Tropic.Step.cost q6 q2) 9 rfl rfl
                                                         have q36 := Tropic.Mag.marked q6 q13 q2 q2 (Tropic.Pack.spot (Nat.pow 9 6)) q35 (Tropic.Mag.rootMark q6 q2)
                                                         have q54 := fun (q1 : ¬Grow q2 q3 1) => have q8 := (Tropic.Step.cmp_link q6 (Scale.v g) q3 q7 ha (Tropic.Step.cmp_z q6 q2 q3 q7 q1) :); have q24 := (fun
                                                           (q9 : Tropic.Cmp q6 q10 q11 q7) => have q19 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q13 2 q11 9 rfl rfl) _ _ (Tropic.spot_intro q6 q13 1 q7 9 rfl rfl) q9 q18
                                                           (Tropic.Mag.twoMark q6 q2) :); have q20 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 2 q11 9 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q15 _ q19)
                                                           (@Tropic.checked q6 q13 _ 9 rfl rfl) :); have q21 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q13 4 q3 9 rfl rfl) _ _ (Tropic.spot_intro q6 q13 1 q7 9 rfl rfl) ha
                                                           (Tropic.Step.cmp_z q6 q2 q3 q7 q1) q20 :); have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q13 1 q7 9 rfl rfl) _ _
                                                           (Tropic.spot_intro q6 q13 4 q3 9 rfl rfl) q1 q8 _ q21 q22 :); (Tropic.Mag.finish _ _ q23 :) :); have q25 := (Tropic.Step.cmp_link _ q10 _ _ (Tropic.Step.cost_ub _ _ q24) q18 :);
                                                           have q26 := (Tropic.Mag.weak _ _ _ q10 _ _ (Tropic.spot_intro q6 q13 3 (Scale.v g) 9 rfl rfl) _ _ (Tropic.spot_intro q6 q13 2 q11 9 rfl rfl) (Tropic.Step.cost_lb q6 (Scale.v g)) q25
                                                           (Tropic.Mag.twoMark q6 (Scale.v g)) :); have q27 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ _ _ (@Tropic.spot_intro q6 _ 2 _ 9 rfl rfl)
                                                           (@Tropic.Mag.rootMark q6 _)) _ q26 :); have q28 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _
                                                           (@Tropic.spot_intro q6 _ 1 q7 9 rfl rfl))) _ q27 :); have q30 := (fun (q4 : ¬Tropic.Cmp q6 (Scale.v g) (Scale.v g) q7) => have q29 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                           (@Tropic.spot_intro q6 _ 1 q7 9 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 3 _ 9 rfl rfl) q4 q8 _ q28 (@Tropic.checked q6 q13 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ q29 :) :);
                                                           have q31 := (Tropic.Op.impApp _ _ (@Scale.res_approx g (Scale.v g)) (Classical.byContradiction q30) :); have q32 := (@Iff.mp _ (¬Tropic.Cmp q6 (Scale.v g) q7 q12)
                                                           (@Iff.refl _) q31 :); have q39 := (Tropic.Mag.weak _ _ _ q10 _ _ (Tropic.spot_intro q6 q13 2 q11 9 rfl rfl) _ _ (Tropic.spot_intro q6 q13 3 (Scale.v g) 9 rfl rfl)
                                                           (Tropic.Step.cost_ub _ _ q24) q18 (Tropic.Mag.twoMark q6 q2) :); have q45 := (fun (q34 : Tropic.Cmp q6 q10 (Scale.v g) q2) => have q37 := (Tropic.Mag.weak _ _ _ q10 _ _
                                                           (Tropic.spot_intro q6 q13 5 q2 9 rfl rfl) _ _ q35 (Tropic.Step.cost_lb q6 q2) (Tropic.Step.cmp_link _ _ _ _ q34 q25) (Tropic.Mag.twoMark q6 q2) :);
                                                           have q38 := (Tropic.Mag.plus q6 q13 q2 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6))) q36 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 6)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 9 5)))) q37 :); have q40 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q13 3 (Scale.v g) 9 rfl rfl) _ _ (Tropic.spot_intro q6 q13 5 q2 9 rfl rfl) q34 q25
                                                           (Tropic.Mag.twoMark q6 q2) :); have q41 := (Tropic.Mag.plus _ _ _ _ q38 _ (Tropic.Mag.plus _ _ _ _ q39 _ q40) :); have q42 := (Tropic.Mag.forceMark _ _ _ _ _
                                                           (Tropic.spot_intro q6 q13 2 q11 9 rfl rfl) _ q41 (@Tropic.checked q6 q13 _ 9 rfl rfl) :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q13 4 q3 9 rfl rfl) _ _
                                                           (Tropic.spot_intro q6 q13 1 q7 9 rfl rfl) ha (Tropic.Step.cmp_z q6 q2 q3 q7 q1) q42 :); have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q13 1 q7 9 rfl rfl) _ _
                                                           (Tropic.spot_intro q6 q13 4 q3 9 rfl rfl) q1 q8 _ q43 q22 :); (Tropic.Mag.finish _ _ q44 :) :); have q46 := (Tropic.Lin.ofSmall q6 q13 false (Scale.v g) true q2 (Tropic.Pack.spot
                                                           (Nat.pow 9 5)) (Tropic.spot_intro q6 q13 5 q2 9 rfl rfl) q45 :); have q51 := (fun (q33 : ¬Tropic.Cmp q6 q10 (Scale.v g) q12) => have q47 := (Tropic.Lin.ofSmall q6 q13 false
                                                           (Scale.v g) true q12 (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.spot_intro q6 q13 0 q12 9 rfl rfl) q33 :); have q48 := (Tropic.Lin.plus q6 q13 false (Scale.v g) (Tropic.Pack.swap
                                                           (Tropic.Pack.spot (Nat.pow 9 5))) q46 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))) q47 :); have q49 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q13 _ _ _
                                                           (@Tropic.Lin.radd q6 q13 q12 _ (@Tropic.spot_intro q6 q13 0 q12 9 rfl rfl) q2 _ (@Tropic.spot_intro q6 q13 5 q2 9 rfl rfl) _ _ (Tropic.spot_intro q6 q13 3 (Scale.v g) 9 rfl rfl)
                                                           (@Tropic.Op.subRow q6 _ q2))) _ q48 :); (Tropic.Lin.finish q6 q13 false (Scale.v g) true (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.spot_intro q6 q13 3 (Scale.v g) 9 rfl rfl)
                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))))
                                                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))) q49 0 (@Tropic.checked q6 q13 _ 9 rfl rfl) q25 :) :);
                                                           have q52 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q51) q25 :); have q53 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 9 rfl rfl) _ _
                                                           (@Tropic.spot_intro _ _ 1 _ 9 rfl rfl) q32 q52 _ (@Tropic.Mag.plus q6 q13 _ _ (@Tropic.Mag.plus q6 q13 _ _ (@Tropic.Mag.ofUnit q6 q13 _ _ (Tropic.Mag.negUnit _ _ _ q14)) _
                                                           (@Tropic.Mag.scaleLB q6 q13 _ _ _ (Tropic.spot_intro q6 q13 2 q11 9 rfl rfl))) _ (@Tropic.Mag.plus q6 q13 _ _ (@Tropic.Mag.weak q6 q13 _ q10 q11 _
                                                           (Tropic.spot_intro q6 q13 2 q11 9 rfl rfl) _ _ (Tropic.spot_intro q6 q13 3 (Scale.v g) 9 rfl rfl) (Tropic.Step.cost_ub _ _ q24) q18 (Tropic.Mag.twoMark q6 (Scale.v g))) _
                                                           (@Tropic.Mag.weak q6 q13 _ q10 _ _ (Tropic.spot_intro q6 q13 3 (Scale.v g) 9 rfl rfl) q12 _ (Tropic.spot_intro q6 q13 0 q12 9 rfl rfl) (Classical.byContradiction q51) q25
                                                           (Tropic.Mag.twoMark q6 (Scale.v g))))) (@Tropic.checked q6 q13 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ q53 :)
                                                         exact Classical.byContradiction q54)
  have h := pack hL hf (fun σ f => by rw [hp]; (set_option backward.isDefEq.respectTransparency false in
                                                have q2 := @Scale.instIsStrictOrderedRingR g
                                                let q3 : Tropic.Kit := { K := Scale.R g, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 }
                                                have q4 := Tropic.spot_intro q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => F f - F f) fun h => F f }) 0 (F f - F f) 5 rfl rfl
                                                have q5 := Tropic.spot_intro q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => F f - F f) fun h => F f }) 1 (F f) 5 rfl rfl
                                                have q6 := Tropic.Lin.radd _ _ _ _ q4 _ _ q5 _ _ q5 (Tropic.Op.subRow q3 (F f) (F f))
                                                have q7 := Tropic.Lin.ofZero _ _ false (F f - F f) _ (Tropic.Lin.rzNeg _ _ _ q6)
                                                let q9 := Tropic.Step.one q3
                                                have q13 := fun (q11 : Tropic.Good q3 false false q9) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q11)
                                                have q16 := fun (q1 : ¬AlmostEq (Scale.res g (Scale.v g)) (F f) (F f)) => have q10 := (fun (q8 : ¬Tropic.Cmp q3 (Scale.res g (Scale.v g)) q9 (F f - F f)) => q1 (@Iff.mpr _ _
                                                  (@Iff.refl _) q8) :); have q14 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q10) q13 :);
                                                  (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl) _ q7 0 (@Tropic.checked q3 _ _ 5 rfl rfl) q14 :)
                                                exact Classical.byContradiction q16))
    (fun p f h => by rw [hs]; (set_option backward.isDefEq.respectTransparency false in
                               let q2 := F f + F h
                               have q3 := @Scale.instIsStrictOrderedRingR g
                               let q4 : Tropic.Kit := { K := Scale.R g, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
                               have q5 := Tropic.spot_intro q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => q2 - q2) fun h => q2 }) 0 (q2 - q2) 5 rfl rfl
                               have q6 := Tropic.spot_intro q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => q2 - q2) fun h => q2 }) 1 q2 5 rfl rfl
                               have q7 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q6 (Tropic.Op.subRow q4 q2 q2)
                               have q8 := Tropic.Lin.ofZero _ _ false (q2 - q2) _ (Tropic.Lin.rzNeg _ _ _ q7)
                               let q10 := Tropic.Step.one q4
                               have q14 := fun (q12 : Tropic.Good q4 false false q10) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q12)
                               have q17 := fun (q1 : ¬AlmostEq (Scale.res g (Scale.v g)) q2 q2) => have q11 := (fun (q9 : ¬Tropic.Cmp q4 (Scale.res g (Scale.v g)) q10 (q2 - q2)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q9) :);
                                 have q15 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q11) q14 :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl) _ q8 0 (@Tropic.checked q4 _ _ 5 rfl rfl) q15 :)
                               exact Classical.byContradiction q17)) f
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 _
   let q2 := rexpect (HDist.unif A) fun a => F (iconst A (ieval f a))
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Step.one q5
   let q8 := Scale.R.val (Scale.res g (Scale.v g))
   let q9 := Scale.R.val q2
   let q10 := Tropic.Op.sub q5 (Scale.R.val (F f)) q9
   have q12 := fun (q7 : Tropic.Cmp q5 q8 q6 q10) => Iff.mp (@Iff.refl _) h (@Iff.mpr _ _ (@RTrop.grow g _ _ _) q7)
   let q14 := Tropic.Step.cost q5 (Scale.v g)
   have q15 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q16 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Scale.v g - q8) fun h => q6) (Tropic.fork q5 2 (fun h => q14) fun h => Scale.v g)) (Tropic.fork q5 5 (Tropic.fork q5 4
     (fun h => 2) fun h => Tropic.Op.sub q5 2 (Scale.v g)) (Tropic.fork q5 6 (fun h => q8) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 q8) fun h => q10))) }
   have q17 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q16 4 2 11 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q6 11 rfl rfl) _ _ (Tropic.Op.castRow q5 2)
   have q18 := Tropic.spot_intro q5 q16 5 (Tropic.Op.sub q5 2 (Scale.v g)) 11 rfl rfl
   have q19 := Tropic.spot_intro q5 q16 3 (Scale.v g) 11 rfl rfl
   have q20 := Tropic.Lin.radd _ _ _ _ q18 _ _ q19 _ _ (Tropic.spot_intro q5 q16 4 2 11 rfl rfl) (Tropic.Op.subRow q5 2 (Scale.v g))
   have q21 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q17 _ q20)
   have q22 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 2 (Scale.v g))) (Tropic.Op.leSub q5 2 (Scale.v g)) (Scale.two_le g)
   have q25 := fun (q13 : ¬Tropic.Promo q5 true q6 (Scale.v g)) => have q23 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q19 q13) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 5))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q18 q22) :); (Tropic.Lin.finish q5 q16 true q6 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q5 _ 1 q6 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                        (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                        (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q23) 1 (@Tropic.checked q5 q16 _ 11 rfl rfl)
                                                                        (Tropic.Step.pos_one q5) :)
   have q26 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q25)
   let q27 := Tropic.Step.two q5
   have q28 := Tropic.Step.cmp_link _ q27 _ _ q26 (Tropic.Step.cmp_z _ _ _ _ q12)
   have q29 := Tropic.Mag.weak _ _ _ q27 _ _ q19 _ _ (Tropic.spot_intro q5 q16 2 q14 11 rfl rfl) (Tropic.Step.cost_lb q5 (Scale.v g)) q28 (Tropic.Mag.twoMark q5 (Scale.v g))
   have q30 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 2 _ 11 rfl rfl) (@Tropic.Mag.rootMark q5 _)) _ q29
   have q31 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 1 q6 11 rfl rfl))) _ q30
   have q33 := fun (q3 : ¬Tropic.Cmp q5 (Scale.v g) (Scale.v g) q6) => have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 1 q6 11 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 3 _ 11 rfl rfl) q3
     (Tropic.Step.cmp_z _ _ _ _ q12) _ q31 (@Tropic.checked q5 q16 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q32 :)
   have q34 := Tropic.Op.impApp _ _ (@Scale.res_approx g (Scale.v g)) (Classical.byContradiction q33)
   have q35 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v g) q6 (Scale.v g - q8)) (@Iff.refl _) q34
   have q48 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q16 1 q6 11 rfl rfl)
   have q49 := Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.negUnit _ _ _ q48)
   have q52 := fun (q50 : Tropic.Good q5 false false q14) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q50)
   have q59 := Tropic.spot_intro q5 q16 7 (Tropic.Step.cost q5 q8) 11 rfl rfl
   have q60 := Tropic.Mag.marked _ _ _ _ _ q59 (Tropic.Mag.rootMark q5 q8)
   have q70 := Tropic.spot_intro q5 q16 0 (Scale.v g - q8) 11 rfl rfl
   have q73 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q25)
   have q77 := Tropic.Mag.ofUnit _ _ (Scale.v g) _ (Tropic.Mag.negUnit _ _ _ q48)
   have q78 := Tropic.Mag.scaleLB _ _ (Scale.v g) _ _ (Tropic.spot_intro q5 q16 2 q14 11 rfl rfl)
   have q80 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 1))) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))))) 11 rfl rfl
   have q82 := fun (q1 : ¬F f = q2) => have q40 := (fun (q38 : Tropic.Good q5 false false q10) => q1 (@Iff.mpr _ _ (@RTrop.eq g _ q2) (@Iff.mpr _ _ (@Tropic.Op.eqSub q5 _ q9) q38)) :); have q43 := (fun (q42 : Scale.R.val (F f) = q9) => q1
     (@Iff.mpr _ _ (@RTrop.eq g _ q2) q42) :); have q44 := (Tropic.Op.impApp _ _ (@Scale.R.gap g (F f) q2) (Iff.mpr (@Iff.refl _) q43) :); have q46 := (fun (q41 : ¬Tropic.Cmp q5 (Scale.v g) q6 q10) => @Iff.mp _ (¬¬Grow (Scale.v g) 1
     (Scale.R.val (F f) - q9)) (@Iff.refl _) q44 (@Iff.mpr _ _ (@Iff.refl _) q41) :); have q57 := (fun (q47 : Tropic.Cmp q5 q27 q14 q6) => have q53 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 2 q14 11 rfl rfl) _ _
     (Tropic.spot_intro q5 q16 1 q6 11 rfl rfl) q47 q52 (Tropic.Mag.twoMark q5 q8) :); have q54 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q16 2 q14 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q49 _ q53)
     (@Tropic.checked q5 q16 _ 11 rfl rfl) :); have q55 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 1 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q16 8 q10 11 rfl rfl) (Classical.byContradiction q46)
     (Tropic.Step.cmp_z _ _ _ _ q12) q54 :); have q56 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 8 q10 11 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q6 11 rfl rfl) q12 q40 _ q55 (@Tropic.checked q5 q16 _ 11 rfl rfl) :);
     (Tropic.Mag.finish _ _ q56 :) :); have q58 := (Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q5 q16 2 q14 11 rfl rfl) _ _ q19 (Tropic.Step.cost_ub _ _ q57) q52 (Tropic.Mag.twoMark q5 q8) :); have q68 := (fun
     (q37 : Tropic.Promo q5 true (Scale.v g) q8) => have q61 := (Tropic.Step.cmp_link _ q27 _ _ (Tropic.Step.promo_cmp _ _ _ _ q37) q28 :); have q62 := (Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q5 q16 6 q8 11 rfl rfl) _ _ q59
     (Tropic.Step.cost_lb q5 q8) q61 (Tropic.Mag.twoMark q5 q8) :); have q63 := (Tropic.Mag.weak _ _ _ q27 _ _ q19 _ _ (Tropic.spot_intro q5 q16 6 q8 11 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q37) q28 (Tropic.Mag.twoMark q5 q8) :);
     have q64 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q58 _ q60) _ (Tropic.Mag.plus _ _ _ _ q62 _ q63) :); have q65 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q16 2 q14 11 rfl rfl) _ q64
     (@Tropic.checked q5 q16 _ 11 rfl rfl) :); have q66 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 1 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q16 8 q10 11 rfl rfl) (Classical.byContradiction q46)
     (Tropic.Step.cmp_z _ _ _ _ q12) q65 :); have q67 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 8 q10 11 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q6 11 rfl rfl) q12 q40 _ q66 (@Tropic.checked q5 q16 _ 11 rfl rfl) :);
     (Tropic.Mag.finish _ _ q67 :) :); have q69 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q16 6 q8 11 rfl rfl) q68 :); have q75 := (fun (q36 : ¬Tropic.Promo q5 true (Scale.v g) (Scale.v g - q8)) =>
     have q71 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) q69 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q70 q36) :); have q72 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero q5 q16 _ _ _ (@Tropic.Lin.radd q5 q16 _ _ (@Tropic.spot_intro q5 q16 0 _ 11 rfl rfl) q8 _ (@Tropic.spot_intro q5 q16 6 q8 11 rfl rfl) _ _ q19 (@Tropic.Op.subRow q5 _ q8))) _ q71 :); (Tropic.Lin.finish q5 q16 true
     (Scale.v g) true (Tropic.Pack.spot (Nat.pow 11 3)) q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) q72 0 (@Tropic.checked q5 q16 _ 11 rfl rfl) q73 :) :); have q76 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q75) :); have q79 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q77 _ q78) _ (@Tropic.Mag.plus q5 q16 _ _ (@Tropic.Mag.weak q5 q16 _ q27 q14 _ (Tropic.spot_intro q5 q16 2 q14 11 rfl rfl) _ _ q19
     (Tropic.Step.cost_ub _ _ q57) q52 (Tropic.Mag.twoMark q5 (Scale.v g))) _ (@Tropic.Mag.weak q5 q16 _ q27 _ _ q19 _ _ q70 q76 q28 (Tropic.Mag.twoMark q5 (Scale.v g)))) :); have q81 := (Tropic.Mag.forceOut _ _ _ _ _ _ q70 _ _
     (Tropic.spot_intro q5 q16 1 q6 11 rfl rfl) q35 (Tropic.Step.cmp_link _ q27 _ _ q76 q28) _ q79 q80 :); (Tropic.Mag.finish _ _ q81 :)
   exact Classical.byContradiction q82)

end OAI.NumberTheory.RankCircuits.Pas
