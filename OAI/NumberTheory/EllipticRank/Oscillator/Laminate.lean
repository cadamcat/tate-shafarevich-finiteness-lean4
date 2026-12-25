-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.Grid.Permute

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.NF
open NSA Classical
set_option synthInstance.maxSize 4096

variable (k : NF) {I : Obj.{0}}

def panelMask (p : IPred I) : k.mat I I :=
  Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × StationField) × ((delta% (delta% ρ.1).2) → Prop)) (fun ρ => Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2).K) (fun ρ =>
    Matrix.diagonal fun i => if (delta% ρ.2) i then 1 else 0) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ => (delta% (delta% ρ.1).2) → Prop) (IPred I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
    StationField) (fixed StationField) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) k) p) (mat k I I) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q4 (@Transfer.tr_std q1 Type Prop) :);
         have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q21 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → Prop) (q9 : Rep q7.stage p q8) => have q12 := (Transfer.Prog.models_push _
         (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _
         (fun i => q2 (q7.run i)) q12 (Rep.reidx q3 q7) :); have q19 := (fun (q10 : ShelfModel.Sample → StationField) (q11 : Rep q7.stage k q10) => have q13 := (Transfer.Prog.models_push _ (fun ρ => StationField)
         (fixed StationField) _ k _ q10 q12 q11 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) (IPred I) _ p _ q8 q13 q9 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => StationField)
         (fixed StationField) _ k _ q10 q15 q11 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q16 :); have q18 := (@Transfer.Prog.fits q7.stage
         ((ρ : (_ : (_ : PUnit.{1}) × Type) × StationField) × (ρ.1.2 → Prop)) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (fun ρ => Matrix.diagonal fun i => if ρ.2 i then 1 else 0) (Transfer.Prog.push
         ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ => ρ.1.2 → Prop) (IPred I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
         (GermKit.U.standard Type) Transfer.Prog.empty I) k) p) (mat k I I) (fun i => ⟨⟨⟨PUnit.unit, q2 (q7.run i)⟩, q10 i⟩, q8 i⟩) q14 q17 :); (Transfer.doneBase q7.stage _ q18 :) :); (Transfer.dischargeFixed _ _ _ _ _
         (@Transfer.tr_std q7.stage (Type 1) StationField) q19 :) :); (Transfer.discharge _ _ (IPred I) _ _ q6 q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q22 :)
       exact Transfer.doneClose _ _ q24))

theorem ok_panelMask (p : IPred I) : OK (k.panelMask p) := by
  (suffices q0 : ∀ (k : StationField) {I : Type} (p : I → Prop), Integral (K := k.K) (ι := I) (Matrix.diagonal fun (i : I) => if p i then OfNat.ofNat (nat_lit 1) else OfNat.ofNat (nat_lit 0)) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q38 := fun (q15 : ShelfModel.Stage) => have q36 := (fun (q16 : ShelfModel.Sample → Type) (q17 : Rep q15 I q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q16
        (@Transfer.Prog.models_empty q15) q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q18 (@Transfer.tr_std q15 Type Prop) :);
        have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :); have q35 := (fun (q21 : Reidx q15) (q22 : (i : ShelfModel.Sample) → q16 (q21.run i) → Prop) (q23 : Rep q21.stage p q22) =>
        have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q16 (q21.run i)) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx q17 q21) :); have q29 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ I _ (fun i => q16 (q21.run i)) q26 (Rep.reidx q17 q21) :); have q33 := (fun (q24 : ShelfModel.Sample → StationField) (q25 : Rep q21.stage k q24) => have q27 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) (fixed StationField) _ k _ q24 q26 q25 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) (IPred I) _ p _ q22 q27 q23 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ k _ q24 q29 q25 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q30 :); have q32 := (@Transfer.Prog.fits q21.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × StationField) × (ρ.1.2 → Prop)) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (fun ρ => Matrix.diagonal fun i => if ρ.2 i then 1 else 0) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ => ρ.1.2 → Prop) (IPred I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty I) k) p) (mat k I I) (fun i => ⟨⟨⟨PUnit.unit, q16 (q21.run i)⟩, q24 i⟩, q22 i⟩) q28 q31 :); (Transfer.doneBase q21.stage _ q32 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q21.stage (Type 1) StationField) q33 :) :); (Transfer.discharge _ _ (IPred I) _ _ q20 q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15 (Type 1) Type) q36 :)
      have q51 := fun (q1 : ShelfModel.Stage) => have q49 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 k q2) => have q47 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 I q4) => have q6 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ I _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q6
        (@Transfer.tr_std q1 Type Prop) :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q46 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q4 (q9.run i) → Prop) (q11 : Rep q9.stage p q10) =>
        have q12 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ I _ (fun i => q4 (q9.run i)) q12 (Rep.reidx q5 q9) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q4 (q9.run i)) q13 (Rep.reidx q5 q9) :);
        have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q38) _ (@Transfer.Prog.models_push _ _ _ _ _ p _ q10 (@Transfer.Prog.models_push _ _ _ _ _ k _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _
        (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q5 q9)) (Rep.reidx q3 q9)) q11) :); have q40 := (@Transfer.Prog.models_push q9.stage ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K)
        (mat k I I) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty k) I) I) (panelMask k p) (fun i => ⟨⟨⟨PUnit.unit, q2 (q9.run i)⟩, q4 (q9.run i)⟩, q4 (q9.run i)⟩) (fun i => Matrix.diagonal fun i_1 =>
        if q10 i i_1 then 1 else 0) q14 q39 :); have q41 := (Transfer.Prog.tr_readProp _ (fun ρ => Integral ρ.2) _ _ q40 :); have q44 := (fun (q42 : ShelfModel.Sample) => @q0 (q2 (q9.run q42)) (q4 (q9.run q42)) (q10 q42) :);
        (Transfer.doneBase q9.stage _ (Transfer.finish (OK (panelMask k p)) _ q41 q44) :) :); (Transfer.discharge _ _ (IPred I) _ _ q8 q46 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q47 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q49 :)
      exact Transfer.doneClose _ _ q51); clear k I ok_panelMask p; intro k I p)
  intro i j; by_cases h : i = j
  · subst j; rw [Matrix.diagonal_apply_eq]; split
    · exact isIntegral_one
    · exact isIntegral_zero
  · rw [Matrix.diagonal_apply_ne _ h]; exact isIntegral_zero

variable [hf : HFinite I]

theorem ht_panelMask (p : IPred I) : ht (k.panelMask p) = 0 := by
  (suffices q0 : ∀ {I : Type} [hf : Finite I] (k : StationField) (p : I → Prop), rowHt (K := k.K) (ι := I) (Matrix.diagonal fun (i : I) => if p i then OfNat.ofNat (nat_lit 1) else OfNat.ofNat (nat_lit 0)) = OfNat.ofNat (nat_lit 0) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q41 := fun (q18 : ShelfModel.Stage) => have q39 := (fun (q19 : ShelfModel.Sample → Type) (q20 : Rep q18 I q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q19
        (@Transfer.Prog.models_empty q18) q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q21 (@Transfer.tr_std q18 Type Prop) :);
        have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q22 :); have q38 := (fun (q24 : Reidx q18) (q25 : (i : ShelfModel.Sample) → q19 (q24.run i) → Prop) (q26 : Rep q24.stage p q25) =>
        have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q19 (q24.run i)) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx q20 q24) :); have q32 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ I _ (fun i => q19 (q24.run i)) q29 (Rep.reidx q20 q24) :); have q36 := (fun (q27 : ShelfModel.Sample → StationField) (q28 : Rep q24.stage k q27) => have q30 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) (fixed StationField) _ k _ q27 q29 q28 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) (IPred I) _ p _ q25 q30 q26 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ k _ q27 q32 q28 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q33 :); have q35 := (@Transfer.Prog.fits q24.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × StationField) × (ρ.1.2 → Prop)) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (fun ρ => Matrix.diagonal fun i => if ρ.2 i then 1 else 0) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ => ρ.1.2 → Prop) (IPred I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty I) k) p) (mat k I I) (fun i => ⟨⟨⟨PUnit.unit, q19 (q24.run i)⟩, q27 i⟩, q25 i⟩) q31 q34 :); (Transfer.doneBase q24.stage _ q35 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q24.stage (Type 1) StationField) q36 :) :); (Transfer.discharge _ _ (IPred I) _ _ q23 q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 (Type 1) Type) q39 :)
      have q56 := fun (q1 : ShelfModel.Stage) => have q54 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q4 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q53 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i =>
        Prop) q9 (@Transfer.tr_std q5.stage Type Prop) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :); have q51 := (fun (q7 : ShelfModel.Sample → StationField) (q8 : Rep q5.stage k q7) => have q50 := (fun
        (q12 : Reidx q5.stage) (q13 : (i : ShelfModel.Sample) → q2 (q5.run (q12.run i)) → Prop) (q14 : Rep q12.stage p q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ (fun i => q7
        (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q8 q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run (q12.run i))) q15 (Rep.reidx
        (Rep.reidx q3 q5) q12) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run (q12.run i))) q16 (Rep.reidx (Rep.reidx q3 q5) q12) :);
        have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q41) _ (@Transfer.Prog.models_push _ _ _ _ _ p _ q13 (@Transfer.Prog.models_push _ _ _ _ _ k _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _
        (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q5) q12)) (Rep.reidx q8 q12)) q14) :); have q43 := (@Transfer.Prog.models_push q12.stage ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) (fun ρ =>
        Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) (mat k I I) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty k) I) I) (panelMask k p) (fun i => ⟨⟨⟨PUnit.unit, q7 (q12.run i)⟩, q2 (q5.run (q12.run i))⟩, q2 (q5.run
        (q12.run i))⟩) (fun i => Matrix.diagonal fun i_1 => if q13 i i_1 then 1 else 0) q17 q42 :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (@ht._proof_1 k I I (panelMask k p)) _ q43 :); have q45 := (Transfer.tr_eq _ _ (ht
        (panelMask k p)) _ _ _ q44 (@Transfer.tr_std q12.stage ℝ 0) :); have q48 := (fun (q46 : ShelfModel.Sample) => @q0 _ (q6 (q12.run q46)) (q7 (q12.run q46)) (q13 q46) :); (Transfer.doneBase q12.stage _
        (Transfer.finish _ _ q45 q48) :) :); (Transfer.discharge _ _ (IPred I) _ _ q11 q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5.stage (Type 1) StationField) q51 :) :);
        (Transfer.dischargeProof _ _ _ hf _ q4 q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q54 :)
      exact Transfer.doneClose _ _ q56); clear k I hf ht_panelMask p; intro I hf k p)
  let := Fintype.ofFinite I
  refine le_antisymm (rowHt_le.mpr ⟨le_rfl, fun φ i => ?_⟩) (rowHt_nonneg _)
  by_cases h : p i <;> simp [Matrix.diagonal_apply,apply_ite,h]

theorem price_panelMask (p : IPred I) : price (k.panelMask p) = 0 := by
  have ok := k.ok_panelMask p
  have clr : Clears (k.panelMask p) 1 (ht (k.panelMask p)) := by
    (suffices q0 : ∀ {x6 : Type}, ∀ [x7 : Finite x6], ∀ (x8 : StationField), ∀ (x9 : x6 → Prop), (@Integral x8.K x6 x6 _ (Matrix.diagonal fun i => if x9 i then 1 else 0)) → @Clear x8.K x6 x6 _ (Matrix.diagonal fun i =>
       if x9 i then 1 else 0) 1 (@rowHt x8.K x6 x6 _ (Matrix.diagonal fun i => if x9 i then 1 else 0)) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q41 := fun (q18 : ShelfModel.Stage) => have q39 := (fun (q19 : ShelfModel.Sample → Type) (q20 : Rep q18 I q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q19
          (@Transfer.Prog.models_empty q18) q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q21 (@Transfer.tr_std q18 Type Prop) :);
          have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q22 :); have q38 := (fun (q24 : Reidx q18) (q25 : (i : ShelfModel.Sample) → q19 (q24.run i) → Prop) (q26 : Rep q24.stage p q25) =>
          have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q19 (q24.run i)) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx q20 q24) :); have q32 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) (GermKit.U.standard Type) _ I _ (fun i => q19 (q24.run i)) q29 (Rep.reidx q20 q24) :); have q36 := (fun (q27 : ShelfModel.Sample → StationField) (q28 : Rep q24.stage k q27) => have q30 := (Transfer.Prog.models_push _
          (fun ρ => StationField) (fixed StationField) _ k _ q27 q29 q28 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) (IPred I) _ p _ q25 q30 q26 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => StationField)
          (fixed StationField) _ k _ q27 q32 q28 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q33 :); have q35 := (@Transfer.Prog.fits q24.stage
          ((ρ : (_ : (_ : PUnit.{1}) × Type) × StationField) × (ρ.1.2 → Prop)) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (fun ρ => Matrix.diagonal fun i => if ρ.2 i then 1 else 0) (Transfer.Prog.push
          ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ => ρ.1.2 → Prop) (IPred I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
          (GermKit.U.standard Type) Transfer.Prog.empty I) k) p) (mat k I I) (fun i => ⟨⟨⟨PUnit.unit, q19 (q24.run i)⟩, q27 i⟩, q25 i⟩) q31 q34 :); (Transfer.doneBase q24.stage _ q35 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q24.stage (Type 1) StationField) q36 :) :); (Transfer.discharge _ _ (IPred I) _ _ q23 q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 (Type 1) Type) q39 :)
        let q43 := panelMask k p
        have q68 := fun (q1 : ShelfModel.Stage) => have q66 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q4 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
          (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q65 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i =>
          Prop) q9 (@Transfer.tr_std q5.stage Type Prop) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :); have q63 := (fun (q7 : ShelfModel.Sample → StationField) (q8 : Rep q5.stage k q7) => have q62 := (fun
          (q12 : Reidx q5.stage) (q13 : (i : ShelfModel.Sample) → q2 (q5.run (q12.run i)) → Prop) (q14 : Rep q12.stage p q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ (fun i => q7
          (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q8 q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run (q12.run i))) q15 (Rep.reidx
          (Rep.reidx q3 q5) q12) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run (q12.run i))) q16 (Rep.reidx (Rep.reidx q3 q5) q12) :);
          have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q41) _ (@Transfer.Prog.models_push _ _ _ _ _ p _ q13 (@Transfer.Prog.models_push _ _ _ _ _ k _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _
          (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q5) q12)) (Rep.reidx q8 q12)) q14) :); have q44 := (@Transfer.Prog.models_push q12.stage ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) (fun ρ =>
          Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) (mat k I I) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type)
          (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty k) I) I) q43 (fun i => ⟨⟨⟨PUnit.unit, q7 (q12.run i)⟩, q2 (q5.run (q12.run i))⟩, q2 (q5.run (q12.run i))⟩)
          (fun i => Matrix.diagonal fun i_1 => if q13 i i_1 then 1 else 0) q17 q42 :); have q45 := (Transfer.Prog.tr_readProp _ (fun ρ => Integral ρ.2) _ _ q44 :); have q61 := (fun (q46 : Reidx q12.stage)
          (q47 : ∀ (i : ShelfModel.Sample), Integral (K := (q7 (q12.run (q46.run i))).K) (ι := q2 (q5.run (q12.run (q46.run i)))) (Matrix.diagonal fun (i_1 : q2 (q5.run (q12.run (q46.run i)))) => if q13 (q46.run i) i_1 then OfNat.ofNat
          (nat_lit 1) else OfNat.ofNat (nat_lit 0))) => have q48 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ (fun i => q7 (q12.run (q46.run i))) (@Transfer.Prog.models_empty q46.stage) (Rep.reidx
          (Rep.reidx q8 q12) q46) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run (q12.run (q46.run i)))) q48 (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q46) :);
          have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run (q12.run (q46.run i)))) q49 (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q46) :);
          have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q41) _ (@Transfer.Prog.models_push _ _ _ _ _ p _ _ (@Transfer.Prog.models_push _ _ _ _ _ k _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _
          (@Transfer.Prog.models_empty q46.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q46)) (Rep.reidx (Rep.reidx q8 q12) q46)) (@Rep.reidx _ _ _ p q13 q14 q46)) :); have q52 := (@Transfer.Prog.models_push q46.stage
          ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) (mat k I I) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Type) (GermKit.U.standard Type)
          (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty k) I) I) q43 (fun i => ⟨⟨⟨PUnit.unit, q7
          (q12.run (q46.run i))⟩, q2 (q5.run (q12.run (q46.run i)))⟩, q2 (q5.run (q12.run (q46.run i)))⟩) (fun i => Matrix.diagonal fun i_1 => if q13 (q46.run i) i_1 then 1 else 0) q50 q51 :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _
          (instOneElK._proof_1 k) _ q48 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2.K) (K k) _ 1 _ (fun i => 1) q52 q53 :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (@ht._proof_1 k I I q43) _ q52 :);
          have q56 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (ht q43) _ (fun (i : ShelfModel.Sample) => rowHt (K := (q7 (q12.run (q46.run i))).K) (ι := q2 (q5.run (q12.run (q46.run i)))) (Matrix.diagonal fun (i_1 : q2 (q5.run
          (q12.run (q46.run i)))) => if q13 (q46.run i) i_1 then OfNat.ofNat (nat_lit 1) else OfNat.ofNat (nat_lit 0))) q54 q55 :); have q57 := (Transfer.Prog.tr_readProp _ (fun ρ => Clear ρ.1.1.2 ρ.1.2 ρ.2) _ _ q56 :); have q59 := (fun
          (q58 : ShelfModel.Sample) => @q0 _ (q6 (q12.run (q46.run q58))) _ _ (q47 q58) :); have q60 := (Transfer.finish (Clears q43 1 (ht q43)) _ q57 q59 :); (Transfer.doneBase q46.stage _ q60 :) :);
          (Transfer.dischargeProof _ _ _ ok _ q45 q61 :) :); (Transfer.discharge _ _ (IPred I) _ _ q11 q62 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5.stage (Type 1) StationField) q63 :) :);
          (Transfer.dischargeProof _ _ _ hf _ q4 q65 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q66 :)
        exact Transfer.doneClose _ _ q68); clear k I hf price_panelMask p ok; intro I hf k p ok); exact ok.clear
  exact le_antisymm (clr.price.trans_eq (k.ht_panelMask p))
    (by (suffices q0 : ∀ {x7 : Type}, ∀ [x8 : Finite x7], ∀ (x9 : StationField), ∀ (x10 : x7 → Prop), @LE.le ℝ Real.partialOrder.toLE 0 (@rowPrice x9.K x7 x7 _ (Matrix.diagonal fun i => if x10 i then 1 else 0)) from (by
            set_option backward.isDefEq.respectTransparency false in
            have q42 := fun (q19 : ShelfModel.Stage) => have q40 := (fun (q20 : ShelfModel.Sample → Type) (q21 : Rep q19 I q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q20
              (@Transfer.Prog.models_empty q19) q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q22 (@Transfer.tr_std q19 Type Prop) :);
              have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q23 :); have q39 := (fun (q25 : Reidx q19) (q26 : (i : ShelfModel.Sample) → q20 (q25.run i) → Prop) (q27 : Rep q25.stage p q26) =>
              have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q20 (q25.run i)) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx q21 q25) :); have q33 := (Transfer.Prog.models_push _
              (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q20 (q25.run i)) q30 (Rep.reidx q21 q25) :); have q37 := (fun (q28 : ShelfModel.Sample → StationField) (q29 : Rep q25.stage k q28) =>
              have q31 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ q28 q30 q29 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) (IPred I) _ p _ q26 q31 q27 :);
              have q34 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ q28 q33 q29 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q34 :);
              have q36 := (@Transfer.Prog.fits q25.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × StationField) × (ρ.1.2 → Prop)) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (fun ρ => Matrix.diagonal fun i => if ρ.2 i then 1 else 0)
              (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ => ρ.1.2 → Prop) (IPred I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => StationField) (fixed StationField)
              (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) k) p) (mat k I I) (fun i => ⟨⟨⟨PUnit.unit, q20 (q25.run i)⟩, q28 i⟩, q26 i⟩) q32 q35 :); (Transfer.doneBase q25.stage _ q36 :) :);
              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25.stage (Type 1) StationField) q37 :) :); (Transfer.discharge _ _ (IPred I) _ _ q24 q39 :) :);
              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 (Type 1) Type) q40 :)
            have q58 := fun (q1 : ShelfModel.Stage) => have q56 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q4 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
              (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q55 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type)
              (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _
              (fun i => Prop) q9 (@Transfer.tr_std q5.stage Type Prop) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :); have q53 := (fun (q7 : ShelfModel.Sample → StationField) (q8 : Rep q5.stage k q7) =>
              have q52 := (fun (q12 : Reidx q5.stage) (q13 : (i : ShelfModel.Sample) → q2 (q5.run (q12.run i)) → Prop) (q14 : Rep q12.stage p q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0)
              (@Transfer.Prog.models_empty q12.stage) (@Transfer.tr_std q12.stage ℝ 0) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ (fun i => q7 (q12.run i))
              (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q8 q12) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run (q12.run i))) q16 (Rep.reidx
              (Rep.reidx q3 q5) q12) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run (q12.run i))) q17 (Rep.reidx (Rep.reidx q3 q5) q12) :);
              have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q42) _ (@Transfer.Prog.models_push _ _ _ _ _ p _ q13 (@Transfer.Prog.models_push _ _ _ _ _ k _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _
              (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q5) q12)) (Rep.reidx q8 q12)) q14) :); have q44 := (@Transfer.Prog.models_push q12.stage ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) (fun ρ =>
              Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) (mat k I I) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type)
              (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty k) I) I) (panelMask k p) (fun i => ⟨⟨⟨PUnit.unit, q7 (q12.run i)⟩, q2 (q5.run (q12.run i))⟩, q2 (q5.run
              (q12.run i))⟩) (fun i => Matrix.diagonal fun i_1 => if q13 i i_1 then 1 else 0) q18 q43 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (@price._proof_1 k I I (panelMask k p)) _ q44 :);
              have q46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (price (panelMask k p)) _ (fun (i : ShelfModel.Sample) => rowPrice (K := (q7 (q12.run i)).K) (ι := q2 (q5.run (q12.run i))) (Matrix.diagonal fun (i_1 : q2
              (q5.run (q12.run i))) => if q13 i i_1 then OfNat.ofNat (nat_lit 1) else OfNat.ofNat (nat_lit 0))) q15 q45 :); have q47 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q46 :); have q50 := (fun
              (q48 : ShelfModel.Sample) => @q0 _ (q6 (q12.run q48)) (q7 (q12.run q48)) (q13 q48) :); (Transfer.doneBase q12.stage _ (Transfer.finish _ _ q47 q50) :) :); (Transfer.discharge _ _ (IPred I) _ _ q11 q52 :) :);
              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5.stage (Type 1) StationField) q53 :) :); (Transfer.dischargeProof _ _ _ hf _ q4 q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q56 :)
            exact Transfer.doneClose _ _ q58); clear k I hf price_panelMask p ok clr; intro I hf k p); exact rowPrice_nonneg _)

end OAI.NumberTheory.RankCircuits.Square.NF
