-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.Square.Fields

/-! Internal clearing certificate. See Square/RowPrice. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square.NF

open NSA

variable {k : NF} {I J : Obj}

def Clears (A : k.mat I J) (b : k.K) (r : ℝˢ) : Prop :=
  Transfer.Prog.readProp ((_ : (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type _) × Type _) × Matrix (delta% (delta% ρ.1).2) (delta% ρ.2)
    (delta% (delta% (delta% ρ.1).1).2).K) × (delta% (delta% (delta% (delta% ρ.1).1).1).2).K) × ℝ) (fun ρ => Clear (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
    ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type _) × Type _) × Matrix (delta% (delta% ρ.1).2) (delta% ρ.2) (delta% (delta% (delta% ρ.1).1).2).K) × (delta% (delta% (delta% (delta% ρ.1).1).1).2).K) (fun ρ => ℝ) (fixed ℝ)
    (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type _) × Type _) × Matrix (delta% (delta% ρ.1).2) (delta% ρ.2) (delta% (delta% (delta% ρ.1).1).2).K) (fun ρ => (delta% (delta% (delta% (delta% ρ.1).1).1).2).K) (K k)
    (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type _) × Type _) (fun ρ => Matrix (delta% (delta% ρ.1).2) (delta% ρ.2) (delta% (delta% (delta% ρ.1).1).2).K) (mat k I J) (Transfer.Prog.push
    ((_ : (_ : PUnit.{1}) × StationField) × Type _) (fun ρ => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push PUnit.{1} (fun ρ =>
    StationField) (fixed StationField) Transfer.Prog.empty k) I) J) A) b) r)

variable {A : k.mat I J} {b : k.K} {r : ℝˢ}

theorem Clears.ne (h : Clears A b r) : b ≠ 0 := by
  (suffices q0 : ∀ {k : StationField} {I : Type u_1} {J : Type u_2} {A : Matrix I J k.K} {b : k.K} {r : ℝ}, Clear A b r → ¬b = 0 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q46 := fun (q1 : ShelfModel.Stage) => have q44 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 k q2) => have q42 := (fun (q4 : ShelfModel.Sample → Type u_1) (q5 : Rep q1 I q4) =>
        have q8 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q40 := (fun (q6 : ShelfModel.Sample → Type u_2) (q7 : Rep q1 J q6) =>
        have q9 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ q6 q8 q7 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ q2 q9 q3 :);
        have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q10 :); have q39 := (fun (q12 : Reidx q1) (q13 : (i : ShelfModel.Sample) → Matrix (q4 (q12.run i)) (q6 (q12.run i)) (q2 (q12.run i)).K)
        (q14 : Rep q12.stage A q13) => have q37 := (fun (q15 : Reidx q12.stage) (q16 : (i : ShelfModel.Sample) → (q2 (q12.run (q15.run i))).K) (q17 : Rep q15.stage b q16) => have q20 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ k _ (fun i => q2 (q12.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q12) q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
        (Type u_1)) _ I _ (fun i => q4 (q12.run (q15.run i))) q20 (Rep.reidx (Rep.reidx q5 q12) q15) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => q6 (q12.run
        (q15.run i))) q21 (Rep.reidx (Rep.reidx q7 q12) q15) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) (mat k I J) _ A _ (fun i => q13 (q15.run i)) q22 (@Rep.reidx _ _ _ A q13 q14 q15) :);
        have q24 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2.K) (K k) _ b _ q16 q23 q17 :); have q35 := (fun (q18 : ShelfModel.Sample → ℝ) (q19 : Rep q15.stage r q18) => have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ r _ q18 q24 q19 :); have q26 := (Transfer.Prog.tr_readProp _ (fun ρ => Clear ρ.1.1.2 ρ.1.2 ρ.2) _ _ q25 :); have q34 := (fun (q27 : Reidx q15.stage) (q28 : ∀ (i : ShelfModel.Sample), Clear (q13 (q15.run (q27.run i)))
        (q16 (q27.run i)) (q18 (q27.run i))) => have q29 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ (fun i => q2 (q12.run (q15.run (q27.run i)))) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx
        (Rep.reidx (Rep.reidx q3 q12) q15) q27) :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (instZeroElK._proof_1 k) _ q29 :); have q31 := (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx q17 q27) q30 :); have q33 := (Transfer.finish _ _
        (Transfer.tr_not _ _ q31) (fun (q32 : ShelfModel.Sample) => q0 (q28 q32)) :); (Transfer.doneBase q27.stage _ q33 :) :); (Transfer.dischargeProof _ _ _ h _ q26 q34 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q15.stage Type ℝ) q35 :) :); (Transfer.discharge _ _ (K k) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ k _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx q1 _ _ k q2 q3 q12))) q37 :) :); (Transfer.discharge _ _ (mat k I J) _ _ q11 q39 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_2 + 1)) (Type u_2)) q40 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q44 :)
      exact Transfer.doneClose _ _ q46); clear k I J A b r ne h; intro k I J A b r h)
  exact h.ne

theorem Clears.whole (h : Clears A b r) : Whole b := by
  (suffices q0 : ∀ {k : StationField} {I : Type u_1} {J : Type u_2} {A : Matrix I J k.K} {b : k.K} {r : ℝ}, Clear A b r → IsIntegral ℤ b from (by
      set_option backward.isDefEq.respectTransparency false in
      have q46 := fun (q1 : ShelfModel.Stage) => have q44 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 k q2) => have q42 := (fun (q4 : ShelfModel.Sample → Type u_1) (q5 : Rep q1 I q4) =>
        have q8 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q40 := (fun (q6 : ShelfModel.Sample → Type u_2) (q7 : Rep q1 J q6) =>
        have q9 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ q6 q8 q7 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ q2 q9 q3 :);
        have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q10 :); have q39 := (fun (q12 : Reidx q1) (q13 : (i : ShelfModel.Sample) → Matrix (q4 (q12.run i)) (q6 (q12.run i)) (q2 (q12.run i)).K)
        (q14 : Rep q12.stage A q13) => have q37 := (fun (q15 : Reidx q12.stage) (q16 : (i : ShelfModel.Sample) → (q2 (q12.run (q15.run i))).K) (q17 : Rep q15.stage b q16) => have q20 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ k _ (fun i => q2 (q12.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q12) q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
        (Type u_1)) _ I _ (fun i => q4 (q12.run (q15.run i))) q20 (Rep.reidx (Rep.reidx q5 q12) q15) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => q6 (q12.run
        (q15.run i))) q21 (Rep.reidx (Rep.reidx q7 q12) q15) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) (mat k I J) _ A _ (fun i => q13 (q15.run i)) q22 (@Rep.reidx _ _ _ A q13 q14 q15) :);
        have q24 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2.K) (K k) _ b _ q16 q23 q17 :); have q35 := (fun (q18 : ShelfModel.Sample → ℝ) (q19 : Rep q15.stage r q18) => have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ r _ q18 q24 q19 :); have q26 := (Transfer.Prog.tr_readProp _ (fun ρ => Clear ρ.1.1.2 ρ.1.2 ρ.2) _ _ q25 :); have q34 := (fun (q27 : Reidx q15.stage) (q28 : ∀ (i : ShelfModel.Sample), Clear (q13 (q15.run (q27.run i)))
        (q16 (q27.run i)) (q18 (q27.run i))) => have q29 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ (fun i => q2 (q12.run (q15.run (q27.run i)))) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx
        (Rep.reidx (Rep.reidx q3 q12) q15) q27) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.K) (K k) _ b _ (fun i => q16 (q27.run i)) q29 (Rep.reidx q17 q27) :); have q31 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        IsIntegral ℤ ρ.2) _ _ q30 :); have q33 := (Transfer.finish (Whole b) _ q31 (fun (q32 : ShelfModel.Sample) => q0 (q28 q32)) :); (Transfer.doneBase q27.stage _ q33 :) :); (Transfer.dischargeProof _ _ _ h _ q26 q34 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15.stage Type ℝ) q35 :) :); (Transfer.discharge _ _ (K k) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ k _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ k q2 q3 q12))) q37 :) :); (Transfer.discharge _ _ (mat k I J) _ _ q11 q39 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_2 + 1)) (Type u_2)) q40 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q44 :)
      exact Transfer.doneClose _ _ q46); clear k I J A b r whole h; intro k I J A b r h)
  exact h.whole

theorem Clears.integral (h : Clears A b r) : OK (b • A) := by
  (suffices q0 : ∀ {k : StationField} {I : Type u_1} {J : Type u_2} {A : Matrix I J k.K} {b : k.K} {r : ℝ}, Clear A b r → Integral (b • A) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q49 := fun (q1 : ShelfModel.Stage) => have q47 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 k q2) => have q45 := (fun (q4 : ShelfModel.Sample → Type u_1) (q5 : Rep q1 I q4) =>
        have q8 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q43 := (fun (q6 : ShelfModel.Sample → Type u_2) (q7 : Rep q1 J q6) =>
        have q9 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ q6 q8 q7 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ q2 q9 q3 :);
        have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q10 :); have q42 := (fun (q12 : Reidx q1) (q13 : (i : ShelfModel.Sample) → Matrix (q4 (q12.run i)) (q6 (q12.run i)) (q2 (q12.run i)).K)
        (q14 : Rep q12.stage A q13) => have q40 := (fun (q15 : Reidx q12.stage) (q16 : (i : ShelfModel.Sample) → (q2 (q12.run (q15.run i))).K) (q17 : Rep q15.stage b q16) => have q20 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ k _ (fun i => q2 (q12.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q12) q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
        (Type u_1)) _ I _ (fun i => q4 (q12.run (q15.run i))) q20 (Rep.reidx (Rep.reidx q5 q12) q15) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => q6 (q12.run
        (q15.run i))) q21 (Rep.reidx (Rep.reidx q7 q12) q15) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) (mat k I J) _ A _ (fun i => q13 (q15.run i)) q22 (@Rep.reidx _ _ _ A q13 q14 q15) :);
        have q24 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2.K) (K k) _ b _ q16 q23 q17 :); have q38 := (fun (q18 : ShelfModel.Sample → ℝ) (q19 : Rep q15.stage r q18) => have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ r _ q18 q24 q19 :); have q26 := (Transfer.Prog.tr_readProp _ (fun ρ => Clear ρ.1.1.2 ρ.1.2 ρ.2) _ _ q25 :); have q37 := (fun (q27 : Reidx q15.stage) (q28 : ∀ (i : ShelfModel.Sample), Clear (q13 (q15.run (q27.run i)))
        (q16 (q27.run i)) (q18 (q27.run i))) => have q29 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ (fun i => q2 (q12.run (q15.run (q27.run i)))) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx
        (Rep.reidx (Rep.reidx q3 q12) q15) q27) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q4 (q12.run (q15.run (q27.run i)))) q29 (Rep.reidx (Rep.reidx
        (Rep.reidx q5 q12) q15) q27) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => q6 (q12.run (q15.run (q27.run i)))) q30 (Rep.reidx (Rep.reidx
        (Rep.reidx q7 q12) q15) q27) :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (instSMulElKMat._proof_1 k I J b A) _ (@Transfer.Prog.models_push _ _ _ _ _ A _ _ (@Transfer.Prog.models_push _ _ _ _ _ b _ _ q31
        (@Rep.reidx _ _ _ b q16 q17 q27)) (@Rep.reidx _ _ _ A _ (@Rep.reidx _ _ _ A q13 q14 q15) q27)) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) (mat k I J) _ (b • A) _ (fun i => q16
        (q27.run i) • q13 (q15.run (q27.run i))) q31 q32 :); have q34 := (Transfer.Prog.tr_readProp _ (fun ρ => Integral ρ.2) _ _ q33 :); have q36 := (Transfer.finish (OK (b • A)) _ q34 (fun (q35 : ShelfModel.Sample) => q0 (q28 q35)) :);
        (Transfer.doneBase q27.stage _ q36 :) :); (Transfer.dischargeProof _ _ _ h _ q26 q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15.stage Type ℝ) q38 :) :); (Transfer.discharge _ _ (K k) _ _
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ k _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ k q2 q3 q12))) q40 :) :); (Transfer.discharge _ _ (mat k I J) _ _ q11 q42 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_2 + 1)) (Type u_2)) q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q45 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q47 :)
      exact Transfer.doneClose _ _ q49); clear k I J A b r integral h; intro k I J A b r h)
  exact h.integral

theorem Clears.home (h : Clears A b r) : home b ≤ r := by
  (suffices q0 : ∀ {k : StationField} {I : Type u_1} {J : Type u_2} {A : Matrix I J k.K} {b : k.K} {r : ℝ}, Clear A b r → house b ≤ r from (by
      set_option backward.isDefEq.respectTransparency false in
      have q29 := @_root_.OAI.NumberTheory.RankCircuits.Square.NF.home._proof_1 k b
      have q48 := fun (q1 : ShelfModel.Stage) => have q46 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 k q2) => have q44 := (fun (q4 : ShelfModel.Sample → Type u_1) (q5 : Rep q1 I q4) =>
        have q8 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q42 := (fun (q6 : ShelfModel.Sample → Type u_2) (q7 : Rep q1 J q6) =>
        have q9 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ q6 q8 q7 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ q2 q9 q3 :);
        have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q10 :); have q41 := (fun (q12 : Reidx q1) (q13 : (i : ShelfModel.Sample) → Matrix (q4 (q12.run i)) (q6 (q12.run i)) (q2 (q12.run i)).K)
        (q14 : Rep q12.stage A q13) => have q39 := (fun (q15 : Reidx q12.stage) (q16 : (i : ShelfModel.Sample) → (q2 (q12.run (q15.run i))).K) (q17 : Rep q15.stage b q16) => have q20 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ k _ (fun i => q2 (q12.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q12) q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
        (Type u_1)) _ I _ (fun i => q4 (q12.run (q15.run i))) q20 (Rep.reidx (Rep.reidx q5 q12) q15) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => q6 (q12.run
        (q15.run i))) q21 (Rep.reidx (Rep.reidx q7 q12) q15) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) (mat k I J) _ A _ (fun i => q13 (q15.run i)) q22 (@Rep.reidx _ _ _ A q13 q14 q15) :);
        have q24 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2.K) (K k) _ b _ q16 q23 q17 :); have q37 := (fun (q18 : ShelfModel.Sample → ℝ) (q19 : Rep q15.stage r q18) => have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ r _ q18 q24 q19 :); have q26 := (Transfer.Prog.tr_readProp _ (fun ρ => Clear ρ.1.1.2 ρ.1.2 ρ.2) _ _ q25 :); have q36 := (fun (q27 : Reidx q15.stage) (q28 : ∀ (i : ShelfModel.Sample), Clear (q13 (q15.run (q27.run i)))
        (q16 (q27.run i)) (q18 (q27.run i))) => have q30 := (Transfer.Prog.rep_read _ _ _ _ _ q29 _ (@Transfer.Prog.models_push _ _ _ _ _ b _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ k _ _ (@Transfer.Prog.models_empty q27.stage)
        (@Rep.reidx _ _ _ k _ (Rep.reidx (Rep.reidx q3 q12) q15) q27)) (@Rep.reidx _ _ _ b q16 q17 q27)) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (NF.home b) _ (fun i => house (q16 (q27.run i)))
        (@Transfer.Prog.models_empty q27.stage) q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ r _ (fun i => q18 (q27.run i)) q31 (Rep.reidx q19 q27) :); have q33 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q32 :); have q35 := (Transfer.finish _ _ q33 (fun (q34 : ShelfModel.Sample) => q0 (q28 q34)) :); (Transfer.doneBase q27.stage _ q35 :) :); (Transfer.dischargeProof _ _ _ h _ q26 q36 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15.stage Type ℝ) q37 :) :); (Transfer.discharge _ _ (K k) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ k _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ k q2 q3 q12))) q39 :) :); (Transfer.discharge _ _ (mat k I J) _ _ q11 q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_2 + 1)) (Type u_2)) q42 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q46 :)
      exact Transfer.doneClose _ _ q48); clear k I J A b r home h; intro k I J A b r h)
  exact h.house

theorem Clears.ht (h : Clears A b r) : ht (b • A) ≤ r := by
  (suffices q0 : ∀ {k : StationField} {I : Type u_1} {J : Type u_2} {A : Matrix I J k.K} {b : k.K} {r : ℝ}, Clear A b r → rowHt (b • A) ≤ r from (by
      set_option backward.isDefEq.respectTransparency false in
      have q29 := @_root_.OAI.NumberTheory.RankCircuits.Square.NF.ht._proof_1 k I J (b • A)
      have q52 := fun (q1 : ShelfModel.Stage) => have q50 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 k q2) => have q48 := (fun (q4 : ShelfModel.Sample → Type u_1) (q5 : Rep q1 I q4) =>
        have q8 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q46 := (fun (q6 : ShelfModel.Sample → Type u_2) (q7 : Rep q1 J q6) =>
        have q9 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ q6 q8 q7 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ q2 q9 q3 :);
        have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q10 :); have q45 := (fun (q12 : Reidx q1) (q13 : (i : ShelfModel.Sample) → Matrix (q4 (q12.run i)) (q6 (q12.run i)) (q2 (q12.run i)).K)
        (q14 : Rep q12.stage A q13) => have q43 := (fun (q15 : Reidx q12.stage) (q16 : (i : ShelfModel.Sample) → (q2 (q12.run (q15.run i))).K) (q17 : Rep q15.stage b q16) => have q20 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ k _ (fun i => q2 (q12.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q12) q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
        (Type u_1)) _ I _ (fun i => q4 (q12.run (q15.run i))) q20 (Rep.reidx (Rep.reidx q5 q12) q15) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => q6 (q12.run
        (q15.run i))) q21 (Rep.reidx (Rep.reidx q7 q12) q15) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) (mat k I J) _ A _ (fun i => q13 (q15.run i)) q22 (@Rep.reidx _ _ _ A q13 q14 q15) :);
        have q24 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2.K) (K k) _ b _ q16 q23 q17 :); have q41 := (fun (q18 : ShelfModel.Sample → ℝ) (q19 : Rep q15.stage r q18) => have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ r _ q18 q24 q19 :); have q26 := (Transfer.Prog.tr_readProp _ (fun ρ => Clear ρ.1.1.2 ρ.1.2 ρ.2) _ _ q25 :); have q40 := (fun (q27 : Reidx q15.stage) (q28 : ∀ (i : ShelfModel.Sample), Clear (q13 (q15.run (q27.run i)))
        (q16 (q27.run i)) (q18 (q27.run i))) => have q30 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ (fun i => q2 (q12.run (q15.run (q27.run i)))) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx
        (Rep.reidx (Rep.reidx q3 q12) q15) q27) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q4 (q12.run (q15.run (q27.run i)))) q30 (Rep.reidx (Rep.reidx
        (Rep.reidx q5 q12) q15) q27) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => q6 (q12.run (q15.run (q27.run i)))) q31 (Rep.reidx (Rep.reidx
        (Rep.reidx q7 q12) q15) q27) :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (instSMulElKMat._proof_1 k I J b A) _ (@Transfer.Prog.models_push _ _ _ _ _ A _ _ (@Transfer.Prog.models_push _ _ _ _ _ b _ _ q32
        (@Rep.reidx _ _ _ b q16 q17 q27)) (@Rep.reidx _ _ _ A _ (@Rep.reidx _ _ _ A q13 q14 q15) q27)) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) (mat k I J) _ (b • A) _ (fun i => q16
        (q27.run i) • q13 (q15.run (q27.run i))) q32 q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (NF.ht (b • A)) _ (fun i => rowHt (q16 (q27.run i) • q13 (q15.run (q27.run i))))
        (@Transfer.Prog.models_empty q27.stage) (Transfer.Prog.rep_read _ _ _ _ _ q29 _ q34) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ r _ (fun i => q18 (q27.run i)) q35 (Rep.reidx q19 q27) :);
        have q37 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q36 :); have q39 := (Transfer.finish _ _ q37 (fun (q38 : ShelfModel.Sample) => q0 (q28 q38)) :); (Transfer.doneBase q27.stage _ q39 :) :);
        (Transfer.dischargeProof _ _ _ h _ q26 q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15.stage Type ℝ) q41 :) :); (Transfer.discharge _ _ (K k) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ k _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ k q2 q3 q12))) q43 :) :); (Transfer.discharge _ _ (mat k I J) _ _ q11 q45 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 (Type (u_2 + 1)) (Type u_2)) q46 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q48 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q50 :)
      exact Transfer.doneClose _ _ q52); clear k I J A b r ht h; intro k I J A b r h)
  exact h.row

theorem Clears.nonneg (h : Clears A b r) : 0 ≤ r := by
  (suffices q0 : ∀ {k : StationField} {I : Type u_1} {J : Type u_2} {A : Matrix I J k.K} {b : k.K} {r : ℝ}, Clear A b r → 0 ≤ r from (by
      set_option backward.isDefEq.respectTransparency false in
      have q46 := fun (q1 : ShelfModel.Stage) => have q44 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 k q2) => have q42 := (fun (q4 : ShelfModel.Sample → Type u_1) (q5 : Rep q1 I q4) =>
        have q8 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q40 := (fun (q6 : ShelfModel.Sample → Type u_2) (q7 : Rep q1 J q6) =>
        have q9 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ q6 q8 q7 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ q2 q9 q3 :);
        have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q10 :); have q39 := (fun (q12 : Reidx q1) (q13 : (i : ShelfModel.Sample) → Matrix (q4 (q12.run i)) (q6 (q12.run i)) (q2 (q12.run i)).K)
        (q14 : Rep q12.stage A q13) => have q37 := (fun (q15 : Reidx q12.stage) (q16 : (i : ShelfModel.Sample) → (q2 (q12.run (q15.run i))).K) (q17 : Rep q15.stage b q16) => have q20 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ k _ (fun i => q2 (q12.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q12) q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
        (Type u_1)) _ I _ (fun i => q4 (q12.run (q15.run i))) q20 (Rep.reidx (Rep.reidx q5 q12) q15) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => q6 (q12.run
        (q15.run i))) q21 (Rep.reidx (Rep.reidx q7 q12) q15) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) (mat k I J) _ A _ (fun i => q13 (q15.run i)) q22 (@Rep.reidx _ _ _ A q13 q14 q15) :);
        have q24 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2.K) (K k) _ b _ q16 q23 q17 :); have q35 := (fun (q18 : ShelfModel.Sample → ℝ) (q19 : Rep q15.stage r q18) => have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ r _ q18 q24 q19 :); have q26 := (Transfer.Prog.tr_readProp _ (fun ρ => Clear ρ.1.1.2 ρ.1.2 ρ.2) _ _ q25 :); have q34 := (fun (q27 : Reidx q15.stage) (q28 : ∀ (i : ShelfModel.Sample), Clear (q13 (q15.run (q27.run i)))
        (q16 (q27.run i)) (q18 (q27.run i))) => have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q27.stage) (@Transfer.tr_std q27.stage ℝ 0) :);
        have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ r _ (fun i => q18 (q27.run i)) q29 (Rep.reidx q19 q27) :); have q31 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q30 :);
        have q33 := (Transfer.finish _ _ q31 (fun (q32 : ShelfModel.Sample) => q0 (q28 q32)) :); (Transfer.doneBase q27.stage _ q33 :) :); (Transfer.dischargeProof _ _ _ h _ q26 q34 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q15.stage Type ℝ) q35 :) :); (Transfer.discharge _ _ (K k) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ k _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx q1 _ _ k q2 q3 q12))) q37 :) :); (Transfer.discharge _ _ (mat k I J) _ _ q11 q39 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_2 + 1)) (Type u_2)) q40 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q44 :)
      exact Transfer.doneClose _ _ q46); clear k I J A b r nonneg h; intro k I J A b r h)
  exact h.nonneg

theorem Clears.price (h : Clears A b r) : price A ≤ r := by
  (suffices q0 : ∀ {k : StationField} {I : Type u_1} {J : Type u_2} {A : Matrix I J k.K} {b : k.K} {r : ℝ}, Clear A b r → rowPrice A ≤ r from (by
      set_option backward.isDefEq.respectTransparency false in
      have q29 := @_root_.OAI.NumberTheory.RankCircuits.Square.NF.price._proof_1 k I J A
      have q51 := fun (q1 : ShelfModel.Stage) => have q49 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 k q2) => have q47 := (fun (q4 : ShelfModel.Sample → Type u_1) (q5 : Rep q1 I q4) =>
        have q8 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q45 := (fun (q6 : ShelfModel.Sample → Type u_2) (q7 : Rep q1 J q6) =>
        have q9 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ q6 q8 q7 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ q2 q9 q3 :);
        have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q10 :); have q44 := (fun (q12 : Reidx q1) (q13 : (i : ShelfModel.Sample) → Matrix (q4 (q12.run i)) (q6 (q12.run i)) (q2 (q12.run i)).K)
        (q14 : Rep q12.stage A q13) => have q42 := (fun (q15 : Reidx q12.stage) (q16 : (i : ShelfModel.Sample) → (q2 (q12.run (q15.run i))).K) (q17 : Rep q15.stage b q16) => have q20 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ k _ (fun i => q2 (q12.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q12) q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
        (Type u_1)) _ I _ (fun i => q4 (q12.run (q15.run i))) q20 (Rep.reidx (Rep.reidx q5 q12) q15) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => q6 (q12.run
        (q15.run i))) q21 (Rep.reidx (Rep.reidx q7 q12) q15) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) (mat k I J) _ A _ (fun i => q13 (q15.run i)) q22 (@Rep.reidx _ _ _ A q13 q14 q15) :);
        have q24 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2.K) (K k) _ b _ q16 q23 q17 :); have q40 := (fun (q18 : ShelfModel.Sample → ℝ) (q19 : Rep q15.stage r q18) => have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ r _ q18 q24 q19 :); have q26 := (Transfer.Prog.tr_readProp _ (fun ρ => Clear ρ.1.1.2 ρ.1.2 ρ.2) _ _ q25 :); have q39 := (fun (q27 : Reidx q15.stage) (q28 : ∀ (i : ShelfModel.Sample), Clear (q13 (q15.run (q27.run i)))
        (q16 (q27.run i)) (q18 (q27.run i))) => have q30 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ (fun i => q2 (q12.run (q15.run (q27.run i)))) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx
        (Rep.reidx (Rep.reidx q3 q12) q15) q27) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q4 (q12.run (q15.run (q27.run i)))) q30 (Rep.reidx (Rep.reidx
        (Rep.reidx q5 q12) q15) q27) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => q6 (q12.run (q15.run (q27.run i)))) q31 (Rep.reidx (Rep.reidx
        (Rep.reidx q7 q12) q15) q27) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) (mat k I J) _ A _ (fun i => q13 (q15.run (q27.run i))) q32 (@Rep.reidx _ _ _ A _
        (@Rep.reidx _ _ _ A q13 q14 q15) q27) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (NF.price A) _ (fun i => rowPrice (q13 (q15.run (q27.run i)))) (@Transfer.Prog.models_empty q27.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q29 _ q33) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ r _ (fun i => q18 (q27.run i)) q34 (Rep.reidx q19 q27) :); have q36 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q35 :); have q38 := (Transfer.finish _ _ q36 (fun (q37 : ShelfModel.Sample) => q0 (q28 q37)) :); (Transfer.doneBase q27.stage _ q38 :) :); (Transfer.dischargeProof _ _ _ h _ q26 q39 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15.stage Type ℝ) q40 :) :); (Transfer.discharge _ _ (K k) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ k _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ k q2 q3 q12))) q42 :) :); (Transfer.discharge _ _ (mat k I J) _ _ q11 q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_2 + 1)) (Type u_2)) q45 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q49 :)
      exact Transfer.doneClose _ _ q51); clear k I J A b r price h; intro k I J A b r h)
  exact h.rowPrice_le


theorem Clears.mono (h : Clears A b r) {s : ℝˢ} (e : r ≤ s) : Clears A b s := by
  (suffices q0 : ∀ {k : StationField} {I : Type u_1} {J : Type u_2} {A : Matrix I J k.K} {b : k.K} {r : ℝ}, Clear A b r → ∀ {s : ℝ}, r ≤ s → Clear A b s from (by
      set_option backward.isDefEq.respectTransparency false in
      have q64 := fun (q1 : ShelfModel.Stage) => have q62 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 k q2) => have q60 := (fun (q4 : ShelfModel.Sample → Type u_1) (q5 : Rep q1 I q4) =>
        have q8 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q58 := (fun (q6 : ShelfModel.Sample → Type u_2) (q7 : Rep q1 J q6) =>
        have q9 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ q6 q8 q7 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ q2 q9 q3 :);
        have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q10 :); have q57 := (fun (q12 : Reidx q1) (q13 : (i : ShelfModel.Sample) → Matrix (q4 (q12.run i)) (q6 (q12.run i)) (q2 (q12.run i)).K)
        (q14 : Rep q12.stage A q13) => have q55 := (fun (q15 : Reidx q12.stage) (q16 : (i : ShelfModel.Sample) → (q2 (q12.run (q15.run i))).K) (q17 : Rep q15.stage b q16) => have q20 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ k _ (fun i => q2 (q12.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q12) q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
        (Type u_1)) _ I _ (fun i => q4 (q12.run (q15.run i))) q20 (Rep.reidx (Rep.reidx q5 q12) q15) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => q6 (q12.run
        (q15.run i))) q21 (Rep.reidx (Rep.reidx q7 q12) q15) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) (mat k I J) _ A _ (fun i => q13 (q15.run i)) q22 (@Rep.reidx _ _ _ A q13 q14 q15) :);
        have q24 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2.K) (K k) _ b _ q16 q23 q17 :); have q53 := (fun (q18 : ShelfModel.Sample → ℝ) (q19 : Rep q15.stage r q18) => have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ r _ q18 q24 q19 :); have q26 := (Transfer.Prog.tr_readProp _ (fun ρ => Clear ρ.1.1.2 ρ.1.2 ρ.2) _ _ q25 :); have q52 := (fun (q27 : Reidx q15.stage) (q28 : ∀ (i : ShelfModel.Sample), Clear (q13 (q15.run (q27.run i)))
        (q16 (q27.run i)) (q18 (q27.run i))) => have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ r _ (fun i => q18 (q27.run i)) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx q19 q27) :); have q50 := (fun
        (q29 : ShelfModel.Sample → ℝ) (q30 : Rep q27.stage s q29) => have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ s _ q29 q31 q30 :); have q33 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q32 :);
        have q49 := (fun (q34 : Reidx q27.stage) (q35 : ∀ (i : ShelfModel.Sample), q18 (q27.run (q34.run i)) ≤ q29 (q34.run i)) => have q36 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q12) q15) q27) q34 :); have q37 := (Rep.reidx
        (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q15) q27) q34 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ (fun i => q2 (q12.run (q15.run (q27.run (q34.run i)))))
        (@Transfer.Prog.models_empty q34.stage) q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q4 (q12.run (q15.run (q27.run (q34.run i))))) q38 q36 :);
        have q40 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q7 q12) q15) q27) q34 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => q6 (q12.run (q15.run (q27.run
        (q34.run i))))) q39 q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) (mat k I J) _ A _ (fun i => q13 (q15.run (q27.run (q34.run i)))) q41 (@Rep.reidx _ _ _ A _ (@Rep.reidx _ _ _ A _
        (@Rep.reidx _ _ _ A q13 q14 q15) q27) q34) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2.K) (K k) _ b _ (fun i => q16 (q27.run (q34.run i))) q42 (@Rep.reidx _ _ _ b _ (@Rep.reidx _ _ _ b q16 q17 q27) q34) :);
        have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ s _ (fun i => q29 (q34.run i)) q43 (Rep.reidx q30 q34) :); have q45 := (Transfer.Prog.tr_readProp _ (fun ρ => Clear ρ.1.1.2 ρ.1.2 ρ.2) _ _ q44 :); have q47 := (fun
        (q46 : ShelfModel.Sample) => q0 (q28 (q34.run q46)) (q35 q46) :); (Transfer.doneBase q34.stage _ (Transfer.finish (Clears A b s) _ q45 q47) :) :); (Transfer.dischargeProof _ _ _ e _ q33 q49 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q27.stage Type ℝ) q50 :) :); (Transfer.dischargeProof _ _ _ h _ q26 q52 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15.stage Type ℝ) q53 :) :); (Transfer.discharge _ _ (K k) _ _
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ k _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ k q2 q3 q12))) q55 :) :); (Transfer.discharge _ _ (mat k I J) _ _ q11 q57 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_2 + 1)) (Type u_2)) q58 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q60 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q62 :)
      exact Transfer.doneClose _ _ q64); clear k I J A b r mono h s e; intro k I J A b r h s e); exact h.mono e

theorem total_le_of_clears {P : Obj} [w : Nonempty P] {F : P ⟶ᵢ k.mat I J}
    (h : ∀ i, Clears (F i) b r) : total F ≤ r := by
  (suffices q0 : ∀ {P : Type u_1} [w : Nonempty P] {k : StationField} {I : Type u_2} {J : Type u_3} {F : P → Matrix I J k.K} {b : k.K} {r : ℝ}, (∀ (i : P), Clear (F i) b r) → commonPrice F ≤ r from (by
      set_option backward.isDefEq.respectTransparency false in
      let q18 := mat k I J
      have q88 := fun (q1 : ShelfModel.Stage) => have q86 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 P q2) =>
        have q84 : (∀ (q4 : Reidx q1), (∀ (i : ShelfModel.Sample), Nonempty (q2 (q4.run i))) → Transfer.Need q4.stage (Transfer.charge (Transfer.charge (Transfer.charge (Transfer.charge ShelfModel.Stage.first (std ℝ) r) (std (Type u_3)) J)
          (std (Type u_2)) I) (std StationField) k) (Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ) (fun ρ => ρ.fst.snd ≤ ρ.snd) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push Unit (fun ρ => ℝ)
          (fixed ℝ) Transfer.Prog.empty (total F)) r))) := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), Nonempty (q2 (q4.run i))) => let q6 := (q4.stage :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
        (GermKit.U.standard (Type u_1)) _ P _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q6) (Rep.reidx q3 q4) :); have q82 := (fun (q7 : ShelfModel.Sample → StationField) (q8 : Rep q6 k q7) => have q80 := (fun
        (q9 : ShelfModel.Sample → Type u_2) (q10 : Rep q6 I q9) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ I _ q9 (@Transfer.Prog.models_empty q6) q10 :); have q78 := (fun
        (q11 : ShelfModel.Sample → Type u_3) (q12 : Rep q6 J q11) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type u_3) (GermKit.U.standard (Type u_3)) _ J _ q11 q14 q12 :); have q16 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) (fixed StationField) _ k _ q7 q15 q8 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q16 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type (max u_3 u_2))
        (GermKit.U.standard (Type (max u_3 u_2))) _ q18 _ (fun i => Matrix (q9 i) (q11 i) (q7 i).K) q13 q17 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :); have q77 := (fun (q21 : Reidx q6)
        (q22 : (i : ShelfModel.Sample) → q2 (q4.run (q21.run i)) → Matrix (q9 (q21.run i)) (q11 (q21.run i)) (q7 (q21.run i)).K) (q23 : Rep q21.stage F q22) => have q75 := (fun (q24 : Reidx q21.stage) (q25 : (i : ShelfModel.Sample) → (q7
        (q21.run (q24.run i))).K) (q26 : Rep q24.stage b q25) => have q73 := (fun (q27 : ShelfModel.Sample → ℝ) (q28 : Rep q24.stage r q27) => have q52 := (fun (q29 : Obj.El P) (q30 : Reidx q24.stage) (q31 : (i : ShelfModel.Sample) → q2
        (q4.run (q21.run (q24.run (q30.run i))))) (q32 : Rep q30.stage q29 q31) => have q33 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ (fun i => q7 (q21.run (q24.run (q30.run i))))
        (@Transfer.Prog.models_empty q30.stage) (Rep.reidx (Rep.reidx (Rep.reidx q8 q21) q24) q30) :); have q34 := (Rep.reidx (Rep.reidx (Rep.reidx q10 q21) q24) q30 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type u_2)
        (GermKit.U.standard (Type u_2)) _ I _ (fun i => q9 (q21.run (q24.run (q30.run i)))) q33 q34 :); have q36 := (Rep.reidx (Rep.reidx (Rep.reidx q12 q21) q24) q30 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type u_3)
        (GermKit.U.standard (Type u_3)) _ J _ (fun i => q11 (q21.run (q24.run (q30.run i)))) q35 q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ I _ (fun i => q9 (q21.run (q24.run
        (q30.run i)))) (@Transfer.Prog.models_empty q30.stage) q34 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type u_3) (GermKit.U.standard (Type u_3)) _ J _ (fun i => q11 (q21.run (q24.run (q30.run i)))) q38 q36 :);
        have q40 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ (fun i => q7 (q21.run (q24.run (q30.run i)))) q39 (Rep.reidx (Rep.reidx (Rep.reidx q8 q21) q24) q30) :);
        have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q40 :); have q42 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q21) q24) q30 :); have q43 := (Transfer.Prog.models_push _ (fun ρ =>
        Type u_1) (GermKit.U.standard (Type u_1)) _ P _ (fun i => q2 (q4.run (q21.run (q24.run (q30.run i))))) (@Transfer.Prog.models_empty q30.stage) q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type (max u_2 u_3))
        (GermKit.U.standard (Type (max u_2 u_3))) _ q18 _ (fun i => Matrix (q9 (q21.run (q24.run (q30.run i)))) (q11 (q21.run (q24.run (q30.run i)))) (q7 (q21.run (q24.run (q30.run i)))).K) q43 q41 :);
        have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr P q18) _ F _ (fun i => q22 (q24.run (q30.run i))) q44 (@Rep.reidx _ _ _ F _ (@Rep.reidx _ _ _ F q22 q23 q24) q30) :); have q46 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.2) P _ q29 _ q31 q45 q32 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 P q18 F q29) _ q46 :); have q48 := (@Transfer.Prog.models_push q30.stage
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type u_2) × Type u_3) (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) q18 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type u_2) (fun ρ => Type u_3) (GermKit.U.standard (Type u_3))
        (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty k) I) J) (ieval F q29) (fun i =>
        ⟨⟨⟨PUnit.unit, q7 (q21.run (q24.run (q30.run i)))⟩, q9 (q21.run (q24.run (q30.run i)))⟩, q11 (q21.run (q24.run (q30.run i)))⟩) (fun i => q22 (q24.run (q30.run i)) (q31 i)) q37 q47 :); have q49 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.1.2.K) (K k) _ b _ (fun i => q25 (q30.run i)) q48 (Rep.reidx q26 q30) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ r _ (fun i => q27 (q30.run i)) q49 (Rep.reidx q28 q30) :);
        (Transfer.Prog.tr_readProp _ (fun ρ => Clear ρ.1.1.2 ρ.1.2 ρ.2) _ _ q50 :) :); have q53 := (@Transfer.tr_all q24.stage P (fun i => q2 (q4.run (q21.run (q24.run i)))) (fun i => Clears (ieval F i) b r) (fun i i_1 => Clear (q22
        (q24.run i) i_1) (q25 i) (q27 i)) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q21) q24) q52 :); have q72 := (fun (q54 : Reidx q24.stage) (q55 : ∀ (i : ShelfModel.Sample) (i_1 : q2 (q4.run (q21.run (q24.run (q54.run i))))), Clear (q22
        (q24.run (q54.run i)) i_1) (q25 (q54.run i)) (q27 (q54.run i))) => have q56 := (Rep.reidx (Rep.reidx (Rep.reidx q10 q21) q24) q54 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _
        (fun i => q7 (q21.run (q24.run (q54.run i)))) (@Transfer.Prog.models_empty q54.stage) (Rep.reidx (Rep.reidx (Rep.reidx q8 q21) q24) q54) :); have q58 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q21) q24) q54 :);
        have q59 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ P _ (fun i => q2 (q4.run (q21.run (q24.run (q54.run i))))) q57 q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type u_2)
        (GermKit.U.standard (Type u_2)) _ I _ (fun i => q9 (q21.run (q24.run (q54.run i)))) q59 q56 :); have q61 := (Rep.reidx (Rep.reidx (Rep.reidx q12 q21) q24) q54 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type u_3)
        (GermKit.U.standard (Type u_3)) _ J _ (fun i => q11 (q21.run (q24.run (q54.run i)))) q60 q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → Matrix ρ.1.2 ρ.2 ρ.1.1.1.2.K) (Arr P q18) _ F _ (fun i => q22 (q24.run
        (q54.run i))) q62 (@Rep.reidx _ _ _ F _ (@Rep.reidx _ _ _ F q22 q23 q24) q54) :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (@total._proof_1 k I J P F) _ q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
        (total F) _ (fun i => commonPrice (q22 (q24.run (q54.run i)))) (@Transfer.Prog.models_empty q54.stage) q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ r _ (fun i => q27 (q54.run i)) q65
        (Rep.reidx q28 q54) :); have q67 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q66 :); have q70 := (fun (q68 : ShelfModel.Sample) => @q0 _ (q5 (q21.run (q24.run (q54.run q68)))) _ _ _ _ _ _ (q55 q68) :);
        (Transfer.doneBase q54.stage _ (Transfer.finish _ _ q67 q70) :) :); (Transfer.dischargeProof _ _ _ h _ q53 q72 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24.stage Type ℝ) q73 :) :); (Transfer.discharge _ _
        (K k) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ k _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q6 _ _ k q7 q8 q21))) q75 :) :); (Transfer.discharge _ _
        (Arr P q18) _ _ q20 q77 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 (Type (u_3 + 1)) (Type u_3)) q78 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 (Type (u_2 + 1)) (Type u_2)) q80 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 (Type 1) StationField) q82 :) :); (Transfer.dischargeProof _ _ _ w _ (Transfer.tr_nonempty _ _ q3) q84 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q86 :)
      exact Transfer.doneClose _ _ q88); clear k I J b r total_le_of_clears P w F h; intro P w k I J F b r h); exact commonPrice_le h

end OAI.NumberTheory.RankCircuits.Square.NF
