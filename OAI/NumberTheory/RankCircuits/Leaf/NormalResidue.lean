-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.RankCircuits.Leaf.Normal
public import OAI.NumberTheory.RankCircuits.NSA.RTrop
public import OAI.NumberTheory.RankCircuits.NSA.Analytic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Normal
open NSA Growth Scale

variable {g : Scale}

def howe (σ a : ℝˢ) : ℝˢ := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => owe (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fixed ℝ)
  (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty σ) a) (fixed ℝ) (by
                                (set_option backward.isDefEq.respectTransparency false in
                                 have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 σ q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ σ _ q2
                                   (@Transfer.Prog.models_empty q1) q3 :); have q9 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 a q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ a _ q4 q6 q5 :);
                                   have q8 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => owe ρ.1.2 ρ.2) _ (fixed ℝ) _ q7 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                   (@Transfer.tr_std q1 Type ℝ) q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q11 :)
                                 exact Transfer.doneClose _ _ q13))

section
variable (σ a τ b : ℝˢ)

theorem howe_bounds :
    0 ≤ howe σ a ∧ howe σ a ≤ |σ| + |a| := by
  (suffices q0 : ∀ (x3 : ℝ), ∀ (x4 : ℝ), @And (0 ≤ owe x3 x4) (@LE.le ℝ _ (owe x3 x4) (@HAdd.hAdd ℝ ℝ ℝ _ (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ x3) (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ x4))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed ℝ
      have q20 := fun (q8 : ShelfModel.Stage) => have q18 := (fun (q9 : ShelfModel.Sample → ℝ) (q10 : Rep q8 σ q9) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ σ _ q9 (@Transfer.Prog.models_empty q8) q10 :);
        have q16 := (fun (q11 : ShelfModel.Sample → ℝ) (q12 : Rep q8 a q11) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ q11 q13 q12 :); have q15 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => owe ρ.1.2 ρ.2) _ q4 _ q14
        (@Transfer.tr_std q8 Type ℝ) :); (Transfer.doneBase q8 _ q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 Type ℝ) q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 Type ℝ) q18 :)
      have q27 := @internal_abs ℝ Real.linearOrder Real.instAddGroup σ
      have q35 := fun (q28 : ShelfModel.Stage) => have q33 := (fun (q29 : ShelfModel.Sample → ℝ) (q30 : Rep q28 σ q29) => have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ σ _ q29 (@Transfer.Prog.models_empty q28) q30 :);
        have q32 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q4 _ q31 (@Transfer.tr_std q28 Type ℝ) :); (Transfer.doneBase q28 _ q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28 Type ℝ) q33 :)
      have q38 := @internal_abs ℝ Real.linearOrder Real.instAddGroup a
      have q46 := fun (q39 : ShelfModel.Stage) => have q44 := (fun (q40 : ShelfModel.Sample → ℝ) (q41 : Rep q39 a q40) => have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ q40 (@Transfer.Prog.models_empty q39) q41 :);
        have q43 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q4 _ q42 (@Transfer.tr_std q39 Type ℝ) :); (Transfer.doneBase q39 _ q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q39 Type ℝ) q44 :)
      have q60 := fun (q1 : ShelfModel.Stage) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q58 := (fun (q2 : ShelfModel.Sample → ℝ)
        (q3 : Rep q1 σ q2) => have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ σ _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q35) _ q21 :);
        have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (|σ|) _ (fun i => |q2 i|) (@Transfer.Prog.models_empty q1) (Transfer.rep_rewrite _ _ _ q27 _ _ q36) :); have q56 := (fun (q5 : ShelfModel.Sample → ℝ) (q6 : Rep q1 a q5) =>
        have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ q5 q21 q6 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q20) _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _
        (howe σ a) _ (fun i => owe (q2 i) (q5 i)) q7 q23 :); have q25 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (howe σ a) _ (fun i => owe (q2 i) (q5 i))
        (@Transfer.Prog.models_empty q1) q23 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q46) _ q47 :);
        have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (|a|) _ (fun i => |q5 i|) q37 (Transfer.rep_rewrite _ _ _ q38 _ _ q48) :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd (|σ|)
        (|a|)) _ q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (|σ| + |a|) _ (fun i => |q2 i| + |q5 i|) q26 q50 :); have q52 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q51 :); have q54 := (fun
        (q53 : ShelfModel.Sample) => q0 (q2 q53) (q5 q53) :); have q55 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q25 q52) q54 :); (Transfer.doneBase q1 _ q55 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℝ) q56 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q58 :)
      exact Transfer.doneClose _ _ q60); clear σ a howe_bounds; intro σ a); exact ⟨owe_nonneg ..,owe_le ..⟩

theorem howe_lip :
    |howe σ a - howe τ b| ≤ |σ-τ| + |a-b| := by (suffices q0 : ∀ (x5 : ℝ), ∀ (x6 : ℝ), ∀ (x7 : ℝ), ∀ (x8 : ℝ), @LE.le ℝ _ (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ (owe x5 x6 - owe x7 x8)) (@HAdd.hAdd ℝ ℝ ℝ _ (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ (x5 - x7)) (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ (x6 - x8))) from (by
                                                    set_option backward.isDefEq.respectTransparency false in
                                                    let q4 := fixed ℝ
                                                    let q11 := howe σ a - howe τ b
                                                    have q12 := @internal_abs ℝ Real.linearOrder Real.instAddGroup q11
                                                    have q20 := fun (q13 : ShelfModel.Stage) => have q18 := (fun (q14 : ShelfModel.Sample → ℝ) (q15 : Rep q13 q11 q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q11 _ q14
                                                      (@Transfer.Prog.models_empty q13) q15 :); have q17 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q4 _ q16 (@Transfer.tr_std q13 Type ℝ) :); (Transfer.doneBase q13 _ q17 :) :);
                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13 Type ℝ) q18 :)
                                                    have q21 := @instSubHy._proof_1 ℝ Real.instSub (howe σ a) (howe τ b)
                                                    have q34 := fun (q22 : ShelfModel.Stage) => have q32 := (fun (q23 : ShelfModel.Sample → ℝ) (q24 : Rep q22 σ q23) => have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ σ _ q23
                                                      (@Transfer.Prog.models_empty q22) q24 :); have q30 := (fun (q25 : ShelfModel.Sample → ℝ) (q26 : Rep q22 a q25) => have q28 := (Transfer.Prog.models_push _ (fun ρ =>
                                                      ℝ) q4 _ a _ q25 q27 q26 :); have q29 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => owe ρ.1.2 ρ.2) _ q4 _ q28 (@Transfer.tr_std q22 Type ℝ) :); (Transfer.doneBase q22 _ q29 :) :);
                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22 Type ℝ) q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22 Type ℝ) q32 :)
                                                    have q51 := fun (q39 : ShelfModel.Stage) => have q49 := (fun (q40 : ShelfModel.Sample → ℝ) (q41 : Rep q39 τ q40) => have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ τ _ q40
                                                      (@Transfer.Prog.models_empty q39) q41 :); have q47 := (fun (q42 : ShelfModel.Sample → ℝ) (q43 : Rep q39 b q42) => have q45 := (Transfer.Prog.models_push _ (fun ρ =>
                                                      ℝ) q4 _ b _ q42 q44 q43 :); have q46 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => owe ρ.1.2 ρ.2) _ q4 _ q45 (@Transfer.tr_std q39 Type ℝ) :); (Transfer.doneBase q39 _ q46 :) :);
                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q39 Type ℝ) q47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q39 Type ℝ) q49 :)
                                                    let q59 := σ - τ
                                                    let q60 := a - b
                                                    have q61 := @instAddHy._proof_1 ℝ Real.instAdd (|q59|) (|q60|)
                                                    have q62 := @internal_abs ℝ Real.linearOrder Real.instAddGroup q59
                                                    have q70 := fun (q63 : ShelfModel.Stage) => have q68 := (fun (q64 : ShelfModel.Sample → ℝ) (q65 : Rep q63 q59 q64) => have q66 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q59 _ q64
                                                      (@Transfer.Prog.models_empty q63) q65 :); have q67 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q4 _ q66 (@Transfer.tr_std q63 Type ℝ) :); (Transfer.doneBase q63 _ q67 :) :);
                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q63 Type ℝ) q68 :)
                                                    have q76 := @internal_abs ℝ Real.linearOrder Real.instAddGroup q60
                                                    have q84 := fun (q77 : ShelfModel.Stage) => have q82 := (fun (q78 : ShelfModel.Sample → ℝ) (q79 : Rep q77 q60 q78) => have q80 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q60 _ q78
                                                      (@Transfer.Prog.models_empty q77) q79 :); have q81 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q4 _ q80 (@Transfer.tr_std q77 Type ℝ) :); (Transfer.doneBase q77 _ q81 :) :);
                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q77 Type ℝ) q82 :)
                                                    have q104 := fun (q1 : ShelfModel.Stage) => have q102 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 σ q2) => have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ σ _ q2
                                                      (@Transfer.Prog.models_empty q1) q3 :); have q100 := (fun (q5 : ShelfModel.Sample → ℝ) (q6 : Rep q1 a q5) => have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ q5 q35 q6 :);
                                                      have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q34) _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (howe σ a) _ (fun i => owe (q2 i) (q5 i))
                                                      (@Transfer.Prog.models_empty q1) q37 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q98 := (fun
                                                      (q7 : ShelfModel.Sample → ℝ) (q8 : Rep q1 τ q7) => have q52 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ τ _ q7 (@Transfer.Prog.models_empty q1) q8 :);
                                                      have q71 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ τ _ q7 q35 q8 :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℝ Real.instSub σ τ) _ q71 :);
                                                      have q73 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q59 _ (fun i => q2 i - q7 i) (@Transfer.Prog.models_empty q1) q72 :); have q74 := (Transfer.Prog.rep_read _ _ _ _ _
                                                      (Transfer.doneClose _ _ q70) _ q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (|q59|) _ (fun i => |q2 i - q7 i|) (@Transfer.Prog.models_empty q1)
                                                      (Transfer.rep_rewrite _ _ _ q62 _ _ q74) :); have q96 := (fun (q9 : ShelfModel.Sample → ℝ) (q10 : Rep q1 b q9) => have q53 := (Transfer.Prog.models_push _ (fun ρ =>
                                                      ℝ) q4 _ b _ q9 q52 q10 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q51) _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (howe τ b) _
                                                      (fun i => owe (q7 i) (q9 i)) q38 q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q11 _ (fun i => owe (q2 i) (q5 i) - owe (q7 i) (q9 i))
                                                      (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q21 _ q55) :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q20) _ q56 :);
                                                      have q58 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (|q11|) _ (fun i => |owe (q2 i) (q5 i) - owe (q7 i) (q9 i)|) (@Transfer.Prog.models_empty q1)
                                                      (Transfer.rep_rewrite _ _ _ q12 _ _ q57) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ b _ q9 q85 q10 :); have q87 := (Transfer.Prog.rep_read _ _ _ _ _
                                                      (@instSubHy._proof_1 ℝ Real.instSub a b) _ q86 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q60 _ (fun i => q5 i - q9 i) (@Transfer.Prog.models_empty q1) q87 :);
                                                      have q89 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q84) _ q88 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (|q60|) _ (fun i => |q5 i - q9 i|) q75
                                                      (Transfer.rep_rewrite _ _ _ q76 _ _ q89) :); have q91 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (|q59| + |q60|) _ (fun i => |q2 i - q7 i| + |q5 i - q9 i|) q58
                                                      (Transfer.Prog.rep_read _ _ _ _ _ q61 _ q90) :); have q92 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q91 :); have q94 := (fun (q93 : ShelfModel.Sample) => q0 (q2 q93)
                                                      (q5 q93) (q7 q93) (q9 q93) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q92 q94) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q96 :) :);
                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q98 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q100 :) :);
                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q102 :)
                                                    exact Transfer.doneClose _ _ q104); clear σ a τ b howe_lip; intro σ a τ b); exact owe_lip ..

theorem howe_scale {t : ℝˢ} (p : 0 ≤ t) :
    howe (t*σ) (t*a) = t * howe σ a := by
  (suffices q0 : ∀ {t : ℝ}, 0 ≤ t → ∀ (σ a : ℝ), owe (t * σ) (t * a) = t * owe σ a from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed ℝ
      have q26 := fun (q14 : ShelfModel.Stage) => have q24 := (fun (q15 : ShelfModel.Sample → ℝ) (q16 : Rep q14 (t * σ) q15) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (t * σ) _ q15
        (@Transfer.Prog.models_empty q14) q16 :); have q22 := (fun (q17 : ShelfModel.Sample → ℝ) (q18 : Rep q14 (t * a) q17) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (t * a) _ q17 q19 q18 :);
        have q21 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => owe ρ.1.2 ρ.2) _ q4 _ q20 (@Transfer.tr_std q14 Type ℝ) :); (Transfer.doneBase q14 _ q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 Type ℝ) q22 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 Type ℝ) q24 :)
      have q47 := fun (q35 : ShelfModel.Stage) => have q45 := (fun (q36 : ShelfModel.Sample → ℝ) (q37 : Rep q35 σ q36) => have q40 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ σ _ q36 (@Transfer.Prog.models_empty q35) q37 :);
        have q43 := (fun (q38 : ShelfModel.Sample → ℝ) (q39 : Rep q35 a q38) => have q41 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ q38 q40 q39 :); have q42 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ =>
        owe ρ.1.2 ρ.2) _ q4 _ q41 (@Transfer.tr_std q35 Type ℝ) :); (Transfer.doneBase q35 _ q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q35 Type ℝ) q43 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q35 Type ℝ) q45 :)
      have q64 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q62 := (fun (q2 : ShelfModel.Sample → ℝ)
        (q3 : Rep q1 t q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ t _ q2 q5 q3 :); have q7 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q6 :); have q61 := (fun (q8 : Reidx q1)
        (q9 : ∀ (i : ShelfModel.Sample), 0 ≤ q2 (q8.run i)) => have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ t _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :); have q59 := (fun
        (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q8.stage σ q10) => have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ σ _ q10 q27 q11 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℝ Real.instMul t σ) _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (t * σ) _ (fun i => q2 (q8.run i) * q10 i) (@Transfer.Prog.models_empty q8.stage) q29 :);
        have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ σ _ q10 (@Transfer.Prog.models_empty q8.stage) q11 :); have q57 := (fun (q12 : ShelfModel.Sample → ℝ) (q13 : Rep q8.stage a q12) => have q31 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q4 _ a _ q12 q27 q13 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul t a) _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (t * a) _ (fun i => q2
        (q8.run i) * q12 i) q30 q32 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q26) _ q33 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ q12 q48 q13 :);
        have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q47) _ q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (howe σ a) _ (fun i => owe (q10 i) (q12 i)) q27 q50 :);
        have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul t (howe σ a)) _ q51 :); have q53 := (Transfer.tr_eq _ _ (howe (t * σ) (t * a)) _ _ _ q34 q52 :); have q55 := (fun (q54 : ShelfModel.Sample) => q0
        (q9 q54) (q10 q54) (q12 q54) :); (Transfer.doneBase q8.stage _ (Transfer.finish _ _ q53 q55) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8.stage Type ℝ) q57 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q8.stage Type ℝ) q59 :) :); (Transfer.dischargeProof _ _ _ p _ q7 q61 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q62 :)
      exact Transfer.doneClose _ _ q64); clear σ a howe_scale t p; intro t p σ a); exact owe_scale _ _ p

theorem howe_zero : howe 0 a = max a 0 := by (suffices q0 : ∀ (a : ℝ), owe 0 a = max a 0 from (by
                                                 set_option backward.isDefEq.respectTransparency false in
                                                 have q16 := fun (q4 : ShelfModel.Stage) => have q14 := (fun (q5 : ShelfModel.Sample → ℝ) (q6 : @Rep q4 (fixed ℝ) (fun i => ℝ) 0 q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                                   (fixed ℝ) _ 0 _ q5 (@Transfer.Prog.models_empty q4) q6 :); have q12 := (fun (q7 : ShelfModel.Sample → ℝ) (q8 : Rep q4 a q7) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                                   (fixed ℝ) _ a _ q7 q9 q8 :); have q11 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => owe ρ.1.2 ρ.2) _ (fixed ℝ) _ q10 (@Transfer.tr_std q4 Type ℝ) :); (Transfer.doneBase q4 _ q11 :) :);
                                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 Type ℝ) q12 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 Type ℝ) q14 :)
                                                 have q25 := fun (q1 : ShelfModel.Stage) => have q23 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 a q2) => have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q16) _
                                                   (@Transfer.Prog.models_push q1 _ _ _ _ a _ q2 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ _)) q3) :);
                                                   have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ a _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _
                                                   (fun i => 0) q18 (@Transfer.tr_std q1 ℝ 0) :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMaxHy._proof_1 ℝ Real.instMax a 0) _ q19 :); have q22 := (Transfer.finish _ _
                                                   (Transfer.tr_eq _ _ (howe 0 a) _ _ _ q17 q20) (fun (q21 : ShelfModel.Sample) => q0 (q2 q21)) :); (Transfer.doneBase q1 _ q22 :) :);
                                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q23 :)
                                                 exact Transfer.doneClose _ _ q25); clear a howe_zero; intro a); exact owe_zero _

end

def rowe (σ a : g.R) : g.R := g.res (howe σ.val a.val)



section
variable (σ a τ b : g.R)

set_option maxHeartbeats 4000000 in
theorem val_rowe :
    g.Tiny ((rowe σ a).val - howe σ.val a.val) := by unfold rowe; (set_option backward.isDefEq.respectTransparency false in
                                                                   let q2 := howe (R.val σ) (R.val a)
                                                                   let q3 := R.val (res g q2) - q2
                                                                   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                   let q7 := Tropic.Step.one q6
                                                                   let q9 := q2 - R.val (res g q2)
                                                                   let q11 := Tropic.Step.two q6
                                                                   let q12 := Tropic.Op.neg q6 (R.val σ)
                                                                   let q13 := Tropic.Op.sub q6 |R.val σ| q12
                                                                   let q14 := Tropic.Op.sub q6 |R.val a| (R.val a)
                                                                   let q15 := Tropic.Op.sub q6 |R.val σ| (R.val σ)
                                                                   let q16 := Tropic.Op.neg q6 (R.val a)
                                                                   let q17 : (Tropic.Basis q6) := { base := 23, env := Tropic.fork q6 8 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q12) fun h => R.val σ) (Tropic.fork q6 2
                                                                                                      (fun h => Tropic.Step.zero q6) fun h => q13)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => |R.val σ|) fun h => q14) (Tropic.fork q6 6
                                                                                                      (fun h => R.val a) (Tropic.fork q6 7 (fun h => |R.val a|) fun h => |R.val σ| + |R.val a|)))) (Tropic.fork q6 12 (Tropic.fork q6 10
                                                                     (Tropic.fork q6 9 (fun h => Tropic.Op.sub q6 q2 (|R.val σ| + |R.val a|)) fun h => q2) (Tropic.fork q6 11 (fun h => q9) fun h => q7)) (Tropic.fork q6 14 (Tropic.fork q6 13
                                                                     (fun h => q3) fun h => R.val (res g q2)) (Tropic.fork q6 15 (fun h => q15) (Tropic.fork q6 16 (fun h => q16) fun h => Tropic.Op.sub q6 |R.val a| q16)))) }
                                                                   have q18 := Tropic.spot_intro q6 q17 14 (R.val (res g q2)) 23 rfl rfl
                                                                   have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q17 13 q3 23 rfl rfl) _ _ (Tropic.spot_intro q6 q17 10 q2 23 rfl rfl) _ _ q18 (Tropic.Op.subRow q6 (R.val
                                                                     (res g q2)) q2)
                                                                   have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q17 11 q9 23 rfl rfl) _ _ q18 _ _ (Tropic.spot_intro q6 q17 10 q2 23 rfl rfl) (Tropic.Op.subRow q6 q2 (R.val
                                                                     (res g q2)))
                                                                   have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q19) _ (Tropic.Lin.rzNeg _ _ _ q20)
                                                                   have q28 := fun (q26 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q26)
                                                                   have q38 := Tropic.spot_intro q6 q17 4 (|R.val σ|) 23 rfl rfl
                                                                   have q39 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q17 3 q13 23 rfl rfl) _ _ (Tropic.spot_intro q6 q17 0 q12 23 rfl rfl) _ _ q38 (Tropic.Op.subRow q6 (|R.val σ|) q12)
                                                                   have q40 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 q12 _ (@Tropic.spot_intro q6 q17 0 q12 23 rfl rfl) _ _
                                                                     (@Tropic.spot_intro q6 q17 1 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 2 _ 23 rfl rfl) (@Tropic.Op.negRow q6 _))) _ q39
                                                                   have q41 := Tropic.spot_intro q6 q17 7 (|R.val a|) 23 rfl rfl
                                                                   have q42 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q17 5 q14 23 rfl rfl) _ _ (Tropic.spot_intro q6 q17 6 (R.val a) 23 rfl rfl) _ _ q41 (Tropic.Op.subRow q6
                                                                     (|R.val a|) (R.val a))
                                                                   have q43 := Tropic.Lin.rzPlus _ _ _ q42 _ (@Tropic.Lin.rzPlus q6 q17 _ (@Tropic.Lin.radd q6 q17 _ _ q38 _ _ q41 _ _ (@Tropic.spot_intro q6 q17 8 _ 23 rfl rfl) rfl) _
                                                                     (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 9 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 8 _ 23 rfl rfl) q2 _ (Tropic.spot_intro q6 q17 10 q2 23 rfl rfl)
                                                                     (@Tropic.Op.subRow q6 q2 _)))
                                                                   have q44 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzPlus _ _ _ q40 _ q43)
                                                                   have q45 := Tropic.spot_intro q6 q17 2 (Tropic.Step.zero q6) 23 rfl rfl
                                                                   have q46 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) (Tropic.Step.zero q6))
                                                                   have q60 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q17 0 q12 23 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 (R.val σ) 23 rfl rfl) _ _ q45 (Tropic.Op.negRow q6 (R.val σ))
                                                                   have q61 := Tropic.Lin.rzPlus _ _ _ q60 _ (@Tropic.Lin.rzPlus q6 q17 _ (@Tropic.Lin.radd q6 q17 q15 _ (@Tropic.spot_intro q6 q17 15 q15 23 rfl rfl) _ _
                                                                     (Tropic.spot_intro q6 q17 1 (R.val σ) 23 rfl rfl) _ _ q38 (@Tropic.Op.subRow q6 _ _)) _ (@Tropic.Lin.rzNeg q6 q17 _ q39))
                                                                   have q62 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q6))
                                                                   have q63 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q61) (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q45 q62)
                                                                   have q88 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q17 15 q15 23 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 (R.val σ) 23 rfl rfl) _ _ q38 (Tropic.Op.subRow q6
                                                                     (|R.val σ|) (R.val σ))
                                                                   have q89 := Tropic.Lin.rzPlus _ _ _ q88 _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 q16 _ (@Tropic.spot_intro q6 q17 16 q16 23 rfl rfl) _ _
                                                                     (Tropic.spot_intro q6 q17 6 (R.val a) 23 rfl rfl) _ _ q45 (@Tropic.Op.negRow q6 _)))
                                                                   have q90 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 17 _ 23 rfl rfl) q16 _ (@Tropic.spot_intro q6 q17 16 q16 23 rfl rfl) _ _ q41
                                                                     (@Tropic.Op.subRow q6 _ q16)) _ (@Tropic.Lin.rzPlus q6 q17 _ (@Tropic.Lin.radd q6 q17 _ _ q38 _ _ q41 _ _ (@Tropic.spot_intro q6 q17 8 _ 23 rfl rfl) rfl) _
                                                                     (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 9 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 8 _ 23 rfl rfl) q2 _ (Tropic.spot_intro q6 q17 10 q2 23 rfl rfl)
                                                                     (@Tropic.Op.subRow q6 q2 _)))
                                                                   have q91 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzPlus _ _ _ q89 _ q90)
                                                                   have q102 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzPlus q6 q17 _ (@Tropic.Lin.rzNeg q6 q17 _ q60) _ (@Tropic.Lin.rzPlus q6 q17 _
                                                                     (@Tropic.Lin.rzNeg q6 q17 _ q88) _ q39))
                                                                   have q103 := Tropic.Lin.plus _ _ _ _ _ q102 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q45 q46)
                                                                   have q128 := Tropic.spot_intro q6 q17 9 (Tropic.Op.sub q6 q2 (|R.val σ| + |R.val a|)) 23 rfl rfl
                                                                   have q129 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q2 (|R.val σ| + |R.val a|))) (Tropic.Op.leSub q6 q2 (|R.val σ| + |R.val a|)) (@And.right _ _
                                                                     (@howe_bounds _ _))
                                                                   have q151 := Tropic.checked q6 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))))
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                     (Nat.pow 23 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))))) 23 rfl rfl
                                                                   have q153 := fun (q1 : ¬Tiny g q3) => have q25 := (fun (q24 : ¬Tropic.Cmp q6 (v g) q7 q3) => q1 (@Iff.mpr _ _ (@Iff.refl _) q24) :);
                                                                     have q29 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q25) q28 :); have q31 := (fun (q10 : ¬Tropic.Cmp q6 q11 q3 q9) =>
                                                                     have q22 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q17 11 q9 23 rfl rfl) q10 :); have q23 := (Tropic.Lin.plus _ _ _ _ _
                                                                     (Tropic.Lin.ofZero _ _ false q3 _ q21) (Tropic.Pack.spot (Nat.pow 23 11)) q22 :); (Tropic.Lin.finish q6 q17 false q3 true (Tropic.Pack.spot (Nat.pow 23 13))
                                                                     (@Tropic.spot_intro q6 _ 13 q3 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13))
                                                                     (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                     (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))))) (Tropic.Pack.spot (Nat.pow 23 11))) q23 0
                                                                     (@Tropic.checked q6 q17 _ 23 rfl rfl) q29 :) :); have q32 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) q29 :); have q34 := (fun (q8 : ¬Tropic.Cmp q6
                                                                     (v g) q7 q9) => have q33 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 11 q9 23 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 12 q7 23 rfl rfl) q8 q32 _
                                                                     (@Tropic.Mag.plus q6 q17 _ _ (@Tropic.Mag.weak q6 q17 _ _ q7 _ (@Tropic.spot_intro q6 q17 12 q7 23 rfl rfl) q3 _ (Tropic.spot_intro q6 q17 13 q3 23 rfl rfl)
                                                                     (Classical.byContradiction q25) q28 (@Tropic.Mag.rootMark q6 _)) _ (@Tropic.Mag.weak q6 q17 _ q11 q3 _ (Tropic.spot_intro q6 q17 13 q3 23 rfl rfl) q9 _
                                                                     (Tropic.spot_intro q6 q17 11 q9 23 rfl rfl) (Classical.byContradiction q31) q29 (@Tropic.Mag.twoMark q6 _))) (@Tropic.checked q6 q17 _ 23 rfl rfl) :);
                                                                     (Tropic.Mag.finish _ _ q33 :) :); have q36 := (fun (q4 : Tropic.Cmp q6 (v g) q2 q7) => @Iff.mp _ (¬Tropic.Cmp q6 (v g) q7 q9) (@Iff.refl _) (@Tropic.Op.impApp _ _
                                                                     (@res_approx g q2) q4) (Classical.byContradiction q34) :); have q52 := (fun (q47 : Tropic.Promo q6 false q2 (R.val σ)) => have q48 := (Tropic.Step.cmp_link _ q11 _ _
                                                                     (Tropic.Step.promo_cmp _ _ _ _ q47) (Tropic.Step.cmp_z _ _ _ _ q36) :); have q49 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 1 (R.val σ) 23 rfl rfl) _ _
                                                                     (Tropic.spot_intro q6 q17 12 q7 23 rfl rfl) (@R.mod g σ) q48 (Tropic.Mag.rootMark q6 (v g)) :); have q50 := (Tropic.Mag.weak _ _ _ q11 _ _
                                                                     (Tropic.spot_intro q6 q17 10 q2 23 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 (R.val σ) 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q47) (Tropic.Step.cmp_z _ _ _ _ q36)
                                                                     (Tropic.Mag.twoMark q6 (v g)) :); have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 12 q7 23 rfl rfl) _ _
                                                                     (Tropic.spot_intro q6 q17 10 q2 23 rfl rfl) q36 q28 _ (Tropic.Mag.plus _ _ _ _ q49 _ q50) (@Tropic.checked q6 q17 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q51 :) :);
                                                                     have q53 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q17 1 (R.val σ) 23 rfl rfl) q52 :); have q54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                     (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q45 q46) (Tropic.Pack.spot (Nat.pow 23 1)) q53 :); have q58 := (fun (q56 : Tropic.Cmp q6 q11 q2
                                                                     (R.val σ)) => have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 12 q7 23 rfl rfl) _ _ (Tropic.spot_intro q6 q17 10 q2 23 rfl rfl) q36 q28 _
                                                                     (@Tropic.Mag.plus q6 q17 _ _ (@Tropic.Mag.weak q6 q17 _ _ _ _ (Tropic.spot_intro q6 q17 1 (R.val σ) 23 rfl rfl) q7 _ (Tropic.spot_intro q6 q17 12 q7 23 rfl rfl)
                                                                     (@R.mod g σ) (@Tropic.Step.cmp_link q6 q11 q2 _ q56 (Tropic.Step.cmp_z _ _ _ _ q36)) (Tropic.Mag.rootMark q6 (v g))) _ (@Tropic.Mag.weak q6 q17 _ q11 q2 _
                                                                     (Tropic.spot_intro q6 q17 10 q2 23 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 (R.val σ) 23 rfl rfl) q56 (Tropic.Step.cmp_z _ _ _ _ q36) (Tropic.Mag.twoMark q6 (v g))))
                                                                     (@Tropic.checked q6 q17 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q57 :) :); have q81 := (fun (q55 : Tropic.Cmp q6 q11 q2 q13) => have q68 := (fun
                                                                     (q66 : ¬Tropic.Good q6 false false q15) => Tropic.Step.cmp_link _ _ _ _ q55 (Tropic.Step.cmp_z _ _ _ _ q36) (Tropic.Op.maxComp q6 (R.val σ) q12 q66) :);
                                                                     have q69 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q68) :); have q70 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _
                                                                     (Tropic.spot_intro q6 q17 15 q15 23 rfl rfl) q69 :); have q75 := (fun (q72 : Tropic.Good q6 true true q13) => have q73 := (Tropic.Step.sign_zero _ q13 (Tropic.Op.maxY q6
                                                                     (R.val σ) q12) q72 :); (Tropic.Step.cmp_link _ _ _ _ q55 (Tropic.Step.cmp_z _ _ _ _ q36) q73 :) :); have q77 := (fun (q59 : ¬Tropic.Promo q6 true q13 (R.val σ)) =>
                                                                     have q64 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q17 1 (R.val σ) 23 rfl rfl) q59 :); have q65 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                                                                     (Tropic.Pack.spot (Nat.pow 23 1))) q64 2 :); have q71 := (Tropic.Lin.plus _ _ _ _ _ q65 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15))) q70 :);
                                                                     (Tropic.Lin.finish q6 q17 true q13 true (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.spot_intro q6 q17 3 q13 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 15)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                     (Nat.pow 23 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap
                                                                     (Tropic.Pack.spot (Nat.pow 23 4))))))) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) 2)
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15))))) (Tropic.Lin.plus _ _ _ _ _ q63 _ q71) 0 (@Tropic.checked q6 q17 _ 23 rfl rfl) q75 :) :);
                                                                     have q78 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q77) :); have q79 := (Tropic.Step.cmp_link _ _ _ _ q55 (Tropic.Step.cmp_z _ _ _ _ q36) :);
                                                                     have q80 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 1 (R.val σ) 23 rfl rfl) _ _ (Tropic.spot_intro q6 q17 10 q2 23 rfl rfl) q58
                                                                     (Tropic.Step.cmp_link _ q11 _ _ q78 q79) _ (@Tropic.Mag.plus q6 q17 q11 _ (@Tropic.Mag.weak q6 q17 q11 q11 q2 _ (Tropic.spot_intro q6 q17 10 q2 23 rfl rfl) q13 _
                                                                     (Tropic.spot_intro q6 q17 3 q13 23 rfl rfl) q55 (Tropic.Step.cmp_z _ _ _ _ q36) (@Tropic.Mag.rootMark q6 q11)) _ (@Tropic.Mag.weak q6 q17 q11 q11 q13 _
                                                                     (Tropic.spot_intro q6 q17 3 q13 23 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 (R.val σ) 23 rfl rfl) q78 q79 (@Tropic.Mag.rootMark q6 q11)))
                                                                     (@Tropic.checked q6 q17 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q80 :) :); have q82 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                     (Tropic.spot_intro q6 q17 3 q13 23 rfl rfl) q81 :); have q97 := (fun (q92 : Tropic.Promo q6 true q2 (R.val σ)) => have q93 := (Tropic.Step.cmp_link _ q11 _ _
                                                                     (Tropic.Step.promo_cmp _ _ _ _ q92) (Tropic.Step.cmp_z _ _ _ _ q36) :); have q94 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 1 (R.val σ) 23 rfl rfl) _ _
                                                                     (Tropic.spot_intro q6 q17 12 q7 23 rfl rfl) (@R.mod g σ) q93 (Tropic.Mag.rootMark q6 (v g)) :); have q95 := (Tropic.Mag.weak _ _ _ q11 _ _
                                                                     (Tropic.spot_intro q6 q17 10 q2 23 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 (R.val σ) 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q92) (Tropic.Step.cmp_z _ _ _ _ q36)
                                                                     (Tropic.Mag.twoMark q6 (v g)) :); have q96 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 12 q7 23 rfl rfl) _ _
                                                                     (Tropic.spot_intro q6 q17 10 q2 23 rfl rfl) q36 q28 _ (Tropic.Mag.plus _ _ _ _ q94 _ q95) (@Tropic.checked q6 q17 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q96 :) :);
                                                                     have q98 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q17 1 (R.val σ) 23 rfl rfl) q97 :); have q99 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                     (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q45 q46) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) q98 :); have q118 := (fun
                                                                     (q100 : Tropic.Cmp q6 q11 q2 q15) => have q106 := (Tropic.Step.cmp_link _ _ _ _ q100 (Tropic.Step.cmp_z _ _ _ _ q36) :); have q107 := (Tropic.Step.of_zero _ q13 true
                                                                     (Tropic.Op.maxComp q6 (R.val σ) q12 q106) :); have q108 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q6 q17 3 q13 23 rfl rfl) q107 :); have q113 := (fun
                                                                     (q110 : Tropic.Good q6 true true q15) => have q111 := (Tropic.Step.sign_zero _ q15 (Tropic.Op.maxX q6 (R.val σ) q12) q110 :); (Tropic.Step.cmp_link _ _ _ _ q100
                                                                     (Tropic.Step.cmp_z _ _ _ _ q36) q111 :) :); have q115 := (fun (q101 : ¬Tropic.Promo q6 false q15 (R.val σ)) => have q104 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                     (Tropic.spot_intro q6 q17 1 (R.val σ) 23 rfl rfl) q101 :); have q105 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 1)) q104 2 :);
                                                                     have q109 := (Tropic.Lin.plus _ _ _ _ _ q105 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) q108 :); (Tropic.Lin.finish q6 q17 true q15 true (Tropic.Pack.spot
                                                                     (Nat.pow 23 15)) (Tropic.spot_intro q6 q17 15 q15 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                     (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 15)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))))
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))))
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 2) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                     (Nat.pow 23 3))))) (Tropic.Lin.plus _ _ _ _ _ q103 _ q109) 0 (@Tropic.checked q6 q17 _ 23 rfl rfl) q113 :) :); have q116 := (Tropic.Step.promo_cmp _ _ _ _
                                                                     (Classical.byContradiction q115) :); have q117 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 1 (R.val σ) 23 rfl rfl) _ _
                                                                     (Tropic.spot_intro q6 q17 10 q2 23 rfl rfl) q58 (Tropic.Step.cmp_link _ q11 _ _ q116 q106) _ (@Tropic.Mag.plus q6 q17 q11 _ (@Tropic.Mag.weak q6 q17 q11 q11 q2 _
                                                                     (Tropic.spot_intro q6 q17 10 q2 23 rfl rfl) q15 _ (Tropic.spot_intro q6 q17 15 q15 23 rfl rfl) q100 (Tropic.Step.cmp_z _ _ _ _ q36) (@Tropic.Mag.rootMark q6 q11)) _
                                                                     (@Tropic.Mag.weak q6 q17 q11 q11 q15 _ (Tropic.spot_intro q6 q17 15 q15 23 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 (R.val σ) 23 rfl rfl) q116 q106
                                                                     (@Tropic.Mag.rootMark q6 q11))) (@Tropic.checked q6 q17 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q117 :) :); have q119 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                     (Tropic.spot_intro q6 q17 15 q15 23 rfl rfl) q118 :); have q125 := (fun (q120 : Tropic.Promo q6 false q2 (R.val a)) => have q121 := (Tropic.Step.cmp_link _ q11 _ _
                                                                     (Tropic.Step.promo_cmp _ _ _ _ q120) (Tropic.Step.cmp_z _ _ _ _ q36) :); have q122 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 6 (R.val a) 23 rfl rfl) _ _
                                                                     (Tropic.spot_intro q6 q17 12 q7 23 rfl rfl) (@R.mod g a) q121 (Tropic.Mag.rootMark q6 (v g)) :); have q123 := (Tropic.Mag.weak _ _ _ q11 _ _
                                                                     (Tropic.spot_intro q6 q17 10 q2 23 rfl rfl) _ _ (Tropic.spot_intro q6 q17 6 (R.val a) 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q120) (Tropic.Step.cmp_z _ _ _ _ q36)
                                                                     (Tropic.Mag.twoMark q6 (v g)) :); have q124 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 12 q7 23 rfl rfl) _ _
                                                                     (Tropic.spot_intro q6 q17 10 q2 23 rfl rfl) q36 q28 _ (Tropic.Mag.plus _ _ _ _ q122 _ q123) (@Tropic.checked q6 q17 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q124 :) :);
                                                                     have q126 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q17 6 (R.val a) 23 rfl rfl) q125 :); have q127 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                     (Tropic.Pack.spot (Nat.pow 23 15))) q119 (Tropic.Pack.spot (Nat.pow 23 6)) q126 :); have q135 := (fun (q133 : Tropic.Good q6 true true q2) =>
                                                                     have q134 := (Tropic.Step.sign_zero q6 q2 (@And.left _ _ (@howe_bounds _ _)) q133 :); (Tropic.Step.cmp_z _ _ _ _ q36 q134 :) :); have q137 := (fun
                                                                     (q87 : ¬Tropic.Cmp q6 q11 q2 (Tropic.Op.sub q6 |R.val a| q16)) => have q130 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q6 q17 17 _ 23 rfl rfl) q87 :);
                                                                     have q131 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17))) q130 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))
                                                                     (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q128 q129) :); have q132 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q91 _ q99) _
                                                                     (Tropic.Lin.plus _ _ _ _ _ q127 _ q131) :); (Tropic.Lin.finish q6 q17 true q2 true (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.spot_intro q6 q17 10 q2 23 rfl rfl)
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 15)) (Tropic.Pack.spot
                                                                     (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16))
                                                                     (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                     (Nat.pow 23 17)) (Tropic.Pack.spot (Nat.pow 23 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                     (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                     (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                     (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                     (Nat.pow 23 15))) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                     (Nat.pow 23 9)))))) q132 0 (@Tropic.checked q6 q17 _ 23 rfl rfl) q135 :) :); have q139 := (fun (q86 : ¬Tropic.Good q6 false false q14) => Tropic.Step.cmp_link _ _ _ _
                                                                     (Classical.byContradiction q137) (Tropic.Step.cmp_z _ _ _ _ q36) (Tropic.Op.maxComp q6 (R.val a) q16 q86) :); have q141 := (fun (q85 : Tropic.Cmp q6 q11 q2 q14) =>
                                                                     Tropic.Step.cmp_link _ _ _ _ q85 (Tropic.Step.cmp_z _ _ _ _ q36) (Classical.byContradiction q139) :); have q142 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                     (Tropic.spot_intro q6 q17 5 q14 23 rfl rfl) q141 :); have q143 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) q142 (Tropic.Pack.swap
                                                                     (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q128 q129) :); have q146 := (fun (q37 : ¬Tropic.Promo q6 true q2 (R.val a)) =>
                                                                     have q83 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q17 6 (R.val a) 23 rfl rfl) q37 :); have q84 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                     (Tropic.Pack.spot (Nat.pow 23 3))) q82 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) q83 :); have q144 := (Tropic.Lin.plus _ _ _ _ _
                                                                     (Tropic.Lin.plus _ _ _ _ _ q44 _ q54) _ (Tropic.Lin.plus _ _ _ _ _ q84 _ q143) :); (Tropic.Lin.finish q6 q17 true q2 true (Tropic.Pack.spot (Nat.pow 23 10))
                                                                     (Tropic.spot_intro q6 q17 10 q2 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                     (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                     (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.plus
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))))))
                                                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                                     (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))))) q144 0 (@Tropic.checked q6 q17 _ 23 rfl rfl) q135 :) :); have q147 := (Tropic.Step.promo_cmp _ _ _ _
                                                                     (Classical.byContradiction q146) :); have q148 := (Tropic.Step.cmp_link _ q11 _ _ q147 (Tropic.Step.cmp_z _ _ _ _ q36) :); have q149 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                     (Tropic.spot_intro q6 q17 6 (R.val a) 23 rfl rfl) _ _ (Tropic.spot_intro q6 q17 12 q7 23 rfl rfl) (@R.mod g a) q148 (Tropic.Mag.rootMark q6 (v g)) :);
                                                                     have q150 := (Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q6 q17 10 q2 23 rfl rfl) _ _ (Tropic.spot_intro q6 q17 6 (R.val a) 23 rfl rfl) q147
                                                                     (Tropic.Step.cmp_z _ _ _ _ q36) (Tropic.Mag.twoMark q6 (v g)) :); have q152 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 12 q7 23 rfl rfl) _ _
                                                                     (Tropic.spot_intro q6 q17 10 q2 23 rfl rfl) q36 q28 _ (Tropic.Mag.plus _ _ _ _ q149 _ q150) q151 :); (Tropic.Mag.finish _ _ q152 :)
                                                                   exact Classical.byContradiction q153)

set_option maxHeartbeats 4000000 in
theorem res_owe {σ a : ℝˢ} (s : g.Mod σ) (m : g.Mod a) :
    g.res (howe σ a) = rowe (g.res σ) (g.res a) := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := howe σ a
   let q3 := rowe (res g σ) (res g a)
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Tropic.Step.two q6
   let q8 := R.val q3
   let q10 := Tropic.Step.one q6
   let q12 := R.val (res g q2)
   let q13 := q2 - q12
   let q15 := Tropic.Op.sub q6 q12 q8
   have q16 := Tropic.Op.subRow q6 q2 (howe (R.val (res g σ)) (R.val (res g a)))
   let q17 := q2 - howe (R.val (res g σ)) (R.val (res g a))
   let q18 := |q17|
   let q19 := Tropic.Op.sub q6 q18 (Tropic.Op.neg q6 q17)
   let q20 := Tropic.Op.sub q6 q18 q17
   let q21 := q8 - howe (R.val (res g σ)) (R.val (res g a))
   let q22 := σ - R.val (res g σ)
   let q23 := Tropic.Op.sub q6 |q22| q22
   let q24 := a - R.val (res g a)
   let q25 := Tropic.Op.neg q6 q24
   let q26 := Tropic.Op.sub q6 |q24| q25
   let q27 := Tropic.Op.sub q6 |q24| q24
   let q28 : (Tropic.Basis q6) := { base := 53, env := Tropic.fork q6 12 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => q2) fun h => q15)) (Tropic.fork q6 3 (fun h => q19) (Tropic.fork q6 4
                                      (fun h => q13) fun h => q10))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q12) (Tropic.fork q6 7 (fun h => q17) fun h => howe (R.val (res g σ)) (R.val (res g a)))) (Tropic.fork q6 10
                                      (Tropic.fork q6 9 (fun h => Tropic.Op.neg q6 q17) fun h => Tropic.Step.zero q6) (Tropic.fork q6 11 (fun h => q20) fun h => q18)))) (Tropic.fork q6 18 (Tropic.fork q6 15 (Tropic.fork q6 13 (fun h => q21)
     (Tropic.fork q6 14 (fun h => q22) fun h => Tropic.Op.neg q6 q22)) (Tropic.fork q6 16 (fun h => q23) (Tropic.fork q6 17 (fun h => |q22|) fun h => Tropic.Op.sub q6 |q22| (Tropic.Op.neg q6 q22)))) (Tropic.fork q6 21 (Tropic.fork q6 19
     (fun h => q24) (Tropic.fork q6 20 (fun h => q25) fun h => q26)) (Tropic.fork q6 23 (Tropic.fork q6 22 (fun h => |q24|) fun h => |q22| + |q24|) (Tropic.fork q6 24 (fun h => Tropic.Op.sub q6 q18 (|q22| + |q24|)) fun h => q27)))) }
   have q29 := Tropic.spot_intro q6 q28 8 (howe (R.val (res g σ)) (R.val (res g a))) 53 rfl rfl
   have q30 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q28 7 q17 53 rfl rfl) _ _ q29 _ _ (Tropic.spot_intro q6 q28 1 q2 53 rfl rfl) q16
   have q31 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q30) 2
   have q32 := Tropic.Lin.rzPlus _ _ _ q31 _ (@Tropic.Lin.radd q6 q28 _ _ (@Tropic.spot_intro q6 q28 9 _ 53 rfl rfl) q17 _ (Tropic.spot_intro q6 q28 7 q17 53 rfl rfl) _ _ (@Tropic.spot_intro q6 q28 10 _ 53 rfl rfl)
     (@Tropic.Op.negRow q6 q17))
   have q33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q6 _ _ (@Tropic.Lin.radd q6 _ q15 _ (@Tropic.spot_intro q6 _ 2 q15 53 rfl rfl) q8 _ (@Tropic.spot_intro q6 _ 0 q8 53 rfl rfl) q12 _ (@Tropic.spot_intro q6 _ 6 q12 53 rfl rfl)
     (@Tropic.Op.subRow q6 q12 q8)) 2) _ q32
   have q34 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q28 11 q20 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 7 q17 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 12 q18 53 rfl rfl) (Tropic.Op.subRow q6 q18 q17)
   have q35 := Tropic.Lin.rzPlus _ _ _ q34 _ (@Tropic.Lin.rzNeg q6 q28 _ (@Tropic.Lin.radd q6 q28 q19 _ (@Tropic.spot_intro q6 q28 3 q19 53 rfl rfl) _ _ (@Tropic.spot_intro q6 q28 9 _ 53 rfl rfl) q18 _
     (Tropic.spot_intro q6 q28 12 q18 53 rfl rfl) (@Tropic.Op.subRow q6 q18 _)))
   have q36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q6 q28 _ (@Tropic.Lin.radd q6 q28 q13 _ (@Tropic.spot_intro q6 q28 4 q13 53 rfl rfl) q12 _ (@Tropic.spot_intro q6 q28 6 q12 53 rfl rfl) q2 _
     (Tropic.spot_intro q6 q28 1 q2 53 rfl rfl) (@Tropic.Op.subRow q6 q2 q12)) 2) _ (@Tropic.Lin.rzTimes q6 q28 _ (@Tropic.Lin.radd q6 q28 q21 _ (@Tropic.spot_intro q6 q28 13 q21 53 rfl rfl) _ _ q29 q8 _
     (@Tropic.spot_intro q6 q28 0 q8 53 rfl rfl) (@Tropic.Op.subRow q6 q8 _)) 2)
   have q37 := Tropic.Lin.rzPlus _ _ _ q33 _ (Tropic.Lin.rzPlus _ _ _ q35 _ q36)
   have q38 := Tropic.spot_intro q6 q28 10 (Tropic.Step.zero q6) 53 rfl rfl
   have q39 := Tropic.Lin.ofGood _ _ false q15 false _ _ q38 rfl
   have q52 := @Iff.mp _ (¬Tropic.Cmp q6 (v g) q10 q21) (@Iff.refl _) (@val_rowe g (res g σ) (res g a))
   have q58 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q28 20 q25 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 19 q24 53 rfl rfl) _ _ q38 (Tropic.Op.negRow q6 q24)
   have q59 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q28 25 q27 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 19 q24 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 22 (|q24|) 53 rfl rfl) (Tropic.Op.subRow q6 (|q24|) q24)
   have q60 := Tropic.Lin.rzPlus _ _ _ q59 _ (@Tropic.Lin.rzNeg q6 q28 _ (@Tropic.Lin.radd q6 q28 q26 _ (Tropic.spot_intro q6 q28 21 q26 53 rfl rfl) q25 _ (Tropic.spot_intro q6 q28 20 q25 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 22
     (|q24|) 53 rfl rfl) (@Tropic.Op.subRow q6 _ q25)))
   have q61 := Tropic.Lin.ofZero _ _ true q26 _ (Tropic.Lin.rzPlus _ _ _ q58 _ q60)
   have q62 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q6))
   have q63 := Tropic.Lin.plus _ _ _ _ _ q61 (Tropic.Pack.spot (Nat.pow 53 10)) (Tropic.Lin.ofGood _ _ _ q26 _ _ _ q38 q62)
   have q68 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q28 _ (@Tropic.Lin.radd q6 q28 q19 _ (@Tropic.spot_intro q6 q28 3 q19 53 rfl rfl) _ _ (@Tropic.spot_intro q6 q28 9 _ 53 rfl rfl) q18 _ (Tropic.spot_intro q6 q28 12 q18 53 rfl rfl)
     (@Tropic.Op.subRow q6 q18 _))) _ (@Tropic.Lin.rzTimes q6 q28 _ (@Tropic.Lin.radd q6 q28 q23 _ (@Tropic.spot_intro q6 q28 16 q23 53 rfl rfl) q22 _ (@Tropic.spot_intro q6 q28 14 q22 53 rfl rfl) _ _
     (@Tropic.spot_intro q6 q28 17 _ 53 rfl rfl) (@Tropic.Op.subRow q6 _ q22)) 2)
   have q69 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q6 q28 _ (@Tropic.Lin.radd q6 q28 _ _ (@Tropic.spot_intro q6 q28 9 _ 53 rfl rfl) q17 _ (Tropic.spot_intro q6 q28 7 q17 53 rfl rfl) _ _ q38 (@Tropic.Op.negRow q6 q17)) _
     (@Tropic.Lin.rzNeg q6 q28 _ q34)) _ q68
   have q70 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q6 q28 _ (@Tropic.Lin.rzNeg q6 q28 _ q58) 2) _ (@Tropic.Lin.rzTimes q6 q28 _ (@Tropic.Lin.radd q6 q28 q26 _ (Tropic.spot_intro q6 q28 21 q26 53 rfl rfl) q25 _
     (Tropic.spot_intro q6 q28 20 q25 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 22 (|q24|) 53 rfl rfl) (@Tropic.Op.subRow q6 _ q25)) 2)
   have q71 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q6 q28 _ (@Tropic.Lin.radd q6 q28 _ _ (@Tropic.spot_intro q6 q28 17 _ 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 22 (|q24|) 53 rfl rfl) _ _
     (@Tropic.spot_intro q6 q28 23 _ 53 rfl rfl) rfl) 2) _ (@Tropic.Lin.rzTimes q6 q28 _ (@Tropic.Lin.radd q6 q28 _ _ (@Tropic.spot_intro q6 q28 24 _ 53 rfl rfl) _ _ (@Tropic.spot_intro q6 q28 23 _ 53 rfl rfl) q18 _
     (Tropic.spot_intro q6 q28 12 q18 53 rfl rfl) (@Tropic.Op.subRow q6 q18 _)) 2)
   have q72 := Tropic.Lin.rzPlus _ _ _ q69 _ (Tropic.Lin.rzPlus _ _ _ q70 _ q71)
   have q73 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) (Tropic.Step.zero q6))
   have q74 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q20 _ q72) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 10))) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q38 q73)
   have q75 := Tropic.Lin.ofGood _ _ true q20 false _ _ (Tropic.spot_intro q6 q28 3 q19 53 rfl rfl) (@Tropic.Op.maxY q6 q17 _)
   have q91 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q28 _ (@Tropic.Lin.radd q6 q28 q23 _ (Tropic.spot_intro q6 q28 16 q23 53 rfl rfl) q22 _ (Tropic.spot_intro q6 q28 14 q22 53 rfl rfl) _ _
     (@Tropic.spot_intro q6 q28 17 _ 53 rfl rfl) (@Tropic.Op.subRow q6 _ q22))) _ (@Tropic.Lin.radd q6 q28 _ _ (@Tropic.spot_intro q6 q28 18 _ 53 rfl rfl) _ _ (@Tropic.spot_intro q6 q28 15 _ 53 rfl rfl) _ _
     (@Tropic.spot_intro q6 q28 17 _ 53 rfl rfl) (@Tropic.Op.subRow q6 _ _))
   have q92 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q28 _ (@Tropic.Lin.radd q6 q28 _ _ (@Tropic.spot_intro q6 q28 15 _ 53 rfl rfl) q22 _ (Tropic.spot_intro q6 q28 14 q22 53 rfl rfl) _ _ q38 (@Tropic.Op.negRow q6 q22))) _ q91
   have q93 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q23 _ q92) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 10))) (Tropic.Lin.ofGood _ _ _ q23 _ _ _ q38 q73)
   have q96 := Tropic.spot_intro q6 q28 18 (Tropic.Op.sub q6 |q22| (Tropic.Op.neg q6 q22)) 53 rfl rfl
   have q120 := Tropic.spot_intro q6 q28 24 (Tropic.Op.sub q6 q18 (|q22| + |q24|)) 53 rfl rfl
   have q121 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q18 (|q22| + |q24|))) (@Tropic.Op.leSub q6 q18 _) (howe_lip σ a (R.val (res g σ)) (R.val (res g a)))
   have q122 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 24))) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q120 q121) 2
   have q155 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q28 _ q58) _ (@Tropic.Lin.rzPlus q6 q28 _ (@Tropic.Lin.rzNeg q6 q28 _ q59) _ (@Tropic.Lin.radd q6 q28 q26 _ (Tropic.spot_intro q6 q28 21 q26 53 rfl rfl) q25 _
     (Tropic.spot_intro q6 q28 20 q25 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 22 (|q24|) 53 rfl rfl) (@Tropic.Op.subRow q6 _ q25)))
   have q156 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q27 _ q155) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 10))) (Tropic.Lin.ofGood _ _ _ q27 _ _ _ q38 q73)
   have q160 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q28 _ q34) _ (@Tropic.Lin.rzNeg q6 q28 _ (@Tropic.Lin.radd q6 q28 q19 _ (Tropic.spot_intro q6 q28 3 q19 53 rfl rfl) _ _ (@Tropic.spot_intro q6 q28 9 _ 53 rfl rfl) q18 _
     (Tropic.spot_intro q6 q28 12 q18 53 rfl rfl) (@Tropic.Op.subRow q6 q18 _)))
   have q161 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q28 _ _ (@Tropic.spot_intro q6 q28 9 _ 53 rfl rfl) q17 _ (Tropic.spot_intro q6 q28 7 q17 53 rfl rfl) _ _ q38 (@Tropic.Op.negRow q6 q17)) _ q160
   have q162 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q6 q28 _ (@Tropic.Lin.radd q6 q28 q23 _ (Tropic.spot_intro q6 q28 16 q23 53 rfl rfl) q22 _ (Tropic.spot_intro q6 q28 14 q22 53 rfl rfl) _ _
     (@Tropic.spot_intro q6 q28 17 _ 53 rfl rfl) (@Tropic.Op.subRow q6 _ q22)) 2) _ (@Tropic.Lin.rzTimes q6 q28 _ q59 2)
   have q163 := Tropic.Lin.rzPlus _ _ _ q161 _ (Tropic.Lin.rzPlus _ _ _ q162 _ q71)
   have q164 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q19 _ q163) (Tropic.Pack.spot (Nat.pow 53 10)) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q38 q62)
   have q165 := Tropic.Lin.ofGood _ _ true q19 false _ _ (Tropic.spot_intro q6 q28 11 q20 53 rfl rfl) (@Tropic.Op.maxX q6 q17 _)
   have q206 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 24))) (@Tropic.Lin.ofGood q6 q28 _ q19 _ _ _ q120 q121) 2
   have q246 := Tropic.checked q6 q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 5))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 1)))))) 53 rfl rfl
   have q250 := Tropic.Lin.ofZero _ _ false q15 _ (@Tropic.Lin.rzNeg q6 q28 _ (@Tropic.Lin.radd q6 q28 q15 _ (Tropic.spot_intro q6 q28 2 q15 53 rfl rfl) q8 _ (Tropic.spot_intro q6 q28 0 q8 53 rfl rfl) q12 _
     (@Tropic.spot_intro q6 q28 6 q12 53 rfl rfl) (@Tropic.Op.subRow q6 q12 q8)))
   have q253 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q6 q28 _ q30 2) _ (@Tropic.Lin.rzNeg q6 q28 _ (@Tropic.Lin.radd q6 q28 _ _ (@Tropic.spot_intro q6 q28 9 _ 53 rfl rfl) q17 _ (Tropic.spot_intro q6 q28 7 q17 53 rfl rfl) _ _ q38
     (@Tropic.Op.negRow q6 q17)))
   have q254 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q6 q28 _ (@Tropic.Lin.radd q6 q28 q21 _ (Tropic.spot_intro q6 q28 13 q21 53 rfl rfl) _ _ q29 q8 _ (Tropic.spot_intro q6 q28 0 q8 53 rfl rfl) (@Tropic.Op.subRow q6 q8 _))) 2
   have q255 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q28 q19 _ (Tropic.spot_intro q6 q28 3 q19 53 rfl rfl) _ _ (@Tropic.spot_intro q6 q28 9 _ 53 rfl rfl) q18 _ (Tropic.spot_intro q6 q28 12 q18 53 rfl rfl)
     (@Tropic.Op.subRow q6 q18 _)) _ q254
   have q256 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q28 _ q34) _ q255
   have q257 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzPlus _ _ _ q253 _ q256)
   have q267 := Tropic.Lin.ofGood _ _ true q2 false _ _ (Tropic.spot_intro q6 q28 11 q20 53 rfl rfl) (@Tropic.Op.maxX q6 q17 _)
   have q300 := fun (q1 : ¬res g q2 = q3) => have q44 := (fun (q42 : Tropic.Good q6 false false q15) => q1 (@Iff.mpr _ _ (@RTrop.eq g _ q3) (@Iff.mpr _ _ (@Tropic.Op.eqSub q6 q12 q8) q42)) :); have q48 := (fun (q47 : q12 = q8) => q1
     (@Iff.mpr _ _ (@RTrop.eq g _ q3) q47) :); have q49 := (Tropic.Op.impApp _ _ (@R.gap g (res g q2) q3) (Iff.mpr (@Iff.refl _) q48) :); have q51 := (fun (q46 : ¬Tropic.Cmp q6 (v g) q10 q15) => @Iff.mp _ (¬¬Grow (v g) 1 (q12 - q8))
     (@Iff.refl _) q49 (@Iff.mpr _ _ (@Iff.refl _) q46) :); have q53 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q28 5 q10 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 2 q15 53 rfl rfl) (Classical.byContradiction q51)
     (Tropic.Step.cmp_z _ _ _ _ q52) (Tropic.Mag.rootMark q6 (v g)) :); have q144 := (fun (q40 : Tropic.Cmp q6 q7 q15 q20) => have q56 := (fun (q41 : Tropic.Cmp q6 q7 q20 q24) => have q45 := (Tropic.Step.cmp_link _ _ _ _ q41
     (Tropic.Step.cmp_link _ _ _ _ q40 q44) :); have q54 := (Tropic.Mag.plus _ _ _ _ q53 _ (@Tropic.Mag.plus q6 q28 _ _ (@Tropic.Mag.weak q6 q28 _ q7 q20 _ (Tropic.spot_intro q6 q28 11 q20 53 rfl rfl) q24 _
     (Tropic.spot_intro q6 q28 19 q24 53 rfl rfl) q41 (Tropic.Step.cmp_link _ _ _ _ q40 q44) (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q28 _ q7 q15 _ (Tropic.spot_intro q6 q28 2 q15 53 rfl rfl) q20 _
     (Tropic.spot_intro q6 q28 11 q20 53 rfl rfl) q40 q44 (@Tropic.Mag.twoMark q6 _))) :); have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q28 19 q24 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 5 q10 53 rfl rfl)
     (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@res_approx g a) m)) q45 _ q54 (@Tropic.checked q6 q28 _ 53 rfl rfl) :); (Tropic.Mag.finish _ _ q55 :) :); have q80 := (fun (q76 : Tropic.Promo q6 true q20 q22) =>
     have q77 := (Tropic.Step.cmp_link _ q7 _ _ (Tropic.Step.promo_cmp _ _ _ _ q76) (Tropic.Step.cmp_link _ _ _ _ q40 q44) :); have q78 := (Tropic.Mag.plus _ _ _ _ q53 _ (@Tropic.Mag.plus q6 q28 _ _ (@Tropic.Mag.weak q6 q28 _ q7 q20 _
     (Tropic.spot_intro q6 q28 11 q20 53 rfl rfl) q22 _ (Tropic.spot_intro q6 q28 14 q22 53 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q76) (Tropic.Step.cmp_link _ _ _ _ q40 q44) (@Tropic.Mag.twoMark q6 _)) _
     (@Tropic.Mag.weak q6 q28 _ q7 q15 _ (Tropic.spot_intro q6 q28 2 q15 53 rfl rfl) q20 _ (Tropic.spot_intro q6 q28 11 q20 53 rfl rfl) q40 q44 (@Tropic.Mag.twoMark q6 _))) :); have q79 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q6 q28 14 q22 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 5 q10 53 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@res_approx g σ) s)) q77 _ q78 (@Tropic.checked q6 q28 _ 53 rfl rfl) :);
     (Tropic.Mag.finish _ _ q79 :) :); have q81 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q28 14 q22 53 rfl rfl) q80 :); have q82 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 14))) q81 2 :);
     have q83 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 53 3)) q75 _ q82 :); have q89 := (fun (q85 : Tropic.Cmp q6 q7 q20 q22) => have q86 := (Tropic.Step.cmp_link _ _ _ _ q85 (Tropic.Step.cmp_link _ _ _ _ q40 q44) :);
     have q87 := (Tropic.Mag.plus _ _ _ _ q53 _ (@Tropic.Mag.plus q6 q28 _ _ (@Tropic.Mag.weak q6 q28 _ q7 q20 _ (Tropic.spot_intro q6 q28 11 q20 53 rfl rfl) q22 _ (Tropic.spot_intro q6 q28 14 q22 53 rfl rfl) q85
     (Tropic.Step.cmp_link _ _ _ _ q40 q44) (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q28 _ q7 q15 _ (Tropic.spot_intro q6 q28 2 q15 53 rfl rfl) q20 _ (Tropic.spot_intro q6 q28 11 q20 53 rfl rfl) q40 q44
     (@Tropic.Mag.twoMark q6 _))) :); have q88 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q28 14 q22 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 5 q10 53 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _
     (@res_approx g σ) s)) q86 _ q87 (@Tropic.checked q6 q28 _ 53 rfl rfl) :); (Tropic.Mag.finish _ _ q88 :) :); have q108 := (fun (q84 : Tropic.Cmp q6 q7 q20 q23) => have q97 := (Tropic.Step.of_zero _
     (Tropic.Op.sub q6 |q22| (Tropic.Op.neg q6 q22)) true (@Tropic.Op.maxComp q6 q22 _ (@Tropic.Step.cmp_link q6 q7 q20 q23 q84 (Tropic.Step.cmp_link _ _ _ _ q40 q44))) :); have q102 := (fun (q99 : Tropic.Good q6 true true q23) =>
     have q100 := (Tropic.Step.sign_zero _ q23 (@Tropic.Op.maxX q6 q22 _) q99 :); (Tropic.Step.cmp_link _ _ _ _ q84 (Tropic.Step.cmp_link _ _ _ _ q40 q44) q100 :) :); have q104 := (fun (q90 : ¬Tropic.Promo q6 false q23 q22) =>
     have q94 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q28 14 q22 53 rfl rfl) q90 :); have q95 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 53 14)) q94 2 :); have q98 := (Tropic.Lin.plus _ _ _ _ _ q95
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 18))) (Tropic.Lin.ofGood _ _ _ q23 _ _ _ q96 q97) :); (Tropic.Lin.finish q6 q28 true q23 true (Tropic.Pack.spot (Nat.pow 53 16)) (Tropic.spot_intro q6 q28 16 q23 53 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 15)) (Tropic.Pack.spot (Nat.pow 53 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 10)))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 16)) (Tropic.Pack.spot (Nat.pow 53 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 17))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 53 18)) (Tropic.Pack.spot (Nat.pow 53 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 17)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 10)))) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 53 14)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 18))))) (Tropic.Lin.plus _ _ _ _ _ q93 _ q98) 0 (@Tropic.checked q6 q28 _ 53 rfl rfl) q102 :) :); have q105 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q104) :); have q106 := (Tropic.Step.cmp_link _ _ _ _ q84 (Tropic.Step.cmp_link _ _ _ _ q40 q44) :); have q107 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q28 14 q22 53 rfl rfl) _ _
     (Tropic.spot_intro q6 q28 11 q20 53 rfl rfl) q89 (Tropic.Step.cmp_link _ q7 _ _ q105 q106) _ (@Tropic.Mag.plus q6 q28 q7 _ (@Tropic.Mag.weak q6 q28 q7 q7 q20 _ (Tropic.spot_intro q6 q28 11 q20 53 rfl rfl) q23 _
     (Tropic.spot_intro q6 q28 16 q23 53 rfl rfl) q84 (Tropic.Step.cmp_link _ _ _ _ q40 q44) (@Tropic.Mag.rootMark q6 q7)) _ (@Tropic.Mag.weak q6 q28 q7 q7 q23 _ (Tropic.spot_intro q6 q28 16 q23 53 rfl rfl) q22 _
     (Tropic.spot_intro q6 q28 14 q22 53 rfl rfl) q105 q106 (@Tropic.Mag.rootMark q6 q7))) (@Tropic.checked q6 q28 _ 53 rfl rfl) :); (Tropic.Mag.finish _ _ q107 :) :); have q109 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q6 q28 16 q23 53 rfl rfl) q108 :); have q110 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 16))) q109 2 :); have q115 := (fun (q111 : Tropic.Promo q6 false q20 q24) =>
     have q112 := (Tropic.Step.cmp_link _ q7 _ _ (Tropic.Step.promo_cmp _ _ _ _ q111) (Tropic.Step.cmp_link _ _ _ _ q40 q44) :); have q113 := (Tropic.Mag.plus _ _ _ _ q53 _ (@Tropic.Mag.plus q6 q28 _ _ (@Tropic.Mag.weak q6 q28 _ q7 q20 _
     (Tropic.spot_intro q6 q28 11 q20 53 rfl rfl) q24 _ (Tropic.spot_intro q6 q28 19 q24 53 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q111) (Tropic.Step.cmp_link _ _ _ _ q40 q44) (@Tropic.Mag.twoMark q6 _)) _
     (@Tropic.Mag.weak q6 q28 _ q7 q15 _ (Tropic.spot_intro q6 q28 2 q15 53 rfl rfl) q20 _ (Tropic.spot_intro q6 q28 11 q20 53 rfl rfl) q40 q44 (@Tropic.Mag.twoMark q6 _))) :); have q114 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q6 q28 19 q24 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 5 q10 53 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@res_approx g a) m)) q112 _ q113 (@Tropic.checked q6 q28 _ 53 rfl rfl) :);
     (Tropic.Mag.finish _ _ q114 :) :); have q116 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q28 19 q24 53 rfl rfl) q115 :); have q117 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 53 19)) q116 2 :);
     have q127 := (fun (q125 : Tropic.Good q6 true true q20) => have q126 := (Tropic.Step.sign_zero _ q20 (@Tropic.Op.maxX q6 q17 _) q125 :); (Tropic.Step.cmp_link _ _ _ _ q40 q44 q126 :) :); have q129 := (fun
     (q67 : ¬Tropic.Cmp q6 q7 q20 q26) => have q118 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q28 21 q26 53 rfl rfl) q67 :); have q119 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 53 21))) q118 2 :); have q123 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q110 _ q117) _ (Tropic.Lin.plus _ _ _ _ _ q119 _ q122) :); have q124 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q74 _ q83) _ q123 :); (Tropic.Lin.finish q6 q28 true q20 true (Tropic.Pack.spot (Nat.pow 53 11)) (Tropic.spot_intro q6 q28 11 q20 53 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 9)) (Tropic.Pack.spot (Nat.pow 53 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 10)))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 11)) (Tropic.Pack.spot (Nat.pow 53 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 12)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 53 3)) (Tropic.Pack.spot (Nat.pow 53 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 12))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 16)) (Tropic.Pack.spot
     (Nat.pow 53 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 17)))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 20))
     (Tropic.Pack.spot (Nat.pow 53 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 10))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 21)) (Tropic.Pack.spot (Nat.pow 53 20)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 22)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 17)) (Tropic.Pack.spot (Nat.pow 53 22))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 53 23)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 24)) (Tropic.Pack.spot (Nat.pow 53 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 12)))) 2))))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 3)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 14))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 16))) 2) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 53 19)) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 21))) 2)
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 24))) 2)))) q124 0 (@Tropic.checked q6 q28 _ 53 rfl rfl) q127 :) :); have q131 := (fun (q66 : ¬Tropic.Good q6 false false q27) => Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q129) (Tropic.Step.cmp_link _ _ _ _ q40 q44) (Tropic.Op.maxComp q6 q24 q25 q66) :); have q132 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q131) :);
     have q133 := (Tropic.Lin.ofGood _ _ _ q26 _ _ _ (Tropic.spot_intro q6 q28 25 q27 53 rfl rfl) q132 :); have q138 := (fun (q135 : Tropic.Good q6 true true q26) => have q136 := (Tropic.Step.sign_zero _ q26
     (Tropic.Op.maxY q6 q24 q25) q135 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q129) (Tropic.Step.cmp_link _ _ _ _ q40 q44) q136 :) :); have q140 := (fun (q57 : ¬Tropic.Promo q6 true q26 q24) =>
     have q64 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q28 19 q24 53 rfl rfl) q57 :); have q65 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 19))) q64 2 :);
     have q134 := (Tropic.Lin.plus _ _ _ _ _ q65 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 25))) q133 :); (Tropic.Lin.finish q6 q28 true q26 true (Tropic.Pack.spot (Nat.pow 53 21)) (Tropic.spot_intro q6 q28 21 q26 53 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 20)) (Tropic.Pack.spot (Nat.pow 53 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 10)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 25)) (Tropic.Pack.spot (Nat.pow 53 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 22)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 53 21)) (Tropic.Pack.spot (Nat.pow 53 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 22))))))) (Tropic.Pack.spot (Nat.pow 53 10))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 53 19))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 25))))) (Tropic.Lin.plus _ _ _ _ _ q63 _ q134) 0 (@Tropic.checked q6 q28 _ 53 rfl rfl) q138 :) :); have q141 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q140) :); have q142 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q129) (Tropic.Step.cmp_link _ _ _ _ q40 q44) :); have q143 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q6 q28 19 q24 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 11 q20 53 rfl rfl) q56 (Tropic.Step.cmp_link _ q7 _ _ q141 q142) _ (@Tropic.Mag.plus q6 q28 q7 _ (@Tropic.Mag.weak q6 q28 q7 q7 q20 _
     (Tropic.spot_intro q6 q28 11 q20 53 rfl rfl) q26 _ (Tropic.spot_intro q6 q28 21 q26 53 rfl rfl) (Classical.byContradiction q129) (Tropic.Step.cmp_link _ _ _ _ q40 q44) (@Tropic.Mag.rootMark q6 q7)) _
     (@Tropic.Mag.weak q6 q28 q7 q7 q26 _ (Tropic.spot_intro q6 q28 21 q26 53 rfl rfl) q24 _ (Tropic.spot_intro q6 q28 19 q24 53 rfl rfl) q141 q142 (@Tropic.Mag.rootMark q6 q7))) (@Tropic.checked q6 q28 _ 53 rfl rfl) :);
     (Tropic.Mag.finish _ _ q143 :) :); have q145 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q28 11 q20 53 rfl rfl) q144 :); have q146 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 53 10)) q39
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 11))) q145 :); have q147 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q15 _ q37) _ q146 :); have q226 := (fun (q148 : Tropic.Cmp q6 q7 q15 q19) => have q153 := (fun
     (q149 : Tropic.Cmp q6 q7 q19 q24) => have q150 := (Tropic.Step.cmp_link _ _ _ _ q149 (Tropic.Step.cmp_link _ _ _ _ q148 q44) :); have q151 := (Tropic.Mag.plus _ _ _ _ q53 _ (@Tropic.Mag.plus q6 q28 _ _
     (@Tropic.Mag.weak q6 q28 _ q7 q19 _ (Tropic.spot_intro q6 q28 3 q19 53 rfl rfl) q24 _ (Tropic.spot_intro q6 q28 19 q24 53 rfl rfl) q149 (Tropic.Step.cmp_link _ _ _ _ q148 q44) (@Tropic.Mag.twoMark q6 _)) _
     (@Tropic.Mag.weak q6 q28 _ q7 q15 _ (Tropic.spot_intro q6 q28 2 q15 53 rfl rfl) q19 _ (Tropic.spot_intro q6 q28 3 q19 53 rfl rfl) q148 q44 (@Tropic.Mag.twoMark q6 _))) :); have q152 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q6 q28 19 q24 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 5 q10 53 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@res_approx g a) m)) q150 _ q151 (@Tropic.checked q6 q28 _ 53 rfl rfl) :);
     (Tropic.Mag.finish _ _ q152 :) :); have q170 := (fun (q166 : Tropic.Promo q6 true q19 q22) => have q167 := (Tropic.Step.cmp_link _ q7 _ _ (Tropic.Step.promo_cmp _ _ _ _ q166) (Tropic.Step.cmp_link _ _ _ _ q148 q44) :);
     have q168 := (Tropic.Mag.plus _ _ _ _ q53 _ (@Tropic.Mag.plus q6 q28 _ _ (@Tropic.Mag.weak q6 q28 _ q7 q19 _ (Tropic.spot_intro q6 q28 3 q19 53 rfl rfl) q22 _ (Tropic.spot_intro q6 q28 14 q22 53 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q166) (Tropic.Step.cmp_link _ _ _ _ q148 q44) (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q28 _ q7 q15 _ (Tropic.spot_intro q6 q28 2 q15 53 rfl rfl) q19 _
     (Tropic.spot_intro q6 q28 3 q19 53 rfl rfl) q148 q44 (@Tropic.Mag.twoMark q6 _))) :); have q169 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q28 14 q22 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 5 q10 53 rfl rfl)
     (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@res_approx g σ) s)) q167 _ q168 (@Tropic.checked q6 q28 _ 53 rfl rfl) :); (Tropic.Mag.finish _ _ q169 :) :); have q171 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q6 q28 14 q22 53 rfl rfl) q170 :); have q172 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 14))) q171 2 :); have q173 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 53 11)) q165 _ q172 :); have q179 := (fun (q175 : Tropic.Cmp q6 q7 q19 q22) => have q176 := (Tropic.Step.cmp_link _ _ _ _ q175 (Tropic.Step.cmp_link _ _ _ _ q148 q44) :); have q177 := (Tropic.Mag.plus _ _ _ _ q53 _
     (@Tropic.Mag.plus q6 q28 _ _ (@Tropic.Mag.weak q6 q28 _ q7 q19 _ (Tropic.spot_intro q6 q28 3 q19 53 rfl rfl) q22 _ (Tropic.spot_intro q6 q28 14 q22 53 rfl rfl) q175 (Tropic.Step.cmp_link _ _ _ _ q148 q44) (@Tropic.Mag.twoMark q6 _)) _
     (@Tropic.Mag.weak q6 q28 _ q7 q15 _ (Tropic.spot_intro q6 q28 2 q15 53 rfl rfl) q19 _ (Tropic.spot_intro q6 q28 3 q19 53 rfl rfl) q148 q44 (@Tropic.Mag.twoMark q6 _))) :); have q178 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q6 q28 14 q22 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 5 q10 53 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@res_approx g σ) s)) q176 _ q177 (@Tropic.checked q6 q28 _ 53 rfl rfl) :);
     (Tropic.Mag.finish _ _ q178 :) :); have q194 := (fun (q174 : Tropic.Cmp q6 q7 q19 q23) => have q183 := (Tropic.Step.of_zero _ (Tropic.Op.sub q6 |q22| (Tropic.Op.neg q6 q22)) true (@Tropic.Op.maxComp q6 q22 _
     (@Tropic.Step.cmp_link q6 q7 q19 q23 q174 (Tropic.Step.cmp_link _ _ _ _ q148 q44))) :); have q188 := (fun (q185 : Tropic.Good q6 true true q23) => have q186 := (Tropic.Step.sign_zero _ q23 (@Tropic.Op.maxX q6 q22 _) q185 :);
     (Tropic.Step.cmp_link _ _ _ _ q174 (Tropic.Step.cmp_link _ _ _ _ q148 q44) q186 :) :); have q190 := (fun (q180 : ¬Tropic.Promo q6 false q23 q22) => have q181 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q6 q28 14 q22 53 rfl rfl) q180 :); have q182 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 53 14)) q181 2 :); have q184 := (Tropic.Lin.plus _ _ _ _ _ q182 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 53 18))) (Tropic.Lin.ofGood _ _ _ q23 _ _ _ q96 q183) :); (Tropic.Lin.finish q6 q28 true q23 true (Tropic.Pack.spot (Nat.pow 53 16)) (Tropic.spot_intro q6 q28 16 q23 53 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 15)) (Tropic.Pack.spot (Nat.pow 53 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 10))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 16)) (Tropic.Pack.spot (Nat.pow 53 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 18))
     (Tropic.Pack.spot (Nat.pow 53 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 17)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 10)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 53 14)) 2)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 18))))) (Tropic.Lin.plus _ _ _ _ _ q93 _ q184) 0 (@Tropic.checked q6 q28 _ 53 rfl rfl) q188 :) :); have q191 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q190) :);
     have q192 := (Tropic.Step.cmp_link _ _ _ _ q174 (Tropic.Step.cmp_link _ _ _ _ q148 q44) :); have q193 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q28 14 q22 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 3 q19 53 rfl rfl) q179
     (Tropic.Step.cmp_link _ q7 _ _ q191 q192) _ (@Tropic.Mag.plus q6 q28 q7 _ (@Tropic.Mag.weak q6 q28 q7 q7 q23 _ (Tropic.spot_intro q6 q28 16 q23 53 rfl rfl) q22 _ (Tropic.spot_intro q6 q28 14 q22 53 rfl rfl) q191 q192
     (@Tropic.Mag.rootMark q6 q7)) _ (@Tropic.Mag.weak q6 q28 q7 q7 q19 _ (Tropic.spot_intro q6 q28 3 q19 53 rfl rfl) q23 _ (Tropic.spot_intro q6 q28 16 q23 53 rfl rfl) q174 (Tropic.Step.cmp_link _ _ _ _ q148 q44)
     (@Tropic.Mag.rootMark q6 q7))) (@Tropic.checked q6 q28 _ 53 rfl rfl) :); (Tropic.Mag.finish _ _ q193 :) :); have q195 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q28 16 q23 53 rfl rfl) q194 :);
     have q196 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 16))) q195 2 :); have q201 := (fun (q197 : Tropic.Promo q6 true q19 q24) => have q198 := (Tropic.Step.cmp_link _ q7 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q197) (Tropic.Step.cmp_link _ _ _ _ q148 q44) :); have q199 := (Tropic.Mag.plus _ _ _ _ q53 _ (@Tropic.Mag.plus q6 q28 _ _ (@Tropic.Mag.weak q6 q28 _ q7 q19 _
     (Tropic.spot_intro q6 q28 3 q19 53 rfl rfl) q24 _ (Tropic.spot_intro q6 q28 19 q24 53 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q197) (Tropic.Step.cmp_link _ _ _ _ q148 q44) (@Tropic.Mag.twoMark q6 _)) _
     (@Tropic.Mag.weak q6 q28 _ q7 q15 _ (Tropic.spot_intro q6 q28 2 q15 53 rfl rfl) q19 _ (Tropic.spot_intro q6 q28 3 q19 53 rfl rfl) q148 q44 (@Tropic.Mag.twoMark q6 _))) :); have q200 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q6 q28 19 q24 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 5 q10 53 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@res_approx g a) m)) q198 _ q199 (@Tropic.checked q6 q28 _ 53 rfl rfl) :);
     (Tropic.Mag.finish _ _ q200 :) :); have q202 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q28 19 q24 53 rfl rfl) q201 :); have q203 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 53 19))) q202 2 :); have q211 := (fun (q209 : Tropic.Good q6 true true q19) => have q210 := (Tropic.Step.sign_zero _ q19 (@Tropic.Op.maxY q6 q17 _) q209 :); (Tropic.Step.cmp_link _ _ _ _ q148 q44 q210 :) :); have q213 := (fun
     (q159 : ¬Tropic.Cmp q6 q7 q19 q27) => have q204 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q28 25 q27 53 rfl rfl) q159 :); have q205 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 53 25))) q204 2 :); have q207 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q196 _ q203) _ (Tropic.Lin.plus _ _ _ _ _ q205 _ q206) :); have q208 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q164 _ q173) _ q207 :); (Tropic.Lin.finish q6 q28 true q19 true (Tropic.Pack.spot (Nat.pow 53 3)) (Tropic.spot_intro q6 q28 3 q19 53 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 9)) (Tropic.Pack.spot (Nat.pow 53 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 10)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 11)) (Tropic.Pack.spot (Nat.pow 53 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 12))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 53 3)) (Tropic.Pack.spot (Nat.pow 53 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 12))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 16))
     (Tropic.Pack.spot (Nat.pow 53 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 17)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 25)) (Tropic.Pack.spot (Nat.pow 53 19)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 22)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 17)) (Tropic.Pack.spot (Nat.pow 53 22))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 53 23)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 24)) (Tropic.Pack.spot (Nat.pow 53 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 12)))) 2))))
     (Tropic.Pack.spot (Nat.pow 53 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 11)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 14))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 16))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 19))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 25))) 2)
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 24))) 2)))) q208 0 (@Tropic.checked q6 q28 _ 53 rfl rfl) q211 :) :); have q214 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q213)
     (Tropic.Step.cmp_link _ _ _ _ q148 q44) :); have q215 := (Tropic.Step.of_zero _ q26 true (Tropic.Op.maxComp q6 q24 q25 q214) :); have q216 := (Tropic.Lin.ofGood _ _ _ q27 _ _ _ (Tropic.spot_intro q6 q28 21 q26 53 rfl rfl) q215 :);
     have q221 := (fun (q218 : Tropic.Good q6 true true q27) => have q219 := (Tropic.Step.sign_zero _ q27 (Tropic.Op.maxX q6 q24 q25) q218 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q213)
     (Tropic.Step.cmp_link _ _ _ _ q148 q44) q219 :) :); have q223 := (fun (q154 : ¬Tropic.Promo q6 false q27 q24) => have q157 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q28 19 q24 53 rfl rfl) q154 :);
     have q158 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 53 19)) q157 2 :); have q217 := (Tropic.Lin.plus _ _ _ _ _ q158 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 21))) q216 :); (Tropic.Lin.finish q6 q28 true q27 true
     (Tropic.Pack.spot (Nat.pow 53 25)) (Tropic.spot_intro q6 q28 25 q27 53 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 20))
     (Tropic.Pack.spot (Nat.pow 53 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 25)) (Tropic.Pack.spot (Nat.pow 53 19)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 22))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 21)) (Tropic.Pack.spot (Nat.pow 53 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 22))))))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 10)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 53 19)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 21))))) (Tropic.Lin.plus _ _ _ _ _ q156 _ q217) 0
     (@Tropic.checked q6 q28 _ 53 rfl rfl) q221 :) :); have q224 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q223) :); have q225 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q28 19 q24 53 rfl rfl) _ _
     (Tropic.spot_intro q6 q28 3 q19 53 rfl rfl) q153 (Tropic.Step.cmp_link _ q7 _ _ q224 q214) _ (@Tropic.Mag.plus q6 q28 q7 _ (@Tropic.Mag.weak q6 q28 q7 q7 q19 _ (Tropic.spot_intro q6 q28 3 q19 53 rfl rfl) q27 _
     (Tropic.spot_intro q6 q28 25 q27 53 rfl rfl) (Classical.byContradiction q213) (Tropic.Step.cmp_link _ _ _ _ q148 q44) (@Tropic.Mag.rootMark q6 q7)) _ (@Tropic.Mag.weak q6 q28 q7 q7 q27 _
     (Tropic.spot_intro q6 q28 25 q27 53 rfl rfl) q24 _ (Tropic.spot_intro q6 q28 19 q24 53 rfl rfl) q224 q214 (@Tropic.Mag.rootMark q6 q7))) (@Tropic.checked q6 q28 _ 53 rfl rfl) :); (Tropic.Mag.finish _ _ q225 :) :);
     have q227 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q28 3 q19 53 rfl rfl) q226 :); have q232 := (fun (q230 : Tropic.Cmp q6 q7 q15 q21) => have q231 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q6 q28 13 q21 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 5 q10 53 rfl rfl) q52 (Tropic.Step.cmp_link _ _ _ _ q230 q44) _ (@Tropic.Mag.plus q6 q28 _ _ q53 _ (@Tropic.Mag.weak q6 q28 _ q7 q15 _
     (Tropic.spot_intro q6 q28 2 q15 53 rfl rfl) q21 _ (Tropic.spot_intro q6 q28 13 q21 53 rfl rfl) q230 q44 (@Tropic.Mag.twoMark q6 _))) (@Tropic.checked q6 q28 _ 53 rfl rfl) :); (Tropic.Mag.finish _ _ q231 :) :);
     have q233 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q28 13 q21 53 rfl rfl) q232 :); have q234 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 13))) q233 2 :); have q237 := (fun
     (q14 : ¬Tropic.Cmp q6 q7 q15 q13) => have q228 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q28 4 q13 53 rfl rfl) q14 :); have q229 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 53 4))) q228 2 :); have q235 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 53 3)) q227 _ (Tropic.Lin.plus _ _ _ _ _ q229 _ q234) :); (Tropic.Lin.finish q6 q28 false q15 false (Tropic.Pack.spot (Nat.pow 53 2))
     (@Tropic.spot_intro q6 _ 2 q15 53 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 2)) (Tropic.Pack.spot
     (Nat.pow 53 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 6)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 7)) (Tropic.Pack.spot (Nat.pow 53 8)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 1))))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 9)) (Tropic.Pack.spot (Nat.pow 53 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 10))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 11)) (Tropic.Pack.spot (Nat.pow 53 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 12)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 3)) (Tropic.Pack.spot (Nat.pow 53 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 12)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 53 4)) (Tropic.Pack.spot (Nat.pow 53 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 1)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 13)) (Tropic.Pack.spot (Nat.pow 53 8)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 0)))) 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 11))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 3))
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 4))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 13))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q147 _ q235) 1
     (@Tropic.checked q6 q28 _ 53 rfl rfl) q44 :) :); have q238 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q237) q44 :); have q240 := (fun (q11 : ¬Tropic.Cmp q6 (v g) q10 q13) =>
     have q239 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 4 q13 53 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 5 q10 53 rfl rfl) q11 q238 _ (@Tropic.Mag.plus q6 q28 _ _ q53 _ (@Tropic.Mag.weak q6 q28 _ q7 q15 _
     (Tropic.spot_intro q6 q28 2 q15 53 rfl rfl) q13 _ (Tropic.spot_intro q6 q28 4 q13 53 rfl rfl) (Classical.byContradiction q237) q44 (@Tropic.Mag.twoMark q6 _))) (@Tropic.checked q6 q28 _ 53 rfl rfl) :);
     (Tropic.Mag.finish _ _ q239 :) :); have q242 := (fun (q9 : Tropic.Cmp q6 (v g) q2 q10) => @Iff.mp _ (¬Tropic.Cmp q6 (v g) q10 q13) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@res_approx g q2) q9) (Classical.byContradiction q240) :);
     have q248 := (fun (q4 : Tropic.Cmp q6 q7 q2 q8) => have q243 := (Tropic.Step.cmp_link _ _ _ _ q4 (Tropic.Step.cmp_z _ _ _ _ q242) :); have q244 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q28 0 q8 53 rfl rfl) _ _
     (Tropic.spot_intro q6 q28 5 q10 53 rfl rfl) (@R.mod g q3) q243 (Tropic.Mag.rootMark q6 (v g)) :); have q245 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q28 1 q2 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 0 q8 53 rfl rfl) q4
     (Tropic.Step.cmp_z _ _ _ _ q242) (Tropic.Mag.twoMark q6 (v g)) :); have q247 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q28 5 q10 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 1 q2 53 rfl rfl) q242
     (Tropic.Step.cmp_z _ _ _ _ q52) _ (Tropic.Mag.plus _ _ _ _ q244 _ q245) q246 :); (Tropic.Mag.finish _ _ q247 :) :); have q263 := (fun (q258 : Tropic.Promo q6 true q2 q8) => have q259 := (Tropic.Step.cmp_link _ q7 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q258) (Tropic.Step.cmp_z _ _ _ _ q242) :); have q260 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q28 0 q8 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 5 q10 53 rfl rfl) (@R.mod g q3) q259
     (Tropic.Mag.rootMark q6 (v g)) :); have q261 := (Tropic.Mag.weak _ _ _ q7 _ _ (Tropic.spot_intro q6 q28 1 q2 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 0 q8 53 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q258)
     (Tropic.Step.cmp_z _ _ _ _ q242) (Tropic.Mag.twoMark q6 (v g)) :); have q262 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q28 5 q10 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 1 q2 53 rfl rfl) q242
     (Tropic.Step.cmp_z _ _ _ _ q52) _ (Tropic.Mag.plus _ _ _ _ q260 _ q261) q246 :); (Tropic.Mag.finish _ _ q262 :) :); have q264 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q28 0 q8 53 rfl rfl) q263 :);
     have q265 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 0))) q264 2 :); have q266 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 10)))
     (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q38 q73) _ q265 :); have q274 := (fun (q269 : Tropic.Promo q6 false q2 q21) => have q270 := (Tropic.Step.cmp_link _ q7 _ _ (Tropic.Step.promo_cmp _ _ _ _ q269) (Tropic.Step.cmp_z _ _ _ _ q242) :);
     have q271 := (Tropic.Mag.strong _ _ (v g) _ _ _ (Tropic.spot_intro q6 q28 13 q21 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 5 q10 53 rfl rfl) q52 q270 :); have q272 := (Tropic.Mag.weak _ _ _ q7 _ _
     (Tropic.spot_intro q6 q28 1 q2 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 13 q21 53 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q269) (Tropic.Step.cmp_z _ _ _ _ q242) (Tropic.Mag.twoMark q6 (v g)) :);
     have q273 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q28 5 q10 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 1 q2 53 rfl rfl) q242 (Tropic.Step.cmp_z _ _ _ _ q52) _ (Tropic.Mag.plus _ _ _ _ q271 _ q272)
     (@Tropic.checked q6 q28 _ 53 rfl rfl) :); (Tropic.Mag.finish _ _ q273 :) :); have q275 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q28 13 q21 53 rfl rfl) q274 :); have q276 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 53 13)) q275 2 :); have q282 := (fun (q280 : Tropic.Good q6 true true q2) => have q281 := (Tropic.Step.sign_zero q6 q2 (And.left (howe_bounds σ a)) q280 :); (Tropic.Step.cmp_z _ _ _ _ q242 q281 :) :); have q284 := (fun
     (q252 : ¬Tropic.Cmp q6 q7 q2 q19) => have q268 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q28 3 q19 53 rfl rfl) q252 :); have q277 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 53 3))) q268 _ q276 :); have q278 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 53 11)) q267 _ q277 :); have q279 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q257 _ q266) _ q278 :);
     (Tropic.Lin.finish q6 q28 true q2 true (Tropic.Pack.spot (Nat.pow 53 1)) (Tropic.spot_intro q6 q28 1 q2 53 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 7)) (Tropic.Pack.spot (Nat.pow 53 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 1)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 9))
     (Tropic.Pack.spot (Nat.pow 53 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 10)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 11)) (Tropic.Pack.spot (Nat.pow 53 7)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 3)) (Tropic.Pack.spot (Nat.pow 53 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 12))))
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 13)) (Tropic.Pack.spot (Nat.pow 53 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 0))))) 2)))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 10))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 0))) 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 11)) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 53 3))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 53 13)) 2)))) q279 1 (@Tropic.checked q6 q28 _ 53 rfl rfl) q282 :) :); have q285 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q6 q28 1 q2 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 3 q19 53 rfl rfl) (Classical.byContradiction q284) (Tropic.Step.cmp_z _ _ _ _ q242) (Tropic.Mag.twoMark q6 (v g)) :); have q286 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q284) (Tropic.Step.cmp_z _ _ _ _ q242) :); have q287 := (Tropic.Mag.strong _ _ (v g) _ _ _ (Tropic.spot_intro q6 q28 3 q19 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 2 q15 53 rfl rfl) q226 q286 :);
     have q290 := (fun (q251 : Tropic.Cmp q6 q7 q15 q12) => have q288 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q28 _ _ (@Tropic.Mag.weak q6 q28 _ _ q12 _ (Tropic.spot_intro q6 q28 6 q12 53 rfl rfl) q10 _
     (Tropic.spot_intro q6 q28 5 q10 53 rfl rfl) (@R.mod g _) (@Tropic.Step.cmp_link q6 q7 q15 q12 q251 q44) (Tropic.Mag.rootMark q6 (v g))) _ (@Tropic.Mag.weak q6 q28 _ q7 q15 _ (Tropic.spot_intro q6 q28 2 q15 53 rfl rfl) q12 _
     (Tropic.spot_intro q6 q28 6 q12 53 rfl rfl) q251 q44 (Tropic.Mag.twoMark q6 (v g)))) _ (Tropic.Mag.plus _ _ _ _ q285 _ q287) :); have q289 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q28 5 q10 53 rfl rfl) _ _
     (Tropic.spot_intro q6 q28 1 q2 53 rfl rfl) q242 (Tropic.Step.cmp_z _ _ _ _ q52) _ q288 (@Tropic.checked q6 q28 _ 53 rfl rfl) :); (Tropic.Mag.finish _ _ q289 :) :); have q291 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q6 q28 6 q12 53 rfl rfl) q290 :); have q295 := (fun (q249 : ¬Tropic.Cmp q6 q7 q15 q8) => have q292 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q28 0 q8 53 rfl rfl) q249 :);
     have q293 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 6))) q291 (Tropic.Pack.spot (Nat.pow 53 0)) q292 :); (Tropic.Lin.finish q6 q28 false q15 true (Tropic.Pack.spot (Nat.pow 53 2))
     (Tropic.spot_intro q6 q28 2 q15 53 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 2)) (Tropic.Pack.spot (Nat.pow 53 0))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 53 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 6))) (Tropic.Pack.spot (Nat.pow 53 0)))) (Tropic.Lin.plus _ _ _ _ _ q250 _ q293) 0 (@Tropic.checked q6 q28 _ 53 rfl rfl) q44 :) :);
     have q296 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q295) q44 :); have q297 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q28 2 q15 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 0 q8 53 rfl rfl)
     (Classical.byContradiction q295) q44 (Tropic.Mag.rootMark q6 q7) :); have q298 := (Tropic.Mag.plus _ _ _ _ q297 _ (@Tropic.Mag.plus q6 q28 q7 _ (@Tropic.Mag.weak q6 q28 q7 q7 q2 _ (Tropic.spot_intro q6 q28 1 q2 53 rfl rfl) q19 _
     (Tropic.spot_intro q6 q28 3 q19 53 rfl rfl) (Classical.byContradiction q284) (Tropic.Step.cmp_z _ _ _ _ q242) (Tropic.Mag.rootMark q6 q7)) _ (@Tropic.Mag.strong q6 q28 q7 q7 q19 _ (Tropic.spot_intro q6 q28 3 q19 53 rfl rfl) q15 _
     (Tropic.spot_intro q6 q28 2 q15 53 rfl rfl) q226 q286)) :); have q299 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 53 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q2 53 rfl rfl) q248 q296 _ q298
     (@Tropic.checked q6 q28 _ 53 rfl rfl) :); (Tropic.Mag.finish _ _ q299 :)
   exact Classical.byContradiction q300)

set_option maxHeartbeats 4000000 in
theorem legal_rowe : Legal (rowe (g:=g)) :=
  legal_binary howe (by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => owe ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ)
    (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)) fun _ _ s m =>
                                              ⟨by (set_option backward.isDefEq.respectTransparency false in
                                                   rename_i qi1 qi2
                                                   let q2 := howe qi1 qi2
                                                   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                   let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                   let q6 := Tropic.Step.two q5
                                                   let q8 := Tropic.Step.one q5
                                                   have q10 := fun (q7 : Tropic.Good q5 false false q8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q7)
                                                   let q12 := Tropic.Op.sub q5 |qi2| qi2
                                                   let q13 := Tropic.Op.neg q5 qi2
                                                   let q14 := Tropic.Op.sub q5 |qi1| qi1
                                                   let q15 := Tropic.Op.neg q5 qi1
                                                   let q16 : (Tropic.Basis q5) := { base := 19, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => qi2) (Tropic.fork q5 1 (fun h => q2) fun h => q12)) (Tropic.fork q5 4
                                                                                      (Tropic.fork q5 3 (fun h => q8) fun h => q13) (Tropic.fork q5 5 (fun h => Tropic.Step.zero q5) fun h => |qi2|))) (Tropic.fork q5 10 (Tropic.fork q5 8
                                                     (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 |qi2| q13) fun h => q14) (Tropic.fork q5 9 (fun h => qi1) fun h => |qi1|)) (Tropic.fork q5 12 (Tropic.fork q5 11 (fun h => |qi1| + |qi2|)
                                                     fun h => Tropic.Op.sub q5 q2 (|qi1| + |qi2|)) (Tropic.fork q5 13 (fun h => q15) fun h => Tropic.Op.sub q5 |qi1| q15))) }
                                                   have q19 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 19 1)))))) 19 rfl rfl
                                                   have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q16 _ (@Tropic.Lin.radd q5 q16 q12 _ (Tropic.spot_intro q5 q16 2 q12 19 rfl rfl) qi2 _
                                                     (Tropic.spot_intro q5 q16 0 qi2 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 6 _ 19 rfl rfl) (@Tropic.Op.subRow q5 _ qi2))) _ (@Tropic.Lin.radd q5 q16 _ _
                                                     (@Tropic.spot_intro q5 q16 7 _ 19 rfl rfl) q13 _ (@Tropic.spot_intro q5 q16 4 q13 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 6 _ 19 rfl rfl) (@Tropic.Op.subRow q5 _ q13))
                                                   have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q16 _ (@Tropic.Lin.radd q5 q16 q13 _ (@Tropic.spot_intro q5 q16 4 q13 19 rfl rfl) qi2 _
                                                     (Tropic.spot_intro q5 q16 0 qi2 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 5 _ 19 rfl rfl) (@Tropic.Op.negRow q5 qi2))) _ q23
                                                   have q25 := Tropic.spot_intro q5 q16 5 (Tropic.Step.zero q5) 19 rfl rfl
                                                   have q26 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q5)
                                                   have q27 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ q25 (Tropic.Step.of_zero _ _ true q26)
                                                   have q28 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q24) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) q27
                                                   have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q5 q16 _ (@Tropic.Lin.radd q5 q16 q14 _ (@Tropic.spot_intro q5 q16 8 q14 19 rfl rfl) qi1 _
                                                     (@Tropic.spot_intro q5 q16 9 qi1 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 10 _ 19 rfl rfl) (@Tropic.Op.subRow q5 _ qi1)) _ (@Tropic.Lin.radd q5 q16 q12 _
                                                     (Tropic.spot_intro q5 q16 2 q12 19 rfl rfl) qi2 _ (Tropic.spot_intro q5 q16 0 qi2 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 6 _ 19 rfl rfl) (@Tropic.Op.subRow q5 _ qi2))) _
                                                     (@Tropic.Lin.rzPlus q5 q16 _ (@Tropic.Lin.radd q5 q16 _ _ (@Tropic.spot_intro q5 q16 10 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 6 _ 19 rfl rfl) _ _
                                                     (@Tropic.spot_intro q5 q16 11 _ 19 rfl rfl) rfl) _ (@Tropic.Lin.radd q5 q16 _ _ (@Tropic.spot_intro q5 q16 12 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 11 _ 19 rfl rfl) q2 _
                                                     (Tropic.spot_intro q5 q16 1 q2 19 rfl rfl) (@Tropic.Op.subRow q5 q2 _)))
                                                   have q54 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q16 _ (@Tropic.Lin.radd q5 q16 q14 _ (Tropic.spot_intro q5 q16 8 q14 19 rfl rfl) qi1 _
                                                     (Tropic.spot_intro q5 q16 9 qi1 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 10 _ 19 rfl rfl) (@Tropic.Op.subRow q5 _ qi1))) _ (@Tropic.Lin.radd q5 q16 _ _
                                                     (@Tropic.spot_intro q5 q16 14 _ 19 rfl rfl) q15 _ (@Tropic.spot_intro q5 q16 13 q15 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 10 _ 19 rfl rfl) (@Tropic.Op.subRow q5 _ q15))
                                                   have q55 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q16 _ (@Tropic.Lin.radd q5 q16 q15 _ (@Tropic.spot_intro q5 q16 13 q15 19 rfl rfl) qi1 _
                                                     (Tropic.spot_intro q5 q16 9 qi1 19 rfl rfl) _ _ q25 (@Tropic.Op.negRow q5 qi1))) _ q54
                                                   have q56 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ q25 (Tropic.Step.of_zero _ _ true q26)
                                                   have q57 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q55) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) q56
                                                   have q60 := Tropic.spot_intro q5 q16 14 (Tropic.Op.sub q5 |qi1| q15) 19 rfl rfl
                                                   have q75 := Tropic.spot_intro q5 q16 12 (Tropic.Op.sub q5 q2 (|qi1| + |qi2|)) 19 rfl rfl
                                                   have q76 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 (|qi1| + |qi2|))) (Tropic.Op.leSub q5 q2 (|qi1| + |qi2|)) (And.right (howe_bounds qi1 qi2))
                                                   have q97 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 19 2)))))) 19 rfl rfl
                                                   have q99 := fun (q1 : ¬Scale.Mod g q2) => have q21 := (fun (q3 : Tropic.Cmp q5 q6 q2 qi2) => have q11 := (Tropic.Step.cmp_link _ _ _ _ q3 (Tropic.Step.cmp_z q5 (v g) q2 q8 q1) :);
                                                     have q17 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 0 qi2 19 rfl rfl) _ _ (Tropic.spot_intro q5 q16 3 q8 19 rfl rfl) m q11 (Tropic.Mag.rootMark q5 (v g)) :);
                                                     have q18 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 1 q2 19 rfl rfl) _ _ (Tropic.spot_intro q5 q16 0 qi2 19 rfl rfl) q3 (Tropic.Step.cmp_z q5 (v g) q2 q8 q1)
                                                     (Tropic.Mag.twoMark q5 (v g)) :); have q20 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 3 q8 19 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q2 19 rfl rfl) q1 q10 _
                                                     (Tropic.Mag.plus _ _ _ _ q17 _ q18) q19 :); (Tropic.Mag.finish _ _ q20 :) :); have q38 := (fun (q33 : Tropic.Promo q5 true q2 qi1) => have q34 := (Tropic.Step.cmp_link _ q6 _ _
                                                     (Tropic.Step.promo_cmp _ _ _ _ q33) (Tropic.Step.cmp_z q5 (v g) q2 q8 q1) :); have q35 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 9 qi1 19 rfl rfl) _ _
                                                     (Tropic.spot_intro q5 q16 3 q8 19 rfl rfl) s q34 (Tropic.Mag.rootMark q5 (v g)) :); have q36 := (Tropic.Mag.weak _ _ _ q6 _ _ (Tropic.spot_intro q5 q16 1 q2 19 rfl rfl) _ _
                                                     (Tropic.spot_intro q5 q16 9 qi1 19 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q33) (Tropic.Step.cmp_z q5 (v g) q2 q8 q1) (Tropic.Mag.twoMark q5 (v g)) :);
                                                     have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 3 q8 19 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q2 19 rfl rfl) q1 q10 _ (Tropic.Mag.plus _ _ _ _ q35 _ q36)
                                                     (@Tropic.checked q5 q16 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q37 :) :); have q39 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q16 9 qi1 19 rfl rfl) q38 :);
                                                     have q45 := (fun (q40 : Tropic.Promo q5 true q2 qi2) => have q41 := (Tropic.Step.cmp_link _ q6 _ _ (Tropic.Step.promo_cmp _ _ _ _ q40) (Tropic.Step.cmp_z q5 (v g) q2 q8 q1) :);
                                                     have q42 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 0 qi2 19 rfl rfl) _ _ (Tropic.spot_intro q5 q16 3 q8 19 rfl rfl) m q41 (Tropic.Mag.rootMark q5 (v g)) :);
                                                     have q43 := (Tropic.Mag.weak _ _ _ q6 _ _ (Tropic.spot_intro q5 q16 1 q2 19 rfl rfl) _ _ (Tropic.spot_intro q5 q16 0 qi2 19 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q40)
                                                     (Tropic.Step.cmp_z q5 (v g) q2 q8 q1) (Tropic.Mag.twoMark q5 (v g)) :); have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 3 q8 19 rfl rfl) _ _
                                                     (Tropic.spot_intro q5 q16 1 q2 19 rfl rfl) q1 q10 _ (Tropic.Mag.plus _ _ _ _ q42 _ q43) q19 :); (Tropic.Mag.finish _ _ q44 :) :); have q46 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                     (Tropic.spot_intro q5 q16 0 qi2 19 rfl rfl) q45 :); have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) q39 (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 19 0))) q46 :); have q48 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q2 _ q32) _ q47 :); have q52 := (fun (q50 : Tropic.Cmp q5 q6 q2 qi1) =>
                                                     have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 3 q8 19 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q2 19 rfl rfl) q1 q10 _ (@Tropic.Mag.plus q5 q16 _ _
                                                     (@Tropic.Mag.weak q5 q16 _ _ qi1 _ (Tropic.spot_intro q5 q16 9 qi1 19 rfl rfl) q8 _ (Tropic.spot_intro q5 q16 3 q8 19 rfl rfl) s (@Tropic.Step.cmp_link q5 q6 q2 qi1 q50
                                                     (Tropic.Step.cmp_z q5 (v g) q2 q8 q1)) (Tropic.Mag.rootMark q5 (v g))) _ (@Tropic.Mag.weak q5 q16 _ q6 q2 _ (Tropic.spot_intro q5 q16 1 q2 19 rfl rfl) qi1 _
                                                     (Tropic.spot_intro q5 q16 9 qi1 19 rfl rfl) q50 (Tropic.Step.cmp_z q5 (v g) q2 q8 q1) (Tropic.Mag.twoMark q5 (v g)))) (@Tropic.checked q5 q16 _ 19 rfl rfl) :);
                                                     (Tropic.Mag.finish _ _ q51 :) :); have q72 := (fun (q49 : Tropic.Cmp q5 q6 q2 q14) => have q61 := (Tropic.Step.cmp_link _ _ _ _ q49 (Tropic.Step.cmp_z q5 (v g) q2 q8 q1) :);
                                                     have q62 := (Tropic.Step.of_zero _ (Tropic.Op.sub q5 |qi1| q15) true (Tropic.Op.maxComp q5 qi1 q15 q61) :); have q67 := (fun (q64 : Tropic.Good q5 true true q14) =>
                                                     have q65 := (Tropic.Step.sign_zero _ q14 (Tropic.Op.maxX q5 qi1 q15) q64 :); (Tropic.Step.cmp_link _ _ _ _ q49 (Tropic.Step.cmp_z q5 (v g) q2 q8 q1) q65 :) :); have q69 := (fun
                                                     (q53 : ¬Tropic.Promo q5 false q14 qi1) => have q58 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q16 9 qi1 19 rfl rfl) q53 :); have q59 := (Tropic.Lin.times _ _ _ _
                                                     (Tropic.Pack.spot (Nat.pow 19 9)) q58 2 :); have q63 := (Tropic.Lin.plus _ _ _ _ _ q59 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14)))
                                                     (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q60 q62) :); (Tropic.Lin.finish q5 q16 true q14 true (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.spot_intro q5 q16 8 q14 19 rfl rfl) (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 13)) (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 9)))
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 14)) (Tropic.Pack.spot (Nat.pow 19 13))) (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 19 10)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 9)) 2) (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 19 14))))) (Tropic.Lin.plus _ _ _ _ _ q57 _ q63) 0 (@Tropic.checked q5 q16 _ 19 rfl rfl) q67 :) :); have q70 := (Tropic.Step.promo_cmp _ _ _ _
                                                     (Classical.byContradiction q69) :); have q71 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 9 qi1 19 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q2 19 rfl rfl) q52
                                                     (Tropic.Step.cmp_link _ q6 _ _ q70 q61) _ (@Tropic.Mag.plus q5 q16 q6 _ (@Tropic.Mag.weak q5 q16 q6 q6 q2 _ (Tropic.spot_intro q5 q16 1 q2 19 rfl rfl) q14 _
                                                     (Tropic.spot_intro q5 q16 8 q14 19 rfl rfl) q49 (Tropic.Step.cmp_z q5 (v g) q2 q8 q1) (@Tropic.Mag.rootMark q5 q6)) _ (@Tropic.Mag.weak q5 q16 q6 q6 q14 _
                                                     (Tropic.spot_intro q5 q16 8 q14 19 rfl rfl) qi1 _ (Tropic.spot_intro q5 q16 9 qi1 19 rfl rfl) q70 q61 (@Tropic.Mag.rootMark q5 q6))) (@Tropic.checked q5 q16 _ 19 rfl rfl) :);
                                                     (Tropic.Mag.finish _ _ q71 :) :); have q73 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q16 8 q14 19 rfl rfl) q72 :); have q81 := (fun
                                                     (q79 : Tropic.Good q5 true true q2) => have q80 := (Tropic.Step.sign_zero q5 q2 (And.left (howe_bounds qi1 qi2)) q79 :); (Tropic.Step.cmp_z q5 (v g) q2 q8 q1 q80 :) :); have q83 := (fun
                                                     (q31 : ¬Tropic.Cmp q5 q6 q2 q12) => have q74 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q16 2 q12 19 rfl rfl) q31 :); have q77 := (Tropic.Lin.plus _ _ _ _
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) q74 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q75 q76) :);
                                                     have q78 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) q73 _ q77 :); (Tropic.Lin.finish q5 q16 true q2 true (Tropic.Pack.spot (Nat.pow 19 1))
                                                     (Tropic.spot_intro q5 q16 1 q2 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8))
                                                     (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot
                                                     (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.spot
                                                     (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.Pack.spot (Nat.pow 19 11)))
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))))
                                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 19 12)))))) (Tropic.Lin.plus _ _ _ _ _ q48 _ q78) 0 (@Tropic.checked q5 q16 _ 19 rfl rfl) q81 :) :); have q84 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q83)
                                                     (Tropic.Step.cmp_z q5 (v g) q2 q8 q1) :); have q85 := (Tropic.Step.of_zero _ (Tropic.Op.sub q5 |qi2| q13) true (Tropic.Op.maxComp q5 qi2 q13 q84) :);
                                                     have q86 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ (@Tropic.spot_intro q5 q16 7 _ 19 rfl rfl) q85 :); have q91 := (fun (q88 : Tropic.Good q5 true true q12) =>
                                                     have q89 := (Tropic.Step.sign_zero _ q12 (Tropic.Op.maxX q5 qi2 q13) q88 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q83) (Tropic.Step.cmp_z q5 (v g) q2 q8 q1) q89 :) :);
                                                     have q93 := (fun (q22 : ¬Tropic.Promo q5 false q12 qi2) => have q29 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q16 0 qi2 19 rfl rfl) q22 :);
                                                     have q30 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 0)) q29 2 :); have q87 := (Tropic.Lin.plus _ _ _ _ _ q30 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) q86 :);
                                                     (Tropic.Lin.finish q5 q16 true q12 true (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.spot_intro q5 q16 2 q12 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))))
                                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 19 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))))
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 0)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))))
                                                     (Tropic.Lin.plus _ _ _ _ _ q28 _ q87) 0 (@Tropic.checked q5 q16 _ 19 rfl rfl) q91 :) :); have q94 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q93) :);
                                                     have q95 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 1 q2 19 rfl rfl) _ _ (Tropic.spot_intro q5 q16 2 q12 19 rfl rfl) (Classical.byContradiction q83) (Tropic.Step.cmp_z q5
                                                     (v g) q2 q8 q1) (Tropic.Mag.rootMark q5 q6) :); have q96 := (Tropic.Mag.weak _ _ _ q6 _ _ (Tropic.spot_intro q5 q16 2 q12 19 rfl rfl) _ _
                                                     (Tropic.spot_intro q5 q16 0 qi2 19 rfl rfl) q94 q84 (Tropic.Mag.rootMark q5 q6) :); have q98 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 0 qi2 19 rfl rfl) _ _
                                                     (Tropic.spot_intro q5 q16 1 q2 19 rfl rfl) q21 (Tropic.Step.cmp_link _ q6 _ _ q94 q84) _ (Tropic.Mag.plus _ _ _ _ q95 _ q96) q97 :); (Tropic.Mag.finish _ _ q98 :)
                                                   exact Classical.byContradiction q99),res_owe s m⟩

theorem rowe_nonneg : 0 ≤ rowe σ a := by (set_option backward.isDefEq.respectTransparency false in
                                          have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                          let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                          let q5 := R.val (rowe σ a)
                                          let q6 := q5 - howe (R.val σ) (R.val a)
                                          have q7 := Tropic.Op.subRow q4 q5 (howe (R.val σ) (R.val a))
                                          let q8 := Tropic.Step.one q4
                                          let q9 := @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (@R.val g 0) q5
                                          let q10 : (Tropic.Basis q4) := { base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q8) fun h => q9)) (Tropic.fork q4 3 (fun h => q5) (Tropic.fork q4 4
                                            (fun h => howe (R.val σ) (R.val a)) fun h => Tropic.Step.zero q4)) }
                                          have q11 := Tropic.spot_intro q4 q10 4 (howe (R.val σ) (R.val a)) 9 rfl rfl
                                          have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q10 0 q6 9 rfl rfl) _ _ q11 _ _ (Tropic.spot_intro q4 q10 3 q5 9 rfl rfl) q7
                                          have q13 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzNeg _ _ _ q12)
                                          have q14 := Tropic.Lin.ofGood _ _ true q5 false _ _ q11 (@And.left _ _ (@howe_bounds _ _))
                                          let q25 := Tropic.Step.two q4
                                          have q27 := Iff.refl (@Not (@Eq (Obj.El (fixed ℝ)) (@R.val g 0) q5))
                                          have q35 := @Iff.mp _ (¬Tropic.Cmp q4 (v g) q8 q6) (@Iff.refl _) (@val_rowe g σ a)
                                          have q39 := Tropic.Lin.ofZero _ _ false q9 _ (@Tropic.Lin.rzNeg q4 q10 _ (@Tropic.Lin.radd q4 q10 q9 _ (Tropic.spot_intro q4 q10 2 q9 9 rfl rfl) q5 _ (Tropic.spot_intro q4 q10 3 q5 9 rfl rfl) _ _
                                            (@Tropic.spot_intro q4 q10 5 _ 9 rfl rfl) (@Tropic.Op.subRow q4 _ q5)))
                                          have q40 := Tropic.spot_intro q4 q10 5 (Tropic.Step.zero q4) 9 rfl rfl
                                          have q48 := Tropic.checked q4 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))))) 9 rfl rfl
                                          have q50 := fun (q1 : ¬0 ≤ rowe σ a) => have q18 := (fun (q17 : Tropic.Good q4 true false q5) => q1 (@Iff.mpr _ _ (@RTrop.le g _ _) q17) :); have q20 := (fun (q2 : ¬Tropic.Promo q4 false q5 q6) =>
                                            have q15 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q10 0 q6 9 rfl rfl) q2 :); have q16 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 9 4)) q14 (Tropic.Pack.spot
                                            (Nat.pow 9 0)) q15 :); (Tropic.Lin.finish q4 q10 true q5 false (Tropic.Pack.spot (Nat.pow 9 3)) (@Tropic.spot_intro q4 _ 3 q5 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4))
                                            (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Lin.plus _ _ _ _ _ q13 _ q16) 0 (@Tropic.checked q4 q10 _ 9 rfl rfl) q18 :) :); have q21 := (Tropic.Step.promo_cmp _ _ _ _
                                            (Classical.byContradiction q20) :); have q24 := (fun (q22 : Tropic.Good q4 false false q5) => have q23 := (@Iff.mpr _ (Tropic.Good q4 true false q5) (@RTrop.le g 0 (rowe σ a))
                                            (Tropic.Step.of_zero q4 q5 false q22) :); (q1 q23 :) :); have q31 := (fun (q28 : @Eq (Obj.El (fixed ℝ)) (@R.val g 0) q5) => have q29 := (Tropic.Step.of_zero q4 q5 false (@Iff.mp _ _
                                            (@Tropic.Op.eqZero q4 q5) q28) :); have q30 := (@Iff.mpr _ (Tropic.Good q4 true false q5) (@RTrop.le g 0 (rowe σ a)) q29 :); (q1 q30 :) :); have q32 := (Tropic.Op.impApp _ _ (@R.gap g 0
                                            (rowe σ a)) (Iff.mpr q27 q31) :); have q34 := (fun (q26 : ¬Tropic.Cmp q4 (v g) q8 q9) => @Iff.mp _ (¬¬Grow (v g) 1 q9) (@Iff.refl _) q32 (@Iff.mpr _ _ (@Iff.refl _) q26) :);
                                            have q36 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q10 1 q8 9 rfl rfl) _ _ (Tropic.spot_intro q4 q10 2 q9 9 rfl rfl) (Classical.byContradiction q34) (Tropic.Step.cmp_z _ _ _ _ q35)
                                            (Tropic.Mag.rootMark q4 (v g)) :); have q37 := (Tropic.Mag.weak _ _ _ q25 _ _ (Tropic.spot_intro q4 q10 3 q5 9 rfl rfl) _ _ (Tropic.spot_intro q4 q10 0 q6 9 rfl rfl) q21 q24 (Tropic.Mag.twoMark q4
                                            (v g)) :); have q43 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) (Tropic.Step.cmp_z _ _ _ _ q35) :); have q45 := (fun (q38 : ¬Tropic.Cmp q4 q25 q9 q5) =>
                                            have q41 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q10 3 q5 9 rfl rfl) q38 :); have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5)))
                                            (Tropic.Lin.ofGood _ _ false q9 true _ _ q40 rfl) (Tropic.Pack.spot (Nat.pow 9 3)) q41 :); (Tropic.Lin.finish q4 q10 false q9 true (Tropic.Pack.spot (Nat.pow 9 2))
                                            (Tropic.spot_intro q4 q10 2 q9 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 3)))
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Pack.spot (Nat.pow 9 3))))
                                            (Tropic.Lin.plus _ _ _ _ _ q39 _ q42) 0 (@Tropic.checked q4 q10 _ 9 rfl rfl) q43 :) :); have q46 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q10 2 q9 9 rfl rfl) _ _
                                            (Tropic.spot_intro q4 q10 3 q5 9 rfl rfl) (Classical.byContradiction q45) q43 (Tropic.Mag.twoMark q4 (v g)) :); have q47 := (Tropic.Mag.plus _ _ _ _ q36 _ (Tropic.Mag.plus _ _ _ _ q37 _ q46) :);
                                            have q49 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q10 0 q6 9 rfl rfl) _ _ (Tropic.spot_intro q4 q10 1 q8 9 rfl rfl) q35 (Tropic.Step.cmp_link _ q25 _ _ q21 q24) _ q47 q48 :);
                                            (Tropic.Mag.finish _ _ q49 :)
                                          exact Classical.byContradiction q50)

theorem rowe_le : rowe σ a ≤ |σ| + |a| := by (set_option backward.isDefEq.respectTransparency false in
                                              let q2 := |σ| + |a|
                                              have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                              let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                              let q6 := R.val (rowe σ a)
                                              let q7 := R.val |σ| + R.val |a|
                                              let q8 := Tropic.Op.sub q5 q6 q7
                                              let q9 := howe (R.val σ) (R.val a)
                                              let q10 := q6 - q9
                                              let q11 := Tropic.Step.one q5
                                              let q12 := Tropic.Op.sub q5 q9 q7
                                              let q13 : (Tropic.Basis q5) := { base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q10) (Tropic.fork q5 1 (fun h => q11) fun h => q8)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h =>
                                                q7) fun h => q6) (Tropic.fork q5 5 (fun h => q9) fun h => q12)) }
                                              have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q13 2 q8 13 rfl rfl) _ _ (Tropic.spot_intro q5 q13 3 q7 13 rfl rfl) _ _ (Tropic.spot_intro q5 q13 4 q6 13 rfl rfl)
                                                (Tropic.Op.subRow q5 q6 q7)
                                              have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q13 0 q10 13 rfl rfl) _ _ (Tropic.spot_intro q5 q13 5 q9 13 rfl rfl) _ _ (Tropic.spot_intro q5 q13 4 q6 13 rfl rfl)
                                                (Tropic.Op.subRow q5 q6 q9)
                                              have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q13 6 q12 13 rfl rfl) _ _ (Tropic.spot_intro q5 q13 3 q7 13 rfl rfl) _ _ (Tropic.spot_intro q5 q13 5 q9 13 rfl rfl)
                                                (Tropic.Op.subRow q5 q9 q7)
                                              have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ (Tropic.Lin.rzPlus _ _ _ q15 _ q16)
                                              have q19 := @Iff.mp (q9 ≤ |R.val σ| + |R.val a|) (Tropic.Good q5 true true q12) (Tropic.Op.leSub q5 q9 q7) (@And.right _ _ (@howe_bounds _ _))
                                              have q20 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q5 q13 6 q12 13 rfl rfl) q19
                                              let q30 := R.val q2
                                              have q42 := @Iff.mp _ (¬Tropic.Cmp q5 (v g) q11 q10) (@Iff.refl _) (@val_rowe g σ a)
                                              have q45 := Tropic.checked q5 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 13 2)))))) 13 rfl rfl
                                              have q47 := fun (q1 : ¬rowe σ a ≤ q2) => have q25 := (fun (q23 : Tropic.Good q5 true true q8) => q1 (@Iff.mpr _ _ (@RTrop.le g _ q2) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q6 q7) q23)) :);
                                                have q27 := (fun (q3 : ¬Tropic.Promo q5 true q8 q10) => have q18 := (Tropic.Lin.ofNotPromo q5 q13 q8 true q10 (Tropic.Pack.spot (Nat.pow 13 0))
                                                (Tropic.spot_intro q5 q13 0 q10 13 rfl rfl) q3 :); have q21 := (Tropic.Lin.plus q5 q13 true q8 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q18 (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 13 6))) q20 :); have q22 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q17) _ q21 :); (Tropic.Lin.finish q5 q13 true q8 true (Tropic.Pack.spot (Nat.pow 13 2))
                                                (@Tropic.spot_intro q5 _ 2 q8 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot
                                                (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot
                                                (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 3)))
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))) q22 0
                                                (@Tropic.checked q5 q13 _ 13 rfl rfl) q25 :) :); have q28 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q27) :); have q32 := (fun (q29 : Tropic.Good q5 false false q8) =>
                                                have q31 := (@Iff.mpr (q6 ≤ q30) (Tropic.Good q5 true true q8) (Tropic.Op.leSub q5 q6 q7) (Tropic.Step.of_zero _ _ true q29) :); (q1 (Iff.mpr (@RTrop.le g (rowe σ a) q2) q31) :) :);
                                                have q33 := (Tropic.Step.cmp_link _ (Tropic.Step.two q5) _ _ q28 q32 :); have q38 := (fun (q35 : q6 = q30) => have q36 := (@Iff.mp (q6 = q30) (Tropic.Good q5 false false q8)
                                                (Tropic.Op.eqSub q5 q6 q7) q35 :); have q37 := (@Iff.mpr (q6 ≤ q30) (Tropic.Good q5 true true q8) (Tropic.Op.leSub q5 q6 q7) (Tropic.Step.of_zero _ _ true q36) :); (q1 (Iff.mpr (@RTrop.le g
                                                (rowe σ a) q2) q37) :) :); have q39 := (Tropic.Op.impApp _ _ (@R.gap g (rowe σ a) q2) (Iff.mpr (@Iff.refl _) q38) :); have q41 := (fun (q34 : ¬Tropic.Cmp q5 (v g) q11 q8) => @Iff.mp _ (¬¬Grow
                                                (v g) 1 (q6 - q30)) (@Iff.refl _) q39 (@Iff.mpr _ _ (@Iff.refl _) q34) :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 1 q11 13 rfl rfl) _ _
                                                (Tropic.spot_intro q5 q13 2 q8 13 rfl rfl) (Classical.byContradiction q41) (Tropic.Step.cmp_z _ _ _ _ q42) (Tropic.Mag.rootMark q5 (v g)) :); have q44 := (Tropic.Mag.weak _ _ _
                                                (Tropic.Step.two q5) _ _ (Tropic.spot_intro q5 q13 2 q8 13 rfl rfl) _ _ (Tropic.spot_intro q5 q13 0 q10 13 rfl rfl) q28 q32 (Tropic.Mag.twoMark q5 (v g)) :);
                                                have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q13 0 q10 13 rfl rfl) _ _ (Tropic.spot_intro q5 q13 1 q11 13 rfl rfl) q42 q33 _ (Tropic.Mag.plus _ _ _ _ q43 _ q44) q45 :);
                                                (Tropic.Mag.finish _ _ q46 :)
                                              exact Classical.byContradiction q47)

theorem rowe_lip : |rowe σ a - rowe τ b| ≤ |σ-τ| + |a-b| := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := rowe σ a
   let q3 := |q2 - rowe τ b|
   let q4 := |σ - τ| + |a - b|
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   let q8 := |R.val (q2 - rowe τ b)|
   let q9 := R.val |σ - τ| + R.val |a - b|
   let q10 := Tropic.Op.sub q7 q8 q9
   let q11 := R.val (rowe τ b)
   let q12 := howe (R.val τ) (R.val b)
   let q13 := q11 - q12
   let q14 := R.val q2 - q11
   let q15 := Tropic.Op.neg q7 q14
   let q16 := |howe (R.val σ) (R.val a) - q12|
   let q17 := Tropic.Op.sub q7 q16 q9
   let q18 := R.val q2 - howe (R.val σ) (R.val a)
   let q19 := Tropic.Op.sub q7 q8 q14
   let q20 := Tropic.Step.one q7
   let q21 : (Tropic.Basis q7) := { base := 37, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q14) fun h => q11) (Tropic.fork q7 2 (fun h => R.val q2) (Tropic.fork q7 3 (fun h => q15) fun h =>
                                      Tropic.Step.zero q7))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => Tropic.Op.sub q7 q8 q15) fun h => q8) (Tropic.fork q7 7 (fun h => q10) (Tropic.fork q7 8 (fun h => q9) fun h => howe (R.val σ)
                                      (R.val a) - q12)))) (Tropic.fork q7 14 (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => q12) fun h => howe (R.val σ) (R.val a)) (Tropic.fork q7 12 (fun h => Tropic.Op.neg q7 (howe (R.val σ)
     (R.val a) - q12)) (Tropic.fork q7 13 (fun h => Tropic.Op.sub q7 q16 (Tropic.Op.neg q7 (howe (R.val σ) (R.val a) - q12))) fun h => q16))) (Tropic.fork q7 17 (Tropic.fork q7 15 (fun h => q17) (Tropic.fork q7 16 (fun h => q18) fun h =>
     q13)) (Tropic.fork q7 18 (fun h => q19) (Tropic.fork q7 19 (fun h => Tropic.Op.sub q7 q16 (howe (R.val σ) (R.val a) - q12)) fun h => q20)))) }
   have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q21 0 q14 37 rfl rfl) _ _ (Tropic.spot_intro q7 q21 1 q11 37 rfl rfl) _ _ (Tropic.spot_intro q7 q21 2 (R.val q2) 37 rfl rfl) (Tropic.Op.subRow q7 (R.val q2) q11)
   have q23 := Tropic.spot_intro q7 q21 4 (Tropic.Step.zero q7) 37 rfl rfl
   have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q21 3 q15 37 rfl rfl) _ _ (Tropic.spot_intro q7 q21 0 q14 37 rfl rfl) _ _ q23 (Tropic.Op.negRow q7 q14)
   have q25 := Tropic.Lin.rzPlus _ _ _ q22 _ (Tropic.Lin.rzNeg _ _ _ q24)
   have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q21 _ (@Tropic.Lin.radd q7 q21 q10 _ (@Tropic.spot_intro q7 q21 7 q10 37 rfl rfl) q9 _ (@Tropic.spot_intro q7 q21 8 q9 37 rfl rfl) q8 _ (@Tropic.spot_intro q7 q21 6 q8 37 rfl rfl)
     (@Tropic.Op.subRow q7 q8 q9))) _ (@Tropic.Lin.rzNeg q7 q21 _ (@Tropic.Lin.radd q7 q21 _ _ (@Tropic.spot_intro q7 q21 9 _ 37 rfl rfl) q12 _ (@Tropic.spot_intro q7 q21 10 q12 37 rfl rfl) _ _ (@Tropic.spot_intro q7 q21 11 _ 37 rfl rfl)
     (@Tropic.Op.subRow q7 _ q12)))
   have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q21 _ _ (@Tropic.spot_intro q7 q21 5 _ 37 rfl rfl) q15 _ (Tropic.spot_intro q7 q21 3 q15 37 rfl rfl) q8 _ (@Tropic.spot_intro q7 q21 6 q8 37 rfl rfl)
     (@Tropic.Op.subRow q7 q8 q15)) _ q26
   have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q21 _ _ (@Tropic.spot_intro q7 q21 12 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q7 q21 9 _ 37 rfl rfl) _ _ q23 (@Tropic.Op.negRow q7 _)) _ (@Tropic.Lin.rzNeg q7 q21 _
     (@Tropic.Lin.radd q7 q21 _ _ (@Tropic.spot_intro q7 q21 13 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q7 q21 12 _ 37 rfl rfl) q16 _ (@Tropic.spot_intro q7 q21 14 q16 37 rfl rfl) (@Tropic.Op.subRow q7 q16 _)))
   have q29 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q21 15 q17 37 rfl rfl) _ _ (Tropic.spot_intro q7 q21 8 q9 37 rfl rfl) _ _ (Tropic.spot_intro q7 q21 14 q16 37 rfl rfl) (Tropic.Op.subRow q7 q16 q9)
   have q30 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q21 17 q13 37 rfl rfl) _ _ (Tropic.spot_intro q7 q21 10 q12 37 rfl rfl) _ _ (Tropic.spot_intro q7 q21 1 q11 37 rfl rfl) (Tropic.Op.subRow q7 q11 q12)
   have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q21 _ (@Tropic.Lin.radd q7 q21 q18 _ (@Tropic.spot_intro q7 q21 16 q18 37 rfl rfl) _ _ (@Tropic.spot_intro q7 q21 11 _ 37 rfl rfl) _ _ (Tropic.spot_intro q7 q21 2
     (R.val q2) 37 rfl rfl) (@Tropic.Op.subRow q7 _ _))) _ q30
   have q32 := Tropic.Lin.rzPlus _ _ _ q28 _ (Tropic.Lin.rzPlus _ _ _ q29 _ q31)
   have q33 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q25 _ q27) _ q32
   have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q21 _ (@Tropic.Lin.radd q7 q21 q10 _ (Tropic.spot_intro q7 q21 7 q10 37 rfl rfl) q9 _ (Tropic.spot_intro q7 q21 8 q9 37 rfl rfl) q8 _ (@Tropic.spot_intro q7 q21 6 q8 37 rfl rfl)
     (@Tropic.Op.subRow q7 q8 q9))) _ (@Tropic.Lin.radd q7 q21 _ _ (@Tropic.spot_intro q7 q21 9 _ 37 rfl rfl) q12 _ (Tropic.spot_intro q7 q21 10 q12 37 rfl rfl) _ _ (@Tropic.spot_intro q7 q21 11 _ 37 rfl rfl) (@Tropic.Op.subRow q7 _ q12))
   have q36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q7 q21 _ (@Tropic.Lin.rzNeg q7 q21 _ q22) _ (@Tropic.Lin.radd q7 q21 q19 _ (@Tropic.spot_intro q7 q21 18 q19 37 rfl rfl) q14 _ (Tropic.spot_intro q7 q21 0 q14 37 rfl rfl) q8 _
     (@Tropic.spot_intro q7 q21 6 q8 37 rfl rfl) (@Tropic.Op.subRow q7 q8 q14))) _ q35
   have q37 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q21 _ (@Tropic.Lin.radd q7 q21 _ _ (@Tropic.spot_intro q7 q21 19 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q7 q21 9 _ 37 rfl rfl) q16 _ (Tropic.spot_intro q7 q21 14 q16 37 rfl rfl)
     (@Tropic.Op.subRow q7 q16 _))) _ q29
   have q38 := Tropic.Lin.rzPlus _ _ _ q37 _ (@Tropic.Lin.rzPlus q7 q21 _ (@Tropic.Lin.radd q7 q21 q18 _ (@Tropic.spot_intro q7 q21 16 q18 37 rfl rfl) _ _ (@Tropic.spot_intro q7 q21 11 _ 37 rfl rfl) _ _ (Tropic.spot_intro q7 q21 2
     (R.val q2) 37 rfl rfl) (@Tropic.Op.subRow q7 _ _)) _ (@Tropic.Lin.rzNeg q7 q21 _ q30))
   have q39 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q36 _ q38)
   have q41 := Tropic.Lin.ofGood _ _ true q10 false _ _ (@Tropic.spot_intro q7 q21 19 _ 37 rfl rfl) (@Tropic.Op.maxX q7 _ _)
   have q43 := @Iff.mp (q16 ≤ |R.val σ - R.val τ| + |R.val a - R.val b|) (Tropic.Good q7 true true q17) (Tropic.Op.leSub q7 q16 q9) (howe_lip (R.val σ) (R.val a) (R.val τ) (R.val b))
   have q44 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q7 q21 15 q17 37 rfl rfl) q43
   let q47 := R.val q3
   let q48 := R.val q4
   let q51 := Tropic.Step.two q7
   have q61 := @Iff.mp _ (¬Tropic.Cmp q7 (v g) q20 q13) (@Iff.refl _) (@val_rowe g τ b)
   have q82 := Tropic.Lin.ofGood _ _ true q10 false _ _ (@Tropic.spot_intro q7 q21 13 _ 37 rfl rfl) (@Tropic.Op.maxY q7 _ _)
   have q97 := Tropic.checked q7 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 17)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 20)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 7)))))) 37 rfl rfl
   have q99 := fun (q1 : ¬q3 ≤ q4) => have q50 := (fun (q46 : Tropic.Good q7 false false q10) => have q49 := (@Iff.mpr (q47 ≤ q48) (Tropic.Good q7 true true q10) (Tropic.Op.leSub q7 q8 q9) (Tropic.Step.of_zero _ _ true q46) :); (q1 (Iff.mpr
     (@RTrop.le g q3 q4) q49) :) :); have q57 := (fun (q54 : q47 = q48) => have q55 := (@Iff.mp (q47 = q48) (Tropic.Good q7 false false q10) (Tropic.Op.eqSub q7 q8 q9) q54 :); have q56 := (@Iff.mpr (q47 ≤ q48) (Tropic.Good q7 true true q10)
     (Tropic.Op.leSub q7 q8 q9) (Tropic.Step.of_zero _ _ true q55) :); (q1 (Iff.mpr (@RTrop.le g q3 q4) q56) :) :); have q58 := (Tropic.Op.impApp _ _ (@R.gap g q3 q4) (Iff.mpr (@Iff.refl _) q57) :); have q60 := (fun (q53 : ¬Tropic.Cmp q7
     (v g) q20 q10) => @Iff.mp _ (¬¬Grow (v g) 1 (q47 - q48)) (@Iff.refl _) q58 (@Iff.mpr _ _ (@Iff.refl _) q53) :); have q62 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q21 20 q20 37 rfl rfl) _ _
     (Tropic.spot_intro q7 q21 7 q10 37 rfl rfl) (Classical.byContradiction q60) (Tropic.Step.cmp_z _ _ _ _ q61) (Tropic.Mag.rootMark q7 (v g)) :); have q65 := (fun (q45 : Tropic.Promo q7 true q10 q18) =>
     have q52 := (Tropic.Step.cmp_link _ q51 _ _ (Tropic.Step.promo_cmp _ _ _ _ q45) q50 :); have q63 := (Tropic.Mag.weak _ _ _ q51 _ _ (Tropic.spot_intro q7 q21 7 q10 37 rfl rfl) _ _ (Tropic.spot_intro q7 q21 16 q18 37 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q45) q50 (Tropic.Mag.twoMark q7 (v g)) :); have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q21 16 q18 37 rfl rfl) _ _ (Tropic.spot_intro q7 q21 20 q20 37 rfl rfl) (@Iff.mp _ _
     (@Iff.refl _) (@val_rowe g σ a)) q52 _ (Tropic.Mag.plus _ _ _ _ q62 _ q63) (@Tropic.checked q7 q21 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ q64 :) :); have q66 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q7 q21 16 q18 37 rfl rfl) q65 :); have q70 := (fun (q67 : Tropic.Promo q7 false q10 q13) => have q68 := (Tropic.Step.cmp_link _ q51 _ _ (Tropic.Step.promo_cmp _ _ _ _ q67) q50 :);
     have q69 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q21 17 q13 37 rfl rfl) _ _ (Tropic.spot_intro q7 q21 20 q20 37 rfl rfl) q61 q68 _ (@Tropic.Mag.plus q7 q21 _ _ q62 _ (@Tropic.Mag.weak q7 q21 _ q51 q10 _
     (Tropic.spot_intro q7 q21 7 q10 37 rfl rfl) q13 _ (Tropic.spot_intro q7 q21 17 q13 37 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q67) q50 (Tropic.Mag.twoMark q7 (v g)))) (@Tropic.checked q7 q21 _ 37 rfl rfl) :);
     (Tropic.Mag.finish _ _ q69 :) :); have q71 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q21 17 q13 37 rfl rfl) q70 :); have q72 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 16))) q66
     (Tropic.Pack.spot (Nat.pow 37 17)) q71 :); have q73 := (Tropic.Lin.plus q7 q21 true q10 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15))) q44 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 16))) (Tropic.Pack.spot
     (Nat.pow 37 17))) q72 :); have q77 := (fun (q75 : Tropic.Good q7 true true q10) => q1 (@Iff.mpr _ _ (@RTrop.le g q3 q4) (@Iff.mpr _ _ (Tropic.Op.leSub q7 q8 q9) q75)) :); have q79 := (fun (q34 : Tropic.Good q7 false false q19) =>
     have q40 := (Tropic.Lin.ofGood q7 q21 true q10 true q19 (Tropic.Pack.spot (Nat.pow 37 18)) (Tropic.spot_intro q7 q21 18 q19 37 rfl rfl) (Tropic.Step.of_zero _ _ true q34) :); have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 18))) q40 (Tropic.Pack.spot (Nat.pow 37 19)) q41 :); have q74 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q39 _ q42) _ q73 :); (Tropic.Lin.finish q7 q21 true q10 true (Tropic.Pack.spot
     (Nat.pow 37 7)) (Tropic.spot_intro q7 q21 7 q10 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 37 0)) (Tropic.Pack.spot (Nat.pow 37 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 18)) (Tropic.Pack.spot (Nat.pow 37 0))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.Pack.spot (Nat.pow 37 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 9)) (Tropic.Pack.spot (Nat.pow 37 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 11)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 19)) (Tropic.Pack.spot (Nat.pow 37 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 15)) (Tropic.Pack.spot
     (Nat.pow 37 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 16)) (Tropic.Pack.spot (Nat.pow 37 11))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 37 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 17)) (Tropic.Pack.spot (Nat.pow 37 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 1)))))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 18))) (Tropic.Pack.spot (Nat.pow 37 19)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 16)))
     (Tropic.Pack.spot (Nat.pow 37 17))))) q74 0 (@Tropic.checked q7 q21 _ 37 rfl rfl) q77 :) :); have q80 := (Tropic.Step.of_zero _ (Tropic.Op.sub q7 q8 q15) true (Tropic.Op.maxComp q7 q14 q15 q79) :);
     have q81 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro q7 q21 5 _ 37 rfl rfl) q80 :); have q83 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 5))) q81 (Tropic.Pack.spot (Nat.pow 37 13)) q82 :);
     have q84 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q33) _ q83 :); have q88 := (fun (q85 : Tropic.Promo q7 false q10 q18) => have q86 := (Tropic.Step.cmp_link _ q51 _ _ (Tropic.Step.promo_cmp _ _ _ _ q85) q50 :);
     have q87 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q21 16 q18 37 rfl rfl) _ _ (Tropic.spot_intro q7 q21 20 q20 37 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@val_rowe g σ a)) q86 _ (@Tropic.Mag.plus q7 q21 _ _ q62 _
     (@Tropic.Mag.weak q7 q21 _ q51 q10 _ (Tropic.spot_intro q7 q21 7 q10 37 rfl rfl) q18 _ (Tropic.spot_intro q7 q21 16 q18 37 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q85) q50 (Tropic.Mag.twoMark q7 (v g))))
     (@Tropic.checked q7 q21 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ q87 :) :); have q89 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q21 16 q18 37 rfl rfl) q88 :); have q94 := (fun (q5 : ¬Tropic.Promo q7 true q10 q13) =>
     have q90 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q21 17 q13 37 rfl rfl) q5 :); have q91 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 16)) q89 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 37 17))) q90 :); have q92 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15))) q44 _ q91 :); (Tropic.Lin.finish q7 q21 true q10 true (Tropic.Pack.spot (Nat.pow 37 7))
     (@Tropic.spot_intro q7 _ 7 q10 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.spot
     (Nat.pow 37 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 3)) (Tropic.Pack.spot (Nat.pow 37 0))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 37 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 5)) (Tropic.Pack.spot (Nat.pow 37 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.Pack.spot (Nat.pow 37 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 37 9)) (Tropic.Pack.spot (Nat.pow 37 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 11)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 12)) (Tropic.Pack.spot
     (Nat.pow 37 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 13)) (Tropic.Pack.spot (Nat.pow 37 12))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 37 14)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 15)) (Tropic.Pack.spot (Nat.pow 37 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 14)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 16)) (Tropic.Pack.spot (Nat.pow 37 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 17))
     (Tropic.Pack.spot (Nat.pow 37 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 1)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 5))) (Tropic.Pack.spot (Nat.pow 37 13)))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 17)))))) (Tropic.Lin.plus _ _ _ _ _ q84 _ q92) 0
     (@Tropic.checked q7 q21 _ 37 rfl rfl) q77 :) :); have q95 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q94) :); have q96 := (Tropic.Mag.weak _ _ _ q51 _ _ (Tropic.spot_intro q7 q21 7 q10 37 rfl rfl) _ _
     (Tropic.spot_intro q7 q21 17 q13 37 rfl rfl) q95 q50 (Tropic.Mag.twoMark q7 (v g)) :); have q98 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q21 17 q13 37 rfl rfl) _ _ (Tropic.spot_intro q7 q21 20 q20 37 rfl rfl) q61
     (Tropic.Step.cmp_link _ q51 _ _ q95 q50) _ (Tropic.Mag.plus _ _ _ _ q62 _ q96) q97 :); (Tropic.Mag.finish _ _ q98 :)
   exact Classical.byContradiction q99)

theorem rowe_scale {t : g.R} (p : 0 ≤ t) :
    rowe (t*σ) (t*a) = t * rowe σ a := by
  unfold rowe
  rw [Scale.R.val_mul,Scale.R.val_mul, howe_scale _ _ (t:=t.val) p, Scale.res_mul (by (set_option backward.isDefEq.respectTransparency false in
                                                                                       have q2 := fun (q1 : ¬Scale.Mod g (R.val t)) => q1 (@R.mod g t)
                                                                                       exact Classical.byContradiction q2)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                                                 let q2 := howe (R.val σ) (R.val a)
                                                                                                                                 have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                                                 let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                                                                                 let q6 := Tropic.Step.two q5
                                                                                                                                 let q8 := Tropic.Step.one q5
                                                                                                                                 have q10 := fun (q7 : Tropic.Good q5 false false q8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q7)
                                                                                                                                 let q12 := Tropic.Op.sub q5 |R.val a| (R.val a)
                                                                                                                                 let q13 := Tropic.Op.neg q5 (R.val a)
                                                                                                                                 let q14 := Tropic.Op.sub q5 |R.val σ| (R.val σ)
                                                                                                                                 let q15 := Tropic.Op.neg q5 (R.val σ)
                                                                                                                                 let q16 : (Tropic.Basis q5) := { base := 19, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => R.val a) (Tropic.fork q5 1 (fun h => q2) fun h => q12)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q8) fun h => q13) (Tropic.fork q5 5 (fun h => Tropic.Step.zero q5) fun h => |R.val a|))) (Tropic.fork q5 10
                                                                                                                                   (Tropic.fork q5 8 (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 |R.val a| q13) fun h => q14) (Tropic.fork q5 9
                                                                                                                                   (fun h => R.val σ) fun h => |R.val σ|)) (Tropic.fork q5 12 (Tropic.fork q5 11 (fun h =>
                                                                                                                                   |R.val σ| + |R.val a|) fun h => Tropic.Op.sub q5 q2 (|R.val σ| + |R.val a|)) (Tropic.fork q5 13 (fun h =>
                                                                                                                                   q15) fun h => Tropic.Op.sub q5 |R.val σ| q15))) }
                                                                                                                                 have q19 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1))
                                                                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                                   (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                                   (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))))) 19 rfl rfl
                                                                                                                                 have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q16 _ (@Tropic.Lin.radd q5 q16 q12 _
                                                                                                                                   (Tropic.spot_intro q5 q16 2 q12 19 rfl rfl) _ _ (Tropic.spot_intro q5 q16 0 (R.val a) 19 rfl rfl) _ _
                                                                                                                                   (@Tropic.spot_intro q5 q16 6 _ 19 rfl rfl) (@Tropic.Op.subRow q5 _ _))) _ (@Tropic.Lin.radd q5 q16 _ _
                                                                                                                                   (@Tropic.spot_intro q5 q16 7 _ 19 rfl rfl) q13 _ (@Tropic.spot_intro q5 q16 4 q13 19 rfl rfl) _ _
                                                                                                                                   (@Tropic.spot_intro q5 q16 6 _ 19 rfl rfl) (@Tropic.Op.subRow q5 _ q13))
                                                                                                                                 have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q16 _ (@Tropic.Lin.radd q5 q16 q13 _
                                                                                                                                   (@Tropic.spot_intro q5 q16 4 q13 19 rfl rfl) _ _ (Tropic.spot_intro q5 q16 0 (R.val a) 19 rfl rfl) _ _
                                                                                                                                   (@Tropic.spot_intro q5 q16 5 _ 19 rfl rfl) (@Tropic.Op.negRow q5 _))) _ q23
                                                                                                                                 have q25 := Tropic.spot_intro q5 q16 5 (Tropic.Step.zero q5) 19 rfl rfl
                                                                                                                                 have q26 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q5)
                                                                                                                                 have q27 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ q25 (Tropic.Step.of_zero _ _ true q26)
                                                                                                                                 have q28 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q24) (Tropic.Pack.swap
                                                                                                                                   (Tropic.Pack.spot (Nat.pow 19 5))) q27
                                                                                                                                 have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q5 q16 _ (@Tropic.Lin.radd q5 q16 q14 _
                                                                                                                                   (@Tropic.spot_intro q5 q16 8 q14 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 9 _ 19 rfl rfl) _ _
                                                                                                                                   (@Tropic.spot_intro q5 q16 10 _ 19 rfl rfl) (@Tropic.Op.subRow q5 _ _)) _ (@Tropic.Lin.radd q5 q16 q12 _
                                                                                                                                   (Tropic.spot_intro q5 q16 2 q12 19 rfl rfl) _ _ (Tropic.spot_intro q5 q16 0 (R.val a) 19 rfl rfl) _ _
                                                                                                                                   (@Tropic.spot_intro q5 q16 6 _ 19 rfl rfl) (@Tropic.Op.subRow q5 _ _))) _ (@Tropic.Lin.rzPlus q5 q16 _
                                                                                                                                   (@Tropic.Lin.radd q5 q16 _ _ (@Tropic.spot_intro q5 q16 10 _ 19 rfl rfl) _ _
                                                                                                                                   (@Tropic.spot_intro q5 q16 6 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 11 _ 19 rfl rfl) rfl) _
                                                                                                                                   (@Tropic.Lin.radd q5 q16 _ _ (@Tropic.spot_intro q5 q16 12 _ 19 rfl rfl) _ _
                                                                                                                                   (@Tropic.spot_intro q5 q16 11 _ 19 rfl rfl) q2 _ (Tropic.spot_intro q5 q16 1 q2 19 rfl rfl)
                                                                                                                                   (@Tropic.Op.subRow q5 q2 _)))
                                                                                                                                 have q45 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q16 _ (@Tropic.Lin.radd q5 q16 q14 _
                                                                                                                                   (Tropic.spot_intro q5 q16 8 q14 19 rfl rfl) _ _ (Tropic.spot_intro q5 q16 9 (R.val σ) 19 rfl rfl) _ _
                                                                                                                                   (@Tropic.spot_intro q5 q16 10 _ 19 rfl rfl) (@Tropic.Op.subRow q5 _ _))) _ (@Tropic.Lin.radd q5 q16 _ _
                                                                                                                                   (@Tropic.spot_intro q5 q16 14 _ 19 rfl rfl) q15 _ (@Tropic.spot_intro q5 q16 13 q15 19 rfl rfl) _ _
                                                                                                                                   (@Tropic.spot_intro q5 q16 10 _ 19 rfl rfl) (@Tropic.Op.subRow q5 _ q15))
                                                                                                                                 have q46 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q16 _ (@Tropic.Lin.radd q5 q16 q15 _
                                                                                                                                   (@Tropic.spot_intro q5 q16 13 q15 19 rfl rfl) _ _ (Tropic.spot_intro q5 q16 9 (R.val σ) 19 rfl rfl) _ _ q25
                                                                                                                                   (@Tropic.Op.negRow q5 _))) _ q45
                                                                                                                                 have q47 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ q25 (Tropic.Step.of_zero _ _ true q26)
                                                                                                                                 have q48 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q46) (Tropic.Pack.swap
                                                                                                                                   (Tropic.Pack.spot (Nat.pow 19 5))) q47
                                                                                                                                 have q51 := Tropic.spot_intro q5 q16 14 (Tropic.Op.sub q5 |R.val σ| q15) 19 rfl rfl
                                                                                                                                 have q75 := Tropic.spot_intro q5 q16 12 (Tropic.Op.sub q5 q2 (|R.val σ| + |R.val a|)) 19 rfl rfl
                                                                                                                                 have q76 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 (|R.val σ| + |R.val a|)))
                                                                                                                                   (Tropic.Op.leSub q5 q2 (|R.val σ| + |R.val a|)) (@And.right _ _ (@howe_bounds _ _))
                                                                                                                                 have q97 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1))
                                                                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                                   (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                                   (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) 19 rfl rfl
                                                                                                                                 have q99 := fun (q1 : ¬Scale.Mod g q2) => have q21 := (fun (q3 : Tropic.Cmp q5 q6 q2 (R.val a)) =>
                                                                                                                                   have q11 := (Tropic.Step.cmp_link _ _ _ _ q3 (Tropic.Step.cmp_z q5 (v g) q2 q8 q1) :);
                                                                                                                                   have q17 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 0 (R.val a) 19 rfl rfl) _ _
                                                                                                                                   (Tropic.spot_intro q5 q16 3 q8 19 rfl rfl) (@R.mod g a) q11 (Tropic.Mag.rootMark q5 (v g)) :);
                                                                                                                                   have q18 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 1 q2 19 rfl rfl) _ _
                                                                                                                                   (Tropic.spot_intro q5 q16 0 (R.val a) 19 rfl rfl) q3 (Tropic.Step.cmp_z q5 (v g) q2 q8 q1)
                                                                                                                                   (Tropic.Mag.twoMark q5 (v g)) :); have q20 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                                                   (Tropic.spot_intro q5 q16 3 q8 19 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q2 19 rfl rfl) q1 q10 _
                                                                                                                                   (Tropic.Mag.plus _ _ _ _ q17 _ q18) q19 :); (Tropic.Mag.finish _ _ q20 :) :); have q38 := (fun
                                                                                                                                   (q33 : Tropic.Promo q5 true q2 (R.val σ)) => have q34 := (Tropic.Step.cmp_link _ q6 _ _
                                                                                                                                   (Tropic.Step.promo_cmp _ _ _ _ q33) (Tropic.Step.cmp_z q5 (v g) q2 q8 q1) :);
                                                                                                                                   have q35 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 9 (R.val σ) 19 rfl rfl) _ _
                                                                                                                                   (Tropic.spot_intro q5 q16 3 q8 19 rfl rfl) (@R.mod g σ) q34 (Tropic.Mag.rootMark q5 (v g)) :);
                                                                                                                                   have q36 := (Tropic.Mag.weak _ _ _ q6 _ _ (Tropic.spot_intro q5 q16 1 q2 19 rfl rfl) _ _
                                                                                                                                   (Tropic.spot_intro q5 q16 9 (R.val σ) 19 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q33) (Tropic.Step.cmp_z q5
                                                                                                                                   (v g) q2 q8 q1) (Tropic.Mag.twoMark q5 (v g)) :); have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                                                   (Tropic.spot_intro q5 q16 3 q8 19 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q2 19 rfl rfl) q1 q10 _
                                                                                                                                   (Tropic.Mag.plus _ _ _ _ q35 _ q36) (@Tropic.checked q5 q16 _ 19 rfl rfl) :);
                                                                                                                                   (Tropic.Mag.finish _ _ q37 :) :); have q39 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q16 9
                                                                                                                                   (R.val σ) 19 rfl rfl) q38 :); have q43 := (fun (q41 : Tropic.Cmp q5 q6 q2 (R.val σ)) =>
                                                                                                                                   have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 3 q8 19 rfl rfl) _ _
                                                                                                                                   (Tropic.spot_intro q5 q16 1 q2 19 rfl rfl) q1 q10 _ (@Tropic.Mag.plus q5 q16 _ _
                                                                                                                                   (@Tropic.Mag.weak q5 q16 _ _ _ _ (Tropic.spot_intro q5 q16 9 (R.val σ) 19 rfl rfl) q8 _
                                                                                                                                   (Tropic.spot_intro q5 q16 3 q8 19 rfl rfl) (@R.mod g σ) (@Tropic.Step.cmp_link q5 q6 q2 _ q41
                                                                                                                                   (Tropic.Step.cmp_z q5 (v g) q2 q8 q1)) (Tropic.Mag.rootMark q5 (v g))) _ (@Tropic.Mag.weak q5 q16 _ q6 q2 _
                                                                                                                                   (Tropic.spot_intro q5 q16 1 q2 19 rfl rfl) _ _ (Tropic.spot_intro q5 q16 9 (R.val σ) 19 rfl rfl) q41
                                                                                                                                   (Tropic.Step.cmp_z q5 (v g) q2 q8 q1) (Tropic.Mag.twoMark q5 (v g))))
                                                                                                                                   (@Tropic.checked q5 q16 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q42 :) :); have q63 := (fun
                                                                                                                                   (q40 : Tropic.Cmp q5 q6 q2 q14) => have q52 := (Tropic.Step.cmp_link _ _ _ _ q40 (Tropic.Step.cmp_z q5
                                                                                                                                   (v g) q2 q8 q1) :); have q53 := (Tropic.Step.of_zero _ (Tropic.Op.sub q5 |R.val σ| q15) true
                                                                                                                                   (Tropic.Op.maxComp q5 (R.val σ) q15 q52) :); have q58 := (fun (q55 : Tropic.Good q5 true true q14) =>
                                                                                                                                   have q56 := (Tropic.Step.sign_zero _ q14 (Tropic.Op.maxX q5 (R.val σ) q15) q55 :);
                                                                                                                                   (Tropic.Step.cmp_link _ _ _ _ q40 (Tropic.Step.cmp_z q5 (v g) q2 q8 q1) q56 :) :); have q60 := (fun
                                                                                                                                   (q44 : ¬Tropic.Promo q5 false q14 (R.val σ)) => have q49 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                                                                                   (Tropic.spot_intro q5 q16 9 (R.val σ) 19 rfl rfl) q44 :); have q50 := (Tropic.Lin.times _ _ _ _
                                                                                                                                   (Tropic.Pack.spot (Nat.pow 19 9)) q49 2 :); have q54 := (Tropic.Lin.plus _ _ _ _ _ q50 (Tropic.Pack.swap
                                                                                                                                   (Tropic.Pack.spot (Nat.pow 19 14))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q51 q53) :);
                                                                                                                                   (Tropic.Lin.finish q5 q16 true q14 true (Tropic.Pack.spot (Nat.pow 19 8))
                                                                                                                                   (Tropic.spot_intro q5 q16 8 q14 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 13)) (Tropic.Pack.spot
                                                                                                                                   (Nat.pow 19 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 9)))
                                                                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                                   (Nat.pow 19 14)) (Tropic.Pack.spot (Nat.pow 19 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))))))
                                                                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                                                   (Nat.pow 19 9)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14)))))
                                                                                                                                   (Tropic.Lin.plus _ _ _ _ _ q48 _ q54) 0 (@Tropic.checked q5 q16 _ 19 rfl rfl) q58 :) :);
                                                                                                                                   have q61 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q60) :);
                                                                                                                                   have q62 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 9 (R.val σ) 19 rfl rfl) _ _
                                                                                                                                   (Tropic.spot_intro q5 q16 1 q2 19 rfl rfl) q43 (Tropic.Step.cmp_link _ q6 _ _ q61 q52) _
                                                                                                                                   (@Tropic.Mag.plus q5 q16 q6 _ (@Tropic.Mag.weak q5 q16 q6 q6 q2 _
                                                                                                                                   (Tropic.spot_intro q5 q16 1 q2 19 rfl rfl) q14 _ (Tropic.spot_intro q5 q16 8 q14 19 rfl rfl) q40
                                                                                                                                   (Tropic.Step.cmp_z q5 (v g) q2 q8 q1) (@Tropic.Mag.rootMark q5 q6)) _ (@Tropic.Mag.weak q5 q16 q6 q6 q14 _
                                                                                                                                   (Tropic.spot_intro q5 q16 8 q14 19 rfl rfl) _ _ (Tropic.spot_intro q5 q16 9 (R.val σ) 19 rfl rfl) q61 q52
                                                                                                                                   (@Tropic.Mag.rootMark q5 q6))) (@Tropic.checked q5 q16 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q62 :) :);
                                                                                                                                   have q64 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q16 8 q14 19 rfl rfl) q63 :);
                                                                                                                                   have q65 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) q39
                                                                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) q64 :); have q66 := (Tropic.Lin.plus _ _ _ _ _
                                                                                                                                   (Tropic.Lin.ofZero _ _ true q2 _ q32) _ q65 :); have q72 := (fun (q67 : Tropic.Promo q5 true q2 (R.val a)) =>
                                                                                                                                   have q68 := (Tropic.Step.cmp_link _ q6 _ _ (Tropic.Step.promo_cmp _ _ _ _ q67) (Tropic.Step.cmp_z q5
                                                                                                                                   (v g) q2 q8 q1) :); have q69 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 0
                                                                                                                                   (R.val a) 19 rfl rfl) _ _ (Tropic.spot_intro q5 q16 3 q8 19 rfl rfl) (@R.mod g a) q68 (Tropic.Mag.rootMark q5
                                                                                                                                   (v g)) :); have q70 := (Tropic.Mag.weak _ _ _ q6 _ _ (Tropic.spot_intro q5 q16 1 q2 19 rfl rfl) _ _
                                                                                                                                   (Tropic.spot_intro q5 q16 0 (R.val a) 19 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q67) (Tropic.Step.cmp_z q5
                                                                                                                                   (v g) q2 q8 q1) (Tropic.Mag.twoMark q5 (v g)) :); have q71 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                                                   (Tropic.spot_intro q5 q16 3 q8 19 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q2 19 rfl rfl) q1 q10 _
                                                                                                                                   (Tropic.Mag.plus _ _ _ _ q69 _ q70) q19 :); (Tropic.Mag.finish _ _ q71 :) :);
                                                                                                                                   have q73 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q16 0 (R.val a) 19 rfl rfl) q72 :);
                                                                                                                                   have q81 := (fun (q79 : Tropic.Good q5 true true q2) => have q80 := (Tropic.Step.sign_zero q5 q2
                                                                                                                                   (@And.left _ _ (@howe_bounds _ _)) q79 :); (Tropic.Step.cmp_z q5 (v g) q2 q8 q1 q80 :) :); have q83 := (fun
                                                                                                                                   (q31 : ¬Tropic.Cmp q5 q6 q2 q12) => have q74 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                                                                   (Tropic.spot_intro q5 q16 2 q12 19 rfl rfl) q31 :); have q77 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                                                                                   (Tropic.Pack.spot (Nat.pow 19 2))) q74 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12)))
                                                                                                                                   (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q75 q76) :); have q78 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                                                                                   (Tropic.Pack.spot (Nat.pow 19 0))) q73 _ q77 :); (Tropic.Lin.finish q5 q16 true q2 true (Tropic.Pack.spot
                                                                                                                                   (Nat.pow 19 1)) (Tropic.spot_intro q5 q16 1 q2 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8))
                                                                                                                                   (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10)))) (Tropic.Pack.plus
                                                                                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap
                                                                                                                                   (Tropic.Pack.spot (Nat.pow 19 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                                   (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))))
                                                                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.Pack.spot (Nat.pow 19 11)))
                                                                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                   (Nat.pow 19 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                                                   (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))
                                                                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12)))))) (Tropic.Lin.plus _ _ _ _ _ q66 _ q78) 0
                                                                                                                                   (@Tropic.checked q5 q16 _ 19 rfl rfl) q81 :) :); have q84 := (Tropic.Step.cmp_link _ _ _ _
                                                                                                                                   (Classical.byContradiction q83) (Tropic.Step.cmp_z q5 (v g) q2 q8 q1) :); have q85 := (Tropic.Step.of_zero _
                                                                                                                                   (Tropic.Op.sub q5 |R.val a| q13) true (Tropic.Op.maxComp q5 (R.val a) q13 q84) :);
                                                                                                                                   have q86 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ (@Tropic.spot_intro q5 q16 7 _ 19 rfl rfl) q85 :);
                                                                                                                                   have q91 := (fun (q88 : Tropic.Good q5 true true q12) => have q89 := (Tropic.Step.sign_zero _ q12
                                                                                                                                   (Tropic.Op.maxX q5 (R.val a) q13) q88 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q83)
                                                                                                                                   (Tropic.Step.cmp_z q5 (v g) q2 q8 q1) q89 :) :); have q93 := (fun (q22 : ¬Tropic.Promo q5 false q12
                                                                                                                                   (R.val a)) => have q29 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q16 0
                                                                                                                                   (R.val a) 19 rfl rfl) q22 :); have q30 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot
                                                                                                                                   (Nat.pow 19 0)) q29 2 :); have q87 := (Tropic.Lin.plus _ _ _ _ _ q30 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                   (Nat.pow 19 7))) q86 :); (Tropic.Lin.finish q5 q16 true q12 true (Tropic.Pack.spot (Nat.pow 19 2))
                                                                                                                                   (Tropic.spot_intro q5 q16 2 q12 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot
                                                                                                                                   (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 0)))
                                                                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                                   (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))))
                                                                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                                                   (Nat.pow 19 0)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))))
                                                                                                                                   (Tropic.Lin.plus _ _ _ _ _ q28 _ q87) 0 (@Tropic.checked q5 q16 _ 19 rfl rfl) q91 :) :);
                                                                                                                                   have q94 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q93) :);
                                                                                                                                   have q95 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 1 q2 19 rfl rfl) _ _
                                                                                                                                   (Tropic.spot_intro q5 q16 2 q12 19 rfl rfl) (Classical.byContradiction q83) (Tropic.Step.cmp_z q5
                                                                                                                                   (v g) q2 q8 q1) (Tropic.Mag.rootMark q5 q6) :); have q96 := (Tropic.Mag.weak _ _ _ q6 _ _
                                                                                                                                   (Tropic.spot_intro q5 q16 2 q12 19 rfl rfl) _ _ (Tropic.spot_intro q5 q16 0 (R.val a) 19 rfl rfl) q94 q84
                                                                                                                                   (Tropic.Mag.rootMark q5 q6) :); have q98 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 0
                                                                                                                                   (R.val a) 19 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q2 19 rfl rfl) q21
                                                                                                                                   (Tropic.Step.cmp_link _ q6 _ _ q94 q84) _ (Tropic.Mag.plus _ _ _ _ q95 _ q96) q97 :);
                                                                                                                                   (Tropic.Mag.finish _ _ q98 :)
                                                                                                                                 exact Classical.byContradiction q99))]
  simp

theorem rowe_zero : rowe 0 a = max a 0 := by
  have h : g.Tiny ((rowe 0 a).val - howe 0 a.val) := val_rowe _ _
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
   let q4 := howe 0 (R.val a)
   let q5 := @max (Obj.El (fixed ℝ)) _ (R.val a) (@R.val g 0)
   let q6 := R.val (rowe 0 a)
   let q7 := Tropic.Op.sub q3 q6 q5
   let q8 := Tropic.Op.sub q3 q4 q5
   let q9 := q6 - q4
   let q10 := Tropic.Step.one q3
   let q11 : (Tropic.Basis q3) := { base := nat_lit 13, env := Tropic.fork q3 (nat_lit 2) (Tropic.fork q3 (nat_lit 0) (fun (h : ℕ) => q7) (Tropic.fork q3 (nat_lit 1) (fun (h : ℕ) => q5) fun (h : ℕ) => q6)) (Tropic.fork q3 (nat_lit 4)
     (Tropic.fork q3 (nat_lit 3) (fun (h : ℕ) => q8) fun (h : ℕ) => q4) (Tropic.fork q3 (nat_lit 5) (fun (h : ℕ) => q9) fun (h : ℕ) => q10)) }
   have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q11 3 q8 13 rfl rfl) _ _ (Tropic.spot_intro q3 q11 1 q5 13 rfl rfl) _ _ (Tropic.spot_intro q3 q11 4 q4 13 rfl rfl) (Tropic.Op.subRow q3 q4 q5)
   have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q11 5 q9 13 rfl rfl) _ _ (Tropic.spot_intro q3 q11 4 q4 13 rfl rfl) _ _ (Tropic.spot_intro q3 q11 2 q6 13 rfl rfl) (Tropic.Op.subRow q3 q6 q4)
   have q14 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q12) _ (Tropic.Lin.rzNeg _ _ _ q13)
   have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q11 0 q7 13 rfl rfl) _ _ (Tropic.spot_intro q3 q11 1 q5 13 rfl rfl) _ _ (Tropic.spot_intro q3 q11 2 q6 13 rfl rfl) (Tropic.Op.subRow q3 q6 q5)
   have q16 := Tropic.Lin.ofZero _ _ false q7 _ (Tropic.Lin.rzPlus _ _ _ q15 _ q14)
   have q17 := @Iff.mp (q4 = max (R.val a) 0) (Tropic.Good q3 false false q8) (Tropic.Op.eqSub q3 q4 q5) (howe_zero (R.val a))
   have q18 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q3 q11 3 q8 13 rfl rfl) q17
   have q29 := @Iff.mp _ (@Not (@Tropic.Cmp q3 (v g) q10 (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ q6 (@howe (@R.val g 0) (R.val a))))) (@Iff.refl _) (@val_rowe g 0 a)
   have q32 := @Iff.mp _ (¬Tropic.Cmp q3 (v g) q10 q9) (@Iff.refl _) h
   have q33 := Tropic.checked q3 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))))) 13 rfl rfl
   have q39 := fun (q1 : ¬rowe 0 a = max a 0) => have q22 := (fun (q20 : Tropic.Good q3 false false q7) => q1 (@Iff.mpr _ _ (@RTrop.eq g _ _) (@Iff.mpr _ _ (@Tropic.Op.eqSub q3 q6 q5) q20)) :); have q25 := (fun (q24 : q6 = R.val
     (max a 0)) => q1 (@Iff.mpr _ _ (@RTrop.eq g _ _) q24) :); have q26 := (Tropic.Op.impApp _ _ (@R.gap g (rowe 0 a) (max a 0)) (Iff.mpr (@Iff.refl _) q25) :); have q28 := (fun (q23 : ¬Tropic.Cmp q3 (v g) q10 q7) => @Iff.mp _ (¬¬Grow
     (v g) 1 (q6 - R.val (max a 0))) (@Iff.refl _) q26 (@Iff.mpr _ _ (@Iff.refl _) q23) :); have q30 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q11 6 q10 13 rfl rfl) _ _ (Tropic.spot_intro q3 q11 0 q7 13 rfl rfl)
     (Classical.byContradiction q28) (Tropic.Step.cmp_z _ _ _ _ q29) (Tropic.Mag.rootMark q3 (v g)) :); have q35 := (fun (q19 : Tropic.Cmp q3 (Tropic.Step.two q3) q7 q9) => have q31 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q3 q11 0 q7 13 rfl rfl) _ _ (Tropic.spot_intro q3 q11 5 q9 13 rfl rfl) q19 q22 (Tropic.Mag.twoMark q3 (v g)) :); have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q11 5 q9 13 rfl rfl) _ _
     (Tropic.spot_intro q3 q11 6 q10 13 rfl rfl) q32 (Tropic.Step.cmp_link _ _ _ _ q19 q22) _ (Tropic.Mag.plus _ _ _ _ q30 _ q31) q33 :); (Tropic.Mag.finish _ _ q34 :) :); have q36 := (Tropic.Lin.ofSmall q3 q11 false q7 false q9
     (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.spot_intro q3 q11 5 q9 13 rfl rfl) q35 :); have q37 := (Tropic.Lin.plus q3 q11 false q7 (Tropic.Pack.spot (Nat.pow 13 3)) q18 (Tropic.Pack.spot (Nat.pow 13 5)) q36 :);
     (Tropic.Lin.finish q3 q11 false q7 false (Tropic.Pack.spot (Nat.pow 13 0)) (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0))
        (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 1)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 13 2))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Lin.plus _ _ _ _ _ q16 _ q37) 0 (@Tropic.checked q3 q11 _ 13 rfl rfl) q22 :)
   exact Classical.byContradiction q39)

end

def htail (σ a : ℝˢ) : ℝˢ := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => tail (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fixed ℝ)
  (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty σ) a) (fixed ℝ) (by
                                 (set_option backward.isDefEq.respectTransparency false in
                                  have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 σ q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ σ _ q2
                                    (@Transfer.Prog.models_empty q1) q3 :); have q9 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 a q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ a _ q4 q6 q5 :);
                                    have q8 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => tail ρ.1.2 ρ.2) _ (fixed ℝ) _ q7 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                    (@Transfer.tr_std q1 Type ℝ) q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q11 :)
                                  exact Transfer.doneClose _ _ q13))

section
variable (σ a τ b : ℝˢ)

theorem htail_bounds :
    0 ≤ htail σ a ∧ htail σ a ≤ |σ| + |a| := by
  (suffices q0 : ∀ (x3 : ℝ), ∀ (x4 : ℝ), @And (0 ≤ tail x3 x4) (@LE.le ℝ _ (tail x3 x4) (@HAdd.hAdd ℝ ℝ ℝ _ (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ x3) (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ x4))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed ℝ
      have q20 := fun (q8 : ShelfModel.Stage) => have q18 := (fun (q9 : ShelfModel.Sample → ℝ) (q10 : Rep q8 σ q9) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ σ _ q9 (@Transfer.Prog.models_empty q8) q10 :);
        have q16 := (fun (q11 : ShelfModel.Sample → ℝ) (q12 : Rep q8 a q11) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ q11 q13 q12 :); have q15 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ =>
        tail ρ.1.2 ρ.2) _ q4 _ q14 (@Transfer.tr_std q8 Type ℝ) :); (Transfer.doneBase q8 _ q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 Type ℝ) q16 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 Type ℝ) q18 :)
      have q27 := @internal_abs ℝ Real.linearOrder Real.instAddGroup σ
      have q35 := fun (q28 : ShelfModel.Stage) => have q33 := (fun (q29 : ShelfModel.Sample → ℝ) (q30 : Rep q28 σ q29) => have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ σ _ q29 (@Transfer.Prog.models_empty q28) q30 :);
        have q32 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q4 _ q31 (@Transfer.tr_std q28 Type ℝ) :); (Transfer.doneBase q28 _ q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28 Type ℝ) q33 :)
      have q38 := @internal_abs ℝ Real.linearOrder Real.instAddGroup a
      have q46 := fun (q39 : ShelfModel.Stage) => have q44 := (fun (q40 : ShelfModel.Sample → ℝ) (q41 : Rep q39 a q40) => have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ q40 (@Transfer.Prog.models_empty q39) q41 :);
        have q43 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q4 _ q42 (@Transfer.tr_std q39 Type ℝ) :); (Transfer.doneBase q39 _ q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q39 Type ℝ) q44 :)
      have q60 := fun (q1 : ShelfModel.Stage) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q58 := (fun (q2 : ShelfModel.Sample → ℝ)
        (q3 : Rep q1 σ q2) => have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ σ _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q35) _ q21 :);
        have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (|σ|) _ (fun i => |q2 i|) (@Transfer.Prog.models_empty q1) (Transfer.rep_rewrite _ _ _ q27 _ _ q36) :); have q56 := (fun (q5 : ShelfModel.Sample → ℝ) (q6 : Rep q1 a q5) =>
        have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ q5 q21 q6 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q20) _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _
        (htail σ a) _ (fun i => tail (q2 i) (q5 i)) q7 q23 :); have q25 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (htail σ a) _ (fun i => tail (q2 i)
        (q5 i)) (@Transfer.Prog.models_empty q1) q23 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q46) _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (|a|) _ (fun i => |q5 i|) q37 (Transfer.rep_rewrite _ _ _ q38 _ _ q48) :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instAddHy._proof_1 ℝ Real.instAdd (|σ|) (|a|)) _ q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (|σ| + |a|) _ (fun i => |q2 i| + |q5 i|) q26 q50 :); have q52 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q51 :); have q54 := (fun (q53 : ShelfModel.Sample) => q0 (q2 q53) (q5 q53) :); have q55 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q25 q52) q54 :); (Transfer.doneBase q1 _ q55 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q56 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q58 :)
      exact Transfer.doneClose _ _ q60); clear σ a htail_bounds; intro σ a); exact ⟨tail_nonneg ..,tail_le ..⟩

theorem htail_lip :
    |htail σ a - htail τ b| ≤ |σ-τ| + |a-b| := by (suffices q0 : ∀ (x5 : ℝ), ∀ (x6 : ℝ), ∀ (x7 : ℝ), ∀ (x8 : ℝ), @LE.le ℝ _ (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ (tail x5 x6 - tail x7 x8)) (@HAdd.hAdd ℝ ℝ ℝ _ (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ (x5 - x7)) (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ (x6 - x8))) from (by
                                                      set_option backward.isDefEq.respectTransparency false in
                                                      let q4 := fixed ℝ
                                                      let q11 := htail σ a - htail τ b
                                                      have q12 := @internal_abs ℝ Real.linearOrder Real.instAddGroup q11
                                                      have q20 := fun (q13 : ShelfModel.Stage) => have q18 := (fun (q14 : ShelfModel.Sample → ℝ) (q15 : Rep q13 q11 q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q11 _ q14
                                                        (@Transfer.Prog.models_empty q13) q15 :); have q17 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q4 _ q16 (@Transfer.tr_std q13 Type ℝ) :);
                                                        (Transfer.doneBase q13 _ q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13 Type ℝ) q18 :)
                                                      have q21 := @instSubHy._proof_1 ℝ Real.instSub (htail σ a) (htail τ b)
                                                      have q34 := fun (q22 : ShelfModel.Stage) => have q32 := (fun (q23 : ShelfModel.Sample → ℝ) (q24 : Rep q22 σ q23) => have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ σ _ q23
                                                        (@Transfer.Prog.models_empty q22) q24 :); have q30 := (fun (q25 : ShelfModel.Sample → ℝ) (q26 : Rep q22 a q25) => have q28 := (Transfer.Prog.models_push _ (fun ρ =>
                                                        ℝ) q4 _ a _ q25 q27 q26 :); have q29 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => tail ρ.1.2 ρ.2) _ q4 _ q28 (@Transfer.tr_std q22 Type ℝ) :); (Transfer.doneBase q22 _ q29 :) :);
                                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22 Type ℝ) q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22 Type ℝ) q32 :)
                                                      have q51 := fun (q39 : ShelfModel.Stage) => have q49 := (fun (q40 : ShelfModel.Sample → ℝ) (q41 : Rep q39 τ q40) => have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ τ _ q40
                                                        (@Transfer.Prog.models_empty q39) q41 :); have q47 := (fun (q42 : ShelfModel.Sample → ℝ) (q43 : Rep q39 b q42) => have q45 := (Transfer.Prog.models_push _ (fun ρ =>
                                                        ℝ) q4 _ b _ q42 q44 q43 :); have q46 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => tail ρ.1.2 ρ.2) _ q4 _ q45 (@Transfer.tr_std q39 Type ℝ) :); (Transfer.doneBase q39 _ q46 :) :);
                                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q39 Type ℝ) q47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q39 Type ℝ) q49 :)
                                                      let q59 := σ - τ
                                                      let q60 := a - b
                                                      have q61 := @instAddHy._proof_1 ℝ Real.instAdd (|q59|) (|q60|)
                                                      have q62 := @internal_abs ℝ Real.linearOrder Real.instAddGroup q59
                                                      have q70 := fun (q63 : ShelfModel.Stage) => have q68 := (fun (q64 : ShelfModel.Sample → ℝ) (q65 : Rep q63 q59 q64) => have q66 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q59 _ q64
                                                        (@Transfer.Prog.models_empty q63) q65 :); have q67 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q4 _ q66 (@Transfer.tr_std q63 Type ℝ) :);
                                                        (Transfer.doneBase q63 _ q67 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q63 Type ℝ) q68 :)
                                                      have q76 := @internal_abs ℝ Real.linearOrder Real.instAddGroup q60
                                                      have q84 := fun (q77 : ShelfModel.Stage) => have q82 := (fun (q78 : ShelfModel.Sample → ℝ) (q79 : Rep q77 q60 q78) => have q80 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q60 _ q78
                                                        (@Transfer.Prog.models_empty q77) q79 :); have q81 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q4 _ q80 (@Transfer.tr_std q77 Type ℝ) :);
                                                        (Transfer.doneBase q77 _ q81 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q77 Type ℝ) q82 :)
                                                      have q104 := fun (q1 : ShelfModel.Stage) => have q102 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 σ q2) => have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ σ _ q2
                                                        (@Transfer.Prog.models_empty q1) q3 :); have q100 := (fun (q5 : ShelfModel.Sample → ℝ) (q6 : Rep q1 a q5) => have q36 := (Transfer.Prog.models_push _ (fun ρ =>
                                                        ℝ) q4 _ a _ q5 q35 q6 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q34) _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (htail σ a) _
                                                        (fun i => tail (q2 i) (q5 i)) (@Transfer.Prog.models_empty q1) q37 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ q5 (@Transfer.Prog.models_empty q1) q6 :);
                                                        have q98 := (fun (q7 : ShelfModel.Sample → ℝ) (q8 : Rep q1 τ q7) => have q52 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ τ _ q7 (@Transfer.Prog.models_empty q1) q8 :);
                                                        have q71 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ τ _ q7 q35 q8 :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℝ Real.instSub σ τ) _ q71 :);
                                                        have q73 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q59 _ (fun i => q2 i - q7 i) (@Transfer.Prog.models_empty q1) q72 :); have q74 := (Transfer.Prog.rep_read _ _ _ _ _
                                                        (Transfer.doneClose _ _ q70) _ q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (|q59|) _ (fun i => |q2 i - q7 i|) (@Transfer.Prog.models_empty q1)
                                                        (Transfer.rep_rewrite _ _ _ q62 _ _ q74) :); have q96 := (fun (q9 : ShelfModel.Sample → ℝ) (q10 : Rep q1 b q9) => have q53 := (Transfer.Prog.models_push _ (fun ρ =>
                                                        ℝ) q4 _ b _ q9 q52 q10 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q51) _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (htail τ b) _
                                                        (fun i => tail (q7 i) (q9 i)) q38 q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q11 _ (fun i => tail (q2 i) (q5 i) - tail (q7 i) (q9 i))
                                                        (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q21 _ q55) :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q20) _ q56 :);
                                                        have q58 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (|q11|) _ (fun i => |tail (q2 i) (q5 i) - tail (q7 i) (q9 i)|) (@Transfer.Prog.models_empty q1)
                                                        (Transfer.rep_rewrite _ _ _ q12 _ _ q57) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ b _ q9 q85 q10 :); have q87 := (Transfer.Prog.rep_read _ _ _ _ _
                                                        (@instSubHy._proof_1 ℝ Real.instSub a b) _ q86 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q60 _ (fun i => q5 i - q9 i) (@Transfer.Prog.models_empty q1) q87 :);
                                                        have q89 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q84) _ q88 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (|q60|) _ (fun i => |q5 i - q9 i|) q75
                                                        (Transfer.rep_rewrite _ _ _ q76 _ _ q89) :); have q91 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (|q59| + |q60|) _ (fun i => |q2 i - q7 i| + |q5 i - q9 i|) q58
                                                        (Transfer.Prog.rep_read _ _ _ _ _ q61 _ q90) :); have q92 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q91 :); have q94 := (fun (q93 : ShelfModel.Sample) => q0 (q2 q93)
                                                        (q5 q93) (q7 q93) (q9 q93) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q92 q94) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q96 :) :);
                                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q98 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q100 :) :);
                                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q102 :)
                                                      exact Transfer.doneClose _ _ q104); clear σ a τ b htail_lip; intro σ a τ b); exact tail_lip ..

theorem htail_scale {t : ℝˢ} (p : 0 ≤ t) :
    htail (t*σ) (t*a) = t * htail σ a := by
  (suffices q0 : ∀ {t : ℝ}, 0 ≤ t → ∀ (σ a : ℝ), tail (t * σ) (t * a) = t * tail σ a from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed ℝ
      have q26 := fun (q14 : ShelfModel.Stage) => have q24 := (fun (q15 : ShelfModel.Sample → ℝ) (q16 : Rep q14 (t * σ) q15) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (t * σ) _ q15
        (@Transfer.Prog.models_empty q14) q16 :); have q22 := (fun (q17 : ShelfModel.Sample → ℝ) (q18 : Rep q14 (t * a) q17) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (t * a) _ q17 q19 q18 :);
        have q21 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => tail ρ.1.2 ρ.2) _ q4 _ q20 (@Transfer.tr_std q14 Type ℝ) :); (Transfer.doneBase q14 _ q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 Type ℝ) q22 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 Type ℝ) q24 :)
      have q47 := fun (q35 : ShelfModel.Stage) => have q45 := (fun (q36 : ShelfModel.Sample → ℝ) (q37 : Rep q35 σ q36) => have q40 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ σ _ q36 (@Transfer.Prog.models_empty q35) q37 :);
        have q43 := (fun (q38 : ShelfModel.Sample → ℝ) (q39 : Rep q35 a q38) => have q41 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ q38 q40 q39 :); have q42 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ =>
        tail ρ.1.2 ρ.2) _ q4 _ q41 (@Transfer.tr_std q35 Type ℝ) :); (Transfer.doneBase q35 _ q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q35 Type ℝ) q43 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q35 Type ℝ) q45 :)
      have q64 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q62 := (fun (q2 : ShelfModel.Sample → ℝ)
        (q3 : Rep q1 t q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ t _ q2 q5 q3 :); have q7 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q6 :); have q61 := (fun (q8 : Reidx q1)
        (q9 : ∀ (i : ShelfModel.Sample), 0 ≤ q2 (q8.run i)) => have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ t _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :); have q59 := (fun
        (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q8.stage σ q10) => have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ σ _ q10 q27 q11 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℝ Real.instMul t σ) _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (t * σ) _ (fun i => q2 (q8.run i) * q10 i) (@Transfer.Prog.models_empty q8.stage) q29 :);
        have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ σ _ q10 (@Transfer.Prog.models_empty q8.stage) q11 :); have q57 := (fun (q12 : ShelfModel.Sample → ℝ) (q13 : Rep q8.stage a q12) => have q31 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q4 _ a _ q12 q27 q13 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul t a) _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (t * a) _ (fun i => q2
        (q8.run i) * q12 i) q30 q32 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q26) _ q33 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ q12 q48 q13 :);
        have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q47) _ q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (htail σ a) _ (fun i => tail (q10 i) (q12 i)) q27 q50 :);
        have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul t (htail σ a)) _ q51 :); have q53 := (Transfer.tr_eq _ _ (htail (t * σ) (t * a)) _ _ _ q34 q52 :); have q55 := (fun (q54 : ShelfModel.Sample) => q0
        (q9 q54) (q10 q54) (q12 q54) :); (Transfer.doneBase q8.stage _ (Transfer.finish _ _ q53 q55) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8.stage Type ℝ) q57 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q8.stage Type ℝ) q59 :) :); (Transfer.dischargeProof _ _ _ p _ q7 q61 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q62 :)
      exact Transfer.doneClose _ _ q64); clear σ a htail_scale t p; intro t p σ a); exact tail_scale _ _ p

theorem htail_zero : htail 0 a = max a 0 := by (suffices q0 : ∀ (a : ℝ), tail 0 a = max a 0 from (by
                                                   set_option backward.isDefEq.respectTransparency false in
                                                   have q16 := fun (q4 : ShelfModel.Stage) => have q14 := (fun (q5 : ShelfModel.Sample → ℝ) (q6 : @Rep q4 (fixed ℝ) (fun i => ℝ) 0 q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                                     (fixed ℝ) _ 0 _ q5 (@Transfer.Prog.models_empty q4) q6 :); have q12 := (fun (q7 : ShelfModel.Sample → ℝ) (q8 : Rep q4 a q7) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                                     (fixed ℝ) _ a _ q7 q9 q8 :); have q11 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => tail ρ.1.2 ρ.2) _ (fixed ℝ) _ q10 (@Transfer.tr_std q4 Type ℝ) :); (Transfer.doneBase q4 _ q11 :) :);
                                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 Type ℝ) q12 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 Type ℝ) q14 :)
                                                   have q25 := fun (q1 : ShelfModel.Stage) => have q23 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 a q2) => have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q16) _
                                                     (@Transfer.Prog.models_push q1 _ _ _ _ a _ q2 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ _)) q3) :);
                                                     have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ a _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _
                                                     (fun i => 0) q18 (@Transfer.tr_std q1 ℝ 0) :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMaxHy._proof_1 ℝ Real.instMax a 0) _ q19 :); have q22 := (Transfer.finish _ _
                                                     (Transfer.tr_eq _ _ (htail 0 a) _ _ _ q17 q20) (fun (q21 : ShelfModel.Sample) => q0 (q2 q21)) :); (Transfer.doneBase q1 _ q22 :) :);
                                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q23 :)
                                                   exact Transfer.doneClose _ _ q25); clear a htail_zero; intro a); exact tail_zero _

end

def rtail (σ a : g.R) : g.R := g.res (htail σ.val a.val)



section
variable (σ a τ b : g.R)

theorem val_rtail :
    g.Tiny ((rtail σ a).val - htail σ.val a.val) := by unfold rtail; (set_option backward.isDefEq.respectTransparency false in
                                                                      let q2 := htail (R.val σ) (R.val a)
                                                                      let q3 := R.val (res g q2) - q2
                                                                      have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                      let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                      let q7 := Tropic.Step.one q6
                                                                      let q9 := q2 - R.val (res g q2)
                                                                      let q11 := Tropic.Step.two q6
                                                                      let q12 := Tropic.Op.neg q6 (R.val σ)
                                                                      let q13 := Tropic.Op.sub q6 |R.val σ| q12
                                                                      let q14 := Tropic.Op.sub q6 |R.val a| (R.val a)
                                                                      let q15 := Tropic.Op.sub q6 |R.val σ| (R.val σ)
                                                                      let q16 := Tropic.Op.neg q6 (R.val a)
                                                                      let q17 : (Tropic.Basis q6) := { base := 23, env := Tropic.fork q6 8 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q12) fun h => R.val σ)
                                                                                                         (Tropic.fork q6 2 (fun h => Tropic.Step.zero q6) fun h => q13)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => |R.val σ|) fun h => q14)
                                                                                                         (Tropic.fork q6 6 (fun h => R.val a) (Tropic.fork q6 7 (fun h => |R.val a|) fun h => |R.val σ| + |R.val a|)))) (Tropic.fork q6 12
                                                                        (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => Tropic.Op.sub q6 q2 (|R.val σ| + |R.val a|)) fun h => q2) (Tropic.fork q6 11 (fun h => q9) fun h => q7))
                                                                        (Tropic.fork q6 14 (Tropic.fork q6 13 (fun h => q3) fun h => R.val (res g q2)) (Tropic.fork q6 15 (fun h => q15) (Tropic.fork q6 16 (fun h => q16) fun h =>
                                                                        Tropic.Op.sub q6 |R.val a| q16)))) }
                                                                      have q18 := Tropic.spot_intro q6 q17 14 (R.val (res g q2)) 23 rfl rfl
                                                                      have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q17 13 q3 23 rfl rfl) _ _ (Tropic.spot_intro q6 q17 10 q2 23 rfl rfl) _ _ q18 (Tropic.Op.subRow q6 (R.val
                                                                        (res g q2)) q2)
                                                                      have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q17 11 q9 23 rfl rfl) _ _ q18 _ _ (Tropic.spot_intro q6 q17 10 q2 23 rfl rfl) (Tropic.Op.subRow q6 q2 (R.val
                                                                        (res g q2)))
                                                                      have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q19) _ (Tropic.Lin.rzNeg _ _ _ q20)
                                                                      have q28 := fun (q26 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q26)
                                                                      have q38 := Tropic.spot_intro q6 q17 4 (|R.val σ|) 23 rfl rfl
                                                                      have q39 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q17 3 q13 23 rfl rfl) _ _ (Tropic.spot_intro q6 q17 0 q12 23 rfl rfl) _ _ q38 (Tropic.Op.subRow q6
                                                                        (|R.val σ|) q12)
                                                                      have q40 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 q12 _ (@Tropic.spot_intro q6 q17 0 q12 23 rfl rfl) _ _
                                                                        (@Tropic.spot_intro q6 q17 1 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 2 _ 23 rfl rfl) (@Tropic.Op.negRow q6 _))) _ q39
                                                                      have q41 := Tropic.spot_intro q6 q17 7 (|R.val a|) 23 rfl rfl
                                                                      have q42 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q17 5 q14 23 rfl rfl) _ _ (Tropic.spot_intro q6 q17 6 (R.val a) 23 rfl rfl) _ _ q41 (Tropic.Op.subRow q6
                                                                        (|R.val a|) (R.val a))
                                                                      have q43 := Tropic.Lin.rzPlus _ _ _ q42 _ (@Tropic.Lin.rzPlus q6 q17 _ (@Tropic.Lin.radd q6 q17 _ _ q38 _ _ q41 _ _ (@Tropic.spot_intro q6 q17 8 _ 23 rfl rfl) rfl) _
                                                                        (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 9 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 8 _ 23 rfl rfl) q2 _ (Tropic.spot_intro q6 q17 10 q2 23 rfl rfl)
                                                                        (@Tropic.Op.subRow q6 q2 _)))
                                                                      have q44 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzPlus _ _ _ q40 _ q43)
                                                                      have q45 := Tropic.spot_intro q6 q17 2 (Tropic.Step.zero q6) 23 rfl rfl
                                                                      have q46 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) (Tropic.Step.zero q6))
                                                                      have q60 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q17 0 q12 23 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 (R.val σ) 23 rfl rfl) _ _ q45 (Tropic.Op.negRow q6
                                                                        (R.val σ))
                                                                      have q61 := Tropic.Lin.rzPlus _ _ _ q60 _ (@Tropic.Lin.rzPlus q6 q17 _ (@Tropic.Lin.radd q6 q17 q15 _ (@Tropic.spot_intro q6 q17 15 q15 23 rfl rfl) _ _
                                                                        (Tropic.spot_intro q6 q17 1 (R.val σ) 23 rfl rfl) _ _ q38 (@Tropic.Op.subRow q6 _ _)) _ (@Tropic.Lin.rzNeg q6 q17 _ q39))
                                                                      have q62 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q6))
                                                                      have q63 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q61) (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q45 q62)
                                                                      have q88 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q17 15 q15 23 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 (R.val σ) 23 rfl rfl) _ _ q38 (Tropic.Op.subRow q6
                                                                        (|R.val σ|) (R.val σ))
                                                                      have q89 := Tropic.Lin.rzPlus _ _ _ q88 _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 q16 _ (@Tropic.spot_intro q6 q17 16 q16 23 rfl rfl) _ _
                                                                        (Tropic.spot_intro q6 q17 6 (R.val a) 23 rfl rfl) _ _ q45 (@Tropic.Op.negRow q6 _)))
                                                                      have q90 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 17 _ 23 rfl rfl) q16 _ (@Tropic.spot_intro q6 q17 16 q16 23 rfl rfl) _ _ q41
                                                                        (@Tropic.Op.subRow q6 _ q16)) _ (@Tropic.Lin.rzPlus q6 q17 _ (@Tropic.Lin.radd q6 q17 _ _ q38 _ _ q41 _ _ (@Tropic.spot_intro q6 q17 8 _ 23 rfl rfl) rfl) _
                                                                        (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 9 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 8 _ 23 rfl rfl) q2 _ (Tropic.spot_intro q6 q17 10 q2 23 rfl rfl)
                                                                        (@Tropic.Op.subRow q6 q2 _)))
                                                                      have q91 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzPlus _ _ _ q89 _ q90)
                                                                      have q102 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzPlus q6 q17 _ (@Tropic.Lin.rzNeg q6 q17 _ q60) _ (@Tropic.Lin.rzPlus q6 q17 _
                                                                        (@Tropic.Lin.rzNeg q6 q17 _ q88) _ q39))
                                                                      have q103 := Tropic.Lin.plus _ _ _ _ _ q102 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q45 q46)
                                                                      have q128 := Tropic.spot_intro q6 q17 9 (Tropic.Op.sub q6 q2 (|R.val σ| + |R.val a|)) 23 rfl rfl
                                                                      have q129 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q2 (|R.val σ| + |R.val a|))) (Tropic.Op.leSub q6 q2 (|R.val σ| + |R.val a|)) (@And.right _ _
                                                                        (@htail_bounds _ _))
                                                                      have q151 := Tropic.checked q6 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))))
                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                        (Nat.pow 23 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))))) 23 rfl rfl
                                                                      have q153 := fun (q1 : ¬Tiny g q3) => have q25 := (fun (q24 : ¬Tropic.Cmp q6 (v g) q7 q3) => q1 (@Iff.mpr _ _ (@Iff.refl _) q24) :);
                                                                        have q29 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q25) q28 :); have q31 := (fun (q10 : ¬Tropic.Cmp q6 q11 q3 q9) =>
                                                                        have q22 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q17 11 q9 23 rfl rfl) q10 :); have q23 := (Tropic.Lin.plus _ _ _ _ _
                                                                        (Tropic.Lin.ofZero _ _ false q3 _ q21) (Tropic.Pack.spot (Nat.pow 23 11)) q22 :); (Tropic.Lin.finish q6 q17 false q3 true (Tropic.Pack.spot (Nat.pow 23 13))
                                                                        (@Tropic.spot_intro q6 _ 13 q3 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13))
                                                                        (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                        (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))))) (Tropic.Pack.spot (Nat.pow 23 11))) q23 0
                                                                        (@Tropic.checked q6 q17 _ 23 rfl rfl) q29 :) :); have q32 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) q29 :); have q34 := (fun (q8 : ¬Tropic.Cmp q6
                                                                        (v g) q7 q9) => have q33 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 11 q9 23 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 12 q7 23 rfl rfl) q8 q32 _
                                                                        (@Tropic.Mag.plus q6 q17 _ _ (@Tropic.Mag.weak q6 q17 _ _ q7 _ (@Tropic.spot_intro q6 q17 12 q7 23 rfl rfl) q3 _ (Tropic.spot_intro q6 q17 13 q3 23 rfl rfl)
                                                                        (Classical.byContradiction q25) q28 (@Tropic.Mag.rootMark q6 _)) _ (@Tropic.Mag.weak q6 q17 _ q11 q3 _ (Tropic.spot_intro q6 q17 13 q3 23 rfl rfl) q9 _
                                                                        (Tropic.spot_intro q6 q17 11 q9 23 rfl rfl) (Classical.byContradiction q31) q29 (@Tropic.Mag.twoMark q6 _))) (@Tropic.checked q6 q17 _ 23 rfl rfl) :);
                                                                        (Tropic.Mag.finish _ _ q33 :) :); have q36 := (fun (q4 : Tropic.Cmp q6 (v g) q2 q7) => @Iff.mp _ (¬Tropic.Cmp q6 (v g) q7 q9) (@Iff.refl _) (@Tropic.Op.impApp _ _
                                                                        (@res_approx g q2) q4) (Classical.byContradiction q34) :); have q52 := (fun (q47 : Tropic.Promo q6 false q2 (R.val σ)) => have q48 := (Tropic.Step.cmp_link _ q11 _ _
                                                                        (Tropic.Step.promo_cmp _ _ _ _ q47) (Tropic.Step.cmp_z _ _ _ _ q36) :); have q49 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 1 (R.val σ) 23 rfl rfl) _ _
                                                                        (Tropic.spot_intro q6 q17 12 q7 23 rfl rfl) (@R.mod g σ) q48 (Tropic.Mag.rootMark q6 (v g)) :); have q50 := (Tropic.Mag.weak _ _ _ q11 _ _
                                                                        (Tropic.spot_intro q6 q17 10 q2 23 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 (R.val σ) 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q47) (Tropic.Step.cmp_z _ _ _ _ q36)
                                                                        (Tropic.Mag.twoMark q6 (v g)) :); have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 12 q7 23 rfl rfl) _ _
                                                                        (Tropic.spot_intro q6 q17 10 q2 23 rfl rfl) q36 q28 _ (Tropic.Mag.plus _ _ _ _ q49 _ q50) (@Tropic.checked q6 q17 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q51 :) :);
                                                                        have q53 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q17 1 (R.val σ) 23 rfl rfl) q52 :); have q54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                        (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q45 q46) (Tropic.Pack.spot (Nat.pow 23 1)) q53 :); have q58 := (fun (q56 : Tropic.Cmp q6 q11 q2
                                                                        (R.val σ)) => have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 12 q7 23 rfl rfl) _ _ (Tropic.spot_intro q6 q17 10 q2 23 rfl rfl) q36 q28 _
                                                                        (@Tropic.Mag.plus q6 q17 _ _ (@Tropic.Mag.weak q6 q17 _ _ _ _ (Tropic.spot_intro q6 q17 1 (R.val σ) 23 rfl rfl) q7 _ (Tropic.spot_intro q6 q17 12 q7 23 rfl rfl)
                                                                        (@R.mod g σ) (@Tropic.Step.cmp_link q6 q11 q2 _ q56 (Tropic.Step.cmp_z _ _ _ _ q36)) (Tropic.Mag.rootMark q6 (v g))) _ (@Tropic.Mag.weak q6 q17 _ q11 q2 _
                                                                        (Tropic.spot_intro q6 q17 10 q2 23 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 (R.val σ) 23 rfl rfl) q56 (Tropic.Step.cmp_z _ _ _ _ q36) (Tropic.Mag.twoMark q6 (v g))))
                                                                        (@Tropic.checked q6 q17 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q57 :) :); have q81 := (fun (q55 : Tropic.Cmp q6 q11 q2 q13) => have q68 := (fun
                                                                        (q66 : ¬Tropic.Good q6 false false q15) => Tropic.Step.cmp_link _ _ _ _ q55 (Tropic.Step.cmp_z _ _ _ _ q36) (Tropic.Op.maxComp q6 (R.val σ) q12 q66) :);
                                                                        have q69 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q68) :); have q70 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _
                                                                        (Tropic.spot_intro q6 q17 15 q15 23 rfl rfl) q69 :); have q75 := (fun (q72 : Tropic.Good q6 true true q13) => have q73 := (Tropic.Step.sign_zero _ q13
                                                                        (Tropic.Op.maxY q6 (R.val σ) q12) q72 :); (Tropic.Step.cmp_link _ _ _ _ q55 (Tropic.Step.cmp_z _ _ _ _ q36) q73 :) :); have q77 := (fun (q59 : ¬Tropic.Promo q6 true q13
                                                                        (R.val σ)) => have q64 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q17 1 (R.val σ) 23 rfl rfl) q59 :); have q65 := (Tropic.Lin.times _ _ _ _
                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) q64 2 :); have q71 := (Tropic.Lin.plus _ _ _ _ _ q65 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15))) q70 :);
                                                                        (Tropic.Lin.finish q6 q17 true q13 true (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.spot_intro q6 q17 3 q13 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                        (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 15)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap
                                                                        (Tropic.Pack.spot (Nat.pow 23 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 0)))
                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))))) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                                        (Nat.pow 23 1))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15))))) (Tropic.Lin.plus _ _ _ _ _ q63 _ q71) 0 (@Tropic.checked q6 q17 _ 23 rfl rfl) q75 :) :);
                                                                        have q78 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q77) :); have q79 := (Tropic.Step.cmp_link _ _ _ _ q55 (Tropic.Step.cmp_z _ _ _ _ q36) :);
                                                                        have q80 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 1 (R.val σ) 23 rfl rfl) _ _ (Tropic.spot_intro q6 q17 10 q2 23 rfl rfl) q58
                                                                        (Tropic.Step.cmp_link _ q11 _ _ q78 q79) _ (@Tropic.Mag.plus q6 q17 q11 _ (@Tropic.Mag.weak q6 q17 q11 q11 q2 _ (Tropic.spot_intro q6 q17 10 q2 23 rfl rfl) q13 _
                                                                        (Tropic.spot_intro q6 q17 3 q13 23 rfl rfl) q55 (Tropic.Step.cmp_z _ _ _ _ q36) (@Tropic.Mag.rootMark q6 q11)) _ (@Tropic.Mag.weak q6 q17 q11 q11 q13 _
                                                                        (Tropic.spot_intro q6 q17 3 q13 23 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 (R.val σ) 23 rfl rfl) q78 q79 (@Tropic.Mag.rootMark q6 q11)))
                                                                        (@Tropic.checked q6 q17 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q80 :) :); have q82 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                        (Tropic.spot_intro q6 q17 3 q13 23 rfl rfl) q81 :); have q97 := (fun (q92 : Tropic.Promo q6 true q2 (R.val σ)) => have q93 := (Tropic.Step.cmp_link _ q11 _ _
                                                                        (Tropic.Step.promo_cmp _ _ _ _ q92) (Tropic.Step.cmp_z _ _ _ _ q36) :); have q94 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 1 (R.val σ) 23 rfl rfl) _ _
                                                                        (Tropic.spot_intro q6 q17 12 q7 23 rfl rfl) (@R.mod g σ) q93 (Tropic.Mag.rootMark q6 (v g)) :); have q95 := (Tropic.Mag.weak _ _ _ q11 _ _
                                                                        (Tropic.spot_intro q6 q17 10 q2 23 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 (R.val σ) 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q92) (Tropic.Step.cmp_z _ _ _ _ q36)
                                                                        (Tropic.Mag.twoMark q6 (v g)) :); have q96 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 12 q7 23 rfl rfl) _ _
                                                                        (Tropic.spot_intro q6 q17 10 q2 23 rfl rfl) q36 q28 _ (Tropic.Mag.plus _ _ _ _ q94 _ q95) (@Tropic.checked q6 q17 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q96 :) :);
                                                                        have q98 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q17 1 (R.val σ) 23 rfl rfl) q97 :); have q99 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                        (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q45 q46) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) q98 :); have q118 := (fun
                                                                        (q100 : Tropic.Cmp q6 q11 q2 q15) => have q106 := (Tropic.Step.cmp_link _ _ _ _ q100 (Tropic.Step.cmp_z _ _ _ _ q36) :); have q107 := (Tropic.Step.of_zero _ q13 true
                                                                        (Tropic.Op.maxComp q6 (R.val σ) q12 q106) :); have q108 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q6 q17 3 q13 23 rfl rfl) q107 :); have q113 := (fun
                                                                        (q110 : Tropic.Good q6 true true q15) => have q111 := (Tropic.Step.sign_zero _ q15 (Tropic.Op.maxX q6 (R.val σ) q12) q110 :); (Tropic.Step.cmp_link _ _ _ _ q100
                                                                        (Tropic.Step.cmp_z _ _ _ _ q36) q111 :) :); have q115 := (fun (q101 : ¬Tropic.Promo q6 false q15 (R.val σ)) => have q104 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                        (Tropic.spot_intro q6 q17 1 (R.val σ) 23 rfl rfl) q101 :); have q105 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 1)) q104 2 :);
                                                                        have q109 := (Tropic.Lin.plus _ _ _ _ _ q105 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) q108 :); (Tropic.Lin.finish q6 q17 true q15 true (Tropic.Pack.spot
                                                                        (Nat.pow 23 15)) (Tropic.spot_intro q6 q17 15 q15 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus
                                                                        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 15)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                        (Nat.pow 23 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                        (Nat.pow 23 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 2) (Tropic.Pack.swap
                                                                        (Tropic.Pack.spot (Nat.pow 23 3))))) (Tropic.Lin.plus _ _ _ _ _ q103 _ q109) 0 (@Tropic.checked q6 q17 _ 23 rfl rfl) q113 :) :);
                                                                        have q116 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q115) :); have q117 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 1
                                                                        (R.val σ) 23 rfl rfl) _ _ (Tropic.spot_intro q6 q17 10 q2 23 rfl rfl) q58 (Tropic.Step.cmp_link _ q11 _ _ q116 q106) _ (@Tropic.Mag.plus q6 q17 q11 _
                                                                        (@Tropic.Mag.weak q6 q17 q11 q11 q2 _ (Tropic.spot_intro q6 q17 10 q2 23 rfl rfl) q15 _ (Tropic.spot_intro q6 q17 15 q15 23 rfl rfl) q100
                                                                        (Tropic.Step.cmp_z _ _ _ _ q36) (@Tropic.Mag.rootMark q6 q11)) _ (@Tropic.Mag.weak q6 q17 q11 q11 q15 _ (Tropic.spot_intro q6 q17 15 q15 23 rfl rfl) _ _
                                                                        (Tropic.spot_intro q6 q17 1 (R.val σ) 23 rfl rfl) q116 q106 (@Tropic.Mag.rootMark q6 q11))) (@Tropic.checked q6 q17 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q117 :) :);
                                                                        have q119 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q17 15 q15 23 rfl rfl) q118 :); have q125 := (fun (q120 : Tropic.Promo q6 false q2
                                                                        (R.val a)) => have q121 := (Tropic.Step.cmp_link _ q11 _ _ (Tropic.Step.promo_cmp _ _ _ _ q120) (Tropic.Step.cmp_z _ _ _ _ q36) :);
                                                                        have q122 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 6 (R.val a) 23 rfl rfl) _ _ (Tropic.spot_intro q6 q17 12 q7 23 rfl rfl) (@R.mod g a) q121
                                                                        (Tropic.Mag.rootMark q6 (v g)) :); have q123 := (Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q6 q17 10 q2 23 rfl rfl) _ _ (Tropic.spot_intro q6 q17 6
                                                                        (R.val a) 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q120) (Tropic.Step.cmp_z _ _ _ _ q36) (Tropic.Mag.twoMark q6 (v g)) :);
                                                                        have q124 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 12 q7 23 rfl rfl) _ _ (Tropic.spot_intro q6 q17 10 q2 23 rfl rfl) q36 q28 _
                                                                        (Tropic.Mag.plus _ _ _ _ q122 _ q123) (@Tropic.checked q6 q17 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q124 :) :); have q126 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                        (Tropic.spot_intro q6 q17 6 (R.val a) 23 rfl rfl) q125 :); have q127 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15))) q119
                                                                        (Tropic.Pack.spot (Nat.pow 23 6)) q126 :); have q135 := (fun (q133 : Tropic.Good q6 true true q2) => have q134 := (Tropic.Step.sign_zero q6 q2 (@And.left _ _
                                                                        (@htail_bounds _ _)) q133 :); (Tropic.Step.cmp_z _ _ _ _ q36 q134 :) :); have q137 := (fun (q87 : ¬Tropic.Cmp q6 q11 q2 (Tropic.Op.sub q6 |R.val a| q16)) =>
                                                                        have q130 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q6 q17 17 _ 23 rfl rfl) q87 :); have q131 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                        (Tropic.Pack.spot (Nat.pow 23 17))) q130 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q128 q129) :);
                                                                        have q132 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q91 _ q99) _ (Tropic.Lin.plus _ _ _ _ _ q127 _ q131) :); (Tropic.Lin.finish q6 q17 true q2 true
                                                                        (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.spot_intro q6 q17 10 q2 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 15)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))) (Tropic.Pack.swap
                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))))
                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 17)) (Tropic.Pack.spot (Nat.pow 23 16))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                        (Nat.pow 23 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap
                                                                        (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap
                                                                        (Tropic.Pack.spot (Nat.pow 23 10))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))))
                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15))) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                        (Tropic.Pack.spot (Nat.pow 23 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))))) q132 0 (@Tropic.checked q6 q17 _ 23 rfl rfl) q135 :) :); have q139 := (fun
                                                                        (q86 : ¬Tropic.Good q6 false false q14) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q137) (Tropic.Step.cmp_z _ _ _ _ q36) (Tropic.Op.maxComp q6
                                                                        (R.val a) q16 q86) :); have q141 := (fun (q85 : Tropic.Cmp q6 q11 q2 q14) => Tropic.Step.cmp_link _ _ _ _ q85 (Tropic.Step.cmp_z _ _ _ _ q36)
                                                                        (Classical.byContradiction q139) :); have q142 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q17 5 q14 23 rfl rfl) q141 :);
                                                                        have q143 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) q142 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))
                                                                        (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q128 q129) :); have q146 := (fun (q37 : ¬Tropic.Promo q6 true q2 (R.val a)) => have q83 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                        (Tropic.spot_intro q6 q17 6 (R.val a) 23 rfl rfl) q37 :); have q84 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) q82
                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) q83 :); have q144 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q44 _ q54) _
                                                                        (Tropic.Lin.plus _ _ _ _ _ q84 _ q143) :); (Tropic.Lin.finish q6 q17 true q2 true (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.spot_intro q6 q17 10 q2 23 rfl rfl)
                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0))
                                                                        (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3))
                                                                        (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                        (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                        (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                        (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                        (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))
                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                        (Nat.pow 23 9)))))) q144 0 (@Tropic.checked q6 q17 _ 23 rfl rfl) q135 :) :); have q147 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q146) :);
                                                                        have q148 := (Tropic.Step.cmp_link _ q11 _ _ q147 (Tropic.Step.cmp_z _ _ _ _ q36) :); have q149 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 6
                                                                        (R.val a) 23 rfl rfl) _ _ (Tropic.spot_intro q6 q17 12 q7 23 rfl rfl) (@R.mod g a) q148 (Tropic.Mag.rootMark q6 (v g)) :); have q150 := (Tropic.Mag.weak _ _ _ q11 _ _
                                                                        (Tropic.spot_intro q6 q17 10 q2 23 rfl rfl) _ _ (Tropic.spot_intro q6 q17 6 (R.val a) 23 rfl rfl) q147 (Tropic.Step.cmp_z _ _ _ _ q36) (Tropic.Mag.twoMark q6 (v g)) :);
                                                                        have q152 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 12 q7 23 rfl rfl) _ _ (Tropic.spot_intro q6 q17 10 q2 23 rfl rfl) q36 q28 _
                                                                        (Tropic.Mag.plus _ _ _ _ q149 _ q150) q151 :); (Tropic.Mag.finish _ _ q152 :)
                                                                      exact Classical.byContradiction q153)

theorem res_tail {σ a : ℝˢ} (s : g.Mod σ) (m : g.Mod a) :
    g.res (htail σ a) = rtail (g.res σ) (g.res a) := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := htail σ a
   let q3 := rtail (res g σ) (res g a)
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Tropic.Step.two q6
   let q8 := R.val q3
   let q10 := Tropic.Step.one q6
   let q12 := R.val (res g q2)
   let q13 := q2 - q12
   let q15 := Tropic.Op.sub q6 q12 q8
   have q16 := Tropic.Op.subRow q6 q2 (htail (R.val (res g σ)) (R.val (res g a)))
   let q17 := q2 - htail (R.val (res g σ)) (R.val (res g a))
   let q18 := |q17|
   let q19 := Tropic.Op.sub q6 q18 (Tropic.Op.neg q6 q17)
   let q20 := Tropic.Op.sub q6 q18 q17
   let q21 := q8 - htail (R.val (res g σ)) (R.val (res g a))
   let q22 := σ - R.val (res g σ)
   let q23 := Tropic.Op.sub q6 |q22| q22
   let q24 := a - R.val (res g a)
   let q25 := Tropic.Op.neg q6 q24
   let q26 := Tropic.Op.sub q6 |q24| q25
   let q27 := Tropic.Op.sub q6 |q24| q24
   let q28 : (Tropic.Basis q6) := { base := 53, env := Tropic.fork q6 12 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => q2) fun h => q15)) (Tropic.fork q6 3 (fun h => q19) (Tropic.fork q6 4
                                      (fun h => q13) fun h => q10))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q12) (Tropic.fork q6 7 (fun h => q17) fun h => htail (R.val (res g σ)) (R.val (res g a)))) (Tropic.fork q6 10
                                      (Tropic.fork q6 9 (fun h => Tropic.Op.neg q6 q17) fun h => Tropic.Step.zero q6) (Tropic.fork q6 11 (fun h => q20) fun h => q18)))) (Tropic.fork q6 18 (Tropic.fork q6 15 (Tropic.fork q6 13 (fun h => q21)
     (Tropic.fork q6 14 (fun h => q22) fun h => Tropic.Op.neg q6 q22)) (Tropic.fork q6 16 (fun h => q23) (Tropic.fork q6 17 (fun h => |q22|) fun h => Tropic.Op.sub q6 |q22| (Tropic.Op.neg q6 q22)))) (Tropic.fork q6 21 (Tropic.fork q6 19
     (fun h => q24) (Tropic.fork q6 20 (fun h => q25) fun h => q26)) (Tropic.fork q6 23 (Tropic.fork q6 22 (fun h => |q24|) fun h => |q22| + |q24|) (Tropic.fork q6 24 (fun h => Tropic.Op.sub q6 q18 (|q22| + |q24|)) fun h => q27)))) }
   have q29 := Tropic.spot_intro q6 q28 8 (htail (R.val (res g σ)) (R.val (res g a))) 53 rfl rfl
   have q30 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q28 7 q17 53 rfl rfl) _ _ q29 _ _ (Tropic.spot_intro q6 q28 1 q2 53 rfl rfl) q16
   have q31 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q30) 2
   have q32 := Tropic.Lin.rzPlus _ _ _ q31 _ (@Tropic.Lin.radd q6 q28 _ _ (@Tropic.spot_intro q6 q28 9 _ 53 rfl rfl) q17 _ (Tropic.spot_intro q6 q28 7 q17 53 rfl rfl) _ _ (@Tropic.spot_intro q6 q28 10 _ 53 rfl rfl)
     (@Tropic.Op.negRow q6 q17))
   have q33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q6 _ _ (@Tropic.Lin.radd q6 _ q15 _ (@Tropic.spot_intro q6 _ 2 q15 53 rfl rfl) q8 _ (@Tropic.spot_intro q6 _ 0 q8 53 rfl rfl) q12 _ (@Tropic.spot_intro q6 _ 6 q12 53 rfl rfl)
     (@Tropic.Op.subRow q6 q12 q8)) 2) _ q32
   have q34 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q28 11 q20 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 7 q17 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 12 q18 53 rfl rfl) (Tropic.Op.subRow q6 q18 q17)
   have q35 := Tropic.Lin.rzPlus _ _ _ q34 _ (@Tropic.Lin.rzNeg q6 q28 _ (@Tropic.Lin.radd q6 q28 q19 _ (@Tropic.spot_intro q6 q28 3 q19 53 rfl rfl) _ _ (@Tropic.spot_intro q6 q28 9 _ 53 rfl rfl) q18 _
     (Tropic.spot_intro q6 q28 12 q18 53 rfl rfl) (@Tropic.Op.subRow q6 q18 _)))
   have q36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q6 q28 _ (@Tropic.Lin.radd q6 q28 q13 _ (@Tropic.spot_intro q6 q28 4 q13 53 rfl rfl) q12 _ (@Tropic.spot_intro q6 q28 6 q12 53 rfl rfl) q2 _
     (Tropic.spot_intro q6 q28 1 q2 53 rfl rfl) (@Tropic.Op.subRow q6 q2 q12)) 2) _ (@Tropic.Lin.rzTimes q6 q28 _ (@Tropic.Lin.radd q6 q28 q21 _ (@Tropic.spot_intro q6 q28 13 q21 53 rfl rfl) _ _ q29 q8 _
     (@Tropic.spot_intro q6 q28 0 q8 53 rfl rfl) (@Tropic.Op.subRow q6 q8 _)) 2)
   have q37 := Tropic.Lin.rzPlus _ _ _ q33 _ (Tropic.Lin.rzPlus _ _ _ q35 _ q36)
   have q38 := Tropic.spot_intro q6 q28 10 (Tropic.Step.zero q6) 53 rfl rfl
   have q39 := Tropic.Lin.ofGood _ _ false q15 false _ _ q38 rfl
   have q52 := @Iff.mp _ (¬Tropic.Cmp q6 (v g) q10 q21) (@Iff.refl _) (@val_rtail g (res g σ) (res g a))
   have q58 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q28 20 q25 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 19 q24 53 rfl rfl) _ _ q38 (Tropic.Op.negRow q6 q24)
   have q59 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q28 25 q27 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 19 q24 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 22 (|q24|) 53 rfl rfl) (Tropic.Op.subRow q6 (|q24|) q24)
   have q60 := Tropic.Lin.rzPlus _ _ _ q59 _ (@Tropic.Lin.rzNeg q6 q28 _ (@Tropic.Lin.radd q6 q28 q26 _ (Tropic.spot_intro q6 q28 21 q26 53 rfl rfl) q25 _ (Tropic.spot_intro q6 q28 20 q25 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 22
     (|q24|) 53 rfl rfl) (@Tropic.Op.subRow q6 _ q25)))
   have q61 := Tropic.Lin.ofZero _ _ true q26 _ (Tropic.Lin.rzPlus _ _ _ q58 _ q60)
   have q62 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q6))
   have q63 := Tropic.Lin.plus _ _ _ _ _ q61 (Tropic.Pack.spot (Nat.pow 53 10)) (Tropic.Lin.ofGood _ _ _ q26 _ _ _ q38 q62)
   have q68 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q28 _ (@Tropic.Lin.radd q6 q28 q19 _ (@Tropic.spot_intro q6 q28 3 q19 53 rfl rfl) _ _ (@Tropic.spot_intro q6 q28 9 _ 53 rfl rfl) q18 _ (Tropic.spot_intro q6 q28 12 q18 53 rfl rfl)
     (@Tropic.Op.subRow q6 q18 _))) _ (@Tropic.Lin.rzTimes q6 q28 _ (@Tropic.Lin.radd q6 q28 q23 _ (@Tropic.spot_intro q6 q28 16 q23 53 rfl rfl) q22 _ (@Tropic.spot_intro q6 q28 14 q22 53 rfl rfl) _ _
     (@Tropic.spot_intro q6 q28 17 _ 53 rfl rfl) (@Tropic.Op.subRow q6 _ q22)) 2)
   have q69 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q6 q28 _ (@Tropic.Lin.radd q6 q28 _ _ (@Tropic.spot_intro q6 q28 9 _ 53 rfl rfl) q17 _ (Tropic.spot_intro q6 q28 7 q17 53 rfl rfl) _ _ q38 (@Tropic.Op.negRow q6 q17)) _
     (@Tropic.Lin.rzNeg q6 q28 _ q34)) _ q68
   have q70 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q6 q28 _ (@Tropic.Lin.rzNeg q6 q28 _ q58) 2) _ (@Tropic.Lin.rzTimes q6 q28 _ (@Tropic.Lin.radd q6 q28 q26 _ (Tropic.spot_intro q6 q28 21 q26 53 rfl rfl) q25 _
     (Tropic.spot_intro q6 q28 20 q25 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 22 (|q24|) 53 rfl rfl) (@Tropic.Op.subRow q6 _ q25)) 2)
   have q71 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q6 q28 _ (@Tropic.Lin.radd q6 q28 _ _ (@Tropic.spot_intro q6 q28 17 _ 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 22 (|q24|) 53 rfl rfl) _ _
     (@Tropic.spot_intro q6 q28 23 _ 53 rfl rfl) rfl) 2) _ (@Tropic.Lin.rzTimes q6 q28 _ (@Tropic.Lin.radd q6 q28 _ _ (@Tropic.spot_intro q6 q28 24 _ 53 rfl rfl) _ _ (@Tropic.spot_intro q6 q28 23 _ 53 rfl rfl) q18 _
     (Tropic.spot_intro q6 q28 12 q18 53 rfl rfl) (@Tropic.Op.subRow q6 q18 _)) 2)
   have q72 := Tropic.Lin.rzPlus _ _ _ q69 _ (Tropic.Lin.rzPlus _ _ _ q70 _ q71)
   have q73 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) (Tropic.Step.zero q6))
   have q74 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q20 _ q72) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 10))) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q38 q73)
   have q75 := Tropic.Lin.ofGood _ _ true q20 false _ _ (Tropic.spot_intro q6 q28 3 q19 53 rfl rfl) (@Tropic.Op.maxY q6 q17 _)
   have q91 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q28 _ (@Tropic.Lin.radd q6 q28 q23 _ (Tropic.spot_intro q6 q28 16 q23 53 rfl rfl) q22 _ (Tropic.spot_intro q6 q28 14 q22 53 rfl rfl) _ _
     (@Tropic.spot_intro q6 q28 17 _ 53 rfl rfl) (@Tropic.Op.subRow q6 _ q22))) _ (@Tropic.Lin.radd q6 q28 _ _ (@Tropic.spot_intro q6 q28 18 _ 53 rfl rfl) _ _ (@Tropic.spot_intro q6 q28 15 _ 53 rfl rfl) _ _
     (@Tropic.spot_intro q6 q28 17 _ 53 rfl rfl) (@Tropic.Op.subRow q6 _ _))
   have q92 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q28 _ (@Tropic.Lin.radd q6 q28 _ _ (@Tropic.spot_intro q6 q28 15 _ 53 rfl rfl) q22 _ (Tropic.spot_intro q6 q28 14 q22 53 rfl rfl) _ _ q38 (@Tropic.Op.negRow q6 q22))) _ q91
   have q93 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q23 _ q92) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 10))) (Tropic.Lin.ofGood _ _ _ q23 _ _ _ q38 q73)
   have q96 := Tropic.spot_intro q6 q28 18 (Tropic.Op.sub q6 |q22| (Tropic.Op.neg q6 q22)) 53 rfl rfl
   have q120 := Tropic.spot_intro q6 q28 24 (Tropic.Op.sub q6 q18 (|q22| + |q24|)) 53 rfl rfl
   have q121 := htail_lip σ a (R.val (res g σ)) (R.val (res g a))
   have q122 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q18 (|q22| + |q24|))) (@Tropic.Op.leSub q6 q18 _) q121
   have q123 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 24))) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q120 q122) 2
   have q156 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q28 _ q58) _ (@Tropic.Lin.rzPlus q6 q28 _ (@Tropic.Lin.rzNeg q6 q28 _ q59) _ (@Tropic.Lin.radd q6 q28 q26 _ (Tropic.spot_intro q6 q28 21 q26 53 rfl rfl) q25 _
     (Tropic.spot_intro q6 q28 20 q25 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 22 (|q24|) 53 rfl rfl) (@Tropic.Op.subRow q6 _ q25)))
   have q157 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q27 _ q156) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 10))) (Tropic.Lin.ofGood _ _ _ q27 _ _ _ q38 q73)
   have q161 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q28 _ q34) _ (@Tropic.Lin.rzNeg q6 q28 _ (@Tropic.Lin.radd q6 q28 q19 _ (Tropic.spot_intro q6 q28 3 q19 53 rfl rfl) _ _ (@Tropic.spot_intro q6 q28 9 _ 53 rfl rfl) q18 _
     (Tropic.spot_intro q6 q28 12 q18 53 rfl rfl) (@Tropic.Op.subRow q6 q18 _)))
   have q162 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q28 _ _ (@Tropic.spot_intro q6 q28 9 _ 53 rfl rfl) q17 _ (Tropic.spot_intro q6 q28 7 q17 53 rfl rfl) _ _ q38 (@Tropic.Op.negRow q6 q17)) _ q161
   have q163 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q6 q28 _ (@Tropic.Lin.radd q6 q28 q23 _ (Tropic.spot_intro q6 q28 16 q23 53 rfl rfl) q22 _ (Tropic.spot_intro q6 q28 14 q22 53 rfl rfl) _ _
     (@Tropic.spot_intro q6 q28 17 _ 53 rfl rfl) (@Tropic.Op.subRow q6 _ q22)) 2) _ (@Tropic.Lin.rzTimes q6 q28 _ q59 2)
   have q164 := Tropic.Lin.rzPlus _ _ _ q162 _ (Tropic.Lin.rzPlus _ _ _ q163 _ q71)
   have q165 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q19 _ q164) (Tropic.Pack.spot (Nat.pow 53 10)) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q38 q62)
   have q166 := Tropic.Lin.ofGood _ _ true q19 false _ _ (Tropic.spot_intro q6 q28 11 q20 53 rfl rfl) (@Tropic.Op.maxX q6 q17 _)
   have q207 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 24))) (@Tropic.Lin.ofGood q6 q28 _ q19 _ _ _ q120 q122) 2
   have q247 := Tropic.checked q6 q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 5))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 1)))))) 53 rfl rfl
   have q251 := Tropic.Lin.ofZero _ _ false q15 _ (@Tropic.Lin.rzNeg q6 q28 _ (@Tropic.Lin.radd q6 q28 q15 _ (Tropic.spot_intro q6 q28 2 q15 53 rfl rfl) q8 _ (Tropic.spot_intro q6 q28 0 q8 53 rfl rfl) q12 _
     (@Tropic.spot_intro q6 q28 6 q12 53 rfl rfl) (@Tropic.Op.subRow q6 q12 q8)))
   have q254 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q6 q28 _ q30 2) _ (@Tropic.Lin.rzNeg q6 q28 _ (@Tropic.Lin.radd q6 q28 _ _ (@Tropic.spot_intro q6 q28 9 _ 53 rfl rfl) q17 _ (Tropic.spot_intro q6 q28 7 q17 53 rfl rfl) _ _ q38
     (@Tropic.Op.negRow q6 q17)))
   have q255 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q6 q28 _ (@Tropic.Lin.radd q6 q28 q21 _ (Tropic.spot_intro q6 q28 13 q21 53 rfl rfl) _ _ q29 q8 _ (Tropic.spot_intro q6 q28 0 q8 53 rfl rfl) (@Tropic.Op.subRow q6 q8 _))) 2
   have q256 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q28 q19 _ (Tropic.spot_intro q6 q28 3 q19 53 rfl rfl) _ _ (@Tropic.spot_intro q6 q28 9 _ 53 rfl rfl) q18 _ (Tropic.spot_intro q6 q28 12 q18 53 rfl rfl)
     (@Tropic.Op.subRow q6 q18 _)) _ q255
   have q257 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q28 _ q34) _ q256
   have q258 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzPlus _ _ _ q254 _ q257)
   have q268 := Tropic.Lin.ofGood _ _ true q2 false _ _ (Tropic.spot_intro q6 q28 11 q20 53 rfl rfl) (@Tropic.Op.maxX q6 q17 _)
   have q301 := fun (q1 : ¬res g q2 = q3) => have q44 := (fun (q42 : Tropic.Good q6 false false q15) => q1 (@Iff.mpr _ _ (@RTrop.eq g _ q3) (@Iff.mpr _ _ (@Tropic.Op.eqSub q6 q12 q8) q42)) :); have q48 := (fun (q47 : q12 = q8) => q1
     (@Iff.mpr _ _ (@RTrop.eq g _ q3) q47) :); have q49 := (Tropic.Op.impApp _ _ (@R.gap g (res g q2) q3) (Iff.mpr (@Iff.refl _) q48) :); have q51 := (fun (q46 : ¬Tropic.Cmp q6 (v g) q10 q15) => @Iff.mp _ (¬¬Grow (v g) 1 (q12 - q8))
     (@Iff.refl _) q49 (@Iff.mpr _ _ (@Iff.refl _) q46) :); have q53 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q28 5 q10 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 2 q15 53 rfl rfl) (Classical.byContradiction q51)
     (Tropic.Step.cmp_z _ _ _ _ q52) (Tropic.Mag.rootMark q6 (v g)) :); have q145 := (fun (q40 : Tropic.Cmp q6 q7 q15 q20) => have q56 := (fun (q41 : Tropic.Cmp q6 q7 q20 q24) => have q45 := (Tropic.Step.cmp_link _ _ _ _ q41
     (Tropic.Step.cmp_link _ _ _ _ q40 q44) :); have q54 := (Tropic.Mag.plus _ _ _ _ q53 _ (@Tropic.Mag.plus q6 q28 _ _ (@Tropic.Mag.weak q6 q28 _ q7 q20 _ (Tropic.spot_intro q6 q28 11 q20 53 rfl rfl) q24 _
     (Tropic.spot_intro q6 q28 19 q24 53 rfl rfl) q41 (Tropic.Step.cmp_link _ _ _ _ q40 q44) (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q28 _ q7 q15 _ (Tropic.spot_intro q6 q28 2 q15 53 rfl rfl) q20 _
     (Tropic.spot_intro q6 q28 11 q20 53 rfl rfl) q40 q44 (@Tropic.Mag.twoMark q6 _))) :); have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q28 19 q24 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 5 q10 53 rfl rfl)
     (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@res_approx g a) m)) q45 _ q54 (@Tropic.checked q6 q28 _ 53 rfl rfl) :); (Tropic.Mag.finish _ _ q55 :) :); have q80 := (fun (q76 : Tropic.Promo q6 true q20 q22) =>
     have q77 := (Tropic.Step.cmp_link _ q7 _ _ (Tropic.Step.promo_cmp _ _ _ _ q76) (Tropic.Step.cmp_link _ _ _ _ q40 q44) :); have q78 := (Tropic.Mag.plus _ _ _ _ q53 _ (@Tropic.Mag.plus q6 q28 _ _ (@Tropic.Mag.weak q6 q28 _ q7 q20 _
     (Tropic.spot_intro q6 q28 11 q20 53 rfl rfl) q22 _ (Tropic.spot_intro q6 q28 14 q22 53 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q76) (Tropic.Step.cmp_link _ _ _ _ q40 q44) (@Tropic.Mag.twoMark q6 _)) _
     (@Tropic.Mag.weak q6 q28 _ q7 q15 _ (Tropic.spot_intro q6 q28 2 q15 53 rfl rfl) q20 _ (Tropic.spot_intro q6 q28 11 q20 53 rfl rfl) q40 q44 (@Tropic.Mag.twoMark q6 _))) :); have q79 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q6 q28 14 q22 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 5 q10 53 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@res_approx g σ) s)) q77 _ q78 (@Tropic.checked q6 q28 _ 53 rfl rfl) :);
     (Tropic.Mag.finish _ _ q79 :) :); have q81 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q28 14 q22 53 rfl rfl) q80 :); have q82 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 14))) q81 2 :);
     have q83 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 53 3)) q75 _ q82 :); have q89 := (fun (q85 : Tropic.Cmp q6 q7 q20 q22) => have q86 := (Tropic.Step.cmp_link _ _ _ _ q85 (Tropic.Step.cmp_link _ _ _ _ q40 q44) :);
     have q87 := (Tropic.Mag.plus _ _ _ _ q53 _ (@Tropic.Mag.plus q6 q28 _ _ (@Tropic.Mag.weak q6 q28 _ q7 q20 _ (Tropic.spot_intro q6 q28 11 q20 53 rfl rfl) q22 _ (Tropic.spot_intro q6 q28 14 q22 53 rfl rfl) q85
     (Tropic.Step.cmp_link _ _ _ _ q40 q44) (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q28 _ q7 q15 _ (Tropic.spot_intro q6 q28 2 q15 53 rfl rfl) q20 _ (Tropic.spot_intro q6 q28 11 q20 53 rfl rfl) q40 q44
     (@Tropic.Mag.twoMark q6 _))) :); have q88 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q28 14 q22 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 5 q10 53 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _
     (@res_approx g σ) s)) q86 _ q87 (@Tropic.checked q6 q28 _ 53 rfl rfl) :); (Tropic.Mag.finish _ _ q88 :) :); have q108 := (fun (q84 : Tropic.Cmp q6 q7 q20 q23) => have q97 := (Tropic.Step.of_zero _
     (Tropic.Op.sub q6 |q22| (Tropic.Op.neg q6 q22)) true (@Tropic.Op.maxComp q6 q22 _ (@Tropic.Step.cmp_link q6 q7 q20 q23 q84 (Tropic.Step.cmp_link _ _ _ _ q40 q44))) :); have q102 := (fun (q99 : Tropic.Good q6 true true q23) =>
     have q100 := (Tropic.Step.sign_zero _ q23 (@Tropic.Op.maxX q6 q22 _) q99 :); (Tropic.Step.cmp_link _ _ _ _ q84 (Tropic.Step.cmp_link _ _ _ _ q40 q44) q100 :) :); have q104 := (fun (q90 : ¬Tropic.Promo q6 false q23 q22) =>
     have q94 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q28 14 q22 53 rfl rfl) q90 :); have q95 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 53 14)) q94 2 :); have q98 := (Tropic.Lin.plus _ _ _ _ _ q95
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 18))) (Tropic.Lin.ofGood _ _ _ q23 _ _ _ q96 q97) :); (Tropic.Lin.finish q6 q28 true q23 true (Tropic.Pack.spot (Nat.pow 53 16)) (Tropic.spot_intro q6 q28 16 q23 53 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 15)) (Tropic.Pack.spot (Nat.pow 53 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 10)))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 16)) (Tropic.Pack.spot (Nat.pow 53 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 17))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 53 18)) (Tropic.Pack.spot (Nat.pow 53 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 17)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 10)))) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 53 14)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 18))))) (Tropic.Lin.plus _ _ _ _ _ q93 _ q98) 0 (@Tropic.checked q6 q28 _ 53 rfl rfl) q102 :) :); have q105 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q104) :); have q106 := (Tropic.Step.cmp_link _ _ _ _ q84 (Tropic.Step.cmp_link _ _ _ _ q40 q44) :); have q107 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q28 14 q22 53 rfl rfl) _ _
     (Tropic.spot_intro q6 q28 11 q20 53 rfl rfl) q89 (Tropic.Step.cmp_link _ q7 _ _ q105 q106) _ (@Tropic.Mag.plus q6 q28 q7 _ (@Tropic.Mag.weak q6 q28 q7 q7 q20 _ (Tropic.spot_intro q6 q28 11 q20 53 rfl rfl) q23 _
     (Tropic.spot_intro q6 q28 16 q23 53 rfl rfl) q84 (Tropic.Step.cmp_link _ _ _ _ q40 q44) (@Tropic.Mag.rootMark q6 q7)) _ (@Tropic.Mag.weak q6 q28 q7 q7 q23 _ (Tropic.spot_intro q6 q28 16 q23 53 rfl rfl) q22 _
     (Tropic.spot_intro q6 q28 14 q22 53 rfl rfl) q105 q106 (@Tropic.Mag.rootMark q6 q7))) (@Tropic.checked q6 q28 _ 53 rfl rfl) :); (Tropic.Mag.finish _ _ q107 :) :); have q109 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q6 q28 16 q23 53 rfl rfl) q108 :); have q110 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 16))) q109 2 :); have q115 := (fun (q111 : Tropic.Promo q6 false q20 q24) =>
     have q112 := (Tropic.Step.cmp_link _ q7 _ _ (Tropic.Step.promo_cmp _ _ _ _ q111) (Tropic.Step.cmp_link _ _ _ _ q40 q44) :); have q113 := (Tropic.Mag.plus _ _ _ _ q53 _ (@Tropic.Mag.plus q6 q28 _ _ (@Tropic.Mag.weak q6 q28 _ q7 q20 _
     (Tropic.spot_intro q6 q28 11 q20 53 rfl rfl) q24 _ (Tropic.spot_intro q6 q28 19 q24 53 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q111) (Tropic.Step.cmp_link _ _ _ _ q40 q44) (@Tropic.Mag.twoMark q6 _)) _
     (@Tropic.Mag.weak q6 q28 _ q7 q15 _ (Tropic.spot_intro q6 q28 2 q15 53 rfl rfl) q20 _ (Tropic.spot_intro q6 q28 11 q20 53 rfl rfl) q40 q44 (@Tropic.Mag.twoMark q6 _))) :); have q114 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q6 q28 19 q24 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 5 q10 53 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@res_approx g a) m)) q112 _ q113 (@Tropic.checked q6 q28 _ 53 rfl rfl) :);
     (Tropic.Mag.finish _ _ q114 :) :); have q116 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q28 19 q24 53 rfl rfl) q115 :); have q117 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 53 19)) q116 2 :);
     have q128 := (fun (q126 : Tropic.Good q6 true true q20) => have q127 := (Tropic.Step.sign_zero _ q20 (@Tropic.Op.maxX q6 q17 _) q126 :); (Tropic.Step.cmp_link _ _ _ _ q40 q44 q127 :) :); have q130 := (fun
     (q67 : ¬Tropic.Cmp q6 q7 q20 q26) => have q118 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q28 21 q26 53 rfl rfl) q67 :); have q119 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 53 21))) q118 2 :); have q124 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q110 _ q117) _ (Tropic.Lin.plus _ _ _ _ _ q119 _ q123) :); have q125 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q74 _ q83) _ q124 :); (Tropic.Lin.finish q6 q28 true q20 true (Tropic.Pack.spot (Nat.pow 53 11)) (Tropic.spot_intro q6 q28 11 q20 53 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 9)) (Tropic.Pack.spot (Nat.pow 53 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 10)))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 11)) (Tropic.Pack.spot (Nat.pow 53 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 12)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 53 3)) (Tropic.Pack.spot (Nat.pow 53 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 12))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 16)) (Tropic.Pack.spot
     (Nat.pow 53 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 17)))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 20))
     (Tropic.Pack.spot (Nat.pow 53 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 10))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 21)) (Tropic.Pack.spot (Nat.pow 53 20)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 22)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 17)) (Tropic.Pack.spot (Nat.pow 53 22))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 53 23)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 24)) (Tropic.Pack.spot (Nat.pow 53 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 12)))) 2))))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 3)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 14))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 16))) 2) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 53 19)) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 21))) 2)
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 24))) 2)))) q125 0 (@Tropic.checked q6 q28 _ 53 rfl rfl) q128 :) :); have q132 := (fun (q66 : ¬Tropic.Good q6 false false q27) => Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q130) (Tropic.Step.cmp_link _ _ _ _ q40 q44) (Tropic.Op.maxComp q6 q24 q25 q66) :); have q133 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q132) :);
     have q134 := (Tropic.Lin.ofGood _ _ _ q26 _ _ _ (Tropic.spot_intro q6 q28 25 q27 53 rfl rfl) q133 :); have q139 := (fun (q136 : Tropic.Good q6 true true q26) => have q137 := (Tropic.Step.sign_zero _ q26
     (Tropic.Op.maxY q6 q24 q25) q136 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q130) (Tropic.Step.cmp_link _ _ _ _ q40 q44) q137 :) :); have q141 := (fun (q57 : ¬Tropic.Promo q6 true q26 q24) =>
     have q64 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q28 19 q24 53 rfl rfl) q57 :); have q65 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 19))) q64 2 :);
     have q135 := (Tropic.Lin.plus _ _ _ _ _ q65 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 25))) q134 :); (Tropic.Lin.finish q6 q28 true q26 true (Tropic.Pack.spot (Nat.pow 53 21)) (Tropic.spot_intro q6 q28 21 q26 53 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 20)) (Tropic.Pack.spot (Nat.pow 53 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 10)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 25)) (Tropic.Pack.spot (Nat.pow 53 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 22)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 53 21)) (Tropic.Pack.spot (Nat.pow 53 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 22))))))) (Tropic.Pack.spot (Nat.pow 53 10))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 53 19))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 25))))) (Tropic.Lin.plus _ _ _ _ _ q63 _ q135) 0 (@Tropic.checked q6 q28 _ 53 rfl rfl) q139 :) :); have q142 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q141) :); have q143 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q130) (Tropic.Step.cmp_link _ _ _ _ q40 q44) :); have q144 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q6 q28 19 q24 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 11 q20 53 rfl rfl) q56 (Tropic.Step.cmp_link _ q7 _ _ q142 q143) _ (@Tropic.Mag.plus q6 q28 q7 _ (@Tropic.Mag.weak q6 q28 q7 q7 q20 _
     (Tropic.spot_intro q6 q28 11 q20 53 rfl rfl) q26 _ (Tropic.spot_intro q6 q28 21 q26 53 rfl rfl) (Classical.byContradiction q130) (Tropic.Step.cmp_link _ _ _ _ q40 q44) (@Tropic.Mag.rootMark q6 q7)) _
     (@Tropic.Mag.weak q6 q28 q7 q7 q26 _ (Tropic.spot_intro q6 q28 21 q26 53 rfl rfl) q24 _ (Tropic.spot_intro q6 q28 19 q24 53 rfl rfl) q142 q143 (@Tropic.Mag.rootMark q6 q7))) (@Tropic.checked q6 q28 _ 53 rfl rfl) :);
     (Tropic.Mag.finish _ _ q144 :) :); have q146 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q28 11 q20 53 rfl rfl) q145 :); have q147 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 53 10)) q39
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 11))) q146 :); have q148 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q15 _ q37) _ q147 :); have q227 := (fun (q149 : Tropic.Cmp q6 q7 q15 q19) => have q154 := (fun
     (q150 : Tropic.Cmp q6 q7 q19 q24) => have q151 := (Tropic.Step.cmp_link _ _ _ _ q150 (Tropic.Step.cmp_link _ _ _ _ q149 q44) :); have q152 := (Tropic.Mag.plus _ _ _ _ q53 _ (@Tropic.Mag.plus q6 q28 _ _
     (@Tropic.Mag.weak q6 q28 _ q7 q19 _ (Tropic.spot_intro q6 q28 3 q19 53 rfl rfl) q24 _ (Tropic.spot_intro q6 q28 19 q24 53 rfl rfl) q150 (Tropic.Step.cmp_link _ _ _ _ q149 q44) (@Tropic.Mag.twoMark q6 _)) _
     (@Tropic.Mag.weak q6 q28 _ q7 q15 _ (Tropic.spot_intro q6 q28 2 q15 53 rfl rfl) q19 _ (Tropic.spot_intro q6 q28 3 q19 53 rfl rfl) q149 q44 (@Tropic.Mag.twoMark q6 _))) :); have q153 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q6 q28 19 q24 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 5 q10 53 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@res_approx g a) m)) q151 _ q152 (@Tropic.checked q6 q28 _ 53 rfl rfl) :);
     (Tropic.Mag.finish _ _ q153 :) :); have q171 := (fun (q167 : Tropic.Promo q6 true q19 q22) => have q168 := (Tropic.Step.cmp_link _ q7 _ _ (Tropic.Step.promo_cmp _ _ _ _ q167) (Tropic.Step.cmp_link _ _ _ _ q149 q44) :);
     have q169 := (Tropic.Mag.plus _ _ _ _ q53 _ (@Tropic.Mag.plus q6 q28 _ _ (@Tropic.Mag.weak q6 q28 _ q7 q19 _ (Tropic.spot_intro q6 q28 3 q19 53 rfl rfl) q22 _ (Tropic.spot_intro q6 q28 14 q22 53 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q167) (Tropic.Step.cmp_link _ _ _ _ q149 q44) (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q28 _ q7 q15 _ (Tropic.spot_intro q6 q28 2 q15 53 rfl rfl) q19 _
     (Tropic.spot_intro q6 q28 3 q19 53 rfl rfl) q149 q44 (@Tropic.Mag.twoMark q6 _))) :); have q170 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q28 14 q22 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 5 q10 53 rfl rfl)
     (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@res_approx g σ) s)) q168 _ q169 (@Tropic.checked q6 q28 _ 53 rfl rfl) :); (Tropic.Mag.finish _ _ q170 :) :); have q172 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q6 q28 14 q22 53 rfl rfl) q171 :); have q173 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 14))) q172 2 :); have q174 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 53 11)) q166 _ q173 :); have q180 := (fun (q176 : Tropic.Cmp q6 q7 q19 q22) => have q177 := (Tropic.Step.cmp_link _ _ _ _ q176 (Tropic.Step.cmp_link _ _ _ _ q149 q44) :); have q178 := (Tropic.Mag.plus _ _ _ _ q53 _
     (@Tropic.Mag.plus q6 q28 _ _ (@Tropic.Mag.weak q6 q28 _ q7 q19 _ (Tropic.spot_intro q6 q28 3 q19 53 rfl rfl) q22 _ (Tropic.spot_intro q6 q28 14 q22 53 rfl rfl) q176 (Tropic.Step.cmp_link _ _ _ _ q149 q44) (@Tropic.Mag.twoMark q6 _)) _
     (@Tropic.Mag.weak q6 q28 _ q7 q15 _ (Tropic.spot_intro q6 q28 2 q15 53 rfl rfl) q19 _ (Tropic.spot_intro q6 q28 3 q19 53 rfl rfl) q149 q44 (@Tropic.Mag.twoMark q6 _))) :); have q179 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q6 q28 14 q22 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 5 q10 53 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@res_approx g σ) s)) q177 _ q178 (@Tropic.checked q6 q28 _ 53 rfl rfl) :);
     (Tropic.Mag.finish _ _ q179 :) :); have q195 := (fun (q175 : Tropic.Cmp q6 q7 q19 q23) => have q184 := (Tropic.Step.of_zero _ (Tropic.Op.sub q6 |q22| (Tropic.Op.neg q6 q22)) true (@Tropic.Op.maxComp q6 q22 _
     (@Tropic.Step.cmp_link q6 q7 q19 q23 q175 (Tropic.Step.cmp_link _ _ _ _ q149 q44))) :); have q189 := (fun (q186 : Tropic.Good q6 true true q23) => have q187 := (Tropic.Step.sign_zero _ q23 (@Tropic.Op.maxX q6 q22 _) q186 :);
     (Tropic.Step.cmp_link _ _ _ _ q175 (Tropic.Step.cmp_link _ _ _ _ q149 q44) q187 :) :); have q191 := (fun (q181 : ¬Tropic.Promo q6 false q23 q22) => have q182 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q6 q28 14 q22 53 rfl rfl) q181 :); have q183 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 53 14)) q182 2 :); have q185 := (Tropic.Lin.plus _ _ _ _ _ q183 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 53 18))) (Tropic.Lin.ofGood _ _ _ q23 _ _ _ q96 q184) :); (Tropic.Lin.finish q6 q28 true q23 true (Tropic.Pack.spot (Nat.pow 53 16)) (Tropic.spot_intro q6 q28 16 q23 53 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 15)) (Tropic.Pack.spot (Nat.pow 53 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 10))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 16)) (Tropic.Pack.spot (Nat.pow 53 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 18))
     (Tropic.Pack.spot (Nat.pow 53 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 17)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 10)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 53 14)) 2)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 18))))) (Tropic.Lin.plus _ _ _ _ _ q93 _ q185) 0 (@Tropic.checked q6 q28 _ 53 rfl rfl) q189 :) :); have q192 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q191) :);
     have q193 := (Tropic.Step.cmp_link _ _ _ _ q175 (Tropic.Step.cmp_link _ _ _ _ q149 q44) :); have q194 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q28 14 q22 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 3 q19 53 rfl rfl) q180
     (Tropic.Step.cmp_link _ q7 _ _ q192 q193) _ (@Tropic.Mag.plus q6 q28 q7 _ (@Tropic.Mag.weak q6 q28 q7 q7 q23 _ (Tropic.spot_intro q6 q28 16 q23 53 rfl rfl) q22 _ (Tropic.spot_intro q6 q28 14 q22 53 rfl rfl) q192 q193
     (@Tropic.Mag.rootMark q6 q7)) _ (@Tropic.Mag.weak q6 q28 q7 q7 q19 _ (Tropic.spot_intro q6 q28 3 q19 53 rfl rfl) q23 _ (Tropic.spot_intro q6 q28 16 q23 53 rfl rfl) q175 (Tropic.Step.cmp_link _ _ _ _ q149 q44)
     (@Tropic.Mag.rootMark q6 q7))) (@Tropic.checked q6 q28 _ 53 rfl rfl) :); (Tropic.Mag.finish _ _ q194 :) :); have q196 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q28 16 q23 53 rfl rfl) q195 :);
     have q197 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 16))) q196 2 :); have q202 := (fun (q198 : Tropic.Promo q6 true q19 q24) => have q199 := (Tropic.Step.cmp_link _ q7 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q198) (Tropic.Step.cmp_link _ _ _ _ q149 q44) :); have q200 := (Tropic.Mag.plus _ _ _ _ q53 _ (@Tropic.Mag.plus q6 q28 _ _ (@Tropic.Mag.weak q6 q28 _ q7 q19 _
     (Tropic.spot_intro q6 q28 3 q19 53 rfl rfl) q24 _ (Tropic.spot_intro q6 q28 19 q24 53 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q198) (Tropic.Step.cmp_link _ _ _ _ q149 q44) (@Tropic.Mag.twoMark q6 _)) _
     (@Tropic.Mag.weak q6 q28 _ q7 q15 _ (Tropic.spot_intro q6 q28 2 q15 53 rfl rfl) q19 _ (Tropic.spot_intro q6 q28 3 q19 53 rfl rfl) q149 q44 (@Tropic.Mag.twoMark q6 _))) :); have q201 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q6 q28 19 q24 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 5 q10 53 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@res_approx g a) m)) q199 _ q200 (@Tropic.checked q6 q28 _ 53 rfl rfl) :);
     (Tropic.Mag.finish _ _ q201 :) :); have q203 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q28 19 q24 53 rfl rfl) q202 :); have q204 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 53 19))) q203 2 :); have q212 := (fun (q210 : Tropic.Good q6 true true q19) => have q211 := (Tropic.Step.sign_zero _ q19 (@Tropic.Op.maxY q6 q17 _) q210 :); (Tropic.Step.cmp_link _ _ _ _ q149 q44 q211 :) :); have q214 := (fun
     (q160 : ¬Tropic.Cmp q6 q7 q19 q27) => have q205 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q28 25 q27 53 rfl rfl) q160 :); have q206 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 53 25))) q205 2 :); have q208 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q197 _ q204) _ (Tropic.Lin.plus _ _ _ _ _ q206 _ q207) :); have q209 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q165 _ q174) _ q208 :); (Tropic.Lin.finish q6 q28 true q19 true (Tropic.Pack.spot (Nat.pow 53 3)) (Tropic.spot_intro q6 q28 3 q19 53 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 9)) (Tropic.Pack.spot (Nat.pow 53 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 10)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 11)) (Tropic.Pack.spot (Nat.pow 53 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 12))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 53 3)) (Tropic.Pack.spot (Nat.pow 53 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 12))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 16))
     (Tropic.Pack.spot (Nat.pow 53 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 17)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 25)) (Tropic.Pack.spot (Nat.pow 53 19)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 22)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 17)) (Tropic.Pack.spot (Nat.pow 53 22))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 53 23)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 24)) (Tropic.Pack.spot (Nat.pow 53 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 12)))) 2))))
     (Tropic.Pack.spot (Nat.pow 53 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 11)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 14))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 16))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 19))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 25))) 2)
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 24))) 2)))) q209 0 (@Tropic.checked q6 q28 _ 53 rfl rfl) q212 :) :); have q215 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q214)
     (Tropic.Step.cmp_link _ _ _ _ q149 q44) :); have q216 := (Tropic.Step.of_zero _ q26 true (Tropic.Op.maxComp q6 q24 q25 q215) :); have q217 := (Tropic.Lin.ofGood _ _ _ q27 _ _ _ (Tropic.spot_intro q6 q28 21 q26 53 rfl rfl) q216 :);
     have q222 := (fun (q219 : Tropic.Good q6 true true q27) => have q220 := (Tropic.Step.sign_zero _ q27 (Tropic.Op.maxX q6 q24 q25) q219 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q214)
     (Tropic.Step.cmp_link _ _ _ _ q149 q44) q220 :) :); have q224 := (fun (q155 : ¬Tropic.Promo q6 false q27 q24) => have q158 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q28 19 q24 53 rfl rfl) q155 :);
     have q159 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 53 19)) q158 2 :); have q218 := (Tropic.Lin.plus _ _ _ _ _ q159 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 21))) q217 :); (Tropic.Lin.finish q6 q28 true q27 true
     (Tropic.Pack.spot (Nat.pow 53 25)) (Tropic.spot_intro q6 q28 25 q27 53 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 20))
     (Tropic.Pack.spot (Nat.pow 53 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 25)) (Tropic.Pack.spot (Nat.pow 53 19)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 22))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 21)) (Tropic.Pack.spot (Nat.pow 53 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 22))))))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 10)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 53 19)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 21))))) (Tropic.Lin.plus _ _ _ _ _ q157 _ q218) 0
     (@Tropic.checked q6 q28 _ 53 rfl rfl) q222 :) :); have q225 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q224) :); have q226 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q28 19 q24 53 rfl rfl) _ _
     (Tropic.spot_intro q6 q28 3 q19 53 rfl rfl) q154 (Tropic.Step.cmp_link _ q7 _ _ q225 q215) _ (@Tropic.Mag.plus q6 q28 q7 _ (@Tropic.Mag.weak q6 q28 q7 q7 q19 _ (Tropic.spot_intro q6 q28 3 q19 53 rfl rfl) q27 _
     (Tropic.spot_intro q6 q28 25 q27 53 rfl rfl) (Classical.byContradiction q214) (Tropic.Step.cmp_link _ _ _ _ q149 q44) (@Tropic.Mag.rootMark q6 q7)) _ (@Tropic.Mag.weak q6 q28 q7 q7 q27 _
     (Tropic.spot_intro q6 q28 25 q27 53 rfl rfl) q24 _ (Tropic.spot_intro q6 q28 19 q24 53 rfl rfl) q225 q215 (@Tropic.Mag.rootMark q6 q7))) (@Tropic.checked q6 q28 _ 53 rfl rfl) :); (Tropic.Mag.finish _ _ q226 :) :);
     have q228 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q28 3 q19 53 rfl rfl) q227 :); have q233 := (fun (q231 : Tropic.Cmp q6 q7 q15 q21) => have q232 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q6 q28 13 q21 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 5 q10 53 rfl rfl) q52 (Tropic.Step.cmp_link _ _ _ _ q231 q44) _ (@Tropic.Mag.plus q6 q28 _ _ q53 _ (@Tropic.Mag.weak q6 q28 _ q7 q15 _
     (Tropic.spot_intro q6 q28 2 q15 53 rfl rfl) q21 _ (Tropic.spot_intro q6 q28 13 q21 53 rfl rfl) q231 q44 (@Tropic.Mag.twoMark q6 _))) (@Tropic.checked q6 q28 _ 53 rfl rfl) :); (Tropic.Mag.finish _ _ q232 :) :);
     have q234 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q28 13 q21 53 rfl rfl) q233 :); have q235 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 13))) q234 2 :); have q238 := (fun
     (q14 : ¬Tropic.Cmp q6 q7 q15 q13) => have q229 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q28 4 q13 53 rfl rfl) q14 :); have q230 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 53 4))) q229 2 :); have q236 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 53 3)) q228 _ (Tropic.Lin.plus _ _ _ _ _ q230 _ q235) :); (Tropic.Lin.finish q6 q28 false q15 false (Tropic.Pack.spot (Nat.pow 53 2))
     (@Tropic.spot_intro q6 _ 2 q15 53 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 2)) (Tropic.Pack.spot
     (Nat.pow 53 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 6)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 7)) (Tropic.Pack.spot (Nat.pow 53 8)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 1))))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 9)) (Tropic.Pack.spot (Nat.pow 53 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 10))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 11)) (Tropic.Pack.spot (Nat.pow 53 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 12)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 3)) (Tropic.Pack.spot (Nat.pow 53 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 12)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 53 4)) (Tropic.Pack.spot (Nat.pow 53 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 1)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 13)) (Tropic.Pack.spot (Nat.pow 53 8)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 0)))) 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 11))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 3))
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 4))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 13))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q148 _ q236) 1
     (@Tropic.checked q6 q28 _ 53 rfl rfl) q44 :) :); have q239 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q238) q44 :); have q241 := (fun (q11 : ¬Tropic.Cmp q6 (v g) q10 q13) =>
     have q240 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 4 q13 53 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 5 q10 53 rfl rfl) q11 q239 _ (@Tropic.Mag.plus q6 q28 _ _ q53 _ (@Tropic.Mag.weak q6 q28 _ q7 q15 _
     (Tropic.spot_intro q6 q28 2 q15 53 rfl rfl) q13 _ (Tropic.spot_intro q6 q28 4 q13 53 rfl rfl) (Classical.byContradiction q238) q44 (@Tropic.Mag.twoMark q6 _))) (@Tropic.checked q6 q28 _ 53 rfl rfl) :);
     (Tropic.Mag.finish _ _ q240 :) :); have q243 := (fun (q9 : Tropic.Cmp q6 (v g) q2 q10) => @Iff.mp _ (¬Tropic.Cmp q6 (v g) q10 q13) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@res_approx g q2) q9) (Classical.byContradiction q241) :);
     have q249 := (fun (q4 : Tropic.Cmp q6 q7 q2 q8) => have q244 := (Tropic.Step.cmp_link _ _ _ _ q4 (Tropic.Step.cmp_z _ _ _ _ q243) :); have q245 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q28 0 q8 53 rfl rfl) _ _
     (Tropic.spot_intro q6 q28 5 q10 53 rfl rfl) (@R.mod g q3) q244 (Tropic.Mag.rootMark q6 (v g)) :); have q246 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q28 1 q2 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 0 q8 53 rfl rfl) q4
     (Tropic.Step.cmp_z _ _ _ _ q243) (Tropic.Mag.twoMark q6 (v g)) :); have q248 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q28 5 q10 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 1 q2 53 rfl rfl) q243
     (Tropic.Step.cmp_z _ _ _ _ q52) _ (Tropic.Mag.plus _ _ _ _ q245 _ q246) q247 :); (Tropic.Mag.finish _ _ q248 :) :); have q264 := (fun (q259 : Tropic.Promo q6 true q2 q8) => have q260 := (Tropic.Step.cmp_link _ q7 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q259) (Tropic.Step.cmp_z _ _ _ _ q243) :); have q261 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q28 0 q8 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 5 q10 53 rfl rfl) (@R.mod g q3) q260
     (Tropic.Mag.rootMark q6 (v g)) :); have q262 := (Tropic.Mag.weak _ _ _ q7 _ _ (Tropic.spot_intro q6 q28 1 q2 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 0 q8 53 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q259)
     (Tropic.Step.cmp_z _ _ _ _ q243) (Tropic.Mag.twoMark q6 (v g)) :); have q263 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q28 5 q10 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 1 q2 53 rfl rfl) q243
     (Tropic.Step.cmp_z _ _ _ _ q52) _ (Tropic.Mag.plus _ _ _ _ q261 _ q262) q247 :); (Tropic.Mag.finish _ _ q263 :) :); have q265 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q28 0 q8 53 rfl rfl) q264 :);
     have q266 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 0))) q265 2 :); have q267 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 10)))
     (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q38 q73) _ q266 :); have q275 := (fun (q270 : Tropic.Promo q6 false q2 q21) => have q271 := (Tropic.Step.cmp_link _ q7 _ _ (Tropic.Step.promo_cmp _ _ _ _ q270) (Tropic.Step.cmp_z _ _ _ _ q243) :);
     have q272 := (Tropic.Mag.strong _ _ (v g) _ _ _ (Tropic.spot_intro q6 q28 13 q21 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 5 q10 53 rfl rfl) q52 q271 :); have q273 := (Tropic.Mag.weak _ _ _ q7 _ _
     (Tropic.spot_intro q6 q28 1 q2 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 13 q21 53 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q270) (Tropic.Step.cmp_z _ _ _ _ q243) (Tropic.Mag.twoMark q6 (v g)) :);
     have q274 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q28 5 q10 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 1 q2 53 rfl rfl) q243 (Tropic.Step.cmp_z _ _ _ _ q52) _ (Tropic.Mag.plus _ _ _ _ q272 _ q273)
     (@Tropic.checked q6 q28 _ 53 rfl rfl) :); (Tropic.Mag.finish _ _ q274 :) :); have q276 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q28 13 q21 53 rfl rfl) q275 :); have q277 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 53 13)) q276 2 :); have q283 := (fun (q281 : Tropic.Good q6 true true q2) => have q282 := (Tropic.Step.sign_zero q6 q2 (And.left (htail_bounds σ a)) q281 :); (Tropic.Step.cmp_z _ _ _ _ q243 q282 :) :); have q285 := (fun
     (q253 : ¬Tropic.Cmp q6 q7 q2 q19) => have q269 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q28 3 q19 53 rfl rfl) q253 :); have q278 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 53 3))) q269 _ q277 :); have q279 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 53 11)) q268 _ q278 :); have q280 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q258 _ q267) _ q279 :);
     (Tropic.Lin.finish q6 q28 true q2 true (Tropic.Pack.spot (Nat.pow 53 1)) (Tropic.spot_intro q6 q28 1 q2 53 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 7)) (Tropic.Pack.spot (Nat.pow 53 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 1)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 9))
     (Tropic.Pack.spot (Nat.pow 53 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 10)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 11)) (Tropic.Pack.spot (Nat.pow 53 7)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 3)) (Tropic.Pack.spot (Nat.pow 53 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 12))))
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 13)) (Tropic.Pack.spot (Nat.pow 53 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 0))))) 2)))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 10))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 0))) 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 11)) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 53 3))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 53 13)) 2)))) q280 1 (@Tropic.checked q6 q28 _ 53 rfl rfl) q283 :) :); have q286 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q6 q28 1 q2 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 3 q19 53 rfl rfl) (Classical.byContradiction q285) (Tropic.Step.cmp_z _ _ _ _ q243) (Tropic.Mag.twoMark q6 (v g)) :); have q287 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q285) (Tropic.Step.cmp_z _ _ _ _ q243) :); have q288 := (Tropic.Mag.strong _ _ (v g) _ _ _ (Tropic.spot_intro q6 q28 3 q19 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 2 q15 53 rfl rfl) q227 q287 :);
     have q291 := (fun (q252 : Tropic.Cmp q6 q7 q15 q12) => have q289 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q28 _ _ (@Tropic.Mag.weak q6 q28 _ _ q12 _ (Tropic.spot_intro q6 q28 6 q12 53 rfl rfl) q10 _
     (Tropic.spot_intro q6 q28 5 q10 53 rfl rfl) (@R.mod g _) (@Tropic.Step.cmp_link q6 q7 q15 q12 q252 q44) (Tropic.Mag.rootMark q6 (v g))) _ (@Tropic.Mag.weak q6 q28 _ q7 q15 _ (Tropic.spot_intro q6 q28 2 q15 53 rfl rfl) q12 _
     (Tropic.spot_intro q6 q28 6 q12 53 rfl rfl) q252 q44 (Tropic.Mag.twoMark q6 (v g)))) _ (Tropic.Mag.plus _ _ _ _ q286 _ q288) :); have q290 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q28 5 q10 53 rfl rfl) _ _
     (Tropic.spot_intro q6 q28 1 q2 53 rfl rfl) q243 (Tropic.Step.cmp_z _ _ _ _ q52) _ q289 (@Tropic.checked q6 q28 _ 53 rfl rfl) :); (Tropic.Mag.finish _ _ q290 :) :); have q292 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q6 q28 6 q12 53 rfl rfl) q291 :); have q296 := (fun (q250 : ¬Tropic.Cmp q6 q7 q15 q8) => have q293 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q28 0 q8 53 rfl rfl) q250 :);
     have q294 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 6))) q292 (Tropic.Pack.spot (Nat.pow 53 0)) q293 :); (Tropic.Lin.finish q6 q28 false q15 true (Tropic.Pack.spot (Nat.pow 53 2))
     (Tropic.spot_intro q6 q28 2 q15 53 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 2)) (Tropic.Pack.spot (Nat.pow 53 0))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 53 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 6))) (Tropic.Pack.spot (Nat.pow 53 0)))) (Tropic.Lin.plus _ _ _ _ _ q251 _ q294) 0 (@Tropic.checked q6 q28 _ 53 rfl rfl) q44 :) :);
     have q297 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q296) q44 :); have q298 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q28 2 q15 53 rfl rfl) _ _ (Tropic.spot_intro q6 q28 0 q8 53 rfl rfl)
     (Classical.byContradiction q296) q44 (Tropic.Mag.rootMark q6 q7) :); have q299 := (Tropic.Mag.plus _ _ _ _ q298 _ (@Tropic.Mag.plus q6 q28 q7 _ (@Tropic.Mag.weak q6 q28 q7 q7 q2 _ (Tropic.spot_intro q6 q28 1 q2 53 rfl rfl) q19 _
     (Tropic.spot_intro q6 q28 3 q19 53 rfl rfl) (Classical.byContradiction q285) (Tropic.Step.cmp_z _ _ _ _ q243) (Tropic.Mag.rootMark q6 q7)) _ (@Tropic.Mag.strong q6 q28 q7 q7 q19 _ (Tropic.spot_intro q6 q28 3 q19 53 rfl rfl) q15 _
     (Tropic.spot_intro q6 q28 2 q15 53 rfl rfl) q227 q287)) :); have q300 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 53 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q2 53 rfl rfl) q249 q297 _ q299
     (@Tropic.checked q6 q28 _ 53 rfl rfl) :); (Tropic.Mag.finish _ _ q300 :)
   exact Classical.byContradiction q301)

theorem legal_rtail : Legal (rtail (g:=g)) :=
  legal_binary htail (by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => tail ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ)
    (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)) fun _ _ s m =>
                                               ⟨by (set_option backward.isDefEq.respectTransparency false in
                                                    rename_i qi1 qi2
                                                    let q2 := htail qi1 qi2
                                                    have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                    let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                    let q6 := Tropic.Step.two q5
                                                    let q8 := Tropic.Step.one q5
                                                    have q10 := fun (q7 : Tropic.Good q5 false false q8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q7)
                                                    let q12 := Tropic.Op.sub q5 |qi2| qi2
                                                    let q13 := Tropic.Op.neg q5 qi2
                                                    let q14 := Tropic.Op.sub q5 |qi1| qi1
                                                    let q15 := Tropic.Op.neg q5 qi1
                                                    let q16 : (Tropic.Basis q5) := { base := 19, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => qi2) (Tropic.fork q5 1 (fun h => q2) fun h => q12)) (Tropic.fork q5 4
                                                                                       (Tropic.fork q5 3 (fun h => q8) fun h => q13) (Tropic.fork q5 5 (fun h => Tropic.Step.zero q5) fun h => |qi2|))) (Tropic.fork q5 10 (Tropic.fork q5 8
                                                      (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 |qi2| q13) fun h => q14) (Tropic.fork q5 9 (fun h => qi1) fun h => |qi1|)) (Tropic.fork q5 12 (Tropic.fork q5 11 (fun h => |qi1| + |qi2|)
                                                      fun h => Tropic.Op.sub q5 q2 (|qi1| + |qi2|)) (Tropic.fork q5 13 (fun h => q15) fun h => Tropic.Op.sub q5 |qi1| q15))) }
                                                    have q19 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 19 1)))))) 19 rfl rfl
                                                    have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q16 _ (@Tropic.Lin.radd q5 q16 q12 _ (Tropic.spot_intro q5 q16 2 q12 19 rfl rfl) qi2 _
                                                      (Tropic.spot_intro q5 q16 0 qi2 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 6 _ 19 rfl rfl) (@Tropic.Op.subRow q5 _ qi2))) _ (@Tropic.Lin.radd q5 q16 _ _
                                                      (@Tropic.spot_intro q5 q16 7 _ 19 rfl rfl) q13 _ (@Tropic.spot_intro q5 q16 4 q13 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 6 _ 19 rfl rfl) (@Tropic.Op.subRow q5 _ q13))
                                                    have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q16 _ (@Tropic.Lin.radd q5 q16 q13 _ (@Tropic.spot_intro q5 q16 4 q13 19 rfl rfl) qi2 _
                                                      (Tropic.spot_intro q5 q16 0 qi2 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 5 _ 19 rfl rfl) (@Tropic.Op.negRow q5 qi2))) _ q23
                                                    have q25 := Tropic.spot_intro q5 q16 5 (Tropic.Step.zero q5) 19 rfl rfl
                                                    have q26 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q5)
                                                    have q27 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ q25 (Tropic.Step.of_zero _ _ true q26)
                                                    have q28 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q24) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) q27
                                                    have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q5 q16 _ (@Tropic.Lin.radd q5 q16 q14 _ (@Tropic.spot_intro q5 q16 8 q14 19 rfl rfl) qi1 _
                                                      (@Tropic.spot_intro q5 q16 9 qi1 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 10 _ 19 rfl rfl) (@Tropic.Op.subRow q5 _ qi1)) _ (@Tropic.Lin.radd q5 q16 q12 _
                                                      (Tropic.spot_intro q5 q16 2 q12 19 rfl rfl) qi2 _ (Tropic.spot_intro q5 q16 0 qi2 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 6 _ 19 rfl rfl) (@Tropic.Op.subRow q5 _ qi2))) _
                                                      (@Tropic.Lin.rzPlus q5 q16 _ (@Tropic.Lin.radd q5 q16 _ _ (@Tropic.spot_intro q5 q16 10 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 6 _ 19 rfl rfl) _ _
                                                      (@Tropic.spot_intro q5 q16 11 _ 19 rfl rfl) rfl) _ (@Tropic.Lin.radd q5 q16 _ _ (@Tropic.spot_intro q5 q16 12 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 11 _ 19 rfl rfl) q2 _
                                                      (Tropic.spot_intro q5 q16 1 q2 19 rfl rfl) (@Tropic.Op.subRow q5 q2 _)))
                                                    have q54 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q16 _ (@Tropic.Lin.radd q5 q16 q14 _ (Tropic.spot_intro q5 q16 8 q14 19 rfl rfl) qi1 _
                                                      (Tropic.spot_intro q5 q16 9 qi1 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 10 _ 19 rfl rfl) (@Tropic.Op.subRow q5 _ qi1))) _ (@Tropic.Lin.radd q5 q16 _ _
                                                      (@Tropic.spot_intro q5 q16 14 _ 19 rfl rfl) q15 _ (@Tropic.spot_intro q5 q16 13 q15 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 10 _ 19 rfl rfl) (@Tropic.Op.subRow q5 _ q15))
                                                    have q55 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q16 _ (@Tropic.Lin.radd q5 q16 q15 _ (@Tropic.spot_intro q5 q16 13 q15 19 rfl rfl) qi1 _
                                                      (Tropic.spot_intro q5 q16 9 qi1 19 rfl rfl) _ _ q25 (@Tropic.Op.negRow q5 qi1))) _ q54
                                                    have q56 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ q25 (Tropic.Step.of_zero _ _ true q26)
                                                    have q57 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q55) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) q56
                                                    have q60 := Tropic.spot_intro q5 q16 14 (Tropic.Op.sub q5 |qi1| q15) 19 rfl rfl
                                                    have q75 := Tropic.spot_intro q5 q16 12 (Tropic.Op.sub q5 q2 (|qi1| + |qi2|)) 19 rfl rfl
                                                    have q76 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 (|qi1| + |qi2|))) (Tropic.Op.leSub q5 q2 (|qi1| + |qi2|)) (And.right (htail_bounds qi1 qi2))
                                                    have q97 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 19 2)))))) 19 rfl rfl
                                                    have q99 := fun (q1 : ¬Scale.Mod g q2) => have q21 := (fun (q3 : Tropic.Cmp q5 q6 q2 qi2) => have q11 := (Tropic.Step.cmp_link _ _ _ _ q3 (Tropic.Step.cmp_z q5 (v g) q2 q8 q1) :);
                                                      have q17 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 0 qi2 19 rfl rfl) _ _ (Tropic.spot_intro q5 q16 3 q8 19 rfl rfl) m q11 (Tropic.Mag.rootMark q5 (v g)) :);
                                                      have q18 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 1 q2 19 rfl rfl) _ _ (Tropic.spot_intro q5 q16 0 qi2 19 rfl rfl) q3 (Tropic.Step.cmp_z q5 (v g) q2 q8 q1)
                                                      (Tropic.Mag.twoMark q5 (v g)) :); have q20 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 3 q8 19 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q2 19 rfl rfl) q1 q10 _
                                                      (Tropic.Mag.plus _ _ _ _ q17 _ q18) q19 :); (Tropic.Mag.finish _ _ q20 :) :); have q38 := (fun (q33 : Tropic.Promo q5 true q2 qi1) => have q34 := (Tropic.Step.cmp_link _ q6 _ _
                                                      (Tropic.Step.promo_cmp _ _ _ _ q33) (Tropic.Step.cmp_z q5 (v g) q2 q8 q1) :); have q35 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 9 qi1 19 rfl rfl) _ _
                                                      (Tropic.spot_intro q5 q16 3 q8 19 rfl rfl) s q34 (Tropic.Mag.rootMark q5 (v g)) :); have q36 := (Tropic.Mag.weak _ _ _ q6 _ _ (Tropic.spot_intro q5 q16 1 q2 19 rfl rfl) _ _
                                                      (Tropic.spot_intro q5 q16 9 qi1 19 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q33) (Tropic.Step.cmp_z q5 (v g) q2 q8 q1) (Tropic.Mag.twoMark q5 (v g)) :);
                                                      have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 3 q8 19 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q2 19 rfl rfl) q1 q10 _ (Tropic.Mag.plus _ _ _ _ q35 _ q36)
                                                      (@Tropic.checked q5 q16 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q37 :) :); have q39 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q16 9 qi1 19 rfl rfl) q38 :);
                                                      have q45 := (fun (q40 : Tropic.Promo q5 true q2 qi2) => have q41 := (Tropic.Step.cmp_link _ q6 _ _ (Tropic.Step.promo_cmp _ _ _ _ q40) (Tropic.Step.cmp_z q5 (v g) q2 q8 q1) :);
                                                      have q42 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 0 qi2 19 rfl rfl) _ _ (Tropic.spot_intro q5 q16 3 q8 19 rfl rfl) m q41 (Tropic.Mag.rootMark q5 (v g)) :);
                                                      have q43 := (Tropic.Mag.weak _ _ _ q6 _ _ (Tropic.spot_intro q5 q16 1 q2 19 rfl rfl) _ _ (Tropic.spot_intro q5 q16 0 qi2 19 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q40)
                                                      (Tropic.Step.cmp_z q5 (v g) q2 q8 q1) (Tropic.Mag.twoMark q5 (v g)) :); have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 3 q8 19 rfl rfl) _ _
                                                      (Tropic.spot_intro q5 q16 1 q2 19 rfl rfl) q1 q10 _ (Tropic.Mag.plus _ _ _ _ q42 _ q43) q19 :); (Tropic.Mag.finish _ _ q44 :) :); have q46 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                      (Tropic.spot_intro q5 q16 0 qi2 19 rfl rfl) q45 :); have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) q39 (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 19 0))) q46 :); have q48 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q2 _ q32) _ q47 :); have q52 := (fun (q50 : Tropic.Cmp q5 q6 q2 qi1) =>
                                                      have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 3 q8 19 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q2 19 rfl rfl) q1 q10 _ (@Tropic.Mag.plus q5 q16 _ _
                                                      (@Tropic.Mag.weak q5 q16 _ _ qi1 _ (Tropic.spot_intro q5 q16 9 qi1 19 rfl rfl) q8 _ (Tropic.spot_intro q5 q16 3 q8 19 rfl rfl) s (@Tropic.Step.cmp_link q5 q6 q2 qi1 q50
                                                      (Tropic.Step.cmp_z q5 (v g) q2 q8 q1)) (Tropic.Mag.rootMark q5 (v g))) _ (@Tropic.Mag.weak q5 q16 _ q6 q2 _ (Tropic.spot_intro q5 q16 1 q2 19 rfl rfl) qi1 _
                                                      (Tropic.spot_intro q5 q16 9 qi1 19 rfl rfl) q50 (Tropic.Step.cmp_z q5 (v g) q2 q8 q1) (Tropic.Mag.twoMark q5 (v g)))) (@Tropic.checked q5 q16 _ 19 rfl rfl) :);
                                                      (Tropic.Mag.finish _ _ q51 :) :); have q72 := (fun (q49 : Tropic.Cmp q5 q6 q2 q14) => have q61 := (Tropic.Step.cmp_link _ _ _ _ q49 (Tropic.Step.cmp_z q5 (v g) q2 q8 q1) :);
                                                      have q62 := (Tropic.Step.of_zero _ (Tropic.Op.sub q5 |qi1| q15) true (Tropic.Op.maxComp q5 qi1 q15 q61) :); have q67 := (fun (q64 : Tropic.Good q5 true true q14) =>
                                                      have q65 := (Tropic.Step.sign_zero _ q14 (Tropic.Op.maxX q5 qi1 q15) q64 :); (Tropic.Step.cmp_link _ _ _ _ q49 (Tropic.Step.cmp_z q5 (v g) q2 q8 q1) q65 :) :); have q69 := (fun
                                                      (q53 : ¬Tropic.Promo q5 false q14 qi1) => have q58 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q16 9 qi1 19 rfl rfl) q53 :); have q59 := (Tropic.Lin.times _ _ _ _
                                                      (Tropic.Pack.spot (Nat.pow 19 9)) q58 2 :); have q63 := (Tropic.Lin.plus _ _ _ _ _ q59 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14)))
                                                      (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q60 q62) :); (Tropic.Lin.finish q5 q16 true q14 true (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.spot_intro q5 q16 8 q14 19 rfl rfl) (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 13)) (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 9)))
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 14)) (Tropic.Pack.spot (Nat.pow 19 13))) (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 19 10)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 9)) 2) (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 19 14))))) (Tropic.Lin.plus _ _ _ _ _ q57 _ q63) 0 (@Tropic.checked q5 q16 _ 19 rfl rfl) q67 :) :); have q70 := (Tropic.Step.promo_cmp _ _ _ _
                                                      (Classical.byContradiction q69) :); have q71 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 9 qi1 19 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q2 19 rfl rfl) q52
                                                      (Tropic.Step.cmp_link _ q6 _ _ q70 q61) _ (@Tropic.Mag.plus q5 q16 q6 _ (@Tropic.Mag.weak q5 q16 q6 q6 q2 _ (Tropic.spot_intro q5 q16 1 q2 19 rfl rfl) q14 _
                                                      (Tropic.spot_intro q5 q16 8 q14 19 rfl rfl) q49 (Tropic.Step.cmp_z q5 (v g) q2 q8 q1) (@Tropic.Mag.rootMark q5 q6)) _ (@Tropic.Mag.weak q5 q16 q6 q6 q14 _
                                                      (Tropic.spot_intro q5 q16 8 q14 19 rfl rfl) qi1 _ (Tropic.spot_intro q5 q16 9 qi1 19 rfl rfl) q70 q61 (@Tropic.Mag.rootMark q5 q6))) (@Tropic.checked q5 q16 _ 19 rfl rfl) :);
                                                      (Tropic.Mag.finish _ _ q71 :) :); have q73 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q16 8 q14 19 rfl rfl) q72 :); have q81 := (fun
                                                      (q79 : Tropic.Good q5 true true q2) => have q80 := (Tropic.Step.sign_zero q5 q2 (And.left (htail_bounds qi1 qi2)) q79 :); (Tropic.Step.cmp_z q5 (v g) q2 q8 q1 q80 :) :); have q83 := (fun
                                                      (q31 : ¬Tropic.Cmp q5 q6 q2 q12) => have q74 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q16 2 q12 19 rfl rfl) q31 :); have q77 := (Tropic.Lin.plus _ _ _ _
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) q74 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q75 q76) :);
                                                      have q78 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) q73 _ q77 :); (Tropic.Lin.finish q5 q16 true q2 true (Tropic.Pack.spot (Nat.pow 19 1))
                                                      (Tropic.spot_intro q5 q16 1 q2 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8))
                                                      (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot
                                                      (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.spot
                                                      (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.Pack.spot (Nat.pow 19 11)))
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))))
                                                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 19 12)))))) (Tropic.Lin.plus _ _ _ _ _ q48 _ q78) 0 (@Tropic.checked q5 q16 _ 19 rfl rfl) q81 :) :); have q84 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q83)
                                                      (Tropic.Step.cmp_z q5 (v g) q2 q8 q1) :); have q85 := (Tropic.Step.of_zero _ (Tropic.Op.sub q5 |qi2| q13) true (Tropic.Op.maxComp q5 qi2 q13 q84) :);
                                                      have q86 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ (@Tropic.spot_intro q5 q16 7 _ 19 rfl rfl) q85 :); have q91 := (fun (q88 : Tropic.Good q5 true true q12) =>
                                                      have q89 := (Tropic.Step.sign_zero _ q12 (Tropic.Op.maxX q5 qi2 q13) q88 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q83) (Tropic.Step.cmp_z q5
                                                      (v g) q2 q8 q1) q89 :) :); have q93 := (fun (q22 : ¬Tropic.Promo q5 false q12 qi2) => have q29 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q16 0 qi2 19 rfl rfl) q22 :);
                                                      have q30 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 0)) q29 2 :); have q87 := (Tropic.Lin.plus _ _ _ _ _ q30 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) q86 :);
                                                      (Tropic.Lin.finish q5 q16 true q12 true (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.spot_intro q5 q16 2 q12 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                      (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))))
                                                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 19 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))))
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 0)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))))
                                                      (Tropic.Lin.plus _ _ _ _ _ q28 _ q87) 0 (@Tropic.checked q5 q16 _ 19 rfl rfl) q91 :) :); have q94 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q93) :);
                                                      have q95 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 1 q2 19 rfl rfl) _ _ (Tropic.spot_intro q5 q16 2 q12 19 rfl rfl) (Classical.byContradiction q83) (Tropic.Step.cmp_z q5
                                                      (v g) q2 q8 q1) (Tropic.Mag.rootMark q5 q6) :); have q96 := (Tropic.Mag.weak _ _ _ q6 _ _ (Tropic.spot_intro q5 q16 2 q12 19 rfl rfl) _ _
                                                      (Tropic.spot_intro q5 q16 0 qi2 19 rfl rfl) q94 q84 (Tropic.Mag.rootMark q5 q6) :); have q98 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 0 qi2 19 rfl rfl) _ _
                                                      (Tropic.spot_intro q5 q16 1 q2 19 rfl rfl) q21 (Tropic.Step.cmp_link _ q6 _ _ q94 q84) _ (Tropic.Mag.plus _ _ _ _ q95 _ q96) q97 :); (Tropic.Mag.finish _ _ q98 :)
                                                    exact Classical.byContradiction q99),res_tail s m⟩

theorem rtail_nonneg : 0 ≤ rtail σ a := by (set_option backward.isDefEq.respectTransparency false in
                                            have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                            let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                            let q5 := R.val (rtail σ a)
                                            let q6 := q5 - htail (R.val σ) (R.val a)
                                            have q7 := Tropic.Op.subRow q4 q5 (htail (R.val σ) (R.val a))
                                            let q8 := Tropic.Step.one q4
                                            let q9 := @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (@R.val g 0) q5
                                            let q10 : (Tropic.Basis q4) := { base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q8) fun h => q9)) (Tropic.fork q4 3 (fun h => q5) (Tropic.fork q4 4
                                              (fun h => htail (R.val σ) (R.val a)) fun h => Tropic.Step.zero q4)) }
                                            have q11 := Tropic.spot_intro q4 q10 4 (htail (R.val σ) (R.val a)) 9 rfl rfl
                                            have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q10 0 q6 9 rfl rfl) _ _ q11 _ _ (Tropic.spot_intro q4 q10 3 q5 9 rfl rfl) q7
                                            have q13 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzNeg _ _ _ q12)
                                            have q14 := Tropic.Lin.ofGood _ _ true q5 false _ _ q11 (@And.left _ _ (@htail_bounds _ _))
                                            let q25 := Tropic.Step.two q4
                                            have q27 := Iff.refl (@Not (@Eq (Obj.El (fixed ℝ)) (@R.val g 0) q5))
                                            have q35 := @Iff.mp _ (¬Tropic.Cmp q4 (v g) q8 q6) (@Iff.refl _) (@val_rtail g σ a)
                                            have q39 := Tropic.Lin.ofZero _ _ false q9 _ (@Tropic.Lin.rzNeg q4 q10 _ (@Tropic.Lin.radd q4 q10 q9 _ (Tropic.spot_intro q4 q10 2 q9 9 rfl rfl) q5 _ (Tropic.spot_intro q4 q10 3 q5 9 rfl rfl) _ _
                                              (@Tropic.spot_intro q4 q10 5 _ 9 rfl rfl) (@Tropic.Op.subRow q4 _ q5)))
                                            have q40 := Tropic.spot_intro q4 q10 5 (Tropic.Step.zero q4) 9 rfl rfl
                                            have q48 := Tropic.checked q4 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))))) 9 rfl rfl
                                            have q50 := fun (q1 : ¬0 ≤ rtail σ a) => have q18 := (fun (q17 : Tropic.Good q4 true false q5) => q1 (@Iff.mpr _ _ (@RTrop.le g _ _) q17) :); have q20 := (fun
                                              (q2 : ¬Tropic.Promo q4 false q5 q6) => have q15 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q10 0 q6 9 rfl rfl) q2 :); have q16 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                              (Nat.pow 9 4)) q14 (Tropic.Pack.spot (Nat.pow 9 0)) q15 :); (Tropic.Lin.finish q4 q10 true q5 false (Tropic.Pack.spot (Nat.pow 9 3)) (@Tropic.spot_intro q4 _ 3 q5 9 rfl rfl) (Tropic.Pack.plus
                                              (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))))) (Tropic.Pack.plus
                                              (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Lin.plus _ _ _ _ _ q13 _ q16) 0 (@Tropic.checked q4 q10 _ 9 rfl rfl) q18 :) :);
                                              have q21 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q20) :); have q24 := (fun (q22 : Tropic.Good q4 false false q5) => have q23 := (@Iff.mpr _ (Tropic.Good q4 true false q5)
                                              (@RTrop.le g 0 (rtail σ a)) (Tropic.Step.of_zero q4 q5 false q22) :); (q1 q23 :) :); have q31 := (fun (q28 : @Eq (Obj.El (fixed ℝ)) (@R.val g 0) q5) =>
                                              have q29 := (Tropic.Step.of_zero q4 q5 false (@Iff.mp _ _ (@Tropic.Op.eqZero q4 q5) q28) :); have q30 := (@Iff.mpr _ (Tropic.Good q4 true false q5) (@RTrop.le g 0 (rtail σ a)) q29 :);
                                              (q1 q30 :) :); have q32 := (Tropic.Op.impApp _ _ (@R.gap g 0 (rtail σ a)) (Iff.mpr q27 q31) :); have q34 := (fun (q26 : ¬Tropic.Cmp q4 (v g) q8 q9) => @Iff.mp _ (¬¬Grow (v g) 1 q9)
                                              (@Iff.refl _) q32 (@Iff.mpr _ _ (@Iff.refl _) q26) :); have q36 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q10 1 q8 9 rfl rfl) _ _ (Tropic.spot_intro q4 q10 2 q9 9 rfl rfl)
                                              (Classical.byContradiction q34) (Tropic.Step.cmp_z _ _ _ _ q35) (Tropic.Mag.rootMark q4 (v g)) :); have q37 := (Tropic.Mag.weak _ _ _ q25 _ _ (Tropic.spot_intro q4 q10 3 q5 9 rfl rfl) _ _
                                              (Tropic.spot_intro q4 q10 0 q6 9 rfl rfl) q21 q24 (Tropic.Mag.twoMark q4 (v g)) :); have q43 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) (Tropic.Step.cmp_z _ _ _ _ q35) :);
                                              have q45 := (fun (q38 : ¬Tropic.Cmp q4 q25 q9 q5) => have q41 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q10 3 q5 9 rfl rfl) q38 :); have q42 := (Tropic.Lin.plus _ _ _ _
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Lin.ofGood _ _ false q9 true _ _ q40 rfl) (Tropic.Pack.spot (Nat.pow 9 3)) q41 :); (Tropic.Lin.finish q4 q10 false q9 true
                                              (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.spot_intro q4 q10 2 q9 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2))
                                              (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Pack.spot (Nat.pow 9 3))))
                                              (Tropic.Lin.plus _ _ _ _ _ q39 _ q42) 0 (@Tropic.checked q4 q10 _ 9 rfl rfl) q43 :) :); have q46 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q10 2 q9 9 rfl rfl) _ _
                                              (Tropic.spot_intro q4 q10 3 q5 9 rfl rfl) (Classical.byContradiction q45) q43 (Tropic.Mag.twoMark q4 (v g)) :); have q47 := (Tropic.Mag.plus _ _ _ _ q36 _ (Tropic.Mag.plus _ _ _ _ q37 _ q46) :);
                                              have q49 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q10 0 q6 9 rfl rfl) _ _ (Tropic.spot_intro q4 q10 1 q8 9 rfl rfl) q35 (Tropic.Step.cmp_link _ q25 _ _ q21 q24) _ q47 q48 :);
                                              (Tropic.Mag.finish _ _ q49 :)
                                            exact Classical.byContradiction q50)

theorem rtail_le : rtail σ a ≤ |σ| + |a| := by (set_option backward.isDefEq.respectTransparency false in
                                                let q2 := |σ| + |a|
                                                have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                let q6 := R.val (rtail σ a)
                                                let q7 := R.val |σ| + R.val |a|
                                                let q8 := Tropic.Op.sub q5 q6 q7
                                                let q9 := htail (R.val σ) (R.val a)
                                                let q10 := q6 - q9
                                                let q11 := Tropic.Step.one q5
                                                let q12 := Tropic.Op.sub q5 q9 q7
                                                let q13 : (Tropic.Basis q5) := { base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q10) (Tropic.fork q5 1 (fun h => q11) fun h => q8)) (Tropic.fork q5 4 (Tropic.fork q5 3
                                                  (fun h => q7) fun h => q6) (Tropic.fork q5 5 (fun h => q9) fun h => q12)) }
                                                have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q13 2 q8 13 rfl rfl) _ _ (Tropic.spot_intro q5 q13 3 q7 13 rfl rfl) _ _ (Tropic.spot_intro q5 q13 4 q6 13 rfl rfl)
                                                  (Tropic.Op.subRow q5 q6 q7)
                                                have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q13 0 q10 13 rfl rfl) _ _ (Tropic.spot_intro q5 q13 5 q9 13 rfl rfl) _ _ (Tropic.spot_intro q5 q13 4 q6 13 rfl rfl)
                                                  (Tropic.Op.subRow q5 q6 q9)
                                                have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q13 6 q12 13 rfl rfl) _ _ (Tropic.spot_intro q5 q13 3 q7 13 rfl rfl) _ _ (Tropic.spot_intro q5 q13 5 q9 13 rfl rfl)
                                                  (Tropic.Op.subRow q5 q9 q7)
                                                have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ (Tropic.Lin.rzPlus _ _ _ q15 _ q16)
                                                have q19 := @Iff.mp (q9 ≤ |R.val σ| + |R.val a|) (Tropic.Good q5 true true q12) (Tropic.Op.leSub q5 q9 q7) (@And.right _ _ (@htail_bounds _ _))
                                                have q20 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q5 q13 6 q12 13 rfl rfl) q19
                                                let q30 := R.val q2
                                                have q42 := @Iff.mp _ (¬Tropic.Cmp q5 (v g) q11 q10) (@Iff.refl _) (@val_rtail g σ a)
                                                have q45 := Tropic.checked q5 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap
                                                  (Tropic.Pack.spot (Nat.pow 13 2)))))) 13 rfl rfl
                                                have q47 := fun (q1 : ¬rtail σ a ≤ q2) => have q25 := (fun (q23 : Tropic.Good q5 true true q8) => q1 (@Iff.mpr _ _ (@RTrop.le g _ q2) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q6 q7) q23)) :);
                                                  have q27 := (fun (q3 : ¬Tropic.Promo q5 true q8 q10) => have q18 := (Tropic.Lin.ofNotPromo q5 q13 q8 true q10 (Tropic.Pack.spot (Nat.pow 13 0))
                                                  (Tropic.spot_intro q5 q13 0 q10 13 rfl rfl) q3 :); have q21 := (Tropic.Lin.plus q5 q13 true q8 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q18 (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 13 6))) q20 :); have q22 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q17) _ q21 :); (Tropic.Lin.finish q5 q13 true q8 true (Tropic.Pack.spot (Nat.pow 13 2))
                                                  (@Tropic.spot_intro q5 _ 2 q8 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot
                                                  (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot
                                                  (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 3)))
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))) q22 0
                                                  (@Tropic.checked q5 q13 _ 13 rfl rfl) q25 :) :); have q28 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q27) :); have q32 := (fun (q29 : Tropic.Good q5 false false q8) =>
                                                  have q31 := (@Iff.mpr (q6 ≤ q30) (Tropic.Good q5 true true q8) (Tropic.Op.leSub q5 q6 q7) (Tropic.Step.of_zero _ _ true q29) :); (q1 (Iff.mpr (@RTrop.le g (rtail σ a) q2) q31) :) :);
                                                  have q33 := (Tropic.Step.cmp_link _ (Tropic.Step.two q5) _ _ q28 q32 :); have q38 := (fun (q35 : q6 = q30) => have q36 := (@Iff.mp (q6 = q30) (Tropic.Good q5 false false q8)
                                                  (Tropic.Op.eqSub q5 q6 q7) q35 :); have q37 := (@Iff.mpr (q6 ≤ q30) (Tropic.Good q5 true true q8) (Tropic.Op.leSub q5 q6 q7) (Tropic.Step.of_zero _ _ true q36) :); (q1 (Iff.mpr (@RTrop.le g
                                                  (rtail σ a) q2) q37) :) :); have q39 := (Tropic.Op.impApp _ _ (@R.gap g (rtail σ a) q2) (Iff.mpr (@Iff.refl _) q38) :); have q41 := (fun (q34 : ¬Tropic.Cmp q5 (v g) q11 q8) => @Iff.mp _
                                                  (¬¬Grow (v g) 1 (q6 - q30)) (@Iff.refl _) q39 (@Iff.mpr _ _ (@Iff.refl _) q34) :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 1 q11 13 rfl rfl) _ _
                                                  (Tropic.spot_intro q5 q13 2 q8 13 rfl rfl) (Classical.byContradiction q41) (Tropic.Step.cmp_z _ _ _ _ q42) (Tropic.Mag.rootMark q5 (v g)) :); have q44 := (Tropic.Mag.weak _ _ _
                                                  (Tropic.Step.two q5) _ _ (Tropic.spot_intro q5 q13 2 q8 13 rfl rfl) _ _ (Tropic.spot_intro q5 q13 0 q10 13 rfl rfl) q28 q32 (Tropic.Mag.twoMark q5 (v g)) :);
                                                  have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q13 0 q10 13 rfl rfl) _ _ (Tropic.spot_intro q5 q13 1 q11 13 rfl rfl) q42 q33 _ (Tropic.Mag.plus _ _ _ _ q43 _ q44) q45 :);
                                                  (Tropic.Mag.finish _ _ q46 :)
                                                exact Classical.byContradiction q47)

theorem rtail_lip : |rtail σ a - rtail τ b| ≤ |σ-τ| + |a-b| := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := |rtail σ a - rtail τ b|
   let q3 := |σ - τ| + |a - b|
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := |R.val (rtail σ a - rtail τ b)|
   let q8 := R.val |σ - τ| + R.val |a - b|
   let q9 := Tropic.Op.sub q6 q7 q8
   let q10 := R.val (rtail τ b)
   let q11 := htail (R.val τ) (R.val b)
   let q12 := q10 - q11
   let q13 := R.val (rtail σ a)
   let q14 := q13 - q10
   let q15 := Tropic.Op.neg q6 q14
   let q16 := |htail (R.val σ) (R.val a) - q11|
   let q17 := Tropic.Op.sub q6 q16 q8
   let q18 := q13 - htail (R.val σ) (R.val a)
   let q19 := Tropic.Op.sub q6 q7 q14
   let q20 := Tropic.Step.one q6
   let q21 : (Tropic.Basis q6) := { base := 37, env := Tropic.fork q6 9 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q14) fun h => q10) (Tropic.fork q6 2 (fun h => q13) (Tropic.fork q6 3 (fun h => q15) fun h =>
                                      Tropic.Step.zero q6))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => Tropic.Op.sub q6 q7 q15) fun h => q7) (Tropic.fork q6 7 (fun h => q9) (Tropic.fork q6 8 (fun h => q8) fun h => htail (R.val σ)
                                      (R.val a) - q11)))) (Tropic.fork q6 14 (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => q11) fun h => htail (R.val σ) (R.val a)) (Tropic.fork q6 12 (fun h => Tropic.Op.neg q6 (htail (R.val σ)
     (R.val a) - q11)) (Tropic.fork q6 13 (fun h => Tropic.Op.sub q6 q16 (Tropic.Op.neg q6 (htail (R.val σ) (R.val a) - q11))) fun h => q16))) (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => q17) (Tropic.fork q6 16 (fun h => q18) fun h =>
     q12)) (Tropic.fork q6 18 (fun h => q19) (Tropic.fork q6 19 (fun h => Tropic.Op.sub q6 q16 (htail (R.val σ) (R.val a) - q11)) fun h => q20)))) }
   have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q21 0 q14 37 rfl rfl) _ _ (Tropic.spot_intro q6 q21 1 q10 37 rfl rfl) _ _ (Tropic.spot_intro q6 q21 2 q13 37 rfl rfl) (Tropic.Op.subRow q6 q13 q10)
   have q23 := Tropic.spot_intro q6 q21 4 (Tropic.Step.zero q6) 37 rfl rfl
   have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q21 3 q15 37 rfl rfl) _ _ (Tropic.spot_intro q6 q21 0 q14 37 rfl rfl) _ _ q23 (Tropic.Op.negRow q6 q14)
   have q25 := Tropic.Lin.rzPlus _ _ _ q22 _ (Tropic.Lin.rzNeg _ _ _ q24)
   have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q21 _ (@Tropic.Lin.radd q6 q21 q9 _ (@Tropic.spot_intro q6 q21 7 q9 37 rfl rfl) q8 _ (@Tropic.spot_intro q6 q21 8 q8 37 rfl rfl) q7 _ (@Tropic.spot_intro q6 q21 6 q7 37 rfl rfl)
     (@Tropic.Op.subRow q6 q7 q8))) _ (@Tropic.Lin.rzNeg q6 q21 _ (@Tropic.Lin.radd q6 q21 _ _ (@Tropic.spot_intro q6 q21 9 _ 37 rfl rfl) q11 _ (@Tropic.spot_intro q6 q21 10 q11 37 rfl rfl) _ _ (@Tropic.spot_intro q6 q21 11 _ 37 rfl rfl)
     (@Tropic.Op.subRow q6 _ q11)))
   have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q21 _ _ (@Tropic.spot_intro q6 q21 5 _ 37 rfl rfl) q15 _ (Tropic.spot_intro q6 q21 3 q15 37 rfl rfl) q7 _ (@Tropic.spot_intro q6 q21 6 q7 37 rfl rfl)
     (@Tropic.Op.subRow q6 q7 q15)) _ q26
   have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q21 _ _ (@Tropic.spot_intro q6 q21 12 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q6 q21 9 _ 37 rfl rfl) _ _ q23 (@Tropic.Op.negRow q6 _)) _ (@Tropic.Lin.rzNeg q6 q21 _
     (@Tropic.Lin.radd q6 q21 _ _ (@Tropic.spot_intro q6 q21 13 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q6 q21 12 _ 37 rfl rfl) q16 _ (@Tropic.spot_intro q6 q21 14 q16 37 rfl rfl) (@Tropic.Op.subRow q6 q16 _)))
   have q29 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q21 15 q17 37 rfl rfl) _ _ (Tropic.spot_intro q6 q21 8 q8 37 rfl rfl) _ _ (Tropic.spot_intro q6 q21 14 q16 37 rfl rfl) (Tropic.Op.subRow q6 q16 q8)
   have q30 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q21 17 q12 37 rfl rfl) _ _ (Tropic.spot_intro q6 q21 10 q11 37 rfl rfl) _ _ (Tropic.spot_intro q6 q21 1 q10 37 rfl rfl) (Tropic.Op.subRow q6 q10 q11)
   have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q21 _ (@Tropic.Lin.radd q6 q21 q18 _ (@Tropic.spot_intro q6 q21 16 q18 37 rfl rfl) _ _ (@Tropic.spot_intro q6 q21 11 _ 37 rfl rfl) q13 _
     (Tropic.spot_intro q6 q21 2 q13 37 rfl rfl) (@Tropic.Op.subRow q6 q13 _))) _ q30
   have q32 := Tropic.Lin.rzPlus _ _ _ q28 _ (Tropic.Lin.rzPlus _ _ _ q29 _ q31)
   have q33 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q25 _ q27) _ q32
   have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q21 _ (@Tropic.Lin.radd q6 q21 q9 _ (Tropic.spot_intro q6 q21 7 q9 37 rfl rfl) q8 _ (Tropic.spot_intro q6 q21 8 q8 37 rfl rfl) q7 _ (@Tropic.spot_intro q6 q21 6 q7 37 rfl rfl)
     (@Tropic.Op.subRow q6 q7 q8))) _ (@Tropic.Lin.radd q6 q21 _ _ (@Tropic.spot_intro q6 q21 9 _ 37 rfl rfl) q11 _ (Tropic.spot_intro q6 q21 10 q11 37 rfl rfl) _ _ (@Tropic.spot_intro q6 q21 11 _ 37 rfl rfl) (@Tropic.Op.subRow q6 _ q11))
   have q36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q6 q21 _ (@Tropic.Lin.rzNeg q6 q21 _ q22) _ (@Tropic.Lin.radd q6 q21 q19 _ (@Tropic.spot_intro q6 q21 18 q19 37 rfl rfl) q14 _ (Tropic.spot_intro q6 q21 0 q14 37 rfl rfl) q7 _
     (@Tropic.spot_intro q6 q21 6 q7 37 rfl rfl) (@Tropic.Op.subRow q6 q7 q14))) _ q35
   have q37 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q21 _ (@Tropic.Lin.radd q6 q21 _ _ (@Tropic.spot_intro q6 q21 19 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q6 q21 9 _ 37 rfl rfl) q16 _ (Tropic.spot_intro q6 q21 14 q16 37 rfl rfl)
     (@Tropic.Op.subRow q6 q16 _))) _ q29
   have q38 := Tropic.Lin.rzPlus _ _ _ q37 _ (@Tropic.Lin.rzPlus q6 q21 _ (@Tropic.Lin.radd q6 q21 q18 _ (@Tropic.spot_intro q6 q21 16 q18 37 rfl rfl) _ _ (@Tropic.spot_intro q6 q21 11 _ 37 rfl rfl) q13 _
     (Tropic.spot_intro q6 q21 2 q13 37 rfl rfl) (@Tropic.Op.subRow q6 q13 _)) _ (@Tropic.Lin.rzNeg q6 q21 _ q30))
   have q39 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q36 _ q38)
   have q41 := Tropic.Lin.ofGood _ _ true q9 false _ _ (@Tropic.spot_intro q6 q21 19 _ 37 rfl rfl) (@Tropic.Op.maxX q6 _ _)
   have q43 := htail_lip (R.val σ) (R.val a) (R.val τ) (R.val b)
   have q44 := @Iff.mp (q16 ≤ |R.val σ - R.val τ| + |R.val a - R.val b|) (Tropic.Good q6 true true q17) (Tropic.Op.leSub q6 q16 q8) q43
   have q45 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q6 q21 15 q17 37 rfl rfl) q44
   let q48 := R.val q2
   let q49 := R.val q3
   let q52 := Tropic.Step.two q6
   have q62 := @Iff.mp _ (¬Tropic.Cmp q6 (v g) q20 q12) (@Iff.refl _) (@val_rtail g τ b)
   have q83 := Tropic.Lin.ofGood _ _ true q9 false _ _ (@Tropic.spot_intro q6 q21 13 _ 37 rfl rfl) (@Tropic.Op.maxY q6 _ _)
   have q98 := Tropic.checked q6 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 17)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 20)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 7)))))) 37 rfl rfl
   have q100 := fun (q1 : ¬q2 ≤ q3) => have q51 := (fun (q47 : Tropic.Good q6 false false q9) => have q50 := (@Iff.mpr (q48 ≤ q49) (Tropic.Good q6 true true q9) (Tropic.Op.leSub q6 q7 q8) (Tropic.Step.of_zero _ _ true q47) :); (q1 (Iff.mpr
     (@RTrop.le g q2 q3) q50) :) :); have q58 := (fun (q55 : q48 = q49) => have q56 := (@Iff.mp (q48 = q49) (Tropic.Good q6 false false q9) (Tropic.Op.eqSub q6 q7 q8) q55 :); have q57 := (@Iff.mpr (q48 ≤ q49) (Tropic.Good q6 true true q9)
     (Tropic.Op.leSub q6 q7 q8) (Tropic.Step.of_zero _ _ true q56) :); (q1 (Iff.mpr (@RTrop.le g q2 q3) q57) :) :); have q59 := (Tropic.Op.impApp _ _ (@R.gap g q2 q3) (Iff.mpr (@Iff.refl _) q58) :); have q61 := (fun (q54 : ¬Tropic.Cmp q6
     (v g) q20 q9) => @Iff.mp _ (¬¬Grow (v g) 1 (q48 - q49)) (@Iff.refl _) q59 (@Iff.mpr _ _ (@Iff.refl _) q54) :); have q63 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q21 20 q20 37 rfl rfl) _ _
     (Tropic.spot_intro q6 q21 7 q9 37 rfl rfl) (Classical.byContradiction q61) (Tropic.Step.cmp_z _ _ _ _ q62) (Tropic.Mag.rootMark q6 (v g)) :); have q66 := (fun (q46 : Tropic.Promo q6 true q9 q18) =>
     have q53 := (Tropic.Step.cmp_link _ q52 _ _ (Tropic.Step.promo_cmp _ _ _ _ q46) q51 :); have q64 := (Tropic.Mag.weak _ _ _ q52 _ _ (Tropic.spot_intro q6 q21 7 q9 37 rfl rfl) _ _ (Tropic.spot_intro q6 q21 16 q18 37 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q46) q51 (Tropic.Mag.twoMark q6 (v g)) :); have q65 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q21 16 q18 37 rfl rfl) _ _ (Tropic.spot_intro q6 q21 20 q20 37 rfl rfl) (@Iff.mp _ _
     (@Iff.refl _) (@val_rtail g σ a)) q53 _ (Tropic.Mag.plus _ _ _ _ q63 _ q64) (@Tropic.checked q6 q21 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ q65 :) :); have q67 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q6 q21 16 q18 37 rfl rfl) q66 :); have q71 := (fun (q68 : Tropic.Promo q6 false q9 q12) => have q69 := (Tropic.Step.cmp_link _ q52 _ _ (Tropic.Step.promo_cmp _ _ _ _ q68) q51 :);
     have q70 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q21 17 q12 37 rfl rfl) _ _ (Tropic.spot_intro q6 q21 20 q20 37 rfl rfl) q62 q69 _ (@Tropic.Mag.plus q6 q21 _ _ q63 _ (@Tropic.Mag.weak q6 q21 _ q52 q9 _
     (Tropic.spot_intro q6 q21 7 q9 37 rfl rfl) q12 _ (Tropic.spot_intro q6 q21 17 q12 37 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q68) q51 (Tropic.Mag.twoMark q6 (v g)))) (@Tropic.checked q6 q21 _ 37 rfl rfl) :);
     (Tropic.Mag.finish _ _ q70 :) :); have q72 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q21 17 q12 37 rfl rfl) q71 :); have q73 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 16))) q67
     (Tropic.Pack.spot (Nat.pow 37 17)) q72 :); have q74 := (Tropic.Lin.plus q6 q21 true q9 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15))) q45 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 16))) (Tropic.Pack.spot
     (Nat.pow 37 17))) q73 :); have q78 := (fun (q76 : Tropic.Good q6 true true q9) => q1 (@Iff.mpr _ _ (@RTrop.le g q2 q3) (@Iff.mpr _ _ (Tropic.Op.leSub q6 q7 q8) q76)) :); have q80 := (fun (q34 : Tropic.Good q6 false false q19) =>
     have q40 := (Tropic.Lin.ofGood q6 q21 true q9 true q19 (Tropic.Pack.spot (Nat.pow 37 18)) (Tropic.spot_intro q6 q21 18 q19 37 rfl rfl) (Tropic.Step.of_zero _ _ true q34) :); have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 18))) q40 (Tropic.Pack.spot (Nat.pow 37 19)) q41 :); have q75 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q39 _ q42) _ q74 :); (Tropic.Lin.finish q6 q21 true q9 true (Tropic.Pack.spot
     (Nat.pow 37 7)) (Tropic.spot_intro q6 q21 7 q9 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 37 0)) (Tropic.Pack.spot (Nat.pow 37 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 18)) (Tropic.Pack.spot (Nat.pow 37 0))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.Pack.spot (Nat.pow 37 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 9)) (Tropic.Pack.spot (Nat.pow 37 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 11)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 19)) (Tropic.Pack.spot (Nat.pow 37 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 15)) (Tropic.Pack.spot
     (Nat.pow 37 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 16)) (Tropic.Pack.spot (Nat.pow 37 11))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 37 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 17)) (Tropic.Pack.spot (Nat.pow 37 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 1)))))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 18))) (Tropic.Pack.spot (Nat.pow 37 19)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 16)))
     (Tropic.Pack.spot (Nat.pow 37 17))))) q75 0 (@Tropic.checked q6 q21 _ 37 rfl rfl) q78 :) :); have q81 := (Tropic.Step.of_zero _ (Tropic.Op.sub q6 q7 q15) true (Tropic.Op.maxComp q6 q14 q15 q80) :);
     have q82 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (@Tropic.spot_intro q6 q21 5 _ 37 rfl rfl) q81 :); have q84 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 5))) q82 (Tropic.Pack.spot (Nat.pow 37 13)) q83 :);
     have q85 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q33) _ q84 :); have q89 := (fun (q86 : Tropic.Promo q6 false q9 q18) => have q87 := (Tropic.Step.cmp_link _ q52 _ _ (Tropic.Step.promo_cmp _ _ _ _ q86) q51 :);
     have q88 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q21 16 q18 37 rfl rfl) _ _ (Tropic.spot_intro q6 q21 20 q20 37 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@val_rtail g σ a)) q87 _ (@Tropic.Mag.plus q6 q21 _ _ q63 _
     (@Tropic.Mag.weak q6 q21 _ q52 q9 _ (Tropic.spot_intro q6 q21 7 q9 37 rfl rfl) q18 _ (Tropic.spot_intro q6 q21 16 q18 37 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q86) q51 (Tropic.Mag.twoMark q6 (v g))))
     (@Tropic.checked q6 q21 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ q88 :) :); have q90 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q21 16 q18 37 rfl rfl) q89 :); have q95 := (fun (q4 : ¬Tropic.Promo q6 true q9 q12) =>
     have q91 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q21 17 q12 37 rfl rfl) q4 :); have q92 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 16)) q90 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 37 17))) q91 :); have q93 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15))) q45 _ q92 :); (Tropic.Lin.finish q6 q21 true q9 true (Tropic.Pack.spot (Nat.pow 37 7))
     (@Tropic.spot_intro q6 _ 7 q9 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.spot
     (Nat.pow 37 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 3)) (Tropic.Pack.spot (Nat.pow 37 0))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 37 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 5)) (Tropic.Pack.spot (Nat.pow 37 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.Pack.spot (Nat.pow 37 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 37 9)) (Tropic.Pack.spot (Nat.pow 37 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 11)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 12)) (Tropic.Pack.spot
     (Nat.pow 37 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 13)) (Tropic.Pack.spot (Nat.pow 37 12))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 37 14)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 15)) (Tropic.Pack.spot (Nat.pow 37 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 14)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 16)) (Tropic.Pack.spot (Nat.pow 37 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 17))
     (Tropic.Pack.spot (Nat.pow 37 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 1)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 5))) (Tropic.Pack.spot (Nat.pow 37 13)))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 17)))))) (Tropic.Lin.plus _ _ _ _ _ q85 _ q93) 0
     (@Tropic.checked q6 q21 _ 37 rfl rfl) q78 :) :); have q96 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q95) :); have q97 := (Tropic.Mag.weak _ _ _ q52 _ _ (Tropic.spot_intro q6 q21 7 q9 37 rfl rfl) _ _
     (Tropic.spot_intro q6 q21 17 q12 37 rfl rfl) q96 q51 (Tropic.Mag.twoMark q6 (v g)) :); have q99 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q21 17 q12 37 rfl rfl) _ _ (Tropic.spot_intro q6 q21 20 q20 37 rfl rfl) q62
     (Tropic.Step.cmp_link _ q52 _ _ q96 q51) _ (Tropic.Mag.plus _ _ _ _ q63 _ q97) q98 :); (Tropic.Mag.finish _ _ q99 :)
   exact Classical.byContradiction q100)

theorem rtail_scale {t : g.R} (p : 0 ≤ t) :
    rtail (t*σ) (t*a) = t * rtail σ a := by
  unfold rtail
  rw [Scale.R.val_mul,Scale.R.val_mul, htail_scale _ _ (t:=t.val) p, Scale.res_mul (by (set_option backward.isDefEq.respectTransparency false in
                                                                                        have q2 := fun (q1 : ¬Scale.Mod g (R.val t)) => q1 (@R.mod g t)
                                                                                        exact Classical.byContradiction q2)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                                                  let q2 := htail (R.val σ) (R.val a)
                                                                                                                                  have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                                                  let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                                                                                  let q6 := Tropic.Step.two q5
                                                                                                                                  let q8 := Tropic.Step.one q5
                                                                                                                                  have q10 := fun (q7 : Tropic.Good q5 false false q8) => Tropic.Step.pos_one _
                                                                                                                                    (Tropic.Step.of_zero _ _ true q7)
                                                                                                                                  let q12 := Tropic.Op.sub q5 |R.val a| (R.val a)
                                                                                                                                  let q13 := Tropic.Op.neg q5 (R.val a)
                                                                                                                                  let q14 := Tropic.Op.sub q5 |R.val σ| (R.val σ)
                                                                                                                                  let q15 := Tropic.Op.neg q5 (R.val σ)
                                                                                                                                  let q16 : (Tropic.Basis q5) := { base := 19, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => R.val a) (Tropic.fork q5 1 (fun h => q2) fun h => q12)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q8) fun h => q13) (Tropic.fork q5 5 (fun h => Tropic.Step.zero q5) fun h => |R.val a|))) (Tropic.fork q5 10
                                                                                                                                    (Tropic.fork q5 8 (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 |R.val a| q13) fun h => q14)
                                                                                                                                    (Tropic.fork q5 9 (fun h => R.val σ) fun h => |R.val σ|)) (Tropic.fork q5 12 (Tropic.fork q5 11 (fun h =>
                                                                                                                                    |R.val σ| + |R.val a|) fun h => Tropic.Op.sub q5 q2 (|R.val σ| + |R.val a|)) (Tropic.fork q5 13 (fun h =>
                                                                                                                                    q15) fun h => Tropic.Op.sub q5 |R.val σ| q15))) }
                                                                                                                                  have q19 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1))
                                                                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                                    (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                                    (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))))) 19 rfl rfl
                                                                                                                                  have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q16 _ (@Tropic.Lin.radd q5 q16 q12 _
                                                                                                                                    (Tropic.spot_intro q5 q16 2 q12 19 rfl rfl) _ _ (Tropic.spot_intro q5 q16 0 (R.val a) 19 rfl rfl) _ _
                                                                                                                                    (@Tropic.spot_intro q5 q16 6 _ 19 rfl rfl) (@Tropic.Op.subRow q5 _ _))) _ (@Tropic.Lin.radd q5 q16 _ _
                                                                                                                                    (@Tropic.spot_intro q5 q16 7 _ 19 rfl rfl) q13 _ (@Tropic.spot_intro q5 q16 4 q13 19 rfl rfl) _ _
                                                                                                                                    (@Tropic.spot_intro q5 q16 6 _ 19 rfl rfl) (@Tropic.Op.subRow q5 _ q13))
                                                                                                                                  have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q16 _ (@Tropic.Lin.radd q5 q16 q13 _
                                                                                                                                    (@Tropic.spot_intro q5 q16 4 q13 19 rfl rfl) _ _ (Tropic.spot_intro q5 q16 0 (R.val a) 19 rfl rfl) _ _
                                                                                                                                    (@Tropic.spot_intro q5 q16 5 _ 19 rfl rfl) (@Tropic.Op.negRow q5 _))) _ q23
                                                                                                                                  have q25 := Tropic.spot_intro q5 q16 5 (Tropic.Step.zero q5) 19 rfl rfl
                                                                                                                                  have q26 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q5)
                                                                                                                                  have q27 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ q25 (Tropic.Step.of_zero _ _ true q26)
                                                                                                                                  have q28 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q24) (Tropic.Pack.swap
                                                                                                                                    (Tropic.Pack.spot (Nat.pow 19 5))) q27
                                                                                                                                  have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q5 q16 _ (@Tropic.Lin.radd q5 q16 q14 _
                                                                                                                                    (@Tropic.spot_intro q5 q16 8 q14 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 9 _ 19 rfl rfl) _ _
                                                                                                                                    (@Tropic.spot_intro q5 q16 10 _ 19 rfl rfl) (@Tropic.Op.subRow q5 _ _)) _ (@Tropic.Lin.radd q5 q16 q12 _
                                                                                                                                    (Tropic.spot_intro q5 q16 2 q12 19 rfl rfl) _ _ (Tropic.spot_intro q5 q16 0 (R.val a) 19 rfl rfl) _ _
                                                                                                                                    (@Tropic.spot_intro q5 q16 6 _ 19 rfl rfl) (@Tropic.Op.subRow q5 _ _))) _ (@Tropic.Lin.rzPlus q5 q16 _
                                                                                                                                    (@Tropic.Lin.radd q5 q16 _ _ (@Tropic.spot_intro q5 q16 10 _ 19 rfl rfl) _ _
                                                                                                                                    (@Tropic.spot_intro q5 q16 6 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 11 _ 19 rfl rfl) rfl) _
                                                                                                                                    (@Tropic.Lin.radd q5 q16 _ _ (@Tropic.spot_intro q5 q16 12 _ 19 rfl rfl) _ _
                                                                                                                                    (@Tropic.spot_intro q5 q16 11 _ 19 rfl rfl) q2 _ (Tropic.spot_intro q5 q16 1 q2 19 rfl rfl)
                                                                                                                                    (@Tropic.Op.subRow q5 q2 _)))
                                                                                                                                  have q45 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q16 _ (@Tropic.Lin.radd q5 q16 q14 _
                                                                                                                                    (Tropic.spot_intro q5 q16 8 q14 19 rfl rfl) _ _ (Tropic.spot_intro q5 q16 9 (R.val σ) 19 rfl rfl) _ _
                                                                                                                                    (@Tropic.spot_intro q5 q16 10 _ 19 rfl rfl) (@Tropic.Op.subRow q5 _ _))) _ (@Tropic.Lin.radd q5 q16 _ _
                                                                                                                                    (@Tropic.spot_intro q5 q16 14 _ 19 rfl rfl) q15 _ (@Tropic.spot_intro q5 q16 13 q15 19 rfl rfl) _ _
                                                                                                                                    (@Tropic.spot_intro q5 q16 10 _ 19 rfl rfl) (@Tropic.Op.subRow q5 _ q15))
                                                                                                                                  have q46 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q16 _ (@Tropic.Lin.radd q5 q16 q15 _
                                                                                                                                    (@Tropic.spot_intro q5 q16 13 q15 19 rfl rfl) _ _ (Tropic.spot_intro q5 q16 9 (R.val σ) 19 rfl rfl) _ _ q25
                                                                                                                                    (@Tropic.Op.negRow q5 _))) _ q45
                                                                                                                                  have q47 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ q25 (Tropic.Step.of_zero _ _ true q26)
                                                                                                                                  have q48 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q46) (Tropic.Pack.swap
                                                                                                                                    (Tropic.Pack.spot (Nat.pow 19 5))) q47
                                                                                                                                  have q51 := Tropic.spot_intro q5 q16 14 (Tropic.Op.sub q5 |R.val σ| q15) 19 rfl rfl
                                                                                                                                  have q75 := Tropic.spot_intro q5 q16 12 (Tropic.Op.sub q5 q2 (|R.val σ| + |R.val a|)) 19 rfl rfl
                                                                                                                                  have q76 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 (|R.val σ| + |R.val a|)))
                                                                                                                                    (Tropic.Op.leSub q5 q2 (|R.val σ| + |R.val a|)) (@And.right _ _ (@htail_bounds _ _))
                                                                                                                                  have q97 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1))
                                                                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                                    (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                                    (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) 19 rfl rfl
                                                                                                                                  have q99 := fun (q1 : ¬Scale.Mod g q2) => have q21 := (fun (q3 : Tropic.Cmp q5 q6 q2 (R.val a)) =>
                                                                                                                                    have q11 := (Tropic.Step.cmp_link _ _ _ _ q3 (Tropic.Step.cmp_z q5 (v g) q2 q8 q1) :);
                                                                                                                                    have q17 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 0 (R.val a) 19 rfl rfl) _ _
                                                                                                                                    (Tropic.spot_intro q5 q16 3 q8 19 rfl rfl) (@R.mod g a) q11 (Tropic.Mag.rootMark q5 (v g)) :);
                                                                                                                                    have q18 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 1 q2 19 rfl rfl) _ _
                                                                                                                                    (Tropic.spot_intro q5 q16 0 (R.val a) 19 rfl rfl) q3 (Tropic.Step.cmp_z q5 (v g) q2 q8 q1)
                                                                                                                                    (Tropic.Mag.twoMark q5 (v g)) :); have q20 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                                                    (Tropic.spot_intro q5 q16 3 q8 19 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q2 19 rfl rfl) q1 q10 _
                                                                                                                                    (Tropic.Mag.plus _ _ _ _ q17 _ q18) q19 :); (Tropic.Mag.finish _ _ q20 :) :); have q38 := (fun
                                                                                                                                    (q33 : Tropic.Promo q5 true q2 (R.val σ)) => have q34 := (Tropic.Step.cmp_link _ q6 _ _
                                                                                                                                    (Tropic.Step.promo_cmp _ _ _ _ q33) (Tropic.Step.cmp_z q5 (v g) q2 q8 q1) :);
                                                                                                                                    have q35 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 9 (R.val σ) 19 rfl rfl) _ _
                                                                                                                                    (Tropic.spot_intro q5 q16 3 q8 19 rfl rfl) (@R.mod g σ) q34 (Tropic.Mag.rootMark q5 (v g)) :);
                                                                                                                                    have q36 := (Tropic.Mag.weak _ _ _ q6 _ _ (Tropic.spot_intro q5 q16 1 q2 19 rfl rfl) _ _
                                                                                                                                    (Tropic.spot_intro q5 q16 9 (R.val σ) 19 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q33) (Tropic.Step.cmp_z q5
                                                                                                                                    (v g) q2 q8 q1) (Tropic.Mag.twoMark q5 (v g)) :); have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                                                    (Tropic.spot_intro q5 q16 3 q8 19 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q2 19 rfl rfl) q1 q10 _
                                                                                                                                    (Tropic.Mag.plus _ _ _ _ q35 _ q36) (@Tropic.checked q5 q16 _ 19 rfl rfl) :);
                                                                                                                                    (Tropic.Mag.finish _ _ q37 :) :); have q39 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q16 9
                                                                                                                                    (R.val σ) 19 rfl rfl) q38 :); have q43 := (fun (q41 : Tropic.Cmp q5 q6 q2 (R.val σ)) =>
                                                                                                                                    have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 3 q8 19 rfl rfl) _ _
                                                                                                                                    (Tropic.spot_intro q5 q16 1 q2 19 rfl rfl) q1 q10 _ (@Tropic.Mag.plus q5 q16 _ _
                                                                                                                                    (@Tropic.Mag.weak q5 q16 _ _ _ _ (Tropic.spot_intro q5 q16 9 (R.val σ) 19 rfl rfl) q8 _
                                                                                                                                    (Tropic.spot_intro q5 q16 3 q8 19 rfl rfl) (@R.mod g σ) (@Tropic.Step.cmp_link q5 q6 q2 _ q41
                                                                                                                                    (Tropic.Step.cmp_z q5 (v g) q2 q8 q1)) (Tropic.Mag.rootMark q5 (v g))) _ (@Tropic.Mag.weak q5 q16 _ q6 q2 _
                                                                                                                                    (Tropic.spot_intro q5 q16 1 q2 19 rfl rfl) _ _ (Tropic.spot_intro q5 q16 9 (R.val σ) 19 rfl rfl) q41
                                                                                                                                    (Tropic.Step.cmp_z q5 (v g) q2 q8 q1) (Tropic.Mag.twoMark q5 (v g))))
                                                                                                                                    (@Tropic.checked q5 q16 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q42 :) :); have q63 := (fun
                                                                                                                                    (q40 : Tropic.Cmp q5 q6 q2 q14) => have q52 := (Tropic.Step.cmp_link _ _ _ _ q40 (Tropic.Step.cmp_z q5
                                                                                                                                    (v g) q2 q8 q1) :); have q53 := (Tropic.Step.of_zero _ (Tropic.Op.sub q5 |R.val σ| q15) true
                                                                                                                                    (Tropic.Op.maxComp q5 (R.val σ) q15 q52) :); have q58 := (fun (q55 : Tropic.Good q5 true true q14) =>
                                                                                                                                    have q56 := (Tropic.Step.sign_zero _ q14 (Tropic.Op.maxX q5 (R.val σ) q15) q55 :);
                                                                                                                                    (Tropic.Step.cmp_link _ _ _ _ q40 (Tropic.Step.cmp_z q5 (v g) q2 q8 q1) q56 :) :); have q60 := (fun
                                                                                                                                    (q44 : ¬Tropic.Promo q5 false q14 (R.val σ)) => have q49 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                                                                                    (Tropic.spot_intro q5 q16 9 (R.val σ) 19 rfl rfl) q44 :); have q50 := (Tropic.Lin.times _ _ _ _
                                                                                                                                    (Tropic.Pack.spot (Nat.pow 19 9)) q49 2 :); have q54 := (Tropic.Lin.plus _ _ _ _ _ q50 (Tropic.Pack.swap
                                                                                                                                    (Tropic.Pack.spot (Nat.pow 19 14))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q51 q53) :);
                                                                                                                                    (Tropic.Lin.finish q5 q16 true q14 true (Tropic.Pack.spot (Nat.pow 19 8))
                                                                                                                                    (Tropic.spot_intro q5 q16 8 q14 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 13)) (Tropic.Pack.spot
                                                                                                                                    (Nat.pow 19 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 9)))
                                                                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                    (Tropic.Pack.spot (Nat.pow 19 14)) (Tropic.Pack.spot (Nat.pow 19 13))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                    (Nat.pow 19 10)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.plus
                                                                                                                                    (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 9)) 2) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                    (Nat.pow 19 14))))) (Tropic.Lin.plus _ _ _ _ _ q48 _ q54) 0 (@Tropic.checked q5 q16 _ 19 rfl rfl) q58 :) :);
                                                                                                                                    have q61 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q60) :);
                                                                                                                                    have q62 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 9 (R.val σ) 19 rfl rfl) _ _
                                                                                                                                    (Tropic.spot_intro q5 q16 1 q2 19 rfl rfl) q43 (Tropic.Step.cmp_link _ q6 _ _ q61 q52) _
                                                                                                                                    (@Tropic.Mag.plus q5 q16 q6 _ (@Tropic.Mag.weak q5 q16 q6 q6 q2 _
                                                                                                                                    (Tropic.spot_intro q5 q16 1 q2 19 rfl rfl) q14 _ (Tropic.spot_intro q5 q16 8 q14 19 rfl rfl) q40
                                                                                                                                    (Tropic.Step.cmp_z q5 (v g) q2 q8 q1) (@Tropic.Mag.rootMark q5 q6)) _ (@Tropic.Mag.weak q5 q16 q6 q6 q14 _
                                                                                                                                    (Tropic.spot_intro q5 q16 8 q14 19 rfl rfl) _ _ (Tropic.spot_intro q5 q16 9 (R.val σ) 19 rfl rfl) q61 q52
                                                                                                                                    (@Tropic.Mag.rootMark q5 q6))) (@Tropic.checked q5 q16 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q62 :) :);
                                                                                                                                    have q64 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q16 8 q14 19 rfl rfl) q63 :);
                                                                                                                                    have q65 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) q39
                                                                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) q64 :); have q66 := (Tropic.Lin.plus _ _ _ _ _
                                                                                                                                    (Tropic.Lin.ofZero _ _ true q2 _ q32) _ q65 :); have q72 := (fun (q67 : Tropic.Promo q5 true q2
                                                                                                                                    (R.val a)) => have q68 := (Tropic.Step.cmp_link _ q6 _ _ (Tropic.Step.promo_cmp _ _ _ _ q67)
                                                                                                                                    (Tropic.Step.cmp_z q5 (v g) q2 q8 q1) :); have q69 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                                                    (Tropic.spot_intro q5 q16 0 (R.val a) 19 rfl rfl) _ _ (Tropic.spot_intro q5 q16 3 q8 19 rfl rfl)
                                                                                                                                    (@R.mod g a) q68 (Tropic.Mag.rootMark q5 (v g)) :); have q70 := (Tropic.Mag.weak _ _ _ q6 _ _
                                                                                                                                    (Tropic.spot_intro q5 q16 1 q2 19 rfl rfl) _ _ (Tropic.spot_intro q5 q16 0 (R.val a) 19 rfl rfl)
                                                                                                                                    (Tropic.Step.promo_cmp _ _ _ _ q67) (Tropic.Step.cmp_z q5 (v g) q2 q8 q1) (Tropic.Mag.twoMark q5 (v g)) :);
                                                                                                                                    have q71 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 3 q8 19 rfl rfl) _ _
                                                                                                                                    (Tropic.spot_intro q5 q16 1 q2 19 rfl rfl) q1 q10 _ (Tropic.Mag.plus _ _ _ _ q69 _ q70) q19 :);
                                                                                                                                    (Tropic.Mag.finish _ _ q71 :) :); have q73 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q16 0
                                                                                                                                    (R.val a) 19 rfl rfl) q72 :); have q81 := (fun (q79 : Tropic.Good q5 true true q2) =>
                                                                                                                                    have q80 := (Tropic.Step.sign_zero q5 q2 (@And.left _ _ (@htail_bounds _ _)) q79 :); (Tropic.Step.cmp_z q5
                                                                                                                                    (v g) q2 q8 q1 q80 :) :); have q83 := (fun (q31 : ¬Tropic.Cmp q5 q6 q2 q12) =>
                                                                                                                                    have q74 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q16 2 q12 19 rfl rfl) q31 :);
                                                                                                                                    have q77 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) q74
                                                                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q75 q76) :);
                                                                                                                                    have q78 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) q73 _ q77 :);
                                                                                                                                    (Tropic.Lin.finish q5 q16 true q2 true (Tropic.Pack.spot (Nat.pow 19 1))
                                                                                                                                    (Tropic.spot_intro q5 q16 1 q2 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot
                                                                                                                                    (Nat.pow 19 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                    (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                    (Nat.pow 19 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10))
                                                                                                                                    (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11)))) (Tropic.Pack.plus
                                                                                                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Pack.swap
                                                                                                                                    (Tropic.Pack.spot (Nat.pow 19 1)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))
                                                                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                    (Nat.pow 19 0))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap
                                                                                                                                    (Tropic.Pack.spot (Nat.pow 19 12)))))) (Tropic.Lin.plus _ _ _ _ _ q66 _ q78) 0
                                                                                                                                    (@Tropic.checked q5 q16 _ 19 rfl rfl) q81 :) :); have q84 := (Tropic.Step.cmp_link _ _ _ _
                                                                                                                                    (Classical.byContradiction q83) (Tropic.Step.cmp_z q5 (v g) q2 q8 q1) :); have q85 := (Tropic.Step.of_zero _
                                                                                                                                    (Tropic.Op.sub q5 |R.val a| q13) true (Tropic.Op.maxComp q5 (R.val a) q13 q84) :);
                                                                                                                                    have q86 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ (@Tropic.spot_intro q5 q16 7 _ 19 rfl rfl) q85 :);
                                                                                                                                    have q91 := (fun (q88 : Tropic.Good q5 true true q12) => have q89 := (Tropic.Step.sign_zero _ q12
                                                                                                                                    (Tropic.Op.maxX q5 (R.val a) q13) q88 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q83)
                                                                                                                                    (Tropic.Step.cmp_z q5 (v g) q2 q8 q1) q89 :) :); have q93 := (fun (q22 : ¬Tropic.Promo q5 false q12
                                                                                                                                    (R.val a)) => have q29 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q16 0
                                                                                                                                    (R.val a) 19 rfl rfl) q22 :); have q30 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot
                                                                                                                                    (Nat.pow 19 0)) q29 2 :); have q87 := (Tropic.Lin.plus _ _ _ _ _ q30 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                    (Nat.pow 19 7))) q86 :); (Tropic.Lin.finish q5 q16 true q12 true (Tropic.Pack.spot (Nat.pow 19 2))
                                                                                                                                    (Tropic.spot_intro q5 q16 2 q12 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot
                                                                                                                                    (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 0)))
                                                                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                                    (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))))
                                                                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                                                    (Nat.pow 19 0)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))))
                                                                                                                                    (Tropic.Lin.plus _ _ _ _ _ q28 _ q87) 0 (@Tropic.checked q5 q16 _ 19 rfl rfl) q91 :) :);
                                                                                                                                    have q94 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q93) :);
                                                                                                                                    have q95 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 1 q2 19 rfl rfl) _ _
                                                                                                                                    (Tropic.spot_intro q5 q16 2 q12 19 rfl rfl) (Classical.byContradiction q83) (Tropic.Step.cmp_z q5
                                                                                                                                    (v g) q2 q8 q1) (Tropic.Mag.rootMark q5 q6) :); have q96 := (Tropic.Mag.weak _ _ _ q6 _ _
                                                                                                                                    (Tropic.spot_intro q5 q16 2 q12 19 rfl rfl) _ _ (Tropic.spot_intro q5 q16 0 (R.val a) 19 rfl rfl) q94 q84
                                                                                                                                    (Tropic.Mag.rootMark q5 q6) :); have q98 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 0
                                                                                                                                    (R.val a) 19 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q2 19 rfl rfl) q21
                                                                                                                                    (Tropic.Step.cmp_link _ q6 _ _ q94 q84) _ (Tropic.Mag.plus _ _ _ _ q95 _ q96) q97 :);
                                                                                                                                    (Tropic.Mag.finish _ _ q98 :)
                                                                                                                                  exact Classical.byContradiction q99))]
  simp

theorem rtail_zero : rtail 0 a = max a 0 := by
  have h : g.Tiny ((rtail 0 a).val - htail 0 a.val) := val_rtail _ _
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
   let q4 := htail 0 (R.val a)
   let q5 := @max (Obj.El (fixed ℝ)) _ (R.val a) (@R.val g 0)
   let q6 := R.val (rtail 0 a)
   let q7 := Tropic.Op.sub q3 q6 q5
   let q8 := Tropic.Op.sub q3 q4 q5
   let q9 := q6 - q4
   let q10 := Tropic.Step.one q3
   let q11 : (Tropic.Basis q3) := { base := nat_lit 13, env := Tropic.fork q3 (nat_lit 2) (Tropic.fork q3 (nat_lit 0) (fun (h : ℕ) => q7) (Tropic.fork q3 (nat_lit 1) (fun (h : ℕ) => q5) fun (h : ℕ) => q6)) (Tropic.fork q3 (nat_lit 4)
     (Tropic.fork q3 (nat_lit 3) (fun (h : ℕ) => q8) fun (h : ℕ) => q4) (Tropic.fork q3 (nat_lit 5) (fun (h : ℕ) => q9) fun (h : ℕ) => q10)) }
   have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q11 3 q8 13 rfl rfl) _ _ (Tropic.spot_intro q3 q11 1 q5 13 rfl rfl) _ _ (Tropic.spot_intro q3 q11 4 q4 13 rfl rfl) (Tropic.Op.subRow q3 q4 q5)
   have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q11 5 q9 13 rfl rfl) _ _ (Tropic.spot_intro q3 q11 4 q4 13 rfl rfl) _ _ (Tropic.spot_intro q3 q11 2 q6 13 rfl rfl) (Tropic.Op.subRow q3 q6 q4)
   have q14 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q12) _ (Tropic.Lin.rzNeg _ _ _ q13)
   have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q11 0 q7 13 rfl rfl) _ _ (Tropic.spot_intro q3 q11 1 q5 13 rfl rfl) _ _ (Tropic.spot_intro q3 q11 2 q6 13 rfl rfl) (Tropic.Op.subRow q3 q6 q5)
   have q16 := Tropic.Lin.ofZero _ _ false q7 _ (Tropic.Lin.rzPlus _ _ _ q15 _ q14)
   have q17 := @Iff.mp (q4 = max (R.val a) 0) (Tropic.Good q3 false false q8) (Tropic.Op.eqSub q3 q4 q5) (htail_zero (R.val a))
   have q18 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q3 q11 3 q8 13 rfl rfl) q17
   have q29 := @Iff.mp _ (@Not (@Tropic.Cmp q3 (v g) q10 (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ q6 (@htail (@R.val g 0) (R.val a))))) (@Iff.refl _) (@val_rtail g 0 a)
   have q32 := @Iff.mp _ (¬Tropic.Cmp q3 (v g) q10 q9) (@Iff.refl _) h
   have q33 := Tropic.checked q3 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))))) 13 rfl rfl
   have q39 := fun (q1 : ¬rtail 0 a = max a 0) => have q22 := (fun (q20 : Tropic.Good q3 false false q7) => q1 (@Iff.mpr _ _ (@RTrop.eq g _ _) (@Iff.mpr _ _ (@Tropic.Op.eqSub q3 q6 q5) q20)) :); have q25 := (fun (q24 : q6 = R.val
     (max a 0)) => q1 (@Iff.mpr _ _ (@RTrop.eq g _ _) q24) :); have q26 := (Tropic.Op.impApp _ _ (@R.gap g (rtail 0 a) (max a 0)) (Iff.mpr (@Iff.refl _) q25) :); have q28 := (fun (q23 : ¬Tropic.Cmp q3 (v g) q10 q7) => @Iff.mp _ (¬¬Grow
     (v g) 1 (q6 - R.val (max a 0))) (@Iff.refl _) q26 (@Iff.mpr _ _ (@Iff.refl _) q23) :); have q30 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q11 6 q10 13 rfl rfl) _ _ (Tropic.spot_intro q3 q11 0 q7 13 rfl rfl)
     (Classical.byContradiction q28) (Tropic.Step.cmp_z _ _ _ _ q29) (Tropic.Mag.rootMark q3 (v g)) :); have q35 := (fun (q19 : Tropic.Cmp q3 (Tropic.Step.two q3) q7 q9) => have q31 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q3 q11 0 q7 13 rfl rfl) _ _ (Tropic.spot_intro q3 q11 5 q9 13 rfl rfl) q19 q22 (Tropic.Mag.twoMark q3 (v g)) :); have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q11 5 q9 13 rfl rfl) _ _
     (Tropic.spot_intro q3 q11 6 q10 13 rfl rfl) q32 (Tropic.Step.cmp_link _ _ _ _ q19 q22) _ (Tropic.Mag.plus _ _ _ _ q30 _ q31) q33 :); (Tropic.Mag.finish _ _ q34 :) :); have q36 := (Tropic.Lin.ofSmall q3 q11 false q7 false q9
     (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.spot_intro q3 q11 5 q9 13 rfl rfl) q35 :); have q37 := (Tropic.Lin.plus q3 q11 false q7 (Tropic.Pack.spot (Nat.pow 13 3)) q18 (Tropic.Pack.spot (Nat.pow 13 5)) q36 :);
     (Tropic.Lin.finish q3 q11 false q7 false (Tropic.Pack.spot (Nat.pow 13 0)) (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0))
        (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 1)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 13 2))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Lin.plus _ _ _ _ _ q16 _ q37) 0 (@Tropic.checked q3 q11 _ 13 rfl rfl) q22 :)
   exact Classical.byContradiction q39)

end

theorem howe_le_tail (σ a : ℝˢ) : howe σ a ≤ htail σ a := by
  (suffices q0 : ∀ (σ a : ℝ), owe σ a ≤ tail σ a from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed ℝ
      have q19 := fun (q7 : ShelfModel.Stage) => have q17 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q7 σ q8) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ σ _ q8 (@Transfer.Prog.models_empty q7) q9 :); have q15 := (fun
        (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q7 a q10) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ q10 q12 q11 :); have q14 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => owe ρ.1.2 ρ.2) _ q4 _ q13
        (@Transfer.tr_std q7 Type ℝ) :); (Transfer.doneBase q7 _ q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 Type ℝ) q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 Type ℝ) q17 :)
      have q36 := fun (q24 : ShelfModel.Stage) => have q34 := (fun (q25 : ShelfModel.Sample → ℝ) (q26 : Rep q24 σ q25) => have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ σ _ q25 (@Transfer.Prog.models_empty q24) q26 :);
        have q32 := (fun (q27 : ShelfModel.Sample → ℝ) (q28 : Rep q24 a q27) => have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ q27 q29 q28 :); have q31 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ =>
        tail ρ.1.2 ρ.2) _ q4 _ q30 (@Transfer.tr_std q24 Type ℝ) :); (Transfer.doneBase q24 _ q31 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24 Type ℝ) q32 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24 Type ℝ) q34 :)
      have q47 := fun (q1 : ShelfModel.Stage) => have q45 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 σ q2) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ σ _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q43 := (fun
        (q5 : ShelfModel.Sample → ℝ) (q6 : Rep q1 a q5) => have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ q5 q20 q6 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q19) _ q21 :);
        have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (howe σ a) _ (fun i => owe (q2 i) (q5 i)) (@Transfer.Prog.models_empty q1) q22 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q36) _ q21 :);
        have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (htail σ a) _ (fun i => tail (q2 i) (q5 i)) q23 q37 :); have q39 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q38 :); have q41 := (fun
        (q40 : ShelfModel.Sample) => q0 (q2 q40) (q5 q40) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q39 q41) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q43 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q45 :)
      exact Transfer.doneClose _ _ q47); clear σ a; intro σ a); exact owe_le_tail ..

theorem rowe_le_tail (σ a : g.R) : rowe σ a ≤ rtail σ a := by
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := R.val (rowe σ a)
   let q6 := R.val (rtail σ a)
   let q7 := Tropic.Op.sub q4 q5 q6
   let q8 := htail (R.val σ) (R.val a)
   let q9 := q6 - q8
   let q10 := Tropic.Step.one q4
   let q11 := howe (R.val σ) (R.val a)
   let q12 := Tropic.Op.sub q4 q11 q8
   let q13 := q5 - q11
   let q14 : (Tropic.Basis q4) := { base := 17, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q9) fun h => q10) (Tropic.fork q4 2 (fun h => q7) fun h => q6)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q5) fun h =>
     q12) (Tropic.fork q4 6 (fun h => q8) (Tropic.fork q4 7 (fun h => q11) fun h => q13))) }
   have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q14 2 q7 17 rfl rfl) _ _ (Tropic.spot_intro q4 q14 3 q6 17 rfl rfl) _ _ (Tropic.spot_intro q4 q14 4 q5 17 rfl rfl) (Tropic.Op.subRow q4 q5 q6)
   have q16 := Tropic.Lin.radd q4 q14 q12 (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.spot_intro q4 q14 5 q12 17 rfl rfl) q8 (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.spot_intro q4 q14 6 q8 17 rfl rfl) q11 (Tropic.Pack.spot (Nat.pow 17 7))
     (Tropic.spot_intro q4 q14 7 q11 17 rfl rfl) (Tropic.Op.subRow q4 q11 q8)
   have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ q16
   have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q14 8 q13 17 rfl rfl) _ _ (Tropic.spot_intro q4 q14 7 q11 17 rfl rfl) _ _ (Tropic.spot_intro q4 q14 4 q5 17 rfl rfl) (Tropic.Op.subRow q4 q5 q11)
   have q19 := Tropic.Lin.rzPlus _ _ _ q18 _ (@Tropic.Lin.rzNeg q4 q14 _ (@Tropic.Lin.radd q4 q14 q9 _ (@Tropic.spot_intro q4 q14 0 q9 17 rfl rfl) q8 _ (Tropic.spot_intro q4 q14 6 q8 17 rfl rfl) q6 _
     (Tropic.spot_intro q4 q14 3 q6 17 rfl rfl) (@Tropic.Op.subRow q4 q6 q8)))
   have q20 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q17 _ q19)
   have q21 := @Iff.mp _ (Tropic.Good q4 true true q12) (Tropic.Op.leSub q4 q11 q8) (howe_le_tail (R.val σ) (R.val a))
   have q22 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q4 q14 5 q12 17 rfl rfl) q21
   have q23 := Tropic.Lin.plus q4 q14 true q7 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot
     (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))))))) q20 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) q22
   let q29 := Tropic.Step.two q4
   have q40 := @Iff.mp _ (¬Tropic.Cmp q4 (v g) q10 q9) (@Iff.refl _) (@val_rtail g σ a)
   have q43 := @Iff.mp _ (¬Tropic.Cmp q4 (v g) q10 q13) (@Iff.refl _) (@val_rowe g σ a)
   have q44 := Tropic.checked q4 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))) 17 rfl rfl
   have q57 := Tropic.checked q4 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))) 17 rfl rfl
   have q59 := fun (q1 : ¬rowe σ a ≤ rtail σ a) => have q28 := (fun (q25 : Tropic.Good q4 false false q7) => have q26 := (@Iff.mpr _ (Tropic.Good q4 true true q7) (Tropic.Op.leSub q4 q5 q6) (Tropic.Step.of_zero _ _ true q25) :); (q1
     (Iff.mpr (@RTrop.le g (rowe σ a) (rtail σ a)) q26) :) :); have q36 := (fun (q32 : q5 = q6) => have q33 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q5 q6) q32) :); have q34 := (@Iff.mpr _
     (Tropic.Good q4 true true q7) (Tropic.Op.leSub q4 q5 q6) q33 :); (q1 (Iff.mpr (@RTrop.le g (rowe σ a) (rtail σ a)) q34) :) :); have q37 := (Tropic.Op.impApp _ _ (@R.gap g (rowe σ a) (rtail σ a)) (Iff.mpr (Iff.refl (¬q5 = q6)) q36) :);
     have q39 := (fun (q31 : ¬Tropic.Cmp q4 (v g) q10 q7) => @Iff.mp _ (¬¬Grow (v g) 1 (q5 - q6)) (@Iff.refl _) q37 (@Iff.mpr _ _ (@Iff.refl _) q31) :); have q41 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q14 1 q10 17 rfl rfl) _ _ (Tropic.spot_intro q4 q14 2 q7 17 rfl rfl) (Classical.byContradiction q39) (Tropic.Step.cmp_z _ _ _ _ q40) (Tropic.Mag.rootMark q4 (v g)) :); have q46 := (fun
     (q24 : Tropic.Promo q4 true q7 q13) => have q30 := (Tropic.Step.cmp_link _ q29 _ _ (Tropic.Step.promo_cmp _ _ _ _ q24) q28 :); have q42 := (Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q4 q14 2 q7 17 rfl rfl) _ _
     (Tropic.spot_intro q4 q14 8 q13 17 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q24) q28 (Tropic.Mag.twoMark q4 (v g)) :); have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q14 8 q13 17 rfl rfl) _ _
     (Tropic.spot_intro q4 q14 1 q10 17 rfl rfl) q43 q30 _ (Tropic.Mag.plus _ _ _ _ q41 _ q42) q44 :); (Tropic.Mag.finish _ _ q45 :) :); have q47 := (Tropic.Lin.ofNotPromo q4 q14 q7 true q13 (Tropic.Pack.spot (Nat.pow 17 8))
     (Tropic.spot_intro q4 q14 8 q13 17 rfl rfl) q46 :); have q52 := (fun (q50 : Tropic.Good q4 true true q7) => have q51 := (Iff.mpr (@RTrop.le g (rowe σ a) (rtail σ a)) (@Iff.mpr _ _ (Tropic.Op.leSub q4 q5 q6) q50) :); (q1 q51 :) :);
     have q54 := (fun (q2 : ¬Tropic.Promo q4 false q7 q9) => have q48 := (Tropic.Lin.ofNotPromo q4 q14 q7 false q9 (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.spot_intro q4 q14 0 q9 17 rfl rfl) q2 :);
     have q49 := (Tropic.Lin.plus q4 q14 true q7 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))) q47 (Tropic.Pack.spot (Nat.pow 17 0)) q48 :); (Tropic.Lin.finish q4 q14 true q7 true (Tropic.Pack.spot (Nat.pow 17 2))
     (@Tropic.spot_intro q4 _ 2 q7 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot
     (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 8))) (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Lin.plus _ _ _ _ _ q23 _ q49) 0 (@Tropic.checked q4 q14 _ 17 rfl rfl) q52 :) :); have q55 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q54) :);
     have q56 := (Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q4 q14 2 q7 17 rfl rfl) _ _ (Tropic.spot_intro q4 q14 0 q9 17 rfl rfl) q55 q28 (Tropic.Mag.twoMark q4 (v g)) :); have q58 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q4 q14 0 q9 17 rfl rfl) _ _ (Tropic.spot_intro q4 q14 1 q10 17 rfl rfl) q40 (Tropic.Step.cmp_link _ q29 _ _ q55 q28) _ (Tropic.Mag.plus _ _ _ _ q41 _ q56) q57 :); (Tropic.Mag.finish _ _ q58 :)
   exact Classical.byContradiction q59)

theorem htail_exp (σ a : ℝˢ) : htail σ a ≤ hexp (a + σ^2) := by
  (suffices q0 : ∀ (σ a : ℝ), tail σ a ≤ Real.exp (a + σ ^ 2) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed ℝ
      have q19 := fun (q7 : ShelfModel.Stage) => have q17 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q7 σ q8) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ σ _ q8 (@Transfer.Prog.models_empty q7) q9 :); have q15 := (fun
        (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q7 a q10) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ q10 q12 q11 :); have q14 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => tail ρ.1.2 ρ.2) _ q4 _ q13
        (@Transfer.tr_std q7 Type ℝ) :); (Transfer.doneBase q7 _ q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 Type ℝ) q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 Type ℝ) q17 :)
      let q24 := a + σ ^ 2
      have q26 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 2 σ
      have q40 := fun (q1 : ShelfModel.Stage) => have q38 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 σ q2) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ σ _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q36 := (fun
        (q5 : ShelfModel.Sample → ℝ) (q6 : Rep q1 a q5) => have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ q5 q20 q6 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q19) _ q21 :);
        have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (htail σ a) _ (fun i => tail (q2 i) (q5 i)) (@Transfer.Prog.models_empty q1) q22 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ q5
        (@Transfer.Prog.models_empty q1) q6 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (σ ^ 2) _ (fun i => q2 i ^ 2) q25 (Transfer.Prog.rep_read _ _ _ _ _ q26 _ q20) :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instAddHy._proof_1 ℝ Real.instAdd a (σ ^ 2)) _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q24 _ (fun i => q5 i + q2 i ^ 2) (@Transfer.Prog.models_empty q1) q28 :);
        have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 q24) _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hexp q24) _ (fun i => Real.exp (q5 i + q2 i ^ 2)) q23 q30 :);
        have q32 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q31 :); have q34 := (fun (q33 : ShelfModel.Sample) => q0 (q2 q33) (q5 q33) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q32 q34) :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q38 :)
      exact Transfer.doneClose _ _ q40); clear σ a; intro σ a); exact tail_exp ..

set_option maxHeartbeats 4000000 in
theorem htail_ui {b σ a : ℝˢ} (p : 0 < b) (q : σ ≼ b) (pa : 0 ≤ a) (qa : b ≺ a) :
    htail σ (-a) ≺ b := by
  have s := htail_scale (σ/b) (-a/b) p.le
  rw [mul_div_cancel₀ _ p.ne',mul_div_cancel₀ _ p.ne'] at s
  have e := htail_exp (σ/b) (-a/b)
  have bound (x : ℝˢ) : hexp x * (-x+1) ≤ 1 := by
    (suffices qqq0 : ∀ (x : ℝ), Real.exp x * (-x + 1) ≤ 1 from (by
        set_option backward.isDefEq.respectTransparency false in
        have qq4 := @instMulHy._proof_1 ℝ Real.instMul (hexp x) (-x + 1)
        have qq21 := fun (qq1 : ShelfModel.Stage) => have qq19 := (fun (qq2 : ShelfModel.Sample → ℝ) (qq3 : Rep qq1 x qq2) => have qq5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ qq2
          (@Transfer.Prog.models_empty qq1) qq3 :); have qq6 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 x) _ qq5 :); have qq7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hexp x) _ (fun i => Real.exp (qq2 i))
          (@Transfer.Prog.models_empty qq1) qq6 :); have qq8 := (Transfer.Prog.rep_read _ _ _ _ _ (@instNegHy._proof_1 ℝ Real.instNeg x) _ qq5 :); have qq9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (-x) _ (fun i => -qq2 i)
          (@Transfer.Prog.models_empty qq1) qq8 :); have qq10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) qq9 (@Transfer.tr_std qq1 ℝ 1) :); have qq11 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instAddHy._proof_1 ℝ Real.instAdd (-x) 1) _ qq10 :); have qq12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (-x + 1) _ (fun i => -qq2 i + 1) qq7 qq11 :); have qq13 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
          (fixed ℝ) _ (hexp x * (-x + 1)) _ (fun i => Real.exp (qq2 i) * (-qq2 i + 1)) (@Transfer.Prog.models_empty qq1) (Transfer.Prog.rep_read _ _ _ _ _ qq4 _ qq12) :); have qq14 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
          (fixed ℝ) _ 1 _ (fun i => 1) qq13 (@Transfer.tr_std qq1 ℝ 1) :); have qq15 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq14 :); have qq17 := (fun (qq16 : ShelfModel.Sample) => qqq0 (qq2 qq16) :);
          (Transfer.doneBase qq1 _ (Transfer.finish _ _ qq15 qq17) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℝ) qq19 :)
        exact Transfer.doneClose _ _ qq21); clear x; intro x)
    calc
      _ ≤ Real.exp x * Real.exp (-x) := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add]; simp
  have := bound (-a/b + (σ/b)^2)
  (set_option backward.isDefEq.respectTransparency false in
   have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let qq3 := htail σ (-a)
   have qq5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let qq6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq5 }
   let qq7 := Tropic.Op.inv qq6 b
   have qq11 := fun (qq4 : Tropic.Good qq6 false false b) => have qq8 := (Iff.mpr (Tropic.Step.inv_good qq6 b qq7 rfl false false) qq4 :); have qq9 := (Iff.mp (Tropic.Step.inv_good qq6 b qq7 rfl true true)
     (Tropic.Step.of_zero _ _ true qq8) :); (@Iff.mp (0 < b) (¬Tropic.Good qq6 true true b) (Tropic.Op.ltNot qq6 (Tropic.Step.zero qq6) b) p qq9 :)
   let qq14 := σ / b
   let qq15 := Tropic.Op.neg qq6 qq14
   let qq16 := Tropic.Op.sub qq6 |qq14| qq15
   let qq17 := -a / b
   let qq18 := htail qq14 qq17
   let qq19 := Tropic.Op.sub qq6 qq18 (|qq14| + |qq17|)
   let qq20 := Tropic.Op.sub qq6 |qq14| qq14
   let qq21 := qq14 ^ 2
   let qq22 := qq17 + qq21
   let qq23 := Tropic.Step.one qq6
   let qq24 := -qq22 + 1
   let qq25 := Tropic.Op.neg qq6 qq17
   let qq26 := b * qq18
   let qq27 := hexp qq22
   let qq28 := qq27 * qq24
   let qq29 : (Tropic.Basis qq6) := { base := 67, env := Tropic.fork qq6 14 (Tropic.fork qq6 6 (Tropic.fork qq6 2 (Tropic.fork qq6 0 (fun h => b) (Tropic.fork qq6 1 (fun h => a) fun h => σ)) (Tropic.fork qq6 4 (Tropic.fork qq6 3 (fun h =>
                                        -a) fun h => qq7) (Tropic.fork qq6 5 (fun h => qq17) fun h => qq14))) (Tropic.fork qq6 10 (Tropic.fork qq6 8 (Tropic.fork qq6 7 (fun h => qq19) fun h => qq16) (Tropic.fork qq6 9 (fun h => qq15)
                                        fun h => Tropic.Step.zero qq6)) (Tropic.fork qq6 12 (Tropic.fork qq6 11 (fun h => qq20) fun h => |qq14|) (Tropic.fork qq6 13 (fun h => qq21) fun h => qq22)))) (Tropic.fork qq6 22 (Tropic.fork qq6 18
     (Tropic.fork qq6 16 (Tropic.fork qq6 15 (fun h => -qq22) fun h => qq23) (Tropic.fork qq6 17 (fun h => qq24) fun h => qq25)) (Tropic.fork qq6 20 (Tropic.fork qq6 19 (fun h => Tropic.Op.sub qq6 |qq17| qq25) fun h => |qq17|)
     (Tropic.fork qq6 21 (fun h => |qq14| + |qq17|) fun h => qq18))) (Tropic.fork qq6 26 (Tropic.fork qq6 24 (Tropic.fork qq6 23 (fun h => Tropic.Op.sub qq6 qq3 qq26) fun h => qq26) (Tropic.fork qq6 25 (fun h => qq3) fun h =>
     Tropic.Op.sub qq6 qq18 qq27)) (Tropic.fork qq6 28 (Tropic.fork qq6 27 (fun h => qq27) fun h => Tropic.Op.sub qq6 qq28 qq23) (Tropic.fork qq6 29 (fun h => qq28) fun h => Tropic.Op.sub qq6 |qq17| qq17)))) }
   have qq30 := Tropic.spot_intro qq6 qq29 12 (|qq14|) 67 rfl rfl
   have qq31 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq6 qq29 11 qq20 67 rfl rfl) _ _ (Tropic.spot_intro qq6 qq29 6 qq14 67 rfl rfl) _ _ qq30 (Tropic.Op.subRow qq6 (|qq14|) qq14)
   have qq32 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq6 qq29 8 qq16 67 rfl rfl) _ _ (Tropic.spot_intro qq6 qq29 9 qq15 67 rfl rfl) _ _ qq30 (Tropic.Op.subRow qq6 (|qq14|) qq15)
   have qq33 := Tropic.Lin.rzPlus _ _ _ qq31 _ (Tropic.Lin.rzNeg _ _ _ qq32)
   have qq34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq6 _ qq15 _ (@Tropic.spot_intro qq6 _ 9 qq15 67 rfl rfl) qq14 _ (@Tropic.spot_intro qq6 _ 6 qq14 67 rfl rfl) _ _ (@Tropic.spot_intro qq6 _ 10 _ 67 rfl rfl)
     (@Tropic.Op.negRow qq6 qq14)) _ qq33
   have qq35 := Tropic.spot_intro qq6 qq29 10 (Tropic.Step.zero qq6) 67 rfl rfl
   have qq36 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero qq6)
   have qq37 := Tropic.Lin.ofGood _ _ _ qq16 _ _ _ qq35 (Tropic.Step.of_zero _ _ false qq36)
   have qq38 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq16 _ qq34) (Tropic.Pack.spot (Nat.pow 67 10)) qq37
   let qq43 := Tropic.Step.two qq6
   have qq44 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes qq6 qq29 _ (@Tropic.Lin.radd qq6 qq29 qq17 _ (@Tropic.spot_intro qq6 qq29 5 qq17 67 rfl rfl) qq21 _ (@Tropic.spot_intro qq6 qq29 13 qq21 67 rfl rfl) qq22 _
     (@Tropic.spot_intro qq6 qq29 14 qq22 67 rfl rfl) rfl) 2) _ (@Tropic.Lin.rzTimes qq6 qq29 _ (@Tropic.Lin.radd qq6 qq29 _ _ (@Tropic.spot_intro qq6 qq29 15 _ 67 rfl rfl) qq22 _ (@Tropic.spot_intro qq6 qq29 14 qq22 67 rfl rfl) _ _ qq35
     (@Tropic.Op.negRow qq6 qq22)) 2)
   have qq45 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg qq6 qq29 _ (@Tropic.Lin.radd qq6 qq29 _ _ (@Tropic.spot_intro qq6 qq29 15 _ 67 rfl rfl) qq23 _ (@Tropic.spot_intro qq6 qq29 16 qq23 67 rfl rfl) qq24 _
     (@Tropic.spot_intro qq6 qq29 17 qq24 67 rfl rfl) rfl)) 2
   have qq46 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq6 qq29 _ (@Tropic.Lin.radd qq6 qq29 qq15 _ (Tropic.spot_intro qq6 qq29 9 qq15 67 rfl rfl) qq14 _ (Tropic.spot_intro qq6 qq29 6 qq14 67 rfl rfl) _ _ qq35
     (@Tropic.Op.negRow qq6 qq14))) _ qq31
   have qq47 := Tropic.Lin.rzPlus _ _ _ qq44 _ (Tropic.Lin.rzPlus _ _ _ qq45 _ qq46)
   have qq48 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg qq6 qq29 _ (@Tropic.Lin.radd qq6 qq29 qq25 _ (@Tropic.spot_intro qq6 qq29 18 qq25 67 rfl rfl) qq17 _ (@Tropic.spot_intro qq6 qq29 5 qq17 67 rfl rfl) _ _ qq35
     (@Tropic.Op.negRow qq6 qq17))) 2
   have qq49 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes qq6 qq29 _ (@Tropic.Lin.radd qq6 qq29 _ _ qq30 _ _ (@Tropic.spot_intro qq6 qq29 20 _ 67 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq29 21 _ 67 rfl rfl) rfl) 2) _
     (@Tropic.Lin.rzTimes qq6 qq29 _ (@Tropic.Lin.radd qq6 qq29 qq19 _ (Tropic.spot_intro qq6 qq29 7 qq19 67 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq29 21 _ 67 rfl rfl) qq18 _ (@Tropic.spot_intro qq6 qq29 22 qq18 67 rfl rfl)
     (@Tropic.Op.subRow qq6 qq18 _)) 2)
   have qq50 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes qq6 qq29 _ (@Tropic.Lin.radd qq6 qq29 _ _ (@Tropic.spot_intro qq6 qq29 19 _ 67 rfl rfl) qq25 _ (@Tropic.spot_intro qq6 qq29 18 qq25 67 rfl rfl) _ _
     (@Tropic.spot_intro qq6 qq29 20 _ 67 rfl rfl) (@Tropic.Op.subRow qq6 _ qq25)) 2) _ qq49
   have qq51 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq32 _ qq48) _ qq50
   have qq52 := Tropic.Lin.ofZero _ _ true qq19 _ (Tropic.Lin.rzPlus _ _ _ qq47 _ qq51)
   have qq53 := Tropic.Lin.ofGood _ _ _ qq19 _ _ _ qq35 (Tropic.Step.of_zero _ _ true qq36)
   have qq54 := Tropic.Lin.plus _ _ _ _ _ qq52 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 10))) qq53
   have qq57 := fun (qq55 : ¬Tropic.Good qq6 true false qq23) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ qq55)
   have qq58 := Tropic.Lin.ofGood _ _ _ qq19 _ _ _ (Tropic.spot_intro qq6 qq29 16 qq23 67 rfl rfl) (Classical.byContradiction qq57)
   have qq59 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 67 16)) qq58 2
   have qq60 := Tropic.Lin.ofGood _ _ true qq19 false _ _ (Tropic.spot_intro qq6 qq29 22 qq18 67 rfl rfl) (@And.left _ _ (@htail_bounds qq14 qq17))
   have qq61 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 67 22)) qq60 2
   have qq62 := Tropic.Lin.plus _ _ _ _ _ qq54 _ (Tropic.Lin.plus _ _ _ _ _ qq59 _ qq61)
   have qq66 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg qq6 qq29 _ (@Tropic.Lin.radd qq6 qq29 _ _ (@Tropic.spot_intro qq6 qq29 19 _ 67 rfl rfl) qq25 _ (@Tropic.spot_intro qq6 qq29 18 qq25 67 rfl rfl) _ _
     (@Tropic.spot_intro qq6 qq29 20 _ 67 rfl rfl) (@Tropic.Op.subRow qq6 _ qq25))) 2
   have qq67 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes qq6 qq29 _ (@Tropic.Lin.radd qq6 qq29 qq25 _ (@Tropic.spot_intro qq6 qq29 18 qq25 67 rfl rfl) qq17 _ (Tropic.spot_intro qq6 qq29 5 qq17 67 rfl rfl) _ _ qq35
     (@Tropic.Op.negRow qq6 qq17)) 2) _ qq66
   have qq68 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg qq6 qq29 _ (@Tropic.Lin.radd qq6 qq29 _ _ qq30 _ _ (@Tropic.spot_intro qq6 qq29 20 _ 67 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq29 21 _ 67 rfl rfl) rfl)) 2
   have qq69 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg qq6 qq29 _ (@Tropic.Lin.radd qq6 qq29 qq19 _ (Tropic.spot_intro qq6 qq29 7 qq19 67 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq29 21 _ 67 rfl rfl) qq18 _
     (Tropic.spot_intro qq6 qq29 22 qq18 67 rfl rfl) (@Tropic.Op.subRow qq6 qq18 _))) 2
   have qq70 := Tropic.Lin.rzPlus _ _ _ qq67 _ (Tropic.Lin.rzPlus _ _ _ qq68 _ qq69)
   have qq71 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus qq6 qq29 _ (@Tropic.Lin.radd qq6 qq29 qq15 _ (Tropic.spot_intro qq6 qq29 9 qq15 67 rfl rfl) qq14 _ (Tropic.spot_intro qq6 qq29 6 qq14 67 rfl rfl) _ _ qq35
     (@Tropic.Op.negRow qq6 qq14)) _ (@Tropic.Lin.rzPlus qq6 qq29 _ (@Tropic.Lin.rzNeg qq6 qq29 _ qq31) _ (Tropic.Lin.rzNeg _ _ _ qq32))) _ qq70
   have qq72 := Tropic.Lin.ofGood _ _ _ qq17 _ _ _ qq35 (Tropic.Step.of_zero _ _ false qq36)
   have qq73 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 67 10)) qq72 3
   have qq76 := Tropic.Lin.rzPlus _ _ _ qq31 _ (@Tropic.Lin.rzNeg qq6 qq29 _ (@Tropic.Lin.radd qq6 qq29 qq25 _ (@Tropic.spot_intro qq6 qq29 18 qq25 67 rfl rfl) qq17 _ (Tropic.spot_intro qq6 qq29 5 qq17 67 rfl rfl) _ _ qq35
     (@Tropic.Op.negRow qq6 qq17)))
   have qq77 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq6 qq29 _ _ (@Tropic.spot_intro qq6 qq29 19 _ 67 rfl rfl) qq25 _ (@Tropic.spot_intro qq6 qq29 18 qq25 67 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq29 20 _ 67 rfl rfl)
     (@Tropic.Op.subRow qq6 _ qq25)) _ (@Tropic.Lin.rzPlus qq6 qq29 _ (@Tropic.Lin.radd qq6 qq29 _ _ qq30 _ _ (@Tropic.spot_intro qq6 qq29 20 _ 67 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq29 21 _ 67 rfl rfl) rfl) _
     (@Tropic.Lin.radd qq6 qq29 qq19 _ (Tropic.spot_intro qq6 qq29 7 qq19 67 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq29 21 _ 67 rfl rfl) qq18 _ (Tropic.spot_intro qq6 qq29 22 qq18 67 rfl rfl) (@Tropic.Op.subRow qq6 qq18 _)))
   have qq78 := Tropic.Lin.ofZero _ _ true qq18 _ (Tropic.Lin.rzPlus _ _ _ qq76 _ qq77)
   have qq79 := Tropic.Lin.ofGood _ _ _ qq18 _ _ _ qq35 (Tropic.Step.of_zero _ _ true qq36)
   have qq82 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq6 qq29 16 qq23 67 rfl rfl)
   have qq83 := Tropic.Mag.ofUnit _ _ qq43 _ (Tropic.Mag.negUnit _ _ _ qq82)
   have qq84 := Tropic.Mag.strong _ _ qq43 _ _ _ (Tropic.spot_intro qq6 qq29 0 b 67 rfl rfl) _ _ (Tropic.spot_intro qq6 qq29 1 a 67 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) qa) qq11
   have qq87 := Tropic.spot_intro qq6 qq29 23 (Tropic.Op.sub qq6 qq3 qq26) 67 rfl rfl
   have qq88 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub qq6 qq3 qq26) s)
   have qq103 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro qq6 qq29 0 b 67 rfl rfl) _ _ (Tropic.spot_intro qq6 qq29 4 qq7 67 rfl rfl) rfl qq11
   have qq107 := Tropic.Lin.ofZero _ _ true a _ (@Tropic.Lin.rzNeg qq6 qq29 _ (@Tropic.Lin.radd qq6 qq29 _ _ (Tropic.spot_intro qq6 qq29 3 (-a) 67 rfl rfl) a _ (Tropic.spot_intro qq6 qq29 1 a 67 rfl rfl) _ _ qq35 (@Tropic.Op.negRow qq6 a)))
   have qq108 := Tropic.Lin.ofGood _ _ _ a _ _ _ qq35 (Tropic.Step.of_zero _ _ true qq36)
   have qq112 := @Iff.mp _ (¬Tropic.Cmp qq6 qq43 a b) (Iff.refl (¬Grow 2 a b)) qa
   have qq114 := fun (qq111 : Tropic.Good qq6 true true a) => Tropic.Step.cmp_z _ _ _ _ qq112 (Tropic.Step.sign_zero qq6 a pa qq111)
   have qq116 := fun (qq106 : ¬Tropic.Promo qq6 false a (-a)) => have qq109 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq6 qq29 3 (-a) 67 rfl rfl) qq106 :); have qq110 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 67 10))) qq108 (Tropic.Pack.spot (Nat.pow 67 3)) qq109 :); (Tropic.Lin.finish qq6 qq29 true a true (Tropic.Pack.spot (Nat.pow 67 1)) (Tropic.spot_intro qq6 qq29 1 a 67 rfl rfl) (Tropic.Pack.plus
                                                                                              (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 3)) (Tropic.Pack.spot (Nat.pow 67 1))) (Tropic.Pack.swap
                                                                                              (Tropic.Pack.spot (Nat.pow 67 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 10))) (Tropic.Pack.spot (Nat.pow 67 3))))
                                                                                              (Tropic.Lin.plus _ _ _ _ _ qq107 _ qq110) 0 (@Tropic.checked qq6 qq29 _ 67 rfl rfl) qq114 :)
   have qq117 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq116)
   have qq118 := Tropic.Step.cmp_link _ qq43 _ _ qq117 (Tropic.Step.cmp_z _ _ _ _ qq112)
   have qq121 := fun (qq119 : Tropic.Good qq6 false false qq7) => @Iff.mp (0 < b) (¬Tropic.Good qq6 true true b) (Tropic.Op.ltNot qq6 (Tropic.Step.zero qq6) b) p (@Iff.mp _ _ (Tropic.Step.inv_good qq6 b qq7 rfl true true)
     (@Tropic.Step.of_zero qq6 qq7 _ qq119))
   have qq122 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction qq116)
   have qq125 := fun (qq123 : ¬Tropic.Good qq6 true false qq7) => @Iff.mp (0 < b) (¬Tropic.Good qq6 true true b) (Tropic.Op.ltNot qq6 (Tropic.Step.zero qq6) b) p (@Iff.mp _ _ (Tropic.Step.inv_good qq6 b qq7 rfl true true)
     (@Tropic.Step.sign_cover qq6 qq7 qq123))
   have qq126 := Tropic.Step.prod_sign _ (-a) _ qq17 (Tropic.Op.divRow qq6 (-a) b) true _ (Tropic.Step.sign_cover _ _ qq122) (Classical.byContradiction qq125)
   have qq128 := fun (qq105 : Tropic.Good qq6 true false qq17) => Tropic.Step.prod_nz _ (-a) _ _ (Tropic.Op.divRow qq6 (-a) b) qq118 qq121 (Tropic.Step.sign_zero _ _ qq105 qq126)
   have qq138 := Tropic.spot_intro qq6 qq29 26 (Tropic.Op.sub qq6 qq18 qq27) 67 rfl rfl
   have qq139 := @Iff.mp _ (Tropic.Good qq6 true true (Tropic.Op.sub qq6 qq18 qq27)) (Tropic.Op.leSub qq6 qq18 qq27) e
   have qq153 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq6 qq29 5 qq17 67 rfl rfl) _ _ (Tropic.spot_intro qq6 qq29 13 qq21 67 rfl rfl) _ _ (Tropic.spot_intro qq6 qq29 14 qq22 67 rfl rfl) rfl
   have qq154 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq6 qq29 _ _ (@Tropic.spot_intro qq6 qq29 15 _ 67 rfl rfl) qq22 _ (Tropic.spot_intro qq6 qq29 14 qq22 67 rfl rfl) _ _ qq35 (@Tropic.Op.negRow qq6 qq22)) _
     (@Tropic.Lin.rzNeg qq6 qq29 _ (@Tropic.Lin.radd qq6 qq29 _ _ (@Tropic.spot_intro qq6 qq29 15 _ 67 rfl rfl) qq23 _ (Tropic.spot_intro qq6 qq29 16 qq23 67 rfl rfl) qq24 _ (Tropic.spot_intro qq6 qq29 17 qq24 67 rfl rfl) rfl))
   have qq155 := Tropic.Lin.ofZero _ _ true qq17 _ (Tropic.Lin.rzPlus _ _ _ qq153 _ qq154)
   have qq156 := Tropic.Lin.plus _ _ _ _ _ qq155 (Tropic.Pack.spot (Nat.pow 67 10)) qq72
   have qq157 := Tropic.Lin.ofGood _ _ _ qq17 _ _ _ (Tropic.spot_intro qq6 qq29 16 qq23 67 rfl rfl) (Classical.byContradiction qq57)
   have qq194 := Tropic.spot_intro qq6 qq29 28 (Tropic.Op.sub qq6 qq28 qq23) 67 rfl rfl
   have qq195 := @Iff.mp (qq28 ≤ 1) (Tropic.Good qq6 true true (Tropic.Op.sub qq6 qq28 qq23)) (Tropic.Op.leSub qq6 qq28 qq23) this
   have qq213 := Tropic.checked qq6 qq29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 67 16))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 0))
     (Tropic.Pack.spot (Nat.pow 67 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 24)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 0)) (Tropic.Pack.spot (Nat.pow 67 4))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 3)) (Tropic.Pack.spot (Nat.pow 67 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 67 27)) (Tropic.Pack.spot (Nat.pow 67 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 29)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 25))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 1)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 24)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 25)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 27))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 22)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 25)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 67 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 29))))))))) 67 rfl rfl
   have qq242 := Tropic.Lin.rzPlus _ _ _ qq32 _ (@Tropic.Lin.rzNeg qq6 qq29 _ (@Tropic.Lin.radd qq6 qq29 qq25 _ (@Tropic.spot_intro qq6 qq29 18 qq25 67 rfl rfl) qq17 _ (Tropic.spot_intro qq6 qq29 5 qq17 67 rfl rfl) _ _ qq35
     (@Tropic.Op.negRow qq6 qq17)))
   have qq243 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq6 qq29 _ (@Tropic.Lin.radd qq6 qq29 qq15 _ (Tropic.spot_intro qq6 qq29 9 qq15 67 rfl rfl) qq14 _ (Tropic.spot_intro qq6 qq29 6 qq14 67 rfl rfl) _ _ qq35
     (@Tropic.Op.negRow qq6 qq14))) _ qq242
   have qq244 := Tropic.Lin.ofZero _ _ true qq18 _ (Tropic.Lin.rzPlus _ _ _ qq243 _ qq77)
   have qq245 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 10))) qq79 2
   have qq334 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq6 qq29 18 qq25 67 rfl rfl) _ _ (Tropic.spot_intro qq6 qq29 5 qq17 67 rfl rfl) _ _ qq35 (Tropic.Op.negRow qq6 qq17)
   have qq335 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq6 qq29 _ _ (@Tropic.spot_intro qq6 qq29 30 _ 67 rfl rfl) qq17 _ (Tropic.spot_intro qq6 qq29 5 qq17 67 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq29 20 _ 67 rfl rfl)
     (@Tropic.Op.subRow qq6 _ qq17)) _ (@Tropic.Lin.rzNeg qq6 qq29 _ (@Tropic.Lin.radd qq6 qq29 _ _ (@Tropic.spot_intro qq6 qq29 19 _ 67 rfl rfl) qq25 _ (Tropic.spot_intro qq6 qq29 18 qq25 67 rfl rfl) _ _
     (@Tropic.spot_intro qq6 qq29 20 _ 67 rfl rfl) (@Tropic.Op.subRow qq6 _ qq25)))
   have qq336 := Tropic.Lin.ofZero _ _ true qq17 _ (Tropic.Lin.rzPlus _ _ _ qq334 _ qq335)
   have qq337 := Tropic.Lin.plus _ _ _ _ _ qq336 (Tropic.Pack.spot (Nat.pow 67 10)) qq72
   have qq338 := Tropic.spot_intro qq6 qq29 30 (Tropic.Op.sub qq6 |qq17| qq17) 67 rfl rfl
   have qq340 := Tropic.Lin.ofGood _ _ true qq17 false _ _ (@Tropic.spot_intro qq6 qq29 19 _ 67 rfl rfl) (Tropic.Op.maxY qq6 qq17 qq25)
   have qq343 := fun (qq333 : Tropic.Good qq6 false false (Tropic.Op.sub qq6 |qq17| qq17)) => have qq339 := (Tropic.Lin.ofGood _ _ _ qq17 _ _ _ qq338 (Tropic.Step.of_zero _ _ true qq333) :); have qq341 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 30))) qq339 (Tropic.Pack.spot (Nat.pow 67 19)) qq340 :);
     (Tropic.Lin.finish qq6 qq29 true qq17 false (Tropic.Pack.spot (Nat.pow 67 5)) (Tropic.spot_intro qq6 qq29 5 qq17 67 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 67 18)) (Tropic.Pack.spot (Nat.pow 67 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 30)) (Tropic.Pack.spot (Nat.pow 67 5)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 20)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 19)) (Tropic.Pack.spot (Nat.pow 67 18))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 67 20))))))) (Tropic.Pack.spot (Nat.pow 67 10))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 30))) (Tropic.Pack.spot (Nat.pow 67 19)))) (Tropic.Lin.plus _ _ _ _ _ qq337 _ qq341) 1
        (@Tropic.checked qq6 qq29 _ 67 rfl rfl) qq128 :)
   have qq347 := @Iff.mp _ (Tropic.Good qq6 true true qq19) (@Tropic.Op.leSub qq6 qq18 _) (@And.right _ _ (@htail_bounds qq14 qq17))
   have qq348 := Tropic.Lin.ofGood _ _ _ qq18 _ _ _ (Tropic.spot_intro qq6 qq29 7 qq19 67 rfl rfl) qq347
   have qq358 := Tropic.spot_intro qq6 qq29 19 (Tropic.Op.sub qq6 |qq17| qq25) 67 rfl rfl
   have qq359 := Tropic.Step.of_zero _ (Tropic.Op.sub qq6 |qq17| qq25) true (Tropic.Op.maxComp qq6 qq17 qq25 qq343)
   have qq360 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 19))) (Tropic.Lin.ofGood _ _ _ qq18 _ _ _ qq358 qq359) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 7))) qq348
   have qq364 := Tropic.Mag.ofUnit _ _ qq43 _ (@Tropic.Mag.negUnit qq6 qq29 _ (@Tropic.Mag.ofMul qq6 qq29 _ _ (Tropic.spot_intro qq6 qq29 3 (-a) 67 rfl rfl) qq7 _ (Tropic.spot_intro qq6 qq29 4 qq7 67 rfl rfl) qq17 _
     (Tropic.spot_intro qq6 qq29 5 qq17 67 rfl rfl) (Tropic.Op.divRow qq6 (-a) b) (@Tropic.Step.prod_nz qq6 _ qq7 qq17 (Tropic.Op.divRow qq6 (-a) b) qq118 qq121)))
   have qq365 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq43 _ qq103) _ qq364
   have qq367 := Tropic.Mag.weak _ _ _ qq43 _ _ (Tropic.spot_intro qq6 qq29 1 a 67 rfl rfl) _ _ (Tropic.spot_intro qq6 qq29 3 (-a) 67 rfl rfl) qq117 (Tropic.Step.cmp_z _ _ _ _ qq112) (Tropic.Mag.rootMark qq6 qq43)
   have qq368 := Tropic.Step.prod_nz _ (-a) _ qq17 (Tropic.Op.divRow qq6 (-a) b) qq118 qq121
   have qq371 := Tropic.Lin.ofZero _ _ true qq26 _ (@Tropic.Lin.rzNeg qq6 qq29 _ (@Tropic.Lin.radd qq6 qq29 _ _ qq87 qq26 _ (Tropic.spot_intro qq6 qq29 24 qq26 67 rfl rfl) qq3 _ (Tropic.spot_intro qq6 qq29 25 qq3 67 rfl rfl)
     (@Tropic.Op.subRow qq6 qq3 qq26)))
   have qq373 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub qq6 qq3 qq26) s)
   have qq376 := Tropic.Step.prod_sign qq6 b qq18 qq26 rfl false false (@Iff.mp _ _ (@Tropic.Step.inv_good qq6 b qq7 rfl _ _) (Classical.byContradiction qq125)) (@And.left _ _ (@htail_bounds qq14 qq17))
   have qq388 := Tropic.Lin.ofGood _ _ true qq17 false _ _ (Tropic.spot_intro qq6 qq29 11 qq20 67 rfl rfl) (Tropic.Op.maxX qq6 qq14 qq15)
   have qq389 := Tropic.Lin.ofGood _ _ true qq17 false _ _ (Tropic.spot_intro qq6 qq29 8 qq16 67 rfl rfl) (Tropic.Op.maxY qq6 qq14 qq15)
   have qq390 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 67 11)) qq388 (Tropic.Pack.spot (Nat.pow 67 8)) qq389
   have qq391 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 67 19)) qq340 2
   have qq409 := Tropic.checked qq6 qq29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 2)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 0)) (Tropic.Pack.spot (Nat.pow 67 4))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 3)) (Tropic.Pack.spot (Nat.pow 67 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 5))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 67 2)) (Tropic.Pack.spot (Nat.pow 67 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 6)))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 67 6)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 13)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 67 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 7)))))))) 67 rfl rfl
   have qq446 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq6 qq29 _ (@Tropic.Lin.radd qq6 qq29 qq15 _ (Tropic.spot_intro qq6 qq29 9 qq15 67 rfl rfl) qq14 _ (Tropic.spot_intro qq6 qq29 6 qq14 67 rfl rfl) _ _ qq35
     (@Tropic.Op.negRow qq6 qq14))) _ (@Tropic.Lin.rzPlus qq6 qq29 _ (@Tropic.Lin.rzNeg qq6 qq29 _ qq31) _ qq32)
   have qq447 := Tropic.Lin.ofGood _ _ _ qq20 _ _ _ qq35 (Tropic.Step.of_zero _ _ true qq36)
   have qq448 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq20 _ qq446) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 10))) qq447
   have qq470 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 19))) (@Tropic.Lin.ofGood qq6 qq29 _ qq19 _ _ _ qq358 qq359) 2
   have qq498 := Tropic.checked qq6 qq29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 67 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 3)) (Tropic.Pack.spot (Nat.pow 67 4))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 67 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 2)) (Tropic.Pack.spot (Nat.pow 67 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 5))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 8)))))))) 67 rfl rfl
   have qq500 := fun (qq1 : ¬Much 2 qq3 b) => have qq93 := (fun (qq92 : ¬Tropic.Cmp qq6 qq43 b qq3) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq92) :); have qq96 := (fun (qq91 : Tropic.Good qq6 true true qq3) =>
     have qq94 := (Tropic.Step.sign_zero qq6 qq3 (@And.left _ _ (@htail_bounds σ _)) qq91 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq93) qq11 qq94 :) :); have qq98 := (fun (qq85 : ¬Tropic.Cmp qq6 qq43 qq3 qq26) =>
     have qq86 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq6 qq29 24 qq26 67 rfl rfl) qq85 :); have qq89 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 24))) qq86 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 67 23))) (Tropic.Lin.ofGood _ _ _ qq3 _ _ _ qq87 qq88) :); have qq90 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq6 qq29 _ qq3 _ (@Tropic.Lin.radd qq6 qq29 _ _
     (@Tropic.spot_intro qq6 qq29 23 _ 67 rfl rfl) qq26 _ (Tropic.spot_intro qq6 qq29 24 qq26 67 rfl rfl) qq3 _ (Tropic.spot_intro qq6 qq29 25 qq3 67 rfl rfl) (@Tropic.Op.subRow qq6 qq3 qq26))) _ qq89 :);
     (Tropic.Lin.finish qq6 qq29 true qq3 true (Tropic.Pack.spot (Nat.pow 67 25)) (Tropic.spot_intro qq6 qq29 25 qq3 67 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 23)) (Tropic.Pack.spot
     (Nat.pow 67 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 25)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 23))))) qq90 0
     (@Tropic.checked qq6 qq29 _ 67 rfl rfl) qq96 :) :); have qq99 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq93) qq11 :); have qq100 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq98) qq99 :);
     have qq101 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq6 qq29 0 b 67 rfl rfl) _ _ (Tropic.spot_intro qq6 qq29 22 qq18 67 rfl rfl) _ _ (Tropic.spot_intro qq6 qq29 24 qq26 67 rfl rfl) rfl qq100 :);
     have qq102 := (Tropic.Mag.plus _ _ _ _ qq84 _ (Tropic.Mag.ofUnit _ _ qq43 _ qq101) :); have qq145 := (fun (qq142 : Tropic.Good qq6 true true qq18) => have qq143 := (Tropic.Step.sign_zero qq6 qq18 (@And.left _ _
     (@htail_bounds qq14 qq17)) qq142 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq98) qq99 (Tropic.Step.prod_right qq6 b qq18 qq26 rfl qq143) :) :); have qq147 := (fun (qq136 : ¬Tropic.Promo qq6 true qq18 qq27) =>
     have qq137 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq6 qq29 27 qq27 67 rfl rfl) qq136 :); have qq140 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 27))) qq137 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 67 26))) (Tropic.Lin.ofGood _ _ _ qq18 _ _ _ qq138 qq139) :); have qq141 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq6 qq29 _ qq18 _ (@Tropic.Lin.radd qq6 qq29 _ _
     (@Tropic.spot_intro qq6 qq29 26 _ 67 rfl rfl) qq27 _ (Tropic.spot_intro qq6 qq29 27 qq27 67 rfl rfl) qq18 _ (Tropic.spot_intro qq6 qq29 22 qq18 67 rfl rfl) (@Tropic.Op.subRow qq6 qq18 qq27))) _ qq140 :);
     (Tropic.Lin.finish qq6 qq29 true qq18 true (Tropic.Pack.spot (Nat.pow 67 22)) (Tropic.spot_intro qq6 qq29 22 qq18 67 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 26)) (Tropic.Pack.spot
     (Nat.pow 67 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 22)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 26))))) qq141 0
     (@Tropic.checked qq6 qq29 _ 67 rfl rfl) qq145 :) :); have qq148 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq147) :); have qq151 := (fun (qq149 : Tropic.Good qq6 false false qq18) => Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction qq98) qq99 (Tropic.Step.prod_right qq6 b qq18 qq26 rfl qq149) :); have qq201 := (fun (qq199 : ¬Tropic.Good qq6 true false qq27) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction qq147)
     (Tropic.Step.sign_cover _ _ qq199) :); have qq345 := (fun (qq332 : Tropic.Cmp qq6 qq43 qq18 (Tropic.Op.sub qq6 |qq17| qq25)) => Tropic.Step.cmp_link _ _ _ _ qq332 qq151 (Tropic.Op.maxComp qq6 qq17 qq25 qq343) :);
     have qq346 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro qq6 qq29 19 _ 67 rfl rfl) qq345 :); have qq349 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 19))) qq346 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 67 7))) qq348 :); have qq363 := (fun (qq75 : Tropic.Cmp qq6 qq43 a qq3) => have qq224 := (fun (qq80 : Tropic.Cmp qq6 qq43 qq18 qq17) => have qq131 := (fun (qq104 : Tropic.Good qq6 true false (-a)) =>
     have qq129 := (Tropic.Step.prod_sign qq6 (-a) qq7 qq17 (Tropic.Op.divRow qq6 (-a) b) false false qq104 (Classical.byContradiction qq125) :); (Tropic.Step.promo_sign _ _ _ _ (Tropic.Step.promo_intro _ _ _ _ qq80 qq128) qq129 :) :);
     have qq215 := (fun (qq81 : Tropic.Cmp qq6 qq43 qq3 (-a)) => have qq132 := (Tropic.Step.promo_cmp _ _ _ _ (Tropic.Step.promo_intro _ _ _ _ qq81 qq131) :); have qq133 := (Tropic.Step.prod_nz qq6 (-a) qq7 qq17 (Tropic.Op.divRow qq6
     (-a) b) (Tropic.Step.cmp_link _ qq43 _ _ qq132 qq99) qq121 :); have qq134 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq6 qq29 3 (-a) 67 rfl rfl) _ _ (Tropic.spot_intro qq6 qq29 4 qq7 67 rfl rfl) _ _
     (Tropic.spot_intro qq6 qq29 5 qq17 67 rfl rfl) (Tropic.Op.divRow qq6 (-a) b) qq133 :); have qq135 := (Tropic.Mag.ofUnit _ _ qq43 _ (Tropic.Mag.negUnit _ _ _ qq134) :); have qq172 := (fun (qq158 : Tropic.Cmp qq6 qq43 qq17 qq21) =>
     have qq161 := (fun (qq159 : Tropic.Good qq6 false false σ) => Tropic.Step.cmp_link _ _ _ _ qq158 qq133 (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link qq6 qq14 qq21 1 rfl) (@Tropic.Step.prod_left qq6 σ qq7 qq14
     (@Tropic.Op.divRow qq6 σ b) qq159)) :); have qq162 := (Tropic.Mag.weak _ _ _ qq43 _ _ (Tropic.spot_intro qq6 qq29 2 σ 67 rfl rfl) _ _ (Tropic.spot_intro qq6 qq29 0 b 67 rfl rfl) q qq161 (Tropic.Mag.rootMark qq6 qq43) :);
     have qq163 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ qq162 2) _ (@Tropic.Mag.ofUnit qq6 qq29 qq43 _ (@Tropic.Mag.negUnit qq6 qq29 _ qq103)) :); have qq166 := (fun (qq164 : Tropic.Good qq6 false false qq14) =>
     Tropic.Step.cmp_link _ _ _ _ qq158 qq133 (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link qq6 qq14 qq21 1 rfl) qq164) :); have qq167 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq6 qq29 2 σ 67 rfl rfl) _ _
     (Tropic.spot_intro qq6 qq29 4 qq7 67 rfl rfl) _ _ (Tropic.spot_intro qq6 qq29 6 qq14 67 rfl rfl) (Tropic.Op.divRow qq6 σ b) qq166 :); have qq168 := (Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ qq43 _ qq167) 2 :);
     have qq169 := (Tropic.Mag.plus _ _ _ _ qq163 _ (Tropic.Mag.plus _ _ _ _ qq135 _ qq168) :); have qq170 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq6 qq29 qq43 _ (@Tropic.Mag.ofUnit qq6 qq29 qq43 _ (@Tropic.Mag.ofPow qq6 qq29 qq14 _
     (Tropic.spot_intro qq6 qq29 6 qq14 67 rfl rfl) qq21 _ (Tropic.spot_intro qq6 qq29 13 qq21 67 rfl rfl) 2 rfl qq166)) _ (@Tropic.Mag.weak qq6 qq29 qq43 qq43 a _ (Tropic.spot_intro qq6 qq29 1 a 67 rfl rfl) qq3 _
     (Tropic.spot_intro qq6 qq29 25 qq3 67 rfl rfl) qq75 (Tropic.Step.cmp_z _ _ _ _ qq112) (Tropic.Mag.rootMark qq6 qq43))) _ (@Tropic.Mag.plus qq6 qq29 qq43 _ (@Tropic.Mag.weak qq6 qq29 qq43 qq43 qq3 _
     (Tropic.spot_intro qq6 qq29 25 qq3 67 rfl rfl) _ _ (Tropic.spot_intro qq6 qq29 3 (-a) 67 rfl rfl) qq132 qq99 (Tropic.Mag.rootMark qq6 qq43)) _ (@Tropic.Mag.weak qq6 qq29 qq43 qq43 qq17 _
     (Tropic.spot_intro qq6 qq29 5 qq17 67 rfl rfl) qq21 _ (Tropic.spot_intro qq6 qq29 13 qq21 67 rfl rfl) qq158 qq133 (Tropic.Mag.rootMark qq6 qq43))) :); have qq171 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro qq6 qq29 0 b 67 rfl rfl) _ _ (Tropic.spot_intro qq6 qq29 1 a 67 rfl rfl) qq112 qq11 _ (Tropic.Mag.plus _ _ _ _ qq169 _ qq170) (@Tropic.checked qq6 qq29 _ 67 rfl rfl) :); (Tropic.Mag.finish _ _ qq171 :) :);
     have qq173 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq6 qq29 13 qq21 67 rfl rfl) qq172 :); have qq178 := (Tropic.Step.promo_sign _ _ _ _ (Tropic.Step.promo_intro _ _ _ _ qq81 qq131) :);
     have qq179 := (Tropic.Step.prod_sign _ (-a) _ qq17 (Tropic.Op.divRow qq6 (-a) b) true _ (Tropic.Step.sign_cover _ _ qq178) (Classical.byContradiction qq125) :); have qq181 := (fun (qq177 : Tropic.Good qq6 true false qq17) =>
     Tropic.Step.prod_nz qq6 (-a) qq7 qq17 (Tropic.Op.divRow qq6 (-a) b) (Tropic.Step.cmp_link _ qq43 _ _ qq132 qq99) qq121 (Tropic.Step.sign_zero _ _ qq177 qq179) :); have qq183 := (fun (qq152 : ¬Tropic.Promo qq6 true qq17 qq24) =>
     have qq174 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq6 qq29 17 qq24 67 rfl rfl) qq152 :); have qq175 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 13))) qq173 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 67 17))) qq174 :); have qq176 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 67 16)) qq157 _ qq175 :); (Tropic.Lin.finish qq6 qq29 true qq17 false (Tropic.Pack.spot (Nat.pow 67 5))
     (Tropic.spot_intro qq6 qq29 5 qq17 67 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 5)) (Tropic.Pack.spot (Nat.pow 67 13))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 67 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 15)) (Tropic.Pack.spot (Nat.pow 67 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 10)))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 15)) (Tropic.Pack.spot (Nat.pow 67 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 17))))))) (Tropic.Pack.spot (Nat.pow 67 10))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 67 16)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 17)))))) (Tropic.Lin.plus _ _ _ _ _ qq156 _ qq176) 0
     (@Tropic.checked qq6 qq29 _ 67 rfl rfl) qq181 :) :); have qq184 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq183) :); have qq185 := (Tropic.Step.prod_nz qq6 qq27 qq24 qq28 rfl
     (Tropic.Step.cmp_link _ qq43 _ _ qq148 qq151) (Tropic.Step.cmp_link _ qq43 _ _ qq184 qq133) :); have qq186 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq6 qq29 27 qq27 67 rfl rfl) _ _
     (Tropic.spot_intro qq6 qq29 17 qq24 67 rfl rfl) _ _ (Tropic.spot_intro qq6 qq29 29 qq28 67 rfl rfl) rfl qq185 :); have qq187 := (Tropic.Mag.ofUnit _ _ qq43 _ (Tropic.Mag.negUnit _ _ _ qq186) :); have qq188 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.ofUnit _ _ qq43 _ qq103) _ (Tropic.Mag.plus _ _ _ _ qq135 _ qq187) :); have qq189 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq83 _ qq102) _ qq188 :); have qq190 := (Tropic.Mag.weak _ _ _ qq43 _ _
     (Tropic.spot_intro qq6 qq29 25 qq3 67 rfl rfl) _ _ (Tropic.spot_intro qq6 qq29 3 (-a) 67 rfl rfl) qq132 qq99 (Tropic.Mag.rootMark qq6 qq43) :); have qq191 := (Tropic.Mag.weak _ _ _ qq43 _ _
     (Tropic.spot_intro qq6 qq29 5 qq17 67 rfl rfl) _ _ (Tropic.spot_intro qq6 qq29 17 qq24 67 rfl rfl) qq184 qq133 (Tropic.Mag.rootMark qq6 qq43) :); have qq204 := (fun (qq202 : ¬Tropic.Good qq6 true false qq24) =>
     Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction qq183) (Tropic.Step.sign_cover _ _ qq202) :); have qq205 := (Tropic.Step.prod_sign qq6 qq27 qq24 qq28 rfl false false (Classical.byContradiction qq201)
     (Classical.byContradiction qq204) :); have qq207 := (fun (qq198 : Tropic.Good qq6 true true qq28) => Tropic.Step.prod_nz qq6 qq27 qq24 qq28 rfl (Tropic.Step.cmp_link _ qq43 _ _ qq148 qq151) (Tropic.Step.cmp_link _ qq43 _ _ qq184 qq133)
     (Tropic.Step.sign_zero _ _ qq205 qq198) :); have qq209 := (fun (qq192 : ¬Tropic.Cmp qq6 qq43 qq28 qq23) => have qq193 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq6 qq29 16 qq23 67 rfl rfl) qq192 :);
     have qq196 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 16))) qq193 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 28))) (Tropic.Lin.ofGood _ _ _ qq28 _ _ _ qq194 qq195) :);
     have qq197 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq6 qq29 _ qq28 _ (@Tropic.Lin.radd qq6 qq29 _ _ (@Tropic.spot_intro qq6 qq29 28 _ 67 rfl rfl) qq23 _ (Tropic.spot_intro qq6 qq29 16 qq23 67 rfl rfl) qq28 _
     (Tropic.spot_intro qq6 qq29 29 qq28 67 rfl rfl) (@Tropic.Op.subRow qq6 qq28 qq23))) _ qq196 :); (Tropic.Lin.finish qq6 qq29 true qq28 true (Tropic.Pack.spot (Nat.pow 67 29)) (Tropic.spot_intro qq6 qq29 29 qq28 67 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 28)) (Tropic.Pack.spot (Nat.pow 67 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 29)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 67 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 28))))) qq197 0 (@Tropic.checked qq6 qq29 _ 67 rfl rfl) qq207 :) :); have qq210 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq29 29 qq28 67 rfl rfl) _ _
     (Tropic.spot_intro qq6 qq29 16 qq23 67 rfl rfl) (Classical.byContradiction qq209) qq185 (Tropic.Mag.rootMark qq6 qq43) :); have qq211 := (Tropic.Mag.plus _ _ _ _ qq190 _ (Tropic.Mag.plus _ _ _ _ qq191 _ qq210) :);
     have qq212 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq6 qq29 qq43 _ (@Tropic.Mag.times qq6 qq29 qq43 _ (@Tropic.Mag.weak qq6 qq29 qq43 qq43 a _ (Tropic.spot_intro qq6 qq29 1 a 67 rfl rfl) qq3 _
     (Tropic.spot_intro qq6 qq29 25 qq3 67 rfl rfl) qq75 (Tropic.Step.cmp_z _ _ _ _ qq112) (Tropic.Mag.rootMark qq6 qq43)) 2) _ (@Tropic.Mag.plus qq6 qq29 qq43 _ (@Tropic.Mag.weak qq6 qq29 qq43 qq43 qq3 _
     (Tropic.spot_intro qq6 qq29 25 qq3 67 rfl rfl) qq26 _ (Tropic.spot_intro qq6 qq29 24 qq26 67 rfl rfl) (Classical.byContradiction qq98) qq99 (Tropic.Mag.rootMark qq6 qq43)) _ (@Tropic.Mag.weak qq6 qq29 qq43 qq43 qq18 _
     (Tropic.spot_intro qq6 qq29 22 qq18 67 rfl rfl) qq27 _ (Tropic.spot_intro qq6 qq29 27 qq27 67 rfl rfl) qq148 qq151 (Tropic.Mag.rootMark qq6 qq43)))) _ qq211 :); have qq214 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro qq6 qq29 0 b 67 rfl rfl) _ _ (Tropic.spot_intro qq6 qq29 1 a 67 rfl rfl) qq112 qq11 _ (Tropic.Mag.plus _ _ _ _ qq189 _ qq212) qq213 :); (Tropic.Mag.finish _ _ qq214 :) :); have qq217 := (Tropic.Step.promo_cmp _ _ _ _
     (Tropic.Step.promo_intro _ _ _ _ qq80 qq128) :); have qq220 := (fun (qq216 : Tropic.Good qq6 false false (-a)) => have qq218 := (Tropic.Step.prod_left qq6 (-a) qq7 qq17 (Tropic.Op.divRow qq6 (-a) b) qq216 :);
     (Tropic.Step.cmp_link _ qq43 _ _ qq217 qq151 qq218 :) :); have qq221 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq6 qq29 qq43 _ (@Tropic.Mag.ofMul qq6 qq29 _ _ (Tropic.spot_intro qq6 qq29 3 (-a) 67 rfl rfl) qq7 _
     (Tropic.spot_intro qq6 qq29 4 qq7 67 rfl rfl) qq17 _ (Tropic.spot_intro qq6 qq29 5 qq17 67 rfl rfl) (Tropic.Op.divRow qq6 (-a) b) (@Tropic.Step.cmp_link qq6 qq43 qq18 qq17 qq217 qq151))) _ (@Tropic.Mag.plus qq6 qq29 qq43 _
     (@Tropic.Mag.weak qq6 qq29 qq43 qq43 qq3 _ (Tropic.spot_intro qq6 qq29 25 qq3 67 rfl rfl) qq26 _ (Tropic.spot_intro qq6 qq29 24 qq26 67 rfl rfl) (Classical.byContradiction qq98) qq99 (Tropic.Mag.rootMark qq6 qq43)) _
     (@Tropic.Mag.weak qq6 qq29 qq43 qq43 qq18 _ (Tropic.spot_intro qq6 qq29 22 qq18 67 rfl rfl) qq17 _ (Tropic.spot_intro qq6 qq29 5 qq17 67 rfl rfl) qq217 qq151 (Tropic.Mag.rootMark qq6 qq43))) :); have qq222 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus qq6 qq29 qq43 _ (Tropic.Mag.ofUnit _ _ qq43 _ qq101) _ (@Tropic.Mag.ofUnit qq6 qq29 qq43 _ (@Tropic.Mag.negUnit qq6 qq29 _ qq103))) _ qq221 :); have qq223 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro qq6 qq29 3 (-a) 67 rfl rfl) _ _ (Tropic.spot_intro qq6 qq29 25 qq3 67 rfl rfl) qq215 qq220 _ qq222 (@Tropic.checked qq6 qq29 _ 67 rfl rfl) :); (Tropic.Mag.finish _ _ qq223 :) :);
     have qq225 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro qq6 qq29 5 qq17 67 rfl rfl) qq224 :); have qq226 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 10))) qq79 (Tropic.Pack.spot
     (Nat.pow 67 5)) qq225 :); have qq234 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq29 1 a 67 rfl rfl) _ _ (Tropic.spot_intro qq6 qq29 25 qq3 67 rfl rfl) qq75 (Tropic.Step.cmp_z _ _ _ _ qq112)
     (Tropic.Mag.rootMark qq6 qq43) :); have qq238 := (fun (qq227 : Tropic.Promo qq6 true qq18 qq14) => have qq231 := (fun (qq228 : Tropic.Good qq6 false false σ) => have qq229 := (Tropic.Step.prod_left qq6 σ qq7 qq14
     (Tropic.Op.divRow qq6 σ b) qq228 :); (Tropic.Step.cmp_link _ qq43 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq227) qq151 qq229 :) :); have qq232 := (Tropic.Mag.weak _ _ _ qq43 _ _ (Tropic.spot_intro qq6 qq29 2 σ 67 rfl rfl) _ _
     (Tropic.spot_intro qq6 qq29 0 b 67 rfl rfl) q qq231 (Tropic.Mag.rootMark qq6 qq43) :); have qq233 := (Tropic.Mag.plus _ _ _ _ qq232 _ (@Tropic.Mag.plus qq6 qq29 qq43 _ (Tropic.Mag.ofUnit _ _ qq43 _ qq101) _
     (@Tropic.Mag.ofUnit qq6 qq29 qq43 _ (@Tropic.Mag.negUnit qq6 qq29 _ qq103))) :); have qq235 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq6 qq29 qq43 _ (@Tropic.Mag.ofMul qq6 qq29 σ _
     (Tropic.spot_intro qq6 qq29 2 σ 67 rfl rfl) qq7 _ (Tropic.spot_intro qq6 qq29 4 qq7 67 rfl rfl) qq14 _ (Tropic.spot_intro qq6 qq29 6 qq14 67 rfl rfl) (Tropic.Op.divRow qq6 σ b) (@Tropic.Step.cmp_link qq6 qq43 qq18 qq14
     (Tropic.Step.promo_cmp _ _ _ _ qq227) qq151))) _ qq234 :); have qq236 := (Tropic.Mag.plus _ _ _ _ qq235 _ (@Tropic.Mag.plus qq6 qq29 qq43 _ (@Tropic.Mag.weak qq6 qq29 qq43 qq43 qq3 _
     (Tropic.spot_intro qq6 qq29 25 qq3 67 rfl rfl) qq26 _ (Tropic.spot_intro qq6 qq29 24 qq26 67 rfl rfl) (Classical.byContradiction qq98) qq99 (Tropic.Mag.rootMark qq6 qq43)) _ (@Tropic.Mag.weak qq6 qq29 qq43 qq43 qq18 _
     (Tropic.spot_intro qq6 qq29 22 qq18 67 rfl rfl) qq14 _ (Tropic.spot_intro qq6 qq29 6 qq14 67 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq227) qq151 (Tropic.Mag.rootMark qq6 qq43))) :); have qq237 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro qq6 qq29 0 b 67 rfl rfl) _ _ (Tropic.spot_intro qq6 qq29 1 a 67 rfl rfl) qq112 qq11 _ (Tropic.Mag.plus _ _ _ _ qq233 _ qq236) (@Tropic.checked qq6 qq29 _ 67 rfl rfl) :); (Tropic.Mag.finish _ _ qq237 :) :);
     have qq239 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq6 qq29 6 qq14 67 rfl rfl) qq238 :); have qq315 := (fun (qq246 : Tropic.Promo qq6 false qq18 qq17) => have qq250 := (fun (qq248 : Tropic.Good qq6 true false (-a)) =>
     have qq249 := (Tropic.Step.prod_sign qq6 (-a) qq7 qq17 (Tropic.Op.divRow qq6 (-a) b) false false qq248 (Classical.byContradiction qq125) :); (Tropic.Step.promo_sign _ _ _ _ qq246 qq249 :) :); have qq307 := (fun
     (qq247 : Tropic.Cmp qq6 qq43 qq3 (-a)) => have qq251 := (Tropic.Step.promo_cmp _ _ _ _ (Tropic.Step.promo_intro _ _ _ _ qq247 qq250) :); have qq252 := (Tropic.Step.prod_nz qq6 (-a) qq7 qq17 (Tropic.Op.divRow qq6 (-a) b)
     (Tropic.Step.cmp_link _ qq43 _ _ qq251 qq99) qq121 :); have qq253 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq6 qq29 3 (-a) 67 rfl rfl) _ _ (Tropic.spot_intro qq6 qq29 4 qq7 67 rfl rfl) _ _
     (Tropic.spot_intro qq6 qq29 5 qq17 67 rfl rfl) (Tropic.Op.divRow qq6 (-a) b) qq252 :); have qq254 := (Tropic.Mag.ofUnit _ _ qq43 _ (Tropic.Mag.negUnit _ _ _ qq253) :); have qq270 := (fun (qq256 : Tropic.Cmp qq6 qq43 qq17 qq21) =>
     have qq259 := (fun (qq257 : Tropic.Good qq6 false false σ) => Tropic.Step.cmp_link _ _ _ _ qq256 qq252 (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link qq6 qq14 qq21 1 rfl) (@Tropic.Step.prod_left qq6 σ qq7 qq14
     (Tropic.Op.divRow qq6 σ b) qq257)) :); have qq260 := (Tropic.Mag.weak _ _ _ qq43 _ _ (Tropic.spot_intro qq6 qq29 2 σ 67 rfl rfl) _ _ (Tropic.spot_intro qq6 qq29 0 b 67 rfl rfl) q qq259 (Tropic.Mag.rootMark qq6 qq43) :);
     have qq261 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ qq260 2) _ (@Tropic.Mag.ofUnit qq6 qq29 qq43 _ (@Tropic.Mag.negUnit qq6 qq29 _ qq103)) :); have qq264 := (fun (qq262 : Tropic.Good qq6 false false qq14) =>
     Tropic.Step.cmp_link _ _ _ _ qq256 qq252 (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link qq6 qq14 qq21 1 rfl) qq262) :); have qq265 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq6 qq29 2 σ 67 rfl rfl) _ _
     (Tropic.spot_intro qq6 qq29 4 qq7 67 rfl rfl) _ _ (Tropic.spot_intro qq6 qq29 6 qq14 67 rfl rfl) (Tropic.Op.divRow qq6 σ b) qq264 :); have qq266 := (Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ qq43 _ qq265) 2 :);
     have qq267 := (Tropic.Mag.plus _ _ _ _ qq261 _ (Tropic.Mag.plus _ _ _ _ qq254 _ qq266) :); have qq268 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq6 qq29 qq43 _ (@Tropic.Mag.ofUnit qq6 qq29 qq43 _ (@Tropic.Mag.ofPow qq6 qq29 qq14 _
     (Tropic.spot_intro qq6 qq29 6 qq14 67 rfl rfl) qq21 _ (Tropic.spot_intro qq6 qq29 13 qq21 67 rfl rfl) 2 rfl qq264)) _ qq234) _ (@Tropic.Mag.plus qq6 qq29 qq43 _ (@Tropic.Mag.weak qq6 qq29 qq43 qq43 qq3 _
     (Tropic.spot_intro qq6 qq29 25 qq3 67 rfl rfl) _ _ (Tropic.spot_intro qq6 qq29 3 (-a) 67 rfl rfl) qq251 qq99 (Tropic.Mag.rootMark qq6 qq43)) _ (@Tropic.Mag.weak qq6 qq29 qq43 qq43 qq17 _
     (Tropic.spot_intro qq6 qq29 5 qq17 67 rfl rfl) qq21 _ (Tropic.spot_intro qq6 qq29 13 qq21 67 rfl rfl) qq256 qq252 (Tropic.Mag.rootMark qq6 qq43))) :); have qq269 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro qq6 qq29 0 b 67 rfl rfl) _ _ (Tropic.spot_intro qq6 qq29 1 a 67 rfl rfl) qq112 qq11 _ (Tropic.Mag.plus _ _ _ _ qq267 _ qq268) (@Tropic.checked qq6 qq29 _ 67 rfl rfl) :); (Tropic.Mag.finish _ _ qq269 :) :);
     have qq271 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq6 qq29 13 qq21 67 rfl rfl) qq270 :); have qq276 := (Tropic.Step.promo_sign _ _ _ _ (Tropic.Step.promo_intro _ _ _ _ qq247 qq250) :);
     have qq277 := (Tropic.Step.prod_sign _ (-a) _ qq17 (Tropic.Op.divRow qq6 (-a) b) true _ (Tropic.Step.sign_cover _ _ qq276) (Classical.byContradiction qq125) :); have qq279 := (fun (qq275 : Tropic.Good qq6 true false qq17) =>
     Tropic.Step.prod_nz qq6 (-a) qq7 qq17 (Tropic.Op.divRow qq6 (-a) b) (Tropic.Step.cmp_link _ qq43 _ _ qq251 qq99) qq121 (Tropic.Step.sign_zero _ _ qq275 qq277) :); have qq281 := (fun (qq255 : ¬Tropic.Promo qq6 true qq17 qq24) =>
     have qq272 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq6 qq29 17 qq24 67 rfl rfl) qq255 :); have qq273 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 13))) qq271 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 67 17))) qq272 :); have qq274 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 67 16)) qq157 _ qq273 :); (Tropic.Lin.finish qq6 qq29 true qq17 false (Tropic.Pack.spot (Nat.pow 67 5))
     (Tropic.spot_intro qq6 qq29 5 qq17 67 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 5)) (Tropic.Pack.spot (Nat.pow 67 13))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 67 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 15)) (Tropic.Pack.spot (Nat.pow 67 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 10)))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 15)) (Tropic.Pack.spot (Nat.pow 67 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 17))))))) (Tropic.Pack.spot (Nat.pow 67 10))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 67 16)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 17)))))) (Tropic.Lin.plus _ _ _ _ _ qq156 _ qq274) 0
     (@Tropic.checked qq6 qq29 _ 67 rfl rfl) qq279 :) :); have qq282 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq281) :); have qq283 := (Tropic.Step.prod_nz qq6 qq27 qq24 qq28 rfl
     (Tropic.Step.cmp_link _ qq43 _ _ qq148 qq151) (Tropic.Step.cmp_link _ qq43 _ _ qq282 qq252) :); have qq284 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq6 qq29 27 qq27 67 rfl rfl) _ _
     (Tropic.spot_intro qq6 qq29 17 qq24 67 rfl rfl) _ _ (Tropic.spot_intro qq6 qq29 29 qq28 67 rfl rfl) rfl qq283 :); have qq285 := (Tropic.Mag.ofUnit _ _ qq43 _ (Tropic.Mag.negUnit _ _ _ qq284) :); have qq286 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.ofUnit _ _ qq43 _ qq103) _ (Tropic.Mag.plus _ _ _ _ qq254 _ qq285) :); have qq287 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq83 _ qq102) _ qq286 :); have qq288 := (Tropic.Mag.weak _ _ _ qq43 _ _
     (Tropic.spot_intro qq6 qq29 25 qq3 67 rfl rfl) _ _ (Tropic.spot_intro qq6 qq29 3 (-a) 67 rfl rfl) qq251 qq99 (Tropic.Mag.rootMark qq6 qq43) :); have qq289 := (Tropic.Mag.weak _ _ _ qq43 _ _
     (Tropic.spot_intro qq6 qq29 5 qq17 67 rfl rfl) _ _ (Tropic.spot_intro qq6 qq29 17 qq24 67 rfl rfl) qq282 qq252 (Tropic.Mag.rootMark qq6 qq43) :); have qq297 := (fun (qq295 : ¬Tropic.Good qq6 true false qq24) =>
     Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction qq281) (Tropic.Step.sign_cover _ _ qq295) :); have qq298 := (Tropic.Step.prod_sign qq6 qq27 qq24 qq28 rfl false false (Classical.byContradiction qq201)
     (Classical.byContradiction qq297) :); have qq300 := (fun (qq294 : Tropic.Good qq6 true true qq28) => Tropic.Step.prod_nz qq6 qq27 qq24 qq28 rfl (Tropic.Step.cmp_link _ qq43 _ _ qq148 qq151) (Tropic.Step.cmp_link _ qq43 _ _ qq282 qq252)
     (Tropic.Step.sign_zero _ _ qq298 qq294) :); have qq302 := (fun (qq290 : ¬Tropic.Cmp qq6 qq43 qq28 qq23) => have qq291 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq6 qq29 16 qq23 67 rfl rfl) qq290 :);
     have qq292 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 16))) qq291 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 28))) (Tropic.Lin.ofGood _ _ _ qq28 _ _ _ qq194 qq195) :);
     have qq293 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq6 qq29 _ qq28 _ (@Tropic.Lin.radd qq6 qq29 _ _ qq194 qq23 _ (Tropic.spot_intro qq6 qq29 16 qq23 67 rfl rfl) qq28 _ (Tropic.spot_intro qq6 qq29 29 qq28 67 rfl rfl)
     (@Tropic.Op.subRow qq6 qq28 qq23))) _ qq292 :); (Tropic.Lin.finish qq6 qq29 true qq28 true (Tropic.Pack.spot (Nat.pow 67 29)) (Tropic.spot_intro qq6 qq29 29 qq28 67 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 67 28)) (Tropic.Pack.spot (Nat.pow 67 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 29)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 16))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 67 28))))) qq293 0 (@Tropic.checked qq6 qq29 _ 67 rfl rfl) qq300 :) :); have qq303 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq29 29 qq28 67 rfl rfl) _ _ (Tropic.spot_intro qq6 qq29 16 qq23 67 rfl rfl)
     (Classical.byContradiction qq302) qq283 (Tropic.Mag.rootMark qq6 qq43) :); have qq304 := (Tropic.Mag.plus _ _ _ _ qq288 _ (Tropic.Mag.plus _ _ _ _ qq289 _ qq303) :); have qq305 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus qq6 qq29 qq43 _ (@Tropic.Mag.times qq6 qq29 qq43 _ qq234 2) _ (@Tropic.Mag.plus qq6 qq29 qq43 _ (@Tropic.Mag.weak qq6 qq29 qq43 qq43 qq3 _ (Tropic.spot_intro qq6 qq29 25 qq3 67 rfl rfl) qq26 _
     (Tropic.spot_intro qq6 qq29 24 qq26 67 rfl rfl) (Classical.byContradiction qq98) qq99 (Tropic.Mag.rootMark qq6 qq43)) _ (@Tropic.Mag.weak qq6 qq29 qq43 qq43 qq18 _ (Tropic.spot_intro qq6 qq29 22 qq18 67 rfl rfl) qq27 _
     (Tropic.spot_intro qq6 qq29 27 qq27 67 rfl rfl) qq148 qq151 (Tropic.Mag.rootMark qq6 qq43)))) _ qq304 :); have qq306 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq29 0 b 67 rfl rfl) _ _
     (Tropic.spot_intro qq6 qq29 1 a 67 rfl rfl) qq112 qq11 _ (Tropic.Mag.plus _ _ _ _ qq287 _ qq305) qq213 :); (Tropic.Mag.finish _ _ qq306 :) :); have qq311 := (fun (qq308 : Tropic.Good qq6 false false (-a)) =>
     have qq309 := (Tropic.Step.prod_left qq6 (-a) qq7 qq17 (Tropic.Op.divRow qq6 (-a) b) qq308 :); (Tropic.Step.cmp_link _ qq43 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq246) qq151 qq309 :) :); have qq312 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit qq6 qq29 qq43 _ (@Tropic.Mag.ofMul qq6 qq29 _ _ (Tropic.spot_intro qq6 qq29 3 (-a) 67 rfl rfl) qq7 _ (Tropic.spot_intro qq6 qq29 4 qq7 67 rfl rfl) qq17 _ (Tropic.spot_intro qq6 qq29 5 qq17 67 rfl rfl)
     (Tropic.Op.divRow qq6 (-a) b) (@Tropic.Step.cmp_link qq6 qq43 qq18 qq17 (Tropic.Step.promo_cmp _ _ _ _ qq246) qq151))) _ (@Tropic.Mag.plus qq6 qq29 qq43 _ (@Tropic.Mag.weak qq6 qq29 qq43 qq43 qq3 _
     (Tropic.spot_intro qq6 qq29 25 qq3 67 rfl rfl) qq26 _ (Tropic.spot_intro qq6 qq29 24 qq26 67 rfl rfl) (Classical.byContradiction qq98) qq99 (Tropic.Mag.rootMark qq6 qq43)) _ (@Tropic.Mag.weak qq6 qq29 qq43 qq43 qq18 _
     (Tropic.spot_intro qq6 qq29 22 qq18 67 rfl rfl) qq17 _ (Tropic.spot_intro qq6 qq29 5 qq17 67 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq246) qq151 (Tropic.Mag.rootMark qq6 qq43))) :); have qq313 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus qq6 qq29 qq43 _ (Tropic.Mag.ofUnit _ _ qq43 _ qq101) _ (@Tropic.Mag.ofUnit qq6 qq29 qq43 _ (@Tropic.Mag.negUnit qq6 qq29 _ qq103))) _ qq312 :); have qq314 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro qq6 qq29 3 (-a) 67 rfl rfl) _ _ (Tropic.spot_intro qq6 qq29 25 qq3 67 rfl rfl) qq307 qq311 _ qq313 (@Tropic.checked qq6 qq29 _ 67 rfl rfl) :); (Tropic.Mag.finish _ _ qq314 :) :);
     have qq316 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq6 qq29 5 qq17 67 rfl rfl) qq315 :); have qq317 := (Tropic.Lin.plus _ _ _ _ _ qq245 (Tropic.Pack.spot (Nat.pow 67 5)) qq316 :); have qq328 := (fun
     (qq318 : Tropic.Promo qq6 false qq18 qq14) => have qq322 := (fun (qq319 : Tropic.Good qq6 false false σ) => have qq320 := (Tropic.Step.prod_left qq6 σ qq7 qq14 (Tropic.Op.divRow qq6 σ b) qq319 :); (Tropic.Step.cmp_link _ qq43 _ _
     (Tropic.Step.promo_cmp _ _ _ _ qq318) qq151 qq320 :) :); have qq323 := (Tropic.Mag.weak _ _ _ qq43 _ _ (Tropic.spot_intro qq6 qq29 2 σ 67 rfl rfl) _ _ (Tropic.spot_intro qq6 qq29 0 b 67 rfl rfl) q qq322
     (Tropic.Mag.rootMark qq6 qq43) :); have qq324 := (Tropic.Mag.plus _ _ _ _ qq323 _ (@Tropic.Mag.plus qq6 qq29 qq43 _ (Tropic.Mag.ofUnit _ _ qq43 _ qq101) _ (@Tropic.Mag.ofUnit qq6 qq29 qq43 _ (@Tropic.Mag.negUnit qq6 qq29 _ qq103))) :);
     have qq325 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq6 qq29 qq43 _ (@Tropic.Mag.ofMul qq6 qq29 σ _ (Tropic.spot_intro qq6 qq29 2 σ 67 rfl rfl) qq7 _ (Tropic.spot_intro qq6 qq29 4 qq7 67 rfl rfl) qq14 _
     (Tropic.spot_intro qq6 qq29 6 qq14 67 rfl rfl) (Tropic.Op.divRow qq6 σ b) (@Tropic.Step.cmp_link qq6 qq43 qq18 qq14 (Tropic.Step.promo_cmp _ _ _ _ qq318) qq151))) _ qq234 :); have qq326 := (Tropic.Mag.plus _ _ _ _ qq325 _
     (@Tropic.Mag.plus qq6 qq29 qq43 _ (@Tropic.Mag.weak qq6 qq29 qq43 qq43 qq3 _ (Tropic.spot_intro qq6 qq29 25 qq3 67 rfl rfl) qq26 _ (Tropic.spot_intro qq6 qq29 24 qq26 67 rfl rfl) (Classical.byContradiction qq98) qq99
     (Tropic.Mag.rootMark qq6 qq43)) _ (@Tropic.Mag.weak qq6 qq29 qq43 qq43 qq18 _ (Tropic.spot_intro qq6 qq29 22 qq18 67 rfl rfl) qq14 _ (Tropic.spot_intro qq6 qq29 6 qq14 67 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq318) qq151
     (Tropic.Mag.rootMark qq6 qq43))) :); have qq327 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq29 0 b 67 rfl rfl) _ _ (Tropic.spot_intro qq6 qq29 1 a 67 rfl rfl) qq112 qq11 _ (Tropic.Mag.plus _ _ _ _ qq324 _ qq326)
     (@Tropic.checked qq6 qq29 _ 67 rfl rfl) :); (Tropic.Mag.finish _ _ qq327 :) :); have qq329 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq6 qq29 6 qq14 67 rfl rfl) qq328 :); have qq352 := (fun
     (qq241 : ¬Tropic.Cmp qq6 qq43 qq18 qq16) => have qq330 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq6 qq29 8 qq16 67 rfl rfl) qq241 :); have qq331 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 67 6)) qq329
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 8))) qq330 :); have qq350 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ qq244 _ qq317) _ (Tropic.Lin.plus _ _ _ _ _ qq331 _ qq349) :);
     (Tropic.Lin.finish qq6 qq29 true qq18 true (Tropic.Pack.spot (Nat.pow 67 22)) (Tropic.spot_intro qq6 qq29 22 qq18 67 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 9)) (Tropic.Pack.spot (Nat.pow 67 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 8))
     (Tropic.Pack.spot (Nat.pow 67 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 12)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 18)) (Tropic.Pack.spot (Nat.pow 67 5))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 67 10))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 19)) (Tropic.Pack.spot (Nat.pow 67 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 20))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 12)) (Tropic.Pack.spot (Nat.pow 67 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 21)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 67 7)) (Tropic.Pack.spot (Nat.pow 67 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 22))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 10))) 2) (Tropic.Pack.spot
     (Nat.pow 67 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 19))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 67 7)))))) qq350 0 (@Tropic.checked qq6 qq29 _ 67 rfl rfl) qq145 :) :); have qq354 := (fun (qq240 : ¬Tropic.Good qq6 false false qq20) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq352) qq151
     (Tropic.Op.maxComp qq6 qq14 qq15 qq240) :); have qq355 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction qq354) :); have qq356 := (Tropic.Lin.ofGood _ _ _ qq18 _ _ _ (Tropic.spot_intro qq6 qq29 11 qq20 67 rfl rfl) qq355 :);
     have qq357 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 6))) qq239 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 11))) qq356 :); have qq361 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ qq78 _ qq226) _ (Tropic.Lin.plus _ _ _ _ _ qq357 _ qq360) :); (Tropic.Lin.finish qq6 qq29 true qq18 true (Tropic.Pack.spot (Nat.pow 67 22)) (Tropic.spot_intro qq6 qq29 22 qq18 67 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 11)) (Tropic.Pack.spot (Nat.pow 67 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 12)))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 18)) (Tropic.Pack.spot (Nat.pow 67 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 10)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 67 19)) (Tropic.Pack.spot (Nat.pow 67 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 20)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 12)) (Tropic.Pack.spot (Nat.pow 67 20)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 21)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 7)) (Tropic.Pack.spot (Nat.pow 67 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 22)))))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 10))) (Tropic.Pack.spot (Nat.pow 67 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 6))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 67 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 7)))))) qq361 0 (@Tropic.checked qq6 qq29 _ 67 rfl rfl) qq145 :) :);
     have qq366 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq6 qq29 qq43 _ (@Tropic.Mag.negUnit qq6 qq29 _ qq101)) _ qq365 :); have qq378 := (fun (qq375 : Tropic.Good qq6 true true qq26) => Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction qq98) qq99 (Tropic.Step.sign_zero _ _ qq376 qq375) :); have qq380 := (fun (qq370 : ¬Tropic.Cmp qq6 qq43 qq26 qq3) => have qq372 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro qq6 qq29 25 qq3 67 rfl rfl) qq370 :); have qq374 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 25))) qq372 (Tropic.Pack.spot (Nat.pow 67 23))
     (Tropic.Lin.ofGood _ _ _ qq26 _ _ _ qq87 qq373) :); (Tropic.Lin.finish qq6 qq29 true qq26 true (Tropic.Pack.spot (Nat.pow 67 24)) (Tropic.spot_intro qq6 qq29 24 qq26 67 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 23)) (Tropic.Pack.spot (Nat.pow 67 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 25))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 25))) (Tropic.Pack.spot
     (Nat.pow 67 23)))) (Tropic.Lin.plus _ _ _ _ _ qq371 _ qq374) 0 (@Tropic.checked qq6 qq29 _ 67 rfl rfl) qq378 :) :); have qq381 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq29 24 qq26 67 rfl rfl) _ _
     (Tropic.spot_intro qq6 qq29 25 qq3 67 rfl rfl) (Classical.byContradiction qq380) qq100 (Tropic.Mag.rootMark qq6 qq43) :); have qq384 := (fun (qq74 : Tropic.Cmp qq6 qq43 qq17 qq18) => have qq369 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro qq6 qq29 5 qq17 67 rfl rfl) _ _ (Tropic.spot_intro qq6 qq29 22 qq18 67 rfl rfl) qq74 qq368 (Tropic.Mag.rootMark qq6 qq43) :); have qq382 := (Tropic.Mag.plus _ _ _ _ qq367 _ (Tropic.Mag.plus _ _ _ _ qq369 _ qq381) :);
     have qq383 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq29 25 qq3 67 rfl rfl) _ _ (Tropic.spot_intro qq6 qq29 1 a 67 rfl rfl) qq363 qq99 _ (Tropic.Mag.plus _ _ _ _ qq366 _ qq382)
     (@Tropic.checked qq6 qq29 _ 67 rfl rfl) :); (Tropic.Mag.finish _ _ qq383 :) :); have qq385 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq6 qq29 22 qq18 67 rfl rfl) qq384 :); have qq386 := (Tropic.Lin.times _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 22))) qq385 2 :); have qq387 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq17 _ qq71) _ (Tropic.Lin.plus _ _ _ _ _ qq73 _ qq386) :); have qq396 := (fun
     (qq65 : ¬Tropic.Cmp qq6 qq43 qq17 qq19) => have qq392 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro qq6 qq29 7 qq19 67 rfl rfl) qq65 :); have qq393 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 67 7)) qq392 2 :); have qq394 := (Tropic.Lin.plus _ _ _ _ _ qq390 _ (Tropic.Lin.plus _ _ _ _ _ qq391 _ qq393) :); (Tropic.Lin.finish qq6 qq29 true qq17 false (Tropic.Pack.spot (Nat.pow 67 5))
     (Tropic.spot_intro qq6 qq29 5 qq17 67 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 9)) (Tropic.Pack.spot (Nat.pow 67 6)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 11)) (Tropic.Pack.spot (Nat.pow 67 6))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 67 12))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 8)) (Tropic.Pack.spot (Nat.pow 67 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 12))))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 18)) (Tropic.Pack.spot (Nat.pow 67 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 10)))) 2) (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 19)) (Tropic.Pack.spot (Nat.pow 67 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 20))))) 2)) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 12)) (Tropic.Pack.spot (Nat.pow 67 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 21))))) 2) (Tropic.Pack.times (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 7)) (Tropic.Pack.spot (Nat.pow 67 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 22))))) 2)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 67 10)) 3) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 22))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 11)) (Tropic.Pack.spot (Nat.pow 67 8))) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 67 19)) 2) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 67 7)) 2)))) (Tropic.Lin.plus _ _ _ _ _ qq387 _ qq394) 1 (@Tropic.checked qq6 qq29 _ 67 rfl rfl) qq128 :) :);
     have qq397 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq396) qq368 :); have qq411 := (fun (qq63 : Tropic.Cmp qq6 qq43 qq19 qq21) => have qq399 := (fun (qq64 : Tropic.Good qq6 false false σ) =>
     Tropic.Step.cmp_link _ _ _ _ qq63 qq397 (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link qq6 qq14 qq21 1 rfl) (@Tropic.Step.prod_left qq6 σ qq7 qq14 (Tropic.Op.divRow qq6 σ b) qq64)) :); have qq400 := (Tropic.Mag.weak _ _ _ qq43 _ _
     (Tropic.spot_intro qq6 qq29 2 σ 67 rfl rfl) _ _ (Tropic.spot_intro qq6 qq29 0 b 67 rfl rfl) q qq399 (Tropic.Mag.rootMark qq6 qq43) :); have qq401 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ qq400 2) _
     (@Tropic.Mag.ofUnit qq6 qq29 qq43 _ (@Tropic.Mag.negUnit qq6 qq29 _ qq103)) :); have qq404 := (fun (qq402 : Tropic.Good qq6 false false qq14) => Tropic.Step.cmp_link _ _ _ _ qq63 qq397 (@Iff.mpr _ _
     (@Tropic.Step.pow_zero_link qq6 qq14 qq21 1 rfl) qq402) :); have qq405 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq6 qq29 2 σ 67 rfl rfl) _ _ (Tropic.spot_intro qq6 qq29 4 qq7 67 rfl rfl) _ _
     (Tropic.spot_intro qq6 qq29 6 qq14 67 rfl rfl) (Tropic.Op.divRow qq6 σ b) qq404 :); have qq406 := (Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ qq43 _ qq405) 2 :); have qq407 := (Tropic.Mag.plus _ _ _ _ qq401 _
     (Tropic.Mag.plus _ _ _ _ qq364 _ qq406) :); have qq408 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq6 qq29 qq43 _ (@Tropic.Mag.ofUnit qq6 qq29 qq43 _ (@Tropic.Mag.ofPow qq6 qq29 qq14 _
     (Tropic.spot_intro qq6 qq29 6 qq14 67 rfl rfl) qq21 _ (Tropic.spot_intro qq6 qq29 13 qq21 67 rfl rfl) 2 rfl qq404)) _ qq367) _ (@Tropic.Mag.plus qq6 qq29 qq43 _ (@Tropic.Mag.weak qq6 qq29 qq43 qq43 qq17 _
     (Tropic.spot_intro qq6 qq29 5 qq17 67 rfl rfl) qq19 _ (Tropic.spot_intro qq6 qq29 7 qq19 67 rfl rfl) (Classical.byContradiction qq396) qq368 (Tropic.Mag.rootMark qq6 qq43)) _ (@Tropic.Mag.weak qq6 qq29 qq43 qq43 qq19 _
     (Tropic.spot_intro qq6 qq29 7 qq19 67 rfl rfl) qq21 _ (Tropic.spot_intro qq6 qq29 13 qq21 67 rfl rfl) qq63 qq397 (Tropic.Mag.rootMark qq6 qq43))) :); have qq410 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro qq6 qq29 0 b 67 rfl rfl) _ _ (Tropic.spot_intro qq6 qq29 1 a 67 rfl rfl) qq112 qq11 _ (Tropic.Mag.plus _ _ _ _ qq407 _ qq408) qq409 :); (Tropic.Mag.finish _ _ qq410 :) :);
     have qq412 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq6 qq29 13 qq21 67 rfl rfl) qq411 :); have qq413 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 13))) qq412 2 :);
     have qq421 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq29 25 qq3 67 rfl rfl) _ _ (Tropic.spot_intro qq6 qq29 24 qq26 67 rfl rfl) (Classical.byContradiction qq98) qq99 (Tropic.Mag.rootMark qq6 qq43) :);
     have qq422 := (Tropic.Mag.weak _ _ _ qq43 _ _ (Tropic.spot_intro qq6 qq29 22 qq18 67 rfl rfl) _ _ (Tropic.spot_intro qq6 qq29 27 qq27 67 rfl rfl) qq148 qq151 (Tropic.Mag.rootMark qq6 qq43) :); have qq440 := (fun
     (qq414 : Tropic.Promo qq6 true qq19 qq24) => have qq415 := (Tropic.Step.cmp_link _ qq43 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq414) qq397 :); have qq416 := (Tropic.Step.prod_nz qq6 qq27 qq24 qq28 rfl
     (Tropic.Step.cmp_link _ qq43 _ _ qq148 qq151) qq415 :); have qq417 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq6 qq29 27 qq27 67 rfl rfl) _ _ (Tropic.spot_intro qq6 qq29 17 qq24 67 rfl rfl) _ _
     (Tropic.spot_intro qq6 qq29 29 qq28 67 rfl rfl) rfl qq416 :); have qq418 := (Tropic.Mag.ofUnit _ _ qq43 _ (Tropic.Mag.negUnit _ _ _ qq417) :); have qq419 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq43 _ qq103) _
     (Tropic.Mag.plus _ _ _ _ qq364 _ qq418) :); have qq420 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq6 qq29 qq43 _ qq83 _ (@Tropic.Mag.plus qq6 qq29 qq43 _ (@Tropic.Mag.weak qq6 qq29 qq43 qq43 b _
     (Tropic.spot_intro qq6 qq29 0 b 67 rfl rfl) qq3 _ (Tropic.spot_intro qq6 qq29 25 qq3 67 rfl rfl) (Classical.byContradiction qq93) qq11 (Tropic.Mag.rootMark qq6 qq43)) _ (Tropic.Mag.ofUnit _ _ qq43 _ qq101))) _ qq419 :);
     have qq430 := (fun (qq428 : ¬Tropic.Good qq6 true false qq24) => Tropic.Step.promo_sign _ _ _ _ qq414 (Tropic.Step.sign_cover _ _ qq428) :); have qq431 := (Tropic.Step.prod_sign qq6 qq27 qq24 qq28 rfl false false
     (Classical.byContradiction qq201) (Classical.byContradiction qq430) :); have qq433 := (fun (qq427 : Tropic.Good qq6 true true qq28) => Tropic.Step.prod_nz qq6 qq27 qq24 qq28 rfl (Tropic.Step.cmp_link _ qq43 _ _ qq148 qq151) qq415
     (Tropic.Step.sign_zero _ _ qq431 qq427) :); have qq435 := (fun (qq423 : ¬Tropic.Cmp qq6 qq43 qq28 qq23) => have qq424 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq6 qq29 16 qq23 67 rfl rfl) qq423 :);
     have qq425 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 16))) qq424 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 28))) (Tropic.Lin.ofGood _ _ _ qq28 _ _ _ qq194 qq195) :);
     have qq426 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq6 qq29 _ qq28 _ (@Tropic.Lin.radd qq6 qq29 _ _ qq194 qq23 _ (Tropic.spot_intro qq6 qq29 16 qq23 67 rfl rfl) qq28 _ (Tropic.spot_intro qq6 qq29 29 qq28 67 rfl rfl)
     (@Tropic.Op.subRow qq6 qq28 qq23))) _ qq425 :); (Tropic.Lin.finish qq6 qq29 true qq28 true (Tropic.Pack.spot (Nat.pow 67 29)) (Tropic.spot_intro qq6 qq29 29 qq28 67 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 67 28)) (Tropic.Pack.spot (Nat.pow 67 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 29)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 16))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 67 28))))) qq426 0 (@Tropic.checked qq6 qq29 _ 67 rfl rfl) qq433 :) :); have qq436 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq29 29 qq28 67 rfl rfl) _ _ (Tropic.spot_intro qq6 qq29 16 qq23 67 rfl rfl)
     (Classical.byContradiction qq435) qq416 (Tropic.Mag.rootMark qq6 qq43) :); have qq437 := (Tropic.Mag.plus _ _ _ _ qq421 _ (Tropic.Mag.plus _ _ _ _ qq422 _ qq436) :); have qq438 := (Tropic.Mag.plus _ _ _ _ qq437 _
     (@Tropic.Mag.plus qq6 qq29 qq43 _ qq367 _ (@Tropic.Mag.plus qq6 qq29 qq43 _ (@Tropic.Mag.weak qq6 qq29 qq43 qq43 qq17 _ (Tropic.spot_intro qq6 qq29 5 qq17 67 rfl rfl) qq19 _ (Tropic.spot_intro qq6 qq29 7 qq19 67 rfl rfl)
     (Classical.byContradiction qq396) qq368 (Tropic.Mag.rootMark qq6 qq43)) _ (@Tropic.Mag.weak qq6 qq29 qq43 qq43 qq19 _ (Tropic.spot_intro qq6 qq29 7 qq19 67 rfl rfl) qq24 _ (Tropic.spot_intro qq6 qq29 17 qq24 67 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ qq414) qq397 (Tropic.Mag.rootMark qq6 qq43)))) :); have qq439 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq29 0 b 67 rfl rfl) _ _ (Tropic.spot_intro qq6 qq29 1 a 67 rfl rfl) qq112 qq11 _
     (Tropic.Mag.plus _ _ _ _ qq420 _ qq438) (@Tropic.checked qq6 qq29 _ 67 rfl rfl) :); (Tropic.Mag.finish _ _ qq439 :) :); have qq441 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq6 qq29 17 qq24 67 rfl rfl) qq440 :);
     have qq442 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 17))) qq441 2 :); have qq467 := (fun (qq443 : Tropic.Cmp qq6 qq43 qq19 qq20) => have qq451 := (Tropic.Op.maxComp qq6 qq14 qq15
     (Tropic.Step.cmp_link _ _ _ _ qq443 qq397) :); have qq452 := (Tropic.Lin.ofGood _ _ _ qq20 _ _ _ (Tropic.spot_intro qq6 qq29 8 qq16 67 rfl rfl) (Tropic.Step.of_zero _ qq16 true qq451) :); have qq456 := (fun
     (qq454 : Tropic.Good qq6 true true qq20) => have qq455 := (Tropic.Step.sign_zero _ qq20 (Tropic.Op.maxX qq6 qq14 qq15) qq454 :); (Tropic.Step.cmp_link _ _ _ _ qq443 qq397 qq455 :) :); have qq458 := (fun
     (qq445 : ¬Tropic.Promo qq6 false qq20 qq14) => have qq449 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq6 qq29 6 qq14 67 rfl rfl) qq445 :); have qq450 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 67 6)) qq449 2 :); have qq453 := (Tropic.Lin.plus _ _ _ _ _ qq450 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 8))) qq452 :); (Tropic.Lin.finish qq6 qq29 true qq20 true (Tropic.Pack.spot (Nat.pow 67 11))
     (Tropic.spot_intro qq6 qq29 11 qq20 67 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 9)) (Tropic.Pack.spot (Nat.pow 67 6)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 11)) (Tropic.Pack.spot (Nat.pow 67 6))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 67 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 8)) (Tropic.Pack.spot (Nat.pow 67 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 12)))))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 67 10)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 67 6)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 8))))) (Tropic.Lin.plus _ _ _ _ _ qq448 _ qq453) 0
     (@Tropic.checked qq6 qq29 _ 67 rfl rfl) qq456 :) :); have qq459 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq458) :); have qq462 := (fun (qq444 : Tropic.Good qq6 false false σ) =>
     have qq460 := (Tropic.Step.prod_left qq6 σ qq7 qq14 (Tropic.Op.divRow qq6 σ b) qq444 :); (Tropic.Step.cmp_link _ qq43 _ _ qq459 (Tropic.Step.cmp_link _ _ _ _ qq443 qq397) qq460 :) :); have qq463 := (Tropic.Mag.weak _ _ _ qq43 _ _
     (Tropic.spot_intro qq6 qq29 2 σ 67 rfl rfl) _ _ (Tropic.spot_intro qq6 qq29 0 b 67 rfl rfl) q qq462 (Tropic.Mag.rootMark qq6 qq43) :); have qq464 := (Tropic.Mag.plus _ _ _ _ qq364 _ (@Tropic.Mag.ofUnit qq6 qq29 qq43 _
     (@Tropic.Mag.ofMul qq6 qq29 σ _ (Tropic.spot_intro qq6 qq29 2 σ 67 rfl rfl) qq7 _ (Tropic.spot_intro qq6 qq29 4 qq7 67 rfl rfl) qq14 _ (Tropic.spot_intro qq6 qq29 6 qq14 67 rfl rfl) (Tropic.Op.divRow qq6 σ b)
     (@Tropic.Step.cmp_link qq6 qq43 qq20 qq14 qq459 (Tropic.Step.cmp_link _ _ _ _ qq443 qq397)))) :); have qq465 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq463 _ qq464) _ (@Tropic.Mag.plus qq6 qq29 qq43 _
     (@Tropic.Mag.plus qq6 qq29 qq43 _ qq367 _ (@Tropic.Mag.weak qq6 qq29 qq43 qq43 qq17 _ (Tropic.spot_intro qq6 qq29 5 qq17 67 rfl rfl) qq19 _ (Tropic.spot_intro qq6 qq29 7 qq19 67 rfl rfl) (Classical.byContradiction qq396) qq368
     (Tropic.Mag.rootMark qq6 qq43))) _ (@Tropic.Mag.plus qq6 qq29 qq43 _ (@Tropic.Mag.weak qq6 qq29 qq43 qq43 qq19 _ (Tropic.spot_intro qq6 qq29 7 qq19 67 rfl rfl) qq20 _ (Tropic.spot_intro qq6 qq29 11 qq20 67 rfl rfl) qq443 qq397
     (Tropic.Mag.rootMark qq6 qq43)) _ (@Tropic.Mag.weak qq6 qq29 qq43 qq43 qq20 _ (Tropic.spot_intro qq6 qq29 11 qq20 67 rfl rfl) qq14 _ (Tropic.spot_intro qq6 qq29 6 qq14 67 rfl rfl) qq459 (Tropic.Step.cmp_link _ _ _ _ qq443 qq397)
     (Tropic.Mag.rootMark qq6 qq43)))) :); have qq466 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq29 0 b 67 rfl rfl) _ _ (Tropic.spot_intro qq6 qq29 1 a 67 rfl rfl) qq112 qq11 _ qq465
     (@Tropic.checked qq6 qq29 _ 67 rfl rfl) :); (Tropic.Mag.finish _ _ qq466 :) :); have qq468 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq6 qq29 11 qq20 67 rfl rfl) qq467 :); have qq476 := (fun
     (qq474 : Tropic.Good qq6 true false qq19) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq396) qq368 (Tropic.Step.sign_zero _ _ qq474 qq347) :); have qq478 := (fun (qq42 : ¬Tropic.Cmp qq6 qq43 qq19 qq16) =>
     have qq469 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq6 qq29 8 qq16 67 rfl rfl) qq42 :); have qq471 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 8))) qq469 _ qq470 :);
     have qq472 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 11))) qq468 _ qq471 :); have qq473 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ qq413 _ qq442) _ qq472 :);
     (Tropic.Lin.finish qq6 qq29 true qq19 false (Tropic.Pack.spot (Nat.pow 67 7)) (Tropic.spot_intro qq6 qq29 7 qq19 67 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 5)) (Tropic.Pack.spot (Nat.pow 67 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 14)))) 2) (Tropic.Pack.times (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 15)) (Tropic.Pack.spot (Nat.pow 67 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 10)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 15)) (Tropic.Pack.spot (Nat.pow 67 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 17))))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 67 9)) (Tropic.Pack.spot (Nat.pow 67 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 11)) (Tropic.Pack.spot (Nat.pow 67 6)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 12))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 8)) (Tropic.Pack.spot (Nat.pow 67 9))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 67 12)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 18)) (Tropic.Pack.spot (Nat.pow 67 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 10))))) 2))
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 19)) (Tropic.Pack.spot (Nat.pow 67 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 20)))) 2) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 12)) (Tropic.Pack.spot (Nat.pow 67 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 21)))) 2) (Tropic.Pack.times (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 7)) (Tropic.Pack.spot (Nat.pow 67 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 22)))) 2))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 10)))) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 67 16)) 2) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 67 22)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 13))) 2)
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 17))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 11))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 8)))
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 19))) 2))))) (Tropic.Lin.plus _ _ _ _ _ qq62 _ qq473) 1 (@Tropic.checked qq6 qq29 _ 67 rfl rfl) qq476 :) :); have qq480 := (fun
     (qq41 : ¬Tropic.Good qq6 false false qq20) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq478) qq397 (Tropic.Op.maxComp qq6 qq14 qq15 qq41) :); have qq481 := (Tropic.Step.of_zero _ _ true
     (Classical.byContradiction qq480) :); have qq482 := (Tropic.Lin.ofGood _ _ _ qq16 _ _ _ (Tropic.spot_intro qq6 qq29 11 qq20 67 rfl rfl) qq481 :); have qq487 := (fun (qq484 : Tropic.Good qq6 true true qq16) =>
     have qq485 := (Tropic.Step.sign_zero _ qq16 (Tropic.Op.maxY qq6 qq14 qq15) qq484 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq478) qq397 qq485 :) :); have qq489 := (fun (qq13 : ¬Tropic.Promo qq6 true qq16 qq14) =>
     have qq39 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq6 qq29 6 qq14 67 rfl rfl) qq13 :); have qq40 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 6))) qq39 2 :);
     have qq483 := (Tropic.Lin.plus _ _ _ _ _ qq40 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 11))) qq482 :); (Tropic.Lin.finish qq6 qq29 true qq16 true (Tropic.Pack.spot (Nat.pow 67 8)) (@Tropic.spot_intro qq6 _ 8 qq16 67 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 9)) (Tropic.Pack.spot (Nat.pow 67 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 10)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 11)) (Tropic.Pack.spot (Nat.pow 67 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 12)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 67 8)) (Tropic.Pack.spot (Nat.pow 67 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 12))))))) (Tropic.Pack.spot (Nat.pow 67 10))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 67 6))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 11))))) (Tropic.Lin.plus _ _ _ _ _ qq38 _ qq483) 0 (@Tropic.checked qq6 qq29 _ 67 rfl rfl) qq487 :) :); have qq490 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction qq489) :); have qq491 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq478) qq397 :); have qq494 := (fun (qq12 : Tropic.Good qq6 false false σ) =>
     have qq492 := (Tropic.Step.prod_left qq6 σ qq7 qq14 (Tropic.Op.divRow qq6 σ b) qq12 :); (Tropic.Step.cmp_link _ qq43 _ _ qq490 qq491 qq492 :) :); have qq495 := (Tropic.Mag.weak _ _ _ qq43 _ _
     (Tropic.spot_intro qq6 qq29 2 σ 67 rfl rfl) _ _ (Tropic.spot_intro qq6 qq29 0 b 67 rfl rfl) q qq494 (Tropic.Mag.rootMark qq6 qq43) :); have qq496 := (Tropic.Mag.plus _ _ _ _ qq364 _ (@Tropic.Mag.ofUnit qq6 qq29 qq43 _
     (@Tropic.Mag.ofMul qq6 qq29 σ _ (Tropic.spot_intro qq6 qq29 2 σ 67 rfl rfl) qq7 _ (Tropic.spot_intro qq6 qq29 4 qq7 67 rfl rfl) qq14 _ (Tropic.spot_intro qq6 qq29 6 qq14 67 rfl rfl) (Tropic.Op.divRow qq6 σ b)
     (@Tropic.Step.cmp_link qq6 qq43 qq16 qq14 qq490 qq491))) :); have qq497 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq495 _ qq496) _ (@Tropic.Mag.plus qq6 qq29 qq43 _ (@Tropic.Mag.plus qq6 qq29 qq43 _ qq367 _
     (@Tropic.Mag.weak qq6 qq29 qq43 qq43 qq17 _ (Tropic.spot_intro qq6 qq29 5 qq17 67 rfl rfl) qq19 _ (Tropic.spot_intro qq6 qq29 7 qq19 67 rfl rfl) (Classical.byContradiction qq396) qq368 (Tropic.Mag.rootMark qq6 qq43))) _
     (@Tropic.Mag.plus qq6 qq29 qq43 _ (@Tropic.Mag.weak qq6 qq29 qq43 qq43 qq19 _ (Tropic.spot_intro qq6 qq29 7 qq19 67 rfl rfl) qq16 _ (Tropic.spot_intro qq6 qq29 8 qq16 67 rfl rfl) (Classical.byContradiction qq478) qq397
     (Tropic.Mag.rootMark qq6 qq43)) _ (@Tropic.Mag.weak qq6 qq29 qq43 qq43 qq16 _ (Tropic.spot_intro qq6 qq29 8 qq16 67 rfl rfl) qq14 _ (Tropic.spot_intro qq6 qq29 6 qq14 67 rfl rfl) qq490 qq491 (Tropic.Mag.rootMark qq6 qq43)))) :);
     have qq499 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq29 0 b 67 rfl rfl) _ _ (Tropic.spot_intro qq6 qq29 1 a 67 rfl rfl) qq112 qq11 _ qq497 qq498 :); (Tropic.Mag.finish _ _ qq499 :)
   exact Classical.byContradiction qq500)

theorem rtail_ui {b : ℝˢ} {σ a : g.R}
    (p : 0 < b) (q : σ.val ≼ b) (pa : 0 ≤ a) (qa : b ≺ a.val) :
    (rtail σ (-a)).val ≺ b := by
  have h : htail σ.val (-a).val ≺ b := htail_ui p q pa qa
  (set_option backward.isDefEq.respectTransparency false in
   have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let qq3 := R.val (rtail σ (-a))
   have qq5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let qq6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq5 }
   let qq7 := htail (R.val σ) (R.val (-a))
   let qq8 := qq3 - qq7
   let qq10 := Tropic.Step.two qq6
   have qq13 := @Iff.mp _ (¬Tropic.Cmp qq6 qq10 b qq7) (@Iff.refl _) h
   let qq15 := @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (@R.val g 0) qq3
   let qq16 : (Tropic.Basis qq6) := { base := 13, env := Tropic.fork qq6 2 (Tropic.fork qq6 0 (fun h => qq8) (Tropic.fork qq6 1 (fun h => Tropic.Step.one qq6) fun h => qq15)) (Tropic.fork qq6 4 (Tropic.fork qq6 3 (fun h => qq7) fun h =>
     qq3) (Tropic.fork qq6 5 (fun h => b) fun h => Tropic.Step.zero qq6)) }
   have qq19 := Tropic.checked qq6 qq16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))))) 13 rfl rfl
   have qq27 := @Iff.mp _ (Tropic.Good qq6 true false qq3) (@RTrop.le g 0 (rtail σ (-a))) (@rtail_nonneg g σ (-a))
   have qq33 := Tropic.spot_intro qq6 qq16 1 (Tropic.Step.one qq6) 13 rfl rfl
   have qq41 := @Iff.mp _ (¬Tropic.Cmp qq6 (v g) (Tropic.Step.one qq6) qq8) (@Iff.refl _) (@val_rtail g σ (-a))
   have qq44 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq6 qq16 _ (@Tropic.Lin.radd qq6 qq16 qq15 _ (Tropic.spot_intro qq6 qq16 2 qq15 13 rfl rfl) qq3 _ (Tropic.spot_intro qq6 qq16 4 qq3 13 rfl rfl) _ _
     (@Tropic.spot_intro qq6 qq16 6 _ 13 rfl rfl) (@Tropic.Op.subRow qq6 _ qq3))) _ (@Tropic.Lin.rzNeg qq6 qq16 _ (@Tropic.Lin.radd qq6 qq16 qq8 _ (Tropic.spot_intro qq6 qq16 0 qq8 13 rfl rfl) qq7 _
     (Tropic.spot_intro qq6 qq16 3 qq7 13 rfl rfl) qq3 _ (Tropic.spot_intro qq6 qq16 4 qq3 13 rfl rfl) (@Tropic.Op.subRow qq6 qq3 qq7)))
   have qq45 := Tropic.spot_intro qq6 qq16 6 (Tropic.Step.zero qq6) 13 rfl rfl
   have qq46 := Tropic.Lin.ofGood _ _ false qq15 true _ _ qq45 rfl
   have qq47 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false qq15 _ qq44) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) qq46
   have qq61 := Tropic.checked qq6 qq16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))) 13 rfl rfl
   have qq63 := fun (qq1 : ¬Much 2 qq3 b) => have qq12 := (fun (qq11 : ¬Tropic.Cmp qq6 qq10 b qq3) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq11) :); have qq14 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq12)
     (Tropic.Step.cmp_z _ _ _ _ qq13) :); have qq17 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq16 5 b 13 rfl rfl) _ _ (Tropic.spot_intro qq6 qq16 4 qq3 13 rfl rfl) (Classical.byContradiction qq12)
     (Tropic.Step.cmp_z _ _ _ _ qq13) (Tropic.Mag.rootMark qq6 qq10) :); have qq21 := (fun (qq9 : Tropic.Cmp qq6 qq10 qq3 qq7) => have qq18 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq16 4 qq3 13 rfl rfl) _ _
     (Tropic.spot_intro qq6 qq16 3 qq7 13 rfl rfl) qq9 qq14 (Tropic.Mag.rootMark qq6 qq10) :); have qq20 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq16 3 qq7 13 rfl rfl) _ _ (Tropic.spot_intro qq6 qq16 5 b 13 rfl rfl) qq13
     (Tropic.Step.cmp_link _ _ _ _ qq9 qq14) _ (Tropic.Mag.plus _ _ _ _ qq17 _ qq18) qq19 :); (Tropic.Mag.finish _ _ qq20 :) :); have qq22 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq6 qq16 3 qq7 13 rfl rfl) qq21 :);
     have qq29 := (fun (qq26 : Tropic.Good qq6 true true qq3) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq12) (Tropic.Step.cmp_z _ _ _ _ qq13) (Tropic.Step.sign_zero _ _ qq27 qq26) :); have qq31 := (fun
     (qq4 : ¬Tropic.Promo qq6 true qq3 qq8) => have qq23 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq6 qq16 0 qq8 13 rfl rfl) qq4 :); have qq24 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 3))) qq22 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) qq23 :); have qq25 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq6 _ _ qq3 _ (@Tropic.Lin.radd qq6 _ qq8 _
     (@Tropic.spot_intro qq6 _ 0 qq8 13 rfl rfl) qq7 _ (@Tropic.spot_intro qq6 _ 3 qq7 13 rfl rfl) qq3 _ (@Tropic.spot_intro qq6 _ 4 qq3 13 rfl rfl) (@Tropic.Op.subRow qq6 qq3 qq7))) _ qq24 :); (Tropic.Lin.finish qq6 qq16 true qq3 true
     (Tropic.Pack.spot (Nat.pow 13 4)) (@Tropic.spot_intro qq6 _ 4 qq3 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))) qq25 0 (@Tropic.checked qq6 qq16 _ 13 rfl rfl) qq29 :) :);
     have qq32 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq31) :); have qq37 := (fun (qq35 : @Eq (Obj.El (fixed ℝ)) (@R.val g 0) qq3) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq12)
     (Tropic.Step.cmp_z _ _ _ _ qq13) (@Iff.mp _ _ (@Tropic.Op.eqZero qq6 qq3) qq35) :); have qq38 := (Tropic.Op.impApp _ _ (@R.gap g 0 (rtail σ (-a))) (Iff.mpr (@Iff.refl _) qq37) :); have qq40 := (fun (qq34 : ¬Tropic.Cmp qq6 (v g)
     (Tropic.Step.one qq6) qq15) => @Iff.mp _ (¬¬Grow (v g) 1 qq15) (@Iff.refl _) qq38 (@Iff.mpr _ _ (@Iff.refl _) qq34) :); have qq42 := (Tropic.Mag.weak _ _ _ _ _ _ qq33 _ _ (Tropic.spot_intro qq6 qq16 2 qq15 13 rfl rfl)
     (Classical.byContradiction qq40) (Tropic.Step.cmp_z _ _ _ _ qq41) (Tropic.Mag.rootMark qq6 (v g)) :); have qq49 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq40) (Tropic.Step.cmp_z _ _ _ _ qq41) :); have qq54 := (fun
     (qq48 : Tropic.Cmp qq6 qq10 qq15 qq7) => have qq50 := (Tropic.Mag.strong _ _ (v g) _ _ _ (Tropic.spot_intro qq6 qq16 3 qq7 13 rfl rfl) _ _ (Tropic.spot_intro qq6 qq16 5 b 13 rfl rfl) qq13 (Tropic.Step.cmp_link _ _ _ _ qq48 qq49) :);
     have qq51 := (Tropic.Mag.plus _ _ _ _ qq50 _ (@Tropic.Mag.plus qq6 qq16 _ _ (@Tropic.Mag.weak qq6 qq16 _ qq10 qq3 _ (Tropic.spot_intro qq6 qq16 4 qq3 13 rfl rfl) qq8 _ (Tropic.spot_intro qq6 qq16 0 qq8 13 rfl rfl) qq32 qq14
     (@Tropic.Mag.twoMark qq6 _)) _ (@Tropic.Mag.weak qq6 qq16 _ qq10 qq15 _ (Tropic.spot_intro qq6 qq16 2 qq15 13 rfl rfl) qq7 _ (Tropic.spot_intro qq6 qq16 3 qq7 13 rfl rfl) qq48 qq49 (@Tropic.Mag.twoMark qq6 _))) :);
     have qq52 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq6 qq16 _ _ (@Tropic.Mag.weak qq6 qq16 _ qq10 b _ (Tropic.spot_intro qq6 qq16 5 b 13 rfl rfl) qq3 _ (Tropic.spot_intro qq6 qq16 4 qq3 13 rfl rfl) (Classical.byContradiction qq12)
     (Tropic.Step.cmp_z _ _ _ _ qq13) (@Tropic.Mag.twoMark qq6 _)) _ qq42) _ qq51 :); have qq53 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq16 0 qq8 13 rfl rfl) _ _ qq33 qq41
     (Tropic.Step.cmp_link _ qq10 _ _ qq32 qq14) _ qq52 (@Tropic.checked qq6 qq16 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ qq53 :) :); have qq55 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro qq6 qq16 3 qq7 13 rfl rfl) qq54 :); have qq59 := (fun (qq43 : ¬Tropic.Cmp qq6 qq10 qq15 qq8) => have qq56 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq6 qq16 0 qq8 13 rfl rfl) qq43 :);
     have qq57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 3)) qq55 (Tropic.Pack.spot (Nat.pow 13 0)) qq56 :); (Tropic.Lin.finish qq6 qq16 false qq15 true (Tropic.Pack.spot (Nat.pow 13 2))
     (Tropic.spot_intro qq6 qq16 2 qq15 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 4)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Lin.plus _ _ _ _ _ qq47 _ qq57) 0 (@Tropic.checked qq6 qq16 _ 13 rfl rfl) qq49 :) :);
     have qq60 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq16 2 qq15 13 rfl rfl) _ _ (Tropic.spot_intro qq6 qq16 0 qq8 13 rfl rfl) (Classical.byContradiction qq59) qq49 (Tropic.Mag.twoMark qq6 (v g)) :);
     have qq62 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq16 0 qq8 13 rfl rfl) _ _ qq33 qq41 (Tropic.Step.cmp_link _ qq10 _ _ qq32 qq14) _ (Tropic.Mag.plus _ _ _ _ qq42 _ qq60) qq61 :); (Tropic.Mag.finish _ _ qq62 :)
   exact Classical.byContradiction qq63)

end OAI.NumberTheory.RankCircuits.Normal
