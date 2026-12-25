-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Transport.Through

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096
variable {G H D : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₂ : HX.Sig H} {E : HX H κ₂}
variable {V : E.Obj} {O : C.Obj} (v : Vertical D V O)

def logF (x : ℝˢ) := hlog (1 + max x 0)
theorem legal_logF : Legal logF := by unfold logF; exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fun ρ => Real.log ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ)
  (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (legal_auto
  (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty 1) J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => max ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
  (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) ‹Plot x›) (legal_auto 0 J))))))

theorem logF_bounds (x) : 0 ≤ logF x ∧ logF x ≤ max x 0 := by
  unfold logF
  (suffices q0 : ∀ (x : ℝ), 0 ≤ Real.log (1 + max x 0) ∧ Real.log (1 + max x 0) ≤ max x 0 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q5 := 1 + max x 0
      have q23 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q6 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 1) :); have q21 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) q7 (@Transfer.tr_std q1 ℝ 0) :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMaxHy._proof_1 ℝ Real.instMax x 0) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (max x 0) _ (fun i => max (q2 i) 0) q6 q9 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instAddHy._proof_1 ℝ Real.instAdd 1 (max x 0)) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q5 _ (fun i => 1 + max (q2 i) 0) (@Transfer.Prog.models_empty q1) q11 :);
        have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q5) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog q5) _ (fun i => Real.log (1 + max (q2 i) 0)) q4 q13 :);
        have q15 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog q5) _ (fun i => Real.log (1 + max (q2 i) 0))
        (@Transfer.Prog.models_empty q1) q13 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (max x 0) _ (fun i => max (q2 i) 0) q16 q9 :); have q18 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q17 :);
        have q20 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q15 q18) (fun (q19 : ShelfModel.Sample) => q0 (q2 q19)) :); (Transfer.doneBase q1 _ q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q21 :)
      exact Transfer.doneClose _ _ q23); clear x; intro x)
  exact ⟨Real.log_nonneg (by simp), (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)⟩

theorem logF_tangent (x y) :
    (logF y - logF x) * (1 + max x 0) ≤ max y 0 - max x 0 := by
  unfold logF
  (suffices q0 : ∀ (y x : ℝ), (Real.log (1 + max y 0) - Real.log (1 + max x 0)) * (1 + max x 0) ≤ max y 0 - max x 0 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed ℝ
      let q7 := max y 0
      let q8 := 1 + q7
      let q9 := hlog q8
      let q10 := max x 0
      let q11 := 1 + q10
      let q12 := hlog q11
      let q13 := q9 - q12
      have q46 := fun (q1 : ShelfModel.Stage) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 1) :); have q44 := (fun (q2 : ShelfModel.Sample → ℝ)
        (q3 : Rep q1 y q2) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ y _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) q15
        (@Transfer.tr_std q1 ℝ 0) :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMaxHy._proof_1 ℝ Real.instMax y 0) _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q7 _ (fun i => max (q2 i) 0) q14 q17 :);
        have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd 1 q7) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q8 _ (fun i => 1 + max (q2 i) 0) (@Transfer.Prog.models_empty q1) q19 :);
        have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q8) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q9 _ (fun i => Real.log (1 + max (q2 i) 0)) (@Transfer.Prog.models_empty q1) q21 :);
        have q42 := (fun (q5 : ShelfModel.Sample → ℝ) (q6 : Rep q1 x q5) => have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ x _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q24 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q4 _ 0 _ (fun i => 0) q23 (@Transfer.tr_std q1 ℝ 0) :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMaxHy._proof_1 ℝ Real.instMax x 0) _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q10 _ (fun i =>
        max (q5 i) 0) q14 q25 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd 1 q10) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q11 _ (fun i => 1 + max (q5 i) 0)
        (@Transfer.Prog.models_empty q1) q27 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q11) _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q12 _ (fun i => Real.log (1 + max (q5 i) 0)) q22 q29 :);
        have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℝ Real.instSub q9 q12) _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q13 _ (fun i => Real.log (1 + max (q2 i) 0) - Real.log (1 + max
        (q5 i) 0)) (@Transfer.Prog.models_empty q1) q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q11 _ (fun i => 1 + max (q5 i) 0) q32 q27 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℝ Real.instMul q13 q11) _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (q13 * q11) _ (fun i => (Real.log (1 + max (q2 i) 0) - Real.log (1 + max (q5 i) 0)) * (1 + max (q5 i) 0))
        (@Transfer.Prog.models_empty q1) q34 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℝ Real.instSub q7 q10) _ (@Transfer.Prog.models_push q1 _ _ q4 _ q10 _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ q4 _ q7 _ _ (@Transfer.Prog.models_empty q1) q17) q25) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (q7 - q10) _ (fun i => max (q2 i) 0 - max (q5 i) 0) q35 q36 :);
        have q38 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q37 :); have q40 := (fun (q39 : ShelfModel.Sample) => q0 (q2 q39) (q5 q39) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q38 q40) :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q44 :)
      exact Transfer.doneClose _ _ q46); clear x y; intro y x)
  rw [← Real.log_div (by positivity) (by positivity)]
  rw [← le_div_iff₀ (by positivity)]
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  field_simp
  linarith

theorem logF_lip (x y) : logF y - logF x ≤ |y - x| := by
  by_cases e : logF y - logF x ≤ 0
  · exact e.trans (abs_nonneg ..)
  apply (le_mul_of_one_le_right (le_of_not_ge e)
    (show 1 ≤ (1 + max x 0) from le_add_of_nonneg_right (le_max_right ..))).trans
  exact (logF_tangent x y).trans (by (set_option backward.isDefEq.respectTransparency false in
                                      have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                      let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                      let q4 := Tropic.Step.zero q3
                                      let q5 := Tropic.Op.sub q3 (max y 0 - max x 0) |y - x|
                                      let q6 : (Tropic.Basis q3) := { base := 43, env := Tropic.fork q3 7 (Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max y 0) q4) fun h => q4) (Tropic.fork q3 2
                                                                        (fun h => max y 0) fun h => Tropic.Op.sub q3 (max x 0) q4)) (Tropic.fork q3 5 (Tropic.fork q3 4 (fun h => max x 0) fun h => max y 0 - max x 0) (Tropic.fork q3 6
                                                                        (fun h => Tropic.Op.neg q3 (y - x)) fun h => y - x))) (Tropic.fork q3 11 (Tropic.fork q3 9 (Tropic.fork q3 8 (fun h => Tropic.Op.sub q3 |y - x| (y - x)) fun h =>
                                        |y - x|) (Tropic.fork q3 10 (fun h => Tropic.Op.sub q3 |y - x| (Tropic.Op.neg q3 (y - x))) fun h => q5)) (Tropic.fork q3 13 (Tropic.fork q3 12 (fun h => Tropic.Op.sub q3 (max y 0) y) fun h => y)
                                        (Tropic.fork q3 14 (fun h => Tropic.Op.sub q3 (max x 0) x) fun h => x))) }
                                      have q7 := Tropic.spot_intro q3 q6 3 (Tropic.Op.sub q3 (max x 0) q4) 43 rfl rfl
                                      have q8 := Tropic.Lin.radd _ _ _ _ q7 _ _ (Tropic.spot_intro q3 q6 1 q4 43 rfl rfl) _ _ (Tropic.spot_intro q3 q6 4 (max x 0) 43 rfl rfl) (Tropic.Op.subRow q3 (max x 0) q4)
                                      have q9 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q8) 2
                                      have q10 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q3 q6 _ (@Tropic.Lin.radd q3 q6 _ _ (@Tropic.spot_intro q3 q6 5 _ 43 rfl rfl) _ _ (Tropic.spot_intro q3 q6 4 (max x 0) 43 rfl rfl) _ _
                                        (@Tropic.spot_intro q3 q6 2 _ 43 rfl rfl) (@Tropic.Op.subRow q3 _ _))) 2
                                      have q11 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 43 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 43 rfl rfl) _ _
                                        (@Tropic.spot_intro _ _ 2 _ 43 rfl rfl) (@Tropic.Op.subRow _ _ _)) 2) _ (Tropic.Lin.rzPlus _ _ _ q9 _ q10)
                                      have q12 := Tropic.spot_intro q3 q6 6 (Tropic.Op.neg q3 (y - x)) 43 rfl rfl
                                      have q13 := Tropic.Lin.radd _ _ _ _ q12 _ _ (Tropic.spot_intro q3 q6 7 (y - x) 43 rfl rfl) _ _ (Tropic.spot_intro q3 q6 1 q4 43 rfl rfl) (Tropic.Op.negRow q3 (y - x))
                                      have q14 := Tropic.Lin.rzPlus _ _ _ q13 _ (@Tropic.Lin.rzNeg q3 q6 _ (@Tropic.Lin.radd q3 q6 _ _ (@Tropic.spot_intro q3 q6 8 _ 43 rfl rfl) _ _ (Tropic.spot_intro q3 q6 7 (y - x) 43 rfl rfl) _ _
                                        (@Tropic.spot_intro q3 q6 9 _ 43 rfl rfl) (@Tropic.Op.subRow q3 _ _)))
                                      have q15 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q3 q6 _ (@Tropic.Lin.radd q3 q6 q5 _ (@Tropic.spot_intro q3 q6 11 q5 43 rfl rfl) _ _ (@Tropic.spot_intro q3 q6 9 _ 43 rfl rfl) _ _
                                        (@Tropic.spot_intro q3 q6 5 _ 43 rfl rfl) (@Tropic.Op.subRow q3 _ _))) 2
                                      have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q6 _ (@Tropic.Lin.radd q3 q6 _ _ (@Tropic.spot_intro q3 q6 10 _ 43 rfl rfl) _ _ q12 _ _ (@Tropic.spot_intro q3 q6 9 _ 43 rfl rfl)
                                        (@Tropic.Op.subRow q3 _ _))) _ q15
                                      have q17 := Tropic.Lin.rzPlus _ _ _ q11 _ (Tropic.Lin.rzPlus _ _ _ q14 _ q16)
                                      have q18 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q4)
                                      have q19 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (Tropic.spot_intro q3 q6 1 q4 43 rfl rfl) q18
                                      have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q6 _ (@Tropic.Lin.radd q3 q6 _ _ (@Tropic.spot_intro q3 q6 14 _ 43 rfl rfl) x _ (@Tropic.spot_intro q3 q6 15 x 43 rfl rfl) _ _
                                        (Tropic.spot_intro q3 q6 4 (max x 0) 43 rfl rfl) (@Tropic.Op.subRow q3 _ x))) _ (@Tropic.Lin.rzNeg q3 q6 _ (@Tropic.Lin.radd q3 q6 _ _ (@Tropic.spot_intro q3 q6 5 _ 43 rfl rfl) _ _
                                        (Tropic.spot_intro q3 q6 4 (max x 0) 43 rfl rfl) _ _ (@Tropic.spot_intro q3 q6 2 _ 43 rfl rfl) (@Tropic.Op.subRow q3 _ _)))
                                      have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q3 q6 _ _ (@Tropic.spot_intro q3 q6 12 _ 43 rfl rfl) y _ (@Tropic.spot_intro q3 q6 13 y 43 rfl rfl) _ _ (@Tropic.spot_intro q3 q6 2 _ 43 rfl rfl)
                                        (@Tropic.Op.subRow q3 _ y)) _ q21
                                      have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q6 7 (y - x) 43 rfl rfl) _ _ (Tropic.spot_intro q3 q6 15 x 43 rfl rfl) _ _ (Tropic.spot_intro q3 q6 13 y 43 rfl rfl) (Tropic.Op.subRow q3 y x)
                                      have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q6 _ (@Tropic.Lin.radd q3 q6 _ _ (@Tropic.spot_intro q3 q6 8 _ 43 rfl rfl) _ _ (Tropic.spot_intro q3 q6 7 (y - x) 43 rfl rfl) _ _
                                        (@Tropic.spot_intro q3 q6 9 _ 43 rfl rfl) (@Tropic.Op.subRow q3 _ _))) _ (@Tropic.Lin.rzNeg q3 q6 _ (@Tropic.Lin.radd q3 q6 q5 _ (Tropic.spot_intro q3 q6 11 q5 43 rfl rfl) _ _
                                        (@Tropic.spot_intro q3 q6 9 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q3 q6 5 _ 43 rfl rfl) (@Tropic.Op.subRow q3 _ _)))
                                      have q25 := Tropic.Lin.rzPlus _ _ _ q22 _ (Tropic.Lin.rzPlus _ _ _ q23 _ q24)
                                      have q28 := Tropic.Lin.ofGood _ _ true q5 false _ _ (@Tropic.spot_intro q3 q6 14 _ 43 rfl rfl) (Tropic.Op.maxX q3 x q4)
                                      have q29 := Tropic.Op.maxX q3 (y - x) (Tropic.Op.neg q3 (y - x))
                                      have q30 := Tropic.Lin.ofGood _ _ true q5 false _ _ (@Tropic.spot_intro q3 q6 8 _ 43 rfl rfl) q29
                                      have q31 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 14)) q28 (Tropic.Pack.spot (Nat.pow 43 8)) q30
                                      have q45 := Tropic.Lin.ofGood _ _ true q5 false _ _ q7 (Tropic.Op.maxY q3 x q4)
                                      have q46 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 3)) q45 2
                                      have q47 := Tropic.Op.maxY q3 (y - x) (Tropic.Op.neg q3 (y - x))
                                      have q48 := Tropic.Lin.ofGood _ _ true q5 false _ _ (@Tropic.spot_intro q3 q6 10 _ 43 rfl rfl) q47
                                      have q49 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 8)) q30 (Tropic.Pack.spot (Nat.pow 43 10)) q48
                                      have q52 := fun (q1 : ¬max y 0 - max x 0 ≤ |y - x|) => have q33 := (fun (q32 : Tropic.Good q3 true true q5) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q3 _ _) q32) :); have q35 := (fun (q20 : ¬Tropic.Cmp q3
                                        (Tropic.Step.two q3) q5 (Tropic.Op.sub q3 (max y 0) y)) => have q26 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q3 q6 12 _ 43 rfl rfl) q20 :); have q27 := (Tropic.Lin.plus _ _ _ _ _
                                        (Tropic.Lin.ofZero _ _ true q5 _ q25) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 12))) q26 :); (Tropic.Lin.finish q3 q6 true q5 true (Tropic.Pack.spot (Nat.pow 43 11))
                                        (Tropic.spot_intro q3 q6 11 q5 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 12))
                                        (Tropic.Pack.spot (Nat.pow 43 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 14))
                                        (Tropic.Pack.spot (Nat.pow 43 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 5)) (Tropic.Pack.spot
                                        (Nat.pow 43 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.Pack.spot (Nat.pow 43 15)))
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 8)) (Tropic.Pack.spot (Nat.pow 43 7)))
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 9))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 11)) (Tropic.Pack.spot (Nat.pow 43 9))) (Tropic.Pack.swap
                                        (Tropic.Pack.spot (Nat.pow 43 5)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 12)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.Pack.spot (Nat.pow 43 8))))
                                        (Tropic.Lin.plus _ _ _ _ _ q27 _ q31) 0 (@Tropic.checked q3 q6 _ 43 rfl rfl) q33 :) :); have q38 := (fun (q36 : Tropic.Good q3 false false q5) => have q37 := (@Iff.mpr _ (Tropic.Good q3 true true q5)
                                        (@Tropic.Op.leSub q3 _ _) (Tropic.Step.of_zero _ _ true q36) :); (q1 q37 :) :); have q39 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q35) q38 :); have q40 := (Tropic.Step.of_zero _
                                        (Tropic.Op.sub q3 (max y 0) q4) true (Tropic.Op.maxComp q3 y q4 q39) :); have q41 := (Tropic.Lin.ofGood _ _ _ q5 _ _ _ (@Tropic.spot_intro q3 q6 0 _ 43 rfl rfl) q40 :);
                                        have q42 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0))) q41 2 :); have q43 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 1)) q19 _ q42 :);
                                        have q44 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q17) _ q43 :); have q50 := (Tropic.Lin.plus _ _ _ _ _ q44 _ (Tropic.Lin.plus _ _ _ _ _ q46 _ q49) :);
                                        (Tropic.Lin.finish q3 q6 true q5 true (Tropic.Pack.spot (Nat.pow 43 11)) (@Tropic.spot_intro _ _ 11 _ 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.spot (Nat.pow 43 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2)))) 2)
                                           (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.spot (Nat.pow 43 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 43 4))))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 5)) (Tropic.Pack.spot (Nat.pow 43 4))) (Tropic.Pack.swap
                                           (Tropic.Pack.spot (Nat.pow 43 2))))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 6)) (Tropic.Pack.spot (Nat.pow 43 7)))
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 8)) (Tropic.Pack.spot (Nat.pow 43 7))) (Tropic.Pack.swap
                                           (Tropic.Pack.spot (Nat.pow 43 9)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 10)) (Tropic.Pack.spot (Nat.pow 43 6))) (Tropic.Pack.swap
                                           (Tropic.Pack.spot (Nat.pow 43 9))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 11)) (Tropic.Pack.spot (Nat.pow 43 9))) (Tropic.Pack.swap
                                           (Tropic.Pack.spot (Nat.pow 43 5))))) 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 1)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0))) 2))) (Tropic.Pack.plus
                                           (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 3)) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 8)) (Tropic.Pack.spot (Nat.pow 43 10))))) q50 1 (@Tropic.checked q3 q6 _ 43 rfl rfl) q33 :)
                                      exact Classical.byContradiction q52))

def load (x : G.R) := G.res (logF x.val)

theorem load_nn (x : G.R) : 0 ≤ load x := by
  unfold load; (set_option backward.isDefEq.respectTransparency false in
                let q2 := logF (Scale.R.val x)
                let q3 := Scale.res G q2
                have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                let q7 := Tropic.Step.one q6
                let q8 := Tropic.Step.zero q6
                let q9 := Scale.R.val q3
                let q10 := q2 - q9
                let q11 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q9
                let q12 : (Tropic.Basis q6) := { base := 11, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => q7) (Tropic.fork q6 2 (fun h => q11) (Tropic.fork q6 3 (fun h => q9) fun h => q2)))
                                                   (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => Scale.R.val x) (Tropic.fork q6 6 (fun h => Tropic.Op.sub q6 (max (Scale.R.val x) 0) (Scale.R.val x)) fun h => max (Scale.R.val x) 0))
                  (Tropic.fork q6 8 (fun h => Tropic.Op.sub q6 q2 (max (Scale.R.val x) 0)) (Tropic.fork q6 9 (fun h => Tropic.Op.sub q6 (max (Scale.R.val x) 0) q8) fun h => q8))) }
                have q13 := Tropic.spot_intro q6 q12 9 (Tropic.Op.sub q6 (max (Scale.R.val x) 0) q8) 11 rfl rfl
                have q14 := Tropic.spot_intro q6 q12 7 (max (Scale.R.val x) 0) 11 rfl rfl
                have q15 := Tropic.Lin.radd _ _ _ _ q13 _ _ (Tropic.spot_intro q6 q12 10 q8 11 rfl rfl) _ _ q14 (Tropic.Op.subRow q6 (max (Scale.R.val x) 0) q8)
                have q16 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q6 q12 8 _ 11 rfl rfl) _ _ q14 _ _ (Tropic.spot_intro q6 q12 4 q2 11 rfl rfl) (Tropic.Op.subRow q6 q2 (max (Scale.R.val x) 0))
                have q17 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzPlus _ _ _ q15 _ q16)
                have q18 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) q8)
                have q19 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q6 q12 10 q8 11 rfl rfl) q18
                have q20 := Tropic.Lin.plus _ _ _ _ _ q17 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))) q19
                let q22 := Tropic.Step.two q6
                have q23 := Tropic.Lin.ofZero _ _ true q2 _ (@Tropic.Lin.rzPlus q6 q12 _ (@Tropic.Lin.radd q6 q12 _ _ (@Tropic.spot_intro q6 q12 6 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q6 q12 5 _ 11 rfl rfl) _ _ q14
                  (@Tropic.Op.subRow q6 _ _)) _ q16)
                have q24 := Tropic.spot_intro q6 q12 5 (Scale.R.val x) 11 rfl rfl
                have q36 := Tropic.spot_intro q6 q12 8 (Tropic.Op.sub q6 q2 (max (Scale.R.val x) 0)) 11 rfl rfl
                have q37 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q2 (max (Scale.R.val x) 0))) (Tropic.Op.leSub q6 q2 (max (Scale.R.val x) 0)) (@And.right _ _ (@logF_bounds _))
                have q53 := Tropic.Lin.ofGood _ _ true q9 false _ _ (Tropic.spot_intro q6 q12 4 q2 11 rfl rfl) (@And.left _ _ (@logF_bounds _))
                have q73 := Tropic.Lin.ofZero _ _ false q11 _ (@Tropic.Lin.rzNeg q6 q12 _ (@Tropic.Lin.radd q6 q12 q11 _ (Tropic.spot_intro q6 q12 2 q11 11 rfl rfl) q9 _ (Tropic.spot_intro q6 q12 3 q9 11 rfl rfl) q8 _
                  (Tropic.spot_intro q6 q12 10 q8 11 rfl rfl) (@Tropic.Op.subRow q6 q8 q9)))
                have q74 := Tropic.Lin.ofGood _ _ false q11 true _ _ (Tropic.spot_intro q6 q12 10 q8 11 rfl rfl) rfl
                have q82 := Tropic.checked q6 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                  (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus
                  (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))))) 11 rfl rfl
                have q84 := fun (q1 : ¬0 ≤ q3) => have q28 := (fun (q26 : Tropic.Good q6 false false q9) => have q27 := (@Iff.mpr _ (Tropic.Good q6 true false q9) (@RTrop.le G 0 q3) (Tropic.Step.of_zero q6 q9 false q26) :); (q1 q27 :) :);
                  have q29 := (Tropic.Step.cmp_link q6 (Scale.v G) q9 q7 (@Scale.R.mod G q3) q28 :); have q49 := (fun (q4 : ¬Tropic.Cmp q6 (Scale.v G) q2 q7) => have q34 := (fun (q25 : Tropic.Promo q6 true q2 (Scale.R.val x)) =>
                  have q30 := (Tropic.Step.cmp_link _ q22 _ _ (Tropic.Step.promo_cmp _ _ _ _ q25) (Tropic.Step.cmp_z _ _ _ _ q4) :); have q31 := (Tropic.Mag.weak _ _ _ _ _ _ q24 _ _ (Tropic.spot_intro q6 q12 1 q7 11 rfl rfl)
                  (@Scale.R.mod G x) q30 (Tropic.Mag.rootMark q6 (Scale.v G)) :); have q32 := (Tropic.Mag.weak _ _ _ q22 _ _ (Tropic.spot_intro q6 q12 4 q2 11 rfl rfl) _ _ q24 (Tropic.Step.promo_cmp _ _ _ _ q25)
                  (Tropic.Step.cmp_z _ _ _ _ q4) (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q33 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q12 1 q7 11 rfl rfl) _ _ (Tropic.spot_intro q6 q12 4 q2 11 rfl rfl) q4 q29 _
                  (Tropic.Mag.plus _ _ _ _ q31 _ q32) (@Tropic.checked q6 q12 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q33 :) :); have q35 := (Tropic.Lin.plus _ _ _ _ _ q23 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))
                  (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q24 q34) :); have q42 := (fun (q40 : Tropic.Good q6 true true q2) => have q41 := (Tropic.Step.sign_zero q6 q2 (@And.left _ _ (@logF_bounds _)) q40 :);
                  (Tropic.Step.cmp_z _ _ _ _ q4 q41 :) :); have q44 := (fun (q21 : ¬Tropic.Cmp q6 q22 q2 (Tropic.Op.sub q6 (max (Scale.R.val x) 0) (Scale.R.val x))) => have q38 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                  (@Tropic.spot_intro q6 q12 6 _ 11 rfl rfl) q21 :); have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) q38 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8)))
                  (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q36 q37) :); (Tropic.Lin.finish q6 q12 true q2 true (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.spot_intro q6 q12 4 q2 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                  (Nat.pow 11 8)) (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                  (Nat.pow 11 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))))) (Tropic.Lin.plus _ _ _ _ _ q35 _ q39) 0 (@Tropic.checked q6 q12 _ 11 rfl rfl) q42 :) :); have q45 := (Tropic.Step.cmp_link _ _ _ _
                  (Classical.byContradiction q44) (Tropic.Step.cmp_z _ _ _ _ q4) :); have q46 := (Tropic.Step.of_zero _ (Tropic.Op.sub q6 (max (Scale.R.val x) 0) q8) true (Tropic.Op.maxComp q6 (Scale.R.val x) q8 q45) :);
                  have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q13 q46) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8)))
                  (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q36 q37) :); (Tropic.Lin.finish q6 q12 true q2 true (Tropic.Pack.spot (Nat.pow 11 4)) (@Tropic.spot_intro q6 _ 4 q2 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 9)) (Tropic.Pack.spot (Nat.pow 11 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                  (Nat.pow 11 8)) (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                  (Nat.pow 11 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))))) (Tropic.Lin.plus _ _ _ _ _ q20 _ q47) 0 (@Tropic.checked q6 q12 _ 11 rfl rfl) q42 :) :); have q50 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q2)
                  (Classical.byContradiction q49) :); have q51 := (@Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q10) (@Iff.refl _) q50 :); have q58 := (fun (q57 : Tropic.Good q6 true false q9) => q1 (@Iff.mpr _ _ (@RTrop.le G 0 q3) q57) :);
                  have q60 := (fun (q52 : ¬Tropic.Promo q6 true q9 q10) => have q54 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q12 0 q10 11 rfl rfl) q52 :); have q55 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                  (Nat.pow 11 4)) q53 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q54 :); have q56 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q12 _ q9 _ (@Tropic.Lin.radd q6 q12 q10 _
                  (@Tropic.spot_intro q6 q12 0 q10 11 rfl rfl) q9 _ (Tropic.spot_intro q6 q12 3 q9 11 rfl rfl) q2 _ (Tropic.spot_intro q6 q12 4 q2 11 rfl rfl) (@Tropic.Op.subRow q6 q2 q9))) _ q55 :); (Tropic.Lin.finish q6 q12 true q9 false
                  (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.spot_intro q6 q12 3 q9 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap
                  (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) q56 0 (@Tropic.checked q6 q12 _ 11 rfl rfl) q58 :) :);
                  have q61 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q60) :); have q66 := (fun (q63 : @Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 0) q9) => have q64 := (Tropic.Step.of_zero q6 q9 false (@Iff.mp _ _
                  (@Tropic.Op.eqZero q6 q9) q63) :); have q65 := (@Iff.mpr _ (Tropic.Good q6 true false q9) (@RTrop.le G 0 q3) q64 :); (q1 q65 :) :); have q67 := (Tropic.Op.impApp _ _ (@Scale.R.gap G 0 q3) (Iff.mpr (@Iff.refl _) q66) :);
                  have q69 := (fun (q62 : ¬Tropic.Cmp q6 (Scale.v G) q7 q11) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 q11) (@Iff.refl _) q67 (@Iff.mpr _ _ (@Iff.refl _) q62) :); have q70 := (Tropic.Mag.weak _ _ _ _ _ _
                  (Tropic.spot_intro q6 q12 1 q7 11 rfl rfl) _ _ (Tropic.spot_intro q6 q12 2 q11 11 rfl rfl) (Classical.byContradiction q69) q29 (Tropic.Mag.rootMark q6 (Scale.v G)) :); have q71 := (Tropic.Mag.weak _ _ _ q22 _ _
                  (Tropic.spot_intro q6 q12 3 q9 11 rfl rfl) _ _ (Tropic.spot_intro q6 q12 0 q10 11 rfl rfl) q61 q28 (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q77 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q69) q29 :);
                  have q79 := (fun (q72 : ¬Tropic.Cmp q6 q22 q11 q9) => have q75 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q12 3 q9 11 rfl rfl) q72 :); have q76 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                  (Tropic.Pack.spot (Nat.pow 11 10))) q74 (Tropic.Pack.spot (Nat.pow 11 3)) q75 :); (Tropic.Lin.finish q6 q12 false q11 true (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q6 q12 2 q11 11 rfl rfl) (Tropic.Pack.plus
                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))))) (Tropic.Pack.plus (Tropic.Pack.swap
                  (Tropic.Pack.spot (Nat.pow 11 10))) (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Lin.plus _ _ _ _ _ q73 _ q76) 0 (@Tropic.checked q6 q12 _ 11 rfl rfl) q77 :) :); have q80 := (Tropic.Mag.weak _ _ _ _ _ _
                  (Tropic.spot_intro q6 q12 2 q11 11 rfl rfl) _ _ (Tropic.spot_intro q6 q12 3 q9 11 rfl rfl) (Classical.byContradiction q79) q77 (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q81 := (Tropic.Mag.plus _ _ _ _ q70 _
                  (Tropic.Mag.plus _ _ _ _ q71 _ q80) :); have q83 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q12 0 q10 11 rfl rfl) _ _ (Tropic.spot_intro q6 q12 1 q7 11 rfl rfl) q51
                  (Tropic.Step.cmp_link _ q22 _ _ q61 q28) _ q81 q82 :); (Tropic.Mag.finish _ _ q83 :)
                exact Classical.byContradiction q84)

theorem load_tangent {x y : G.R} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    load y - load x ≤ (y - x) / (1 + x) := by
  rw [le_div_iff₀ (by positivity)]
  have e := logF_tangent x.val y.val
  rw [max_eq_left (show 0 ≤ x.val by exact_mod_cast hx),
    max_eq_left (show 0 ≤ y.val by exact_mod_cast hy)] at e
  have m (x : G.R) : G.Mod (logF x.val) := by (set_option backward.isDefEq.respectTransparency false in
                                               let q2 := logF (Scale.R.val x)
                                               have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                               let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                               let q5 := Tropic.Step.zero q4
                                               let q6 := Tropic.Step.one q4
                                               let q7 : (Tropic.Basis q4) := { base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (max (Scale.R.val x) 0) q5) fun h => q5) (Tropic.fork q4 2
                                                                                 (fun h => max (Scale.R.val x) 0) fun h => Tropic.Op.sub q4 q2 (max (Scale.R.val x) 0))) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q2) fun h =>
                                                 Tropic.Op.sub q4 (max (Scale.R.val x) 0) (Scale.R.val x)) (Tropic.fork q4 6 (fun h => Scale.R.val x) fun h => q6)) }
                                               have q8 := Tropic.spot_intro q4 q7 0 (Tropic.Op.sub q4 (max (Scale.R.val x) 0) q5) 11 rfl rfl
                                               have q9 := Tropic.spot_intro q4 q7 2 (max (Scale.R.val x) 0) 11 rfl rfl
                                               have q10 := Tropic.Lin.radd _ _ _ _ q8 _ _ (Tropic.spot_intro q4 q7 1 q5 11 rfl rfl) _ _ q9 (Tropic.Op.subRow q4 (max (Scale.R.val x) 0) q5)
                                               have q11 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q4 q7 3 _ 11 rfl rfl) _ _ q9 _ _ (Tropic.spot_intro q4 q7 4 q2 11 rfl rfl) (Tropic.Op.subRow q4 q2 (max (Scale.R.val x) 0))
                                               have q12 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzPlus _ _ _ q10 _ q11)
                                               have q13 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q5)
                                               have q14 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q4 q7 1 q5 11 rfl rfl) q13
                                               have q15 := Tropic.Lin.plus _ _ _ _ _ q12 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q14
                                               have q17 := Tropic.Lin.ofZero _ _ true q2 _ (@Tropic.Lin.rzPlus q4 q7 _ (@Tropic.Lin.radd q4 q7 _ _ (@Tropic.spot_intro q4 q7 5 _ 11 rfl rfl) _ _
                                                 (@Tropic.spot_intro q4 q7 6 _ 11 rfl rfl) _ _ q9 (@Tropic.Op.subRow q4 _ _)) _ q11)
                                               have q18 := Tropic.spot_intro q4 q7 6 (Scale.R.val x) 11 rfl rfl
                                               have q22 := fun (q20 : Tropic.Good q4 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q20)
                                               have q29 := Tropic.spot_intro q4 q7 3 (Tropic.Op.sub q4 q2 (max (Scale.R.val x) 0)) 11 rfl rfl
                                               have q30 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 q2 (max (Scale.R.val x) 0))) (Tropic.Op.leSub q4 q2 (max (Scale.R.val x) 0)) (@And.right _ _ (@logF_bounds _))
                                               have q41 := Tropic.checked q4 q7 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot
                                                 (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 2)))
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) 1))) 11 rfl rfl
                                               have q43 := fun (q1 : ¬Scale.Mod G q2) => have q27 := (fun (q19 : Tropic.Promo q4 true q2 (Scale.R.val x)) => have q23 := (Tropic.Step.cmp_link _ (Tropic.Step.two q4) _ _
                                                 (Tropic.Step.promo_cmp _ _ _ _ q19) (Tropic.Step.cmp_z q4 (Scale.v G) q2 q6 q1) :); have q24 := (Tropic.Mag.weak _ _ _ _ _ _ q18 _ _ (Tropic.spot_intro q4 q7 7 q6 11 rfl rfl)
                                                 (@Scale.R.mod G x) q23 (Tropic.Mag.rootMark q4 (Scale.v G)) :); have q25 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q4) _ _ (Tropic.spot_intro q4 q7 4 q2 11 rfl rfl) _ _ q18
                                                 (Tropic.Step.promo_cmp _ _ _ _ q19) (Tropic.Step.cmp_z q4 (Scale.v G) q2 q6 q1) (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                 (Tropic.spot_intro q4 q7 7 q6 11 rfl rfl) _ _ (Tropic.spot_intro q4 q7 4 q2 11 rfl rfl) q1 q22 _ (Tropic.Mag.plus _ _ _ _ q24 _ q25) (@Tropic.checked q4 q7 _ 11 rfl rfl) :);
                                                 (Tropic.Mag.finish _ _ q26 :) :); have q28 := (Tropic.Lin.plus _ _ _ _ _ q17 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q18 q27) :);
                                                 have q35 := (fun (q33 : Tropic.Good q4 true true q2) => have q34 := (Tropic.Step.sign_zero q4 q2 (@And.left _ _ (@logF_bounds _)) q33 :); (Tropic.Step.cmp_z q4 (Scale.v G) q2 q6 q1 q34 :) :);
                                                 have q37 := (fun (q16 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) q2 (Tropic.Op.sub q4 (max (Scale.R.val x) 0) (Scale.R.val x))) => have q31 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                 (@Tropic.spot_intro q4 q7 5 _ 11 rfl rfl) q16 :); have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) q31 (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 11 3))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q29 q30) :); (Tropic.Lin.finish q4 q7 true q2 true (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.spot_intro q4 q7 4 q2 11 rfl rfl)
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 11 4))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 11 3))))) (Tropic.Lin.plus _ _ _ _ _ q28 _ q32) 0 (@Tropic.checked q4 q7 _ 11 rfl rfl) q35 :) :); have q38 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37)
                                                 (Tropic.Step.cmp_z q4 (Scale.v G) q2 q6 q1) :); have q39 := (Tropic.Step.of_zero _ (Tropic.Op.sub q4 (max (Scale.R.val x) 0) q5) true (Tropic.Op.maxComp q4 (Scale.R.val x) q5 q38) :);
                                                 have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q8 q39) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))
                                                 (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q29 q30) :); (Tropic.Lin.finish q4 q7 true q2 true (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.spot_intro q4 q7 4 q2 11 rfl rfl) (Tropic.Pack.plus
                                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1)))
                                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot
                                                                                                   (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))
                                                                                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))))
                                                                                                   (Tropic.Lin.plus _ _ _ _ _ q15 _ q40) 0 q41 q35 :)
                                               exact Classical.byContradiction q43)
  have a := (m y).sub (m x)
  have b := G.mod_one.add x.mod
  have h := (Scale.res_le_iff (a.mul b) (y.mod.sub x.mod)).mpr (by (set_option backward.isDefEq.respectTransparency false in
                                                                    let q2 := (logF (Scale.R.val y) - logF (Scale.R.val x)) * (1 + Scale.R.val x)
                                                                    let q3 := q2 - (Scale.R.val y - Scale.R.val x)
                                                                    let q4 := max q3 0
                                                                    have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                    let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                    let q7 := Tropic.Op.sub q6 q4 (Tropic.Step.zero q6)
                                                                    have q8 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Tropic.Step.zero q6) (Tropic.fork q6 2 (fun h => q4)
                                                                      (Tropic.fork q6 3 (fun h => Tropic.Op.sub q6 q4 q3) fun h => q3)) }) 0 q7 11 rfl rfl
                                                                    have q9 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Tropic.Step.zero q6) (Tropic.fork q6 2 (fun h => q4)
                                                                      (Tropic.fork q6 3 (fun h => Tropic.Op.sub q6 q4 q3) fun h => q3)) }) 1 (Tropic.Step.zero q6) 11 rfl rfl
                                                                    have q10 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Tropic.Step.zero q6) (Tropic.fork q6 2 (fun h => q4)
                                                                      (Tropic.fork q6 3 (fun h => Tropic.Op.sub q6 q4 q3) fun h => q3)) }) 2 q4 11 rfl rfl
                                                                    have q11 := Tropic.Lin.radd _ _ _ _ q8 _ _ q9 _ _ q10 (Tropic.Op.subRow q6 q4 (Tropic.Step.zero q6))
                                                                    have q12 := Tropic.Lin.ofZero _ _ false q4 _ (Tropic.Lin.rzNeg _ _ _ q11)
                                                                    let q15 := Tropic.Step.one q6
                                                                    have q19 := fun (q17 : Tropic.Good q6 false false q15) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q17)
                                                                    have q22 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzPlus q6 _ _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 3 _ 11 rfl rfl) q3 _
                                                                      (@Tropic.spot_intro q6 _ 4 q3 11 rfl rfl) q4 _ q10 (@Tropic.Op.subRow q6 q4 q3)) _ (Tropic.Lin.rzNeg _ _ _ q11))
                                                                    have q23 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q6)
                                                                    have q24 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ q9 (Tropic.Step.of_zero _ _ false q23)
                                                                    have q25 := Tropic.Lin.plus _ _ _ _ _ q22 (Tropic.Pack.spot (Nat.pow 11 1)) q24
                                                                    have q30 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Tropic.Step.zero q6) (Tropic.fork q6 2 (fun h => q4)
                                                                      (Tropic.fork q6 3 (fun h => Tropic.Op.sub q6 q4 q3) fun h => q3)) }) 3 (Tropic.Op.sub q6 q4 q3) 11 rfl rfl
                                                                    have q31 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Tropic.Step.zero q6) (Tropic.fork q6 2 (fun h => q4)
                                                                      (Tropic.fork q6 3 (fun h => Tropic.Op.sub q6 q4 q3) fun h => q3)) }) 4 q3 11 rfl rfl
                                                                    have q32 := Tropic.Op.leSub q6 q2 (Scale.R.val y - Scale.R.val x)
                                                                    have q33 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ q31 (@Iff.mp _ (Tropic.Good q6 true true q3) q32 e)
                                                                    have q39 := fun (q21 : ¬Tropic.Good q6 false false q7) => have q28 := (fun (q26 : ¬Tropic.Good q6 false false (Tropic.Op.sub q6 q4 q3)) =>
                                                                      have q27 := (Tropic.Op.maxComp q6 q3 (Tropic.Step.zero q6) q26 :); (q21 q27 :) :); have q29 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q28) :);
                                                                      have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q33 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))
                                                                      (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q30 q29) :); have q37 := (fun (q35 : Tropic.Good q6 true true q7) => have q36 := (Tropic.Step.sign_zero _ q7 (Tropic.Op.maxY q6 q3
                                                                      (Tropic.Step.zero q6)) q35 :); (q21 q36 :) :); (Tropic.Lin.finish q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Tropic.Step.zero q6)
                                                                                                                                                (Tropic.fork q6 2 (fun h => q4) (Tropic.fork q6 3 (fun h => Tropic.Op.sub q6 q4 q3) fun h =>
                                                                                                                        q3)) }) true q7 true (Tropic.Pack.spot (Nat.pow 11 0)) q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4)))
                                                                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                        (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                        (Nat.pow 11 2)))))) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                        (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Lin.plus _ _ _ _ _ q25 _ q34) 0
                                                                                                                        (@Tropic.checked q6 _ _ 11 rfl rfl) q37 :)
                                                                    have q44 := fun (q1 : ¬AlmostLE (Scale.v G) q2 (Scale.R.val y - Scale.R.val x)) => have q16 := (fun (q14 : ¬Tropic.Cmp q6 (Scale.v G) q15 q4) => q1 (@Iff.mpr _ _
                                                                      (@Iff.refl _) q14) :); have q20 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q16) q19 :); have q41 := (fun (q13 : Tropic.Cmp q6
                                                                      (Tropic.Step.two q6) q4 q7) => Tropic.Step.cmp_link _ _ _ _ q13 q20 (Classical.byContradiction q39) :); have q42 := (Tropic.Lin.plus q6
                                                                      ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Tropic.Step.zero q6) (Tropic.fork q6 2 (fun h => q4) (Tropic.fork q6 3 (fun h =>
                                                                      Tropic.Op.sub q6 q4 q3) fun h => q3)) }) false q4 (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Lin.ofGood _ _ false q4 false _ _ q9 rfl) (Tropic.Pack.spot (Nat.pow 11 0))
                                                                      (Tropic.Lin.ofSmall _ _ false _ false _ _ q8 q41) :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro _ _ 2 _ 11 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q12 _ q42) 0
                                                                                                                               (@Tropic.checked q6 _ _ 11 rfl rfl) q20 :)
                                                                    exact Classical.byContradiction q44))
  rw [Scale.res_mul a b,Scale.res_sub (m y) (m x),Scale.res_add G.mod_one x.mod,
    Scale.res_sub y.mod x.mod,Scale.res_one,Scale.res_val,Scale.res_val] at h
  exact h

theorem legal_load : Legal (@load G) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → Scale.R G), Plot x → Plot fun i => load (x i) from fun I => plot_fun fun J r x a => h J x ‹Plot x›
  refine fun I x hx => (?_ : Plot fun i => load (x i))
  apply plot_iff_legal.mpr
  obtain ⟨f,t⟩ := hx.asLegal.approxRes
  apply legal_of_approx (fun i => logF (f i)) (by exact fun I_1 => plot_fun fun J r x a => Plot.app (legal_logF J) (Plot.app (legal_ieval_const f J) ‹Plot x›))
  intro i
  unfold load
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := ieval f i
   let q3 := Scale.R.val (x i)
   let q4 := logF q3
   let q5 := Scale.R.val (Scale.res G q4)
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   let q8 := Tropic.Step.zero q7
   let q9 := q4 - q5
   let q10 := Tropic.Step.one q7
   let q11 := logF q2 - q5
   let q12 := q2 - q3
   let q13 := q3 - q2
   let q14 := |q13|
   let q15 := Tropic.Op.sub q7 q14 (Tropic.Op.neg q7 q13)
   let q16 := Tropic.Op.sub q7 (q4 - logF q2) q14
   let q17 := Tropic.Op.sub q7 q14 q13
   let q18 := Tropic.Op.sub q7 |q2 - q3| q12
   let q19 : (Tropic.Basis q7) := { base := 35, env := Tropic.fork q7 12 (Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Tropic.Op.sub q7 (max q3 0) q8) (Tropic.fork q7 1 (fun h => q8) fun h => max q3 0)) (Tropic.fork q7 3
                                      (fun h => Tropic.Op.sub q7 q4 (max q3 0)) (Tropic.fork q7 4 (fun h => q4) fun h => Tropic.Op.sub q7 (max q3 0) q3))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => q3) (Tropic.fork q7 7 (fun h => q9)
                                      fun h => q10)) (Tropic.fork q7 10 (Tropic.fork q7 9 (fun h => q11) fun h => q5) (Tropic.fork q7 11 (fun h => logF q2) fun h => q12)))) (Tropic.fork q7 19 (Tropic.fork q7 15 (Tropic.fork q7 13 (fun h =>
     q2) (Tropic.fork q7 14 (fun h => q4 - logF q2) fun h => q13)) (Tropic.fork q7 17 (Tropic.fork q7 16 (fun h => Tropic.Op.neg q7 q13) fun h => q15) (Tropic.fork q7 18 (fun h => q14) fun h => q16))) (Tropic.fork q7 22 (Tropic.fork q7 20
     (fun h => q17) (Tropic.fork q7 21 (fun h => Tropic.Op.neg q7 q12) fun h => q18)) (Tropic.fork q7 24 (Tropic.fork q7 23 (fun h => |q2 - q3|) fun h => Tropic.Op.sub q7 |q2 - q3| (Tropic.Op.neg q7 q12)) (Tropic.fork q7 25 (fun h =>
     logF q2 - q4) fun h => Tropic.Op.sub q7 (logF q2 - q4) |q2 - q3|)))) }
   have q20 := Tropic.spot_intro q7 q19 0 (Tropic.Op.sub q7 (max q3 0) q8) 35 rfl rfl
   have q21 := Tropic.Lin.radd _ _ _ _ q20 _ _ (Tropic.spot_intro q7 q19 1 q8 35 rfl rfl) _ _ (Tropic.spot_intro q7 q19 2 (max q3 0) 35 rfl rfl) (Tropic.Op.subRow q7 (max q3 0) q8)
   have q22 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q7 q19 3 _ 35 rfl rfl) _ _ (Tropic.spot_intro q7 q19 2 (max q3 0) 35 rfl rfl) _ _ (Tropic.spot_intro q7 q19 4 q4 35 rfl rfl) (Tropic.Op.subRow q7 q4 (max q3 0))
   have q23 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q21 _ q22)
   have q24 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) q8)
   have q25 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ (Tropic.spot_intro q7 q19 1 q8 35 rfl rfl) q24
   have q26 := Tropic.Lin.plus _ _ _ _ _ q23 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1))) q25
   let q28 := Tropic.Step.two q7
   have q29 := Tropic.Lin.ofZero _ _ true q4 _ (@Tropic.Lin.rzPlus q7 q19 _ (@Tropic.Lin.radd q7 q19 _ _ (@Tropic.spot_intro q7 q19 5 _ 35 rfl rfl) q3 _ (@Tropic.spot_intro q7 q19 6 q3 35 rfl rfl) _ _ (Tropic.spot_intro q7 q19 2
     (max q3 0) 35 rfl rfl) (@Tropic.Op.subRow q7 _ q3)) _ q22)
   have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q7 q19 _ (@Tropic.Lin.radd q7 q19 q11 _ (Tropic.spot_intro q7 q19 9 q11 35 rfl rfl) q5 _ (@Tropic.spot_intro q7 q19 10 q5 35 rfl rfl) _ _ (@Tropic.spot_intro q7 q19 11 _ 35 rfl rfl)
     (@Tropic.Op.subRow q7 _ q5)) _ (@Tropic.Lin.radd q7 q19 q12 _ (@Tropic.spot_intro q7 q19 12 q12 35 rfl rfl) q3 _ (Tropic.spot_intro q7 q19 6 q3 35 rfl rfl) q2 _ (@Tropic.spot_intro q7 q19 13 q2 35 rfl rfl)
     (@Tropic.Op.subRow q7 q2 q3))) _ (@Tropic.Lin.rzPlus q7 q19 _ (@Tropic.Lin.radd q7 q19 _ _ (@Tropic.spot_intro q7 q19 14 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q7 q19 11 _ 35 rfl rfl) q4 _ (Tropic.spot_intro q7 q19 4 q4 35 rfl rfl)
     (@Tropic.Op.subRow q7 q4 _)) _ (@Tropic.Lin.radd q7 q19 q13 _ (@Tropic.spot_intro q7 q19 15 q13 35 rfl rfl) q2 _ (@Tropic.spot_intro q7 q19 13 q2 35 rfl rfl) q3 _ (Tropic.spot_intro q7 q19 6 q3 35 rfl rfl)
     (@Tropic.Op.subRow q7 q3 q2)))
   have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q19 _ (@Tropic.Lin.radd q7 q19 _ _ (@Tropic.spot_intro q7 q19 16 _ 35 rfl rfl) q13 _ (@Tropic.spot_intro q7 q19 15 q13 35 rfl rfl) q8 _ (Tropic.spot_intro q7 q19 1 q8 35 rfl rfl)
     (@Tropic.Op.negRow q7 q13))) _ (@Tropic.Lin.radd q7 q19 q15 _ (@Tropic.spot_intro q7 q19 17 q15 35 rfl rfl) _ _ (@Tropic.spot_intro q7 q19 16 _ 35 rfl rfl) q14 _ (@Tropic.spot_intro q7 q19 18 q14 35 rfl rfl)
     (@Tropic.Op.subRow q7 q14 _))
   have q36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q19 q16 _ (@Tropic.spot_intro q7 q19 19 q16 35 rfl rfl) q14 _ (@Tropic.spot_intro q7 q19 18 q14 35 rfl rfl) _ _ (@Tropic.spot_intro q7 q19 14 _ 35 rfl rfl)
     (@Tropic.Op.subRow q7 _ q14)) _ (@Tropic.Lin.rzNeg q7 q19 _ (@Tropic.Lin.radd q7 q19 q9 _ (Tropic.spot_intro q7 q19 7 q9 35 rfl rfl) q5 _ (@Tropic.spot_intro q7 q19 10 q5 35 rfl rfl) q4 _ (Tropic.spot_intro q7 q19 4 q4 35 rfl rfl)
     (@Tropic.Op.subRow q7 q4 q5)))
   have q37 := Tropic.Lin.rzPlus _ _ _ q34 _ (Tropic.Lin.rzPlus _ _ _ q35 _ q36)
   have q38 := Tropic.Lin.ofGood _ _ false q11 true _ _ (Tropic.spot_intro q7 q19 1 q8 35 rfl rfl) rfl
   have q40 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q10 q12) (@Iff.refl _) (t i)
   have q51 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q7 q19 _ (@Tropic.Lin.radd q7 q19 q12 _ (Tropic.spot_intro q7 q19 12 q12 35 rfl rfl) q3 _ (Tropic.spot_intro q7 q19 6 q3 35 rfl rfl) q2 _
     (@Tropic.spot_intro q7 q19 13 q2 35 rfl rfl) (@Tropic.Op.subRow q7 q2 q3))) 2
   have q52 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q7 q19 _ (@Tropic.Lin.radd q7 q19 q13 _ (@Tropic.spot_intro q7 q19 15 q13 35 rfl rfl) q2 _ (@Tropic.spot_intro q7 q19 13 q2 35 rfl rfl) q3 _
     (Tropic.spot_intro q7 q19 6 q3 35 rfl rfl) (@Tropic.Op.subRow q7 q3 q2))) 2
   have q53 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q19 20 q17 35 rfl rfl) _ _ (Tropic.spot_intro q7 q19 15 q13 35 rfl rfl) _ _ (Tropic.spot_intro q7 q19 18 q14 35 rfl rfl) (Tropic.Op.subRow q7 q14 q13)
   have q54 := Tropic.Lin.rzPlus _ _ _ q53 _ (@Tropic.Lin.rzNeg q7 q19 _ (@Tropic.Lin.radd q7 q19 q15 _ (Tropic.spot_intro q7 q19 17 q15 35 rfl rfl) _ _ (@Tropic.spot_intro q7 q19 16 _ 35 rfl rfl) q14 _
     (Tropic.spot_intro q7 q19 18 q14 35 rfl rfl) (@Tropic.Op.subRow q7 q14 _)))
   have q55 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q19 _ _ (@Tropic.spot_intro q7 q19 16 _ 35 rfl rfl) q13 _ (@Tropic.spot_intro q7 q19 15 q13 35 rfl rfl) q8 _ (Tropic.spot_intro q7 q19 1 q8 35 rfl rfl)
     (@Tropic.Op.negRow q7 q13)) _ q54
   have q56 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q51 _ q52) _ q55
   have q57 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q8)
   have q58 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q7 q19 1 q8 35 rfl rfl) q57
   have q59 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q56) (Tropic.Pack.spot (Nat.pow 35 1)) q58
   have q88 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q7 q19 _ (@Tropic.Lin.radd q7 q19 q12 _ (Tropic.spot_intro q7 q19 12 q12 35 rfl rfl) q3 _ (Tropic.spot_intro q7 q19 6 q3 35 rfl rfl) q2 _
     (@Tropic.spot_intro q7 q19 13 q2 35 rfl rfl) (@Tropic.Op.subRow q7 q2 q3)) _ (@Tropic.Lin.radd q7 q19 _ _ (@Tropic.spot_intro q7 q19 25 _ 35 rfl rfl) q4 _ (Tropic.spot_intro q7 q19 4 q4 35 rfl rfl) _ _
     (@Tropic.spot_intro q7 q19 11 _ 35 rfl rfl) (@Tropic.Op.subRow q7 _ q4))) _ (@Tropic.Lin.rzPlus q7 q19 _ (@Tropic.Lin.radd q7 q19 q18 _ (@Tropic.spot_intro q7 q19 22 q18 35 rfl rfl) q12 _
     (Tropic.spot_intro q7 q19 12 q12 35 rfl rfl) _ _ (@Tropic.spot_intro q7 q19 23 _ 35 rfl rfl) (@Tropic.Op.subRow q7 _ q12)) _ (@Tropic.Lin.radd q7 q19 _ _ (@Tropic.spot_intro q7 q19 26 _ 35 rfl rfl) _ _
     (@Tropic.spot_intro q7 q19 23 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q7 q19 25 _ 35 rfl rfl) (@Tropic.Op.subRow q7 _ _)))
   have q89 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q19 _ (@Tropic.Lin.radd q7 q19 _ _ (@Tropic.spot_intro q7 q19 16 _ 35 rfl rfl) q13 _ (Tropic.spot_intro q7 q19 15 q13 35 rfl rfl) q8 _ (Tropic.spot_intro q7 q19 1 q8 35 rfl rfl)
     (@Tropic.Op.negRow q7 q13))) _ (@Tropic.Lin.rzPlus q7 q19 _ (@Tropic.Lin.radd q7 q19 q15 _ (Tropic.spot_intro q7 q19 17 q15 35 rfl rfl) _ _ (@Tropic.spot_intro q7 q19 16 _ 35 rfl rfl) q14 _ (Tropic.spot_intro q7 q19 18 q14 35 rfl rfl)
     (@Tropic.Op.subRow q7 q14 _)) _ (@Tropic.Lin.radd q7 q19 q16 _ (Tropic.spot_intro q7 q19 19 q16 35 rfl rfl) q14 _ (Tropic.spot_intro q7 q19 18 q14 35 rfl rfl) _ _ (@Tropic.spot_intro q7 q19 14 _ 35 rfl rfl)
     (@Tropic.Op.subRow q7 _ q14)))
   have q90 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q7 q19 _ (@Tropic.Lin.radd q7 q19 _ _ (@Tropic.spot_intro q7 q19 14 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q7 q19 11 _ 35 rfl rfl) q4 _ (Tropic.spot_intro q7 q19 4 q4 35 rfl rfl)
     (@Tropic.Op.subRow q7 q4 _)) _ (@Tropic.Lin.radd q7 q19 q13 _ (Tropic.spot_intro q7 q19 15 q13 35 rfl rfl) q2 _ (@Tropic.spot_intro q7 q19 13 q2 35 rfl rfl) q3 _ (Tropic.spot_intro q7 q19 6 q3 35 rfl rfl)
     (@Tropic.Op.subRow q7 q3 q2))) _ q89
   have q91 := Tropic.Lin.ofZero _ _ true q16 _ (Tropic.Lin.rzPlus _ _ _ q88 _ q90)
   have q92 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q7 q19 1 q8 35 rfl rfl) q24
   have q102 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q19 _ (@Tropic.Lin.radd q7 q19 q18 _ (Tropic.spot_intro q7 q19 22 q18 35 rfl rfl) q12 _ (Tropic.spot_intro q7 q19 12 q12 35 rfl rfl) _ _
     (@Tropic.spot_intro q7 q19 23 _ 35 rfl rfl) (@Tropic.Op.subRow q7 _ q12))) _ (@Tropic.Lin.radd q7 q19 _ _ (@Tropic.spot_intro q7 q19 24 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q7 q19 21 _ 35 rfl rfl) _ _
     (@Tropic.spot_intro q7 q19 23 _ 35 rfl rfl) (@Tropic.Op.subRow q7 _ _))
   have q103 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q19 _ (@Tropic.Lin.radd q7 q19 _ _ (@Tropic.spot_intro q7 q19 21 _ 35 rfl rfl) q12 _ (Tropic.spot_intro q7 q19 12 q12 35 rfl rfl) q8 _ (Tropic.spot_intro q7 q19 1 q8 35 rfl rfl)
     (@Tropic.Op.negRow q7 q12))) _ q102
   have q104 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q7 q19 1 q8 35 rfl rfl) q24
   have q105 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q18 _ q103) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1))) q104
   have q108 := Tropic.spot_intro q7 q19 24 (Tropic.Op.sub q7 |q2 - q3| (Tropic.Op.neg q7 q12)) 35 rfl rfl
   have q123 := Tropic.spot_intro q7 q19 26 (Tropic.Op.sub q7 (logF q2 - q4) |q2 - q3|) 35 rfl rfl
   have q124 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (logF q2 - q4) |q2 - q3|)) (@Tropic.Op.leSub q7 _ _) (logF_lip q3 q2)
   have q166 := Tropic.spot_intro q7 q19 3 (Tropic.Op.sub q7 q4 (max q3 0)) 35 rfl rfl
   have q167 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q4 (max q3 0))) (Tropic.Op.leSub q7 q4 (max q3 0)) (@And.right _ _ (@logF_bounds q3))
   have q178 := Tropic.checked q7 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4))))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 4))) 1))) 35 rfl rfl
   have q180 := fun (q1 : ¬AlmostEq (Scale.v G) (logF q2) q5) => have q42 := (fun (q41 : ¬Tropic.Cmp q7 (Scale.v G) q10 q11) => q1 (@Iff.mpr _ _ (@Iff.refl _) q41) :); have q43 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q42) (Tropic.Step.cmp_z _ _ _ _ q40) :); have q45 := (fun (q39 : Tropic.Cmp q7 q28 q11 q12) => have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 12 q12 35 rfl rfl) _ _
     (Tropic.spot_intro q7 q19 8 q10 35 rfl rfl) q40 (Tropic.Step.cmp_link _ _ _ _ q39 q43) _ (@Tropic.Mag.plus q7 q19 _ _ (@Tropic.Mag.weak q7 q19 _ _ q10 _ (Tropic.spot_intro q7 q19 8 q10 35 rfl rfl) q11 _
     (Tropic.spot_intro q7 q19 9 q11 35 rfl rfl) (Classical.byContradiction q42) (Tropic.Step.cmp_z _ _ _ _ q40) (@Tropic.Mag.rootMark q7 _)) _ (@Tropic.Mag.weak q7 q19 _ q28 q11 _ (Tropic.spot_intro q7 q19 9 q11 35 rfl rfl) q12 _
     (Tropic.spot_intro q7 q19 12 q12 35 rfl rfl) q39 q43 (@Tropic.Mag.twoMark q7 _))) (@Tropic.checked q7 q19 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q44 :) :); have q46 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q7 q19 12 q12 35 rfl rfl) q45 :); have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1))) q38 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12))) q46 :);
     have q48 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q11 _ q37) _ q47 :); have q76 := (fun (q49 : Tropic.Cmp q7 q28 q11 q15) => have q64 := (fun (q62 : ¬Tropic.Good q7 false false q17) =>
     Tropic.Step.cmp_link _ _ _ _ q49 q43 (@Tropic.Op.maxComp q7 q13 _ q62) :); have q65 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q64) :); have q66 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _
     (Tropic.spot_intro q7 q19 20 q17 35 rfl rfl) q65 :); have q70 := (fun (q68 : Tropic.Good q7 true true q15) => have q69 := (Tropic.Step.sign_zero _ q15 (@Tropic.Op.maxY q7 q13 _) q68 :); (Tropic.Step.cmp_link _ _ _ _ q49 q43 q69 :) :);
     have q72 := (fun (q50 : ¬Tropic.Promo q7 false q15 q12) => have q60 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q19 12 q12 35 rfl rfl) q50 :); have q61 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 35 12)) q60 2 :); have q67 := (Tropic.Lin.plus _ _ _ _ _ q61 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 20))) q66 :); (Tropic.Lin.finish q7 q19 true q15 true (Tropic.Pack.spot (Nat.pow 35 17))
     (Tropic.spot_intro q7 q19 17 q15 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 12))
     (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13))))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 15)) (Tropic.Pack.spot
     (Nat.pow 35 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))))) 2)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 16)) (Tropic.Pack.spot (Nat.pow 35 15))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 20)) (Tropic.Pack.spot (Nat.pow 35 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 18)))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 17)) (Tropic.Pack.spot (Nat.pow 35 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 18)))))))) (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 12)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 20))))) (Tropic.Lin.plus _ _ _ _ _ q59 _ q67) 0 (@Tropic.checked q7 q19 _ 35 rfl rfl) q70 :) :);
     have q73 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q72) :); have q74 := (Tropic.Step.cmp_link _ q28 _ _ q73 (Tropic.Step.cmp_link _ _ _ _ q49 q43) :); have q75 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q7 q19 12 q12 35 rfl rfl) _ _ (Tropic.spot_intro q7 q19 9 q11 35 rfl rfl) q45 q74 _ (@Tropic.Mag.plus q7 q19 q28 _ (@Tropic.Mag.weak q7 q19 q28 q28 q11 _ (Tropic.spot_intro q7 q19 9 q11 35 rfl rfl) q15 _
     (Tropic.spot_intro q7 q19 17 q15 35 rfl rfl) q49 q43 (@Tropic.Mag.rootMark q7 q28)) _ (@Tropic.Mag.weak q7 q19 q28 q28 q15 _ (Tropic.spot_intro q7 q19 17 q15 35 rfl rfl) q12 _ (Tropic.spot_intro q7 q19 12 q12 35 rfl rfl) q73
     (Tropic.Step.cmp_link _ _ _ _ q49 q43) (@Tropic.Mag.rootMark q7 q28))) (@Tropic.checked q7 q19 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q75 :) :); have q77 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q7 q19 17 q15 35 rfl rfl) q76 :); have q147 := (fun (q78 : Tropic.Cmp q7 q28 q11 q16) => have q82 := (fun (q79 : Tropic.Cmp q7 q28 q16 q12) => have q80 := (Tropic.Step.cmp_link _ _ _ _ q79
     (Tropic.Step.cmp_link _ _ _ _ q78 q43) :); have q81 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 12 q12 35 rfl rfl) _ _ (Tropic.spot_intro q7 q19 9 q11 35 rfl rfl) q45 q80 _ (@Tropic.Mag.plus q7 q19 q28 _
     (@Tropic.Mag.weak q7 q19 q28 q28 q11 _ (Tropic.spot_intro q7 q19 9 q11 35 rfl rfl) q16 _ (Tropic.spot_intro q7 q19 19 q16 35 rfl rfl) q78 q43 (@Tropic.Mag.rootMark q7 q28)) _ (@Tropic.Mag.weak q7 q19 q28 q28 q16 _
     (Tropic.spot_intro q7 q19 19 q16 35 rfl rfl) q12 _ (Tropic.spot_intro q7 q19 12 q12 35 rfl rfl) q79 (Tropic.Step.cmp_link _ _ _ _ q78 q43) (@Tropic.Mag.rootMark q7 q28))) (@Tropic.checked q7 q19 _ 35 rfl rfl) :);
     (Tropic.Mag.finish _ _ q81 :) :); have q96 := (fun (q93 : Tropic.Promo q7 true q16 q12) => have q94 := (Tropic.Step.cmp_link _ q28 _ _ (Tropic.Step.promo_cmp _ _ _ _ q93) (Tropic.Step.cmp_link _ _ _ _ q78 q43) :);
     have q95 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 12 q12 35 rfl rfl) _ _ (Tropic.spot_intro q7 q19 9 q11 35 rfl rfl) q45 q94 _ (@Tropic.Mag.plus q7 q19 q28 _ (@Tropic.Mag.weak q7 q19 q28 q28 q11 _
     (Tropic.spot_intro q7 q19 9 q11 35 rfl rfl) q16 _ (Tropic.spot_intro q7 q19 19 q16 35 rfl rfl) q78 q43 (@Tropic.Mag.rootMark q7 q28)) _ (@Tropic.Mag.weak q7 q19 q28 q28 q16 _ (Tropic.spot_intro q7 q19 19 q16 35 rfl rfl) q12 _
     (Tropic.spot_intro q7 q19 12 q12 35 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q93) (Tropic.Step.cmp_link _ _ _ _ q78 q43) (@Tropic.Mag.rootMark q7 q28))) (@Tropic.checked q7 q19 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q95 :) :);
     have q97 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q19 12 q12 35 rfl rfl) q96 :); have q98 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12))) q97 2 :);
     have q99 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1))) q92 _ q98 :); have q120 := (fun (q100 : Tropic.Cmp q7 q28 q16 q18) => have q109 := (Tropic.Step.of_zero _
     (Tropic.Op.sub q7 |q2 - q3| (Tropic.Op.neg q7 q12)) true (@Tropic.Op.maxComp q7 q12 _ (@Tropic.Step.cmp_link q7 q28 q16 q18 q100 (Tropic.Step.cmp_link _ _ _ _ q78 q43))) :); have q114 := (fun (q111 : Tropic.Good q7 true true q18) =>
     have q112 := (Tropic.Step.sign_zero _ q18 (@Tropic.Op.maxX q7 q12 _) q111 :); (Tropic.Step.cmp_link _ _ _ _ q100 (Tropic.Step.cmp_link _ _ _ _ q78 q43) q112 :) :); have q116 := (fun (q101 : ¬Tropic.Promo q7 false q18 q12) =>
     have q106 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q19 12 q12 35 rfl rfl) q101 :); have q107 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 12)) q106 2 :); have q110 := (Tropic.Lin.plus _ _ _ _ _ q107
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 24))) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q108 q109) :); (Tropic.Lin.finish q7 q19 true q18 true (Tropic.Pack.spot (Nat.pow 35 22)) (Tropic.spot_intro q7 q19 22 q18 35 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 21)) (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1)))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 22)) (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 23))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 35 24)) (Tropic.Pack.spot (Nat.pow 35 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 23)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1)))) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 35 12)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 24))))) (Tropic.Lin.plus _ _ _ _ _ q105 _ q110) 0 (@Tropic.checked q7 q19 _ 35 rfl rfl) q114 :) :); have q117 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q116) :); have q118 := (Tropic.Step.cmp_link _ _ _ _ q100 (Tropic.Step.cmp_link _ _ _ _ q78 q43) :); have q119 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 12 q12 35 rfl rfl) _ _
     (Tropic.spot_intro q7 q19 19 q16 35 rfl rfl) q82 (Tropic.Step.cmp_link _ q28 _ _ q117 q118) _ (@Tropic.Mag.plus q7 q19 q28 _ (@Tropic.Mag.weak q7 q19 q28 q28 q16 _ (Tropic.spot_intro q7 q19 19 q16 35 rfl rfl) q18 _
     (Tropic.spot_intro q7 q19 22 q18 35 rfl rfl) q100 (Tropic.Step.cmp_link _ _ _ _ q78 q43) (@Tropic.Mag.rootMark q7 q28)) _ (@Tropic.Mag.weak q7 q19 q28 q28 q18 _ (Tropic.spot_intro q7 q19 22 q18 35 rfl rfl) q12 _
     (Tropic.spot_intro q7 q19 12 q12 35 rfl rfl) q117 q118 (@Tropic.Mag.rootMark q7 q28))) (@Tropic.checked q7 q19 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q119 :) :); have q121 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q7 q19 22 q18 35 rfl rfl) q120 :); have q130 := (fun (q128 : Tropic.Good q7 true false q16) => have q129 := (Tropic.Step.sign_zero _ _ q128 (@Iff.mp _ _ (@Tropic.Op.leSub q7 _ q14) (@logF_lip q2 q3)) :);
     (Tropic.Step.cmp_link _ _ _ _ q78 q43 q129 :) :); have q132 := (fun (q87 : ¬Tropic.Cmp q7 q28 q16 q15) => have q122 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q19 17 q15 35 rfl rfl) q87 :);
     have q125 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 26))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q123 q124) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 17))) q122 :);
     have q126 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 22))) q121 _ q125 :); have q127 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q91 _ q99) _ q126 :);
     (Tropic.Lin.finish q7 q19 true q16 false (Tropic.Pack.spot (Nat.pow 35 19)) (Tropic.spot_intro q7 q19 19 q16 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 25)) (Tropic.Pack.spot
     (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 22)) (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 23)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 26)) (Tropic.Pack.spot (Nat.pow 35 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 25)))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 14)) (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 15))
     (Tropic.Pack.spot (Nat.pow 35 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 16)) (Tropic.Pack.spot (Nat.pow 35 15)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 17)) (Tropic.Pack.spot (Nat.pow 35 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 18))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 19)) (Tropic.Pack.spot (Nat.pow 35 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 1))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12))) 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 22))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 17)))))) q127 0 (@Tropic.checked q7 q19 _ 35 rfl rfl) q130 :) :); have q134 := (fun (q86 : ¬Tropic.Good q7 false false q17) => Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q132) (Tropic.Step.cmp_link _ _ _ _ q78 q43) (@Tropic.Op.maxComp q7 q13 _ q86) :); have q135 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q134) :);
     have q136 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q7 q19 20 q17 35 rfl rfl) q135 :); have q141 := (fun (q138 : Tropic.Good q7 true true q15) => have q139 := (Tropic.Step.sign_zero _ q15
     (@Tropic.Op.maxY q7 q13 _) q138 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q132) (Tropic.Step.cmp_link _ _ _ _ q78 q43) q139 :) :); have q143 := (fun (q83 : ¬Tropic.Promo q7 false q15 q12) =>
     have q84 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q19 12 q12 35 rfl rfl) q83 :); have q85 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 12)) q84 2 :); have q137 := (Tropic.Lin.plus _ _ _ _ _ q85
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 20))) q136 :); (Tropic.Lin.finish q7 q19 true q15 true (Tropic.Pack.spot (Nat.pow 35 17)) (Tropic.spot_intro q7 q19 17 q15 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 13))))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 15)) (Tropic.Pack.spot (Nat.pow 35 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))))) 2))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 16)) (Tropic.Pack.spot (Nat.pow 35 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 35 20)) (Tropic.Pack.spot (Nat.pow 35 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 18)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 17)) (Tropic.Pack.spot
     (Nat.pow 35 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 18)))))))) (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 12)) 2) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 20))))) (Tropic.Lin.plus _ _ _ _ _ q59 _ q137) 0 (@Tropic.checked q7 q19 _ 35 rfl rfl) q141 :) :); have q144 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q143) :); have q145 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q132) (Tropic.Step.cmp_link _ _ _ _ q78 q43) :); have q146 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 12 q12 35 rfl rfl) _ _ (Tropic.spot_intro q7 q19 19 q16 35 rfl rfl) q82
     (Tropic.Step.cmp_link _ q28 _ _ q144 q145) _ (@Tropic.Mag.plus q7 q19 q28 _ (@Tropic.Mag.weak q7 q19 q28 q28 q15 _ (Tropic.spot_intro q7 q19 17 q15 35 rfl rfl) q12 _ (Tropic.spot_intro q7 q19 12 q12 35 rfl rfl) q144 q145
     (@Tropic.Mag.rootMark q7 q28)) _ (@Tropic.Mag.weak q7 q19 q28 q28 q16 _ (Tropic.spot_intro q7 q19 19 q16 35 rfl rfl) q15 _ (Tropic.spot_intro q7 q19 17 q15 35 rfl rfl) (Classical.byContradiction q132)
     (Tropic.Step.cmp_link _ _ _ _ q78 q43) (@Tropic.Mag.rootMark q7 q28))) (@Tropic.checked q7 q19 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q146 :) :); have q148 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q7 q19 19 q16 35 rfl rfl) q147 :); have q153 := (fun (q33 : ¬Tropic.Cmp q7 q28 q11 q9) => have q149 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q19 7 q9 35 rfl rfl) q33 :);
     have q150 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19))) q148 (Tropic.Pack.spot (Nat.pow 35 7)) q149 :); have q151 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 17))) q77 _ q150 :); (Tropic.Lin.finish q7 q19 false q11 false (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.spot_intro q7 q19 9 q11 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 35 12)) (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 14)) (Tropic.Pack.spot (Nat.pow 35 11)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 15)) (Tropic.Pack.spot (Nat.pow 35 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6)))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 16)) (Tropic.Pack.spot (Nat.pow 35 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 35 17)) (Tropic.Pack.spot (Nat.pow 35 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 18))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 19)) (Tropic.Pack.spot
     (Nat.pow 35 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 4)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 17)))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19))) (Tropic.Pack.spot (Nat.pow 35 7))))) (Tropic.Lin.plus _ _ _ _ _ q48 _ q151) 0 (@Tropic.checked q7 q19 _ 35 rfl rfl) q43 :) :);
     have q154 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q153) q43 :); have q156 := (fun (q32 : ¬Tropic.Cmp q7 (Scale.v G) q10 q9) => have q155 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q7 q19 7 q9 35 rfl rfl) _ _ (Tropic.spot_intro q7 q19 8 q10 35 rfl rfl) q32 q154 _ (@Tropic.Mag.plus q7 q19 _ _ (@Tropic.Mag.weak q7 q19 _ _ q10 _ (Tropic.spot_intro q7 q19 8 q10 35 rfl rfl) q11 _
     (Tropic.spot_intro q7 q19 9 q11 35 rfl rfl) (Classical.byContradiction q42) (Tropic.Step.cmp_z _ _ _ _ q40) (@Tropic.Mag.rootMark q7 _)) _ (@Tropic.Mag.weak q7 q19 _ q28 q11 _ (Tropic.spot_intro q7 q19 9 q11 35 rfl rfl) q9 _
     (Tropic.spot_intro q7 q19 7 q9 35 rfl rfl) (Classical.byContradiction q153) q43 (@Tropic.Mag.twoMark q7 _))) (@Tropic.checked q7 q19 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q155 :) :); have q158 := (fun (q31 : Tropic.Cmp q7
     (Scale.v G) q4 q10) => @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q10 q9) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q4) q31) (Classical.byContradiction q156) :); have q163 := (fun (q30 : Tropic.Promo q7 true q4 q3) =>
     have q159 := (Tropic.Step.cmp_link _ q28 _ _ (Tropic.Step.promo_cmp _ _ _ _ q30) (Tropic.Step.cmp_z _ _ _ _ q158) :); have q160 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 6 q3 35 rfl rfl) _ _
     (Tropic.spot_intro q7 q19 8 q10 35 rfl rfl) (@Scale.R.mod G (x i)) q159 (Tropic.Mag.rootMark q7 (Scale.v G)) :); have q161 := (Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q7 q19 4 q4 35 rfl rfl) _ _
     (Tropic.spot_intro q7 q19 6 q3 35 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q30) (Tropic.Step.cmp_z _ _ _ _ q158) (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q162 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q7 q19 8 q10 35 rfl rfl) _ _ (Tropic.spot_intro q7 q19 4 q4 35 rfl rfl) q158 (Tropic.Step.cmp_z _ _ _ _ q40) _ (Tropic.Mag.plus _ _ _ _ q160 _ q161) (@Tropic.checked q7 q19 _ 35 rfl rfl) :);
     (Tropic.Mag.finish _ _ q162 :) :); have q164 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q19 6 q3 35 rfl rfl) q163 :); have q165 := (Tropic.Lin.plus _ _ _ _ _ q29 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 6))) q164 :); have q172 := (fun (q170 : Tropic.Good q7 true true q4) => have q171 := (Tropic.Step.sign_zero q7 q4 (@And.left _ _ (@logF_bounds q3)) q170 :); (Tropic.Step.cmp_z _ _ _ _ q158 q171 :) :); have q174 := (fun
     (q27 : ¬Tropic.Cmp q7 q28 q4 (Tropic.Op.sub q7 (max q3 0) q3)) => have q168 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q7 q19 5 _ 35 rfl rfl) q27 :); have q169 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 5))) q168 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q166 q167) :); (Tropic.Lin.finish q7 q19 true q4 true (Tropic.Pack.spot (Nat.pow 35 4))
     (Tropic.spot_intro q7 q19 4 q4 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4))))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))))) (Tropic.Lin.plus _ _ _ _ _ q165 _ q169) 0 (@Tropic.checked q7 q19 _ 35 rfl rfl) q172 :) :);
     have q175 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q174) (Tropic.Step.cmp_z _ _ _ _ q158) :); have q176 := (Tropic.Step.of_zero _ (Tropic.Op.sub q7 (max q3 0) q8) true (Tropic.Op.maxComp q7 q3 q8 q175) :);
     have q177 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q20 q176) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3)))
     (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q166 q167) :); (Tropic.Lin.finish q7 q19 true q4 true (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.spot_intro q7 q19 4 q4 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))) (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 35 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3)))))
                                                         (Tropic.Lin.plus _ _ _ _ _ q26 _ q177) 0 q178 q172 :)
   exact Classical.byContradiction q180)

open ScaleSeq

theorem logF_small {x} (m : ledgerD.Mod x) : logF x ≺ Q 0 := by
  unfold ledgerD at m
  have h : logF x ≤ hlog (Q 510000001) := by
    unfold logF
    suffices ∀ a b : ℝˢ, 0 < a → a ≤ b → hlog a ≤ hlog b from this _ _ (by (set_option backward.isDefEq.respectTransparency false in
                                                                            have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                            let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                            have q4 := Tropic.Op.subRow q3 (max x 0) (Tropic.Step.zero q3)
                                                                            let q5 := Tropic.Step.one q3
                                                                            have q6 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max x 0) (Tropic.Step.zero q3)) fun h =>
                                                                                                                 Tropic.Step.zero q3) (Tropic.fork q3 2 (fun h => max x 0) (Tropic.fork q3 3 (fun h => q5) fun h => 1 + max x 0)) }) 0
                                                                              (Tropic.Op.sub q3 (max x 0) (Tropic.Step.zero q3)) 11 rfl rfl
                                                                            have q7 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max x 0) (Tropic.Step.zero q3)) fun h =>
                                                                                                                 Tropic.Step.zero q3) (Tropic.fork q3 2 (fun h => max x 0) (Tropic.fork q3 3 (fun h => q5) fun h => 1 + max x 0)) }) 1
                                                                              (Tropic.Step.zero q3) 11 rfl rfl
                                                                            have q8 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max x 0) (Tropic.Step.zero q3)) fun h =>
                                                                                                                 Tropic.Step.zero q3) (Tropic.fork q3 2 (fun h => max x 0) (Tropic.fork q3 3 (fun h => q5) fun h => 1 + max x 0)) }) 2
                                                                              (max x 0) 11 rfl rfl
                                                                            have q9 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q6 _ _ q7 _ _ q8 q4)
                                                                            have q10 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 _ q5 _ (@Tropic.spot_intro q3 _ 3 q5 11 rfl rfl) _ _ q8 _ _ (@Tropic.spot_intro q3 _ 4 _ 11 rfl rfl) rfl)
                                                                            have q11 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q9 _ q10)
                                                                            have q12 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q3)
                                                                            have q13 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ q7 (Tropic.Step.of_zero _ _ false q12)
                                                                            have q14 := Tropic.Lin.plus _ _ _ _ _ q11 (Tropic.Pack.spot (Nat.pow 11 1)) q13
                                                                            have q17 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max x 0) (Tropic.Step.zero q3)) fun h =>
                                                                                                                  Tropic.Step.zero q3) (Tropic.fork q3 2 (fun h => max x 0) (Tropic.fork q3 3 (fun h => q5) fun h => 1 + max x 0)) }) 4
                                                                              (1 + max x 0) 11 rfl rfl
                                                                            have q19 := Tropic.Lin.ofGood _ _ true q5 false _ _ q6 (Tropic.Op.maxY q3 x (Tropic.Step.zero q3))
                                                                            have q22 := fun (q1 : ¬0 < 1 + max x 0) => have q16 := (fun (q15 : ¬Tropic.Good q3 true true (1 + max x 0)) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q3 _ _) q15) :);
                                                                              have q18 := (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q17 (Classical.byContradiction q16) :); have q20 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 0)) q19
                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q18 :);
                                                                              (Tropic.Lin.finish q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max x 0) (Tropic.Step.zero q3)) fun h =>
                                                                                                         Tropic.Step.zero q3) (Tropic.fork q3 2 (fun h => max x 0) (Tropic.fork q3 3 (fun h => q5) fun h => 1 + max x 0)) }) true q5 true
                                                                                 (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro _ _ 3 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))
                                                                                 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                 (Nat.pow 11 4)))))) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                 (Nat.pow 11 4))))) (Tropic.Lin.plus _ _ _ _ _ q14 _ q20) 0 (@Tropic.checked q3 _ _ 11 rfl rfl) (Tropic.Step.pos_one q3) :)
                                                                            exact Classical.byContradiction q22)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                                       let q2 := Q 510000001
                                                                                                                       have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                                       let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                                                                       let q5 := Tropic.Step.zero q4
                                                                                                                       let q6 := Tropic.Step.one q4
                                                                                                                       let q7 := Scale.v (QS 510000000)
                                                                                                                       let q8 := Tropic.Step.cost q4 q7
                                                                                                                       have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                                       let q10 : (Tropic.Basis q4) := { base := 15, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (max x 0) q5) (Tropic.fork q4 1 (fun h => q5) fun h => max x 0)) (Tropic.fork q4 3 (fun h => q6) (Tropic.fork q4 4 (fun h => 1 + max x 0) fun h => Tropic.Op.sub q4 (1 + max x 0) q2))) (Tropic.fork q4 8
                                                                                                                         (Tropic.fork q4 6 (fun h => q2) (Tropic.fork q4 7 (fun h => Tropic.Op.sub q4 (max x 0) x) fun h => x))
                                                                                                                         (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => q8) fun h => q7) (Tropic.fork q4 11 (fun h => 2) fun h =>
                                                                                                                         Tropic.Op.sub q4 2 q7))) }
                                                                                                                       have q11 := Tropic.spot_intro q4 q10 4 (1 + max x 0) 15 rfl rfl
                                                                                                                       have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q10 3 q6 15 rfl rfl) _ _ (Tropic.spot_intro q4 q10 2
                                                                                                                         (max x 0) 15 rfl rfl) _ _ q11 (@Eq.refl (NSA.Obj.El (fixed ℝ)) (1 + max x 0))
                                                                                                                       have q13 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 q10 _ _ (@Tropic.spot_intro q4 q10 5 _ 15 rfl rfl) q2 _
                                                                                                                         (@Tropic.spot_intro q4 q10 6 q2 15 rfl rfl) _ _ q11 (@Tropic.Op.subRow q4 _ q2))
                                                                                                                       have q14 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 15 rfl rfl) _ _
                                                                                                                         (@Tropic.spot_intro _ _ 1 _ 15 rfl rfl) _ _ (@Tropic.spot_intro _ _ 2 _ 15 rfl rfl) (@Tropic.Op.subRow _ _ _)) _
                                                                                                                         (Tropic.Lin.rzPlus _ _ _ q12 _ q13)
                                                                                                                       have q15 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q5)
                                                                                                                       have q16 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q4 q10 1 q5 15 rfl rfl) q15
                                                                                                                       have q17 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q2 _ q14) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                         (Nat.pow 15 1))) q16
                                                                                                                       let q18 := Tropic.Step.two q4
                                                                                                                       have q19 := @Iff.mp _ (¬Tropic.Cmp q4 q18 q2 q6) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                                                                                                       have q20 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q10 3 q6 15 rfl rfl) q19
                                                                                                                       have q22 := @Nat.le_of_ble_eq_true (Nat.succ 510000000) 510000001 rfl
                                                                                                                       let q23 := Q 510000000
                                                                                                                       have q24 := @Iff.mp _ (¬Tropic.Cmp q4 q23 q2 q6) (@Iff.refl _) (Q_gap q22)
                                                                                                                       have q26 := Tropic.Lin.ofZero _ _ true q2 _ (@Tropic.Lin.rzPlus q4 q10 _ (@Tropic.Lin.radd q4 q10 _ _
                                                                                                                         (@Tropic.spot_intro q4 q10 7 _ 15 rfl rfl) x _ (@Tropic.spot_intro q4 q10 8 x 15 rfl rfl) _ _
                                                                                                                         (Tropic.spot_intro q4 q10 2 (max x 0) 15 rfl rfl) (@Tropic.Op.subRow q4 _ x)) _ (Tropic.Lin.rzPlus _ _ _ q12 _ q13))
                                                                                                                       have q27 := Tropic.Lin.plus _ _ _ _ _ q26 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) q20
                                                                                                                       have q31 := fun (q29 : Tropic.Good q4 false false q23) => @Iff.mp (0 < q23) (¬Tropic.Good q4 true true q23)
                                                                                                                         (Tropic.Op.ltNot q4 q5 q23) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q4 q23 true q29)
                                                                                                                       have q32 := Tropic.Step.cmp_link q4 q7 q23 q6 (@And.right _ _ (@QS_cmp _)) q31
                                                                                                                       have q34 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q10 3 q6 15 rfl rfl)
                                                                                                                       have q35 := Tropic.Mag.ofUnit _ _ q23 _ (Tropic.Mag.negUnit _ _ _ q34)
                                                                                                                       have q37 := Tropic.Mag.ofUnit _ _ q18 _ (Tropic.Mag.negUnit _ _ _ q34)
                                                                                                                       have q40 := fun (q38 : Tropic.Good q4 false false q8) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q38)
                                                                                                                       have q49 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzPlus q4 q10 _ (@Tropic.Lin.rscale q4 q10 _ _
                                                                                                                         (@Tropic.spot_intro q4 q10 11 _ 15 rfl rfl) q6 _ (Tropic.spot_intro q4 q10 3 q6 15 rfl rfl) 1 2
                                                                                                                         (@Tropic.Op.castRow q4 2)) _ (@Tropic.Lin.radd q4 q10 _ _ (@Tropic.spot_intro q4 q10 12 _ 15 rfl rfl) q7 _
                                                                                                                         (Tropic.spot_intro q4 q10 10 q7 15 rfl rfl) _ _ (@Tropic.spot_intro q4 q10 11 _ 15 rfl rfl)
                                                                                                                         (@Tropic.Op.subRow q4 _ q7)))
                                                                                                                       have q51 := Tropic.spot_intro q4 q10 12 (Tropic.Op.sub q4 2 q7) 15 rfl rfl
                                                                                                                       have q52 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 q7)) (Tropic.Op.leSub q4 2 q7) (Scale.two_le
                                                                                                                         (QS 510000000))
                                                                                                                       have q55 := fun (q48 : ¬Tropic.Promo q4 true q6 q7) => have q50 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                                                                         (Tropic.spot_intro q4 q10 10 q7 15 rfl rfl) q48 :); have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                                                                         (Tropic.Pack.spot (Nat.pow 15 10))) q50 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12)))
                                                                                                                         (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q51 q52) :);
                                                                                                                         (Tropic.Lin.finish q4 q10 true q6 true (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.spot_intro q4 q10 3 q6 15 rfl rfl)
                                                                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 11)) 1)
                                                                                                                            (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 3)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                            (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                            (Nat.pow 15 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Pack.swap
                                                                                                                            (Tropic.Pack.spot (Nat.pow 15 12))))) (Tropic.Lin.plus _ _ _ _ _ q49 _ q53) 1 (@Tropic.checked q4 q10 _ 15 rfl rfl)
                                                                                                                            (Tropic.Step.pos_one q4) :)
                                                                                                                       have q56 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q55)
                                                                                                                       have q57 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q10 10 q7 15 rfl rfl) _ _
                                                                                                                         (Tropic.spot_intro q4 q10 3 q6 15 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q18 _ _ q56 q32)
                                                                                                                         (Tropic.Mag.rootMark q4 q23)
                                                                                                                       have q63 := fun (q28 : Tropic.Promo q4 true q2 x) => have q33 := (Tropic.Step.cmp_link _ q18 _ _
                                                                                                                         (Tropic.Step.promo_cmp _ _ _ _ q28) (Tropic.Step.cmp_z _ _ _ _ q24) :); have q44 := (Tropic.Mag.weak _ _ _ q18 _ _
                                                                                                                         (Tropic.spot_intro q4 q10 6 q2 15 rfl rfl) _ _ (Tropic.spot_intro q4 q10 8 x 15 rfl rfl)
                                                                                                                         (Tropic.Step.promo_cmp _ _ _ _ q28) (Tropic.Step.cmp_z _ _ _ _ q24) (Tropic.Mag.rootMark q4 q18) :); have q46 := (fun
                                                                                                                         (q36 : Tropic.Cmp q4 q18 q8 q6) => have q41 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                                         (Tropic.spot_intro q4 q10 9 q8 15 rfl rfl) _ _ (Tropic.spot_intro q4 q10 3 q6 15 rfl rfl) q36 q40
                                                                                                                         (Tropic.Mag.rootMark q4 q18) :); have q42 := (Tropic.Mag.forceMark _ _ _ _ _
                                                                                                                         (Tropic.spot_intro q4 q10 9 q8 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q37 _ q41)
                                                                                                                         (@Tropic.checked q4 q10 _ 15 rfl rfl) :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                                         (Tropic.spot_intro q4 q10 8 x 15 rfl rfl) _ _ (Tropic.spot_intro q4 q10 3 q6 15 rfl rfl) m q33 q42 :);
                                                                                                                         have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q10 3 q6 15 rfl rfl) _ _
                                                                                                                         (Tropic.spot_intro q4 q10 6 q2 15 rfl rfl) q19 q32 _ (Tropic.Mag.plus _ _ _ _ q43 _ q44)
                                                                                                                         (@Tropic.checked q4 q10 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q45 :) :); have q47 := (Tropic.Mag.weak _ _ _ q18 _ _
                                                                                                                         (Tropic.spot_intro q4 q10 9 q8 15 rfl rfl) _ _ (Tropic.spot_intro q4 q10 10 q7 15 rfl rfl)
                                                                                                                         (Tropic.Step.cost_ub _ _ q46) q40 (Tropic.Mag.twoMark q4 q23) :); have q58 := (Tropic.Mag.plus _ _ _ _ q35 _
                                                                                                                         (Tropic.Mag.plus _ _ _ _ q47 _ q57) :); have q59 := (Tropic.Mag.forceMark _ _ _ _ _
                                                                                                                         (Tropic.spot_intro q4 q10 9 q8 15 rfl rfl) _ q58 (@Tropic.checked q4 q10 _ 15 rfl rfl) :);
                                                                                                                         have q60 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q10 8 x 15 rfl rfl) _ _
                                                                                                                         (Tropic.spot_intro q4 q10 3 q6 15 rfl rfl) m q33 q59 :); have q61 := (Tropic.Mag.weak _ _ _ q18 _ _
                                                                                                                         (Tropic.spot_intro q4 q10 6 q2 15 rfl rfl) _ _ (Tropic.spot_intro q4 q10 8 x 15 rfl rfl)
                                                                                                                         (Tropic.Step.promo_cmp _ _ _ _ q28) (Tropic.Step.cmp_z _ _ _ _ q24) (Tropic.Mag.twoMark q4 q23) :);
                                                                                                                         have q62 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q10 3 q6 15 rfl rfl) _ _
                                                                                                                         (Tropic.spot_intro q4 q10 6 q2 15 rfl rfl) q24 q32 _ (Tropic.Mag.plus _ _ _ _ q60 _ q61)
                                                                                                                         (@Tropic.checked q4 q10 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q62 :)
                                                                                                                       have q64 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q10 8 x 15 rfl rfl) q63
                                                                                                                       have q80 := Tropic.checked q4 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1)))
                                                                                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                         (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                         (Nat.pow 15 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5))
                                                                                                                         (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))))) (Tropic.Pack.swap
                                                                                                                         (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))
                                                                                                                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.spot (Nat.pow 15 5)))))
                                                                                                                         (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) 1))) 15 rfl rfl
                                                                                                                       have q81 := @Iff.mp (0 < q2) (¬Tropic.Good q4 true true q2) (Tropic.Op.ltNot q4 q5 q2) (@And.left _ _ (@Q_large _))
                                                                                                                       have q83 := fun (q1 : ¬1 + max x 0 ≤ q2) => have q67 := (fun (q65 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4
                                                                                                                         (1 + max x 0) q2)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ q2) (@Tropic.Step.sign_cover q4 _ q65)) :);
                                                                                                                         have q68 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ (@Tropic.spot_intro q4 q10 5 _ 15 rfl rfl)
                                                                                                                         (Classical.byContradiction q67) :); have q73 := (fun (q25 : ¬Tropic.Cmp q4 q18 q2 (Tropic.Op.sub q4 (max x 0) x)) =>
                                                                                                                         have q69 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q4 q10 7 _ 15 rfl rfl) q25 :);
                                                                                                                         have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) q69 (Tropic.Pack.spot
                                                                                                                         (Nat.pow 15 5)) q68 :); have q71 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                         (Nat.pow 15 8))) q64 _ q70 :); (Tropic.Lin.finish q4 q10 true q2 true (Tropic.Pack.spot (Nat.pow 15 6))
                                                                                                                         (Tropic.spot_intro q4 q10 6 q2 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap
                                                                                                                         (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                         (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))
                                                                                                                         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot
                                                                                                                         (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                         (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.plus
                                                                                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.spot (Nat.pow 15 5)))))
                                                                                                                         (Tropic.Lin.plus _ _ _ _ _ q27 _ q71) 0 (@Tropic.checked q4 q10 _ 15 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 q5 q2)
                                                                                                                         (@And.left _ _ (@Q_large _))) :) :); have q74 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q73)
                                                                                                                         (Tropic.Step.cmp_z _ _ _ _ q24) :); have q76 := (fun (q21 : Tropic.Cmp q4 q18 q2 (Tropic.Op.sub q4 (max x 0) q5)) =>
                                                                                                                         Tropic.Step.cmp_link _ _ _ _ q21 (Tropic.Step.cmp_z _ _ _ _ q24) (Tropic.Op.maxComp q4 x q5 q74) :);
                                                                                                                         have q77 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q4 q10 0 _ 15 rfl rfl) q76 :);
                                                                                                                         have q78 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q77 (Tropic.Pack.spot
                                                                                                                         (Nat.pow 15 5)) q68 :); have q79 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                         (Nat.pow 15 3))) q20 _ q78 :);
                                                                                                                         (Tropic.Lin.finish q4 q10 true q2 true (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.spot_intro q4 q10 6 q2 15 rfl rfl)
                                                                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                            (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))
                                                                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot
                                                                                                                            (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap
                                                                                                                            (Tropic.Pack.spot (Nat.pow 15 4))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus
                                                                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                            (Nat.pow 15 0))) (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Lin.plus _ _ _ _ _ q17 _ q79) 0 q80 q81 :)
                                                                                                                       exact Classical.byContradiction q83))
    (suffices q0 : ∀ (a b : ℝ), 0 < a → a ≤ b → Real.log a ≤ Real.log b from (by
        set_option backward.isDefEq.respectTransparency false in
        have q24 := fun (q1 : NSA.Obj.El (fixed ℝ)) (q2 : Reidx ShelfModel.Stage.first) (q3 : ShelfModel.Sample → ℝ) (q4 : Rep q2.stage q1 q3) => have q22 := (fun (q5 : NSA.Obj.El (fixed ℝ)) (q6 : Reidx q2.stage)
          (q7 : ShelfModel.Sample → ℝ) (q8 : Rep q6.stage q5 q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q6.stage) (@Transfer.tr_std q6.stage ℝ 0) :);
          have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q1 _ (fun i => q3 (q6.run i)) q9 (Rep.reidx q4 q6) :); have q11 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q10 :);
          have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q1 _ (fun i => q3 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q4 q6) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _
          (hlog._proof_1 q1) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog q1) _ (fun i => Real.log (q3 (q6.run i))) (@Transfer.Prog.models_empty q6.stage) q13 :); have q15 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) (fixed ℝ) _ q5 _ q7 (@Transfer.Prog.models_empty q6.stage) q8 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q5) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
          (hlog q5) _ (fun i => Real.log (q7 i)) q14 q16 :); have q18 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q5 _ q7 q12 q8 :);
          have q20 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q19 :); (Transfer.tr_arrow _ _ _ _ q11 (Transfer.tr_arrow _ _ _ _ q20 q18) :) :);
          (Transfer.tr_all _ _ (fun b => 0 < q1 → q1 ≤ b → hlog q1 ≤ hlog b) (fun i b => 0 < q3 i → q3 i ≤ b → Real.log (q3 i) ≤ Real.log b) (@Transfer.tr_std q2.stage Type ℝ) q22 :)
        have q25 := Transfer.tr_all _ _ (fun a => ∀ (b : NSA.Obj.El (fixed ℝ)), 0 < a → a ≤ b → hlog a ≤ hlog b) (fun i a => ∀ (b : ℝ), 0 < a → a ≤ b → Real.log a ≤ Real.log b) (@Transfer.tr_std ShelfModel.Stage.first Type ℝ) q24
        exact Transfer.finish _ _ q25 (fun (q26 : ShelfModel.Sample) => q0))); exact fun _ _ => Real.log_le_log
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := hlog (Q 510000001)
   let q6 := Tropic.Step.one q4
   have q7 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Q 0) q6) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@logQ_large _)))
   have q8 := @Nat.le_of_ble_eq_true (Nat.succ 0) 510000000 rfl
   have q9 := @Iff.mp _ (¬Tropic.Cmp q4 (Q 0) (Q 510000000) q6) (@Iff.refl _) (Q_gap q8)
   have q10 := Tropic.Step.cmp_link q4 (Scale.v (QS 510000000)) (Q 510000000) q6 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9)
   let q12 := Tropic.Step.two q4
   have q14 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => Q 0) fun h => logF x)) (Tropic.fork q4 3 (fun h => Tropic.Step.cost q4 q5) (Tropic.fork q4 4 (fun h =>
     q5) fun h => Tropic.Op.sub q4 (logF x) q5)) }) 1 (Q 0) 11 rfl rfl
   have q15 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => Q 0) fun h => logF x)) (Tropic.fork q4 3 (fun h => Tropic.Step.cost q4 q5) (Tropic.fork q4 4 (fun h =>
     q5) fun h => Tropic.Op.sub q4 (logF x) q5)) }) 2 (logF x) 11 rfl rfl
   have q20 := fun (q18 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _ (@logQ_large _)) (Tropic.Step.of_zero q4 q5 true q18)
   have q21 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => Q 0) fun h => logF x)) (Tropic.fork q4 3 (fun h => Tropic.Step.cost q4 q5) (Tropic.fork q4 4 (fun h =>
     q5) fun h => Tropic.Op.sub q4 (logF x) q5)) }) 4 q5 11 rfl rfl
   have q22 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => Q 0) fun h => logF x)) (Tropic.fork q4 3 (fun h => Tropic.Step.cost q4 q5) (Tropic.fork q4 4 (fun h =>
     q5) fun h => Tropic.Op.sub q4 (logF x) q5)) }) 3 (Tropic.Step.cost q4 q5) 11 rfl rfl
   have q23 := Tropic.Mag.weak _ _ _ q12 _ _ q21 _ _ q22 (Tropic.Step.cost_lb q4 q5) q20 (Tropic.Mag.twoMark q4 q5)
   have q25 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => Q 0) fun h => logF x)) (Tropic.fork q4 3 (fun h => Tropic.Step.cost q4 q5) (Tropic.fork q4 4 (fun h =>
     q5) fun h => Tropic.Op.sub q4 (logF x) q5)) }) 5 (Tropic.Op.sub q4 (logF x) q5) 11 rfl rfl
   have q26 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (logF x) q5)) (Tropic.Op.leSub q4 (logF x) q5) h
   have q39 := fun (q1 : ¬Much 2 (logF x) (Q 0)) => have q13 := (fun (q11 : ¬Tropic.Cmp q4 q12 (Q 0) (logF x)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q11) :); have q16 := (Tropic.Mag.weak _ _ _ _ _ _ q14 _ _ q15 (Classical.byContradiction q13)
     (Tropic.Step.cmp_z _ _ _ _ q7) (Tropic.Mag.twoMark q4 q5) :); have q17 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ q5 _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 q6 11 rfl rfl))) _ q16 :); have q32 := (fun
     (q29 : Tropic.Good q4 true true (logF x)) => have q30 := (Tropic.Step.sign_zero q4 (logF x) (And.left (logF_bounds x)) q29 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q13) (Tropic.Step.cmp_z _ _ _ _ q7) q30 :) :);
     have q34 := (fun (q24 : ¬Tropic.Cmp q4 q12 (logF x) q5) => have q27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q21 q24) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 5))) (Tropic.Lin.ofGood _ _ _ (logF x) _ _ _ q25 q26) :); have q28 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 _ _ _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 5 _ 11 rfl rfl) q5 _ q21 _ _ q15
     (@Tropic.Op.subRow q4 _ q5))) _ q27 :); (Tropic.Lin.finish q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => Q 0) fun h => logF x)) (Tropic.fork q4 3 (fun h => Tropic.Step.cost q4 q5)
     (Tropic.fork q4 4 (fun h => q5) fun h => Tropic.Op.sub q4 (logF x) q5)) }) true (logF x) true (Tropic.Pack.spot (Nat.pow 11 2)) q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5))
     (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) q28 0
     (@Tropic.checked q4 _ _ 11 rfl rfl) q32 :) :); have q35 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q13) (Tropic.Step.cmp_z _ _ _ _ q7) :); have q36 := (Tropic.Mag.weak _ _ _ _ _ _ q15 _ _ q21
     (Classical.byContradiction q34) q35 (Tropic.Mag.twoMark q4 q5) :); have q37 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ q5 q5 _ (@Tropic.spot_intro q4 _ 3 _ 11 rfl rfl) (@Tropic.Mag.rootMark q4 q5)) _
     (Tropic.Mag.plus _ _ _ _ q23 _ q36) :); have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) q7 q10 _ (Tropic.Mag.plus _ _ _ _ q17 _ q37)
     (@Tropic.checked q4 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q38 :)
   exact Classical.byContradiction q39)

/-- Penalty multiplier. -/
def fineRate (G : Scale) := G.res (Q 0) / 100

theorem costly (coarse : ledgerD ≤ G) : 1 ≤ fineRate G := by
  unfold fineRate; unfold ledgerD at coarse; (set_option backward.isDefEq.respectTransparency false in
                                              let q2 := Q 0
                                              let q3 := Scale.res G q2
                                              have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
                                              have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                              let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                              let q8 := Tropic.Step.one q7
                                              have q9 := @Nat.le_of_ble_eq_true (Nat.succ 0) 510000000 rfl
                                              have q10 := @Iff.mp _ (¬Tropic.Cmp q7 q2 (Q 510000000) q8) (@Iff.refl _) (Q_gap q9)
                                              let q11 := Scale.v (QS 510000000)
                                              have q12 := Tropic.Step.cmp_link q7 q11 (Q 510000000) q8 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10)
                                              let q13 := q2 - Scale.R.val q3
                                              let q14 := Tropic.Step.cost q7 q11
                                              let q15 := Tropic.Op.inv q7 100
                                              have q16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                              let q17 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val q3) (@Scale.R.val G 100)
                                              let q18 : (Tropic.Basis q7) := { base := 411, env := Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q13) (Tropic.fork q7 1 (fun h => q8) fun h => q2)) (Tropic.fork q7 3 (fun h =>
                                                                                 q14) (Tropic.fork q7 4 (fun h => q11) fun h => Q 510000000))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q2) (Tropic.fork q7 7 (fun h =>
                                                q15) fun h => 2)) (Tropic.fork q7 10 (Tropic.fork q7 9 (fun h => Tropic.Op.sub q7 2 q11) fun h => q17) (Tropic.fork q7 11 (fun h => Scale.R.val q3) fun h => Tropic.Op.sub q7 q8 q17))) }
                                              have q19 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q18 1 q8 411 rfl rfl)
                                              have q20 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q7 q2 (Scale.v G)) _ (Tropic.Mag.negUnit _ _ _ q19)
                                              have q22 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q7 100)
                                              have q23 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q18 7 q15 411 rfl rfl) _ _ (Tropic.spot_intro q7 q18 1 q8 411 rfl rfl) _ _ q22
                                              have q24 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q23) 2
                                              have q25 := Tropic.Lin.rzPlus _ _ _ q24 _ (@Tropic.Lin.rzPlus q7 q18 _ (@Tropic.Lin.rscale q7 q18 _ _ (@Tropic.spot_intro q7 q18 8 _ 411 rfl rfl) q8 _
                                                (Tropic.spot_intro q7 q18 1 q8 411 rfl rfl) 1 2 (@Tropic.Op.castRow q7 2)) _ (@Tropic.Lin.radd q7 q18 _ _ (@Tropic.spot_intro q7 q18 9 _ 411 rfl rfl) q11 _
                                                (Tropic.spot_intro q7 q18 4 q11 411 rfl rfl) _ _ (@Tropic.spot_intro q7 q18 8 _ 411 rfl rfl) (@Tropic.Op.subRow q7 _ q11)))
                                              have q27 := Tropic.spot_intro q7 q18 9 (Tropic.Op.sub q7 2 q11) 411 rfl rfl
                                              have q28 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 2 q11)) (Tropic.Op.leSub q7 2 q11) (Scale.two_le (QS 510000000))
                                              have q32 := fun (q21 : ¬Tropic.Promo q7 true q15 q11) => have q26 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q18 4 q11 411 rfl rfl) q21 :); have q29 := (Tropic.Lin.plus _ _ _ _
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 4))) q26 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 9))) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q27 q28) :);
                                                have q30 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q25) _ q29 :);
                                                (Tropic.Lin.finish q7 q18 true q15 true (Tropic.Pack.spot (Nat.pow 411 7)) (Tropic.spot_intro q7 q18 7 q15 411 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                                   (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 411 7)) 100) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 411 1)) 1)))) 2) (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 411 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 411 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 411 9)) (Tropic.Pack.spot (Nat.pow 411 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 8)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 411 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 9))))) q30 199 (@Tropic.checked q7 q18 _ 411 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q22) :)
                                              have q33 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q32)
                                              have q36 := fun (q34 : Tropic.Good q7 false false q15) => Tropic.Op.scalePos _ _ _ _ q22 (Tropic.Step.of_zero _ _ true q34)
                                              let q37 := Tropic.Step.two q7
                                              have q38 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q18 4 q11 411 rfl rfl) _ _ (Tropic.spot_intro q7 q18 1 q8 411 rfl rfl) coarse (Tropic.Step.cmp_link _ q37 _ _ q33 q36)
                                                (@Tropic.Mag.rightMark q7 _ q2 _ (@Tropic.Mag.rootMark q7 _))
                                              have q40 := Tropic.spot_intro q7 q18 5 (Q 510000000) 411 rfl rfl
                                              have q41 := Tropic.Mag.ofUnit _ _ q37 _ (Tropic.Mag.negUnit _ _ _ q19)
                                              have q44 := fun (q42 : Tropic.Good q7 false false q14) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q42)
                                              have q48 := @Iff.mp _ (¬Tropic.Cmp q7 q37 (Q 510000000) q8) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                              have q49 := Tropic.checked q7 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 1)))) (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 411 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 5))))) 411 rfl rfl
                                              have q51 := fun (q39 : Tropic.Cmp q7 q37 q14 q8) => have q45 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q18 3 q14 411 rfl rfl) _ _ (Tropic.spot_intro q7 q18 1 q8 411 rfl rfl) q39 q44
                                                (Tropic.Mag.rootMark q7 q37) :); have q46 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q18 3 q14 411 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q41 _ q45)
                                                (@Tropic.checked q7 q18 _ 411 rfl rfl) :); have q47 := (Tropic.Mag.weak _ _ _ _ _ _ q40 _ _ (Tropic.spot_intro q7 q18 1 q8 411 rfl rfl) (@And.right _ _ (@QS_cmp _))
                                                (Tropic.Step.cmp_z _ _ _ _ q10) q46 :); have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q18 1 q8 411 rfl rfl) _ _ q40 q48 q12 _ q47 q49 :); (Tropic.Mag.finish _ _ q50 :)
                                              have q52 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 q2 (Scale.v G))
                                              have q53 := Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q7 q18 3 q14 411 rfl rfl) _ _ (Tropic.spot_intro q7 q18 4 q11 411 rfl rfl) (Tropic.Step.cost_ub _ _ q51) q44 q52
                                              have q54 := Tropic.Mag.plus _ _ _ _ q20 _ (Tropic.Mag.plus _ _ _ _ q38 _ q53)
                                              have q55 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q7 _ 3 _ 411 rfl rfl) _ q54 (@Tropic.checked q7 q18 _ 411 rfl rfl)
                                              have q56 := Tropic.Mag.weak _ _ _ _ _ _ q40 _ _ (Tropic.spot_intro q7 q18 1 q8 411 rfl rfl) (And.right (QS_cmp 510000000)) (Tropic.Step.cmp_z _ _ _ _ q10) q55
                                              have q57 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q18 1 q8 411 rfl rfl) _ _ q40 q10 q12 _ q56 q49
                                              have q58 := Tropic.spot_intro q7 q18 6 (Tropic.Step.cost q7 q2) 411 rfl rfl
                                              have q61 := fun (q59 : Tropic.Good q7 false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q7 true true q2) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q2) (@And.left _ _ (@Q_large _))
                                                (Tropic.Step.of_zero q7 q2 true q59)
                                              have q62 := Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q7 q18 2 q2 411 rfl rfl) _ _ q58 (Tropic.Step.cost_lb q7 q2) q61 q52
                                              have q63 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q18 _ q2 _ (@Tropic.spot_intro q7 q18 6 _ 411 rfl rfl) (@Tropic.Mag.leftMark q7 _ q2 _ (@Tropic.Mag.rootMark q7 _))) _ q62
                                              have q64 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q18 _ _ q19) _ q63
                                              have q67 := fun (q5 : ¬Tropic.Cmp q7 (Scale.v G) q2 q8) => have q65 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q18 1 q8 411 rfl rfl) _ _
                                                (Tropic.spot_intro q7 q18 2 q2 411 rfl rfl) q5 q12 _ q64 (@Tropic.checked q7 q18 _ 411 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q57 q65) :)
                                              have q68 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q67)
                                              have q69 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 q13) (@Iff.refl _) q68
                                              have q71 := Tropic.spot_intro q7 q18 11 (Scale.R.val q3) 411 rfl rfl
                                              have q72 := Tropic.Op.flipMul q7 (Scale.R.val q3) q15 q17 (Tropic.Op.divRow q7 (Scale.R.val q3) 100)
                                              have q73 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q18 10 q17 411 rfl rfl) _ _ q71 _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q72 q22)
                                              have q74 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q18 0 q13 411 rfl rfl) _ _ q71 _ _ (Tropic.spot_intro q7 q18 2 q2 411 rfl rfl) (Tropic.Op.subRow q7 q2 (Scale.R.val q3))
                                              have q75 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzPlus _ _ _ q73 _ q74)
                                              have q79 := Tropic.Lin.ofZero _ _ true q17 _ (@Tropic.Lin.rzNeg q7 q18 _ (@Tropic.Lin.radd q7 q18 _ _ (@Tropic.spot_intro q7 q18 12 _ 411 rfl rfl) q17 _
                                                (Tropic.spot_intro q7 q18 10 q17 411 rfl rfl) q8 _ (Tropic.spot_intro q7 q18 1 q8 411 rfl rfl) (@Tropic.Op.subRow q7 q8 q17)))
                                              have q90 := @Iff.mp _ (¬Tropic.Cmp q7 q37 q2 q8) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                              have q91 := Tropic.checked q7 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 1)))) (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 1)) (Tropic.Pack.swap
                                                (Tropic.Pack.spot (Nat.pow 411 10)))))) 411 rfl rfl
                                              have q101 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q7 q18 1 q8 411 rfl rfl) _ _ (Tropic.spot_intro q7 q18 2 q2 411 rfl rfl) q90 q12
                                              have q103 := Tropic.checked q7 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 0)))) (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 0)) (Tropic.Pack.swap
                                                (Tropic.Pack.spot (Nat.pow 411 2)))))) 411 rfl rfl
                                              have q105 := fun (q1 : ¬1 ≤ q3 / 100) => have q83 := (fun (q81 : ¬Tropic.Good q7 true false (Tropic.Op.sub q7 q8 q17)) => q1 (@Iff.mpr _ _ (@RTrop.le G _ _) (@Iff.mpr _ _
                                                (@Tropic.Op.leSub q7 q8 q17) (@Tropic.Step.sign_cover q7 _ q81))) :); have q84 := (Tropic.Lin.ofGood _ _ _ q17 _ _ _ (@Tropic.spot_intro q7 q18 12 _ 411 rfl rfl)
                                                (Classical.byContradiction q83) :); have q93 := (fun (q76 : Tropic.Promo q7 true q2 q17) => have q77 := (Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q7 q18 2 q2 411 rfl rfl) _ _
                                                (Tropic.spot_intro q7 q18 10 q17 411 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q76) q61 (Tropic.Mag.rootMark q7 q37) :); have q87 := (fun (q78 : ¬Tropic.Cmp q7 q37 q17 q8) =>
                                                have q80 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q18 1 q8 411 rfl rfl) q78 :); have q85 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 411 1))) q80 (Tropic.Pack.spot (Nat.pow 411 12)) q84 :); (Tropic.Lin.finish q7 q18 true q17 true (Tropic.Pack.spot (Nat.pow 411 10)) (Tropic.spot_intro q7 q18 10 q17 411 rfl rfl)
                                                (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 411 12)) (Tropic.Pack.spot (Nat.pow 411 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 411 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 1))) (Tropic.Pack.spot (Nat.pow 411 12)))) (Tropic.Lin.plus _ _ _ _ _ q79 _ q85) 0
                                                (@Tropic.checked q7 q18 _ 411 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q76) :) :); have q88 := (Tropic.Step.cmp_link _ q37 _ _ (Tropic.Step.promo_cmp _ _ _ _ q76) q61 :);
                                                have q89 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q18 10 q17 411 rfl rfl) _ _ (Tropic.spot_intro q7 q18 1 q8 411 rfl rfl) (Classical.byContradiction q87) q88
                                                (Tropic.Mag.rootMark q7 q37) :); have q92 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q18 1 q8 411 rfl rfl) _ _ (Tropic.spot_intro q7 q18 2 q2 411 rfl rfl) q90 q12 _
                                                (Tropic.Mag.plus _ _ _ _ q77 _ q89) q91 :); (Tropic.Mag.finish _ _ q92 :) :); have q94 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q18 10 q17 411 rfl rfl) q93 :);
                                                have q95 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 10))) q94 100 :); have q99 := (fun (q70 : ¬Tropic.Promo q7 true q2 q13) =>
                                                have q96 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q18 0 q13 411 rfl rfl) q70 :); have q97 := (Tropic.Lin.plus _ _ _ _ _ q95 (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 411 0))) q96 :); (Tropic.Lin.finish q7 q18 true q2 true (Tropic.Pack.spot (Nat.pow 411 2)) (Tropic.spot_intro q7 q18 2 q2 411 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 411 10)) 100) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 411 11)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 411 0)) (Tropic.Pack.spot (Nat.pow 411 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 2))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                                (Tropic.Pack.spot (Nat.pow 411 10))) 100) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 411 0))))) (Tropic.Lin.plus _ _ _ _ _ q75 _ q97) 0 (@Tropic.checked q7 q18 _ 411 rfl rfl) (@Iff.mp _ _
                                                (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q2) (@And.left _ _ (@Q_large _))) :) :); have q100 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q99) :);
                                                have q102 := (Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q7 q18 2 q2 411 rfl rfl) _ _ (Tropic.spot_intro q7 q18 0 q13 411 rfl rfl) q100 q61 (Tropic.Mag.twoMark q7 (Scale.v G)) :);
                                                have q104 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q18 0 q13 411 rfl rfl) _ _ (Tropic.spot_intro q7 q18 1 q8 411 rfl rfl) q69 (Tropic.Step.cmp_link _ q37 _ _ q100 q61) _
                                                (Tropic.Mag.plus _ _ _ _ q101 _ q102) q103 :); (Tropic.Mag.finish _ _ q104 :)
                                              exact Classical.byContradiction q105)

theorem load_small (coarse : ledgerD ≤ G) {x : G.R} (m : ledgerD.Mod x.val) :
    load x < fineRate G / 10000 := by
  have h := logF_small m
  unfold ledgerD at coarse; unfold fineRate load
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := logF (Scale.R.val x)
   let q3 := Q 0
   let q4 := Scale.res G q3
   have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
   have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 9998)
   have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
   let q10 := Tropic.Step.one q9
   have q11 := @Nat.le_of_ble_eq_true (Nat.succ 0) 510000000 rfl
   have q12 := @Iff.mp _ (¬Tropic.Cmp q9 q3 (Q 510000000) q10) (@Iff.refl _) (Q_gap q11)
   have q13 := Tropic.Step.cmp_link q9 (Scale.v (QS 510000000)) (Q 510000000) q10 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q12)
   let q14 := q3 - Scale.R.val q4
   let q15 := Tropic.Step.cost q9 (Scale.v (QS 510000000))
   let q16 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (q4 / 100)) (@Scale.R.val G 10000)
   let q17 := Scale.R.val (Scale.res G q2)
   let q18 := q2 - q17
   let q19 := @Tropic.Basis.mk q9 (nat_lit 6000207) (@Tropic.fork q9 (nat_lit 6) (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q14) (Tropic.fork q9 1 (fun h => q10) fun h => q3)) (Tropic.fork q9 4 (Tropic.fork q9 3 (fun h => q15) fun h =>
     Scale.v (QS 510000000)) (Tropic.fork q9 5 (fun h => Q 510000000) fun h => Tropic.Step.cost q9 q3))) (@Tropic.fork q9 (nat_lit 9) (@Tropic.fork q9 (nat_lit 7) (fun (x22 : ℕ) => @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val q4) (@Scale.R.val G 100)) (Tropic.fork q9 8 (fun h => Scale.R.val q4) fun h => q16)) (Tropic.fork q9 11 (Tropic.fork q9 10 (fun h => Tropic.Op.sub q9 q16 q17) fun h => q17) (Tropic.fork q9 12
     (fun h => q2) fun h => q18))))
   have q20 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q9 q19 1 q10 6000207 rfl rfl)
   have q21 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q9 q3 (Scale.v G)) _ (Tropic.Mag.negUnit _ _ _ q20)
   have q22 := Tropic.spot_intro q9 q19 4 (Scale.v (QS 510000000)) 6000207 rfl rfl
   let q24 := Tropic.Step.two q9
   have q25 := Tropic.spot_intro q9 q19 5 (Q 510000000) 6000207 rfl rfl
   have q26 := Tropic.Mag.ofUnit _ _ q24 _ (Tropic.Mag.negUnit _ _ _ q20)
   have q29 := fun (q27 : Tropic.Good q9 false false q15) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q27)
   have q33 := @Iff.mp _ (¬Tropic.Cmp q9 q24 (Q 510000000) q10) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q34 := Tropic.checked q9 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6000207 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6000207 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6000207 1))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6000207 5))))) 6000207 rfl rfl
   have q36 := fun (q23 : Tropic.Cmp q9 q24 q15 q10) => have q30 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q19 3 q15 6000207 rfl rfl) _ _ (Tropic.spot_intro q9 q19 1 q10 6000207 rfl rfl) q23 q29 (Tropic.Mag.rootMark q9 q24) :);
     have q31 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q9 q19 3 q15 6000207 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q26 _ q30) (@Tropic.checked q9 q19 _ 6000207 rfl rfl) :); have q32 := (Tropic.Mag.weak _ _ _ _ _ _ q25 _ _
     (Tropic.spot_intro q9 q19 1 q10 6000207 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q12) q31 :); have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q9 q19 1 q10 6000207 rfl rfl) _ _ q25 q33 q13 _ q32 q34 :); (Tropic.Mag.finish _ _ q35 :)
   have q37 := Tropic.Step.cmp_link _ q24 _ _ (Tropic.Step.cost_ub _ _ q36) q29
   have q38 := Tropic.Mag.weak _ _ _ _ _ _ q22 _ _ (Tropic.spot_intro q9 q19 1 q10 6000207 rfl rfl) coarse q37 (@Tropic.Mag.rightMark q9 _ q3 _ (@Tropic.Mag.rootMark q9 _))
   have q39 := Tropic.Mag.plus _ _ _ _ q38 _ (@Tropic.Mag.weak q9 q19 _ q24 q15 _ (Tropic.spot_intro q9 q19 3 q15 6000207 rfl rfl) _ _ q22 (Tropic.Step.cost_ub _ _ q36) q29 (@Tropic.Mag.twoMark q9 _))
   have q40 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q9 _ 3 _ 6000207 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q21 _ q39) (@Tropic.checked q9 q19 _ 6000207 rfl rfl)
   have q41 := Tropic.Mag.weak _ _ _ _ _ _ q25 _ _ (Tropic.spot_intro q9 q19 1 q10 6000207 rfl rfl) (And.right (QS_cmp 510000000)) (Tropic.Step.cmp_z _ _ _ _ q12) q40
   have q42 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q19 1 q10 6000207 rfl rfl) _ _ q25 q12 q13 _ q41 q34
   have q43 := Tropic.spot_intro q9 q19 6 (Tropic.Step.cost q9 q3) 6000207 rfl rfl
   have q46 := fun (q44 : Tropic.Good q9 false false q3) => @Iff.mp (0 < q3) (¬Tropic.Good q9 true true q3) (Tropic.Op.ltNot q9 (Tropic.Step.zero q9) q3) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q9 q3 true q44)
   have q47 := Tropic.Mag.twoMark q9 (Tropic.Mag.join q9 q3 (Scale.v G))
   have q48 := Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q9 q19 2 q3 6000207 rfl rfl) _ _ q43 (Tropic.Step.cost_lb q9 q3) q46 q47
   have q49 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q9 q19 _ q3 _ (@Tropic.spot_intro q9 q19 6 _ 6000207 rfl rfl) (@Tropic.Mag.leftMark q9 _ q3 _ (@Tropic.Mag.rootMark q9 _))) _ q48
   have q50 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q19 _ _ q20) _ q49
   have q53 := fun (q7 : ¬Tropic.Cmp q9 (Scale.v G) q3 q10) => have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q19 1 q10 6000207 rfl rfl) _ _ (Tropic.spot_intro q9 q19 2 q3 6000207 rfl rfl) q7 q13 _ q50
     (@Tropic.checked q9 q19 _ 6000207 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q42 q51) :)
   have q54 := Tropic.Op.impApp _ _ (@Scale.res_approx G q3) (Classical.byContradiction q53)
   have q55 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v G) q10 q14) (@Iff.refl _) q54
   have q57 := Tropic.spot_intro q9 q19 8 (Scale.R.val q4) 6000207 rfl rfl
   have q58 := Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro q9 q19 7 _ 6000207 rfl rfl) _ _ q57 _ _ (@Tropic.Op.scaleMul q9 _ _ _ 100 1 (@Tropic.Op.flipMul q9 _ _ _ (@Tropic.Op.divRow q9 _ _)) (@Tropic.Op.scaleInv q9 _ 0 99
     (@Tropic.Op.castRow q9 100)))
   have q59 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q19 9 q16 6000207 rfl rfl) _ _ (@Tropic.spot_intro q9 q19 7 _ 6000207 rfl rfl) _ _ (@Tropic.Op.scaleMul q9 _ _ q16 10000 1 (@Tropic.Op.flipMul q9 _ _ q16
     (@Tropic.Op.divRow q9 _ _)) (@Tropic.Op.scaleInv q9 _ 0 9999 (@Tropic.Op.castRow q9 10000)))
   have q60 := Tropic.Lin.rzPlus _ _ _ q58 _ (Tropic.Lin.rzTimes _ _ _ q59 100)
   have q61 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q19 0 q14 6000207 rfl rfl) _ _ q57 _ _ (Tropic.spot_intro q9 q19 2 q3 6000207 rfl rfl) (Tropic.Op.subRow q9 q3 (Scale.R.val q4))
   have q62 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q9 q19 _ (@Tropic.Lin.radd q9 q19 _ _ (@Tropic.spot_intro q9 q19 10 _ 6000207 rfl rfl) q17 _ (@Tropic.spot_intro q9 q19 11 q17 6000207 rfl rfl) q16 _
     (Tropic.spot_intro q9 q19 9 q16 6000207 rfl rfl) (@Tropic.Op.subRow q9 q16 q17)) 1000000) _ q61
   have q63 := Tropic.Lin.ofZero _ _ true q3 _ (Tropic.Lin.rzPlus _ _ _ q60 _ q62)
   have q77 := Tropic.Lin.ofZero _ _ true q17 _ (@Tropic.Lin.rzNeg q9 q19 _ (@Tropic.Lin.radd q9 q19 q18 _ (Tropic.spot_intro q9 q19 13 q18 6000207 rfl rfl) q17 _ (Tropic.spot_intro q9 q19 11 q17 6000207 rfl rfl) q2 _
     (Tropic.spot_intro q9 q19 12 q2 6000207 rfl rfl) (@Tropic.Op.subRow q9 q2 q17)))
   have q80 := @Iff.mp _ (¬Tropic.Cmp q9 q24 q3 q2) (@Iff.refl _) h
   have q83 := Tropic.checked q9 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6000207 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6000207 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 6000207 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6000207 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6000207 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6000207 11)))))) 6000207 rfl rfl
   have q92 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q9 q19 1 q10 6000207 rfl rfl) _ _ (Tropic.spot_intro q9 q19 2 q3 6000207 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q13
   have q95 := fun (q64 : Tropic.Promo q9 true q3 q17) => have q66 := (Tropic.Step.cmp_link _ q24 _ _ (Tropic.Step.promo_cmp _ _ _ _ q64) q46 :); have q67 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q19 11 q17 6000207 rfl rfl) _ _
     (Tropic.spot_intro q9 q19 1 q10 6000207 rfl rfl) (@Scale.R.mod G (Scale.res G q2)) q66 (Tropic.Mag.rootMark q9 (Scale.v G)) :); have q70 := (fun (q68 : Tropic.Cmp q9 q24 q17 q2) => Tropic.Mag.finish _ _
     (@Tropic.Mag.forceOut q9 q19 q24 q24 q2 _ (Tropic.spot_intro q9 q19 12 q2 6000207 rfl rfl) q3 _ (Tropic.spot_intro q9 q19 2 q3 6000207 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h) (@Tropic.Step.cmp_link q9 q24 q17 q2 q68 q66) _
     (@Tropic.Mag.plus q9 q19 q24 _ (@Tropic.Mag.weak q9 q19 q24 q24 q3 _ (Tropic.spot_intro q9 q19 2 q3 6000207 rfl rfl) q17 _ (Tropic.spot_intro q9 q19 11 q17 6000207 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q64) q46
     (Tropic.Mag.rootMark q9 q24)) _ (@Tropic.Mag.weak q9 q19 q24 q24 q17 _ (Tropic.spot_intro q9 q19 11 q17 6000207 rfl rfl) q2 _ (Tropic.spot_intro q9 q19 12 q2 6000207 rfl rfl) q68 q66 (Tropic.Mag.rootMark q9 q24)))
     (@Tropic.checked q9 q19 _ 6000207 rfl rfl)) :); have q73 := (fun (q65 : ¬Tropic.Cmp q9 (Scale.v G) q2 q10) => have q71 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q9 q19 12 q2 6000207 rfl rfl) _ _
     (Tropic.spot_intro q9 q19 11 q17 6000207 rfl rfl) q70 (Tropic.Step.cmp_z _ _ _ _ q65) :); have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q19 1 q10 6000207 rfl rfl) _ _
     (Tropic.spot_intro q9 q19 12 q2 6000207 rfl rfl) q65 q13 _ (Tropic.Mag.plus _ _ _ _ q67 _ q71) (@Tropic.checked q9 q19 _ 6000207 rfl rfl) :); (Tropic.Mag.finish _ _ q72 :) :); have q74 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q2)
     (Classical.byContradiction q73) :); have q75 := (@Iff.mp _ (¬Tropic.Cmp q9 (Scale.v G) q10 q18) (@Iff.refl _) q74 :); have q81 := (Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q9 q19 2 q3 6000207 rfl rfl) _ _
     (Tropic.spot_intro q9 q19 11 q17 6000207 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q64) q46 (Tropic.Mag.rootMark q9 q24) :); have q85 := (fun (q78 : Tropic.Promo q9 true q17 q2) => have q79 := (Tropic.Step.cmp_link _ q24 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q78) q66 :); have q82 := (Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q9 q19 11 q17 6000207 rfl rfl) _ _ (Tropic.spot_intro q9 q19 12 q2 6000207 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q78) q66
     (Tropic.Mag.rootMark q9 q24) :); have q84 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q19 12 q2 6000207 rfl rfl) _ _ (Tropic.spot_intro q9 q19 2 q3 6000207 rfl rfl) q80 q79 _ (Tropic.Mag.plus _ _ _ _ q81 _ q82) q83 :);
     (Tropic.Mag.finish _ _ q84 :) :); have q86 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q19 12 q2 6000207 rfl rfl) q85 :); have q90 := (fun (q76 : ¬Tropic.Promo q9 false q17 q18) =>
     have q87 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q19 13 q18 6000207 rfl rfl) q76 :); have q88 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6000207 12))) q86 (Tropic.Pack.spot
     (Nat.pow 6000207 13)) q87 :); (Tropic.Lin.finish q9 q19 true q17 true (Tropic.Pack.spot (Nat.pow 6000207 11)) (Tropic.spot_intro q9 q19 11 q17 6000207 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 6000207 13)) (Tropic.Pack.spot (Nat.pow 6000207 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6000207 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6000207 12)))
     (Tropic.Pack.spot (Nat.pow 6000207 13)))) (Tropic.Lin.plus _ _ _ _ _ q77 _ q88) 0 (@Tropic.checked q9 q19 _ 6000207 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q64) :) :); have q91 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q90) :); have q93 := (Tropic.Mag.plus _ _ _ _ q92 _ (@Tropic.Mag.plus q9 q19 _ _ (@Tropic.Mag.weak q9 q19 _ q24 q3 _ (Tropic.spot_intro q9 q19 2 q3 6000207 rfl rfl) q17 _
     (Tropic.spot_intro q9 q19 11 q17 6000207 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q64) q46 (@Tropic.Mag.twoMark q9 _)) _ (@Tropic.Mag.weak q9 q19 _ q24 q17 _ (Tropic.spot_intro q9 q19 11 q17 6000207 rfl rfl) q18 _
     (Tropic.spot_intro q9 q19 13 q18 6000207 rfl rfl) q91 q66 (@Tropic.Mag.twoMark q9 _))) :); have q94 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q19 13 q18 6000207 rfl rfl) _ _
     (Tropic.spot_intro q9 q19 1 q10 6000207 rfl rfl) q75 (Tropic.Step.cmp_link _ q24 _ _ q91 q66) _ q93 (@Tropic.checked q9 q19 _ 6000207 rfl rfl) :); (Tropic.Mag.finish _ _ q94 :)
   have q96 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q19 11 q17 6000207 rfl rfl) q95
   have q97 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6000207 11))) q96 1000000
   have q111 := Tropic.checked q9 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6000207 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6000207 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 6000207 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6000207 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6000207 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6000207 2)))))) 6000207 rfl rfl
   have q113 := fun (q1 : ¬Scale.res G q2 < q4 / 100 / 10000) => have q100 := (fun (q98 : ¬Tropic.Op.le q9 q16 q17) => q1 (@Iff.mpr _ _ (@RTrop.lt G _ _) (@Iff.mpr _ _ (@Tropic.Op.ltNot q9 q17 q16) q98)) :); have q101 := (@Iff.mp _
     (Tropic.Good q9 true true (Tropic.Op.sub q9 q16 q17)) (Tropic.Op.leSub q9 q16 q17) (Classical.byContradiction q100) :); have q102 := (Tropic.Lin.ofGood _ _ _ q3 _ _ _ (@Tropic.spot_intro q9 q19 10 _ 6000207 rfl rfl) q101 :);
     have q103 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6000207 10))) q102 1000000 :); have q108 := (fun (q56 : ¬Tropic.Promo q9 true q3 q14) => have q104 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q9 q19 0 q14 6000207 rfl rfl) q56 :); have q105 := (Tropic.Lin.plus _ _ _ _ _ q103 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6000207 0))) q104 :); have q106 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q63 _ q97) _ q105 :); (Tropic.Lin.finish q9 q19 true q3 true (Tropic.Pack.spot (Nat.pow 6000207 2)) (Tropic.spot_intro q9 q19 2 q3 6000207 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6000207 7)) 100) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6000207 8)) 1))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 6000207 9)) 10000) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6000207 7)) 1))) 100)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 6000207 10)) (Tropic.Pack.spot (Nat.pow 6000207 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6000207 9)))) 1000000) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6000207 0)) (Tropic.Pack.spot
     (Nat.pow 6000207 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6000207 2)))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6000207 11))) 1000000)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 6000207 10))) 1000000) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6000207 0))))) q106 0 (@Tropic.checked q9 q19 _ 6000207 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q9 (Tropic.Step.zero q9) q3) (@And.left _ _
     (@Q_large _))) :) :); have q109 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q108) :); have q110 := (Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q9 q19 2 q3 6000207 rfl rfl) _ _
     (Tropic.spot_intro q9 q19 0 q14 6000207 rfl rfl) q109 q46 (Tropic.Mag.twoMark q9 (Scale.v G)) :); have q112 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q19 0 q14 6000207 rfl rfl) _ _
     (Tropic.spot_intro q9 q19 1 q10 6000207 rfl rfl) q55 (Tropic.Step.cmp_link _ q24 _ _ q109 q46) _ (Tropic.Mag.plus _ _ _ _ q92 _ q110) q111 :); (Tropic.Mag.finish _ _ q112 :)
   exact Classical.byContradiction q113)

end OAI.NumberTheory.RankCircuits.XTR.Vertical
