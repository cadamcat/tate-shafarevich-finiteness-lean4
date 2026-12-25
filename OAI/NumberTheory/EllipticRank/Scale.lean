-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.ScaleSeq
import all OAI.NumberTheory.RankCircuits.ScaleSeq

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.ScaleSeq
open NSA Growth

/-- `Slack i ≈ d^(idx^(-i))`. -/
def Slackbits (i : ℕ) : ℕˢ := Qbits 510000000 / idx ^ i

@[expose] def SlackN (i : ℕ) : ℕˢ := 2 ^ Slackbits i
@[expose] def Slack (i : ℕ) : ℝˢ := SlackN i

theorem Slackbits_formula (i : ℕ) : Slackbits i = Qbits 510000000 / idx ^ i := by rfl

theorem idx_growth :
    0 < (idx : ℝˢ) ∧ 1 ≺ (idx : ℝˢ) ∧ 1 ≺ₐ[(idx : ℝˢ)] hlog (Q 0) := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (Hy ℝ) := hnatCast idx
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q4 := hlog (Q 0)
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   let q11 := Tropic.Step.zero q7
   have q13 := fun (q10 : Tropic.Good q7 false false q4) => @Iff.mp (0 < q4) (¬Tropic.Good q7 true true q4) (Tropic.Op.ltNot q7 q11 q4) (@And.left _ _ (@logQ_large _)) (Tropic.Step.of_zero q7 q4 true q10)
   let q16 : (Hy ℝ) := hnatCast (Qbits 0)
   let q17 := 2 * q4
   have q18 := Tropic.Op.scaleMul q7 2 q4 q17 1 2 rfl (Tropic.Op.castRow q7 2)
   let q19 := Tropic.Op.sub q7 q16 q17
   let q20 : (Tropic.Basis q7) := { base := 11, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) fun h => q16) (Tropic.fork q7 2 (fun h => q4) (Tropic.fork q7 3 (fun h => q17) fun h => q19)) }
   have q21 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q20 3 q17 11 rfl rfl) _ _ (Tropic.spot_intro q7 q20 2 q4 11 rfl rfl) _ _ q18
   have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q20 4 q19 11 rfl rfl) _ _ (Tropic.spot_intro q7 q20 3 q17 11 rfl rfl) _ _ (Tropic.spot_intro q7 q20 1 q16 11 rfl rfl) (Tropic.Op.subRow q7 q16 q17)
   have q23 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q21) _ q22
   have q26 := @Iff.mp _ (Tropic.Good q7 true true q19) (Tropic.Op.leSub q7 q16 q17) (@And.right _ _ (@Qbits_cmp _))
   have q27 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q7 q20 4 q19 11 rfl rfl) q26
   have q31 := fun (q15 : ¬Tropic.Cmp q7 (Tropic.Step.two q7) q16 q4) => have q24 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q20 2 q4 11 rfl rfl) q15 :); have q25 := (Tropic.Lin.times q7 q20 true q16 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 2))) q24 2 :); have q28 := (Tropic.Lin.plus q7 q20 true q16 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) 2) q25 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q27 :);
     have q29 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q23) _ q28 :);
     (Tropic.Lin.finish q7 q20 true q16 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q7 _ 1 q16 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
        (Nat.pow 11 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 2)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) q29 0 (@Tropic.checked q7 q20 _ 11 rfl rfl)
        (@Iff.mp _ _ (@Tropic.Op.ltNot q7 q11 q16) (@And.left _ _ (@bits_est _))) :)
   have q34 := fun (q32 : Tropic.Good q7 false false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q7 true true q16) (Tropic.Op.ltNot q7 q11 q16) (@And.left _ _ (@bits_est _)) (Tropic.Step.of_zero q7 q16 true q32)
   have q35 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q20 1 q16 11 rfl rfl) _ _ (Tropic.spot_intro q7 q20 2 q4 11 rfl rfl) (Classical.byContradiction q31) q34 (Tropic.Mag.twoMark q7 q2)
   have q36 := Tropic.spot_intro q7 q20 0 (Tropic.Step.one q7) 11 rfl rfl
   have q39 := fun (q1 : ¬(0 < q2 ∧ Much 2 1 q2 ∧ Much q2 1 q4)) => have q9 := (fun (q5 : ¬Tropic.Cmp q7 q2 q4 (Tropic.Step.one q7)) => have q8 := (@And.intro _ (Much q2 1 q4) (And.right idx_big) (@Iff.mpr _ _ (@Iff.refl _) q5) :); (q1
     (And.intro (And.left idx_big) q8) :) :); have q14 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q9) q13 :); have q37 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q20 2 q4 11 rfl rfl) _ _ q36
     (Classical.byContradiction q9) q13 (Tropic.Mag.rootMark q7 q2) :); have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
     (@And.right _ _ (@bits_est _))) q14 _ (Tropic.Mag.plus _ _ _ _ q37 _ q35) (@Tropic.checked q7 q20 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q38 :)
   exact Classical.byContradiction q39)

private theorem idxpow (i : ℕ) :
    1 ≤ (idx : ℝˢ)^i ∧ ((idx : ℝˢ)^i ≼ₐ[(idx : ℝˢ)] 1) := by
  refine ⟨one_le_pow₀ (by (set_option backward.isDefEq.respectTransparency false in
                           have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                           let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                           have q4 := Tropic.Op.subRow q3 (Tropic.Step.one q3) (hnatCast idx)
                           have q5 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (Tropic.Step.one q3) (hnatCast idx)) (Tropic.fork q3 1 (fun h => hnatCast idx) fun h => Tropic.Step.one q3) }) 0
                             (Tropic.Op.sub q3 (Tropic.Step.one q3) (hnatCast idx)) 7 rfl rfl
                           have q6 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (Tropic.Step.one q3) (hnatCast idx)) (Tropic.fork q3 1 (fun h => hnatCast idx) fun h => Tropic.Step.one q3) }) 1
                             (hnatCast idx) 7 rfl rfl
                           have q7 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (Tropic.Step.one q3) (hnatCast idx)) (Tropic.fork q3 1 (fun h => hnatCast idx) fun h => Tropic.Step.one q3) }) 2
                             (Tropic.Step.one q3) 7 rfl rfl
                           have q8 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 q4)
                           have q9 := Tropic.Lin.ofSmall _ _ true _ true _ _ q7 (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ idx_growth)))
                           have q17 := fun (q1 : @Not (@LE.le (Hy ℝ) _ 1 (hnatCast idx))) => have q12 := (fun (q10 : ¬Tropic.Good q3 true false (Tropic.Op.sub q3 (Tropic.Step.one q3) (hnatCast idx))) => q1 (@Iff.mpr _ _
                             (@Tropic.Op.leSub q3 _ _) (@Tropic.Step.sign_cover q3 _ q10)) :); have q13 := (Tropic.Lin.ofGood _ _ _ (hnatCast idx) _ _ _ q5 (Classical.byContradiction q12) :); have q14 := (Tropic.Lin.plus _ _ _ _
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q9 (Tropic.Pack.spot (Nat.pow 7 0)) q13 :); have q15 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true (hnatCast idx) _ q8) _ q14 :);
                             (Tropic.Lin.finish q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (Tropic.Step.one q3) (hnatCast idx)) (Tropic.fork q3 1 (fun h => hnatCast idx) fun h => Tropic.Step.one q3) }) true
                                (hnatCast idx) true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
                                (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.spot (Nat.pow 7 0)))) q15 0
                                (@Tropic.checked q3 _ _ 7 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q3 _ _) (@And.left _ _ idx_growth)) :)
                           exact Classical.byContradiction q17)), ?_⟩
  refine ⟨i,?_⟩
  rw [abs_pow, abs_one, mul_one,
    max_eq_right (by (set_option backward.isDefEq.respectTransparency false in
                      let q2 : (Hy ℝ) := hnatCast idx
                      let q3 := |q2|
                      have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                      let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                      let q6 := Tropic.Op.sub q5 2 q3
                      let q7 : (Tropic.Basis q5) := { base := 15, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => 2) (Tropic.fork q5 1 (fun h => Tropic.Step.one q5) fun h => Tropic.Op.sub q5 q3 q2)) (Tropic.fork q5 3 (fun h => q2)
                        (Tropic.fork q5 4 (fun h => q3) fun h => q6)) }
                      have q8 := Tropic.spot_intro q5 q7 2 (Tropic.Op.sub q5 q3 q2) 15 rfl rfl
                      have q9 := Tropic.Lin.radd _ _ _ _ q8 _ _ (Tropic.spot_intro q5 q7 3 q2 15 rfl rfl) _ _ (Tropic.spot_intro q5 q7 4 q3 15 rfl rfl) (Tropic.Op.subRow q5 q3 q2)
                      have q10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q7 5 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q7 4 q3 15 rfl rfl) _ _ (Tropic.spot_intro q5 q7 0 2 15 rfl rfl) (Tropic.Op.subRow q5 2 q3)
                      have q11 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q9) _ (Tropic.Lin.rzNeg _ _ _ q10)
                      have q12 := Tropic.spot_intro q5 q7 1 (Tropic.Step.one q5) 15 rfl rfl
                      have q13 := Tropic.Lin.rscale q5 q7 2 (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.spot_intro q5 q7 0 2 15 rfl rfl) (Tropic.Step.one q5) (Tropic.Pack.spot (Nat.pow 15 1)) q12 1 2 (Tropic.Op.castRow q5 2)
                      have q14 := Tropic.Lin.rzNeg q5 q7 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))) q13
                      have q15 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzPlus _ _ _ q14 _ q11)
                      have q16 := Tropic.Lin.ofSmall _ _ true _ true _ _ q12 (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ idx_growth)))
                      have q17 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) q16 2
                      have q22 := Tropic.Lin.ofGood _ _ true q2 false _ _ q8 (Tropic.Op.maxX q5 q2 (Tropic.Op.neg q5 q2))
                      have q25 := Tropic.checked q5 q7 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 0)) 1) (Tropic.Pack.swap
                        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 3)))
                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                        (Nat.pow 15 0))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.swap
                        (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) 1))) 15 rfl rfl
                      have q26 := @Iff.mp (0 < q2) (¬Tropic.Good q5 true true q2) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q2) (@And.left _ _ idx_growth)
                      have q28 := fun (q1 : ¬2 ≤ q3) => have q20 := (fun (q18 : ¬Tropic.Good q5 true false q6) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 _ q3) (@Tropic.Step.sign_cover q5 q6 q18)) :);
                        have q21 := (Tropic.Lin.ofGood q5 q7 true q2 false q6 (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.spot_intro q5 q7 5 q6 15 rfl rfl) (Classical.byContradiction q20) :); have q23 := (Tropic.Lin.plus _ _ _ _
                        (Tropic.Pack.spot (Nat.pow 15 2)) q22 (Tropic.Pack.spot (Nat.pow 15 5)) q21 :); have q24 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q15 _ q17) _ q23 :);
                        (Tropic.Lin.finish q5 q7 true q2 true (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.spot_intro q5 q7 3 q2 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                           (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                           (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5))
                           (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot
                           (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 5)))) q24 0 q25 q26 :)
                      exact Classical.byContradiction q28))]

theorem Slack_exp (i : ℕ) :
    hexp ((Slackbits i : ℝˢ) * hlog 2) = Slack i := by
  unfold Slack SlackN
  (suffices q0 : ∀ (capture : ℕ), Real.exp (Nat.cast capture * Real.log (Nat.cast (nat_lit 2))) = Nat.cast (Nat.cast (nat_lit 2) ^ capture) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := Slackbits i
      have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q6 := hnatCast q4 * hlog 2
      have q7 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast q4) (hlog 2)
      let q16 : (Obj.El (fixed ℕ)) := 2 ^ q4
      have q25 := fun (q1 : ShelfModel.Stage) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ (Nat.cast 2)) :);
        have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 2) _ q11 :); have q23 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q4) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast q4) _ (fun i =>
        Nat.cast (q2 i)) (@Transfer.Prog.models_empty q1) q9 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog 2) _ (fun i => Real.log (Nat.cast 2)) q10 q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ q6 _ (fun i => Nat.cast (q2 i) * Real.log (Nat.cast 2)) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q7 _ q13) :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 q6) _ q14 :);
        have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q4) _ (@Transfer.Prog.models_push q1 _ _ _ _ q4 _ q2 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1)
        (@Transfer.tr_std q1 ℕ _)) q3) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16 _ (fun i => Nat.cast 2 ^ q2 i) (@Transfer.Prog.models_empty q1) q17 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast q16) _ q18 :); have q20 := (Transfer.tr_eq _ _ (hexp q6) (hnatCast q16) _ _ q15 q19 :); have q22 := (Transfer.finish _ _ q20 (fun (q21 : ShelfModel.Sample) => q0 (q2 q21)) :);
        (Transfer.doneBase q1 _ q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q23 :)
      exact Transfer.doneClose _ _ q25); intro capture)
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  norm_cast

theorem hlog_Slack (i : ℕ) :
    hlog (Slack i) = (Slackbits i : ℝˢ) * hlog 2 := by
  rw [← Slack_exp]
  (suffices q0 : ∀ (capture : ℕ), Real.log (Real.exp (Nat.cast capture * Real.log (Nat.cast (nat_lit 2)))) = Nat.cast capture * Real.log (Nat.cast (nat_lit 2)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := Slackbits i
      have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q6 := hnatCast q4 * hlog 2
      let q7 := hexp q6
      have q8 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast q4) (hlog 2)
      have q24 := fun (q1 : ShelfModel.Stage) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ (Nat.cast 2)) :);
        have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 2) _ q12 :); have q22 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q4) _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast q4) _ (fun i =>
        Nat.cast (q2 i)) (@Transfer.Prog.models_empty q1) q10 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog 2) _ (fun i => Real.log (Nat.cast 2)) q11 q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) (fixed ℝ) _ q6 _ (fun i => Nat.cast (q2 i) * Real.log (Nat.cast 2)) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q8 _ q14) :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 q6) _ q15 :);
        have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q7 _ (fun i => Real.exp (Nat.cast (q2 i) * Real.log (Nat.cast 2))) (@Transfer.Prog.models_empty q1) q16 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _
        (hlog._proof_1 q7) _ q17 :); have q19 := (Transfer.tr_eq _ _ (hlog q7) _ _ _ q18 (Transfer.Prog.rep_read _ _ _ _ _ q8 _ q14) :); have q21 := (Transfer.finish _ _ q19 (fun (q20 : ShelfModel.Sample) => q0 (q2 q20)) :);
        (Transfer.doneBase q1 _ q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q22 :)
      exact Transfer.doneClose _ _ q24); intro capture)
  exact Real.log_exp _

theorem ln_Slack_bound (i : ℕ) :
    hlog (Slack i) ≤ hlog (Q 510000000)/(idx : ℝˢ)^i ∧
    hlog (Q 510000000)/(idx : ℝˢ)^i < hlog (Slack i)+1 := by
  rw [hlog_Slack,hlog_Q, Slackbits_formula]
  have hh := hlog_two
  have hx : 0 < (idx : ℝˢ)^i := by (set_option backward.isDefEq.respectTransparency false in
                                    have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                    let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                    let q6 := Tropic.Step.one q4
                                    have q7 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q6 (hnatCast idx ^ i)) (Tropic.fork q4 1 (fun h => hnatCast idx ^ i) fun h => q6) }) 1
                                      (hnatCast idx ^ i) 7 rfl rfl
                                    have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q6 (hnatCast idx ^ i)) (Tropic.fork q4 1 (fun h => hnatCast idx ^ i) fun h => q6) }) 0 (Tropic.Op.sub q4 q6
                                      (hnatCast idx ^ i)) 7 rfl rfl
                                    have q10 := @Iff.mp (OfNat.ofNat (nat_lit 1) ≤ HPow.hPow (α := Hy ℝ) (hnatCast idx) i) (Tropic.Good q4 true true (Tropic.Op.sub q4 q6 (hnatCast idx ^ i))) (Tropic.Op.leSub q4 q6 (hnatCast idx ^ i))
                                      (@And.left _ _ (@idxpow i))
                                    have q14 := fun (q1 : ¬OfNat.ofNat (nat_lit 0) < HPow.hPow (α := Hy ℝ) (hnatCast idx) i) => have q5 := (fun (q2 : ¬Tropic.Good q4 true true (hnatCast idx ^ i)) => q1 (@Iff.mpr _ _
                                      (@Tropic.Op.ltNot q4 _ _) q2) :); have q8 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q7 (Classical.byContradiction q5) :); have q11 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                      (Nat.pow 7 1))) q8 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q9 q10) :); have q12 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero _ _ _ _ _
                                      (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) (@Tropic.Op.subRow _ _ _))) _ q11 :);
                                      (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) _ q12 0 (@Tropic.checked q4 _ _ 7 rfl rfl) (Tropic.Step.pos_one q4) :)
                                    exact Classical.byContradiction q14)
  generalize Qbits 510000000 = b
  generalize idx = x at *
  (suffices q0 : OfNat.ofNat (nat_lit 1) / Nat.cast (nat_lit 2) ≤ Real.log (Nat.cast (nat_lit 2)) ∧ Real.log (Nat.cast (nat_lit 2)) ≤ OfNat.ofNat (nat_lit 1) → ∀ (x : ℕ), OfNat.ofNat (nat_lit 0) < HPow.hPow (α := ℝ)
     (Nat.cast x) i → ∀ (b : ℕ), Nat.cast (b / x ^ i) * Real.log (Nat.cast (nat_lit 2)) ≤ Nat.cast b * Real.log (Nat.cast (nat_lit 2)) / HPow.hPow (α := ℝ) (Nat.cast x) i ∧ Nat.cast b * Real.log (Nat.cast (nat_lit 2)) / HPow.hPow (α := ℝ)
     (Nat.cast x) i < Nat.cast (b / x ^ i) * Real.log (Nat.cast (nat_lit 2)) + OfNat.ofNat (nat_lit 1) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q2 := fixed ℝ
      have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q4 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv 1 2
      let q9 := hlog 2
      have q20 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow i (hnatCast x)
      let q24 : (Hy ℝ) := hnatCast x ^ i
      let q31 : (Hy ℝ) := hnatCast (b / x ^ i)
      have q32 := @hnatCast._proof_1 ℝ Real.instNatCast (b / x ^ i)
      let q42 := q31 * q9
      let q44 := hnatCast b * q9
      have q45 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q44 q24
      have q46 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast b) q9
      have q68 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.rep_read _ _ _ _ _ q4 _ (@Transfer.Prog.models_push q1 _ _ q2 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q2 _ _ _ _ (@Transfer.Prog.models_empty q1)
        (@Transfer.tr_std q1 ℝ _)) (@Transfer.tr_std q1 ℝ _)) :); have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q2 _ (1 / 2) _ (fun i => 1 / Nat.cast 2) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q2 _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ (Nat.cast 2)) :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 2) _ q7 :); have q10 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q2 _ q9 _ (fun i => Real.log (Nat.cast 2)) q6 q8 :); have q11 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q2 _ q9 _ (fun i => Real.log
        (Nat.cast 2)) (@Transfer.Prog.models_empty q1) q8 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q2 _ 1 _ (fun i => 1) q12 (@Transfer.tr_std q1 ℝ 1) :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q13 :); have q66 := (fun (q15 : Reidx q1) (q16 : ∀ (i : ShelfModel.Sample), 1 / Nat.cast 2 ≤ Real.log (Nat.cast 2) ∧ Real.log (Nat.cast 2) ≤ 1) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q2 _ 0 _
        (fun i => 0) (@Transfer.Prog.models_empty q15.stage) (@Transfer.tr_std q15.stage ℝ 0) :); have q64 := (fun (q17 : ShelfModel.Sample → ℕ) (q18 : Rep q15.stage x q17) => have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ x _ q17 (@Transfer.Prog.models_empty q15.stage) q18 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast x) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q2 _
        (hnatCast x) _ (fun i => Nat.cast (q17 i)) (@Transfer.Prog.models_empty q15.stage) q22 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q2 _ q24 _ (fun i_1 => Nat.cast (q17 i_1) ^ i) q19
        (Transfer.Prog.rep_read _ _ _ _ _ q20 _ q23) :); have q26 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q25 :); have q63 := (fun (q27 : Reidx q15.stage) (q28 : ∀ (i_1 : ShelfModel.Sample), OfNat.ofNat
        (nat_lit 0) < HPow.hPow (α := ℝ) (Nat.cast (q17 (q27.run i_1))) i) => have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ x _ (fun i => q17 (q27.run i)) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx q18 q27) :);
        have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow i x) _ q34 :); have q61 := (fun (q29 : ShelfModel.Sample → ℕ) (q30 : Rep q27.stage b q29) => have q33 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ b _ q29 (@Transfer.Prog.models_empty q27.stage) q30 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (x ^ i) _ (fun i_1 => q17 (q27.run i_1) ^ i) q33 q35 :);
        have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (@instDivHy._proof_1 ℕ Nat.instDiv b (x ^ i)) _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (b / x ^ i) _ (fun i_1 => q29 i_1 / q17 (q27.run i_1) ^ i)
        (@Transfer.Prog.models_empty q27.stage) q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q2 _ q31 _ (fun i_1 => Nat.cast (q29 i_1 / q17 (q27.run i_1) ^ i)) (@Transfer.Prog.models_empty q27.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q32 _ q38) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q2 _ q9 _ (fun i => Real.log (Nat.cast 2)) q39 (@Transfer.Prog.rep_read _ _ _ _ _ q2 (hlog._proof_1 2) _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q2 _ _ _ _ (@Transfer.Prog.models_empty q27.stage) (@Transfer.tr_std _ ℝ _))) :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q31 q9) _ q40 :);
        have q43 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q2 _ q42 _ (fun i_1 => Nat.cast (q29 i_1 / q17 (q27.run i_1) ^ i) * Real.log (Nat.cast 2)) (@Transfer.Prog.models_empty q27.stage) q41 :);
        have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast b) _ q33 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q2 _ (hnatCast b) _ (fun i => Nat.cast (q29 i))
        (@Transfer.Prog.models_empty q27.stage) q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q2 _ q9 _ (fun i => Real.log (Nat.cast 2)) q48 (@Transfer.Prog.rep_read _ _ _ _ _ q2 (hlog._proof_1 2) _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q2 _ _ _ _ (@Transfer.Prog.models_empty q27.stage) (@Transfer.tr_std _ ℝ _))) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q2 _ q44 _ (fun i => Nat.cast (q29 i) * Real.log
        (Nat.cast 2)) (@Transfer.Prog.models_empty q27.stage) (Transfer.Prog.rep_read _ _ _ _ _ q46 _ q49) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q2 _ q24 _ (fun i_1 => Nat.cast (q17 (q27.run i_1)) ^ i) q50
        (@Transfer.Prog.rep_read _ _ _ _ _ q2 q20 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q2 _ _ _ _ (@Transfer.Prog.models_empty q27.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q2 (@hnatCast._proof_1 ℝ Real.instNatCast x) _ q34))) :);
        have q52 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q2 _ (q44 / q24) _ (fun i_1 => Nat.cast (q29 i_1) * Real.log (Nat.cast 2) / Nat.cast (q17 (q27.run i_1)) ^ i) q43 (Transfer.Prog.rep_read _ _ _ _ _ q45 _ q51) :);
        have q53 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q52 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q42 1) _ (@Transfer.Prog.models_push _ _ _ q2 _ _ _ _ q43
        (@Transfer.tr_std _ ℝ _)) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q2 _ (q44 / q24) _ (fun i_1 => Nat.cast (q29 i_1) * Real.log (Nat.cast 2) / Nat.cast (q17 (q27.run i_1)) ^ i)
        (@Transfer.Prog.models_empty q27.stage) (Transfer.Prog.rep_read _ _ _ _ _ q45 _ q51) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q2 _ (q42 + 1) _ (fun i_1 => Nat.cast (q29 i_1 / q17 (q27.run i_1) ^ i) * Real.log
        (Nat.cast 2) + 1) q55 q54 :); have q57 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q56 :); have q59 := (fun (q58 : ShelfModel.Sample) => q0 (q16 (q27.run q58)) _ (q28 q58) (q29 q58) :);
        have q60 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q53 q57) q59 :); (Transfer.doneBase q27.stage _ q60 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q27.stage Type ℕ) q61 :) :);
        (Transfer.dischargeProof _ _ _ hx _ q26 q63 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15.stage Type ℕ) q64 :) :); (Transfer.dischargeProof _ _ _ hh _ (Transfer.tr_and _ _ _ _ q11 q14) q66 :)
      exact Transfer.doneClose _ _ q68); clear hh b x hx; intro hh x hx b)
  push_cast at hh ⊢
  rw [← Nat.cast_pow] at *
  generalize x ^ i = m at *
  constructor
  · rw [mul_div_right_comm]
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    rw [le_div_iff₀ hx]
    exact_mod_cast Nat.div_mul_le_self _ _
  rw [mul_div_right_comm]
  refine lt_of_lt_of_le (mul_lt_mul_of_pos_right
      (show (b:ℝ)/m < ((b/m:ℕ):ℝ)+1 from ?_) (by linarith)) (by linarith)
  rw [div_lt_iff₀ hx]
  norm_cast
  rw [add_mul,one_mul]
  exact Nat.lt_div_mul_add (Nat.cast_pos.mp hx)


theorem Slackbits_growth (i : ℕ) :
    hlog (Slack i) ≤ (Slackbits i : ℝˢ) ∧
    (Slackbits i : ℝˢ) ≤ 2*hlog (Slack i) := by
  rw [hlog_Slack]
  constructor
  · exact mul_le_of_le_one_right (by (set_option backward.isDefEq.respectTransparency false in
                                      have q2 := fun (q1 : @Not (@LE.le (Obj.El (fixed ℝ)) _ 0 (hnatCast (Slackbits i)))) => q1 (trop_hnatCast (Slackbits i))
                                      exact Classical.byContradiction q2)) hlog_two.2
  · rw [mul_left_comm]
    exact le_mul_of_one_le_right (by (set_option backward.isDefEq.respectTransparency false in
                                      have q2 := fun (q1 : @Not (@LE.le (Hy ℝ) _ 0 (hnatCast (Slackbits i)))) => q1 (trop_hnatCast (Slackbits i))
                                      exact Classical.byContradiction q2)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                let q3 := hlog 2
                                                                                let q4 := 2 * q3
                                                                                have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                                have q7 := Tropic.Op.scaleMul q6 2 q3 q4 1 2 rfl (Tropic.Op.castRow q6 2)
                                                                                let q8 := Tropic.Step.one q6
                                                                                let q9 := Tropic.Op.sub q6 q8 q4
                                                                                let q10 : (Obj.El (fixed ℝ)) := 1 / 2
                                                                                let q11 := Tropic.Op.sub q6 q10 q3
                                                                                let q12 : (Tropic.Basis q6) := { base := 23, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q4) (Tropic.fork q6 1 (fun h => q3) fun h => q9))
                                                                                                                   (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q8) fun h => Tropic.Op.inv q6 2) (Tropic.fork q6 5 (fun h => q10) fun h =>
                                                                                  q11)) }
                                                                                have q13 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q12 0 q4 23 rfl rfl) _ _ (Tropic.spot_intro q6 q12 1 q3 23 rfl rfl) _ _ q7
                                                                                have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q12 2 q9 23 rfl rfl) _ _ (Tropic.spot_intro q6 q12 0 q4 23 rfl rfl) _ _
                                                                                  (Tropic.spot_intro q6 q12 3 q8 23 rfl rfl) (Tropic.Op.subRow q6 q8 q4)
                                                                                have q15 := Tropic.Lin.rzPlus _ _ _ q13 _ (Tropic.Lin.rzNeg _ _ _ q14)
                                                                                have q16 := Tropic.spot_intro q6 q12 4 (Tropic.Op.inv q6 2) 23 rfl rfl
                                                                                have q17 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q6 2)
                                                                                have q18 := Tropic.Lin.rscale _ _ _ _ q16 _ _ (Tropic.spot_intro q6 q12 3 q8 23 rfl rfl) _ _ q17
                                                                                have q19 := Tropic.Op.scaleMul _ _ _ q10 _ _ (Tropic.Op.divRow q6 q8 2) (Tropic.Op.oneRow q6)
                                                                                have q20 := Tropic.Lin.rscale q6 q12 q10 (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.spot_intro q6 q12 5 q10 23 rfl rfl) (Tropic.Op.inv q6 2) (Tropic.Pack.spot
                                                                                  (Nat.pow 23 4)) q16 1 1 q19
                                                                                have q21 := Tropic.Lin.rzTimes q6 q12 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                  (Tropic.Pack.spot (Nat.pow 23 4)) 1))) q20 2
                                                                                have q22 := Tropic.Lin.rzPlus _ _ _ q21 _ (@Tropic.Lin.rzTimes q6 q12 _ (@Tropic.Lin.radd q6 q12 q11 _ (@Tropic.spot_intro q6 q12 6 q11 23 rfl rfl) q3 _
                                                                                  (Tropic.spot_intro q6 q12 1 q3 23 rfl rfl) q10 _ (Tropic.spot_intro q6 q12 5 q10 23 rfl rfl) (@Tropic.Op.subRow q6 q10 q3)) 2)
                                                                                have q23 := Tropic.Lin.rzPlus _ _ _ q15 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q22)
                                                                                have q24 := @Iff.mp _ (Tropic.Good q6 true true q11) (Tropic.Op.leSub q6 q10 q3) (@And.left _ _ hlog_two)
                                                                                have q25 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q6 q12 6 q11 23 rfl rfl) q24
                                                                                have q26 := Tropic.Lin.times q6 q12 true q9 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) q25 2
                                                                                have q27 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q23) _ q26
                                                                                have q32 := fun (q1 : ¬1 ≤ q4) => have q30 := (fun (q28 : Tropic.Good q6 true true q9) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q8 q4) q28) :);
                                                                                  (Tropic.Lin.finish q6 q12 true q9 true (Tropic.Pack.spot (Nat.pow 23 2)) (@Tropic.spot_intro _ _ 2 _ 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                     (Nat.pow 23 1)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 0)))
                                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 4)) 2)
                                                                                     (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 3)) 1))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times
                                                                                     (Tropic.Pack.spot (Nat.pow 23 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 4)) 1))) 2) (Tropic.Pack.times (Tropic.Pack.plus
                                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) 2))))
                                                                                     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) 2)) q27 0 (@Tropic.checked q6 q12 _ 23 rfl rfl) q30 :)
                                                                                exact Classical.byContradiction q32))

theorem exp_ln_Slack (i : ℕ) : hexp (hlog (Slack i)) = Slack i := by
  rw [hlog_Slack,Slack_exp]

theorem Slack_positive (i : ℕ) : 0 < Slack i := by
  rw [← exp_ln_Slack]
  (suffices q0 : ∀ (capture : ℝ), 0 < Real.exp (Real.log capture) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := Slack i
      have q16 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q14 := (fun (q2 : ShelfModel.Sample → ℝ)
        (q3 : Rep q1 q4 q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q4) _ q6 :);
        have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog q4) _ (fun i => Real.log (q2 i)) (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 (hlog q4)) _ q8 :);
        have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hexp (hlog q4)) _ (fun i => Real.exp (Real.log (q2 i))) q5 q9 :); have q11 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q10 :);
        have q13 := (Transfer.finish _ _ q11 (fun (q12 : ShelfModel.Sample) => q0 (q2 q12)) :); (Transfer.doneBase q1 _ q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q14 :)
      exact Transfer.doneClose _ _ q16); intro capture)
  exact Real.exp_pos _

set_option maxHeartbeats 4000000 in
theorem Q_Slack_gap (i : ℕ) : 1 ≺ₐ[Q 509999999] Slack i := by
  rw [← Q_exp, ← exp_ln_Slack]
  apply hexp_gap
  · rw [Q_exp]; (set_option backward.isDefEq.respectTransparency false in
                 have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                 let q3 := Q 509999999
                 have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                 let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                 let q6 := Tropic.Step.one q5
                 let q7 := Tropic.Op.sub q5 2 q3
                 let q8 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => 2) fun h => q6) (Tropic.fork q5 2 (fun h => q7) fun h => q3) }
                 have q9 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q8 0 2 11 rfl rfl) _ _ (Tropic.spot_intro q5 q8 1 q6 11 rfl rfl) _ _ (Tropic.Op.castRow q5 2)
                 have q10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q8 2 q7 11 rfl rfl) _ _ (Tropic.spot_intro q5 q8 3 q3 11 rfl rfl) _ _ (Tropic.spot_intro q5 q8 0 2 11 rfl rfl) (Tropic.Op.subRow q5 2 q3)
                 have q11 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q9) _ (Tropic.Lin.rzNeg _ _ _ q10)
                 have q12 := @Iff.mp _ (¬Tropic.Cmp q5 (Tropic.Step.two q5) q3 q6) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                 have q13 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q8 1 q6 11 rfl rfl) q12
                 have q14 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q13 2
                 have q21 := Tropic.checked q5 q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                   (Tropic.Pack.spot (Nat.pow 11 1)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))))
                   (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) 2) (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                   (Nat.pow 11 3))) 1))) 11 rfl rfl
                 have q22 := @Iff.mp (0 < q3) (¬Tropic.Good q5 true true q3) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q3) (@And.left _ _ (@Q_large _))
                 have q24 := fun (q1 : ¬2 ≤ q3) => have q17 := (fun (q15 : ¬Tropic.Good q5 true false q7) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 _ q3) (@Tropic.Step.sign_cover q5 q7 q15)) :);
                   have q18 := (Tropic.Lin.ofGood q5 q8 true q3 false q7 (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q5 q8 2 q7 11 rfl rfl) (Classical.byContradiction q17) :); have q19 := (Tropic.Lin.plus _ _ _ _ _ q14
                   (Tropic.Pack.spot (Nat.pow 11 2)) q18 :); have q20 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q3 _ q11) _ q19 :);
                   (Tropic.Lin.finish q5 q8 true q3 true (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.spot_intro q5 q8 3 q3 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                      (Tropic.Pack.spot (Nat.pow 11 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2))
                      (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) 2) (Tropic.Pack.spot
                      (Nat.pow 11 2)))) q20 0 q21 q22 :)
                 exact Classical.byContradiction q24)
  · (set_option backward.isDefEq.respectTransparency false in
     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
     let q5 := Tropic.Step.one q4
     have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
     let q8 := Tropic.Mag.join q4 (hnatCast idx) (chainLog 0)
     let q9 := hlog (Q 0)
     let q10 := chainLog 510000000
     let q11 : (Hy ℝ) := hnatCast idx ^ i
     let q12 := Tropic.Op.inv q4 q11
     let q13 := hlog (Q 510000000)
     let q14 := q13 / q11
     let q15 : (Tropic.Basis q4) := { base := 15, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q9) fun h => Tropic.Step.cost q4 (chainLog 0))) (Tropic.fork q4 4 (Tropic.fork q4 3
                                        (fun h => chainLog 0) fun h => q10) (Tropic.fork q4 5 (fun h => q11) fun h => q12))) (Tropic.fork q4 10 (Tropic.fork q4 8 (Tropic.fork q4 7 (fun h => q13) fun h => q14) (Tropic.fork q4 9 (fun h =>
       Tropic.Op.sub q4 q9 (chainLog 0)) fun h => Tropic.Op.sub q4 q5 q11)) (Tropic.fork q4 12 (Tropic.fork q4 11 (fun h => Tropic.Op.sub q4 q13 q10) fun h => hlog (Slack i)) (Tropic.fork q4 13 (fun h => hlog (Slack i) + 1) fun h =>
       Tropic.Op.sub q4 (hlog (Slack i) + 1) q14))) }
     have q16 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q15 0 q5 15 rfl rfl)
     have q17 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q4 q8)
     have q18 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q15 2 _ 15 rfl rfl) q17
     have q19 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q8 _ q16) _ q18
     have q20 := Tropic.spot_intro q4 q15 3 (chainLog 0) 15 rfl rfl
     have q22 := Tropic.spot_intro q4 q15 9 (Tropic.Op.sub q4 q9 (chainLog 0)) 15 rfl rfl
     have q23 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q9 _) (@chainLog_def _))
     have q27 := fun (q21 : ¬Tropic.Promo q4 true q9 (chainLog 0)) => have q24 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q20 q21) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 15 9))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q22 q23) :); have q25 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q15 _ q9 _ (@Tropic.Lin.radd q4 q15 _ _ (@Tropic.spot_intro q4 q15 9 _ 15 rfl rfl) _ _ q20 q9 _
       (Tropic.spot_intro q4 q15 1 q9 15 rfl rfl) (@Tropic.Op.subRow q4 q9 _))) _ q24 :); (Tropic.Lin.finish q4 q15 true q9 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q4 q15 1 q9 15 rfl rfl) (Tropic.Pack.plus
                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 15 9))))) q25 0 (@Tropic.checked q4 q15 _ 15 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ q9) (@And.left _ _ (@logQ_large _))) :)
     have q28 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q27)
     let q30 := Tropic.Step.zero q4
     have q32 := fun (q29 : Tropic.Good q4 false false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q4 true true q9) (Tropic.Op.ltNot q4 q30 q9) (@And.left _ _ (@logQ_large _)) (Tropic.Step.of_zero q4 q9 true q29)
     let q33 := Tropic.Step.two q4
     have q34 := Tropic.Mag.weak _ _ _ q33 _ _ q20 _ _ (@Tropic.spot_intro q4 q15 2 _ 15 rfl rfl) (Tropic.Step.cost_lb q4 (chainLog 0)) (Tropic.Step.cmp_link _ q33 _ _ q28 q32) (Tropic.Mag.twoMark q4 q8)
     have q35 := Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q4 q15 1 q9 15 rfl rfl) _ _ q20 q28 q32 (Tropic.Mag.twoMark q4 q8)
     have q36 := Tropic.Mag.plus _ _ _ _ q19 _ (Tropic.Mag.plus _ _ _ _ q34 _ q35)
     have q37 := @Iff.mp _ (¬Tropic.Cmp q4 (hnatCast idx) q9 q5) (@Iff.refl _) (@And.right _ _ (@And.right _ _ idx_growth))
     have q38 := Tropic.checked q4 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))))) 15 rfl rfl
     have q39 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q5 15 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q9 15 rfl rfl) q37 q7 _ q36 q38
     have q40 := Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.negUnit _ _ _ q16)
     have q43 := Tropic.spot_intro q4 q15 10 (Tropic.Op.sub q4 q5 q11) 15 rfl rfl
     have q44 := @Iff.mp (1 ≤ q11) (Tropic.Good q4 true true (Tropic.Op.sub q4 q5 q11)) (Tropic.Op.leSub q4 q5 q11) (@And.left _ _ (@idxpow i))
     have q48 := fun (q41 : ¬Tropic.Promo q4 true q5 q11) => have q42 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q15 5 q11 15 rfl rfl) q41 :); have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 15 5))) q42 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q43 q44) :); have q46 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q15 _ q5 _ (@Tropic.Lin.radd q4 q15 _ _
       (@Tropic.spot_intro q4 q15 10 _ 15 rfl rfl) q11 _ (Tropic.spot_intro q4 q15 5 q11 15 rfl rfl) q5 _ (Tropic.spot_intro q4 q15 0 q5 15 rfl rfl) (@Tropic.Op.subRow q4 q5 q11))) _ q45 :);
       (Tropic.Lin.finish q4 q15 true q5 true (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.spot_intro q4 q15 0 q5 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.Pack.spot
          (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))))) q46 0
          (@Tropic.checked q4 q15 _ 15 rfl rfl) (Tropic.Step.pos_one q4) :)
     have q49 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q48)
     have q50 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q4 q8)
     have q51 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 5 q11 15 rfl rfl) _ _ (Tropic.spot_intro q4 q15 0 q5 15 rfl rfl) (@And.right _ _ (@idxpow i)) (Tropic.Step.cmp_link _ q33 _ _ q49 q7) q50
     have q52 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q4 q15 5 q11 15 rfl rfl) _ _ (Tropic.spot_intro q4 q15 6 q12 15 rfl rfl) rfl (Tropic.Step.cmp_link _ q33 _ _ q49 q7)
     have q53 := Tropic.Mag.plus _ _ _ _ q51 _ (Tropic.Mag.ofUnit _ _ q8 _ q52)
     have q56 := fun (q54 : Tropic.Good q4 false false q13) => @Iff.mp (0 < q13) (¬Tropic.Good q4 true true q13) (Tropic.Op.ltNot q4 q30 q13) (@And.left _ _ (@logQ_large _)) (Tropic.Step.of_zero q4 q13 true q54)
     have q59 := fun (q57 : Tropic.Good q4 false false q12) => Tropic.Step.cmp_link _ q33 _ _ q49 q7 (@Iff.mp _ _ (@Tropic.Step.inv_good q4 q11 q12 rfl _ _) q57)
     have q60 := Tropic.Step.prod_nz q4 q13 q12 q14 (Tropic.Op.divRow q4 q13 q11) q56 q59
     have q61 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q4 q15 7 q13 15 rfl rfl) _ _ (Tropic.spot_intro q4 q15 6 q12 15 rfl rfl) _ _ (Tropic.spot_intro q4 q15 8 q14 15 rfl rfl) (Tropic.Op.divRow q4 q13 q11) q60
     have q62 := Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.negUnit _ _ _ q61)
     have q64 := Tropic.Lin.ofZero _ _ false q10 _ (@Tropic.Lin.rzNeg q4 q15 _ (@Tropic.Lin.radd q4 q15 _ _ (@Tropic.spot_intro q4 q15 11 _ 15 rfl rfl) q10 _ (Tropic.spot_intro q4 q15 4 q10 15 rfl rfl) q13 _
       (Tropic.spot_intro q4 q15 7 q13 15 rfl rfl) (@Tropic.Op.subRow q4 q13 q10)))
     have q66 := Tropic.spot_intro q4 q15 11 (Tropic.Op.sub q4 q13 q10) 15 rfl rfl
     have q67 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 q13 q10)) (Tropic.Op.eqSub q4 q13 q10) (chainLog_def 510000000)
     have q69 := @Nat.le_of_ble_eq_true (Nat.succ 0) 510000000 rfl
     have q70 := @Iff.mp _ (¬Tropic.Cmp q4 (chainLog 0) q10 q5) (@Iff.refl _) (chainLog_gap q69)
     have q72 := fun (q63 : ¬Tropic.Cmp q4 q33 q10 q13) => have q65 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q15 7 q13 15 rfl rfl) q63 :); have q68 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 15 7))) q65 (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q66 q67) :);
       (Tropic.Lin.finish q4 q15 false q10 true (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.spot_intro q4 q15 4 q10 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 11))
          (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.spot (Nat.pow 15 11))))
          (Tropic.Lin.plus _ _ _ _ _ q64 _ q68) 0 (@Tropic.checked q4 q15 _ 15 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q70) :)
     have q73 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 4 q10 15 rfl rfl) _ _ (Tropic.spot_intro q4 q15 7 q13 15 rfl rfl) (Classical.byContradiction q72) (Tropic.Step.cmp_z _ _ _ _ q70) (Tropic.Mag.twoMark q4 q8)
     have q75 := Tropic.spot_intro q4 q15 12 (hlog (Slack i)) 15 rfl rfl
     have q76 := Tropic.spot_intro q4 q15 13 (hlog (Slack i) + 1) 15 rfl rfl
     have q77 := Tropic.Lin.radd _ _ _ _ q75 _ _ (Tropic.spot_intro q4 q15 0 q5 15 rfl rfl) _ _ q76 rfl
     have q78 := Tropic.Lin.rzPlus _ _ _ q77 _ (@Tropic.Lin.rzNeg q4 q15 _ (@Tropic.Lin.radd q4 q15 _ _ (@Tropic.spot_intro q4 q15 14 _ 15 rfl rfl) q14 _ (Tropic.spot_intro q4 q15 8 q14 15 rfl rfl) _ _ q76 (@Tropic.Op.subRow q4 _ q14)))
     have q87 := fun (q85 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 (hlog (Slack i) + 1) q14)) => Iff.mp (Tropic.Op.ltNot q4 q14 (hlog (Slack i) + 1)) (@And.right _ _ (@ln_Slack_bound i)) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ q14)
       (@Tropic.Step.sign_cover q4 _ q85))
     have q88 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q4 q15 14 _ 15 rfl rfl) (Classical.byContradiction q87)
     have q93 := fun (q91 : ¬Tropic.Good q4 true false q13) => @Iff.mp (0 < q13) (¬Tropic.Good q4 true true q13) (Tropic.Op.ltNot q4 q30 q13) (@And.left _ _ (@logQ_large _)) (Tropic.Step.sign_cover _ _ q91)
     have q96 := fun (q94 : ¬Tropic.Good q4 true false q12) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q48) (@Iff.mp _ _ (@Tropic.Step.inv_good q4 q11 q12 rfl _ _) (@Tropic.Step.sign_cover q4 q12 q94))
     have q97 := Tropic.Step.prod_sign q4 q13 q12 q14 (Tropic.Op.divRow q4 q13 q11) false false (Classical.byContradiction q93) (Classical.byContradiction q96)
     have q99 := fun (q90 : Tropic.Good q4 true true q14) => Tropic.Step.prod_nz q4 q13 q12 q14 (Tropic.Op.divRow q4 q13 q11) q56 q59 (Tropic.Step.sign_zero _ _ q97 q90)
     have q105 := Tropic.checked q4 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 15 0))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 6)))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))))))) 15 rfl rfl
     have q108 := fun (q1 : ¬0 < hlog (Slack i)) => have q83 := (fun (q81 : ¬Tropic.Good q4 true true (hlog (Slack i))) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q4 q30 _) q81) :); have q84 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q75
       (Classical.byContradiction q83) :); have q89 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) q84 (Tropic.Pack.spot (Nat.pow 15 14)) q88 :); have q101 := (fun (q74 : ¬Tropic.Cmp q4 q33 q14 q5) =>
       have q79 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q15 0 q5 15 rfl rfl) q74 :); have q80 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q78) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 15 0))) q79 :); (Tropic.Lin.finish q4 q15 true q14 true (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.spot_intro q4 q15 8 q14 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 14)) (Tropic.Pack.spot
       (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.spot
       (Nat.pow 15 14)))) (Tropic.Lin.plus _ _ _ _ _ q80 _ q89) 0 (@Tropic.checked q4 q15 _ 15 rfl rfl) q99 :) :); have q102 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 8 q14 15 rfl rfl) _ _
       (Tropic.spot_intro q4 q15 0 q5 15 rfl rfl) (Classical.byContradiction q101) q60 (Tropic.Mag.twoMark q4 q8) :); have q103 := (Tropic.Mag.plus _ _ _ _ q62 _ (Tropic.Mag.plus _ _ _ _ q73 _ q102) :); have q104 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.plus _ _ _ _ q40 _ q53) _ q103 :); have q106 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q5 15 rfl rfl) _ _ (Tropic.spot_intro q4 q15 4 q10 15 rfl rfl) q70 q7 _ q104 q105 :);
       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q39 q106) :)
     exact Classical.byContradiction q108)
  · rw [← hlog_Q]; (set_option backward.isDefEq.respectTransparency false in
                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                    let q3 := hlog (Q 509999999)
                    let q4 := hlog (Slack i)
                    have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                    let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                    let q8 := Tropic.Step.one q7
                    have q10 := fun (q5 : Tropic.Good q7 false false q8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q5)
                    let q11 := chainLog 509999999
                    let q12 := Tropic.Mag.join q7 (Tropic.Mag.join q7 q11 (hnatCast idx)) (chainLog 0)
                    let q13 := chainLog 510000000
                    let q14 : (Hy ℝ) := hnatCast idx ^ i
                    let q15 := Tropic.Op.inv q7 q14
                    let q16 := hlog (Q 510000000)
                    let q17 := q16 / q14
                    let q18 := hlog (Q 0)
                    let q19 : (Tropic.Basis q7) := { base := 21, env := Tropic.fork q7 8 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q13) (Tropic.fork q7 2 (fun h => q14) fun h => q15)) (Tropic.fork q7 5
                                                       (Tropic.fork q7 4 (fun h => q16) fun h => q17) (Tropic.fork q7 6 (fun h => q18) (Tropic.fork q7 7 (fun h => Tropic.Step.cost q7 (chainLog 0)) fun h => chainLog 0)))) (Tropic.fork q7 13
                      (Tropic.fork q7 10 (Tropic.fork q7 9 (fun h => q11) fun h => Tropic.Step.cost q7 q11) (Tropic.fork q7 11 (fun h => Tropic.Op.sub q7 q8 q14) (Tropic.fork q7 12 (fun h => Tropic.Op.sub q7 q16 q13) fun h => q4)))
                      (Tropic.fork q7 15 (Tropic.fork q7 14 (fun h => q4 + 1) fun h => Tropic.Op.sub q7 (q4 + 1) q17) (Tropic.fork q7 16 (fun h => Tropic.Op.sub q7 q18 (chainLog 0)) (Tropic.fork q7 17 (fun h => q3) fun h =>
                      Tropic.Op.sub q7 q3 q11)))) }
                    have q20 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q19 0 q8 21 rfl rfl)
                    have q21 := Tropic.Mag.ofUnit _ _ q12 _ (Tropic.Mag.negUnit _ _ _ q20)
                    have q24 := Tropic.spot_intro q7 q19 11 (Tropic.Op.sub q7 q8 q14) 21 rfl rfl
                    have q25 := @Iff.mp (1 ≤ q14) (Tropic.Good q7 true true (Tropic.Op.sub q7 q8 q14)) (Tropic.Op.leSub q7 q8 q14) (@And.left _ _ (@idxpow i))
                    have q29 := fun (q22 : ¬Tropic.Promo q7 true q8 q14) => have q23 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q19 2 q14 21 rfl rfl) q22 :); have q26 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 21 2))) q23 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q24 q25) :); have q27 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q19 _ q8 _
                      (@Tropic.Lin.radd q7 q19 _ _ (@Tropic.spot_intro q7 q19 11 _ 21 rfl rfl) q14 _ (Tropic.spot_intro q7 q19 2 q14 21 rfl rfl) q8 _ (Tropic.spot_intro q7 q19 0 q8 21 rfl rfl) (@Tropic.Op.subRow q7 q8 q14))) _ q26 :);
                      (Tropic.Lin.finish q7 q19 true q8 true (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.spot_intro q7 q19 0 q8 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 11))
                         (Tropic.Pack.spot (Nat.pow 21 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                         (Nat.pow 21 11))))) q27 0 (@Tropic.checked q7 q19 _ 21 rfl rfl) (Tropic.Step.pos_one q7) :)
                    have q30 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q29)
                    let q31 := Tropic.Step.two q7
                    have q32 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q7 q12 _ _ (@Tropic.Mag.rootMark q7 q12))
                    have q33 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 2 q14 21 rfl rfl) _ _ (Tropic.spot_intro q7 q19 0 q8 21 rfl rfl) (@And.right _ _ (@idxpow i)) (Tropic.Step.cmp_link _ q31 _ _ q30 q10) q32
                    have q34 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q7 q19 2 q14 21 rfl rfl) _ _ (Tropic.spot_intro q7 q19 3 q15 21 rfl rfl) rfl (Tropic.Step.cmp_link _ q31 _ _ q30 q10)
                    have q35 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q33 2) _ (Tropic.Mag.ofUnit _ _ q12 _ q34)
                    let q37 := Tropic.Step.zero q7
                    have q39 := fun (q36 : Tropic.Good q7 false false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q7 true true q16) (Tropic.Op.ltNot q7 q37 q16) (@And.left _ _ (@logQ_large _)) (Tropic.Step.of_zero q7 q16 true q36)
                    have q42 := fun (q40 : Tropic.Good q7 false false q15) => Tropic.Step.cmp_link _ q31 _ _ q30 q10 (@Iff.mp _ _ (@Tropic.Step.inv_good q7 q14 q15 rfl _ _) q40)
                    have q43 := Tropic.Step.prod_nz q7 q16 q15 q17 (Tropic.Op.divRow q7 q16 q14) q39 q42
                    have q44 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q19 4 q16 21 rfl rfl) _ _ (Tropic.spot_intro q7 q19 3 q15 21 rfl rfl) _ _ (Tropic.spot_intro q7 q19 5 q17 21 rfl rfl) (Tropic.Op.divRow q7 q16 q14) q43
                    have q45 := Tropic.Mag.ofUnit _ _ q12 _ (Tropic.Mag.negUnit _ _ _ q44)
                    have q47 := Tropic.Lin.ofZero _ _ false q13 _ (@Tropic.Lin.rzNeg q7 q19 _ (@Tropic.Lin.radd q7 q19 _ _ (@Tropic.spot_intro q7 q19 12 _ 21 rfl rfl) q13 _ (Tropic.spot_intro q7 q19 1 q13 21 rfl rfl) q16 _
                      (Tropic.spot_intro q7 q19 4 q16 21 rfl rfl) (@Tropic.Op.subRow q7 q16 q13)))
                    have q49 := Tropic.spot_intro q7 q19 12 (Tropic.Op.sub q7 q16 q13) 21 rfl rfl
                    have q50 := @Iff.mp _ (Tropic.Good q7 false false (Tropic.Op.sub q7 q16 q13)) (Tropic.Op.eqSub q7 q16 q13) (chainLog_def 510000000)
                    have q52 := @Nat.le_of_ble_eq_true (Nat.succ 509999999) 510000000 rfl
                    have q53 := @Iff.mp _ (¬Tropic.Cmp q7 q11 q13 q8) (@Iff.refl _) (chainLog_gap q52)
                    have q55 := fun (q46 : ¬Tropic.Cmp q7 q31 q13 q16) => have q48 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q19 4 q16 21 rfl rfl) q46 :); have q51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 21 4))) q48 (Tropic.Pack.spot (Nat.pow 21 12)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q49 q50) :);
                      (Tropic.Lin.finish q7 q19 false q13 true (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.spot_intro q7 q19 1 q13 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                         (Nat.pow 21 12)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.spot (Nat.pow 21 12))))
                         (Tropic.Lin.plus _ _ _ _ _ q47 _ q51) 0 (@Tropic.checked q7 q19 _ 21 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q53) :)
                    have q56 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 1 q13 21 rfl rfl) _ _ (Tropic.spot_intro q7 q19 4 q16 21 rfl rfl) (Classical.byContradiction q55) (Tropic.Step.cmp_z _ _ _ _ q53)
                      (Tropic.Mag.twoMark q7 q12)
                    have q58 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q19 13 q4 21 rfl rfl) _ _ (Tropic.spot_intro q7 q19 0 q8 21 rfl rfl) _ _ (Tropic.spot_intro q7 q19 14 (q4 + 1) 21 rfl rfl) rfl
                    have q59 := Tropic.Lin.rzPlus _ _ _ q58 _ (@Tropic.Lin.rzNeg q7 q19 _ (@Tropic.Lin.radd q7 q19 _ _ (@Tropic.spot_intro q7 q19 15 _ 21 rfl rfl) q17 _ (Tropic.spot_intro q7 q19 5 q17 21 rfl rfl) _ _
                      (Tropic.spot_intro q7 q19 14 (q4 + 1) 21 rfl rfl) (@Tropic.Op.subRow q7 _ q17)))
                    have q60 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q19 _ _ q24 q14 _ (Tropic.spot_intro q7 q19 2 q14 21 rfl rfl) q8 _ (Tropic.spot_intro q7 q19 0 q8 21 rfl rfl) (@Tropic.Op.subRow q7 q8 q14)) _ q59
                    have q62 := Tropic.spot_intro q7 q19 7 (Tropic.Step.cost q7 (chainLog 0)) 21 rfl rfl
                    have q63 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (hnatCast idx) (chainLog 0)) q11)
                    have q64 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q63)
                    have q65 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q19 _ _ q20) _ (Tropic.Mag.marked _ _ _ _ _ q62 q64)
                    have q66 := Tropic.spot_intro q7 q19 8 (chainLog 0) 21 rfl rfl
                    have q68 := Tropic.spot_intro q7 q19 16 (Tropic.Op.sub q7 q18 (chainLog 0)) 21 rfl rfl
                    have q69 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q18 _) (@chainLog_def _))
                    have q73 := fun (q67 : ¬Tropic.Promo q7 true q18 (chainLog 0)) => have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q66 q67) (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 21 16))) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q68 q69) :); have q71 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q19 _ q18 _ (@Tropic.Lin.radd q7 q19 _ _
                      (@Tropic.spot_intro q7 q19 16 _ 21 rfl rfl) _ _ q66 q18 _ (Tropic.spot_intro q7 q19 6 q18 21 rfl rfl) (@Tropic.Op.subRow q7 q18 _))) _ q70 :);
                      (Tropic.Lin.finish q7 q19 true q18 true (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.spot_intro q7 q19 6 q18 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 16))
                         (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                         (Nat.pow 21 16))))) q71 0 (@Tropic.checked q7 q19 _ 21 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q7 q37 q18) (@And.left _ _ (@logQ_large _))) :)
                    have q74 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q73)
                    have q77 := fun (q75 : Tropic.Good q7 false false q18) => @Iff.mp (0 < q18) (¬Tropic.Good q7 true true q18) (Tropic.Op.ltNot q7 q37 q18) (@And.left _ _ (@logQ_large _)) (Tropic.Step.of_zero q7 q18 true q75)
                    have q78 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (hnatCast idx) (chainLog 0)) q11)
                    have q79 := Tropic.Mag.weak _ _ _ q31 _ _ q66 _ _ q62 (Tropic.Step.cost_lb q7 (chainLog 0)) (Tropic.Step.cmp_link _ q31 _ _ q74 q77) q78
                    have q80 := Tropic.Mag.plus _ _ _ _ q79 _ (@Tropic.Mag.weak q7 q19 _ q31 q18 _ (Tropic.spot_intro q7 q19 6 q18 21 rfl rfl) _ _ q66 q74 q77 q78)
                    have q81 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q8 21 rfl rfl) _ _ (Tropic.spot_intro q7 q19 6 q18 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@And.right _ _ idx_growth))) q10 _
                      (Tropic.Mag.plus _ _ _ _ q65 _ q80) (@Tropic.checked q7 q19 _ 21 rfl rfl)
                    have q82 := @Nat.le_of_ble_eq_true (Nat.succ 0) 509999999 rfl
                    have q83 := @Iff.mp _ (¬Tropic.Cmp q7 (chainLog 0) q11 q8) (@Iff.refl _) (chainLog_gap q82)
                    have q84 := Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q7 q19 9 q11 21 rfl rfl) _ _ (@Tropic.spot_intro q7 q19 10 _ 21 rfl rfl) (Tropic.Step.cost_lb q7 q11) (Tropic.Step.cmp_z _ _ _ _ q83) q78
                    have q85 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q19 _ q11 _ (@Tropic.spot_intro q7 q19 10 _ 21 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ q11 q63)) _ q84
                    have q86 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q19 _ _ q20) _ q85
                    have q87 := Tropic.checked q7 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0))
                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))))))) 21 rfl rfl
                    have q88 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q8 21 rfl rfl) _ _ (Tropic.spot_intro q7 q19 9 q11 21 rfl rfl) q83 q10 _ q86 q87
                    have q97 := Tropic.spot_intro q7 q19 18 (Tropic.Op.sub q7 q3 q11) 21 rfl rfl
                    have q98 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q3 q11) (@chainLog_def _))
                    have q102 := fun (q95 : ¬Tropic.Promo q7 true q3 q11) => have q96 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q19 9 q11 21 rfl rfl) q95 :); have q99 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 21 9))) q96 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 18))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q97 q98) :); have q100 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q19 _ q3 _
                      (@Tropic.Lin.radd q7 q19 _ _ (@Tropic.spot_intro q7 q19 18 _ 21 rfl rfl) q11 _ (Tropic.spot_intro q7 q19 9 q11 21 rfl rfl) q3 _ (Tropic.spot_intro q7 q19 17 q3 21 rfl rfl) (@Tropic.Op.subRow q7 q3 q11))) _ q99 :);
                      (Tropic.Lin.finish q7 q19 true q3 true (Tropic.Pack.spot (Nat.pow 21 17)) (Tropic.spot_intro q7 q19 17 q3 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 18))
                         (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 17)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                         (Nat.pow 21 18))))) q100 0 (@Tropic.checked q7 q19 _ 21 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q7 q37 q3) (@And.left _ _ (@logQ_large _))) :)
                    have q103 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q102)
                    have q106 := fun (q104 : Tropic.Good q7 false false q3) => @Iff.mp (0 < q3) (¬Tropic.Good q7 true true q3) (Tropic.Op.ltNot q7 q37 q3) (@And.left _ _ (@logQ_large _)) (Tropic.Step.of_zero q7 q3 true q104)
                    have q107 := Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q7 q19 17 q3 21 rfl rfl) _ _ (Tropic.spot_intro q7 q19 9 q11 21 rfl rfl) q103 q106 q78
                    have q119 := fun (q117 : ¬Tropic.Good q7 true false (Tropic.Op.sub q7 (q4 + 1) q17)) => Iff.mp (Tropic.Op.ltNot q7 q17 (q4 + 1)) (@And.right _ _ (@ln_Slack_bound i)) (@Iff.mpr _ _ (@Tropic.Op.leSub q7 _ q17)
                      (@Tropic.Step.sign_cover q7 _ q117))
                    have q120 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (@Tropic.spot_intro q7 q19 15 _ 21 rfl rfl) (Classical.byContradiction q119)
                    have q121 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11))) (@Tropic.Lin.ofGood q7 q19 _ q17 _ _ _ q24 q25) (Tropic.Pack.spot (Nat.pow 21 15)) q120
                    have q126 := fun (q124 : ¬Tropic.Good q7 true false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q7 true true q16) (Tropic.Op.ltNot q7 q37 q16) (@And.left _ _ (@logQ_large _)) (Tropic.Step.sign_cover _ _ q124)
                    have q129 := fun (q127 : ¬Tropic.Good q7 true false q15) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q29) (@Iff.mp _ _ (@Tropic.Step.inv_good q7 q14 q15 rfl _ _) (@Tropic.Step.sign_cover q7 q15 q127))
                    have q130 := Tropic.Step.prod_sign q7 q16 q15 q17 (Tropic.Op.divRow q7 q16 q14) false false (Classical.byContradiction q126) (Classical.byContradiction q129)
                    have q132 := fun (q123 : Tropic.Good q7 true true q17) => Tropic.Step.prod_nz q7 q16 q15 q17 (Tropic.Op.divRow q7 q16 q14) q39 q42 (Tropic.Step.sign_zero _ _ q130 q123)
                    have q138 := Tropic.checked q7 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) 2) (Tropic.Pack.plus (Tropic.Pack.spot
                      (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 21 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2))
                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))))))) 21 rfl rfl
                    have q140 := Tropic.Mag.marked _ _ _ _ _ q62 (@Tropic.Mag.rightMark q7 q12 _ _ (@Tropic.Mag.rootMark q7 q12))
                    have q141 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q12 _ q20) _ q140
                    have q142 := Tropic.Mag.plus _ _ _ _ q141 _ (@Tropic.Mag.plus q7 q19 q12 _ (@Tropic.Mag.weak q7 q19 q12 q31 _ _ q66 _ _ q62 (Tropic.Step.cost_lb q7 (chainLog 0)) (Tropic.Step.cmp_link _ q31 _ _ q74 q77)
                      (Tropic.Mag.twoMark q7 q12)) _ (@Tropic.Mag.weak q7 q19 q12 q31 q18 _ (Tropic.spot_intro q7 q19 6 q18 21 rfl rfl) _ _ q66 q74 q77 (Tropic.Mag.twoMark q7 q12)))
                    have q143 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q8 21 rfl rfl) _ _ (Tropic.spot_intro q7 q19 6 q18 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@And.right _ _ idx_growth))) q10 _ q142
                      (@Tropic.checked q7 q19 _ 21 rfl rfl)
                    have q144 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q7 q12 _ _ (@Tropic.Mag.rootMark q7 q12))
                    have q145 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q19 10 _ 21 rfl rfl) q144
                    have q146 := Tropic.Mag.plus _ _ _ _ q145 _ (@Tropic.Mag.weak q7 q19 q12 q31 q11 _ (Tropic.spot_intro q7 q19 9 q11 21 rfl rfl) _ _ (@Tropic.spot_intro q7 q19 10 _ 21 rfl rfl) (Tropic.Step.cost_lb q7 q11)
                      (Tropic.Step.cmp_z _ _ _ _ q83) (Tropic.Mag.twoMark q7 q12))
                    have q147 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q12 _ q20) _ q146
                    have q148 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q8 21 rfl rfl) _ _ (Tropic.spot_intro q7 q19 9 q11 21 rfl rfl) q83 q10 _ q147 q87
                    have q150 := fun (q1 : ¬Much 2 q3 q4) => have q90 := (fun (q89 : ¬Tropic.Cmp q7 q31 q4 q3) => q1 (@Iff.mpr _ _ (@Iff.refl _) q89) :); have q113 := (fun (q61 : Tropic.Promo q7 true q17 q4) =>
                      have q91 := (Tropic.Step.cmp_link _ q31 _ _ (Tropic.Step.promo_cmp _ _ _ _ q61) q43 :); have q92 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 13 q4 21 rfl rfl) _ _
                      (Tropic.spot_intro q7 q19 17 q3 21 rfl rfl) (Classical.byContradiction q90) q91 q78 :); have q93 := (Tropic.Mag.plus _ _ _ _ q92 _ (@Tropic.Mag.weak q7 q19 _ _ q14 _ (Tropic.spot_intro q7 q19 2 q14 21 rfl rfl) q8 _
                      (Tropic.spot_intro q7 q19 0 q8 21 rfl rfl) (@And.right _ _ (@idxpow i)) (Tropic.Step.cmp_link _ q31 _ _ q30 q10) (@Tropic.Mag.leftMark q7 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q63))) :);
                      have q94 := (Tropic.Mag.plus _ _ _ _ q93 _ (@Tropic.Mag.plus q7 q19 _ _ (@Tropic.Mag.ofUnit q7 q19 _ _ q34) _ (@Tropic.Mag.ofUnit q7 q19 _ _ (Tropic.Mag.negUnit _ _ _ q44))) :);
                      have q108 := (Tropic.Mag.plus _ _ _ _ q107 _ (@Tropic.Mag.weak q7 q19 _ q31 q17 _ (Tropic.spot_intro q7 q19 5 q17 21 rfl rfl) q4 _ (Tropic.spot_intro q7 q19 13 q4 21 rfl rfl)
                      (Tropic.Step.promo_cmp _ _ _ _ q61) q43 q78) :); have q109 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 q19 _ q31 q13 _ (Tropic.spot_intro q7 q19 1 q13 21 rfl rfl) q16 _ (Tropic.spot_intro q7 q19 4 q16 21 rfl rfl)
                      (Classical.byContradiction q55) (Tropic.Step.cmp_z _ _ _ _ q53) q78) _ q108 :); have q110 := (Tropic.Mag.plus _ _ _ _ q94 _ (Tropic.Mag.plus _ _ _ _ q85 _ q109) :); have q111 := (Tropic.Mag.forceOut _ _ _ _ _ _
                      (Tropic.spot_intro q7 q19 0 q8 21 rfl rfl) _ _ (Tropic.spot_intro q7 q19 1 q13 21 rfl rfl) q53 q10 _ q110 (@Tropic.checked q7 q19 _ 21 rfl rfl) :); have q112 := (Tropic.Mag.joinOut _ _ _ _
                      (Tropic.Mag.joinOut _ _ _ _ q81 q88) q111 :); (Tropic.Mag.finish _ _ q112 :) :); have q114 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q19 13 q4 21 rfl rfl) q113 :);
                      have q115 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q17 _ q60) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13))) q114 :); have q134 := (fun (q57 : ¬Tropic.Cmp q7 q31 q17 q14) =>
                      have q116 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q19 2 q14 21 rfl rfl) q57 :); have q122 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))) q116 _ q121 :);
                      (Tropic.Lin.finish q7 q19 true q17 true (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.spot_intro q7 q19 5 q17 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                      (Tropic.Pack.spot (Nat.pow 21 11)) (Tropic.Pack.spot (Nat.pow 21 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 13))
                      (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 14)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 15)) (Tropic.Pack.spot (Nat.pow 21 5)))
                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 14))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))) (Tropic.Pack.plus
                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11))) (Tropic.Pack.spot (Nat.pow 21 15))))) (Tropic.Lin.plus _ _ _ _ _ q115 _ q122) 0 (@Tropic.checked q7 q19 _ 21 rfl rfl) q132 :) :);
                      have q135 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 5 q17 21 rfl rfl) _ _ (Tropic.spot_intro q7 q19 2 q14 21 rfl rfl) (Classical.byContradiction q134) q43 (Tropic.Mag.twoMark q7 q12) :);
                      have q136 := (Tropic.Mag.plus _ _ _ _ q45 _ (Tropic.Mag.plus _ _ _ _ q56 _ q135) :); have q137 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q21 _ q35) _ q136 :); have q139 := (Tropic.Mag.forceOut _ _ _ _ _ _
                      (Tropic.spot_intro q7 q19 0 q8 21 rfl rfl) _ _ (Tropic.spot_intro q7 q19 1 q13 21 rfl rfl) q53 q10 _ q137 q138 :); have q149 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q139 q143) q148 :);
                      (Tropic.Mag.finish _ _ q149 :)
                    exact Classical.byContradiction q150)

theorem Slack_zero : Slack 0 = Q 510000000 := by
  simp [Slack, SlackN, Slackbits, Q, QN]
  congr 1
  (suffices q0 : ∀ (capture : ℕ), capture / 1 = capture from (by
      set_option backward.isDefEq.respectTransparency false in
      have q4 := @instDivHy._proof_1 ℕ Nat.instDiv (Qbits 510000000) 1
      have q10 := fun (q1 : ShelfModel.Stage) => have q8 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (Qbits 510000000) q2) => have q5 := (Transfer.Prog.rep_read _ _ _ _ _ q4 _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _
        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3) (@Transfer.tr_std q1 ℕ _)) :); have q7 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q5 q3) (fun (q6 : ShelfModel.Sample) => q0
        (q2 q6)) :); (Transfer.doneBase q1 _ q7 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q8 :)
      exact Transfer.doneClose _ _ q10); intro capture); simp

set_option maxHeartbeats 4000000 in
theorem ln_Slack_gap {i j : ℕ} (h : i < j) :
    hlog (Slack j) ≺ hlog (Slack i) := by
  have g : (idx : ℝˢ)^i * (idx : ℝˢ) ≤ (idx : ℝˢ)^j := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by (set_option backward.isDefEq.respectTransparency false in
                                 have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                 have q4 := Tropic.Op.subRow q3 (Tropic.Step.one q3) (hnatCast idx)
                                 have q5 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (Tropic.Step.one q3) (hnatCast idx)) (Tropic.fork q3 1 (fun h => hnatCast idx) fun h =>
                                   Tropic.Step.one q3) }) 0 (Tropic.Op.sub q3 (Tropic.Step.one q3) (hnatCast idx)) 7 rfl rfl
                                 have q6 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (Tropic.Step.one q3) (hnatCast idx)) (Tropic.fork q3 1 (fun h => hnatCast idx) fun h =>
                                   Tropic.Step.one q3) }) 1 (hnatCast idx) 7 rfl rfl
                                 have q7 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (Tropic.Step.one q3) (hnatCast idx)) (Tropic.fork q3 1 (fun h => hnatCast idx) fun h =>
                                   Tropic.Step.one q3) }) 2 (Tropic.Step.one q3) 7 rfl rfl
                                 have q8 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 q4)
                                 have q9 := Tropic.Lin.ofSmall _ _ true _ true _ _ q7 (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ idx_growth)))
                                 have q17 := fun (q1 : @Not (@LE.le (Hy ℝ) _ 1 (hnatCast idx))) => have q12 := (fun (q10 : ¬Tropic.Good q3 true false (Tropic.Op.sub q3 (Tropic.Step.one q3) (hnatCast idx))) => q1 (@Iff.mpr _ _
                                   (@Tropic.Op.leSub q3 _ _) (@Tropic.Step.sign_cover q3 _ q10)) :); have q13 := (Tropic.Lin.ofGood _ _ _ (hnatCast idx) _ _ _ q5 (Classical.byContradiction q12) :); have q14 := (Tropic.Lin.plus _ _ _ _
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q9 (Tropic.Pack.spot (Nat.pow 7 0)) q13 :); have q15 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true (hnatCast idx) _ q8) _ q14 :);
                                   (Tropic.Lin.finish q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (Tropic.Step.one q3) (hnatCast idx)) (Tropic.fork q3 1 (fun h => hnatCast idx) fun h => Tropic.Step.one q3) }) true
                                      (hnatCast idx) true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
                                      (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.spot (Nat.pow 7 0)))) q15 0
                                      (@Tropic.checked q3 _ _ 7 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q3 _ _) (@And.left _ _ idx_growth)) :)
                                 exact Classical.byContradiction q17)) h
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := hlog (Slack j)
   let q4 := hlog (Slack i)
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   let q8 := Tropic.Step.one q7
   have q10 := fun (q5 : Tropic.Good q7 false false q8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q5)
   let q11 : (Hy ℝ) := hnatCast idx
   let q12 := Tropic.Mag.join q7 (chainLog 0) q11
   let q13 := chainLog 510000000
   let q14 := q11 ^ i
   let q15 := Tropic.Op.inv q7 q14
   let q16 := hlog (Q 510000000)
   let q17 := q16 / q14
   let q18 := hlog (Q 0)
   let q19 := q14 * q11
   let q20 := q11 ^ j
   let q21 := q16 / q20
   let q22 := Tropic.Op.sub q7 (q3 + 1) q21
   let q23 : (Tropic.Basis q7) := { base := 25, env := Tropic.fork q7 11 (Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q8) (Tropic.fork q7 1 (fun h => q13) fun h => q14)) (Tropic.fork q7 3 (fun h => q15) (Tropic.fork q7 4
                                      (fun h => q16) fun h => q17))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => q18) (Tropic.fork q7 7 (fun h => Tropic.Step.cost q7 (chainLog 0)) fun h => chainLog 0)) (Tropic.fork q7 9 (fun h =>
                                      Tropic.Op.sub q7 q8 q14) (Tropic.fork q7 10 (fun h => Tropic.Op.sub q7 q16 q13) fun h => q4)))) (Tropic.fork q7 17 (Tropic.fork q7 14 (Tropic.fork q7 12 (fun h => q4 + 1) (Tropic.fork q7 13 (fun h =>
     Tropic.Op.sub q7 (q4 + 1) q17) fun h => Tropic.Op.sub q7 q19 q20)) (Tropic.fork q7 15 (fun h => q20) (Tropic.fork q7 16 (fun h => q19) fun h => Tropic.Op.sub q7 q18 (chainLog 0)))) (Tropic.fork q7 20 (Tropic.fork q7 18 (fun h => q3)
     (Tropic.fork q7 19 (fun h => q11) fun h => Tropic.Op.inv q7 q20)) (Tropic.fork q7 22 (Tropic.fork q7 21 (fun h => q21) fun h => q3 + 1) (Tropic.fork q7 23 (fun h => q22) fun h => Tropic.Op.sub q7 q3 q21)))) }
   have q24 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q23 0 q8 25 rfl rfl)
   have q25 := Tropic.Mag.ofUnit _ _ q12 _ (Tropic.Mag.negUnit _ _ _ q24)
   have q28 := Tropic.spot_intro q7 q23 9 (Tropic.Op.sub q7 q8 q14) 25 rfl rfl
   have q29 := @Iff.mp (1 ≤ q14) (Tropic.Good q7 true true (Tropic.Op.sub q7 q8 q14)) (Tropic.Op.leSub q7 q8 q14) (@And.left _ _ (@idxpow i))
   have q33 := fun (q26 : ¬Tropic.Promo q7 true q8 q14) => have q27 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q23 2 q14 25 rfl rfl) q26 :); have q30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 2))) q27 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q28 q29) :); have q31 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q23 _ q8 _ (@Tropic.Lin.radd q7 q23 _ _
     (@Tropic.spot_intro q7 q23 9 _ 25 rfl rfl) q14 _ (Tropic.spot_intro q7 q23 2 q14 25 rfl rfl) q8 _ (Tropic.spot_intro q7 q23 0 q8 25 rfl rfl) (@Tropic.Op.subRow q7 q8 q14))) _ q30 :);
     (Tropic.Lin.finish q7 q23 true q8 true (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.spot_intro q7 q23 0 q8 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot
        (Nat.pow 25 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))) q31 0
        (@Tropic.checked q7 q23 _ 25 rfl rfl) (Tropic.Step.pos_one q7) :)
   have q34 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q33)
   let q35 := Tropic.Step.two q7
   have q36 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q7 q12)
   have q37 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q23 2 q14 25 rfl rfl) _ _ (Tropic.spot_intro q7 q23 0 q8 25 rfl rfl) (@And.right _ _ (@idxpow i)) (Tropic.Step.cmp_link _ q35 _ _ q34 q10) q36
   have q38 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q7 q23 2 q14 25 rfl rfl) _ _ (Tropic.spot_intro q7 q23 3 q15 25 rfl rfl) rfl (Tropic.Step.cmp_link _ q35 _ _ q34 q10)
   have q39 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q37 2) _ (Tropic.Mag.ofUnit _ _ q12 _ q38)
   let q41 := Tropic.Step.zero q7
   have q43 := fun (q40 : Tropic.Good q7 false false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q7 true true q16) (Tropic.Op.ltNot q7 q41 q16) (@And.left _ _ (@logQ_large _)) (Tropic.Step.of_zero q7 q16 true q40)
   have q46 := fun (q44 : Tropic.Good q7 false false q15) => Tropic.Step.cmp_link _ q35 _ _ q34 q10 (@Iff.mp _ _ (@Tropic.Step.inv_good q7 q14 q15 rfl _ _) q44)
   have q47 := Tropic.Step.prod_nz q7 q16 q15 q17 (Tropic.Op.divRow q7 q16 q14) q43 q46
   have q48 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q23 4 q16 25 rfl rfl) _ _ (Tropic.spot_intro q7 q23 3 q15 25 rfl rfl) _ _ (Tropic.spot_intro q7 q23 5 q17 25 rfl rfl) (Tropic.Op.divRow q7 q16 q14) q47
   have q49 := Tropic.Mag.ofUnit _ _ q12 _ (Tropic.Mag.negUnit _ _ _ q48)
   have q51 := Tropic.Lin.ofZero _ _ false q13 _ (@Tropic.Lin.rzNeg q7 q23 _ (@Tropic.Lin.radd q7 q23 _ _ (@Tropic.spot_intro q7 q23 10 _ 25 rfl rfl) q13 _ (Tropic.spot_intro q7 q23 1 q13 25 rfl rfl) q16 _
     (Tropic.spot_intro q7 q23 4 q16 25 rfl rfl) (@Tropic.Op.subRow q7 q16 q13)))
   have q53 := Tropic.spot_intro q7 q23 10 (Tropic.Op.sub q7 q16 q13) 25 rfl rfl
   have q54 := @Iff.mp _ (Tropic.Good q7 false false (Tropic.Op.sub q7 q16 q13)) (Tropic.Op.eqSub q7 q16 q13) (chainLog_def 510000000)
   have q56 := @Nat.le_of_ble_eq_true (Nat.succ 0) 510000000 rfl
   have q57 := @Iff.mp _ (¬Tropic.Cmp q7 (chainLog 0) q13 q8) (@Iff.refl _) (chainLog_gap q56)
   have q59 := fun (q50 : ¬Tropic.Cmp q7 q35 q13 q16) => have q52 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q23 4 q16 25 rfl rfl) q50 :); have q55 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 4))) q52 (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q53 q54) :);
     (Tropic.Lin.finish q7 q23 false q13 true (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.spot_intro q7 q23 1 q13 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10))
        (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.spot (Nat.pow 25 10))))
        (Tropic.Lin.plus _ _ _ _ _ q51 _ q55) 0 (@Tropic.checked q7 q23 _ 25 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q57) :)
   have q60 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q23 1 q13 25 rfl rfl) _ _ (Tropic.spot_intro q7 q23 4 q16 25 rfl rfl) (Classical.byContradiction q59) (Tropic.Step.cmp_z _ _ _ _ q57) (Tropic.Mag.twoMark q7 q12)
   have q62 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q23 11 q4 25 rfl rfl) _ _ (Tropic.spot_intro q7 q23 0 q8 25 rfl rfl) _ _ (Tropic.spot_intro q7 q23 12 (q4 + 1) 25 rfl rfl) rfl
   have q63 := Tropic.Lin.rzPlus _ _ _ q62 _ (@Tropic.Lin.rzNeg q7 q23 _ (@Tropic.Lin.radd q7 q23 _ _ (@Tropic.spot_intro q7 q23 13 _ 25 rfl rfl) q17 _ (Tropic.spot_intro q7 q23 5 q17 25 rfl rfl) _ _ (Tropic.spot_intro q7 q23 12
     (q4 + 1) 25 rfl rfl) (@Tropic.Op.subRow q7 _ q17)))
   have q64 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q23 _ _ q28 q14 _ (Tropic.spot_intro q7 q23 2 q14 25 rfl rfl) q8 _ (Tropic.spot_intro q7 q23 0 q8 25 rfl rfl) (@Tropic.Op.subRow q7 q8 q14)) _ q63
   have q73 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q23 18 q3 25 rfl rfl) _ _ (Tropic.spot_intro q7 q23 0 q8 25 rfl rfl) _ _ (Tropic.spot_intro q7 q23 22 (q3 + 1) 25 rfl rfl) rfl
   have q74 := Tropic.Lin.rzPlus _ _ _ q73 _ (@Tropic.Lin.rzNeg q7 q23 _ (@Tropic.Lin.radd q7 q23 q22 _ (Tropic.spot_intro q7 q23 23 q22 25 rfl rfl) q21 _ (@Tropic.spot_intro q7 q23 21 q21 25 rfl rfl) _ _ (Tropic.spot_intro q7 q23 22
     (q3 + 1) 25 rfl rfl) (@Tropic.Op.subRow q7 _ q21)))
   have q78 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q7 q12)
   have q79 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q23 7 _ 25 rfl rfl) q78
   have q80 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q12 _ q24) _ q79
   have q81 := Tropic.spot_intro q7 q23 8 (chainLog 0) 25 rfl rfl
   have q83 := Tropic.spot_intro q7 q23 17 (Tropic.Op.sub q7 q18 (chainLog 0)) 25 rfl rfl
   have q84 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q18 _) (@chainLog_def _))
   have q88 := fun (q82 : ¬Tropic.Promo q7 true q18 (chainLog 0)) => have q85 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q81 q82) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 17))) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q83 q84) :); have q86 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q23 _ q18 _ (@Tropic.Lin.radd q7 q23 _ _ (@Tropic.spot_intro q7 q23 17 _ 25 rfl rfl) _ _ q81 q18 _
     (Tropic.spot_intro q7 q23 6 q18 25 rfl rfl) (@Tropic.Op.subRow q7 q18 _))) _ q85 :); (Tropic.Lin.finish q7 q23 true q18 true (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.spot_intro q7 q23 6 q18 25 rfl rfl) (Tropic.Pack.plus
                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 17)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 25 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 25 17))))) q86 0 (@Tropic.checked q7 q23 _ 25 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q7 q41 q18) (@And.left _ _ (@logQ_large _))) :)
   have q89 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q88)
   have q92 := fun (q90 : Tropic.Good q7 false false q18) => @Iff.mp (0 < q18) (¬Tropic.Good q7 true true q18) (Tropic.Op.ltNot q7 q41 q18) (@And.left _ _ (@logQ_large _)) (Tropic.Step.of_zero q7 q18 true q90)
   have q93 := Tropic.Mag.weak _ _ _ q35 _ _ q81 _ _ (@Tropic.spot_intro q7 q23 7 _ 25 rfl rfl) (Tropic.Step.cost_lb q7 (chainLog 0)) (Tropic.Step.cmp_link _ q35 _ _ q89 q92) (Tropic.Mag.twoMark q7 q12)
   have q94 := Tropic.Mag.weak _ _ _ q35 _ _ (Tropic.spot_intro q7 q23 6 q18 25 rfl rfl) _ _ q81 q89 q92 (Tropic.Mag.twoMark q7 q12)
   have q95 := Tropic.Mag.plus _ _ _ _ q80 _ (Tropic.Mag.plus _ _ _ _ q93 _ q94)
   have q96 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q23 0 q8 25 rfl rfl) _ _ (Tropic.spot_intro q7 q23 6 q18 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@And.right _ _ idx_growth))) q10 _ q95
     (@Tropic.checked q7 q23 _ 25 rfl rfl)
   have q104 := fun (q102 : Tropic.Good q7 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q7 true true q11) (Tropic.Op.ltNot q7 q41 q11) (@And.left _ _ idx_growth) (Tropic.Step.of_zero q7 q11 true q102)
   have q105 := Tropic.Step.prod_nz q7 q14 q11 q19 rfl (Tropic.Step.cmp_link _ q35 _ _ q34 q10) q104
   have q106 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q23 2 q14 25 rfl rfl) _ _ (Tropic.spot_intro q7 q23 19 q11 25 rfl rfl) _ _ (Tropic.spot_intro q7 q23 16 q19 25 rfl rfl) rfl q105
   have q107 := Tropic.Mag.ofUnit _ _ q35 _ (Tropic.Mag.negUnit _ _ _ q106)
   have q108 := Tropic.Mag.plus _ _ _ _ q107 _ (@Tropic.Mag.plus q7 q23 q35 _ (@Tropic.Mag.ofUnit q7 q23 q35 _ q38) _ (@Tropic.Mag.ofUnit q7 q23 q35 _ (Tropic.Mag.negUnit _ _ _ q48)))
   have q112 := Tropic.spot_intro q7 q23 14 (Tropic.Op.sub q7 q19 q20) 25 rfl rfl
   have q113 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q19 q20)) (Tropic.Op.leSub q7 q19 q20) g
   have q119 := fun (q117 : ¬Tropic.Good q7 true false q15) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q33) (@Iff.mp _ _ (@Tropic.Step.inv_good q7 q14 q15 rfl _ _) (@Tropic.Step.sign_cover q7 q15 q117))
   have q120 := Iff.mp (Tropic.Step.inv_good q7 q14 q15 rfl true false) (Classical.byContradiction q119)
   have q123 := fun (q121 : ¬Tropic.Good q7 true false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q7 true true q11) (Tropic.Op.ltNot q7 q41 q11) (@And.left _ _ idx_growth) (Tropic.Step.sign_cover _ _ q121)
   have q124 := Tropic.Step.prod_sign q7 q14 q11 q19 rfl false false q120 (Classical.byContradiction q123)
   have q126 := fun (q116 : Tropic.Good q7 true true q19) => Tropic.Step.prod_nz q7 q14 q11 q19 rfl (Tropic.Step.cmp_link _ q35 _ _ q34 q10) q104 (Tropic.Step.sign_zero _ _ q124 q116)
   have q128 := fun (q110 : ¬Tropic.Promo q7 true q19 q20) => have q111 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q23 15 q20 25 rfl rfl) q110 :); have q114 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 15))) q111 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 14))) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q112 q113) :); have q115 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q23 _ q19 _ (@Tropic.Lin.radd q7 q23 _ _
     (@Tropic.spot_intro q7 q23 14 _ 25 rfl rfl) q20 _ (Tropic.spot_intro q7 q23 15 q20 25 rfl rfl) q19 _ (Tropic.spot_intro q7 q23 16 q19 25 rfl rfl) (@Tropic.Op.subRow q7 q19 q20))) _ q114 :);
     (Tropic.Lin.finish q7 q23 true q19 true (Tropic.Pack.spot (Nat.pow 25 16)) (Tropic.spot_intro q7 q23 16 q19 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 14)) (Tropic.Pack.spot
        (Nat.pow 25 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 16)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 14))))) q115 0
        (@Tropic.checked q7 q23 _ 25 rfl rfl) q126 :)
   have q129 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q128)
   have q130 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q7 q23 15 q20 25 rfl rfl) _ _ (@Tropic.spot_intro q7 q23 20 _ 25 rfl rfl) rfl (Tropic.Step.cmp_link _ q35 _ _ q129 q105)
   have q131 := Tropic.Mag.ofUnit _ _ q35 _ (Tropic.Mag.negUnit _ _ _ q130)
   have q134 := fun (q132 : Tropic.Good q7 false false (Tropic.Op.inv q7 q20)) => Tropic.Step.cmp_link _ q35 _ _ q129 q105 (@Iff.mp _ _ (@Tropic.Step.inv_good q7 q20 _ rfl _ _) q132)
   have q135 := Tropic.Step.prod_nz q7 q16 (Tropic.Op.inv q7 q20) q21 (Tropic.Op.divRow q7 q16 q20) q43 q134
   have q136 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q23 4 q16 25 rfl rfl) _ _ (@Tropic.spot_intro q7 q23 20 _ 25 rfl rfl) _ _ (Tropic.spot_intro q7 q23 21 q21 25 rfl rfl) (Tropic.Op.divRow q7 q16 q20) q135
   have q137 := Tropic.Mag.plus _ _ _ _ q131 _ (Tropic.Mag.ofUnit _ _ q35 _ q136)
   have q141 := @Iff.mp _ (¬Tropic.Cmp q7 q35 q11 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ idx_growth))
   have q142 := Tropic.checked q7 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 25 0)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 18)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2))
     (Tropic.Pack.spot (Nat.pow 25 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 16))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 25 15)) (Tropic.Pack.spot (Nat.pow 25 20)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot (Nat.pow 25 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 21))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 16))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 21)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 18))))))))) 25 rfl rfl
   have q153 := Tropic.Lin.ofZero _ _ true q22 _ (@Tropic.Lin.rzPlus q7 q23 _ (@Tropic.Lin.radd q7 q23 _ _ (@Tropic.spot_intro q7 q23 24 _ 25 rfl rfl) q21 _ (Tropic.spot_intro q7 q23 21 q21 25 rfl rfl) q3 _
     (Tropic.spot_intro q7 q23 18 q3 25 rfl rfl) (@Tropic.Op.subRow q7 q3 q21)) _ q74)
   have q155 := Tropic.spot_intro q7 q23 24 (Tropic.Op.sub q7 q3 q21) 25 rfl rfl
   have q156 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q3 q21)) (Tropic.Op.leSub q7 q3 q21) (@And.left _ _ (@ln_Slack_bound j))
   have q160 := fun (q158 : Tropic.Good q7 true true q22) => Iff.mp (Tropic.Op.ltNot q7 q21 (q3 + 1)) (@And.right _ _ (@ln_Slack_bound j)) (@Iff.mpr _ _ (@Tropic.Op.leSub q7 _ q21) q158)
   have q162 := fun (q152 : ¬Tropic.Cmp q7 q35 q22 q8) => have q154 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q23 0 q8 25 rfl rfl) q152 :); have q157 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 0))) q154 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 24))) (Tropic.Lin.ofGood _ _ _ q22 _ _ _ q155 q156) :);
     (Tropic.Lin.finish q7 q23 true q22 true (Tropic.Pack.spot (Nat.pow 25 23)) (Tropic.spot_intro q7 q23 23 q22 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 24))
        (Tropic.Pack.spot (Nat.pow 25 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 18)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 18)) (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 25 22)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 23)) (Tropic.Pack.spot (Nat.pow 25 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 22)))))))
        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 24))))) (Tropic.Lin.plus _ _ _ _ _ q153 _ q157) 0 (@Tropic.checked q7 q23 _ 25 rfl rfl) q160 :)
   have q166 := fun (q163 : Tropic.Good q7 false false q22) => have q164 := (@Iff.mpr _ (Tropic.Good q7 true true q22) (Tropic.Op.leSub q7 (q3 + 1) q21) (Tropic.Step.of_zero _ _ true q163) :);
     (Iff.mp (Tropic.Op.ltNot q7 q21 (q3 + 1)) (And.right (ln_Slack_bound j)) q164 :)
   have q167 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q23 23 q22 25 rfl rfl) _ _ (Tropic.spot_intro q7 q23 0 q8 25 rfl rfl) (Classical.byContradiction q162) q166 (Tropic.Mag.twoMark q7 q12)
   have q178 := fun (q176 : ¬Tropic.Good q7 true false (Tropic.Op.sub q7 (q4 + 1) q17)) => Iff.mp (Tropic.Op.ltNot q7 q17 (q4 + 1)) (@And.right _ _ (@ln_Slack_bound i)) (@Iff.mpr _ _ (@Tropic.Op.leSub q7 _ q17)
     (@Tropic.Step.sign_cover q7 _ q176))
   have q179 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (@Tropic.spot_intro q7 q23 13 _ 25 rfl rfl) (Classical.byContradiction q178)
   have q180 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))) (@Tropic.Lin.ofGood q7 q23 _ q17 _ _ _ q28 q29) (Tropic.Pack.spot (Nat.pow 25 13)) q179
   have q185 := fun (q183 : ¬Tropic.Good q7 true false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q7 true true q16) (Tropic.Op.ltNot q7 q41 q16) (@And.left _ _ (@logQ_large _)) (Tropic.Step.sign_cover _ _ q183)
   have q186 := Tropic.Step.prod_sign q7 q16 q15 q17 (Tropic.Op.divRow q7 q16 q14) false false (Classical.byContradiction q185) (Classical.byContradiction q119)
   have q188 := fun (q182 : Tropic.Good q7 true true q17) => Tropic.Step.prod_nz q7 q16 q15 q17 (Tropic.Op.divRow q7 q16 q14) q43 q46 (Tropic.Step.sign_zero _ _ q186 q182)
   have q194 := Tropic.checked q7 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 0))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot
     (Nat.pow 25 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))))))) 25 rfl rfl
   have q197 := fun (q1 : ¬Much 2 q3 q4) => have q67 := (fun (q66 : ¬Tropic.Cmp q7 q35 q4 q3) => q1 (@Iff.mpr _ _ (@Iff.refl _) q66) :); have q172 := (fun (q65 : Tropic.Promo q7 true q17 q4) => have q68 := (Tropic.Step.cmp_link _ q35 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q65) q47 :); have q69 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q23 11 q4 25 rfl rfl) _ _ (Tropic.spot_intro q7 q23 18 q3 25 rfl rfl) (Classical.byContradiction q67) q68
     (Tropic.Mag.twoMark q7 q12) :); have q70 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q25 _ q69) _ (@Tropic.Mag.plus q7 q23 q12 _ q37 _ (Tropic.Mag.ofUnit _ _ q12 _ q38)) :); have q71 := (Tropic.Mag.weak _ _ _ q35 _ _
     (Tropic.spot_intro q7 q23 5 q17 25 rfl rfl) _ _ (Tropic.spot_intro q7 q23 11 q4 25 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q65) q47 (Tropic.Mag.twoMark q7 q12) :); have q98 := (fun (q75 : Tropic.Cmp q7 q35 q3 q8) =>
     have q76 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q23 q12 _ q49 _ q60) _ (@Tropic.Mag.plus q7 q23 q12 _ q71 _ (@Tropic.Mag.weak q7 q23 q12 q35 q3 _ (Tropic.spot_intro q7 q23 18 q3 25 rfl rfl) q8 _
     (Tropic.spot_intro q7 q23 0 q8 25 rfl rfl) q75 (@Tropic.Step.cmp_link q7 q35 q4 q3 (Classical.byContradiction q67) q68) (Tropic.Mag.twoMark q7 q12))) :); have q77 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q7 q23 0 q8 25 rfl rfl) _ _ (Tropic.spot_intro q7 q23 1 q13 25 rfl rfl) q57 q10 _ (Tropic.Mag.plus _ _ _ _ q70 _ q76) (@Tropic.checked q7 q23 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q77 q96) :) :); have q99 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q23 0 q8 25 rfl rfl) q98 :); have q100 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q3 _ q74)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) q99 :); have q109 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q23 q35 _ (@Tropic.Mag.ofUnit q7 q23 q35 _ q24) _ (@Tropic.Mag.weak q7 q23 q35 q35 q4 _
     (Tropic.spot_intro q7 q23 11 q4 25 rfl rfl) q3 _ (Tropic.spot_intro q7 q23 18 q3 25 rfl rfl) (Classical.byContradiction q67) q68 (@Tropic.Mag.rootMark q7 q35))) _ q108 :); have q138 := (Tropic.Mag.weak _ _ _ q35 _ _
     (Tropic.spot_intro q7 q23 5 q17 25 rfl rfl) _ _ (Tropic.spot_intro q7 q23 11 q4 25 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q65) q47 (Tropic.Mag.rootMark q7 q35) :); have q144 := (fun (q101 : Tropic.Cmp q7 q35 q3 q21) =>
     have q139 := (Tropic.Mag.plus _ _ _ _ q138 _ (@Tropic.Mag.plus q7 q23 q35 _ (@Tropic.Mag.weak q7 q23 q35 q35 q19 _ (Tropic.spot_intro q7 q23 16 q19 25 rfl rfl) q20 _ (Tropic.spot_intro q7 q23 15 q20 25 rfl rfl) q129 q105
     (Tropic.Mag.rootMark q7 q35)) _ (@Tropic.Mag.weak q7 q23 q35 q35 q3 _ (Tropic.spot_intro q7 q23 18 q3 25 rfl rfl) q21 _ (Tropic.spot_intro q7 q23 21 q21 25 rfl rfl) q101 (@Tropic.Step.cmp_link q7 q35 q4 q3
     (Classical.byContradiction q67) q68) (Tropic.Mag.rootMark q7 q35))) :); have q140 := (Tropic.Mag.plus _ _ _ _ q109 _ (Tropic.Mag.plus _ _ _ _ q137 _ q139) :); have q143 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q7 q23 0 q8 25 rfl rfl) _ _ (Tropic.spot_intro q7 q23 19 q11 25 rfl rfl) q141 q10 _ q140 q142 :); (Tropic.Mag.finish _ _ q143 :) :); have q145 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q7 q23 21 q21 25 rfl rfl) q144 :); have q148 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q67) q68 :); have q150 := (fun (q72 : ¬Tropic.Cmp q7 q35 q3 q22) =>
     have q146 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q23 23 q22 25 rfl rfl) q72 :); have q147 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 21)) q145 (Tropic.Pack.spot (Nat.pow 25 23)) q146 :);
     (Tropic.Lin.finish q7 q23 false q3 false (Tropic.Pack.spot (Nat.pow 25 18)) (Tropic.spot_intro q7 q23 18 q3 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 25 18)) (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 22)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 23)) (Tropic.Pack.spot (Nat.pow 25 21)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 22)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 21)) (Tropic.Pack.spot (Nat.pow 25 23))))
     (Tropic.Lin.plus _ _ _ _ _ q100 _ q147) 0 (@Tropic.checked q7 q23 _ 25 rfl rfl) q148 :) :); have q151 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q23 18 q3 25 rfl rfl) _ _ (Tropic.spot_intro q7 q23 23 q22 25 rfl rfl)
     (Classical.byContradiction q150) q148 (Tropic.Mag.twoMark q7 q12) :); have q168 := (Tropic.Mag.plus _ _ _ _ q71 _ (Tropic.Mag.plus _ _ _ _ q151 _ q167) :); have q169 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q7 q23 q12 _ q49 _ q60) _ q168 :); have q170 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q23 0 q8 25 rfl rfl) _ _ (Tropic.spot_intro q7 q23 1 q13 25 rfl rfl) q57 q10 _
     (Tropic.Mag.plus _ _ _ _ q70 _ q169) (@Tropic.checked q7 q23 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q170 q96) :) :); have q173 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q7 q23 11 q4 25 rfl rfl) q172 :); have q174 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q17 _ q64) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))) q173 :); have q190 := (fun
     (q61 : ¬Tropic.Cmp q7 q35 q17 q14) => have q175 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q23 2 q14 25 rfl rfl) q61 :); have q181 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 2))) q175 _ q180 :); (Tropic.Lin.finish q7 q23 true q17 true (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.spot_intro q7 q23 5 q17 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11))
     (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 13)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 12))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 9))) (Tropic.Pack.spot (Nat.pow 25 13))))) (Tropic.Lin.plus _ _ _ _ _ q174 _ q181) 0 (@Tropic.checked q7 q23 _ 25 rfl rfl) q188 :) :); have q191 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q7 q23 5 q17 25 rfl rfl) _ _ (Tropic.spot_intro q7 q23 2 q14 25 rfl rfl) (Classical.byContradiction q190) q47 (Tropic.Mag.twoMark q7 q12) :); have q192 := (Tropic.Mag.plus _ _ _ _ q49 _
     (Tropic.Mag.plus _ _ _ _ q60 _ q191) :); have q193 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q25 _ q39) _ q192 :); have q195 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q23 0 q8 25 rfl rfl) _ _
     (Tropic.spot_intro q7 q23 1 q13 25 rfl rfl) q57 q10 _ q193 q194 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q195 q96) :)
   exact Classical.byContradiction q197)

set_option maxHeartbeats 4000000 in
theorem Slack_gap {i j : ℕ} (h : i < j) :
    1 ≺ₐ[Slack j] Slack i := by
  rw [← exp_ln_Slack, ← exp_ln_Slack i]
  apply hexp_gap _ _ _ _ (ln_Slack_gap h)
  · rw [exp_ln_Slack]; (set_option backward.isDefEq.respectTransparency false in
                        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                        let q3 := Slack j
                        have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                        let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                        let q7 := Tropic.Step.one q6
                        have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
                        let q11 := Tropic.Op.sub q6 2 q3
                        let q12 : (Tropic.Basis q6) := { base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => 2) fun h => q11) }
                        have q13 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q12 2 2 11 rfl rfl) _ _ (Tropic.spot_intro q6 q12 0 q7 11 rfl rfl) _ _ (Tropic.Op.castRow q6 2)
                        have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q12 3 q11 11 rfl rfl) _ _ (Tropic.spot_intro q6 q12 1 q3 11 rfl rfl) _ _ (Tropic.spot_intro q6 q12 2 2 11 rfl rfl) (Tropic.Op.subRow q6 2 q3)
                        have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ (Tropic.Lin.rzNeg _ _ _ q14)
                        have q28 := fun (q26 : Tropic.Good q6 false false q3) => @Iff.mp (0 < q3) (¬Tropic.Good q6 true true q3) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q3) (Slack_positive j) (Tropic.Step.of_zero q6 q3 true q26)
                        have q30 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 509999999) q3 q7) (@Iff.refl _) (Q_Slack_gap j)
                        have q31 := Tropic.checked q6 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) 11 rfl rfl
                        have q33 := fun (q1 : ¬2 ≤ q3) => have q20 := (fun (q18 : ¬Tropic.Good q6 true false q11) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q6 _ q3) (@Tropic.Step.sign_cover q6 q11 q18)) :);
                          have q21 := (Tropic.Lin.ofGood q6 q12 true q3 false q11 (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.spot_intro q6 q12 3 q11 11 rfl rfl) (Classical.byContradiction q20) :); have q25 := (fun (q10 : ¬Tropic.Cmp q6
                          (Tropic.Step.two q6) q3 q7) => have q16 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q12 0 q7 11 rfl rfl) q10 :); have q17 := (Tropic.Lin.times q6 q12 true q3 (Tropic.Pack.swap (Tropic.Pack.spot
                          (Nat.pow 11 0))) q16 2 :); have q22 := (Tropic.Lin.plus q6 q12 true q3 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) 2) q17 (Tropic.Pack.spot (Nat.pow 11 3)) q21 :);
                          have q23 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q3 _ q15) _ q22 :); (Tropic.Lin.finish q6 q12 true q3 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q6 _ 1 q3 11 rfl rfl)
                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 0)) 2))))
                          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.plus
                          (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) 2) (Tropic.Pack.spot (Nat.pow 11 3)))) q23 0 (@Tropic.checked q6 q12 _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 _ q3)
                          (@Slack_positive j)) :) :); have q29 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q12 1 q3 11 rfl rfl) _ _ (Tropic.spot_intro q6 q12 0 q7 11 rfl rfl) (Classical.byContradiction q25) q28
                          (Tropic.Mag.twoMark q6 (Q 509999999)) :); have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q12 0 q7 11 rfl rfl) _ _ (Tropic.spot_intro q6 q12 1 q3 11 rfl rfl) q30 q9 _ q29 q31 :);
                          (Tropic.Mag.finish _ _ q32 :)
                        exact Classical.byContradiction q33)
  · (set_option backward.isDefEq.respectTransparency false in
     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
     let q5 := Tropic.Step.one q4
     have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
     let q8 := Tropic.Mag.join q4 (hnatCast idx) (chainLog 0)
     let q9 := hlog (Q 0)
     let q10 := chainLog 510000000
     let q11 : (Hy ℝ) := hnatCast idx ^ i
     let q12 := Tropic.Op.inv q4 q11
     let q13 := hlog (Q 510000000)
     let q14 := q13 / q11
     let q15 : (Tropic.Basis q4) := { base := 15, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q9) fun h => Tropic.Step.cost q4 (chainLog 0))) (Tropic.fork q4 4 (Tropic.fork q4 3
                                        (fun h => chainLog 0) fun h => q10) (Tropic.fork q4 5 (fun h => q11) fun h => q12))) (Tropic.fork q4 10 (Tropic.fork q4 8 (Tropic.fork q4 7 (fun h => q13) fun h => q14) (Tropic.fork q4 9 (fun h =>
       Tropic.Op.sub q4 q9 (chainLog 0)) fun h => Tropic.Op.sub q4 q5 q11)) (Tropic.fork q4 12 (Tropic.fork q4 11 (fun h => Tropic.Op.sub q4 q13 q10) fun h => hlog (Slack i)) (Tropic.fork q4 13 (fun h => hlog (Slack i) + 1) fun h =>
       Tropic.Op.sub q4 (hlog (Slack i) + 1) q14))) }
     have q16 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q15 0 q5 15 rfl rfl)
     have q17 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q4 q8)
     have q18 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q15 2 _ 15 rfl rfl) q17
     have q19 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q8 _ q16) _ q18
     have q20 := Tropic.spot_intro q4 q15 3 (chainLog 0) 15 rfl rfl
     have q22 := Tropic.spot_intro q4 q15 9 (Tropic.Op.sub q4 q9 (chainLog 0)) 15 rfl rfl
     have q23 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q9 _) (@chainLog_def _))
     have q27 := fun (q21 : ¬Tropic.Promo q4 true q9 (chainLog 0)) => have q24 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q20 q21) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 15 9))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q22 q23) :); have q25 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q15 _ q9 _ (@Tropic.Lin.radd q4 q15 _ _ (@Tropic.spot_intro q4 q15 9 _ 15 rfl rfl) _ _ q20 q9 _
       (Tropic.spot_intro q4 q15 1 q9 15 rfl rfl) (@Tropic.Op.subRow q4 q9 _))) _ q24 :); (Tropic.Lin.finish q4 q15 true q9 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q4 q15 1 q9 15 rfl rfl) (Tropic.Pack.plus
                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 15 9))))) q25 0 (@Tropic.checked q4 q15 _ 15 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ q9) (@And.left _ _ (@logQ_large _))) :)
     have q28 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q27)
     let q30 := Tropic.Step.zero q4
     have q32 := fun (q29 : Tropic.Good q4 false false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q4 true true q9) (Tropic.Op.ltNot q4 q30 q9) (@And.left _ _ (@logQ_large _)) (Tropic.Step.of_zero q4 q9 true q29)
     let q33 := Tropic.Step.two q4
     have q34 := Tropic.Mag.weak _ _ _ q33 _ _ q20 _ _ (@Tropic.spot_intro q4 q15 2 _ 15 rfl rfl) (Tropic.Step.cost_lb q4 (chainLog 0)) (Tropic.Step.cmp_link _ q33 _ _ q28 q32) (Tropic.Mag.twoMark q4 q8)
     have q35 := Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q4 q15 1 q9 15 rfl rfl) _ _ q20 q28 q32 (Tropic.Mag.twoMark q4 q8)
     have q36 := Tropic.Mag.plus _ _ _ _ q19 _ (Tropic.Mag.plus _ _ _ _ q34 _ q35)
     have q37 := @Iff.mp _ (¬Tropic.Cmp q4 (hnatCast idx) q9 q5) (@Iff.refl _) (@And.right _ _ (@And.right _ _ idx_growth))
     have q38 := Tropic.checked q4 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))))) 15 rfl rfl
     have q39 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q5 15 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q9 15 rfl rfl) q37 q7 _ q36 q38
     have q40 := Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.negUnit _ _ _ q16)
     have q43 := Tropic.spot_intro q4 q15 10 (Tropic.Op.sub q4 q5 q11) 15 rfl rfl
     have q44 := @Iff.mp (1 ≤ q11) (Tropic.Good q4 true true (Tropic.Op.sub q4 q5 q11)) (Tropic.Op.leSub q4 q5 q11) (@And.left _ _ (@idxpow i))
     have q48 := fun (q41 : ¬Tropic.Promo q4 true q5 q11) => have q42 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q15 5 q11 15 rfl rfl) q41 :); have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 15 5))) q42 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q43 q44) :); have q46 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q15 _ q5 _ (@Tropic.Lin.radd q4 q15 _ _
       (@Tropic.spot_intro q4 q15 10 _ 15 rfl rfl) q11 _ (Tropic.spot_intro q4 q15 5 q11 15 rfl rfl) q5 _ (Tropic.spot_intro q4 q15 0 q5 15 rfl rfl) (@Tropic.Op.subRow q4 q5 q11))) _ q45 :);
       (Tropic.Lin.finish q4 q15 true q5 true (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.spot_intro q4 q15 0 q5 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.Pack.spot
          (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))))) q46 0
          (@Tropic.checked q4 q15 _ 15 rfl rfl) (Tropic.Step.pos_one q4) :)
     have q49 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q48)
     have q50 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q4 q8)
     have q51 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 5 q11 15 rfl rfl) _ _ (Tropic.spot_intro q4 q15 0 q5 15 rfl rfl) (@And.right _ _ (@idxpow i)) (Tropic.Step.cmp_link _ q33 _ _ q49 q7) q50
     have q52 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q4 q15 5 q11 15 rfl rfl) _ _ (Tropic.spot_intro q4 q15 6 q12 15 rfl rfl) rfl (Tropic.Step.cmp_link _ q33 _ _ q49 q7)
     have q53 := Tropic.Mag.plus _ _ _ _ q51 _ (Tropic.Mag.ofUnit _ _ q8 _ q52)
     have q56 := fun (q54 : Tropic.Good q4 false false q13) => @Iff.mp (0 < q13) (¬Tropic.Good q4 true true q13) (Tropic.Op.ltNot q4 q30 q13) (@And.left _ _ (@logQ_large _)) (Tropic.Step.of_zero q4 q13 true q54)
     have q59 := fun (q57 : Tropic.Good q4 false false q12) => Tropic.Step.cmp_link _ q33 _ _ q49 q7 (@Iff.mp _ _ (@Tropic.Step.inv_good q4 q11 q12 rfl _ _) q57)
     have q60 := Tropic.Step.prod_nz q4 q13 q12 q14 (Tropic.Op.divRow q4 q13 q11) q56 q59
     have q61 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q4 q15 7 q13 15 rfl rfl) _ _ (Tropic.spot_intro q4 q15 6 q12 15 rfl rfl) _ _ (Tropic.spot_intro q4 q15 8 q14 15 rfl rfl) (Tropic.Op.divRow q4 q13 q11) q60
     have q62 := Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.negUnit _ _ _ q61)
     have q64 := Tropic.Lin.ofZero _ _ false q10 _ (@Tropic.Lin.rzNeg q4 q15 _ (@Tropic.Lin.radd q4 q15 _ _ (@Tropic.spot_intro q4 q15 11 _ 15 rfl rfl) q10 _ (Tropic.spot_intro q4 q15 4 q10 15 rfl rfl) q13 _
       (Tropic.spot_intro q4 q15 7 q13 15 rfl rfl) (@Tropic.Op.subRow q4 q13 q10)))
     have q66 := Tropic.spot_intro q4 q15 11 (Tropic.Op.sub q4 q13 q10) 15 rfl rfl
     have q67 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 q13 q10)) (Tropic.Op.eqSub q4 q13 q10) (chainLog_def 510000000)
     have q69 := @Nat.le_of_ble_eq_true (Nat.succ 0) 510000000 rfl
     have q70 := @Iff.mp _ (¬Tropic.Cmp q4 (chainLog 0) q10 q5) (@Iff.refl _) (chainLog_gap q69)
     have q72 := fun (q63 : ¬Tropic.Cmp q4 q33 q10 q13) => have q65 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q15 7 q13 15 rfl rfl) q63 :); have q68 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 15 7))) q65 (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q66 q67) :);
       (Tropic.Lin.finish q4 q15 false q10 true (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.spot_intro q4 q15 4 q10 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 11))
          (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.spot (Nat.pow 15 11))))
          (Tropic.Lin.plus _ _ _ _ _ q64 _ q68) 0 (@Tropic.checked q4 q15 _ 15 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q70) :)
     have q73 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 4 q10 15 rfl rfl) _ _ (Tropic.spot_intro q4 q15 7 q13 15 rfl rfl) (Classical.byContradiction q72) (Tropic.Step.cmp_z _ _ _ _ q70) (Tropic.Mag.twoMark q4 q8)
     have q75 := Tropic.spot_intro q4 q15 12 (hlog (Slack i)) 15 rfl rfl
     have q76 := Tropic.spot_intro q4 q15 13 (hlog (Slack i) + 1) 15 rfl rfl
     have q77 := Tropic.Lin.radd _ _ _ _ q75 _ _ (Tropic.spot_intro q4 q15 0 q5 15 rfl rfl) _ _ q76 rfl
     have q78 := Tropic.Lin.rzPlus _ _ _ q77 _ (@Tropic.Lin.rzNeg q4 q15 _ (@Tropic.Lin.radd q4 q15 _ _ (@Tropic.spot_intro q4 q15 14 _ 15 rfl rfl) q14 _ (Tropic.spot_intro q4 q15 8 q14 15 rfl rfl) _ _ q76 (@Tropic.Op.subRow q4 _ q14)))
     have q87 := fun (q85 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 (hlog (Slack i) + 1) q14)) => Iff.mp (Tropic.Op.ltNot q4 q14 (hlog (Slack i) + 1)) (@And.right _ _ (@ln_Slack_bound i)) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ q14)
       (@Tropic.Step.sign_cover q4 _ q85))
     have q88 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q4 q15 14 _ 15 rfl rfl) (Classical.byContradiction q87)
     have q93 := fun (q91 : ¬Tropic.Good q4 true false q13) => @Iff.mp (0 < q13) (¬Tropic.Good q4 true true q13) (Tropic.Op.ltNot q4 q30 q13) (@And.left _ _ (@logQ_large _)) (Tropic.Step.sign_cover _ _ q91)
     have q96 := fun (q94 : ¬Tropic.Good q4 true false q12) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q48) (@Iff.mp _ _ (@Tropic.Step.inv_good q4 q11 q12 rfl _ _) (@Tropic.Step.sign_cover q4 q12 q94))
     have q97 := Tropic.Step.prod_sign q4 q13 q12 q14 (Tropic.Op.divRow q4 q13 q11) false false (Classical.byContradiction q93) (Classical.byContradiction q96)
     have q99 := fun (q90 : Tropic.Good q4 true true q14) => Tropic.Step.prod_nz q4 q13 q12 q14 (Tropic.Op.divRow q4 q13 q11) q56 q59 (Tropic.Step.sign_zero _ _ q97 q90)
     have q105 := Tropic.checked q4 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 15 0))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 6)))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))))))) 15 rfl rfl
     have q108 := fun (q1 : ¬0 < hlog (Slack i)) => have q83 := (fun (q81 : ¬Tropic.Good q4 true true (hlog (Slack i))) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q4 q30 _) q81) :); have q84 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q75
       (Classical.byContradiction q83) :); have q89 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) q84 (Tropic.Pack.spot (Nat.pow 15 14)) q88 :); have q101 := (fun (q74 : ¬Tropic.Cmp q4 q33 q14 q5) =>
       have q79 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q15 0 q5 15 rfl rfl) q74 :); have q80 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q78) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 15 0))) q79 :); (Tropic.Lin.finish q4 q15 true q14 true (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.spot_intro q4 q15 8 q14 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 14)) (Tropic.Pack.spot
       (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.spot
       (Nat.pow 15 14)))) (Tropic.Lin.plus _ _ _ _ _ q80 _ q89) 0 (@Tropic.checked q4 q15 _ 15 rfl rfl) q99 :) :); have q102 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 8 q14 15 rfl rfl) _ _
       (Tropic.spot_intro q4 q15 0 q5 15 rfl rfl) (Classical.byContradiction q101) q60 (Tropic.Mag.twoMark q4 q8) :); have q103 := (Tropic.Mag.plus _ _ _ _ q62 _ (Tropic.Mag.plus _ _ _ _ q73 _ q102) :); have q104 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.plus _ _ _ _ q40 _ q53) _ q103 :); have q106 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q5 15 rfl rfl) _ _ (Tropic.spot_intro q4 q15 4 q10 15 rfl rfl) q70 q7 _ q104 q105 :);
       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q39 q106) :)
     exact Classical.byContradiction q108)

theorem Slack_growth (i : ℕ) :
    0 < Slack i ∧ 1 ≺ₐ[Q 509999999] Slack i ∧
    Slack i ≤ Slack 0 ∧ Slack 0 = Q 510000000 := by
  refine ⟨Slack_positive i, Q_Slack_gap i, ?_, Slack_zero⟩
  rcases (Nat.zero_le i).eq_or_lt with h | h
  · rw [h]
  · (set_option backward.isDefEq.respectTransparency false in
     let q2 := Slack i
     let q3 := Slack 0
     have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
     let q7 := Tropic.Step.one q6
     have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
     let q10 := Tropic.Op.sub q6 q2 q3
     let q11 : (Tropic.Basis q6) := { base := 9, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q2) (Tropic.fork q6 3 (fun h => q2) fun h => q10)) }
     have q12 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q11 0 q7 9 rfl rfl)
     have q13 := Tropic.spot_intro q6 q11 2 (Tropic.Step.cost q6 q2) 9 rfl rfl
     have q14 := Tropic.Mag.marked q6 q11 q2 q2 (Tropic.Pack.spot (Nat.pow 9 2)) q13 (Tropic.Mag.rootMark q6 q2)
     have q15 := Tropic.Mag.ofUnit q6 q11 q2 (Tropic.Pack.spot (Nat.pow 9 0)) q12
     have q17 := Tropic.Lin.radd q6 q11 q10 (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.spot_intro q6 q11 4 q10 9 rfl rfl) q3 (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.spot_intro q6 q11 1 q3 9 rfl rfl) q2 (Tropic.Pack.spot (Nat.pow 9 3))
       (Tropic.spot_intro q6 q11 3 q2 9 rfl rfl) (Tropic.Op.subRow q6 q2 q3)
     have q18 := Tropic.Lin.rzNeg q6 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) q17
     have q31 := fun (q29 : Tropic.Good q6 false false q3) => @Iff.mp (0 < q3) (¬Tropic.Good q6 true true q3) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q3) (Slack_positive 0) (Tropic.Step.of_zero q6 q3 true q29)
     let q32 := Tropic.Step.two q6
     have q36 := @Iff.mp _ (¬Tropic.Cmp q6 q2 q3 q7) (@Iff.refl _) (Slack_gap h)
     have q37 := Tropic.checked q6 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
     have q39 := fun (q1 : ¬q2 ≤ q3) => have q22 := (fun (q20 : ¬Tropic.Good q6 true false q10) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q2 q3) (@Tropic.Step.sign_cover q6 q10 q20)) :); have q23 := (Tropic.Lin.ofGood _ _ _ q3 _ _ _
       (Tropic.spot_intro q6 q11 4 q10 9 rfl rfl) (Classical.byContradiction q22) :); have q27 := (fun (q16 : ¬Tropic.Promo q6 true q3 q2) => have q19 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q11 3 q2 9 rfl rfl) q16 :);
       have q24 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) q19 (Tropic.Pack.spot (Nat.pow 9 4)) q23 :); have q25 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q3 _ q18) _ q24 :);
       (Tropic.Lin.finish q6 q11 true q3 true (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.spot_intro q6 q11 1 q3 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4))
       (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.spot (Nat.pow 9 4)))) q25 0
       (@Tropic.checked q6 q11 _ 9 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 _ q3) (@Slack_positive _)) :) :); have q28 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q27) :); have q33 := (Tropic.Mag.weak _ _ _ q32 _ _
       (Tropic.spot_intro q6 q11 3 q2 9 rfl rfl) _ _ q13 (Tropic.Step.cost_lb q6 q2) (Tropic.Step.cmp_link _ q32 _ _ q28 q31) (Tropic.Mag.twoMark q6 q2) :); have q34 := (Tropic.Mag.weak _ _ _ q32 _ _
       (Tropic.spot_intro q6 q11 1 q3 9 rfl rfl) _ _ (Tropic.spot_intro q6 q11 3 q2 9 rfl rfl) q28 q31 (Tropic.Mag.twoMark q6 q2) :); have q35 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q15 _ q14) _
       (Tropic.Mag.plus _ _ _ _ q33 _ q34) :); have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q11 0 q7 9 rfl rfl) _ _ (Tropic.spot_intro q6 q11 1 q3 9 rfl rfl) q36 q9 _ q35 q37 :); (Tropic.Mag.finish _ _ q38 :)
     exact Classical.byContradiction q39)


theorem SlackN_cast (i : ℕ) :
    (SlackN i : ℝˢ) = Slack i := rfl

theorem Slack_below (i : ℕ) : BelowHorizon (Slack i) := by (set_option backward.isDefEq.respectTransparency false in
                                                            let q2 := Slack i
                                                            have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                            let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                            let q6 := Tropic.Step.one q5
                                                            let q9 := Tropic.Step.zero q5
                                                            have q11 := fun (q8 : Tropic.Good q5 false false horizonH) => @Iff.mp (0 < horizonH) (¬Tropic.Good q5 true true horizonH) (Tropic.Op.ltNot q5 q9 horizonH) (And.left horizon_inf)
                                                              (Tropic.Step.of_zero q5 horizonH true q8)
                                                            let q13 := Tropic.Step.cost q5 q2
                                                            let q14 := Slack 0
                                                            let q15 := Tropic.Op.sub q5 q2 q14
                                                            let q16 := Q 510000000
                                                            let q17 := Tropic.Op.sub q5 q14 q16
                                                            let q18 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q13) fun h => q6) (Tropic.fork q5 2 (fun h => horizonH) fun h =>
                                                                                               q15)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => q14) fun h => q2) (Tropic.fork q5 6 (fun h => q17) (Tropic.fork q5 7 (fun h => q16) fun h =>
                                                              Tropic.Step.cost q5 q16))) }
                                                            have q19 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q18 1 q6 11 rfl rfl)
                                                            have q20 := Tropic.Mag.ofUnit _ _ q16 _ (Tropic.Mag.negUnit _ _ _ q19)
                                                            let q22 := Tropic.Step.two q5
                                                            have q25 := fun (q23 : Tropic.Good q5 false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q5 true true q2) (Tropic.Op.ltNot q5 q9 q2) (@And.left _ _ (@Slack_growth i))
                                                              (Tropic.Step.of_zero q5 q2 true q23)
                                                            have q26 := Tropic.Step.cmp_link _ q22 _ _ (Tropic.Step.cost_lb q5 q2) q25
                                                            have q28 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q18 8 _ 11 rfl rfl) (Tropic.Mag.rootMark q5 q16)
                                                            have q29 := @Nat.le_of_ble_eq_true (Nat.succ 509999999) 510000000 rfl
                                                            have q30 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 509999999) q16 q6) (@Iff.refl _) (Q_gap q29)
                                                            have q31 := Tropic.spot_intro q5 q18 8 (Tropic.Step.cost q5 q16) 11 rfl rfl
                                                            have q32 := Tropic.Mag.weak _ _ _ q22 _ _ (Tropic.spot_intro q5 q18 7 q16 11 rfl rfl) _ _ q31 (Tropic.Step.cost_lb q5 q16) (Tropic.Step.cmp_z _ _ _ _ q30)
                                                              (Tropic.Mag.twoMark q5 q16)
                                                            have q34 := Tropic.Lin.ofZero _ _ true q2 _ (@Tropic.Lin.rzPlus q5 q18 _ (@Tropic.Lin.radd q5 q18 q15 _ (@Tropic.spot_intro q5 q18 3 q15 11 rfl rfl) q14 _
                                                              (@Tropic.spot_intro q5 q18 4 q14 11 rfl rfl) q2 _ (Tropic.spot_intro q5 q18 5 q2 11 rfl rfl) (@Tropic.Op.subRow q5 q2 q14)) _ (@Tropic.Lin.radd q5 q18 q17 _
                                                              (@Tropic.spot_intro q5 q18 6 q17 11 rfl rfl) q16 _ (Tropic.spot_intro q5 q18 7 q16 11 rfl rfl) q14 _ (@Tropic.spot_intro q5 q18 4 q14 11 rfl rfl) (@Tropic.Op.subRow q5 q14 q16)))
                                                            have q37 := And.left (@And.right _ _ (@And.right _ _ (@Slack_growth i)))
                                                            have q38 := @Iff.mp _ (Tropic.Good q5 true true q15) (Tropic.Op.leSub q5 q2 q14) q37
                                                            have q39 := Tropic.Lin.ofGood q5 q18 true q2 true q15 (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.spot_intro q5 q18 3 q15 11 rfl rfl) q38
                                                            have q40 := And.right (And.right (And.right (Slack_growth 0)))
                                                            have q41 := @Iff.mp _ (Tropic.Good q5 false false q17) (Tropic.Op.eqSub q5 q14 q16) q40
                                                            have q42 := Tropic.Lin.ofGood q5 q18 true q2 true q17 (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.spot_intro q5 q18 6 q17 11 rfl rfl) (Tropic.Step.of_zero _ _ true q41)
                                                            have q43 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q39 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) q42
                                                            have q45 := fun (q33 : ¬Tropic.Cmp q5 q22 q2 q16) => have q35 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q18 7 q16 11 rfl rfl) q33 :);
                                                              have q36 := (Tropic.Lin.plus q5 q18 true q2 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4)))
                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Pack.swap
                                                              (Tropic.Pack.spot (Nat.pow 11 4))))) q34 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))) q35 :);
                                                              (Tropic.Lin.finish q5 q18 true q2 true (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.spot_intro q5 q18 5 q2 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))
                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))))
                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                 (Nat.pow 11 6))))) (Tropic.Lin.plus _ _ _ _ _ q36 _ q43) 0 (@Tropic.checked q5 q18 _ 11 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q5 q9 q2) (@And.left _ _ (@Slack_growth i))) :)
                                                            have q46 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q18 5 q2 11 rfl rfl) _ _ (Tropic.spot_intro q5 q18 7 q16 11 rfl rfl) (Classical.byContradiction q45) q25
                                                              (Tropic.Mag.twoMark q5 q16)
                                                            have q50 := @Iff.mp _ (¬Tropic.Cmp q5 q16 horizonH q6) (@Iff.refl _) (Q_below 510000000)
                                                            have q51 := Tropic.checked q5 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus
                                                              (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) 11 rfl rfl
                                                            have q58 := fun (q1 : ¬BelowHorizon q2) => have q7 := (fun (q3 : ¬Tropic.Cmp q5 q2 horizonH q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q3) :); have q12 := (Tropic.Step.cmp_link _ _ _ _
                                                              (Classical.byContradiction q7) q11 :); have q53 := (fun (q21 : ¬Tropic.Cmp q5 q22 q13 q6) => have q27 := (Tropic.Mag.weak q5 q18 q16 q22 q13 (Tropic.Pack.spot (Nat.pow 11 0))
                                                              (Tropic.spot_intro q5 q18 0 q13 11 rfl rfl) q2 (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.spot_intro q5 q18 5 q2 11 rfl rfl) (Tropic.Step.cost_ub _ _ q21) q26
                                                              (Tropic.Mag.twoMark q5 q16) :); have q47 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q27 _ q28) _ (Tropic.Mag.plus _ _ _ _ q32 _ q46) :);
                                                              have q48 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q18 0 q13 11 rfl rfl) _ q47 (@Tropic.checked q5 q18 _ 11 rfl rfl) :); have q49 := (Tropic.Mag.weak _ _ _ _ _ _
                                                              (Tropic.spot_intro q5 q18 2 horizonH 11 rfl rfl) _ _ (Tropic.spot_intro q5 q18 1 q6 11 rfl rfl) (Classical.byContradiction q7) q11 q48 :);
                                                              have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 1 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q18 2 horizonH 11 rfl rfl) q50 q12 _ q49 q51 :);
                                                              (Tropic.Mag.finish _ _ q52 :) :); have q54 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q18 0 q13 11 rfl rfl) _ _ (Tropic.spot_intro q5 q18 1 q6 11 rfl rfl)
                                                              (Classical.byContradiction q53) q26 (Tropic.Mag.twoMark q5 q16) :); have q55 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 _ 11 rfl rfl) _
                                                              (Tropic.Mag.plus _ _ _ _ q20 _ q54) (@Tropic.checked q5 q18 _ 11 rfl rfl) :); have q56 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q18 2 horizonH 11 rfl rfl) _ _
                                                              (Tropic.spot_intro q5 q18 1 q6 11 rfl rfl) (Classical.byContradiction q7) q11 q55 :); have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 1 q6 11 rfl rfl) _ _
                                                              (Tropic.spot_intro q5 q18 2 horizonH 11 rfl rfl) q50 q12 _ q56 q51 :); (Tropic.Mag.finish _ _ q57 :)
                                                            exact Classical.byContradiction q58)

@[expose] def SlackS (i : ℕ) : Scale := .of (Slack i) (Slack_below i)

theorem SlackS_cmp (i : ℕ) :
    ((SlackS i).v ≼ₐ[Slack i] 1) ∧ (Slack i ≼ₐ[(SlackS i).v] 1) :=
  Scale.v_of _ _

example : 1 ≺ₐ[Slack 690000000] Slack 689000000 := by (set_option backward.isDefEq.respectTransparency false in
                                                       have q2 := @Nat.le_of_ble_eq_true (Nat.succ 689000000) 690000000 rfl
                                                       have q3 := fun (q1 : ¬Much (Slack 690000000) 1 (Slack 689000000)) => q1 (Slack_gap q2)
                                                       exact Classical.byContradiction q3)
example : Q 509999999 ^ 100 ≤ Slack 100000000000 := by (set_option backward.isDefEq.respectTransparency false in
                                                        let q2 := Q 509999999
                                                        let q3 := q2 ^ 100
                                                        let q4 := Slack 100000000000
                                                        have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                        let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                        let q7 := Tropic.Step.one q6
                                                        have q8 := @Iff.mp _ (¬Tropic.Cmp q6 q2 q4 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                                                        have q11 := fun (q9 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q9)
                                                        let q13 := Tropic.Step.zero q6
                                                        have q15 := fun (q12 : Tropic.Good q6 false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q6 true true q2) (Tropic.Op.ltNot q6 q13 q2) (@And.left _ _ (@Q_large _))
                                                          (Tropic.Step.of_zero q6 q2 true q12)
                                                        let q16 := Tropic.Op.sub q6 q3 q4
                                                        let q17 : (Tropic.Basis q6) := { base := 407, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q4) fun h => q2)) (Tropic.fork q6 3 (fun h => q3)
                                                          (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q2) fun h => q16)) }
                                                        have q18 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q6 q17 2 q2 407 rfl rfl) _ _ (Tropic.spot_intro q6 q17 3 q3 407 rfl rfl) _ (@Eq.refl (Obj.El (fixed ℝ)) q3) q15
                                                        have q19 := Tropic.Mag.ofOne q6 q17 (Tropic.Pack.spot (Nat.pow 407 0)) (Tropic.spot_intro q6 q17 0 q7 407 rfl rfl)
                                                        have q20 := Tropic.Mag.ofUnit q6 q17 q2 (Tropic.Pack.spot (Nat.pow 407 0)) q19
                                                        have q21 := Tropic.Mag.ofUnit _ _ q2 _ q18
                                                        have q22 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q17 4 _ 407 rfl rfl) (Tropic.Mag.rootMark q6 q2)
                                                        have q24 := Tropic.Lin.ofZero _ _ true q4 _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 q16 _ (@Tropic.spot_intro q6 q17 5 q16 407 rfl rfl) q4 _
                                                          (Tropic.spot_intro q6 q17 1 q4 407 rfl rfl) q3 _ (Tropic.spot_intro q6 q17 3 q3 407 rfl rfl) (@Tropic.Op.subRow q6 q3 q4)))
                                                        have q35 := fun (q33 : Tropic.Good q6 false false q4) => @Iff.mp (0 < q4) (¬Tropic.Good q6 true true q4) (Tropic.Op.ltNot q6 q13 q4) (@And.left _ _ (@Slack_growth _))
                                                          (Tropic.Step.of_zero q6 q4 true q33)
                                                        have q40 := Tropic.checked q6 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 407 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 407 0)))) (Tropic.Pack.plus
                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 407 0)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 407 2)) 100) (Tropic.Pack.swap (Tropic.Pack.spot
                                                          (Nat.pow 407 3))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 407 4))) 100) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                                                          (Tropic.Pack.spot (Nat.pow 407 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 407 2)))) 100) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 407 3)) (Tropic.Pack.swap
                                                          (Tropic.Pack.spot (Nat.pow 407 1)))))))) 407 rfl rfl
                                                        have q42 := fun (q1 : ¬q3 ≤ q4) => have q28 := (fun (q26 : ¬Tropic.Good q6 true false q16) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q3 q4) (@Tropic.Step.sign_cover q6 q16 q26)) :);
                                                          have q29 := (Tropic.Lin.ofGood q6 q17 true q4 false q16 (Tropic.Pack.spot (Nat.pow 407 5)) (Tropic.spot_intro q6 q17 5 q16 407 rfl rfl) (Classical.byContradiction q28) :);
                                                          have q32 := (fun (q23 : ¬Tropic.Cmp q6 (Tropic.Step.two q6) q4 q3) => have q25 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q17 3 q3 407 rfl rfl) q23 :);
                                                          have q30 := (Tropic.Lin.plus q6 q17 true q4 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 407 3))) q25 (Tropic.Pack.spot (Nat.pow 407 5)) q29 :);
                                                          (Tropic.Lin.finish q6 q17 true q4 true (Tropic.Pack.spot (Nat.pow 407 1)) (Tropic.spot_intro q6 q17 1 q4 407 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 407 5)) (Tropic.Pack.spot (Nat.pow 407 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 407 3))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                          (Tropic.Pack.spot (Nat.pow 407 3))) (Tropic.Pack.spot (Nat.pow 407 5)))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q30) 0 (@Tropic.checked q6 q17 _ 407 rfl rfl) (@Iff.mp _ _
                                                          (@Tropic.Op.ltNot q6 q13 q4) (@And.left _ _ (@Slack_growth _))) :) :); have q36 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 1 q4 407 rfl rfl) _ _
                                                          (Tropic.spot_intro q6 q17 3 q3 407 rfl rfl) (Classical.byContradiction q32) q35 (Tropic.Mag.twoMark q6 q2) :); have q37 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 q17 q2 _
                                                          (@Tropic.Mag.weak q6 q17 q2 _ q2 _ (Tropic.spot_intro q6 q17 2 q2 407 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 4 _ 407 rfl rfl) (@Tropic.Step.cost_lb q6 q2) q15
                                                          (@Tropic.Mag.twoMark q6 q2)) 100) _ q36 :); have q38 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q22 100) _ q37 :); have q39 := (Tropic.Mag.plus _ _ _ _
                                                          (Tropic.Mag.plus _ _ _ _ q20 _ q21) _ q38 :); have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 0 q7 407 rfl rfl) _ _
                                                          (Tropic.spot_intro q6 q17 1 q4 407 rfl rfl) q8 q11 _ q39 q40 :); (Tropic.Mag.finish _ _ q41 :)
                                                        exact Classical.byContradiction q42)
example : Slack 1 ≺ Q 510000000 := by (set_option backward.isDefEq.respectTransparency false in
                                       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                       let q3 := Slack 1
                                       let q4 := Q 510000000
                                       have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                       let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                       let q8 := Tropic.Step.one q7
                                       have q10 := fun (q5 : Tropic.Good q7 false false q8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q5)
                                       let q12 := Tropic.Step.two q7
                                       have q14 := @Nat.le_of_ble_eq_true (Nat.succ 509999999) 510000000 rfl
                                       have q15 := @Iff.mp _ (¬Tropic.Cmp q7 (Q 509999999) q4 q8) (@Iff.refl _) (Q_gap q14)
                                       let q16 := Slack 0
                                       let q17 := Tropic.Op.sub q7 q16 q4
                                       let q18 : (Tropic.Basis q7) := { base := 11, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q8) (Tropic.fork q7 1 (fun h => q16) fun h => q4)) (Tropic.fork q7 3 (fun h => q3) (Tropic.fork q7 4
                                         (fun h => Tropic.Step.cost q7 q3) fun h => q17)) }
                                       have q21 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q18 4 _ 11 rfl rfl) (Tropic.Mag.rootMark q7 q3)
                                       have q24 := fun (q22 : Tropic.Good q7 false false q3) => @Iff.mp (0 < q3) (¬Tropic.Good q7 true true q3) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q3) (@And.left _ _ (@Slack_growth _))
                                         (Tropic.Step.of_zero q7 q3 true q22)
                                       have q25 := Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q7 q18 3 q3 11 rfl rfl) _ _ (@Tropic.spot_intro q7 q18 4 _ 11 rfl rfl) (Tropic.Step.cost_lb q7 q3) q24 (Tropic.Mag.twoMark q7 q3)
                                       have q28 := And.right (And.right (And.right (Slack_growth 0)))
                                       have q29 := @Iff.mp _ (Tropic.Good q7 false false q17) (Tropic.Op.eqSub q7 q16 q4) q28
                                       have q30 := Tropic.Lin.ofGood q7 q18 true q16 true q17 (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.spot_intro q7 q18 5 q17 11 rfl rfl) (Tropic.Step.of_zero _ _ true q29)
                                       have q34 := fun (q26 : ¬Tropic.Cmp q7 q12 q16 q4) => have q27 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q18 2 q4 11 rfl rfl) q26 :); have q31 := (Tropic.Lin.plus q7 q18 true q16
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q27 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) q30 :); have q32 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q18 _ q16 _
                                         (@Tropic.Lin.radd q7 q18 q17 _ (@Tropic.spot_intro q7 q18 5 q17 11 rfl rfl) q4 _ (Tropic.spot_intro q7 q18 2 q4 11 rfl rfl) q16 _ (Tropic.spot_intro q7 q18 1 q16 11 rfl rfl)
                                         (@Tropic.Op.subRow q7 q16 q4))) _ q31 :); (Tropic.Lin.finish q7 q18 true q16 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q7 q18 1 q16 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))
                                                                                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) q32 0
                                                                                      (@Tropic.checked q7 q18 _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q7 _ q16) (@And.left _ _ (Slack_growth 0))) :)
                                       have q35 := Slack_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 1 rfl)
                                       have q36 := @Iff.mp _ (¬Tropic.Cmp q7 q3 q16 q8) (@Iff.refl _) q35
                                       have q37 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q18 1 q16 11 rfl rfl) _ _ (Tropic.spot_intro q7 q18 2 q4 11 rfl rfl) (Classical.byContradiction q34) (Tropic.Step.cmp_z _ _ _ _ q36)
                                         (Tropic.Mag.twoMark q7 q3)
                                       have q38 := Tropic.Mag.plus _ _ _ _ q21 _ (Tropic.Mag.plus _ _ _ _ q25 _ q37)
                                       have q39 := Tropic.checked q7 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 11 4))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2))
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))))) 11 rfl rfl
                                       have q41 := fun (q1 : ¬Much 2 q3 q4) => have q13 := (fun (q11 : ¬Tropic.Cmp q7 q12 q4 q3) => q1 (@Iff.mpr _ _ (@Iff.refl _) q11) :); have q19 := (Tropic.Mag.weak _ _ _ _ _ _
                                         (Tropic.spot_intro q7 q18 2 q4 11 rfl rfl) _ _ (Tropic.spot_intro q7 q18 3 q3 11 rfl rfl) (Classical.byContradiction q13) (Tropic.Step.cmp_z _ _ _ _ q15) (Tropic.Mag.twoMark q7 q3) :);
                                         have q20 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ q3 _ (@Tropic.Mag.ofOne q7 _ _ (@Tropic.spot_intro q7 _ 0 q8 11 rfl rfl))) _ q19 :); have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                         (Tropic.spot_intro q7 q18 0 q8 11 rfl rfl) _ _ (Tropic.spot_intro q7 q18 1 q16 11 rfl rfl) q36 q10 _ (Tropic.Mag.plus _ _ _ _ q20 _ q38) q39 :); (Tropic.Mag.finish _ _ q40 :)
                                       exact Classical.byContradiction q41)
set_option maxHeartbeats 4000000 in
example : hlog (Slack 700000000) ≺ hlog (Slack 699999999) := by (set_option backward.isDefEq.respectTransparency false in
                                                                 have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                 let q3 := hlog (Slack 700000000)
                                                                 let q4 := hlog (Slack 699999999)
                                                                 have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                 let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                                 let q8 := Tropic.Step.one q7
                                                                 have q10 := fun (q5 : Tropic.Good q7 false false q8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q5)
                                                                 let q12 := Tropic.Step.two q7
                                                                 let q15 := hlog (Q 510000000)
                                                                 let q16 : (Hy ℝ) := hnatCast idx
                                                                 let q17 := q16 ^ 699999999
                                                                 let q18 := q15 / q17
                                                                 let q19 := chainLog 510000000
                                                                 let q20 := Tropic.Op.inv q7 q17
                                                                 let q21 := q16 ^ 700000000
                                                                 let q22 := q15 / q21
                                                                 let q23 := Tropic.Op.sub q7 (q3 + 1) q22
                                                                 let q24 := hlog (Q 0)
                                                                 let q25 := chainLog 0
                                                                 let q26 := q4 + 1
                                                                 let q27 := Tropic.Op.sub q7 q15 q19
                                                                 let q28 := Tropic.Op.inv q7 q21
                                                                 let q29 := Tropic.Op.sub q7 q3 q22
                                                                 let q30 : (Tropic.Basis q7) := { base := 2800000015, env := Tropic.fork q7 10 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q19)
                                                                                                    (Tropic.fork q7 2 (fun h => q4) (Tropic.fork q7 3 (fun h => q3) fun h => q16))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => q17)
                                                                                                    (Tropic.fork q7 6 (fun h => q20) fun h => q15)) (Tropic.fork q7 8 (fun h => q18) (Tropic.fork q7 9 (fun h => Tropic.Step.cost q7 q16)
                                                                                                    fun h => q23)))) (Tropic.fork q7 16 (Tropic.fork q7 13 (Tropic.fork q7 11 (fun h => q24) (Tropic.fork q7 12 (fun h =>
                                                                   Tropic.Step.cost q7 q25) fun h => q25)) (Tropic.fork q7 14 (fun h => q26) (Tropic.fork q7 15 (fun h => Tropic.Op.sub q7 q26 q18) fun h => Tropic.Op.sub q7 q24 q25)))
                                                                   (Tropic.fork q7 19 (Tropic.fork q7 17 (fun h => q27) (Tropic.fork q7 18 (fun h => q3 + 1) fun h => q22)) (Tropic.fork q7 20 (fun h => q21) (Tropic.fork q7 21 (fun h => q28)
                                                                   fun h => q29)))) }
                                                                 have q31 := Tropic.spot_intro q7 q30 14 q26 2800000015 rfl rfl
                                                                 have q32 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q30 2 q4 2800000015 rfl rfl) _ _ (Tropic.spot_intro q7 q30 0 q8 2800000015 rfl rfl) _ _ q31 (@Eq.refl (Obj.El
                                                                   (fixed ℝ)) q26)
                                                                 have q33 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q7 q30 _ _ (@Tropic.spot_intro q7 q30 15 _ 2800000015 rfl rfl) q18 _
                                                                   (@Tropic.spot_intro q7 q30 8 q18 2800000015 rfl rfl) q26 _ q31 (@Tropic.Op.subRow q7 q26 q18))
                                                                 have q34 := Tropic.Lin.ofZero _ _ true q18 _ (Tropic.Lin.rzPlus _ _ _ q32 _ q33)
                                                                 have q36 := Tropic.spot_intro q7 q30 11 q24 2800000015 rfl rfl
                                                                 have q37 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q30 _ _ (@Tropic.Mag.ofOne q7 q30 _ (Tropic.spot_intro q7 q30 0 q8 2800000015 rfl rfl))) _
                                                                   (@Tropic.Mag.marked q7 q30 _ q25 _ (@Tropic.spot_intro q7 q30 12 _ 2800000015 rfl rfl) (@Tropic.Mag.rightMark q7 _ q16 q25 (@Tropic.Mag.rootMark q7 _)))
                                                                 have q38 := Tropic.spot_intro q7 q30 13 q25 2800000015 rfl rfl
                                                                 have q40 := Tropic.spot_intro q7 q30 16 (Tropic.Op.sub q7 q24 q25) 2800000015 rfl rfl
                                                                 have q41 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q24 q25) (@chainLog_def _))
                                                                 have q45 := fun (q39 : ¬Tropic.Promo q7 true q24 q25) => have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000015 13)))
                                                                   (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q38 q39) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000015 16))) (Tropic.Lin.ofGood _ _ _ q24 _ _ _ q40 q41) :);
                                                                   have q43 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q30 _ q24 _ (@Tropic.Lin.radd q7 q30 _ _
                                                                   (@Tropic.spot_intro q7 q30 16 _ 2800000015 rfl rfl) q25 _ q38 q24 _ q36 (@Tropic.Op.subRow q7 q24 q25))) _ q42 :);
                                                                   (Tropic.Lin.finish q7 q30 true q24 true (Tropic.Pack.spot (Nat.pow 2800000015 11)) q36 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                      (Nat.pow 2800000015 16)) (Tropic.Pack.spot (Nat.pow 2800000015 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000015 11)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                      (Tropic.Pack.spot (Nat.pow 2800000015 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000015 16))))) q43 0 (@Tropic.checked q7 q30 _ 2800000015 rfl rfl)
                                                                      (@Iff.mp _ _ (@Tropic.Op.ltNot q7 _ q24) (@And.left _ _ (@logQ_large _))) :)
                                                                 have q46 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q45)
                                                                 let q48 := Tropic.Step.zero q7
                                                                 have q50 := fun (q47 : Tropic.Good q7 false false q24) => @Iff.mp (0 < q24) (¬Tropic.Good q7 true true q24) (Tropic.Op.ltNot q7 q48 q24) (@And.left _ _ (@logQ_large _))
                                                                   (Tropic.Step.of_zero q7 q24 true q47)
                                                                 have q51 := Tropic.spot_intro q7 q30 12 (Tropic.Step.cost q7 q25) 2800000015 rfl rfl
                                                                 let q52 := Tropic.Mag.join q7 q16 q25
                                                                 have q53 := Tropic.Mag.weak _ _ _ q12 _ _ q38 _ _ q51 (Tropic.Step.cost_lb q7 q25) (Tropic.Step.cmp_link _ q12 _ _ q46 q50) (Tropic.Mag.twoMark q7 q52)
                                                                 have q54 := Tropic.Mag.weak _ _ _ q12 _ _ q36 _ _ q38 q46 q50 (Tropic.Mag.twoMark q7 q52)
                                                                 have q55 := Tropic.Mag.plus _ _ _ _ q37 _ (Tropic.Mag.plus _ _ _ _ q53 _ q54)
                                                                 have q56 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q30 0 q8 2800000015 rfl rfl) _ _ q36 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                                   (@And.right _ _ idx_growth))) q10 _ q55 (@Tropic.checked q7 q30 _ 2800000015 rfl rfl)
                                                                 have q57 := Tropic.spot_intro q7 q30 1 q19 2800000015 rfl rfl
                                                                 have q58 := Tropic.spot_intro q7 q30 4 q16 2800000015 rfl rfl
                                                                 have q59 := Tropic.spot_intro q7 q30 5 q17 2800000015 rfl rfl
                                                                 have q61 := Tropic.Step.pow_odd q7 q16 q17 349999999 rfl true
                                                                 have q65 := fun (q60 : Tropic.Good q7 false false q16) => have q62 := (Iff.mpr (Tropic.Step.inv_good q7 q17 q20 rfl false false) (@Iff.mpr _ _
                                                                   (@Tropic.Step.pow_zero_link q7 q16 q17 699999998 rfl) q60) :); have q63 := (Iff.mp (Tropic.Step.inv_good q7 q17 q20 rfl true true) (Tropic.Step.of_zero _ _ true q62) :);
                                                                   (@Iff.mp (0 < q16) (¬Tropic.Good q7 true true q16) (Tropic.Op.ltNot q7 q48 q16) (@And.left _ _ idx_growth) (Iff.mp q61 q63) :)
                                                                 have q66 := Tropic.Mag.ofUnit _ _ q52 _ (Tropic.Mag.ofPow _ _ _ _ q58 _ _ q59 _ rfl q65)
                                                                 have q67 := Tropic.spot_intro q7 q30 6 q20 2800000015 rfl rfl
                                                                 have q71 := fun (q68 : Tropic.Good q7 false false q17) => have q69 := (Iff.mp q61 (@Iff.mp _ _ (Tropic.Step.inv_good q7 q17 q20 rfl true true) (@Tropic.Step.of_zero q7 q20 _
                                                                   (@Iff.mpr _ _ (Tropic.Step.inv_good q7 q17 q20 rfl false false) q68))) :);
                                                                   (@Iff.mp (0 < q16) (¬Tropic.Good q7 true true q16) (Tropic.Op.ltNot q7 q48 q16) (@And.left _ _ idx_growth) q69 :)
                                                                 have q72 := Tropic.Mag.ofUnit _ _ q52 _ (Tropic.Mag.ofInv _ _ _ _ q59 _ _ q67 rfl q71)
                                                                 have q73 := Tropic.spot_intro q7 q30 7 q15 2800000015 rfl rfl
                                                                 have q74 := Tropic.spot_intro q7 q30 8 q18 2800000015 rfl rfl
                                                                 have q77 := fun (q75 : Tropic.Good q7 false false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q7 true true q15) (Tropic.Op.ltNot q7 q48 q15) (@And.left _ _ (@logQ_large _))
                                                                   (Tropic.Step.of_zero q7 q15 true q75)
                                                                 have q80 := fun (q78 : Tropic.Good q7 false false q20) => @Iff.mp (0 < q16) (¬Tropic.Good q7 true true q16) (Tropic.Op.ltNot q7 q48 q16) (@And.left _ _ idx_growth)
                                                                   (@Iff.mp _ _ q61 (@Iff.mp _ _ (Tropic.Step.inv_good q7 q17 q20 rfl true true) (@Tropic.Step.of_zero q7 q20 _ q78)))
                                                                 have q81 := Tropic.Step.prod_nz q7 q15 q20 q18 (Tropic.Op.divRow q7 q15 q17) q77 q80
                                                                 have q82 := Tropic.Mag.ofMul _ _ _ _ q73 _ _ q67 _ _ q74 (Tropic.Op.divRow q7 q15 q17) q81
                                                                 have q83 := Tropic.Mag.ofUnit _ _ q52 _ (Tropic.Mag.negUnit _ _ _ q82)
                                                                 have q84 := Tropic.Mag.plus _ _ _ _ q66 _ (Tropic.Mag.plus _ _ _ _ q72 _ q83)
                                                                 have q85 := Tropic.spot_intro q7 q30 9 (Tropic.Step.cost q7 q16) 2800000015 rfl rfl
                                                                 have q86 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q7 q52)
                                                                 have q87 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q85 q86) 699999999
                                                                 have q88 := Tropic.Mag.plus _ _ _ _ q87 _ (@Tropic.Mag.times q7 q30 q52 _ (@Tropic.Mag.weak q7 q30 q52 q12 q16 _ q58 _ _ q85 (@Tropic.Step.cost_lb q7 q16) q65
                                                                   (Tropic.Mag.twoMark q7 q52)) 699999999)
                                                                 have q90 := Tropic.Lin.ofZero _ _ false q19 _ (@Tropic.Lin.rzNeg q7 q30 _ (@Tropic.Lin.radd q7 q30 q27 _
                                                                   (@Tropic.spot_intro q7 q30 17 q27 2800000015 rfl rfl) q19 _ q57 q15 _ q73 (@Tropic.Op.subRow q7 q15 q19)))
                                                                 have q91 := Tropic.spot_intro q7 q30 17 q27 2800000015 rfl rfl
                                                                 have q92 := @Iff.mp _ (Tropic.Good q7 false false q27) (Tropic.Op.eqSub q7 q15 q19) (chainLog_def 510000000)
                                                                 have q94 := @Nat.le_of_ble_eq_true (Nat.succ 0) 510000000 rfl
                                                                 have q95 := @Iff.mp _ (¬Tropic.Cmp q7 q25 q19 q8) (@Iff.refl _) (chainLog_gap q94)
                                                                 have q97 := fun (q89 : ¬Tropic.Cmp q7 q12 q19 q15) => have q93 := (Tropic.Lin.plus q7 q30 false q19 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000015 7)))
                                                                   (Tropic.Lin.ofSmall _ _ false _ true _ _ q73 q89) (Tropic.Pack.spot (Nat.pow 2800000015 17)) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q91 q92) :);
                                                                   (Tropic.Lin.finish q7 q30 false q19 true (Tropic.Pack.spot (Nat.pow 2800000015 1)) q57 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                      (Tropic.Pack.spot (Nat.pow 2800000015 17)) (Tropic.Pack.spot (Nat.pow 2800000015 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000015 7))))) (Tropic.Pack.plus
                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000015 7))) (Tropic.Pack.spot (Nat.pow 2800000015 17)))) (Tropic.Lin.plus _ _ _ _ _ q90 _ q93) 0
                                                                      (@Tropic.checked q7 q30 _ 2800000015 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q95) :)
                                                                 have q98 := Tropic.Mag.weak _ _ _ _ _ _ q57 _ _ q73 (Classical.byContradiction q97) (Tropic.Step.cmp_z _ _ _ _ q95) (Tropic.Mag.twoMark q7 q52)
                                                                 have q101 := Tropic.checked q7 q30 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000015 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000015 0))))
                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2800000015 4)) 699999999) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                   (Nat.pow 2800000015 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000015 5)) (Tropic.Pack.spot (Nat.pow 2800000015 6))) (Tropic.Pack.swap
                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000015 7)) (Tropic.Pack.spot (Nat.pow 2800000015 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                   (Nat.pow 2800000015 8))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000015 9))) 699999999)
                                                                   (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000015 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000015 4)))) 699999999)) (Tropic.Pack.plus
                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000015 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000015 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                   (Nat.pow 2800000015 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000015 8)))))))) 2800000015 rfl rfl
                                                                 have q104 := fun (q35 : Tropic.Cmp q7 q12 q18 q8) => have q99 := (Tropic.Mag.weak _ _ _ _ _ _ q74 _ _ (Tropic.spot_intro q7 q30 0 q8 2800000015 rfl rfl) q35 q81
                                                                   (Tropic.Mag.twoMark q7 q52) :); have q100 := (Tropic.Mag.plus _ _ _ _ q88 _ (Tropic.Mag.plus _ _ _ _ q98 _ q99) :); have q102 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                   (Tropic.spot_intro q7 q30 0 q8 2800000015 rfl rfl) _ _ q57 q95 q10 _ (Tropic.Mag.plus _ _ _ _ q84 _ q100) q101 :);
                                                                   (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q56 q102) :)
                                                                 have q105 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q30 0 q8 2800000015 rfl rfl) q104
                                                                 have q106 := Tropic.Lin.plus _ _ _ _ _ q34 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000015 0))) q105
                                                                 have q110 := fun (q108 : ¬Tropic.Good q7 true false (Tropic.Op.sub q7 q26 q18)) => Iff.mp (Tropic.Op.ltNot q7 q18 q26) (@And.right _ _ (@ln_Slack_bound _)) (@Iff.mpr _ _
                                                                   (@Tropic.Op.leSub q7 q26 q18) (@Tropic.Step.sign_cover q7 _ q108))
                                                                 have q111 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro q7 q30 15 _ 2800000015 rfl rfl) (Classical.byContradiction q110)
                                                                 have q116 := fun (q114 : ¬Tropic.Good q7 true false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q7 true true q15) (Tropic.Op.ltNot q7 q48 q15) (@And.left _ _ (@logQ_large _))
                                                                   (Tropic.Step.sign_cover _ _ q114)
                                                                 have q119 := fun (q117 : ¬Tropic.Good q7 true false q20) => @Iff.mp (0 < q16) (¬Tropic.Good q7 true true q16) (Tropic.Op.ltNot q7 q48 q16) (@And.left _ _ idx_growth)
                                                                   (@Iff.mp _ _ q61 (@Iff.mp _ _ (Tropic.Step.inv_good q7 q17 q20 rfl true true) (@Tropic.Step.sign_cover q7 q20 q117)))
                                                                 have q120 := Tropic.Step.prod_sign q7 q15 q20 q18 (Tropic.Op.divRow q7 q15 q17) false false (Classical.byContradiction q116) (Classical.byContradiction q119)
                                                                 have q122 := fun (q113 : Tropic.Good q7 true true q18) => Tropic.Step.prod_nz q7 q15 q20 q18 (Tropic.Op.divRow q7 q15 q17) q77 q80 (Tropic.Step.sign_zero _ _ q120 q113)
                                                                 have q124 := fun (q14 : ¬Tropic.Promo q7 true q18 q4) => have q107 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q30 2 q4 2800000015 rfl rfl) q14 :);
                                                                   have q112 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000015 2))) q107 (Tropic.Pack.spot (Nat.pow 2800000015 15)) q111 :);
                                                                   (Tropic.Lin.finish q7 q30 true q18 true (Tropic.Pack.spot (Nat.pow 2800000015 8)) (@Tropic.spot_intro q7 _ 8 q18 2800000015 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000015 2)) (Tropic.Pack.spot (Nat.pow 2800000015 0))) (Tropic.Pack.swap
                                                                      (Tropic.Pack.spot (Nat.pow 2800000015 14)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000015 15)) (Tropic.Pack.spot
                                                                      (Nat.pow 2800000015 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000015 14)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000015 0)))) (Tropic.Pack.plus
                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000015 2))) (Tropic.Pack.spot (Nat.pow 2800000015 15)))) (Tropic.Lin.plus _ _ _ _ _ q106 _ q112) 0
                                                                      (@Tropic.checked q7 q30 _ 2800000015 rfl rfl) q122 :)
                                                                 have q125 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q124)
                                                                 let q126 := Tropic.Mag.join q7 q25 q16
                                                                 have q129 := Tropic.Mag.rightMark q7 q126 q25 q16 (Tropic.Mag.rootMark q7 q126)
                                                                 have q130 := Tropic.Mag.marked q7 q30 q126 q16 (Tropic.Pack.spot (Nat.pow 2800000015 9)) q85 q129
                                                                 have q131 := Tropic.Mag.times q7 q30 q126 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000015 9))) q130 699999999
                                                                 have q132 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q30 q126 _ (Tropic.Mag.negUnit _ _ _ q82)) _ q131
                                                                 have q133 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q30 q126 _ (Tropic.Mag.ofInv _ _ _ _ q59 _ _ q67 rfl q71)) _ q132
                                                                 have q134 := Tropic.Mag.weak _ _ _ _ _ _ q57 _ _ q73 (Classical.byContradiction q97) (Tropic.Step.cmp_z _ _ _ _ q95) (Tropic.Mag.twoMark q7 q126)
                                                                 have q135 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 q30 q126 _ (@Tropic.Mag.weak q7 q30 q126 q12 q16 _ q58 _ _ q85 (@Tropic.Step.cost_lb q7 q16) q65
                                                                   (Tropic.Mag.twoMark q7 q126)) 699999999) _ q134
                                                                 have q136 := Tropic.Mag.weak _ _ _ q12 _ _ q74 _ _ (Tropic.spot_intro q7 q30 2 q4 2800000015 rfl rfl) q125 q81 (Tropic.Mag.twoMark q7 q126)
                                                                 have q137 := Tropic.spot_intro q7 q30 10 q23 2800000015 rfl rfl
                                                                 have q139 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q30 q3 _ (Tropic.spot_intro q7 q30 3 q3 2800000015 rfl rfl) q8 _
                                                                   (Tropic.spot_intro q7 q30 0 q8 2800000015 rfl rfl) _ _ (@Tropic.spot_intro q7 q30 18 _ 2800000015 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg q7 q30 _
                                                                   (@Tropic.Lin.radd q7 q30 q23 _ q137 q22 _ (@Tropic.spot_intro q7 q30 19 q22 2800000015 rfl rfl) _ _ (@Tropic.spot_intro q7 q30 18 _ 2800000015 rfl rfl)
                                                                   (@Tropic.Op.subRow q7 _ q22)))
                                                                 have q141 := Tropic.Mag.plus _ _ _ _ q131 _ (@Tropic.Mag.times q7 q30 q126 _ (@Tropic.Mag.weak q7 q30 q126 q12 q16 _ q58 _ _ q85 (@Tropic.Step.cost_lb q7 q16) q65
                                                                   (Tropic.Mag.twoMark q7 q126)) 699999999)
                                                                 have q145 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q30 0 q8 2800000015 rfl rfl)
                                                                 have q146 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q7 q126)
                                                                 have q147 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q126 _ q145) _ (Tropic.Mag.marked _ _ _ _ _ q51 q146)
                                                                 have q148 := Tropic.Mag.plus _ _ _ _ q147 _ (@Tropic.Mag.plus q7 q30 q126 _ (@Tropic.Mag.weak q7 q30 q126 q12 q25 _ q38 _ _ q51 (Tropic.Step.cost_lb q7 q25)
                                                                   (Tropic.Step.cmp_link _ q12 _ _ q46 q50) (Tropic.Mag.twoMark q7 q126)) _ (@Tropic.Mag.weak q7 q30 q126 q12 q24 _ q36 q25 _ q38 q46 q50 (Tropic.Mag.twoMark q7 q126)))
                                                                 have q149 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q30 0 q8 2800000015 rfl rfl) _ _ q36 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                                   (@And.right _ _ idx_growth))) q10 _ q148 (@Tropic.checked q7 q30 _ 2800000015 rfl rfl)
                                                                 have q154 := Tropic.spot_intro q7 q30 19 q22 2800000015 rfl rfl
                                                                 have q157 := Tropic.Mag.ofUnit _ _ q12 _ (@Tropic.Mag.negUnit q7 q30 _ (@Tropic.Mag.ofPow q7 q30 q16 _ q58 q21 _
                                                                   (@Tropic.spot_intro q7 q30 20 q21 2800000015 rfl rfl) 700000000 rfl q65))
                                                                 have q158 := Tropic.spot_intro q7 q30 20 q21 2800000015 rfl rfl
                                                                 have q159 := Tropic.spot_intro q7 q30 21 q28 2800000015 rfl rfl
                                                                 have q164 := fun (q160 : Tropic.Good q7 false false q21) => have q161 := (Iff.mpr (Tropic.Step.inv_good q7 q17 q20 rfl false false) (@Iff.mpr _ _
                                                                   (@Tropic.Step.pow_zero_link q7 q16 q17 699999998 rfl) (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 q16 q21 699999999 rfl) q160)) :); have q162 := (Iff.mp
                                                                   (Tropic.Step.inv_good q7 q17 q20 rfl true true) (Tropic.Step.of_zero _ _ true q161) :);
                                                                   (@Iff.mp (0 < q16) (¬Tropic.Good q7 true true q16) (Tropic.Op.ltNot q7 q48 q16) (@And.left _ _ idx_growth) (Iff.mp q61 q162) :)
                                                                 have q165 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofInv _ _ _ _ q158 _ _ q159 rfl q164)
                                                                 have q166 := Tropic.Mag.plus _ _ _ _ q157 _ (Tropic.Mag.ofUnit _ _ q12 _ q165)
                                                                 have q168 := Tropic.Step.pow_zero_link q7 q16 q17 699999998 rfl
                                                                 have q173 := fun (q167 : Tropic.Good q7 false false q28) => have q169 := (@Iff.mpr (Tropic.Good q7 false false q17) (Tropic.Good q7 false false q16) q168 (@Iff.mp _ _
                                                                   (@Tropic.Step.pow_zero_link q7 q16 q21 699999999 rfl) (@Iff.mp _ _ (@Tropic.Step.inv_good q7 q21 q28 rfl _ _) q167)) :); have q170 := (Iff.mpr
                                                                   (Tropic.Step.inv_good q7 q17 q20 rfl false false) q169 :); have q171 := (Iff.mp (Tropic.Step.inv_good q7 q17 q20 rfl true true) (Tropic.Step.of_zero _ _ true q170) :);
                                                                   (@Iff.mp (0 < q16) (¬Tropic.Good q7 true true q16) (Tropic.Op.ltNot q7 q48 q16) (@And.left _ _ idx_growth) (Iff.mp q61 q171) :)
                                                                 have q174 := Tropic.Step.prod_nz q7 q15 q28 q22 (Tropic.Op.divRow q7 q15 q21) q77 q173
                                                                 have q175 := Tropic.Mag.ofMul _ _ _ _ q73 _ _ q159 _ _ q154 (Tropic.Op.divRow q7 q15 q21) q174
                                                                 have q178 := @Iff.mp _ (¬Tropic.Cmp q7 q12 q16 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ idx_growth))
                                                                 have q179 := Tropic.checked q7 q30 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000015 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000015 0))))
                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000015 0)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000015 3)) (Tropic.Pack.swap
                                                                   (Tropic.Pack.spot (Nat.pow 2800000015 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2800000015 4)) 699999999) (Tropic.Pack.swap
                                                                   (Tropic.Pack.spot (Nat.pow 2800000015 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000015 5)) (Tropic.Pack.spot (Nat.pow 2800000015 6)))
                                                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000015 7)) (Tropic.Pack.spot (Nat.pow 2800000015 6))) (Tropic.Pack.swap
                                                                   (Tropic.Pack.spot (Nat.pow 2800000015 8)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                   (Nat.pow 2800000015 4)) 700000000) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000015 20))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot
                                                                   (Nat.pow 2800000015 20)) (Tropic.Pack.spot (Nat.pow 2800000015 21))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000015 7))
                                                                   (Tropic.Pack.spot (Nat.pow 2800000015 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000015 19)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                   (Nat.pow 2800000015 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000015 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000015 19)) (Tropic.Pack.swap
                                                                   (Tropic.Pack.spot (Nat.pow 2800000015 3))))))))) 2800000015 rfl rfl
                                                                 have q190 := Tropic.Lin.ofZero _ _ true q23 _ (@Tropic.Lin.rzPlus q7 q30 _ (@Tropic.Lin.radd q7 q30 q29 _ (@Tropic.spot_intro q7 q30 22 q29 2800000015 rfl rfl) q22 _ q154 q3 _
                                                                   (Tropic.spot_intro q7 q30 3 q3 2800000015 rfl rfl) (@Tropic.Op.subRow q7 q3 q22)) _ q139)
                                                                 have q192 := Tropic.spot_intro q7 q30 22 q29 2800000015 rfl rfl
                                                                 have q193 := @Iff.mp _ (Tropic.Good q7 true true q29) (Tropic.Op.leSub q7 q3 q22) (@And.left _ _ (@ln_Slack_bound _))
                                                                 have q197 := fun (q195 : Tropic.Good q7 true true q23) => Iff.mp (@Tropic.Op.ltNot q7 q22 _) (@And.right _ _ (@ln_Slack_bound _)) (@Iff.mpr _ _
                                                                   (@Tropic.Op.leSub q7 _ q22) q195)
                                                                 have q199 := fun (q189 : ¬Tropic.Cmp q7 q12 q23 q8) => have q191 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q30 0 q8 2800000015 rfl rfl) q189 :);
                                                                   have q194 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000015 0))) q191 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000015 22)))
                                                                   (Tropic.Lin.ofGood _ _ _ q23 _ _ _ q192 q193) :); (Tropic.Lin.finish q7 q30 true q23 true (Tropic.Pack.spot (Nat.pow 2800000015 10)) q137 (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000015 22)) (Tropic.Pack.spot
                                                                                                                        (Nat.pow 2800000015 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000015 3)))) (Tropic.Pack.plus
                                                                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000015 3)) (Tropic.Pack.spot (Nat.pow 2800000015 0)))
                                                                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000015 18)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                        (Tropic.Pack.spot (Nat.pow 2800000015 10)) (Tropic.Pack.spot (Nat.pow 2800000015 19))) (Tropic.Pack.swap
                                                                                                                        (Tropic.Pack.spot (Nat.pow 2800000015 18))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                        (Nat.pow 2800000015 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000015 22)))))
                                                                                                                        (Tropic.Lin.plus _ _ _ _ _ q190 _ q194) 0 (@Tropic.checked q7 q30 _ 2800000015 rfl rfl) q197 :)
                                                                 have q203 := fun (q200 : Tropic.Good q7 false false q23) => have q201 := (@Iff.mpr _ (Tropic.Good q7 true true q23) (@Tropic.Op.leSub q7 _ q22)
                                                                   (Tropic.Step.of_zero _ _ true q200) :); (Iff.mp (Tropic.Op.ltNot q7 q22 (q3 + 1)) (And.right (ln_Slack_bound 700000000)) q201 :)
                                                                 have q204 := Tropic.Mag.weak _ _ _ _ _ _ q137 _ _ (Tropic.spot_intro q7 q30 0 q8 2800000015 rfl rfl) (Classical.byContradiction q199) q203 (Tropic.Mag.twoMark q7 q126)
                                                                 have q207 := Tropic.checked q7 q30 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000015 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000015 0))))
                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000015 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                   (Nat.pow 2800000015 2)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2800000015 4)) 699999999) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                   (Nat.pow 2800000015 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000015 5)) (Tropic.Pack.spot (Nat.pow 2800000015 6))) (Tropic.Pack.plus
                                                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000015 7)) (Tropic.Pack.spot (Nat.pow 2800000015 6))) (Tropic.Pack.swap
                                                                   (Tropic.Pack.spot (Nat.pow 2800000015 8))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000015 9))) 699999999)))) (Tropic.Pack.plus
                                                                   (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000015 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000015 4)))) 699999999)
                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000015 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000015 1))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                   (Tropic.Pack.spot (Nat.pow 2800000015 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000015 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                   (Nat.pow 2800000015 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000015 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000015 0)) (Tropic.Pack.swap
                                                                   (Tropic.Pack.spot (Nat.pow 2800000015 10))))))))) 2800000015 rfl rfl
                                                                 have q210 := fun (q1 : ¬Much 2 q3 q4) => have q13 := (fun (q11 : ¬Tropic.Cmp q7 q12 q4 q3) => q1 (@Iff.mpr _ _ (@Iff.refl _) q11) :); have q127 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                   (Tropic.spot_intro q7 q30 2 q4 2800000015 rfl rfl) _ _ (Tropic.spot_intro q7 q30 3 q3 2800000015 rfl rfl) (Classical.byContradiction q13)
                                                                   (Tropic.Step.cmp_link _ q12 _ _ q125 q81) (Tropic.Mag.twoMark q7 q126) :); have q128 := (Tropic.Mag.plus _ _ _ _ q127 _ (@Tropic.Mag.ofUnit q7 q30 q126 _
                                                                   (Tropic.Mag.ofPow _ _ _ _ q58 _ _ q59 _ rfl q65)) :); have q151 := (fun (q140 : Tropic.Cmp q7 q12 q3 q8) => have q142 := (Tropic.Mag.plus _ _ _ _ q134 _
                                                                   (@Tropic.Mag.plus q7 q30 q126 _ q136 _ (@Tropic.Mag.weak q7 q30 q126 q12 q3 _ (Tropic.spot_intro q7 q30 3 q3 2800000015 rfl rfl) q8 _
                                                                   (Tropic.spot_intro q7 q30 0 q8 2800000015 rfl rfl) q140 (@Tropic.Step.cmp_link q7 q12 q4 q3 (Classical.byContradiction q13) (Tropic.Step.cmp_link _ q12 _ _ q125 q81))
                                                                   (Tropic.Mag.twoMark q7 q126))) :); have q143 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q30 q126 _ q128 _ (@Tropic.Mag.plus q7 q30 q126 _
                                                                   (@Tropic.Mag.ofUnit q7 q30 q126 _ (Tropic.Mag.ofInv _ _ _ _ q59 _ _ q67 rfl q71)) _ (@Tropic.Mag.ofUnit q7 q30 q126 _ (Tropic.Mag.negUnit _ _ _ q82)))) _
                                                                   (Tropic.Mag.plus _ _ _ _ q141 _ q142) :); have q144 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q30 0 q8 2800000015 rfl rfl) _ _ q57 q95 q10 _ q143
                                                                   (@Tropic.checked q7 q30 _ 2800000015 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q144 q149) :) :); have q152 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                                   (Tropic.spot_intro q7 q30 0 q8 2800000015 rfl rfl) q151 :); have q153 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q3 _ q139) (Tropic.Pack.swap
                                                                   (Tropic.Pack.spot (Nat.pow 2800000015 0))) q152 :); have q156 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q30 q12 _ (@Tropic.Mag.ofUnit q7 q30 q12 _ q145) _
                                                                   (@Tropic.Mag.weak q7 q30 q12 q12 q4 _ (Tropic.spot_intro q7 q30 2 q4 2800000015 rfl rfl) q3 _ (Tropic.spot_intro q7 q30 3 q3 2800000015 rfl rfl)
                                                                   (Classical.byContradiction q13) (Tropic.Step.cmp_link _ q12 _ _ q125 q81) (@Tropic.Mag.rootMark q7 q12))) _ (@Tropic.Mag.plus q7 q30 q12 _ (@Tropic.Mag.ofUnit q7 q30 q12 _
                                                                   (Tropic.Mag.ofPow _ _ _ _ q58 _ _ q59 _ rfl q65)) _ (@Tropic.Mag.plus q7 q30 q12 _ (@Tropic.Mag.ofUnit q7 q30 q12 _ (Tropic.Mag.ofInv _ _ _ _ q59 _ _ q67 rfl q71)) _
                                                                   (@Tropic.Mag.ofUnit q7 q30 q12 _ (Tropic.Mag.negUnit _ _ _ q82)))) :); have q181 := (fun (q155 : Tropic.Cmp q7 q12 q3 q22) => have q176 := (Tropic.Mag.plus _ _ _ _
                                                                   (Tropic.Mag.ofUnit _ _ q12 _ q175) _ (@Tropic.Mag.plus q7 q30 q12 _ (@Tropic.Mag.weak q7 q30 q12 q12 q18 _ q74 q4 _
                                                                   (Tropic.spot_intro q7 q30 2 q4 2800000015 rfl rfl) q125 q81 (@Tropic.Mag.rootMark q7 q12)) _ (@Tropic.Mag.weak q7 q30 q12 q12 q3 _
                                                                   (Tropic.spot_intro q7 q30 3 q3 2800000015 rfl rfl) q22 _ q154 q155 (@Tropic.Step.cmp_link q7 q12 q4 q3 (Classical.byContradiction q13)
                                                                   (Tropic.Step.cmp_link _ q12 _ _ q125 q81)) (@Tropic.Mag.rootMark q7 q12))) :); have q177 := (Tropic.Mag.plus _ _ _ _ q156 _ (Tropic.Mag.plus _ _ _ _ q166 _ q176) :);
                                                                   have q180 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q30 0 q8 2800000015 rfl rfl) _ _ q58 q178 q10 _ q177 q179 :); (Tropic.Mag.finish _ _ q180 :) :);
                                                                   have q182 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q154 q181 :); have q185 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q13)
                                                                   (Tropic.Step.cmp_link _ q12 _ _ q125 q81) :); have q187 := (fun (q138 : ¬Tropic.Cmp q7 q12 q3 q23) => have q183 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q137 q138 :);
                                                                   have q184 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 2800000015 19)) q182 (Tropic.Pack.spot (Nat.pow 2800000015 10)) q183 :);
                                                                   (Tropic.Lin.finish q7 q30 false q3 false (Tropic.Pack.spot (Nat.pow 2800000015 3)) (Tropic.spot_intro q7 q30 3 q3 2800000015 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000015 3)) (Tropic.Pack.spot (Nat.pow 2800000015 0))) (Tropic.Pack.swap
                                                                   (Tropic.Pack.spot (Nat.pow 2800000015 18)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000015 10)) (Tropic.Pack.spot
                                                                   (Nat.pow 2800000015 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000015 18)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000015 0)))) (Tropic.Pack.plus
                                                                   (Tropic.Pack.spot (Nat.pow 2800000015 19)) (Tropic.Pack.spot (Nat.pow 2800000015 10)))) (Tropic.Lin.plus _ _ _ _ _ q153 _ q184) 0
                                                                   (@Tropic.checked q7 q30 _ 2800000015 rfl rfl) q185 :) :); have q188 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q30 3 q3 2800000015 rfl rfl) _ _ q137
                                                                   (Classical.byContradiction q187) q185 (Tropic.Mag.twoMark q7 q126) :); have q205 := (Tropic.Mag.plus _ _ _ _ q136 _ (Tropic.Mag.plus _ _ _ _ q188 _ q204) :);
                                                                   have q206 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q128 _ q133) _ (Tropic.Mag.plus _ _ _ _ q135 _ q205) :); have q208 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                   (Tropic.spot_intro q7 q30 0 q8 2800000015 rfl rfl) _ _ q57 q95 q10 _ q206 q207 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q208 q149) :)
                                                                 exact Classical.byContradiction q210)
example : hlog (Q 509999999) ≺ hlog (Slack 700000000) := by (set_option backward.isDefEq.respectTransparency false in
                                                             have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                             let q3 := hlog (Q 509999999)
                                                             let q4 := hlog (Slack 700000000)
                                                             have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                             let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                             let q8 := Tropic.Step.one q7
                                                             have q10 := fun (q5 : Tropic.Good q7 false false q8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q5)
                                                             let q12 := Tropic.Step.two q7
                                                             let q15 := hlog (Q 510000000)
                                                             let q16 : (Hy ℝ) := hnatCast idx
                                                             let q17 := q16 ^ 700000000
                                                             let q18 := q15 / q17
                                                             let q19 := chainLog 510000000
                                                             let q20 := Tropic.Op.inv q7 q17
                                                             let q21 := chainLog 509999999
                                                             let q22 := hlog (Q 0)
                                                             let q23 : (Tropic.Basis q7) := { base := 2800000021, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q19) (Tropic.fork q7 2
                                                                                                (fun h => q4) (Tropic.fork q7 3 (fun h => q3) fun h => q16))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => q17) fun h => q20) (Tropic.fork q7 7
                                                                                                (fun h => q15) (Tropic.fork q7 8 (fun h => q18) fun h => Tropic.Step.cost q7 q16)))) (Tropic.fork q7 14 (Tropic.fork q7 11 (Tropic.fork q7 10
                                                               (fun h => Tropic.Step.cost q7 q21) fun h => q21) (Tropic.fork q7 12 (fun h => q22) (Tropic.fork q7 13 (fun h => Tropic.Step.cost q7 (chainLog 0)) fun h => chainLog 0)))
                                                               (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => q4 + 1) fun h => Tropic.Op.sub q7 (q4 + 1) q18) (Tropic.fork q7 17 (fun h => Tropic.Op.sub q7 q22 (chainLog 0))
                                                               (Tropic.fork q7 18 (fun h => Tropic.Op.sub q7 q15 q19) fun h => Tropic.Op.sub q7 q3 q21)))) }
                                                             have q24 := Tropic.spot_intro q7 q23 15 (q4 + 1) 2800000021 rfl rfl
                                                             have q25 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q23 2 q4 2800000021 rfl rfl) _ _ (Tropic.spot_intro q7 q23 0 q8 2800000021 rfl rfl) _ _ q24 (@Eq.refl (Obj.El (fixed ℝ))
                                                               (q4 + 1))
                                                             have q26 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q7 q23 _ _ (@Tropic.spot_intro q7 q23 16 _ 2800000021 rfl rfl) q18 _
                                                               (@Tropic.spot_intro q7 q23 8 q18 2800000021 rfl rfl) _ _ q24 (@Tropic.Op.subRow q7 _ q18))
                                                             have q27 := Tropic.Lin.ofZero _ _ true q18 _ (Tropic.Lin.rzPlus _ _ _ q25 _ q26)
                                                             have q29 := Tropic.spot_intro q7 q23 12 q22 2800000021 rfl rfl
                                                             have q30 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q23 13 _ 2800000021 rfl rfl) (@Tropic.Mag.rightMark q7 _ q16 _ (@Tropic.Mag.leftMark q7 _ _ q21
                                                               (@Tropic.Mag.rootMark q7 _)))
                                                             have q31 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q23 _ _ (@Tropic.Mag.ofOne q7 q23 _ (Tropic.spot_intro q7 q23 0 q8 2800000021 rfl rfl))) _ q30
                                                             have q32 := Tropic.spot_intro q7 q23 14 (chainLog 0) 2800000021 rfl rfl
                                                             have q34 := Tropic.spot_intro q7 q23 17 (Tropic.Op.sub q7 q22 (chainLog 0)) 2800000021 rfl rfl
                                                             have q35 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q22 _) (@chainLog_def _))
                                                             have q39 := fun (q33 : ¬Tropic.Promo q7 true q22 (chainLog 0)) => have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000021 14)))
                                                               (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q32 q33) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000021 17))) (Tropic.Lin.ofGood _ _ _ q22 _ _ _ q34 q35) :);
                                                               have q37 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q23 _ q22 _ (@Tropic.Lin.radd q7 q23 _ _ (@Tropic.spot_intro q7 q23 17 _ 2800000021 rfl rfl) _ _ q32 q22 _ q29
                                                               (@Tropic.Op.subRow q7 q22 _))) _ q36 :); (Tropic.Lin.finish q7 q23 true q22 true (Tropic.Pack.spot (Nat.pow 2800000021 12)) q29 (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000021 17)) (Tropic.Pack.spot (Nat.pow 2800000021 14))) (Tropic.Pack.swap
                                                                                                           (Tropic.Pack.spot (Nat.pow 2800000021 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000021 14)))
                                                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000021 17))))) q37 0 (@Tropic.checked q7 q23 _ 2800000021 rfl rfl) (@Iff.mp _ _
                                                               (@Tropic.Op.ltNot q7 _ q22) (@And.left _ _ (@logQ_large _))) :)
                                                             have q40 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q39)
                                                             let q42 := Tropic.Step.zero q7
                                                             have q44 := fun (q41 : Tropic.Good q7 false false q22) => @Iff.mp (0 < q22) (¬Tropic.Good q7 true true q22) (Tropic.Op.ltNot q7 q42 q22) (@And.left _ _ (@logQ_large _))
                                                               (Tropic.Step.of_zero q7 q22 true q41)
                                                             have q45 := Tropic.spot_intro q7 q23 13 (Tropic.Step.cost q7 (chainLog 0)) 2800000021 rfl rfl
                                                             let q46 := Tropic.Mag.join q7 (Tropic.Mag.join q7 q16 (chainLog 0)) q21
                                                             have q47 := Tropic.Mag.weak _ _ _ q12 _ _ q32 _ _ q45 (Tropic.Step.cost_lb q7 (chainLog 0)) (Tropic.Step.cmp_link _ q12 _ _ q40 q44) (Tropic.Mag.twoMark q7 q46)
                                                             have q48 := Tropic.Mag.weak _ _ _ q12 _ _ q29 _ _ q32 q40 q44 (Tropic.Mag.twoMark q7 q46)
                                                             have q49 := Tropic.Mag.plus _ _ _ _ q31 _ (Tropic.Mag.plus _ _ _ _ q47 _ q48)
                                                             have q50 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q23 0 q8 2800000021 rfl rfl) _ _ q29 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                               (@And.right _ _ idx_growth))) q10 _ q49 (@Tropic.checked q7 q23 _ 2800000021 rfl rfl)
                                                             have q51 := Tropic.spot_intro q7 q23 11 q21 2800000021 rfl rfl
                                                             have q52 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q23 0 q8 2800000021 rfl rfl)
                                                             have q53 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q23 10 _ 2800000021 rfl rfl) (@Tropic.Mag.rightMark q7 q46 _ q21 (@Tropic.Mag.rootMark q7 q46))
                                                             have q54 := @Nat.le_of_ble_eq_true (Nat.succ 0) 509999999 rfl
                                                             have q55 := @Iff.mp _ (¬Tropic.Cmp q7 (chainLog 0) q21 q8) (@Iff.refl _) (chainLog_gap q54)
                                                             have q56 := Tropic.Mag.weak _ _ _ q12 _ _ q51 _ _ (@Tropic.spot_intro q7 q23 10 _ 2800000021 rfl rfl) (Tropic.Step.cost_lb q7 q21) (Tropic.Step.cmp_z _ _ _ _ q55)
                                                               (Tropic.Mag.twoMark q7 q46)
                                                             have q57 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q46 _ q52) _ (Tropic.Mag.plus _ _ _ _ q53 _ q56)
                                                             have q58 := Tropic.checked q7 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000021 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000021 0))))
                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000021 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000021 10))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                               (Nat.pow 2800000021 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000021 11))))))) 2800000021 rfl rfl
                                                             have q59 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q23 0 q8 2800000021 rfl rfl) _ _ q51 q55 q10 _ q57 q58
                                                             have q60 := Tropic.spot_intro q7 q23 1 q19 2800000021 rfl rfl
                                                             have q61 := Tropic.spot_intro q7 q23 4 q16 2800000021 rfl rfl
                                                             have q62 := Tropic.spot_intro q7 q23 5 q17 2800000021 rfl rfl
                                                             have q65 := fun (q63 : Tropic.Good q7 false false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q7 true true q16) (Tropic.Op.ltNot q7 q42 q16) (@And.left _ _ idx_growth)
                                                               (Tropic.Step.of_zero q7 q16 true q63)
                                                             have q66 := Tropic.Mag.ofUnit _ _ q46 _ (Tropic.Mag.ofPow _ _ _ _ q61 _ _ q62 _ rfl q65)
                                                             have q67 := Tropic.spot_intro q7 q23 6 q20 2800000021 rfl rfl
                                                             have q71 := fun (q68 : Tropic.Good q7 false false q17) => have q69 := (Tropic.Step.of_zero q7 q16 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 q16 q17 699999999 rfl) q68) :);
                                                               (@Iff.mp (0 < q16) (¬Tropic.Good q7 true true q16) (Tropic.Op.ltNot q7 q42 q16) (@And.left _ _ idx_growth) q69 :)
                                                             have q72 := Tropic.Mag.ofUnit _ _ q46 _ (Tropic.Mag.ofInv _ _ _ _ q62 _ _ q67 rfl q71)
                                                             have q73 := Tropic.spot_intro q7 q23 7 q15 2800000021 rfl rfl
                                                             have q74 := Tropic.spot_intro q7 q23 8 q18 2800000021 rfl rfl
                                                             have q77 := fun (q75 : Tropic.Good q7 false false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q7 true true q15) (Tropic.Op.ltNot q7 q42 q15) (@And.left _ _ (@logQ_large _))
                                                               (Tropic.Step.of_zero q7 q15 true q75)
                                                             have q81 := fun (q78 : Tropic.Good q7 false false q20) => have q79 := (Tropic.Step.of_zero q7 q16 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 q16 q17 699999999 rfl)
                                                               (@Iff.mp _ _ (@Tropic.Step.inv_good q7 q17 q20 rfl _ _) q78)) :);
                                                               (@Iff.mp (0 < q16) (¬Tropic.Good q7 true true q16) (Tropic.Op.ltNot q7 q42 q16) (@And.left _ _ idx_growth) q79 :)
                                                             have q82 := Tropic.Step.prod_nz q7 q15 q20 q18 (Tropic.Op.divRow q7 q15 q17) q77 q81
                                                             have q83 := Tropic.Mag.ofMul _ _ _ _ q73 _ _ q67 _ _ q74 (Tropic.Op.divRow q7 q15 q17) q82
                                                             have q84 := Tropic.Mag.ofUnit _ _ q46 _ (Tropic.Mag.negUnit _ _ _ q83)
                                                             have q85 := Tropic.Mag.plus _ _ _ _ q66 _ (Tropic.Mag.plus _ _ _ _ q72 _ q84)
                                                             have q86 := Tropic.spot_intro q7 q23 9 (Tropic.Step.cost q7 q16) 2800000021 rfl rfl
                                                             have q87 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q7 q46 _ q21 (@Tropic.Mag.rootMark q7 q46))
                                                             have q88 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q86 q87) 700000000
                                                             have q89 := Tropic.Mag.plus _ _ _ _ q88 _ (@Tropic.Mag.times q7 q23 q46 _ (@Tropic.Mag.weak q7 q23 q46 q12 q16 _ q61 _ _ q86 (@Tropic.Step.cost_lb q7 q16) q65
                                                               (Tropic.Mag.twoMark q7 q46)) 700000000)
                                                             have q91 := Tropic.Lin.ofZero _ _ false q19 _ (@Tropic.Lin.rzNeg q7 q23 _ (@Tropic.Lin.radd q7 q23 _ _ (@Tropic.spot_intro q7 q23 18 _ 2800000021 rfl rfl) q19 _ q60 q15 _ q73
                                                               (@Tropic.Op.subRow q7 q15 q19)))
                                                             have q92 := Tropic.spot_intro q7 q23 18 (Tropic.Op.sub q7 q15 q19) 2800000021 rfl rfl
                                                             have q93 := @Iff.mp _ (Tropic.Good q7 false false (Tropic.Op.sub q7 q15 q19)) (Tropic.Op.eqSub q7 q15 q19) (chainLog_def 510000000)
                                                             have q95 := @Nat.le_of_ble_eq_true (Nat.succ 509999999) 510000000 rfl
                                                             have q96 := @Iff.mp _ (¬Tropic.Cmp q7 q21 q19 q8) (@Iff.refl _) (chainLog_gap q95)
                                                             have q98 := fun (q90 : ¬Tropic.Cmp q7 q12 q19 q15) => have q94 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000021 7)))
                                                               (Tropic.Lin.ofSmall _ _ false _ true _ _ q73 q90) (Tropic.Pack.spot (Nat.pow 2800000021 18)) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q92 q93) :);
                                                               (Tropic.Lin.finish q7 q23 false q19 true (Tropic.Pack.spot (Nat.pow 2800000021 1)) q60 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                  (Nat.pow 2800000021 18)) (Tropic.Pack.spot (Nat.pow 2800000021 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000021 7))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                  (Tropic.Pack.spot (Nat.pow 2800000021 7))) (Tropic.Pack.spot (Nat.pow 2800000021 18)))) (Tropic.Lin.plus _ _ _ _ _ q91 _ q94) 0 (@Tropic.checked q7 q23 _ 2800000021 rfl rfl)
                                                                  (Tropic.Step.cmp_z _ _ _ _ q96) :)
                                                             have q99 := Tropic.Mag.weak _ _ _ _ _ _ q60 _ _ q73 (Classical.byContradiction q98) (Tropic.Step.cmp_z _ _ _ _ q96) (Tropic.Mag.twoMark q7 q46)
                                                             have q102 := Tropic.checked q7 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000021 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000021 0))))
                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2800000021 4)) 700000000) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 2800000021 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000021 5)) (Tropic.Pack.spot (Nat.pow 2800000021 6))) (Tropic.Pack.swap
                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000021 7)) (Tropic.Pack.spot (Nat.pow 2800000021 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 2800000021 8))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000021 9))) 700000000) (Tropic.Pack.times
                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000021 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000021 4)))) 700000000)) (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.spot (Nat.pow 2800000021 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000021 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000021 0))
                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000021 8)))))))) 2800000021 rfl rfl
                                                             have q105 := fun (q28 : Tropic.Cmp q7 q12 q18 q8) => have q100 := (Tropic.Mag.weak _ _ _ _ _ _ q74 _ _ (Tropic.spot_intro q7 q23 0 q8 2800000021 rfl rfl) q28 q82
                                                               (Tropic.Mag.twoMark q7 q46) :); have q101 := (Tropic.Mag.plus _ _ _ _ q89 _ (Tropic.Mag.plus _ _ _ _ q99 _ q100) :); have q103 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                               (Tropic.spot_intro q7 q23 0 q8 2800000021 rfl rfl) _ _ q60 q96 q10 _ (Tropic.Mag.plus _ _ _ _ q85 _ q101) q102 :); have q104 := (Tropic.Mag.joinOut _ _ _ _
                                                               (Tropic.Mag.joinOut _ _ _ _ q50 q59) q103 :); (Tropic.Mag.finish _ _ q104 :)
                                                             have q106 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q23 0 q8 2800000021 rfl rfl) q105
                                                             have q107 := Tropic.Lin.plus _ _ _ _ _ q27 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000021 0))) q106
                                                             have q111 := fun (q109 : ¬Tropic.Good q7 true false (Tropic.Op.sub q7 (q4 + 1) q18)) => Iff.mp (@Tropic.Op.ltNot q7 q18 _) (@And.right _ _ (@ln_Slack_bound _)) (@Iff.mpr _ _
                                                               (@Tropic.Op.leSub q7 _ q18) (@Tropic.Step.sign_cover q7 _ q109))
                                                             have q112 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro q7 q23 16 _ 2800000021 rfl rfl) (Classical.byContradiction q111)
                                                             have q117 := fun (q115 : ¬Tropic.Good q7 true false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q7 true true q15) (Tropic.Op.ltNot q7 q42 q15) (@And.left _ _ (@logQ_large _))
                                                               (Tropic.Step.sign_cover _ _ q115)
                                                             have q118 := Tropic.Step.prod_sign q7 q15 q20 q18 (Tropic.Op.divRow q7 q15 q17) false false (Classical.byContradiction q117) (@Iff.mpr _ _
                                                               (@Tropic.Step.inv_good q7 q17 q20 rfl _ _) (@Tropic.Step.pow_even q7 q16 q17 350000000 rfl))
                                                             have q120 := fun (q114 : Tropic.Good q7 true true q18) => Tropic.Step.prod_nz q7 q15 q20 q18 (Tropic.Op.divRow q7 q15 q17) q77 q81 (Tropic.Step.sign_zero _ _ q118 q114)
                                                             have q122 := fun (q14 : ¬Tropic.Promo q7 true q18 q4) => have q108 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q23 2 q4 2800000021 rfl rfl) q14 :);
                                                               have q113 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000021 2))) q108 (Tropic.Pack.spot (Nat.pow 2800000021 16)) q112 :);
                                                               (Tropic.Lin.finish q7 q23 true q18 true (Tropic.Pack.spot (Nat.pow 2800000021 8)) (@Tropic.spot_intro q7 _ 8 q18 2800000021 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000021 2)) (Tropic.Pack.spot (Nat.pow 2800000021 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                  (Nat.pow 2800000021 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000021 16)) (Tropic.Pack.spot (Nat.pow 2800000021 8)))
                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000021 15)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000021 0)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                  (Tropic.Pack.spot (Nat.pow 2800000021 2))) (Tropic.Pack.spot (Nat.pow 2800000021 16)))) (Tropic.Lin.plus _ _ _ _ _ q107 _ q113) 0
                                                                  (@Tropic.checked q7 q23 _ 2800000021 rfl rfl) q120 :)
                                                             have q123 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q122)
                                                             have q124 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q21 q16) (chainLog 0))
                                                             have q128 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q21 q16) (chainLog 0))
                                                             have q129 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q128)
                                                             have q130 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q86 q129) 700000000
                                                             have q131 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q23 _ _ (Tropic.Mag.negUnit _ _ _ q83)) _ q130
                                                             have q132 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q23 _ _ (Tropic.Mag.ofInv _ _ _ _ q62 _ _ q67 rfl q71)) _ q131
                                                             have q133 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 q23 _ _ (@Tropic.Mag.weak q7 q23 _ q12 q16 _ q61 _ _ q86 (@Tropic.Step.cost_lb q7 q16) q65 q124) 700000000) _
                                                               (@Tropic.Mag.plus q7 q23 _ _ (@Tropic.Mag.marked q7 q23 _ q21 _ (@Tropic.spot_intro q7 q23 10 _ 2800000021 rfl rfl) (@Tropic.Mag.leftMark q7 _ q21 q16
                                                               (Tropic.Mag.leftMark _ _ _ _ q128))) _ (@Tropic.Mag.weak q7 q23 _ q12 q21 _ q51 _ _ (@Tropic.spot_intro q7 q23 10 _ 2800000021 rfl rfl) (Tropic.Step.cost_lb q7 q21)
                                                               (Tropic.Step.cmp_z _ _ _ _ q55) q124))
                                                             have q135 := Tropic.spot_intro q7 q23 19 (Tropic.Op.sub q7 q3 q21) 2800000021 rfl rfl
                                                             have q136 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q3 q21) (@chainLog_def _))
                                                             have q140 := fun (q134 : ¬Tropic.Promo q7 true q3 q21) => have q137 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000021 11)))
                                                               (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q51 q134) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000021 19))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q135 q136) :);
                                                               have q138 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q23 _ q3 _ (@Tropic.Lin.radd q7 q23 _ _ (@Tropic.spot_intro q7 q23 19 _ 2800000021 rfl rfl) q21 _ q51 q3 _
                                                               (Tropic.spot_intro q7 q23 3 q3 2800000021 rfl rfl) (@Tropic.Op.subRow q7 q3 q21))) _ q137 :);
                                                               (Tropic.Lin.finish q7 q23 true q3 true (Tropic.Pack.spot (Nat.pow 2800000021 3)) (Tropic.spot_intro q7 q23 3 q3 2800000021 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000021 19)) (Tropic.Pack.spot (Nat.pow 2800000021 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000021 3))))
                                                                  (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000021 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000021 19))))) q138 0
                                                                  (@Tropic.checked q7 q23 _ 2800000021 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q7 q42 q3) (@And.left _ _ (@logQ_large _))) :)
                                                             have q141 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q140)
                                                             have q144 := fun (q142 : Tropic.Good q7 false false q3) => @Iff.mp (0 < q3) (¬Tropic.Good q7 true true q3) (Tropic.Op.ltNot q7 q42 q3) (@And.left _ _ (@logQ_large _))
                                                               (Tropic.Step.of_zero q7 q3 true q142)
                                                             have q145 := Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q7 q23 3 q3 2800000021 rfl rfl) _ _ q51 q141 q144 q124
                                                             have q146 := Tropic.Mag.plus _ _ _ _ q145 _ (@Tropic.Mag.weak q7 q23 _ q12 q18 _ q74 q4 _ (Tropic.spot_intro q7 q23 2 q4 2800000021 rfl rfl) q123 q82 q124)
                                                             have q147 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 q23 _ q12 q19 _ q60 q15 _ q73 (Classical.byContradiction q98) (Tropic.Step.cmp_z _ _ _ _ q96) q124) _ q146
                                                             have q149 := Tropic.checked q7 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000021 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000021 0))))
                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000021 0)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000021 3))
                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000021 2)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2800000021 4)) 700000000) (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 2800000021 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000021 5)) (Tropic.Pack.spot (Nat.pow 2800000021 6)))
                                                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000021 7)) (Tropic.Pack.spot (Nat.pow 2800000021 6))) (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 2800000021 8))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000021 9))) 700000000)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000021 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000021 4)))) 700000000) (Tropic.Pack.plus
                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000021 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000021 10)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 2800000021 11)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000021 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000021 1))))
                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2800000021 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000021 3)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                               (Nat.pow 2800000021 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2800000021 8))))))))) 2800000021 rfl rfl
                                                             have q151 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q23 _ _ (@Tropic.Mag.ofUnit q7 q23 _ _ q52) _ (@Tropic.Mag.marked q7 q23 _ _ _ q45
                                                               (@Tropic.Mag.rightMark q7 _ _ _ q128))) _ (@Tropic.Mag.plus q7 q23 _ _ (@Tropic.Mag.weak q7 q23 _ q12 _ _ q32 _ _ q45 (Tropic.Step.cost_lb q7 (chainLog 0))
                                                               (Tropic.Step.cmp_link _ q12 _ _ q40 q44) q124) _ (@Tropic.Mag.weak q7 q23 _ q12 q22 _ q29 _ _ q32 q40 q44 q124))
                                                             have q152 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q23 0 q8 2800000021 rfl rfl) _ _ q29 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                               (@And.right _ _ idx_growth))) q10 _ q151 (@Tropic.checked q7 q23 _ 2800000021 rfl rfl)
                                                             have q153 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q23 _ _ q52) _ (@Tropic.Mag.plus q7 q23 _ _ (@Tropic.Mag.marked q7 q23 _ q21 _
                                                               (@Tropic.spot_intro q7 q23 10 _ 2800000021 rfl rfl) (@Tropic.Mag.leftMark q7 _ q21 q16 (Tropic.Mag.leftMark _ _ _ _ q128))) _ (@Tropic.Mag.weak q7 q23 _ q12 q21 _ q51 _ _
                                                               (@Tropic.spot_intro q7 q23 10 _ 2800000021 rfl rfl) (Tropic.Step.cost_lb q7 q21) (Tropic.Step.cmp_z _ _ _ _ q55) q124))
                                                             have q154 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q23 0 q8 2800000021 rfl rfl) _ _ q51 q55 q10 _ q153 q58
                                                             have q156 := fun (q1 : ¬Much 2 q3 q4) => have q13 := (fun (q11 : ¬Tropic.Cmp q7 q12 q4 q3) => q1 (@Iff.mpr _ _ (@Iff.refl _) q11) :); have q125 := (Tropic.Mag.weak _ _ _ _ _ _
                                                               (Tropic.spot_intro q7 q23 2 q4 2800000021 rfl rfl) _ _ (Tropic.spot_intro q7 q23 3 q3 2800000021 rfl rfl) (Classical.byContradiction q13)
                                                               (Tropic.Step.cmp_link _ q12 _ _ q123 q82) q124 :); have q126 := (Tropic.Mag.plus _ _ _ _ q125 _ (@Tropic.Mag.ofUnit q7 q23 _ _
                                                               (Tropic.Mag.ofPow _ _ _ _ q61 _ _ q62 _ rfl q65)) :); have q127 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _
                                                               (@Tropic.spot_intro q7 _ 0 q8 2800000021 rfl rfl))) _ q126 :); have q148 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q127 _ q132) _
                                                               (Tropic.Mag.plus _ _ _ _ q133 _ q147) :); have q150 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q23 0 q8 2800000021 rfl rfl) _ _ q60 q96 q10 _ q148 q149 :);
                                                               have q155 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q150 q152) q154 :); (Tropic.Mag.finish _ _ q155 :)
                                                             exact Classical.byContradiction q156)
example : SlackS 400 < SlackS 300 := by (set_option backward.isDefEq.respectTransparency false in
                                         have q2 := Slack_gap (@Nat.le_of_ble_eq_true (Nat.succ 300) 400 rfl)
                                         have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                         let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                         let q5 := Slack 400
                                         let q6 := Tropic.Step.one q4
                                         have q7 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Slack 300) q6) (@Iff.refl _) q2
                                         let q8 := Scale.v (SlackS 300)
                                         have q9 := Tropic.Step.cmp_link q4 q8 (Slack 300) q6 (@And.right _ _ (@SlackS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q7)
                                         let q10 := Scale.v (SlackS 400)
                                         let q11 := Tropic.Step.cost q4 q10
                                         let q12 := Tropic.Step.cost q4 q8
                                         have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                         let q14 := Tropic.Op.sub q4 2 q10
                                         let q15 := Tropic.Op.sub q4 2 q8
                                         let q16 : (Tropic.Basis q4) := { base := 11, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q11) fun h => q6) (Tropic.fork q4 2 (fun h => q10) (Tropic.fork q4 3 (fun h => q12)
                                                                            fun h => q8))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Slack 300) fun h => q5) (Tropic.fork q4 7 (fun h => 2) (Tropic.fork q4 8 (fun h => q14) fun h =>
                                           q15))) }
                                         have q17 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q16 1 q6 11 rfl rfl)
                                         have q18 := Tropic.Mag.ofUnit _ _ q5 _ (Tropic.Mag.negUnit _ _ _ q17)
                                         have q22 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzPlus q4 q16 _ (@Tropic.Lin.rscale q4 q16 _ _ (@Tropic.spot_intro q4 q16 7 _ 11 rfl rfl) q6 _ (Tropic.spot_intro q4 q16 1 q6 11 rfl rfl) 1 2
                                           (@Tropic.Op.castRow q4 2)) _ (@Tropic.Lin.radd q4 q16 q15 _ (@Tropic.spot_intro q4 q16 9 q15 11 rfl rfl) q8 _ (Tropic.spot_intro q4 q16 4 q8 11 rfl rfl) _ _
                                           (@Tropic.spot_intro q4 q16 7 _ 11 rfl rfl) (@Tropic.Op.subRow q4 _ q8)))
                                         have q24 := @Iff.mp _ (Tropic.Good q4 true true q15) (Tropic.Op.leSub q4 2 q8) (Scale.two_le (SlackS 300))
                                         have q25 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q4 q16 9 q15 11 rfl rfl) q24
                                         have q28 := fun (q21 : ¬Tropic.Promo q4 true q6 q8) => have q23 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q16 4 q8 11 rfl rfl) q21 :); have q26 := (Tropic.Lin.plus q4 q16 true q6
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q23 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))) q25 :);
                                           (Tropic.Lin.finish q4 q16 true q6 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q4 q16 1 q6 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                              (Tropic.Pack.spot (Nat.pow 11 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 9))
                                              (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap
                                              (Tropic.Pack.spot (Nat.pow 11 9))))) (Tropic.Lin.plus _ _ _ _ _ q22 _ q26) 1 (@Tropic.checked q4 q16 _ 11 rfl rfl) (Tropic.Step.pos_one q4) :)
                                         have q29 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q28)
                                         let q30 := Tropic.Step.two q4
                                         have q32 := @Iff.mp _ (¬Tropic.Cmp q4 (Q 509999999) q5 q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                                         have q35 := fun (q33 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _ (@Slack_growth _))
                                           (Tropic.Step.of_zero q4 q5 true q33)
                                         have q36 := Tropic.Mag.ofUnit _ _ (Q 509999999) _ (Tropic.Mag.negUnit _ _ _ q17)
                                         have q39 := fun (q37 : Tropic.Good q4 false false q11) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q37)
                                         have q44 := fun (q31 : Tropic.Cmp q4 q30 q11 q6) => have q40 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q16 0 q11 11 rfl rfl) _ _ (Tropic.spot_intro q4 q16 1 q6 11 rfl rfl) q31 q39
                                           (Tropic.Mag.twoMark q4 (Q 509999999)) :); have q41 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q16 0 q11 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q36 _ q40)
                                           (@Tropic.checked q4 q16 _ 11 rfl rfl) :); have q42 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q16 6 q5 11 rfl rfl) _ _ (Tropic.spot_intro q4 q16 1 q6 11 rfl rfl) (@And.right _ _
                                           (@SlackS_cmp _)) q35 q41 :); have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q16 1 q6 11 rfl rfl) _ _ (Tropic.spot_intro q4 q16 6 q5 11 rfl rfl) q32 q9 _ q42
                                           (@Tropic.checked q4 q16 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q43 :)
                                         have q45 := Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q4 q16 0 q11 11 rfl rfl) _ _ (Tropic.spot_intro q4 q16 2 q10 11 rfl rfl) (Tropic.Step.cost_ub _ _ q44) q39 (Tropic.Mag.twoMark q4 q5)
                                         have q47 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzPlus q4 q16 _ (@Tropic.Lin.rscale q4 q16 _ _ (@Tropic.spot_intro q4 q16 7 _ 11 rfl rfl) q6 _ (Tropic.spot_intro q4 q16 1 q6 11 rfl rfl) 1 2
                                           (@Tropic.Op.castRow q4 2)) _ (@Tropic.Lin.radd q4 q16 q14 _ (@Tropic.spot_intro q4 q16 8 q14 11 rfl rfl) q10 _ (Tropic.spot_intro q4 q16 2 q10 11 rfl rfl) _ _
                                           (@Tropic.spot_intro q4 q16 7 _ 11 rfl rfl) (@Tropic.Op.subRow q4 _ q10)))
                                         have q49 := @Iff.mp _ (Tropic.Good q4 true true q14) (Tropic.Op.leSub q4 2 q10) (Scale.two_le (SlackS 400))
                                         have q50 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q4 q16 8 q14 11 rfl rfl) q49
                                         have q53 := fun (q46 : ¬Tropic.Promo q4 true q6 q10) => have q48 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q16 2 q10 11 rfl rfl) q46 :); have q51 := (Tropic.Lin.plus q4 q16 true q6
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q48 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))) q50 :);
                                           (Tropic.Lin.finish q4 q16 true q6 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q4 q16 1 q6 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                              (Tropic.Pack.spot (Nat.pow 11 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8))
                                              (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap
                                              (Tropic.Pack.spot (Nat.pow 11 8))))) (Tropic.Lin.plus _ _ _ _ _ q47 _ q51) 1 (@Tropic.checked q4 q16 _ 11 rfl rfl) (Tropic.Step.pos_one q4) :)
                                         have q54 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q53)
                                         have q55 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q16 2 q10 11 rfl rfl) _ _ (Tropic.spot_intro q4 q16 1 q6 11 rfl rfl) (@And.left _ _ (@SlackS_cmp _))
                                           (Tropic.Step.cmp_link _ q30 _ _ q54 q9) (Tropic.Mag.rootMark q4 q5)
                                         have q56 := Tropic.Mag.plus _ _ _ _ q18 _ (Tropic.Mag.plus _ _ _ _ q45 _ q55)
                                         have q57 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q16 0 q11 11 rfl rfl) _ q56 (@Tropic.checked q4 q16 _ 11 rfl rfl)
                                         have q60 := Tropic.spot_intro q4 q16 5 (Slack 300) 11 rfl rfl
                                         have q63 := fun (q61 : Tropic.Good q4 false false q12) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q61)
                                         have q68 := fun (q59 : Tropic.Cmp q4 q30 q12 q6) => have q64 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q16 3 q12 11 rfl rfl) _ _ (Tropic.spot_intro q4 q16 1 q6 11 rfl rfl) q59 q63
                                           (Tropic.Mag.twoMark q4 q5) :); have q65 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q16 3 q12 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q18 _ q64)
                                           (@Tropic.checked q4 q16 _ 11 rfl rfl) :); have q66 := (Tropic.Mag.weak _ _ _ _ _ _ q60 _ _ (Tropic.spot_intro q4 q16 1 q6 11 rfl rfl) (@And.right _ _ (@SlackS_cmp _))
                                           (Tropic.Step.cmp_z _ _ _ _ q7) q65 :); have q67 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q16 1 q6 11 rfl rfl) _ _ q60 q7 q9 _ q66 (@Tropic.checked q4 q16 _ 11 rfl rfl) :);
                                           (Tropic.Mag.finish _ _ q67 :)
                                         have q69 := Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q4 q16 3 q12 11 rfl rfl) _ _ (Tropic.spot_intro q4 q16 4 q8 11 rfl rfl) (Tropic.Step.cost_ub _ _ q68) q63 (Tropic.Mag.twoMark q4 q5)
                                         have q73 := Tropic.checked q4 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                           (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) 11 rfl rfl
                                         have q75 := fun (q1 : ¬SlackS 400 < SlackS 300) => have q20 := (fun (q19 : ¬Tropic.Cmp q4 q10 q8 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q19) :); have q58 := (Tropic.Mag.weak _ _ _ _ _ _
                                           (Tropic.spot_intro q4 q16 4 q8 11 rfl rfl) _ _ (Tropic.spot_intro q4 q16 1 q6 11 rfl rfl) (Classical.byContradiction q20) (Tropic.Step.cmp_link _ q30 _ _ q29 q9) q57 :);
                                           have q70 := (Tropic.Mag.plus _ _ _ _ q18 _ (Tropic.Mag.plus _ _ _ _ q58 _ q69) :); have q71 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 3 _ 11 rfl rfl) _ q70
                                           (@Tropic.checked q4 q16 _ 11 rfl rfl) :); have q72 := (Tropic.Mag.weak _ _ _ _ _ _ q60 _ _ (Tropic.spot_intro q4 q16 1 q6 11 rfl rfl) (And.right (SlackS_cmp 300))
                                           (Tropic.Step.cmp_z _ _ _ _ q7) q71 :); have q74 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q16 1 q6 11 rfl rfl) _ _ q60 q7 q9 _ q72 q73 :); (Tropic.Mag.finish _ _ q74 :)
                                         exact Classical.byContradiction q75)

/-- Cloud cardinal surrogate with slack bits in its logarithm. -/
@[expose] def Cloud (i : ℕ) : ℝˢ := hexp (Slack i)

theorem hlog_Cloud (i : ℕ) :
    hlog (Cloud i) = Slack i := by
  unfold Cloud; (suffices q0 : ∀ (capture : ℝ), Real.log (Real.exp capture) = capture from (by
                    set_option backward.isDefEq.respectTransparency false in
                    let q4 := Slack i
                    have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 q4 q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q4 _ q2
                      (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 q4) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hexp q4) _ (fun i => Real.exp (q2 i))
                      (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (hexp q4)) _ q7 :); have q10 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (hlog (hexp q4)) _ _ _ q8 q3) (fun
                      (q9 : ShelfModel.Sample) => q0 (q2 q9)) :); (Transfer.doneBase q1 _ q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q11 :)
                    exact Transfer.doneClose _ _ q13); intro capture); exact Real.log_exp _

theorem Cloud_pos (i : ℕ) : 0 < Cloud i := by
  unfold Cloud; (suffices q0 : ∀ (capture : ℝ), 0 < Real.exp capture from (by
                    set_option backward.isDefEq.respectTransparency false in
                    have q13 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q11 := (fun
                      (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 (Slack i) q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Slack i) _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                      have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 (Slack i)) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hexp (Slack i)) _ (fun i => Real.exp (q2 i)) q4 q6 :);
                      have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :); have q10 := (Transfer.finish _ _ q8 (fun (q9 : ShelfModel.Sample) => q0 (q2 q9)) :); (Transfer.doneBase q1 _ q10 :) :);
                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q11 :)
                    exact Transfer.doneClose _ _ q13); intro capture); exact Real.exp_pos _

theorem Q_Cloud_gap (j i : ℕ) : 1 ≺ₐ[Q j] Cloud i := by
  rw [← Q_exp]
  apply hexp_gap
  · rw [Q_exp]; (set_option backward.isDefEq.respectTransparency false in
                 have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                 have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                 let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                 have q5 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => 2) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => Tropic.Op.sub q4 2 (Q j)) fun h => Q j) }) 0 2 11 rfl rfl
                 have q6 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => 2) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => Tropic.Op.sub q4 2 (Q j)) fun h => Q j) }) 1
                   (Tropic.Step.one q4) 11 rfl rfl
                 have q7 := Tropic.Lin.rscale _ _ _ _ q5 _ _ q6 _ _ (Tropic.Op.castRow q4 2)
                 have q8 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 2 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 3 _ 11 rfl rfl) _ _ q5 (@Tropic.Op.subRow q4 _ _))
                 have q9 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q7) _ q8
                 have q10 := Tropic.Lin.ofSmall _ _ true _ true _ _ q6 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large j)))
                 have q11 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q10 2
                 have q15 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => 2) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => Tropic.Op.sub q4 2 (Q j)) fun h => Q j) }) 2
                   (Tropic.Op.sub q4 2 (Q j)) 11 rfl rfl
                 have q20 := fun (q1 : ¬2 ≤ Q j) => have q14 := (fun (q12 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 2 (Q j))) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ _) (@Tropic.Step.sign_cover q4 _ q12)) :);
                   have q16 := (Tropic.Lin.ofGood _ _ _ (Q j) _ _ _ q15 (Classical.byContradiction q14) :); have q17 := (Tropic.Lin.plus _ _ _ _ _ q11 (Tropic.Pack.spot (Nat.pow 11 2)) q16 :); have q18 := (Tropic.Lin.plus _ _ _ _ _
                   (Tropic.Lin.ofZero _ _ true (Q j) _ q9) _ q17 :); (Tropic.Lin.finish q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => 2) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => Tropic.Op.sub q4 2
                                                                        (Q j)) fun h => Q j) }) true (Q j) true (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro _ _ 3 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                                        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2)))) (Tropic.Pack.swap
                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))))
                                                                        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) 2) (Tropic.Pack.spot (Nat.pow 11 2)))) q18 0
                                                                        (@Tropic.checked q4 _ _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ _) (@And.left _ _ (@Q_large j))) :)
                 exact Classical.byContradiction q20)
  · (set_option backward.isDefEq.respectTransparency false in
     have q2 := fun (q1 : ¬0 < Slack i) => q1 (@And.left _ _ (@Slack_growth i))
     exact Classical.byContradiction q2)
  · rw [← hlog_Q]; (set_option backward.isDefEq.respectTransparency false in
                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                    let q3 := hlog (Q j)
                    let q4 := Slack i
                    have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                    let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                    let q8 := Tropic.Step.one q7
                    have q10 := fun (q5 : Tropic.Good q7 false false q8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q5)
                    let q11 := Q 509999999
                    let q12 := Q 0
                    let q13 : (Tropic.Basis q7) := { base := 9, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q11) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q11) fun h => q4)) (Tropic.fork q7 5
                      (Tropic.fork q7 4 (fun h => q3) fun h => Tropic.Step.cost q7 q3) (Tropic.fork q7 6 (fun h => q12) fun h => Tropic.Step.cost q7 q12)) }
                    have q14 := Tropic.spot_intro q7 q13 2 (Tropic.Step.cost q7 q11) 9 rfl rfl
                    let q15 := Tropic.Mag.join q7 (Tropic.Mag.join q7 q12 q11) q3
                    have q16 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q7 q15)
                    have q17 := Tropic.Mag.marked _ _ _ _ _ q14 (Tropic.Mag.rightMark _ _ _ _ q16)
                    have q18 := @Nat.le_of_ble_eq_true (Nat.succ 0) 509999999 rfl
                    have q19 := @Iff.mp _ (¬Tropic.Cmp q7 q12 q11 q8) (@Iff.refl _) (Q_gap q18)
                    let q20 := Tropic.Step.two q7
                    have q21 := Tropic.Mag.weak q7 q13 q15 q20 q11 (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.spot_intro q7 q13 1 q11 9 rfl rfl) (Tropic.Step.cost q7 q11) (Tropic.Pack.spot (Nat.pow 9 2)) q14 (Tropic.Step.cost_lb q7 q11)
                      (Tropic.Step.cmp_z _ _ _ _ q19) (Tropic.Mag.twoMark q7 q15)
                    have q22 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ (@Tropic.spot_intro q7 _ 0 q8 9 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q17 _ q21)
                    have q23 := Tropic.checked q7 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0))
                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                    have q24 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q13 0 q8 9 rfl rfl) _ _ (Tropic.spot_intro q7 q13 1 q11 9 rfl rfl) q19 q10 _ q22 q23
                    have q25 := @Iff.mp _ (¬Tropic.Cmp q7 q11 q4 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth i)))
                    have q26 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q13 0 q8 9 rfl rfl)
                    let q30 := Tropic.Step.zero q7
                    have q32 := fun (q29 : Tropic.Good q7 false false q4) => @Iff.mp (0 < q4) (¬Tropic.Good q7 true true q4) (Tropic.Op.ltNot q7 q30 q4) (@And.left _ _ (@Slack_growth i)) (Tropic.Step.of_zero q7 q4 true q29)
                    have q35 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q13 5 _ 9 rfl rfl) (@Tropic.Mag.rightMark q7 q15 _ q3 (Tropic.Mag.rootMark q7 q15))
                    have q38 := fun (q36 : Tropic.Good q7 false false q3) => @Iff.mp (0 < q3) (¬Tropic.Good q7 true true q3) (Tropic.Op.ltNot q7 q30 q3) (@And.left _ _ (@logQ_large j)) (Tropic.Step.of_zero q7 q3 true q36)
                    have q39 := Tropic.Mag.weak _ _ _ q20 _ _ (Tropic.spot_intro q7 q13 4 q3 9 rfl rfl) _ _ (@Tropic.spot_intro q7 q13 5 _ 9 rfl rfl) (Tropic.Step.cost_lb q7 q3) q38 (Tropic.Mag.twoMark q7 q15)
                    have q42 := @Iff.mp _ (¬Tropic.Cmp q7 q3 q12 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@logQ_large j)))
                    have q43 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q13 7 _ 9 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q16)
                    have q46 := fun (q44 : Tropic.Good q7 false false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q7 true true q12) (Tropic.Op.ltNot q7 q30 q12) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q7 q12 true q44)
                    have q47 := Tropic.spot_intro q7 q13 7 (Tropic.Step.cost q7 q12) 9 rfl rfl
                    have q48 := Tropic.Mag.weak _ _ _ q20 _ _ (Tropic.spot_intro q7 q13 6 q12 9 rfl rfl) _ _ q47 (Tropic.Step.cost_lb q7 q12) q46 (Tropic.Mag.twoMark q7 q15)
                    have q49 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q15 _ q26) _ (Tropic.Mag.plus _ _ _ _ q43 _ q48)
                    have q50 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q13 0 q8 9 rfl rfl) _ _ (Tropic.spot_intro q7 q13 6 q12 9 rfl rfl) q42 q10 _ q49 (@Tropic.checked q7 q13 _ 9 rfl rfl)
                    have q52 := fun (q1 : ¬Much 2 q3 q4) => have q28 := (fun (q27 : ¬Tropic.Cmp q7 q20 q4 q3) => q1 (@Iff.mpr _ _ (@Iff.refl _) q27) :); have q33 := (Tropic.Mag.weak q7 q13 q15 q20 q4 (Tropic.Pack.spot (Nat.pow 9 3))
                      (Tropic.spot_intro q7 q13 3 q4 9 rfl rfl) q3 (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.spot_intro q7 q13 4 q3 9 rfl rfl) (Classical.byContradiction q28) q32 (Tropic.Mag.twoMark q7 q15) :);
                      have q34 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q15 _ q26) _ q33 :); have q40 := (Tropic.Mag.plus _ _ _ _ q34 _ (Tropic.Mag.plus _ _ _ _ q35 _ q39) :); have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _
                      (Tropic.spot_intro q7 q13 0 q8 9 rfl rfl) _ _ (Tropic.spot_intro q7 q13 3 q4 9 rfl rfl) q25 q10 _ q40 (@Tropic.checked q7 q13 _ 9 rfl rfl) :); have q51 := (Tropic.Mag.joinOut _ _ _ _
                      (Tropic.Mag.joinOut _ _ _ _ q24 q41) q50 :); (Tropic.Mag.finish _ _ q51 :)
                    exact Classical.byContradiction q52)

theorem Cloud_gap {i j : ℕ} (h : i < j) :
    1 ≺ₐ[Cloud j] Cloud i := by
  apply hexp_gap
  · change 2 ≤ Cloud j; (set_option backward.isDefEq.respectTransparency false in
                         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                         let q3 := Cloud j
                         have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                         let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                         let q7 := Tropic.Step.one q6
                         have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
                         have q11 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => 2) fun h => Tropic.Op.sub q6 2 q3) }) 2 2 11 rfl rfl
                         have q12 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => 2) fun h => Tropic.Op.sub q6 2 q3) }) 0 q7 11 rfl rfl
                         have q13 := Tropic.Lin.rscale _ _ _ _ q11 _ _ q12 _ _ (Tropic.Op.castRow q6 2)
                         have q14 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 3 _ 11 rfl rfl) q3 _ (@Tropic.spot_intro q6 _ 1 q3 11 rfl rfl) _ _ q11 (@Tropic.Op.subRow q6 _ q3))
                         have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ q14
                         have q19 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => 2) fun h => Tropic.Op.sub q6 2 q3) }) 3
                           (Tropic.Op.sub q6 2 q3) 11 rfl rfl
                         have q26 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 0) q3 q7) (@Iff.refl _) (Q_Cloud_gap 0 j)
                         have q27 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => 2) fun h => Tropic.Op.sub q6 2 q3) }) 1 q3 11 rfl rfl
                         have q29 := Tropic.checked q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => 2) fun h => Tropic.Op.sub q6 2 q3) }) (Tropic.Pack.plus (Tropic.Pack.plus
                           (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) 11 rfl rfl
                         have q31 := fun (q1 : ¬2 ≤ q3) => have q18 := (fun (q16 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 2 q3)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q6 _ q3) (@Tropic.Step.sign_cover q6 _ q16)) :);
                           have q20 := (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q19 (Classical.byContradiction q18) :); have q25 := (fun (q10 : ¬Tropic.Cmp q6 (Tropic.Step.two q6) q3 q7) => have q21 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q12 q10) 2 :); have q22 := (Tropic.Lin.plus _ _ _ _ _ q21 (Tropic.Pack.spot (Nat.pow 11 3)) q20 :); have q23 := (Tropic.Lin.plus _ _ _ _ _
                           (Tropic.Lin.ofZero _ _ true q3 _ q15) _ q22 :); (Tropic.Lin.finish q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => 2) fun h =>
                           Tropic.Op.sub q6 2 q3) }) true q3 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q6 _ 1 q3 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                           (Tropic.Pack.spot (Nat.pow 11 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 0)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3))
                           (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) 2) (Tropic.Pack.spot
                           (Nat.pow 11 3)))) q23 0 (@Tropic.checked q6 _ _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 _ q3) (@Cloud_pos j)) :) :); have q28 := (Tropic.Mag.weak _ _ _ _ _ _ q27 _ _ q12 (Classical.byContradiction q25)
                           (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Mag.twoMark q6 (Q 0)) :); have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ q27 q26 q9 _ q28 q29 :); (Tropic.Mag.finish _ _ q30 :)
                         exact Classical.byContradiction q31)
  · (set_option backward.isDefEq.respectTransparency false in
     have q2 := fun (q1 : ¬0 < Slack i) => q1 (@And.left _ _ (@Slack_growth i))
     exact Classical.byContradiction q2)
  · (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q3 := Slack j
     let q4 := Slack i
     have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
     have q9 := fun (q5 : Tropic.Good q7 false false (Tropic.Step.one q7)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q5)
     let q11 := Tropic.Step.two q7
     let q14 := Tropic.Step.zero q7
     have q16 := fun (q13 : Tropic.Good q7 false false q4) => @Iff.mp (0 < q4) (¬Tropic.Good q7 true true q4) (Tropic.Op.ltNot q7 q14 q4) (@And.left _ _ (@Slack_growth i)) (Tropic.Step.of_zero q7 q4 true q13)
     have q17 := Tropic.spot_intro q7 ({ base := 9, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) fun h => q4) (Tropic.fork q7 2 (fun h => q3) fun h => Tropic.Step.cost q7 q3) }) 1 q4 9 rfl rfl
     have q18 := Tropic.spot_intro q7 ({ base := 9, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) fun h => q4) (Tropic.fork q7 2 (fun h => q3) fun h => Tropic.Step.cost q7 q3) }) 2 q3 9 rfl rfl
     have q23 := fun (q21 : Tropic.Good q7 false false q3) => @Iff.mp (0 < q3) (¬Tropic.Good q7 true true q3) (Tropic.Op.ltNot q7 q14 q3) (@And.left _ _ (@Slack_growth j)) (Tropic.Step.of_zero q7 q3 true q21)
     have q24 := Tropic.Mag.weak _ _ _ q11 _ _ q18 _ _ (@Tropic.spot_intro q7 _ 3 _ 9 rfl rfl) (Tropic.Step.cost_lb q7 q3) q23 (Tropic.Mag.twoMark q7 q3)
     have q25 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 _ q3 q3 _ (@Tropic.spot_intro q7 _ 3 _ 9 rfl rfl) (@Tropic.Mag.rootMark q7 q3)) _ q24
     have q26 := Tropic.spot_intro q7 ({ base := 9, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) fun h => q4) (Tropic.fork q7 2 (fun h => q3) fun h => Tropic.Step.cost q7 q3) }) 0 (Tropic.Step.one q7) 9 rfl rfl
     have q27 := @Iff.mp _ (¬Tropic.Cmp q7 q3 q4 (Tropic.Step.one q7)) (@Iff.refl _) (Slack_gap h)
     have q28 := Tropic.checked q7 ({ base := 9, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) fun h => q4) (Tropic.fork q7 2 (fun h => q3) fun h => Tropic.Step.cost q7 q3) }) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 9 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))))) 9 rfl rfl
     have q30 := fun (q1 : ¬Much 2 q3 q4) => have q12 := (fun (q10 : ¬Tropic.Cmp q7 q11 q4 q3) => q1 (@Iff.mpr _ _ (@Iff.refl _) q10) :); have q19 := (Tropic.Mag.weak _ _ _ _ _ _ q17 _ _ q18 (Classical.byContradiction q12) q16
       (Tropic.Mag.twoMark q7 q3) :); have q20 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ q3 _ (@Tropic.Mag.ofOne q7 _ _ (@Tropic.spot_intro q7 _ 0 _ 9 rfl rfl))) _ q19 :);
       have q29 := (Tropic.Mag.forceOut _ _ _ _ _ _ q26 _ _ q17 q27 q9 _ (Tropic.Mag.plus _ _ _ _ q20 _ q25) q28 :); (Tropic.Mag.finish _ _ q29 :)
     exact Classical.byContradiction q30)

theorem Slack_horizon_gap {i : ℕ} (h : 0 < i) : 1 ≺ₐ[Slack i] logHorizonCore := by
  rw [← exp_ln_Slack]
  apply hexp_gap
  · rw [exp_ln_Slack]; (set_option backward.isDefEq.respectTransparency false in
                        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                        let q3 := Slack i
                        have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                        let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                        let q6 := Tropic.Step.one q5
                        have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 509999999) q3 q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth i)))
                        have q10 := fun (q8 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q8)
                        let q12 := Tropic.Op.sub q5 2 q3
                        let q13 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q3) (Tropic.fork q5 2 (fun h => 2) fun h => q12) }
                        have q14 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q13 2 2 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 0 q6 11 rfl rfl) _ _ (Tropic.Op.castRow q5 2)
                        have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q13 3 q12 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 1 q3 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 2 2 11 rfl rfl) (Tropic.Op.subRow q5 2 q3)
                        have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ (Tropic.Lin.rzNeg _ _ _ q15)
                        have q29 := fun (q27 : Tropic.Good q5 false false q3) => @Iff.mp (0 < q3) (¬Tropic.Good q5 true true q3) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q3) (@And.left _ _ (@Slack_growth i))
                          (Tropic.Step.of_zero q5 q3 true q27)
                        have q31 := Tropic.checked q5 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) 11 rfl rfl
                        have q33 := fun (q1 : ¬2 ≤ q3) => have q21 := (fun (q19 : ¬Tropic.Good q5 true false q12) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 _ q3) (@Tropic.Step.sign_cover q5 q12 q19)) :);
                          have q22 := (Tropic.Lin.ofGood q5 q13 true q3 false q12 (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.spot_intro q5 q13 3 q12 11 rfl rfl) (Classical.byContradiction q21) :); have q26 := (fun (q11 : ¬Tropic.Cmp q5
                          (Tropic.Step.two q5) q3 q6) => have q17 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q13 0 q6 11 rfl rfl) q11 :); have q18 := (Tropic.Lin.times q5 q13 true q3 (Tropic.Pack.swap (Tropic.Pack.spot
                          (Nat.pow 11 0))) q17 2 :); have q23 := (Tropic.Lin.plus q5 q13 true q3 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) 2) q18 (Tropic.Pack.spot (Nat.pow 11 3)) q22 :);
                          have q24 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q3 _ q16) _ q23 :); (Tropic.Lin.finish q5 q13 true q3 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q5 _ 1 q3 11 rfl rfl)
                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 0)) 2))))
                          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.plus
                          (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) 2) (Tropic.Pack.spot (Nat.pow 11 3)))) q24 0 (@Tropic.checked q5 q13 _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q5 _ q3) (@And.left _ _
                          (@Slack_growth i))) :) :); have q30 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 1 q3 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 0 q6 11 rfl rfl) (Classical.byContradiction q26) q29
                          (Tropic.Mag.twoMark q5 (Q 509999999)) :); have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q13 0 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 1 q3 11 rfl rfl) q7 q10 _ q30 q31 :);
                          (Tropic.Mag.finish _ _ q32 :)
                        exact Classical.byContradiction q33)
  · (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 55)
     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 99998)
     let q4 : (Obj.El (fixed ℝ)) := 57 / 100000
     let q5 := hlog (Q 510000000)
     let q6 := q4 * q5
     have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q8 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
     have q9 := Tropic.Op.scaleMul _ _ _ _ _ _ (Tropic.Op.divRow q8 57 100000) (Tropic.Op.castRow q8 57)
     have q10 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q8 100000)
     have q11 := Tropic.Op.scaleMul q8 q4 q5 q6 100000 57 rfl (Tropic.Op.chain _ _ _ _ _ _ _ q9 q10)
     have q12 := Tropic.spot_intro q8 ({ base := 200115, env := Tropic.fork q8 0 (fun h => q6) fun h => q5 }) 0 q6 200115 rfl rfl
     have q13 := Tropic.spot_intro q8 ({ base := 200115, env := Tropic.fork q8 0 (fun h => q6) fun h => q5 }) 1 q5 200115 rfl rfl
     have q14 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rscale _ _ _ _ q12 _ _ q13 _ _ q11)
     have q19 := Tropic.checked q8 ({ base := 200115, env := Tropic.fork q8 0 (fun h => q6) fun h => q5 }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 200115 0)) 100000)
       (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 200115 1)) 57))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 200115 0))) 100000)) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 200115 1))) 57))) 200115 rfl rfl
     have q20 := @Iff.mp (0 < q5) (¬Tropic.Good q8 true true q5) (Tropic.Op.ltNot q8 (Tropic.Step.zero q8) q5) (@And.left _ _ (@logQ_large _))
     have q22 := fun (q1 : ¬0 < q6) => have q16 := (fun (q15 : ¬Tropic.Good q8 true true q6) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q8 _ q6) q15) :); have q17 := (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q12 (Classical.byContradiction q16) :);
       have q18 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 200115 0))) q17 100000 :);
       (Tropic.Lin.finish q8 ({ base := 200115, env := Tropic.fork q8 0 (fun h => q6) fun h => q5 }) true q5 true (Tropic.Pack.spot (Nat.pow 200115 1)) q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
          (Nat.pow 200115 0)) 100000) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 200115 1)) 57))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 200115 0))) 100000))
          (Tropic.Lin.plus _ _ _ _ _ q14 _ q18) 56 q19 q20 :)
     exact Classical.byContradiction q22)
  · have g := ln_Slack_gap h; rw [Slack_zero] at g; (set_option backward.isDefEq.respectTransparency false in
                                                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 55)
                                                     have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 99998)
                                                     let q5 : (Obj.El (fixed ℝ)) := 57 / 100000
                                                     let q6 := hlog (Q 510000000)
                                                     let q7 := q5 * q6
                                                     have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     let q10 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q9 }
                                                     let q11 := Tropic.Step.two q10
                                                     have q14 := Tropic.Op.scaleMul _ _ _ _ _ _ (Tropic.Op.divRow q10 57 100000) (Tropic.Op.castRow q10 57)
                                                     have q15 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q10 100000)
                                                     have q16 := Tropic.Op.scaleMul q10 q5 q6 q7 100000 57 rfl (Tropic.Op.chain _ _ _ _ _ _ _ q14 q15)
                                                     have q17 := Tropic.spot_intro q10 ({ base := 200115, env := Tropic.fork q10 0 (fun h => hlog (Slack i)) (Tropic.fork q10 1 (fun h => q6) fun h => q7) }) 2 q7 200115 rfl rfl
                                                     have q18 := Tropic.spot_intro q10 ({ base := 200115, env := Tropic.fork q10 0 (fun h => hlog (Slack i)) (Tropic.fork q10 1 (fun h => q6) fun h => q7) }) 1 q6 200115 rfl rfl
                                                     have q19 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rscale _ _ _ _ q17 _ _ q18 _ _ q16)
                                                     have q22 := fun (q13 : ¬Tropic.Promo q10 true q6 q7) => have q20 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 200115 2)))
                                                       (@Tropic.Lin.ofNotPromo q10 _ q6 _ q7 _ q17 q13) 100000 :); (Tropic.Lin.finish q10 ({ base := 200115, env := Tropic.fork q10 0 (fun h => hlog (Slack i)) (Tropic.fork q10 1 (fun h => q6)
                                                                                                                      fun h => q7) }) true q6 true (Tropic.Pack.spot (Nat.pow 200115 1)) (@Tropic.spot_intro q10 _ 1 q6 200115 rfl rfl)
                                                                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 200115 2)) 100000) (Tropic.Pack.swap
                                                                                                                      (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 200115 1)) 57))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                      (Nat.pow 200115 2))) 100000)) (Tropic.Lin.plus _ _ _ _ _ q19 _ q20) 56 (@Tropic.checked q10 _ _ 200115 rfl rfl)
                                                                                                                      (@Iff.mp _ _ (@Tropic.Op.ltNot q10 _ q6) (@And.left _ _ (@logQ_large _))) :)
                                                     have q23 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q22)
                                                     have q26 := fun (q24 : Tropic.Good q10 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q10 true true q6) (Tropic.Op.ltNot q10 (Tropic.Step.zero q10) q6) (@And.left _ _ (@logQ_large _))
                                                       (Tropic.Step.of_zero q10 q6 true q24)
                                                     have q28 := Tropic.spot_intro q10 ({ base := 200115, env := Tropic.fork q10 0 (fun h => hlog (Slack i)) (Tropic.fork q10 1 (fun h => q6) fun h => q7) }) 0 (hlog (Slack i)) 200115 rfl rfl
                                                     have q29 := @Iff.mp _ (¬Tropic.Cmp q10 q11 q6 (hlog (Slack i))) (@Iff.refl _) g
                                                     have q31 := Tropic.checked q10 ({ base := 200115, env := Tropic.fork q10 0 (fun h => hlog (Slack i)) (Tropic.fork q10 1 (fun h => q6) fun h => q7) }) (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 200115 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 200115 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 200115 0))
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 200115 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 200115 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 200115 1)))))) 200115 rfl rfl
                                                     have q33 := fun (q1 : ¬Much 2 (hlog (Slack i)) q7) => have q12 := (fun (q8 : ¬Tropic.Cmp q10 q11 q7 (hlog (Slack i))) => q1 (@Iff.mpr _ _ (@Iff.refl _) q8) :);
                                                       have q27 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q12) (Tropic.Step.cmp_link _ q11 _ _ q23 q26) :); have q30 := (Tropic.Mag.plus _ _ _ _
                                                       (@Tropic.Mag.weak q10 _ q11 q11 q7 _ q17 _ _ q28 (Classical.byContradiction q12) (Tropic.Step.cmp_link _ q11 _ _ q23 q26) (@Tropic.Mag.rootMark q10 q11)) _
                                                       (@Tropic.Mag.weak q10 _ q11 q11 q6 _ q18 q7 _ q17 q23 q26 (@Tropic.Mag.rootMark q10 q11)) :); have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ q28 _ _ q18 q29 q27 _ q30 q31 :);
                                                       (Tropic.Mag.finish _ _ q32 :)
                                                     exact Classical.byContradiction q33)

theorem Cloud_below {i : ℕ} (h : 0 < i) : BelowHorizon (Cloud i) := by
  have g : 1 ≺ₐ[Cloud i] hexp logHorizonCore := by
    apply hexp_gap
    · change 2 ≤ Cloud i; (set_option backward.isDefEq.respectTransparency false in
                           have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                           let q3 := Cloud i
                           have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                           let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                           let q7 := Tropic.Step.one q6
                           have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
                           have q11 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => 2) fun h => Tropic.Op.sub q6 2 q3) }) 2 2 11 rfl rfl
                           have q12 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => 2) fun h => Tropic.Op.sub q6 2 q3) }) 0 q7 11 rfl rfl
                           have q13 := Tropic.Lin.rscale _ _ _ _ q11 _ _ q12 _ _ (Tropic.Op.castRow q6 2)
                           have q14 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 3 _ 11 rfl rfl) q3 _ (@Tropic.spot_intro q6 _ 1 q3 11 rfl rfl) _ _ q11 (@Tropic.Op.subRow q6 _ q3))
                           have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ q14
                           have q19 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => 2) fun h => Tropic.Op.sub q6 2 q3) }) 3
                             (Tropic.Op.sub q6 2 q3) 11 rfl rfl
                           have q26 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 0) q3 q7) (@Iff.refl _) (Q_Cloud_gap 0 i)
                           have q27 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => 2) fun h => Tropic.Op.sub q6 2 q3) }) 1 q3 11 rfl rfl
                           have q29 := Tropic.checked q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => 2) fun h => Tropic.Op.sub q6 2 q3) }) (Tropic.Pack.plus
                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 11 1))))) 11 rfl rfl
                           have q31 := fun (q1 : ¬2 ≤ q3) => have q18 := (fun (q16 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 2 q3)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q6 _ q3) (@Tropic.Step.sign_cover q6 _ q16)) :);
                             have q20 := (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q19 (Classical.byContradiction q18) :); have q25 := (fun (q10 : ¬Tropic.Cmp q6 (Tropic.Step.two q6) q3 q7) => have q21 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q12 q10) 2 :); have q22 := (Tropic.Lin.plus _ _ _ _ _ q21 (Tropic.Pack.spot (Nat.pow 11 3)) q20 :);
                             have q23 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q3 _ q15) _ q22 :); (Tropic.Lin.finish q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2
                             (fun h => 2) fun h => Tropic.Op.sub q6 2 q3) }) true q3 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q6 _ 1 q3 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                             (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 0)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                             (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) 2)
                             (Tropic.Pack.spot (Nat.pow 11 3)))) q23 0 (@Tropic.checked q6 _ _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 _ q3) (@Cloud_pos i)) :) :); have q28 := (Tropic.Mag.weak _ _ _ _ _ _ q27 _ _ q12
                             (Classical.byContradiction q25) (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Mag.twoMark q6 (Q 0)) :); have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ q27 q26 q9 _ q28 q29 :); (Tropic.Mag.finish _ _ q30 :)
                           exact Classical.byContradiction q31)
    · exact logHorizonCore_pos
    · (set_option backward.isDefEq.respectTransparency false in
       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       let q3 := Slack i
       have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
       have q8 := fun (q4 : Tropic.Good q6 false false (Tropic.Step.one q6)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
       let q10 := Tropic.Step.two q6
       have q12 := @Iff.mp _ (¬Tropic.Cmp q6 q3 logHorizonCore (Tropic.Step.one q6)) (@Iff.refl _) (Slack_horizon_gap h)
       have q13 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => logHorizonCore) (Tropic.fork q6 2 (fun h => q3) fun h =>
         Tropic.Step.cost q6 q3) }) 1 logHorizonCore 9 rfl rfl
       have q14 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => logHorizonCore) (Tropic.fork q6 2 (fun h => q3) fun h => Tropic.Step.cost q6 q3) }) 2 q3 9 rfl rfl
       have q19 := fun (q17 : Tropic.Good q6 false false q3) => @Iff.mp (0 < q3) (¬Tropic.Good q6 true true q3) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q3) (@And.left _ _ (@Slack_growth i)) (Tropic.Step.of_zero q6 q3 true q17)
       have q20 := Tropic.Mag.weak _ _ _ q10 _ _ q14 _ _ (@Tropic.spot_intro q6 _ 3 _ 9 rfl rfl) (Tropic.Step.cost_lb q6 q3) q19 (Tropic.Mag.twoMark q6 q3)
       have q21 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ q3 q3 _ (@Tropic.spot_intro q6 _ 3 _ 9 rfl rfl) (@Tropic.Mag.rootMark q6 q3)) _ q20
       have q22 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => logHorizonCore) (Tropic.fork q6 2 (fun h => q3) fun h => Tropic.Step.cost q6 q3) }) 0
         (Tropic.Step.one q6) 9 rfl rfl
       have q23 := Tropic.checked q6 ({ base := 9, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => logHorizonCore) (Tropic.fork q6 2 (fun h => q3) fun h => Tropic.Step.cost q6 q3) }) (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 9 2))))))) 9 rfl rfl
       have q25 := fun (q1 : ¬Much 2 q3 logHorizonCore) => have q11 := (fun (q9 : ¬Tropic.Cmp q6 q10 logHorizonCore q3) => q1 (@Iff.mpr _ _ (@Iff.refl _) q9) :); have q15 := (Tropic.Mag.weak _ _ _ _ _ _ q13 _ _ q14
         (Classical.byContradiction q11) (Tropic.Step.cmp_z _ _ _ _ q12) (Tropic.Mag.twoMark q6 q3) :); have q16 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q3 _ (@Tropic.Mag.ofOne q6 _ _
         (@Tropic.spot_intro q6 _ 0 _ 9 rfl rfl))) _ q15 :); have q24 := (Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ q13 q12 q8 _ (Tropic.Mag.plus _ _ _ _ q16 _ q21) q23 :); (Tropic.Mag.finish _ _ q24 :)
       exact Classical.byContradiction q25)
  have p : 0 < hexp logHorizonCore := by (suffices q0 : ∀ (capture : ℝ), 0 < Real.exp capture from (by
                                             set_option backward.isDefEq.respectTransparency false in
                                             have q13 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :);
                                               have q11 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 logHorizonCore q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ logHorizonCore _ q2
                                               (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 logHorizonCore) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
                                               (hexp logHorizonCore) _ (fun i => Real.exp (q2 i)) q4 q6 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :); have q10 := (Transfer.finish _ _ q8 (fun
                                               (q9 : ShelfModel.Sample) => q0 (q2 q9)) :); (Transfer.doneBase q1 _ q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q11 :)
                                             exact Transfer.doneClose _ _ q13); intro capture); exact Real.exp_pos _
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Tropic.Step.one q4
   let q8 := Tropic.Step.zero q4
   have q10 := fun (q7 : Tropic.Good q4 false false horizonH) => @Iff.mp (0 < horizonH) (¬Tropic.Good q4 true true horizonH) (Tropic.Op.ltNot q4 q8 horizonH) (And.left horizon_inf) (Tropic.Step.of_zero q4 horizonH true q7)
   let q13 := hexp logHorizonCore
   let q14 := Tropic.Op.sub q4 q13 horizonH
   let q15 : (Tropic.Basis q4) := { base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q13) (Tropic.fork q4 2 (fun h => horizonH) fun h => q14) }
   have q17 := @Iff.mp _ (Tropic.Good q4 true true q14) (Tropic.Op.leSub q4 q13 horizonH) (@And.left _ _ horizonH_bounds)
   have q18 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q4 q15 3 q14 7 rfl rfl) q17
   have q22 := fun (q12 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) q13 horizonH) => have q16 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q15 2 horizonH 7 rfl rfl) q12 :); have q19 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q16 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) q18 :); have q20 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 _ _ q13 _ (@Tropic.Lin.radd q4 _ _ _
     (@Tropic.spot_intro q4 _ 3 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) q13 _ (@Tropic.spot_intro q4 _ 1 q13 7 rfl rfl) (@Tropic.Op.subRow q4 q13 _))) _ q19 :);
     (Tropic.Lin.finish q4 q15 true q13 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q4 _ 1 q13 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q20 0 (@Tropic.checked q4 q15 _ 7 rfl rfl) (@Iff.mp _ _
     (@Tropic.Op.ltNot q4 q8 q13) p) :)
   have q25 := fun (q23 : Tropic.Good q4 false false q13) => @Iff.mp (0 < q13) (¬Tropic.Good q4 true true q13) (Tropic.Op.ltNot q4 q8 q13) p (Tropic.Step.of_zero q4 q13 true q23)
   have q26 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 1 q13 7 rfl rfl) _ _ (Tropic.spot_intro q4 q15 2 horizonH 7 rfl rfl) (Classical.byContradiction q22) q25 (Tropic.Mag.twoMark q4 (Cloud i))
   have q28 := @Iff.mp _ (¬Tropic.Cmp q4 (Cloud i) q13 q5) (@Iff.refl _) g
   have q29 := Tropic.checked q4 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
   have q31 := fun (q1 : ¬BelowHorizon (Cloud i)) => have q6 := (fun (q2 : ¬Tropic.Cmp q4 (Cloud i) horizonH q5) => q1 (@Iff.mpr _ _ (@Iff.refl _) q2) :); have q11 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q6) q10 :);
     have q27 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 2 horizonH 7 rfl rfl) _ _ (Tropic.spot_intro q4 q15 0 q5 7 rfl rfl) (Classical.byContradiction q6) q10 (Tropic.Mag.rootMark q4 (Cloud i)) :);
     have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q5 7 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q13 7 rfl rfl) q28 q11 _ (Tropic.Mag.plus _ _ _ _ q27 _ q26) q29 :); (Tropic.Mag.finish _ _ q30 :)
   exact Classical.byContradiction q31)

theorem Cloud_growth (i : ℕ) :
    0 < Cloud i ∧ 1 ≺ₐ[Q 1000000000000] Cloud i ∧ BelowHorizon (Cloud 1) :=
  ⟨Cloud_pos _,Q_Cloud_gap _ _,Cloud_below (by decide)⟩

example : BelowHorizon (Cloud 200) ∧ 1 ≺ₐ[Slack 40] Cloud 200 := by (set_option backward.isDefEq.respectTransparency false in
                                                                     let q2 := Cloud 200
                                                                     let q3 := Slack 40
                                                                     have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                     let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                     let q7 := Tropic.Step.one q6
                                                                     have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
                                                                     let q10 := Slack 0
                                                                     let q11 := Q 510000000
                                                                     let q12 := Q 1000000000000
                                                                     let q13 := Tropic.Op.sub q6 q10 q11
                                                                     let q14 := Cloud 1
                                                                     let q15 : (Tropic.Basis q6) := { base := 9, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q10) (Tropic.fork q6 2 (fun h =>
                                                                                                        Tropic.Step.cost q6 q11) (Tropic.fork q6 3 (fun h => q11) fun h => q12))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h =>
                                                                       Tropic.Step.cost q6 q12) (Tropic.fork q6 6 (fun h => q2) fun h => q13)) (Tropic.fork q6 8 (fun h => q14) (Tropic.fork q6 9 (fun h => Tropic.Step.cost q6 q14) fun h =>
                                                                       horizonH))) }
                                                                     have q16 := Tropic.spot_intro q6 q15 2 (Tropic.Step.cost q6 q11) 9 rfl rfl
                                                                     let q17 := Tropic.Mag.join q6 (Tropic.Mag.join q6 q3 q11) q12
                                                                     have q18 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q17)
                                                                     have q19 := Tropic.Mag.marked _ _ _ _ _ q16 (Tropic.Mag.rightMark _ _ _ _ q18)
                                                                     have q20 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 q7 9 rfl rfl))) _ q19
                                                                     have q21 := @Nat.le_of_ble_eq_true (Nat.succ 509999999) 510000000 rfl
                                                                     have q22 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 509999999) q11 q7) (@Iff.refl _) (Q_gap q21)
                                                                     let q23 := Tropic.Step.two q6
                                                                     have q24 := Tropic.Mag.weak q6 q15 q17 q23 q11 (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.spot_intro q6 q15 3 q11 9 rfl rfl) (Tropic.Step.cost q6 q11) (Tropic.Pack.spot
                                                                       (Nat.pow 9 2)) q16 (Tropic.Step.cost_lb q6 q11) (Tropic.Step.cmp_z _ _ _ _ q22) (Tropic.Mag.twoMark q6 q17)
                                                                     have q27 := And.right (And.right (And.right (Slack_growth 0)))
                                                                     have q28 := @Iff.mp _ (Tropic.Good q6 false false q13) (Tropic.Op.eqSub q6 q10 q11) q27
                                                                     have q29 := Tropic.Lin.ofGood q6 q15 true q10 true q13 (Tropic.Pack.spot (Nat.pow 9 7)) (Tropic.spot_intro q6 q15 7 q13 9 rfl rfl) (Tropic.Step.of_zero _ _ true q28)
                                                                     have q33 := fun (q25 : ¬Tropic.Cmp q6 q23 q10 q11) => have q26 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q15 3 q11 9 rfl rfl) q25 :);
                                                                       have q30 := (Tropic.Lin.plus q6 q15 true q10 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) q26 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 7))) q29 :);
                                                                       have q31 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q15 _ q10 _ (@Tropic.Lin.radd q6 q15 q13 _ (@Tropic.spot_intro q6 q15 7 q13 9 rfl rfl) q11 _
                                                                       (Tropic.spot_intro q6 q15 3 q11 9 rfl rfl) q10 _ (Tropic.spot_intro q6 q15 1 q10 9 rfl rfl) (@Tropic.Op.subRow q6 q10 q11))) _ q30 :);
                                                                       (Tropic.Lin.finish q6 q15 true q10 true (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.spot_intro q6 q15 1 q10 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                          (Tropic.Pack.spot (Nat.pow 9 7)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                          (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 7))))) q31 0 (@Tropic.checked q6 q15 _ 9 rfl rfl) (@Iff.mp _ _
                                                                       (@Tropic.Op.ltNot q6 _ q10) (@And.left _ _ (Slack_growth 0))) :)
                                                                     have q34 := Slack_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 40 rfl)
                                                                     have q35 := @Iff.mp _ (¬Tropic.Cmp q6 q3 q10 q7) (@Iff.refl _) q34
                                                                     have q36 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q15 1 q10 9 rfl rfl) _ _ (Tropic.spot_intro q6 q15 3 q11 9 rfl rfl) (Classical.byContradiction q33)
                                                                       (Tropic.Step.cmp_z _ _ _ _ q35) (Tropic.Mag.twoMark q6 q17)
                                                                     have q37 := Tropic.Mag.plus _ _ _ _ q20 _ (Tropic.Mag.plus _ _ _ _ q24 _ q36)
                                                                     have q38 := Tropic.checked q6 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                       (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                                                                     have q39 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q15 0 q7 9 rfl rfl) _ _ (Tropic.spot_intro q6 q15 1 q10 9 rfl rfl) q35 q9 _ q37 q38
                                                                     have q40 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q15 0 q7 9 rfl rfl)
                                                                     have q41 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q15 5 _ 9 rfl rfl) (@Tropic.Mag.rightMark q6 q17 _ q12 (Tropic.Mag.rootMark q6 q17))
                                                                     have q42 := @Nat.le_of_ble_eq_true (Nat.succ 510000000) 1000000000000 rfl
                                                                     have q43 := @Iff.mp _ (¬Tropic.Cmp q6 q11 q12 q7) (@Iff.refl _) (Q_gap q42)
                                                                     have q44 := Tropic.spot_intro q6 q15 5 (Tropic.Step.cost q6 q12) 9 rfl rfl
                                                                     have q45 := Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q6 q15 4 q12 9 rfl rfl) _ _ q44 (Tropic.Step.cost_lb q6 q12) (Tropic.Step.cmp_z _ _ _ _ q43)
                                                                       (Tropic.Mag.twoMark q6 q17)
                                                                     have q46 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q17 _ q40) _ (Tropic.Mag.plus _ _ _ _ q41 _ q45)
                                                                     have q47 := Tropic.checked q6 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))
                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                       (Nat.pow 9 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))))))) 9 rfl rfl
                                                                     have q48 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q15 0 q7 9 rfl rfl) _ _ (Tropic.spot_intro q6 q15 4 q12 9 rfl rfl) q43 q9 _ q46 q47
                                                                     have q49 := @Iff.mp _ (¬Tropic.Cmp q6 q12 q2 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Cloud_growth _)))
                                                                     have q52 := Cloud_gap (@Nat.le_of_ble_eq_true (Nat.succ 1) 200 rfl)
                                                                     have q53 := @Iff.mp _ (¬Tropic.Cmp q6 q2 q14 q7) (@Iff.refl _) q52
                                                                     have q54 := Tropic.spot_intro q6 q15 9 (Tropic.Step.cost q6 q14) 9 rfl rfl
                                                                     let q55 := Tropic.Mag.join q6 q2 q14
                                                                     have q56 := Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q6 q15 8 q14 9 rfl rfl) _ _ q54 (Tropic.Step.cost_lb q6 q14) (Tropic.Step.cmp_z _ _ _ _ q53)
                                                                       (Tropic.Mag.twoMark q6 q55)
                                                                     have q57 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q15 _ q14 _ (@Tropic.spot_intro q6 q15 9 _ 9 rfl rfl) (@Tropic.Mag.rightMark q6 _ q2 q14
                                                                       (@Tropic.Mag.rootMark q6 _))) _ q56
                                                                     have q58 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q15 _ _ q40) _ q57
                                                                     have q59 := Tropic.checked q6 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))
                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 9))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                       (Nat.pow 9 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 8))))))) 9 rfl rfl
                                                                     have q60 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q15 0 q7 9 rfl rfl) _ _ (Tropic.spot_intro q6 q15 8 q14 9 rfl rfl) q53 q9 _ q58 q59
                                                                     have q61 := @Iff.mp _ (¬Tropic.Cmp q6 q14 horizonH q7) (Iff.refl (¬Grow q14 horizonH 1)) (And.right (And.right (Cloud_growth 1)))
                                                                     have q62 := Tropic.Mag.leftMark q6 q55 q2 q14 (Tropic.Mag.rootMark q6 q55)
                                                                     have q64 := Tropic.checked q6 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))
                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 10))))) 9 rfl rfl
                                                                     have q67 := fun (q51 : Tropic.Cmp q6 q2 horizonH q7) => have q63 := (Tropic.Mag.weak q6 q15 q55 q2 horizonH (Tropic.Pack.spot (Nat.pow 9 10))
                                                                       (Tropic.spot_intro q6 q15 10 horizonH 9 rfl rfl) q7 (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.spot_intro q6 q15 0 q7 9 rfl rfl) q51
                                                                       (Tropic.Step.cmp_z _ _ _ _ q61) q62 :); have q65 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q15 0 q7 9 rfl rfl) _ _
                                                                       (Tropic.spot_intro q6 q15 10 horizonH 9 rfl rfl) q61 q9 _ q63 q64 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q60 q65) :)
                                                                     have q68 := @Iff.mpr _ (¬Tropic.Cmp q6 q2 horizonH q7) (Iff.refl (¬Grow q2 horizonH 1)) q67
                                                                     have q73 := fun (q71 : Tropic.Good q6 false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q6 true true q2) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q2) (@And.left _ _
                                                                       (@Cloud_growth _)) (Tropic.Step.of_zero q6 q2 true q71)
                                                                     have q77 := fun (q1 : ¬(BelowHorizon q2 ∧ Much q3 1 q2)) => have q70 := (fun (q50 : ¬Tropic.Cmp q6 q3 q2 q7) => have q69 := (@And.intro (BelowHorizon q2)
                                                                       (Much q3 1 q2) q68 (@Iff.mpr _ _ (@Iff.refl _) q50) :); (q1 q69 :) :); have q74 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q15 6 q2 9 rfl rfl) _ _
                                                                       (Tropic.spot_intro q6 q15 0 q7 9 rfl rfl) (Classical.byContradiction q70) q73 (Tropic.Mag.leftMark _ _ _ _ q18) :); have q75 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                       (Tropic.spot_intro q6 q15 0 q7 9 rfl rfl) _ _ (Tropic.spot_intro q6 q15 6 q2 9 rfl rfl) q49 q9 _ q74 (@Tropic.checked q6 q15 _ 9 rfl rfl) :);
                                                                       have q76 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q39 q48) q75 :); (Tropic.Mag.finish _ _ q76 :)
                                                                     exact Classical.byContradiction q77)

end OAI.NumberTheory.RankCircuits.ScaleSeq
