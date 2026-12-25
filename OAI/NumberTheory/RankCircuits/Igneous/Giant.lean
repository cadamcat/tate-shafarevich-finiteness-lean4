-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.Igneous.Numbers
public import OAI.NumberTheory.EllipticRank.Scale

/-!
# Working top precision
OAI.NumberTheory.EllipticRank change to Seed Spires: remove intermediary spires here,
decrease working top precision to `QS 1260000`, still far above gS.
Bigger cardinal cutoffs use `ScaleSeq.Cloud`.
-/

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous
open NSA Growth ScaleSeq

/-- Working sharp precision for Activation. -/
abbrev topS := QS 1260000

theorem spire_cloud (i : ℕ) :
    1 ≺ₐ[expJ 1000000] Cloud i := by
  unfold expJ Cloud
  simp only [Nat.reduceAdd]
  apply expGap <;> (first
                    | (set_option backward.isDefEq.respectTransparency false in
                       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                       let q3 := J ^ 1000001
                       let q4 := Slack i
                       have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                       let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                       let q8 := Tropic.Step.one q7
                       have q10 := fun (q5 : Tropic.Good q7 false false q8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q5)
                       have q11 := @Nat.le_of_ble_eq_true (Nat.succ 200) 509999999 rfl
                       let q12 := Q 200
                       have q13 := @Iff.mp _ (¬Tropic.Cmp q7 q12 (Q 509999999) q8) (@Iff.refl _) (Q_gap q11)
                       let q14 := Tropic.Step.two q7
                       have q15 := Tropic.spot_intro q7 ({ base := 4000011, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q8) (Tropic.fork q7 1 (fun h => Q 509999999) fun h => Tropic.Step.cost q7 (Q 509999999))) (Tropic.fork q7 4
                         (Tropic.fork q7 3 (fun h => q4) fun h => q12) (Tropic.fork q7 5 (fun h => q3) fun h => Tropic.Step.cost q7 q12)) }) 1 (Q 509999999) 4000011 rfl rfl
                       have q16 := Tropic.spot_intro q7 ({ base := 4000011, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q8) (Tropic.fork q7 1 (fun h => Q 509999999) fun h => Tropic.Step.cost q7 (Q 509999999))) (Tropic.fork q7 4
                         (Tropic.fork q7 3 (fun h => q4) fun h => q12) (Tropic.fork q7 5 (fun h => q3) fun h => Tropic.Step.cost q7 q12)) }) 2 (Tropic.Step.cost q7 (Q 509999999)) 4000011 rfl rfl
                       have q17 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 q12 (Q 509999999))
                       have q18 := Tropic.Mag.weak _ _ _ q14 _ _ q15 _ _ q16 (Tropic.Step.cost_lb q7 (Q 509999999)) (Tropic.Step.cmp_z _ _ _ _ q13) q17
                       have q19 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 _ _ _ _ (@Tropic.spot_intro q7 _ 2 _ 4000011 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ _ (@Tropic.Mag.rootMark q7 _))) _ q18
                       have q20 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ (@Tropic.spot_intro q7 _ 0 q8 4000011 rfl rfl))) _ q19
                       have q21 := Tropic.spot_intro q7 ({ base := 4000011, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q8) (Tropic.fork q7 1 (fun h => Q 509999999) fun h => Tropic.Step.cost q7 (Q 509999999))) (Tropic.fork q7 4
                         (Tropic.fork q7 3 (fun h => q4) fun h => q12) (Tropic.fork q7 5 (fun h => q3) fun h => Tropic.Step.cost q7 q12)) }) 0 q8 4000011 rfl rfl
                       have q22 := Tropic.checked q7 ({ base := 4000011, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q8) (Tropic.fork q7 1 (fun h => Q 509999999) fun h => Tropic.Step.cost q7 (Q 509999999))) (Tropic.fork q7 4
                         (Tropic.fork q7 3 (fun h => q4) fun h => q12) (Tropic.fork q7 5 (fun h => q3) fun h => Tropic.Step.cost q7 q12)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4000011 1)) (Tropic.Pack.swap
                         (Tropic.Pack.spot (Nat.pow 4000011 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4000011 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4000011 2))) (Tropic.Pack.plus (Tropic.Pack.spot
                         (Nat.pow 4000011 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4000011 1))))))) 4000011 rfl rfl
                       have q23 := Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _ q15 q13 q10 _ q20 q22
                       have q24 := @Iff.mp _ (¬Tropic.Cmp q7 (Q 509999999) q4 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth i)))
                       let q26 := Tropic.Step.zero q7
                       have q30 := fun (q25 : Tropic.Good q7 false false q12) => have q27 := (Tropic.Step.of_zero q7 q3 true (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q7 q12 q3 1000000 rfl) q25) :); have q28 := (Iff.mp
                         (Tropic.Step.pow_odd q7 q12 q3 500000 rfl true) q27 :); (@Iff.mp (0 < q12) (¬Tropic.Good q7 true true q12) (Tropic.Op.ltNot q7 q26 q12) (@And.left _ _ (@Q_large _)) q28 :)
                       have q31 := Tropic.spot_intro q7 ({ base := 4000011, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q8) (Tropic.fork q7 1 (fun h => Q 509999999) fun h => Tropic.Step.cost q7 (Q 509999999))) (Tropic.fork q7 4
                         (Tropic.fork q7 3 (fun h => q4) fun h => q12) (Tropic.fork q7 5 (fun h => q3) fun h => Tropic.Step.cost q7 q12)) }) 4 q12 4000011 rfl rfl
                       have q32 := Tropic.spot_intro q7 ({ base := 4000011, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q8) (Tropic.fork q7 1 (fun h => Q 509999999) fun h => Tropic.Step.cost q7 (Q 509999999))) (Tropic.fork q7 4
                         (Tropic.fork q7 3 (fun h => q4) fun h => q12) (Tropic.fork q7 5 (fun h => q3) fun h => Tropic.Step.cost q7 q12)) }) 5 q3 4000011 rfl rfl
                       have q33 := Tropic.Mag.ofPow _ _ _ _ q31 _ _ q32 _ (@Eq.refl (Obj.El (fixed ℝ)) q3) q30
                       have q34 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q7 q12 (Q 509999999)) _ q33
                       have q35 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q21)) _ q34
                       have q40 := fun (q38 : Tropic.Good q7 false false q4) => @Iff.mp (0 < q4) (¬Tropic.Good q7 true true q4) (Tropic.Op.ltNot q7 q26 q4) (@And.left _ _ (@Slack_growth i)) (Tropic.Step.of_zero q7 q4 true q38)
                       have q42 := Tropic.spot_intro q7 ({ base := 4000011, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q8) (Tropic.fork q7 1 (fun h => Q 509999999) fun h => Tropic.Step.cost q7 (Q 509999999))) (Tropic.fork q7 4
                         (Tropic.fork q7 3 (fun h => q4) fun h => q12) (Tropic.fork q7 5 (fun h => q3) fun h => Tropic.Step.cost q7 q12)) }) 6 (Tropic.Step.cost q7 q12) 4000011 rfl rfl
                       have q43 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 q12 (Q 509999999))
                       have q44 := Tropic.Mag.marked _ _ _ _ _ q42 (Tropic.Mag.leftMark _ _ _ _ q43)
                       have q45 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q44 1000001) _ (@Tropic.Mag.times q7 _ _ _ (@Tropic.Mag.weak q7 _ _ q14 q12 _ q31 _ _ q42 (@Tropic.Step.cost_lb q7 q12) q30 q17) 1000001)
                       have q49 := fun (q1 : ¬Much 2 q3 q4) => have q37 := (fun (q36 : ¬Tropic.Cmp q7 q14 q4 q3) => q1 (@Iff.mpr _ _ (@Iff.refl _) q36) :); have q41 := (Tropic.Mag.weak _ _ _ _ _ _
                         (@Tropic.spot_intro q7 _ 3 q4 4000011 rfl rfl) _ _ q32 (Classical.byContradiction q37) q40 q17 :); have q46 := (Tropic.Mag.plus _ _ _ _ q35 _ (Tropic.Mag.plus _ _ _ _ q41 _ q45) :);
                         have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _ (@Tropic.spot_intro q7 _ 3 q4 4000011 rfl rfl) q24 q10 _ q46 (@Tropic.checked q7 _ _ 4000011 rfl rfl) :);
                         (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q23 q47) :)
                       exact Classical.byContradiction q49)
                    | (set_option backward.isDefEq.respectTransparency false in
                       have q2 := fun (q1 : ¬0 < Slack i) => q1 (@And.left _ _ (@Slack_growth i))
                       exact Classical.byContradiction q2)
                    | (set_option backward.isDefEq.respectTransparency false in
                       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                       let q3 := Slack i
                       have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                       let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                       let q6 := Tropic.Step.one q5
                       have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 509999999) q3 q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth i)))
                       have q12 := fun (q10 : Tropic.Good q5 false false q3) => @Iff.mp (0 < q3) (¬Tropic.Good q5 true true q3) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q3) (@And.left _ _ (@Slack_growth i))
                         (Tropic.Step.of_zero q5 q3 true q10)
                       have q14 := Tropic.spot_intro q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => q6) fun h => q3 }) 0 q6 5 rfl rfl
                       have q15 := Tropic.spot_intro q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => q6) fun h => q3 }) 1 q3 5 rfl rfl
                       have q17 := Tropic.checked q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => q6) fun h => q3 }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                         (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 1))))) 5 rfl rfl
                       have q19 := fun (q1 : ¬Much 2 1 q3) => have q9 := (fun (q8 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q3 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q8) :); have q13 := (Tropic.Step.cmp_link _ _ _ _
                         (Classical.byContradiction q9) q12 :); have q16 := (Tropic.Mag.weak _ _ _ _ _ _ q15 _ _ q14 (Classical.byContradiction q9) q12 (Tropic.Mag.twoMark q5 (Q 509999999)) :);
                         have q18 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ q15 q7 q13 _ q16 q17 :); (Tropic.Mag.finish _ _ q18 :)
                       exact Classical.byContradiction q19))

example : topS.Tiny (1 / expJ 1000) := by (set_option backward.isDefEq.respectTransparency false in
                                           let q2 := expJ 1000
                                           let q3 := 1 / q2
                                           have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                           let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                           let q7 := Q 1260000
                                           let q8 := Tropic.Step.zero q6
                                           have q10 := fun (q4 : Tropic.Good q6 false false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q6 true true q7) (Tropic.Op.ltNot q6 q8 q7) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q6 q7 true q4)
                                           let q11 := Tropic.Step.one q6
                                           have q12 := Tropic.Step.cmp_link q6 (Scale.v topS) q7 q11 (@And.right _ _ (@QS_cmp _)) q10
                                           let q13 := Tropic.Step.cost q6 (Scale.v topS)
                                           let q14 := expU 1000000
                                           have q15 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                           let q16 : (Tropic.Basis q6) := { base := 11, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q13) (Tropic.fork q6 1 (fun h => q11) fun h => Scale.v topS)) (Tropic.fork q6 3
                                                                              (fun h => Q 1000000000000) (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 (Q 1000000000000)) fun h => q14))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h =>
                                             Tropic.Step.cost q6 q14) (Tropic.fork q6 7 (fun h => q2) fun h => Tropic.Op.inv q6 q2)) (Tropic.fork q6 9 (fun h => q3) (Tropic.fork q6 10 (fun h => 2) fun h => Tropic.Op.sub q6 2
                                             (Scale.v topS)))) }
                                           have q17 := Tropic.spot_intro q6 q16 4 (Tropic.Step.cost q6 (Q 1000000000000)) 11 rfl rfl
                                           let q18 := Tropic.Mag.join q6 (Tropic.Mag.join q6 q7 (Q 1000000000000)) q14
                                           have q19 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q18)
                                           have q20 := Tropic.Mag.marked _ _ _ _ _ q17 (Tropic.Mag.rightMark _ _ _ _ q19)
                                           have q21 := Tropic.spot_intro q6 q16 3 (Q 1000000000000) 11 rfl rfl
                                           have q22 := @Nat.le_of_ble_eq_true (Nat.succ 1260000) 1000000000000 rfl
                                           have q23 := @Iff.mp _ (¬Tropic.Cmp q6 q7 (Q 1000000000000) q11) (@Iff.refl _) (Q_gap q22)
                                           let q24 := Tropic.Step.two q6
                                           have q25 := Tropic.Mag.weak _ _ _ q24 _ _ q21 _ _ q17 (Tropic.Step.cost_lb q6 (Q 1000000000000)) (Tropic.Step.cmp_z _ _ _ _ q23) (Tropic.Mag.twoMark q6 q18)
                                           have q26 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 1 q11 11 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q20 _ q25)
                                           have q27 := Tropic.checked q6 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                             (Nat.pow 11 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 11 3))))))) 11 rfl rfl
                                           have q28 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q16 1 q11 11 rfl rfl) _ _ q21 q23 q12 _ q26 q27
                                           have q29 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q16 1 q11 11 rfl rfl)
                                           have q30 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q16 6 _ 11 rfl rfl) (@Tropic.Mag.rightMark q6 q18 _ q14 (Tropic.Mag.rootMark q6 q18))
                                           have q33 := fun (q31 : Tropic.Good q6 false false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q6 true true q14) (Tropic.Op.ltNot q6 q8 q14) (@And.left _ _ (@expU_large _))
                                             (Tropic.Step.of_zero q6 q14 true q31)
                                           have q34 := Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q6 q16 5 q14 11 rfl rfl) _ _ (@Tropic.spot_intro q6 q16 6 _ 11 rfl rfl) (Tropic.Step.cost_lb q6 q14) q33 (Tropic.Mag.twoMark q6 q18)
                                           have q35 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q18 _ q29) _ (Tropic.Mag.plus _ _ _ _ q30 _ q34)
                                           have q36 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q16 1 q11 11 rfl rfl) _ _ (Tropic.spot_intro q6 q16 5 q14 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                             (@expU_large _))) q12 _ q35 (@Tropic.checked q6 q16 _ 11 rfl rfl)
                                           have q37 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q18 _ q29) 2
                                           have q39 := Tropic.Step.inv_good q6 q2 (Tropic.Op.inv q6 q2) rfl true true
                                           have q42 := fun (q38 : Tropic.Good q6 false false q2) => have q40 := (Iff.mpr (@Tropic.Step.inv_good q6 q2 _ rfl _ _) q38 :);
                                             (@Iff.mp (0 < q2) (¬Tropic.Good q6 true true q2) (Tropic.Op.ltNot q6 q8 q2) (@And.left _ _ (@expJ_large _)) (Iff.mp q39 (Tropic.Step.of_zero _ _ true q40)) :)
                                           have q43 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q6 q16 7 q2 11 rfl rfl) _ _ (@Tropic.spot_intro q6 q16 8 _ 11 rfl rfl) rfl q42
                                           have q44 := Tropic.Mag.ofUnit _ _ q18 _ (Tropic.Mag.negUnit _ _ _ q43)
                                           have q47 := Tropic.Mag.ofUnit _ _ q18 _ (Tropic.Mag.negUnit _ _ _ q29)
                                           have q48 := Tropic.spot_intro q6 q16 2 (Scale.v topS) 11 rfl rfl
                                           have q50 := Tropic.Mag.ofUnit _ _ q14 _ (Tropic.Mag.negUnit _ _ _ q29)
                                           have q53 := fun (q51 : Tropic.Good q6 false false q13) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q51)
                                           have q58 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q6 q16 q3 _ (Tropic.spot_intro q6 q16 9 q3 11 rfl rfl) _ _ (@Tropic.spot_intro q6 q16 8 _ 11 rfl rfl) 1 1 (@Tropic.Op.scaleMul q6 q11 _ q3 1 1
                                             (@Tropic.Op.divRow q6 q11 q2) (@Tropic.Op.oneRow q6)))
                                           have q70 := Tropic.Lin.ofZero _ _ true q11 _ (@Tropic.Lin.rzPlus q6 q16 _ (@Tropic.Lin.rscale q6 q16 _ _ (@Tropic.spot_intro q6 q16 10 _ 11 rfl rfl) q11 _
                                             (Tropic.spot_intro q6 q16 1 q11 11 rfl rfl) 1 2 (@Tropic.Op.castRow q6 2)) _ (@Tropic.Lin.radd q6 q16 _ _ (@Tropic.spot_intro q6 q16 11 _ 11 rfl rfl) _ _ q48 _ _
                                             (@Tropic.spot_intro q6 q16 10 _ 11 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
                                           have q71 := Tropic.spot_intro q6 q16 11 (Tropic.Op.sub q6 2 (Scale.v topS)) 11 rfl rfl
                                           have q72 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 2 (Scale.v topS))) (Tropic.Op.leSub q6 2 (Scale.v topS)) (Scale.two_le (QS 1260000))
                                           have q75 := fun (q69 : ¬Tropic.Promo q6 true q11 (Scale.v topS)) => have q73 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
                                             (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q48 q69) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 11))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q71 q72) :);
                                             (Tropic.Lin.finish q6 q16 true q11 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q6 q16 1 q11 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                (Tropic.Pack.spot (Nat.pow 11 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 11))
                                                (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap
                                                (Tropic.Pack.spot (Nat.pow 11 11))))) (Tropic.Lin.plus _ _ _ _ _ q70 _ q73) 1 (@Tropic.checked q6 q16 _ 11 rfl rfl) (Tropic.Step.pos_one q6) :)
                                           have q76 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q75)
                                           have q77 := Tropic.Mag.weak _ _ _ _ _ _ q48 _ _ (Tropic.spot_intro q6 q16 1 q11 11 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q24 _ _ q76 q12) (Tropic.Mag.leftMark _ _ _ _ q19)
                                           have q85 := fun (q1 : ¬Scale.Tiny topS q3) => have q46 := (fun (q45 : ¬Tropic.Cmp q6 (Scale.v topS) q11 q3) => q1 (@Iff.mpr _ _ (@Iff.refl _) q45) :); have q61 := (Tropic.Step.cmp_link _ _ _ _
                                             (Classical.byContradiction q46) q12 :); have q63 := (fun (q57 : ¬Tropic.Cmp q6 q24 q3 (Tropic.Op.inv q6 q2)) => have q59 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                             (@Tropic.spot_intro q6 q16 8 _ 11 rfl rfl) q57 :); have q60 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q3 _ q58) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))) q59 :);
                                             (Tropic.Lin.finish q6 q16 false q3 true (Tropic.Pack.spot (Nat.pow 11 9)) (Tropic.spot_intro q6 q16 9 q3 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                             (Tropic.Pack.spot (Nat.pow 11 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 8)) 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8)))) q60 0
                                             (@Tropic.checked q6 q16 _ 11 rfl rfl) q61 :) :); have q64 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q16 9 q3 11 rfl rfl) _ _ (@Tropic.spot_intro q6 q16 8 _ 11 rfl rfl)
                                             (Classical.byContradiction q63) q61 (Tropic.Mag.twoMark q6 q14) :); have q67 := (fun (q49 : Tropic.Cmp q6 q24 q13 q11) => have q54 := (Tropic.Mag.weak _ _ _ _ _ _
                                             (Tropic.spot_intro q6 q16 0 q13 11 rfl rfl) _ _ (Tropic.spot_intro q6 q16 1 q11 11 rfl rfl) q49 q53 (Tropic.Mag.twoMark q6 q14) :); have q55 := (Tropic.Mag.forceMark _ _ _ _ _
                                             (Tropic.spot_intro q6 q16 0 q13 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q50 _ q54) (@Tropic.checked q6 q16 _ 11 rfl rfl) :); have q56 := (Tropic.Mag.weak _ _ _ _ _ _
                                             (Tropic.spot_intro q6 q16 1 q11 11 rfl rfl) _ _ (Tropic.spot_intro q6 q16 9 q3 11 rfl rfl) (Classical.byContradiction q46) q12 q55 :); have q65 := (Tropic.Mag.plus _ _ _ _
                                             (@Tropic.Mag.plus q6 q16 q14 _ (@Tropic.Mag.times q6 q16 q14 _ (@Tropic.Mag.ofUnit q6 q16 q14 _ q29) 2) _ (@Tropic.Mag.ofUnit q6 q16 q14 _ (Tropic.Mag.negUnit _ _ _ q43))) _
                                             (Tropic.Mag.plus _ _ _ _ q56 _ q64) :); have q66 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q16 1 q11 11 rfl rfl) _ _ (Tropic.spot_intro q6 q16 7 q2 11 rfl rfl) (@Iff.mp _ _
                                             (@Iff.refl _) (@And.right _ _ (@expJ_large _))) q12 _ q65 (@Tropic.checked q6 q16 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q66 :) :); have q68 := (Tropic.Mag.weak _ _ _ q24 _ _
                                             (Tropic.spot_intro q6 q16 0 q13 11 rfl rfl) _ _ q48 (Tropic.Step.cost_ub _ _ q67) q53 (Tropic.Mag.twoMark q6 q18) :); have q78 := (Tropic.Mag.plus _ _ _ _ q47 _
                                             (Tropic.Mag.plus _ _ _ _ q68 _ q77) :); have q79 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q16 0 q13 11 rfl rfl) _ q78 (@Tropic.checked q6 q16 _ 11 rfl rfl) :);
                                             have q80 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q16 1 q11 11 rfl rfl) _ _ (Tropic.spot_intro q6 q16 9 q3 11 rfl rfl) (Classical.byContradiction q46) q12 q79 :);
                                             have q81 := (Tropic.Mag.plus _ _ _ _ q80 _ (@Tropic.Mag.weak q6 q16 q18 q24 q3 _ (Tropic.spot_intro q6 q16 9 q3 11 rfl rfl) _ _ (@Tropic.spot_intro q6 q16 8 _ 11 rfl rfl)
                                             (Classical.byContradiction q63) q61 (Tropic.Mag.twoMark q6 q18)) :); have q82 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q37 _ q44) _ q81 :);
                                             have q83 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q16 1 q11 11 rfl rfl) _ _ (Tropic.spot_intro q6 q16 7 q2 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                             (@expJ_large _))) q12 _ q82 (@Tropic.checked q6 q16 _ 11 rfl rfl) :); have q84 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q28 q36) q83 :); (Tropic.Mag.finish _ _ q84 :)
                                           exact Classical.byContradiction q85)

end OAI.NumberTheory.RankCircuits.Igneous
