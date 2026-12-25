-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Flux.Atlas
public import OAI.NumberTheory.EllipticRank.Flux.Seat

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open ScaleSeq
variable [Regime z] {m : Mill z}
namespace Job
variable {p : Job m} {I J : NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]

theorem tiny_of_cloud (n : ℕˢ) (h : (n : ℝˢ) ≤ Cloud 2) : n ≤ tinyHorizon := by
  have c : Cloud 1 ≤ (horizonN : ℝˢ) := by
    change _ ≤ horizonH; (set_option backward.isDefEq.respectTransparency false in
                          let q2 := Cloud 1
                          have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                          let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                          let q5 := Tropic.Step.one q4
                          have q6 := @Iff.mp _ (¬Tropic.Cmp q4 q2 horizonH q5) (Iff.refl (¬Grow q2 horizonH 1)) (And.right (And.right (Cloud_growth 2)))
                          have q9 := fun (q7 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q7)
                          have q10 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => horizonH) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q2) (Tropic.fork q4 3 (fun h => q2) fun h =>
                            Tropic.Op.sub q4 q2 horizonH)) }) 0 q5 9 rfl rfl
                          have q11 := Tropic.Mag.ofUnit _ _ q2 _ (Tropic.Mag.ofOne _ _ _ q10)
                          have q12 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => horizonH) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q2) (Tropic.fork q4 3 (fun h => q2) fun h =>
                            Tropic.Op.sub q4 q2 horizonH)) }) 2 (Tropic.Step.cost q4 q2) 9 rfl rfl
                          have q13 := Tropic.Mag.marked _ _ _ _ _ q12 (Tropic.Mag.rootMark q4 q2)
                          have q14 := Cloud_gap (@Nat.le_of_ble_eq_true (Nat.succ 1) 2 rfl)
                          have q15 := @Iff.mp _ (¬Tropic.Cmp q4 (Cloud 2) q2 q5) (@Iff.refl _) q14
                          let q16 := Tropic.Step.two q4
                          have q17 := Tropic.Mag.weak _ _ _ q16 _ _ (@Tropic.spot_intro q4 _ 3 q2 9 rfl rfl) _ _ q12 (Tropic.Step.cost_lb q4 q2) (Tropic.Step.cmp_z _ _ _ _ q15) (Tropic.Mag.twoMark q4 q2)
                          have q19 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => horizonH) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q2) (Tropic.fork q4 3 (fun h => q2) fun h =>
                            Tropic.Op.sub q4 q2 horizonH)) }) 4 (Tropic.Op.sub q4 q2 horizonH) 9 rfl rfl
                          have q20 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => horizonH) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q2) (Tropic.fork q4 3 (fun h => q2) fun h =>
                            Tropic.Op.sub q4 q2 horizonH)) }) 1 horizonH 9 rfl rfl
                          have q21 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => horizonH) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q2) (Tropic.fork q4 3 (fun h => q2) fun h =>
                            Tropic.Op.sub q4 q2 horizonH)) }) 3 q2 9 rfl rfl
                          have q22 := Tropic.Lin.radd _ _ _ _ q19 _ _ q20 _ _ q21 (Tropic.Op.subRow q4 q2 horizonH)
                          have q23 := Tropic.Lin.ofZero _ _ true horizonH _ (Tropic.Lin.rzNeg _ _ _ q22)
                          have q33 := Tropic.checked q4 ({ base := 9, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => horizonH) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q2) (Tropic.fork q4 3 (fun h => q2) fun h =>
                            Tropic.Op.sub q4 q2 horizonH)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                            (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus
                            (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                          have q35 := fun (q1 : ¬q2 ≤ horizonH) => have q26 := (fun (q24 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 q2 horizonH)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q2 _) (@Tropic.Step.sign_cover q4 _ q24)) :);
                            have q27 := (Tropic.Lin.ofGood _ _ _ horizonH _ _ _ q19 (Classical.byContradiction q26) :); have q30 := (fun (q18 : ¬Tropic.Cmp q4 q16 horizonH q2) => have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                            (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q21 q18) (Tropic.Pack.spot (Nat.pow 9 4)) q27 :); (Tropic.Lin.finish q4
                            ({ base := 9, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => horizonH) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q2) (Tropic.fork q4 3 (fun h => q2) fun h =>
                            Tropic.Op.sub q4 q2 horizonH)) }) true horizonH true (Tropic.Pack.spot (Nat.pow 9 1)) (@Tropic.spot_intro q4 _ 1 _ 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                            (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.spot
                            (Nat.pow 9 4)))) (Tropic.Lin.plus _ _ _ _ _ q23 _ q28) 0 (@Tropic.checked q4 _ _ 9 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ _) (@And.left _ _ horizon_inf)) :) :);
                            have q31 := (Tropic.Mag.weak _ _ _ _ _ _ q20 _ _ q21 (Classical.byContradiction q30) (Tropic.Step.cmp_z _ _ _ _ q6) (Tropic.Mag.twoMark q4 q2) :); have q32 := (Tropic.Mag.plus _ _ _ _
                            (Tropic.Mag.plus _ _ _ _ q11 _ q13) _ (Tropic.Mag.plus _ _ _ _ q17 _ q31) :); have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ q20 q6 q9 _ q32 q33 :); (Tropic.Mag.finish _ _ q34 :)
                          exact Classical.byContradiction q35)
  have d : ((idx : ℝˢ) + 1) * Slack 2 ≤ Slack 1 := by (set_option backward.isDefEq.respectTransparency false in
                                                       let q2 : (Hy ℝ) := hnatCast idx
                                                       let q3 := q2 + 1
                                                       let q4 := Slack 2
                                                       let q5 := q3 * q4
                                                       let q6 := Slack 1
                                                       have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                       let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                                       let q9 := Tropic.Step.one q8
                                                       let q10 := Q 0
                                                       let q11 := hlog q10
                                                       let q12 : (Tropic.Basis q8) := { base := 17, env := Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => Tropic.Op.sub q8 q5 q6) (Tropic.fork q8 1 (fun h => q6) fun h => q5))
                                                                                          (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => q9) fun h => q3) (Tropic.fork q8 5 (fun h => q4) fun h => Tropic.Step.cost q8 q4))) (Tropic.fork q8 10
                                                         (Tropic.fork q8 8 (Tropic.fork q8 7 (fun h => q2) fun h => Tropic.Step.cost q8 q2) (Tropic.fork q8 9 (fun h => q11) fun h => Tropic.Step.cost q8 q11)) (Tropic.fork q8 12
                                                         (Tropic.fork q8 11 (fun h => q10) fun h => Tropic.Step.cost q8 q10) (Tropic.fork q8 13 (fun h => Q 509999999) fun h => Tropic.Step.cost q8 (Q 509999999)))) }
                                                       have q13 := Tropic.spot_intro q8 q12 0 (Tropic.Op.sub q8 q5 q6) 17 rfl rfl
                                                       have q14 := Tropic.Lin.radd _ _ _ _ q13 _ _ (Tropic.spot_intro q8 q12 1 q6 17 rfl rfl) _ _ (Tropic.spot_intro q8 q12 2 q5 17 rfl rfl) (Tropic.Op.subRow q8 q5 q6)
                                                       have q15 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzNeg _ _ _ q14)
                                                       have q19 := fun (q17 : Tropic.Good q8 false false q9) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q17)
                                                       have q20 := Slack_gap (@Nat.le_of_ble_eq_true (Nat.succ 1) 2 rfl)
                                                       have q21 := @Iff.mp _ (¬Tropic.Cmp q8 q4 q6 q9) (@Iff.refl _) q20
                                                       let q22 := Tropic.Step.two q8
                                                       have q27 := Tropic.spot_intro q8 q12 8 (Tropic.Step.cost q8 q2) 17 rfl rfl
                                                       have q28 := Tropic.Mag.rootMark q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q4 q2) q11) q10) (Q 509999999))
                                                       have q29 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q28)
                                                       have q30 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q29)
                                                       let q32 := Tropic.Step.zero q8
                                                       have q34 := fun (q31 : Tropic.Good q8 false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q8 true true q2) (Tropic.Op.ltNot q8 q32 q2) (@And.left _ _ idx_growth)
                                                         (Tropic.Step.of_zero q8 q2 true q31)
                                                       have q35 := Tropic.Mag.twoMark q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q4 q2) q11) q10) (Q 509999999))
                                                       have q36 := Tropic.Mag.weak _ _ _ q22 _ _ (Tropic.spot_intro q8 q12 7 q2 17 rfl rfl) _ _ q27 (Tropic.Step.cost_lb q8 q2) q34 q35
                                                       have q37 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q27 q30) _ q36
                                                       have q38 := Tropic.spot_intro q8 q12 6 (Tropic.Step.cost q8 q4) 17 rfl rfl
                                                       have q41 := fun (q39 : Tropic.Good q8 false false q4) => @Iff.mp (0 < q4) (¬Tropic.Good q8 true true q4) (Tropic.Op.ltNot q8 q32 q4) (@And.left _ _ (@Slack_growth _))
                                                         (Tropic.Step.of_zero q8 q4 true q39)
                                                       have q42 := Tropic.Mag.weak _ _ _ q22 _ _ (Tropic.spot_intro q8 q12 5 q4 17 rfl rfl) _ _ q38 (Tropic.Step.cost_lb q8 q4) q41 q35
                                                       have q43 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 q12 _ q4 _ (@Tropic.spot_intro q8 q12 6 _ 17 rfl rfl) (@Tropic.Mag.leftMark q8 _ q4 q2
                                                         (Tropic.Mag.leftMark _ _ _ _ q29))) _ q42
                                                       have q46 := Tropic.Mag.weak _ _ _ q22 _ _ (Tropic.spot_intro q8 q12 5 q4 17 rfl rfl) _ _ q38 (Tropic.Step.cost_lb q8 q4) q41 (Tropic.Mag.twoMark q8 q4)
                                                       have q63 := fun (q61 : ¬Tropic.Good q8 true false q4) => @Iff.mp (0 < q4) (¬Tropic.Good q8 true true q4) (Tropic.Op.ltNot q8 q32 q4) (@And.left _ _ (@Slack_growth _))
                                                         (Tropic.Step.sign_cover _ _ q61)
                                                       have q71 := Tropic.checked q8 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3)))) (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.spot (Nat.pow 17 5)))
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8))
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                         (Nat.pow 17 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))))))) 17 rfl rfl
                                                       have q75 := fun (q73 : Tropic.Good q8 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q8 true true q11) (Tropic.Op.ltNot q8 q32 q11) (@And.left _ _ (@logQ_large _))
                                                         (Tropic.Step.of_zero q8 q11 true q73)
                                                       have q76 := Tropic.Mag.weak _ _ _ q22 _ _ (Tropic.spot_intro q8 q12 9 q11 17 rfl rfl) _ _ (@Tropic.spot_intro q8 q12 10 _ 17 rfl rfl) (Tropic.Step.cost_lb q8 q11) q75 q35
                                                       have q77 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 q12 _ q11 _ (@Tropic.spot_intro q8 q12 10 _ 17 rfl rfl) (@Tropic.Mag.rightMark q8 _ _ q11 q29)) _ q76
                                                       have q78 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q12 _ _ (@Tropic.Mag.ofOne q8 q12 _ (Tropic.spot_intro q8 q12 3 q9 17 rfl rfl))) _ q77
                                                       have q79 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q12 3 q9 17 rfl rfl) _ _ (Tropic.spot_intro q8 q12 9 q11 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                         (@And.right _ _ idx_growth))) q19 _ q78 (@Tropic.checked q8 q12 _ 17 rfl rfl)
                                                       have q80 := @Iff.mp _ (¬Tropic.Cmp q8 q11 q10 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@logQ_large _)))
                                                       have q81 := Tropic.spot_intro q8 q12 12 (Tropic.Step.cost q8 q10) 17 rfl rfl
                                                       have q84 := fun (q82 : Tropic.Good q8 false false q10) => @Iff.mp (0 < q10) (¬Tropic.Good q8 true true q10) (Tropic.Op.ltNot q8 q32 q10) (@And.left _ _ (@Q_large _))
                                                         (Tropic.Step.of_zero q8 q10 true q82)
                                                       have q85 := Tropic.Mag.weak _ _ _ q22 _ _ (Tropic.spot_intro q8 q12 11 q10 17 rfl rfl) _ _ q81 (Tropic.Step.cost_lb q8 q10) q84 q35
                                                       have q86 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 q12 _ q10 _ (@Tropic.spot_intro q8 q12 12 _ 17 rfl rfl) (@Tropic.Mag.rightMark q8 _ _ q10
                                                         (Tropic.Mag.leftMark _ _ _ _ q28))) _ q85
                                                       have q87 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q12 _ _ (@Tropic.Mag.ofOne q8 q12 _ (Tropic.spot_intro q8 q12 3 q9 17 rfl rfl))) _ q86
                                                       have q88 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q12 3 q9 17 rfl rfl) _ _ (Tropic.spot_intro q8 q12 11 q10 17 rfl rfl) q80 q19 _ q87
                                                         (@Tropic.checked q8 q12 _ 17 rfl rfl)
                                                       have q90 := Tropic.spot_intro q8 q12 13 (Q 509999999) 17 rfl rfl
                                                       have q91 := @Nat.le_of_ble_eq_true (Nat.succ 0) 509999999 rfl
                                                       have q92 := @Iff.mp _ (¬Tropic.Cmp q8 q10 (Q 509999999) q9) (@Iff.refl _) (Q_gap q91)
                                                       have q93 := Tropic.Mag.weak _ _ _ q22 _ _ q90 _ _ (@Tropic.spot_intro q8 q12 14 _ 17 rfl rfl) (Tropic.Step.cost_lb q8 (Q 509999999)) (Tropic.Step.cmp_z _ _ _ _ q92) q35
                                                       have q94 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 q12 _ _ _ (@Tropic.spot_intro q8 q12 14 _ 17 rfl rfl) (@Tropic.Mag.rightMark q8 _ _ _ q28)) _ q93
                                                       have q95 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q12 _ _ (@Tropic.Mag.ofOne q8 q12 _ (Tropic.spot_intro q8 q12 3 q9 17 rfl rfl))) _ q94
                                                       have q96 := Tropic.checked q8 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3)))) (Tropic.Pack.plus
                                                         (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 14))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 14)) (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 17 13))))))) 17 rfl rfl
                                                       have q97 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q12 3 q9 17 rfl rfl) _ _ q90 q92 q19 _ q95 q96
                                                       have q98 := @Iff.mp _ (¬Tropic.Cmp q8 (Q 509999999) q4 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                                                       have q99 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q12 3 q9 17 rfl rfl) _ _ (Tropic.spot_intro q8 q12 5 q4 17 rfl rfl) q98 q19 _ (@Tropic.Mag.plus q8 q12 _ _
                                                         (@Tropic.Mag.ofUnit q8 q12 _ _ (@Tropic.Mag.ofOne q8 q12 _ (Tropic.spot_intro q8 q12 3 q9 17 rfl rfl))) _ q43) (@Tropic.checked q8 q12 _ 17 rfl rfl)
                                                       have q101 := fun (q16 : Tropic.Promo q8 true q6 q5) => have q23 := (Tropic.Step.cmp_link _ q22 _ _ (Tropic.Step.promo_cmp _ _ _ _ q16) (Tropic.Step.cmp_z _ _ _ _ q21) :);
                                                         have q24 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q12 4 q3 17 rfl rfl) _ _ (Tropic.spot_intro q8 q12 5 q4 17 rfl rfl) _ _
                                                         (Tropic.spot_intro q8 q12 2 q5 17 rfl rfl) rfl q23 :); have q25 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8
                                                         (Tropic.Mag.join q8 q4 q2) q11) q10) (Q 509999999)) _ q24 :); have q26 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q12 _ _ (@Tropic.Mag.ofOne q8 q12 _
                                                         (Tropic.spot_intro q8 q12 3 q9 17 rfl rfl))) _ q25 :); have q47 := (Tropic.Mag.weak _ _ _ q22 _ _ (Tropic.spot_intro q8 q12 1 q6 17 rfl rfl) _ _
                                                         (Tropic.spot_intro q8 q12 2 q5 17 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q16) (Tropic.Step.cmp_z _ _ _ _ q21) (Tropic.Mag.twoMark q8 q4) :); have q50 := (fun
                                                         (q48 : Tropic.Good q8 false false q3) => Tropic.Step.cmp_link _ q22 _ _ (Tropic.Step.promo_cmp _ _ _ _ q16) (Tropic.Step.cmp_z _ _ _ _ q21)
                                                         (Tropic.Step.prod_left q8 q3 q4 q5 rfl q48) :); have q55 := (fun (q45 : Tropic.Cmp q8 q22 q3 q9) => have q51 := (Tropic.Mag.weak _ _ _ _ _ _
                                                         (Tropic.spot_intro q8 q12 4 q3 17 rfl rfl) _ _ (Tropic.spot_intro q8 q12 3 q9 17 rfl rfl) q45 q50 (Tropic.Mag.twoMark q8 q4) :); have q52 := (Tropic.Mag.plus _ _ _ _ q46 _
                                                         (Tropic.Mag.plus _ _ _ _ q47 _ q51) :); have q53 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q12 q4 _ (@Tropic.Mag.ofUnit q8 q12 q4 _ q24) _
                                                         (@Tropic.Mag.marked q8 q12 q4 q4 _ q38 (@Tropic.Mag.rootMark q8 q4))) _ q52 :); have q54 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q12 3 q9 17 rfl rfl) _ _
                                                         (Tropic.spot_intro q8 q12 1 q6 17 rfl rfl) q21 q19 _ q53 (@Tropic.checked q8 q12 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q54 :) :);
                                                         have q56 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q12 3 q9 17 rfl rfl) q55 :); have q65 := (fun (q60 : Tropic.Good q8 true true q3) =>
                                                         have q64 := (Tropic.Step.prod_sign q8 q3 q4 q5 rfl true false q60 (Classical.byContradiction q63) :); (Tropic.Step.promo_sign _ _ _ _ q16 q64 :) :); have q67 := (fun
                                                         (q44 : ¬Tropic.Cmp q8 q22 q3 q2) => have q57 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q12 7 q2 17 rfl rfl) q44 :); have q58 := (Tropic.Lin.plus _ _ _ _
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))) q56 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))) q57 :); have q59 := (Tropic.Lin.plus _ _ _ _ _
                                                         (@Tropic.Lin.ofZero q8 q12 _ q3 _ (@Tropic.Lin.radd q8 q12 q2 _ (Tropic.spot_intro q8 q12 7 q2 17 rfl rfl) q9 _ (Tropic.spot_intro q8 q12 3 q9 17 rfl rfl) q3 _
                                                         (Tropic.spot_intro q8 q12 4 q3 17 rfl rfl) rfl)) _ q58 :); (Tropic.Lin.finish q8 q12 true q3 true (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.spot_intro q8 q12 4 q3 17 rfl rfl)
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))
                                                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))))) q59 0 (@Tropic.checked q8 q12 _ 17 rfl rfl) q65 :) :);
                                                         have q68 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q12 4 q3 17 rfl rfl) _ _ (Tropic.spot_intro q8 q12 7 q2 17 rfl rfl) (Classical.byContradiction q67) q50 q35 :);
                                                         have q69 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q8 q12 _ q22 q6 _ (Tropic.spot_intro q8 q12 1 q6 17 rfl rfl) q5 _ (Tropic.spot_intro q8 q12 2 q5 17 rfl rfl)
                                                         (Tropic.Step.promo_cmp _ _ _ _ q16) (Tropic.Step.cmp_z _ _ _ _ q21) q35) _ q68 :); have q70 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q26 _ q37) _
                                                         (Tropic.Mag.plus _ _ _ _ q43 _ q69) :); have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q12 3 q9 17 rfl rfl) _ _
                                                         (Tropic.spot_intro q8 q12 1 q6 17 rfl rfl) q21 q19 _ q70 q71 :); have q89 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q72 q79) q88 :);
                                                         have q100 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q89 q97) q99 :); (Tropic.Mag.finish _ _ q100 :)
                                                       have q102 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q12 2 q5 17 rfl rfl) q101
                                                       have q108 := Tropic.checked q8 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot
                                                         (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.spot (Nat.pow 17 0))))
                                                         (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1))) 1))) 17 rfl rfl
                                                       have q109 := @Iff.mp (0 < q6) (¬Tropic.Good q8 true true q6) (Tropic.Op.ltNot q8 q32 q6) (@And.left _ _ (@Slack_growth _))
                                                       have q111 := fun (q1 : ¬q5 ≤ q6) => have q105 := (fun (q103 : ¬Tropic.Good q8 true false (Tropic.Op.sub q8 q5 q6)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q8 q5 q6)
                                                         (@Tropic.Step.sign_cover q8 _ q103)) :); have q106 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q13 (Classical.byContradiction q105) :); have q107 := (Tropic.Lin.plus _ _ _ _
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))) q102 (Tropic.Pack.spot (Nat.pow 17 0)) q106 :);
                                                         (Tropic.Lin.finish q8 q12 true q6 true (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.spot_intro q8 q12 1 q6 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                            (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Lin.plus _ _ _ _ _ q15 _ q107) 0 q108 q109 :)
                                                       exact Classical.byContradiction q111)
  apply le_tinyHorizon
  unfold Cloud at c h
  (suffices q0 : ∀ (capture : ℝ) (capture_1 : ℕ), Real.exp capture ≤ Nat.cast capture_1 → ∀ (capture_2 : ℕ)
     (capture_3 : ℝ), (Nat.cast capture_2 + 1) * capture_3 ≤ capture → ∀ (n : ℕ), Nat.cast n ≤ Real.exp capture_3 → n ^ (capture_2 + 1) ≤ capture_1 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed ℝ
      let q5 := Slack 1
      let q21 := Slack 2
      let q22 : (Hy ℝ) := hnatCast idx + 1
      have q23 := @instAddHy._proof_1 ℝ Real.instAdd (hnatCast idx) 1
      have q68 := fun (q1 : ShelfModel.Stage) => have q66 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 q5 q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q5 _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 q5) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hexp q5) _ (fun i => Real.exp (q2 i)) (@Transfer.Prog.models_empty q1) q9 :); have q64 := (fun
        (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 horizonN q6) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ horizonN _ q6 (@Transfer.Prog.models_empty q1) q7 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast horizonN) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hnatCast horizonN) _ (fun i => Nat.cast (q6 i)) q10 q12 :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q13 :); have q63 := (fun (q15 : Reidx q1) (q16 : ∀ (i : ShelfModel.Sample), Real.exp (q2 (q15.run i)) ≤ Nat.cast (q6 (q15.run i))) => have q61 := (fun (q17 : ShelfModel.Sample → ℕ) (q18 : Rep q15.stage idx q17) =>
        have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ idx _ q17 (@Transfer.Prog.models_empty q15.stage) q18 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast idx) _ q24 :);
        have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hnatCast idx) _ (fun i => Nat.cast (q17 i)) (@Transfer.Prog.models_empty q15.stage) q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 1 _ (fun i => 1) q26
        (@Transfer.tr_std q15.stage ℝ 1) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q22 _ (fun i => Nat.cast (q17 i) + 1) (@Transfer.Prog.models_empty q15.stage) (Transfer.Prog.rep_read _ _ _ _ _ q23 _ q27) :);
        have q59 := (fun (q19 : ShelfModel.Sample → ℝ) (q20 : Rep q15.stage q21 q19) => have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q21 _ q19 q28 q20 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℝ Real.instMul q22 q21) _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (q22 * q21) _ (fun i => (Nat.cast (q17 i) + 1) * q19 i) (@Transfer.Prog.models_empty q15.stage) q30 :);
        have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q5 _ (fun i => q2 (q15.run i)) q31 (Rep.reidx q3 q15) :); have q33 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q32 :); have q58 := (fun
        (q34 : Reidx q15.stage) (q35 : ∀ (i : ShelfModel.Sample), (Nat.cast (q17 (q34.run i)) + 1) * q19 (q34.run i) ≤ q2 (q15.run (q34.run i))) => have q41 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q21 _ (fun i => q19 (q34.run i))
        (@Transfer.Prog.models_empty q34.stage) (Rep.reidx q20 q34) :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 q21) _ q41 :); have q56 := (fun (q36 : ShelfModel.Sample → ℕ) (q37 : Rep q34.stage n q36) =>
        have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q36 (@Transfer.Prog.models_empty q34.stage) q37 :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q38 :);
        have q40 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hnatCast n) _ (fun i => Nat.cast (q36 i)) (@Transfer.Prog.models_empty q34.stage) q39 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hexp q21) _ (fun i =>
        Real.exp (q19 (q34.run i))) q40 q42 :); have q44 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q43 :); have q55 := (fun (q45 : Reidx q34.stage) (q46 : ∀ (i : ShelfModel.Sample), Nat.cast (q36 (q45.run i)) ≤ Real.exp
        (q19 (q34.run (q45.run i)))) => have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q36 (q45.run i)) (@Transfer.Prog.models_empty q45.stage) (Rep.reidx q37 q45) :);
        have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ idx _ (fun i => q17 (q34.run (q45.run i))) q47 (Rep.reidx (Rep.reidx q18 q34) q45) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ horizonN _
        (fun i => q6 (q15.run (q34.run (q45.run i)))) q48 (Rep.reidx (Rep.reidx (Rep.reidx q7 q15) q34) q45) :); have q50 := (Transfer.Prog.tr_readProp _ ((fun ρ =>
        ρ.1.1.2 ^ (ρ.1.2 + 1) ≤ ρ.2 : ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ → Prop)) :) _ _ q49 :); have q53 := (fun (q51 : ShelfModel.Sample) => q0 _ _ (q16 (q34.run (q45.run q51))) _ _ (q35 (q45.run q51)) _ (q46 q51) :);
        (Transfer.doneBase q45.stage _ (Transfer.finish _ _ q50 q53) :) :); (Transfer.dischargeProof _ _ _ h _ q44 q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q34.stage Type ℕ) q56 :) :);
        (Transfer.dischargeProof _ _ _ d _ q33 q58 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15.stage Type ℝ) q59 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15.stage Type ℕ) q61 :) :);
        (Transfer.dischargeProof _ _ _ c _ q14 q63 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q64 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q66 :)
      exact Transfer.doneClose _ _ q68); clear n h c d; intro capture capture c capture capture d n h)
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_pow]
  apply (pow_le_pow_left₀ (by positivity) h _).trans
  rw [← Real.exp_nat_mul]
  push_cast
  exact (Real.exp_le_exp.mpr d).trans c
