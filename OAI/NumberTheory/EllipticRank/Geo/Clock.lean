-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Geo.Base
public import OAI.NumberTheory.EllipticRank.SAM.Clock

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq

/-- Phase period (twice the number of phase positions in the register). -/
def phase : ℕˢ := 2 ^ (bit * idx ^ 3)

theorem phase_bound : phase ≤ EjN 1 := by
  have h : (bit : ℝˢ) * (idx : ℝˢ)^3 ≤ Ejbits 1 := by (set_option backward.isDefEq.respectTransparency false in
                                                       let q2 : (Hy ℝ) := hnatCast bit
                                                       let q3 : (Hy ℝ) := hnatCast idx
                                                       let q4 := q3 ^ 3
                                                       let q5 := q2 * q4
                                                       let q6 : (Hy ℝ) := hnatCast (Ejbits 1)
                                                       have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                       let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                                       have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1048574)
                                                       let q10 : (Hy ℝ) := hnatCast (Qbits 510000000)
                                                       let q11 := Tropic.Op.sub q8 q10 q6
                                                       let q12 := hlog (Q 510000000)
                                                       let q13 := q10 ^ 1
                                                       let q14 := q13 * q10
                                                       let q15 := chainLog 510000000
                                                       let q16 := hlog (Q 0)
                                                       let q17 := chainLog 0
                                                       let q18 : (Tropic.Basis q8) := { base := 2097167, env := Tropic.fork q8 10 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => Tropic.Op.sub q8 q5 q6) fun h => q6)
                                                                                          (Tropic.fork q8 2 (fun h => q5) (Tropic.fork q8 3 (fun h => q2 * 1048576) fun h => q2))) (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h =>
                                                                                          Tropic.Op.sub q8 (q2 * 1048576) q10) (Tropic.fork q8 6 (fun h => q10) fun h => q11)) (Tropic.fork q8 8 (fun h => Tropic.Op.sub q8 q12 q10)
                                                                                          (Tropic.fork q8 9 (fun h => q12) fun h => q13)))) (Tropic.fork q8 16 (Tropic.fork q8 13 (Tropic.fork q8 11 (fun h => Tropic.Op.sub q8 q6 q14)
                                                         (Tropic.fork q8 12 (fun h => q14) fun h => Tropic.Step.one q8)) (Tropic.fork q8 14 (fun h => q15) (Tropic.fork q8 15 (fun h => Tropic.Op.sub q8 q12 q15) fun h =>
                                                         Tropic.Op.sub q8 q16 q17))) (Tropic.fork q8 19 (Tropic.fork q8 17 (fun h => q17) (Tropic.fork q8 18 (fun h => q16) fun h => Tropic.Step.cost q8 q17)) (Tropic.fork q8 20 (fun h => q3)
                                                         (Tropic.fork q8 21 (fun h => q4) fun h => Tropic.Step.cost q8 q3)))) }
                                                       have q19 := Tropic.spot_intro q8 q18 0 (Tropic.Op.sub q8 q5 q6) 2097167 rfl rfl
                                                       have q20 := Tropic.Lin.radd _ _ _ _ q19 _ _ (Tropic.spot_intro q8 q18 1 q6 2097167 rfl rfl) _ _ (Tropic.spot_intro q8 q18 2 q5 2097167 rfl rfl) (Tropic.Op.subRow q8 q5 q6)
                                                       have q21 := Tropic.spot_intro q8 q18 3 (q2 * 1048576) 2097167 rfl rfl
                                                       have q22 := Tropic.Op.flipMul q8 q2 1048576 (q2 * 1048576) rfl
                                                       have q23 := Tropic.Op.scaleMul _ _ _ _ _ _ q22 (Tropic.Op.castRow q8 1048576)
                                                       have q24 := Tropic.Lin.rscale _ _ _ _ q21 _ _ (Tropic.spot_intro q8 q18 4 q2 2097167 rfl rfl) _ _ q23
                                                       have q25 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q20) _ q24
                                                       have q26 := Tropic.Lin.rzPlus _ _ _ q25 _ (@Tropic.Lin.rzPlus q8 q18 _ (@Tropic.Lin.radd q8 q18 _ _ (@Tropic.spot_intro q8 q18 5 _ 2097167 rfl rfl) q10 _
                                                         (@Tropic.spot_intro q8 q18 6 q10 2097167 rfl rfl) _ _ q21 (@Tropic.Op.subRow q8 _ q10)) _ (@Tropic.Lin.radd q8 q18 q11 _ (@Tropic.spot_intro q8 q18 7 q11 2097167 rfl rfl) q6 _
                                                         (Tropic.spot_intro q8 q18 1 q6 2097167 rfl rfl) q10 _ (@Tropic.spot_intro q8 q18 6 q10 2097167 rfl rfl) (@Tropic.Op.subRow q8 q10 q6)))
                                                       have q27 := Tropic.Lin.ofGood _ _ true q11 false _ _ (Tropic.spot_intro q8 q18 4 q2 2097167 rfl rfl) (trop_hnatCast bit)
                                                       have q28 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 2097167 4)) q27 1048576
                                                       have q29 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q26) _ q28
                                                       let q31 := Tropic.Step.two q8
                                                       have q33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q18 _ (@Tropic.Lin.radd q8 q18 _ _ (@Tropic.spot_intro q8 q18 5 _ 2097167 rfl rfl) q10 _
                                                         (@Tropic.spot_intro q8 q18 6 q10 2097167 rfl rfl) _ _ q21 (@Tropic.Op.subRow q8 _ q10))) _ (@Tropic.Lin.rzNeg q8 q18 _ (@Tropic.Lin.radd q8 q18 q11 _
                                                         (@Tropic.spot_intro q8 q18 7 q11 2097167 rfl rfl) q6 _ (Tropic.spot_intro q8 q18 1 q6 2097167 rfl rfl) q10 _ (@Tropic.spot_intro q8 q18 6 q10 2097167 rfl rfl)
                                                         (@Tropic.Op.subRow q8 q10 q6)))
                                                       have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q18 _ q24) _ q33
                                                       have q36 := Tropic.Lin.ofZero _ _ true q2 _ (@Tropic.Lin.rzPlus q8 q18 _ q24 _ (@Tropic.Lin.radd q8 q18 _ _ (@Tropic.spot_intro q8 q18 5 _ 2097167 rfl rfl) q10 _
                                                         (@Tropic.spot_intro q8 q18 6 q10 2097167 rfl rfl) _ _ q21 (@Tropic.Op.subRow q8 _ q10)))
                                                       have q38 := Tropic.spot_intro q8 q18 13 (Tropic.Step.one q8) 2097167 rfl rfl
                                                       have q41 := fun (q39 : Tropic.Good q8 false false (Tropic.Step.one q8)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q39)
                                                       have q42 := Tropic.Mag.ofUnit _ _ q17 _ (Tropic.Mag.ofOne _ _ _ q38)
                                                       have q44 := Tropic.Op.aliasEq _ _ _ (Tropic.Op.powOne q8 q10)
                                                       have q45 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q8 q18 10 q13 2097167 rfl rfl) _ _ (Tropic.spot_intro q8 q18 6 q10 2097167 rfl rfl) _ _ q44
                                                       have q46 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q18 _ _ (@Tropic.spot_intro q8 q18 5 _ 2097167 rfl rfl) q10 _ (Tropic.spot_intro q8 q18 6 q10 2097167 rfl rfl) _ _ q21
                                                         (@Tropic.Op.subRow q8 _ q10)) _ q45
                                                       have q47 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzPlus _ _ _ q24 _ q46)
                                                       have q48 := Tropic.spot_intro q8 q18 5 (Tropic.Op.sub q8 (q2 * 1048576) q10) 2097167 rfl rfl
                                                       have q49 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q8 _ q10) bit_trigger)
                                                       have q54 := Tropic.Lin.ofZero _ _ true q12 _ (@Tropic.Lin.rzPlus q8 q18 _ (@Tropic.Lin.radd q8 q18 q11 _ (@Tropic.spot_intro q8 q18 7 q11 2097167 rfl rfl) q6 _
                                                         (Tropic.spot_intro q8 q18 1 q6 2097167 rfl rfl) q10 _ (Tropic.spot_intro q8 q18 6 q10 2097167 rfl rfl) (@Tropic.Op.subRow q8 q10 q6)) _ (@Tropic.Lin.radd q8 q18 _ _
                                                         (@Tropic.spot_intro q8 q18 8 _ 2097167 rfl rfl) q10 _ (Tropic.spot_intro q8 q18 6 q10 2097167 rfl rfl) q12 _ (Tropic.spot_intro q8 q18 9 q12 2097167 rfl rfl)
                                                         (@Tropic.Op.subRow q8 q12 q10)))
                                                       have q57 := @Iff.mp _ (Tropic.Good q8 true true q11) (Tropic.Op.leSub q8 q10 q6) (@And.left _ _ (@And.right _ _ (@Ejbits_trigger _)))
                                                       have q58 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q8 q18 7 q11 2097167 rfl rfl) q57
                                                       have q59 := Tropic.spot_intro q8 q18 8 (Tropic.Op.sub q8 q12 q10) 2097167 rfl rfl
                                                       have q60 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 q12 q10)) (Tropic.Op.leSub q8 q12 q10) (@And.left _ _ (@Qbits_cmp _))
                                                       have q61 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 7))) q58 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 8)))
                                                         (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q59 q60)
                                                       have q63 := fun (q53 : ¬Tropic.Cmp q8 q31 q12 q6) => have q55 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q18 1 q6 2097167 rfl rfl) q53 :);
                                                         have q56 := (Tropic.Lin.plus _ _ _ _ _ q54 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 1))) q55 :);
                                                         (Tropic.Lin.finish q8 q18 true q12 true (Tropic.Pack.spot (Nat.pow 2097167 9)) (Tropic.spot_intro q8 q18 9 q12 2097167 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2097167 7)) (Tropic.Pack.spot (Nat.pow 2097167 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 6))))
                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2097167 8)) (Tropic.Pack.spot (Nat.pow 2097167 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 9)))))
                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 2097167 8))))) (Tropic.Lin.plus _ _ _ _ _ q56 _ q61) 0 (@Tropic.checked q8 q18 _ 2097167 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q8 _ q12) (@And.left _ _
                                                         (@logQ_large _))) :)
                                                       let q65 := Tropic.Step.zero q8
                                                       have q67 := fun (q64 : Tropic.Good q8 false false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q8 true true q12) (Tropic.Op.ltNot q8 q65 q12) (@And.left _ _ (@logQ_large _))
                                                         (Tropic.Step.of_zero q8 q12 true q64)
                                                       have q68 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q63) q67
                                                       have q71 := fun (q69 : Tropic.Good q8 false false q4) => @Iff.mp (0 < q3) (¬Tropic.Good q8 true true q3) (Tropic.Op.ltNot q8 q65 q3) (@And.left _ _ idx_growth) (@Iff.mp _ _
                                                         (@Tropic.Step.pow_odd q8 q3 q4 1 rfl _) (@Tropic.Step.of_zero q8 q4 _ q69))
                                                       have q74 := fun (q72 : ¬Tropic.Good q8 true false q4) => @Iff.mp (0 < q3) (¬Tropic.Good q8 true true q3) (Tropic.Op.ltNot q8 q65 q3) (@And.left _ _ idx_growth) (@Iff.mp _ _
                                                         (@Tropic.Step.pow_odd q8 q3 q4 1 rfl _) (@Tropic.Step.sign_cover q8 q4 q72))
                                                       have q75 := Tropic.Step.prod_sign q8 q2 q4 q5 rfl false false (trop_hnatCast bit) (Classical.byContradiction q74)
                                                       have q87 := Tropic.Lin.ofZero _ _ false q15 _ (@Tropic.Lin.rzNeg q8 q18 _ (@Tropic.Lin.radd q8 q18 _ _ (@Tropic.spot_intro q8 q18 15 _ 2097167 rfl rfl) q15 _
                                                         (Tropic.spot_intro q8 q18 14 q15 2097167 rfl rfl) q12 _ (Tropic.spot_intro q8 q18 9 q12 2097167 rfl rfl) (@Tropic.Op.subRow q8 q12 q15)))
                                                       have q89 := Tropic.spot_intro q8 q18 15 (Tropic.Op.sub q8 q12 q15) 2097167 rfl rfl
                                                       have q90 := @Iff.mp _ (Tropic.Good q8 false false (Tropic.Op.sub q8 q12 q15)) (Tropic.Op.eqSub q8 q12 q15) (chainLog_def 510000000)
                                                       have q92 := @Nat.le_of_ble_eq_true (Nat.succ 0) 510000000 rfl
                                                       have q93 := @Iff.mp _ (¬Tropic.Cmp q8 q17 q15 (Tropic.Step.one q8)) (@Iff.refl _) (chainLog_gap q92)
                                                       have q95 := fun (q86 : ¬Tropic.Cmp q8 q31 q15 q12) => have q88 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q8 q18 9 q12 2097167 rfl rfl) q86 :);
                                                         have q91 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 9))) q88 (Tropic.Pack.spot (Nat.pow 2097167 15))
                                                         (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q89 q90) :); (Tropic.Lin.finish q8 q18 false q15 true (Tropic.Pack.spot (Nat.pow 2097167 14)) (Tropic.spot_intro q8 q18 14 q15 2097167 rfl rfl)
                                                                                                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2097167 15)) (Tropic.Pack.spot
                                                                                                            (Nat.pow 2097167 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 9))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                            (Tropic.Pack.spot (Nat.pow 2097167 9))) (Tropic.Pack.spot (Nat.pow 2097167 15)))) (Tropic.Lin.plus _ _ _ _ _ q87 _ q91) 0
                                                                                                            (@Tropic.checked q8 q18 _ 2097167 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q93) :)
                                                       have q96 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q18 14 q15 2097167 rfl rfl) _ _ (Tropic.spot_intro q8 q18 9 q12 2097167 rfl rfl) (Classical.byContradiction q95)
                                                         (Tropic.Step.cmp_z _ _ _ _ q93) (Tropic.Mag.twoMark q8 q17)
                                                       have q97 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q18 9 q12 2097167 rfl rfl) _ _ (Tropic.spot_intro q8 q18 1 q6 2097167 rfl rfl) (Classical.byContradiction q63) q67
                                                         (Tropic.Mag.twoMark q8 q17)
                                                       have q101 := Tropic.Lin.ofZero _ _ true q14 _ (@Tropic.Lin.rzNeg q8 q18 _ (@Tropic.Lin.radd q8 q18 _ _ (@Tropic.spot_intro q8 q18 11 _ 2097167 rfl rfl) q14 _
                                                         (Tropic.spot_intro q8 q18 12 q14 2097167 rfl rfl) q6 _ (Tropic.spot_intro q8 q18 1 q6 2097167 rfl rfl) (@Tropic.Op.subRow q8 q6 q14)))
                                                       have q103 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q6 q14) (@And.left _ _ (@Ejbits_trigger _)))
                                                       have q104 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q8 q18 11 _ 2097167 rfl rfl) q103
                                                       have q117 := Tropic.checked q8 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2097167 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 13))))
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2097167 13)) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                         (Nat.pow 2097167 10)) (Tropic.Pack.spot (Nat.pow 2097167 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 12)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                         (Nat.pow 2097167 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 14)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2097167 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 2097167 9)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2097167 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 2097167 1)))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2097167 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 4))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                         (Tropic.Pack.spot (Nat.pow 2097167 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2097167 1)) (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 2097167 12)))))))) 2097167 rfl rfl
                                                       have q123 := fun (q35 : Tropic.Cmp q8 q31 q6 q2) => have q78 := (fun (q52 : Tropic.Good q8 true true q2) => have q76 := (Tropic.Step.prod_sign q8 q2 q4 q5 rfl true false q52
                                                         (Classical.byContradiction q74) :); (Tropic.Step.prod_nz q8 q2 q4 q5 rfl (Tropic.Step.cmp_link _ _ _ _ q35 q68) q71 (Tropic.Step.sign_zero _ _ q75 q76) :) :); have q80 := (fun
                                                         (q43 : ¬Tropic.Promo q8 true q2 q13) => have q50 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q18 10 q13 2097167 rfl rfl) q43 :); have q51 := (Tropic.Lin.plus _ _ _ _
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 5))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q48 q49) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 10))) q50 :);
                                                         (Tropic.Lin.finish q8 q18 true q2 true (Tropic.Pack.spot (Nat.pow 2097167 4)) (Tropic.spot_intro q8 q18 4 q2 2097167 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                         (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2097167 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2097167 4)) 1048576))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2097167 5)) (Tropic.Pack.spot (Nat.pow 2097167 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 3)))) (Tropic.Pack.plus
                                                         (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2097167 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2097167 6)) 1))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 2097167 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 10))))) (Tropic.Lin.plus _ _ _ _ _ q47 _ q51) 1048575
                                                         (@Tropic.checked q8 q18 _ 2097167 rfl rfl) q78 :) :); have q81 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q80) :); have q82 := (Tropic.Step.cmp_link _ q31 _ _ q81
                                                         (Tropic.Step.cmp_link _ _ _ _ q35 q68) :); have q99 := (Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q8 q18 4 q2 2097167 rfl rfl) _ _
                                                         (Tropic.spot_intro q8 q18 10 q13 2097167 rfl rfl) q81 (Tropic.Step.cmp_link _ _ _ _ q35 q68) (Tropic.Mag.twoMark q8 q17) :); have q109 := (fun
                                                         (q107 : ¬Tropic.Good q8 true false q13) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q80) (Tropic.Step.sign_cover _ _ q107) :);
                                                         have q110 := (Tropic.Step.prod_sign q8 q13 q10 q14 rfl false false (Classical.byContradiction q109) (trop_hnatCast (Qbits 510000000)) :); have q119 := (fun
                                                         (q37 : Tropic.Cmp q8 q31 q2 q10) => have q83 := (Tropic.Step.cmp_link _ _ _ _ q37 (Tropic.Step.cmp_link _ _ _ _ q35 q68) :); have q84 := (Tropic.Mag.ofMul _ _ _ _
                                                         (Tropic.spot_intro q8 q18 10 q13 2097167 rfl rfl) _ _ (Tropic.spot_intro q8 q18 6 q10 2097167 rfl rfl) _ _ (Tropic.spot_intro q8 q18 12 q14 2097167 rfl rfl) rfl
                                                         (Tropic.Step.prod_nz q8 q13 q10 q14 rfl q82 q83) :); have q85 := (Tropic.Mag.ofUnit _ _ q17 _ (Tropic.Mag.negUnit _ _ _ q84) :); have q98 := (Tropic.Mag.plus _ _ _ _
                                                         (Tropic.Mag.plus _ _ _ _ q42 _ q85) _ (Tropic.Mag.plus _ _ _ _ q96 _ q97) :); have q112 := (fun (q106 : Tropic.Good q8 true true q14) => Tropic.Step.prod_nz q8 q13 q10 q14 rfl q82 q83
                                                         (Tropic.Step.sign_zero _ _ q110 q106) :); have q114 := (fun (q100 : ¬Tropic.Cmp q8 q31 q14 q6) => have q102 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                         (Tropic.spot_intro q8 q18 1 q6 2097167 rfl rfl) q100 :); have q105 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 1))) q102 (Tropic.Pack.spot
                                                         (Nat.pow 2097167 11)) q104 :); (Tropic.Lin.finish q8 q18 true q14 true (Tropic.Pack.spot (Nat.pow 2097167 12)) (Tropic.spot_intro q8 q18 12 q14 2097167 rfl rfl) (Tropic.Pack.plus
                                                         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2097167 11)) (Tropic.Pack.spot (Nat.pow 2097167 12))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 2097167 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 1))) (Tropic.Pack.spot (Nat.pow 2097167 11)))) (Tropic.Lin.plus _ _ _ _ _ q101 _ q105) 0
                                                         (@Tropic.checked q8 q18 _ 2097167 rfl rfl) q112 :) :); have q115 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q18 12 q14 2097167 rfl rfl) _ _
                                                         (Tropic.spot_intro q8 q18 1 q6 2097167 rfl rfl) (Classical.byContradiction q114) (Tropic.Step.prod_nz q8 q13 q10 q14 rfl q82 q83) (Tropic.Mag.twoMark q8 q17) :);
                                                         have q116 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q18 q17 _ (@Tropic.Mag.times q8 q18 q17 _ (@Tropic.Mag.weak q8 q18 q17 q31 q6 _
                                                         (Tropic.spot_intro q8 q18 1 q6 2097167 rfl rfl) q2 _ (Tropic.spot_intro q8 q18 4 q2 2097167 rfl rfl) q35 q68 (Tropic.Mag.twoMark q8 q17)) 2) _ (@Tropic.Mag.weak q8 q18 q17 q31 q2 _
                                                         (Tropic.spot_intro q8 q18 4 q2 2097167 rfl rfl) q10 _ (Tropic.spot_intro q8 q18 6 q10 2097167 rfl rfl) q37 (Tropic.Step.cmp_link _ _ _ _ q35 q68) (Tropic.Mag.twoMark q8 q17))) _
                                                         (Tropic.Mag.plus _ _ _ _ q99 _ q115) :); have q118 := (Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ (Tropic.spot_intro q8 q18 14 q15 2097167 rfl rfl) q93 q41 _
                                                         (Tropic.Mag.plus _ _ _ _ q98 _ q116) q117 :); (Tropic.Mag.finish _ _ q118 :) :); have q120 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                         (Tropic.spot_intro q8 q18 6 q10 2097167 rfl rfl) q119 :); have q121 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 6))) q120 (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 2097167 5))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q48 q49) :);
                                                         (Tropic.Lin.finish q8 q18 true q2 true (Tropic.Pack.spot (Nat.pow 2097167 4)) (Tropic.spot_intro q8 q18 4 q2 2097167 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                            (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2097167 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2097167 4)) 1048576))) (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2097167 5)) (Tropic.Pack.spot (Nat.pow 2097167 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 3))))) (Tropic.Pack.plus
                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 5))))) (Tropic.Lin.plus _ _ _ _ _ q36 _ q121) 1048575
                                                            (@Tropic.checked q8 q18 _ 2097167 rfl rfl) q78 :)
                                                       have q124 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q18 4 q2 2097167 rfl rfl) q123
                                                       have q125 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 4))) q124 1048576
                                                       have q126 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q34) _ q125
                                                       have q127 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q8 _ q10) bit_trigger)
                                                       have q133 := fun (q130 : Tropic.Good q8 true true q6) => have q131 := (Tropic.Step.sign_zero q8 q6 (trop_hnatCast (Ejbits 1)) q130 :);
                                                         (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q63) q67 q131 :)
                                                       have q135 := fun (q32 : ¬Tropic.Cmp q8 q31 q6 q11) => have q128 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q8 q18 7 q11 2097167 rfl rfl) q32 :);
                                                         have q129 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 2097167 5)) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q48 q127) (Tropic.Pack.spot (Nat.pow 2097167 7)) q128 :);
                                                         (Tropic.Lin.finish q8 q18 true q6 true (Tropic.Pack.spot (Nat.pow 2097167 1)) (Tropic.spot_intro q8 q18 1 q6 2097167 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2097167 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                            (Nat.pow 2097167 4)) 1048576)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2097167 5)) (Tropic.Pack.spot
                                                            (Nat.pow 2097167 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 3))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2097167 7))
                                                            (Tropic.Pack.spot (Nat.pow 2097167 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 6))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 2097167 4))) 1048576)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2097167 5)) (Tropic.Pack.spot (Nat.pow 2097167 7)))) (Tropic.Lin.plus _ _ _ _ _ q126 _ q129) 0
                                                            (@Tropic.checked q8 q18 _ 2097167 rfl rfl) q133 :)
                                                       have q136 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q135) q68
                                                       have q138 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q18 _ _ (Tropic.Mag.ofOne _ _ _ q38)) _ (@Tropic.Mag.marked q8 q18 _ q17 _ (@Tropic.spot_intro q8 q18 19 _ 2097167 rfl rfl)
                                                         (@Tropic.Mag.rightMark q8 _ q3 q17 (@Tropic.Mag.rootMark q8 _)))
                                                       have q139 := Tropic.spot_intro q8 q18 19 (Tropic.Step.cost q8 q17) 2097167 rfl rfl
                                                       have q142 := Tropic.spot_intro q8 q18 16 (Tropic.Op.sub q8 q16 q17) 2097167 rfl rfl
                                                       have q143 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q16 q17) (@chainLog_def _))
                                                       have q147 := fun (q140 : ¬Tropic.Promo q8 true q16 q17) => have q141 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q18 17 q17 2097167 rfl rfl) q140 :);
                                                         have q144 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 17))) q141 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 16)))
                                                         (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q142 q143) :); have q145 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q18 _ q16 _ (@Tropic.Lin.radd q8 q18 _ _
                                                         (@Tropic.spot_intro q8 q18 16 _ 2097167 rfl rfl) q17 _ (Tropic.spot_intro q8 q18 17 q17 2097167 rfl rfl) q16 _ (Tropic.spot_intro q8 q18 18 q16 2097167 rfl rfl)
                                                         (@Tropic.Op.subRow q8 q16 q17))) _ q144 :); (Tropic.Lin.finish q8 q18 true q16 true (Tropic.Pack.spot (Nat.pow 2097167 18)) (Tropic.spot_intro q8 q18 18 q16 2097167 rfl rfl)
                                                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2097167 16)) (Tropic.Pack.spot (Nat.pow 2097167 17)))
                                                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 18)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 17)))
                                                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 16))))) q145 0 (@Tropic.checked q8 q18 _ 2097167 rfl rfl) (@Iff.mp _ _
                                                         (@Tropic.Op.ltNot q8 q65 q16) (@And.left _ _ (@logQ_large _))) :)
                                                       have q148 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q147)
                                                       have q151 := fun (q149 : Tropic.Good q8 false false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q8 true true q16) (Tropic.Op.ltNot q8 q65 q16) (@And.left _ _ (@logQ_large _))
                                                         (Tropic.Step.of_zero q8 q16 true q149)
                                                       let q152 := Tropic.Mag.join q8 q3 q17
                                                       have q153 := Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q8 q18 17 q17 2097167 rfl rfl) _ _ q139 (Tropic.Step.cost_lb q8 q17) (Tropic.Step.cmp_link _ q31 _ _ q148 q151)
                                                         (Tropic.Mag.twoMark q8 q152)
                                                       have q154 := Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q8 q18 18 q16 2097167 rfl rfl) _ _ (Tropic.spot_intro q8 q18 17 q17 2097167 rfl rfl) q148 q151 (Tropic.Mag.twoMark q8 q152)
                                                       have q155 := Tropic.Mag.plus _ _ _ _ q138 _ (Tropic.Mag.plus _ _ _ _ q153 _ q154)
                                                       have q156 := Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ (Tropic.spot_intro q8 q18 18 q16 2097167 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                         (@And.right _ _ idx_growth))) q41 _ q155 (@Tropic.checked q8 q18 _ 2097167 rfl rfl)
                                                       have q157 := Tropic.Mag.ofUnit _ _ q152 _ (Tropic.Mag.ofOne _ _ _ q38)
                                                       have q162 := fun (q158 : Tropic.Good q8 false false q3) => have q159 := (Tropic.Step.of_zero q8 q4 true (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q8 q3 q4 2 rfl) q158) :);
                                                         have q160 := (Iff.mp (Tropic.Step.pow_odd q8 q3 q4 1 rfl true) q159 :); (@Iff.mp (0 < q3) (¬Tropic.Good q8 true true q3) (Tropic.Op.ltNot q8 q65 q3) (@And.left _ _ idx_growth) q160 :)
                                                       have q163 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q8 q18 20 q3 2097167 rfl rfl) _ _ (Tropic.spot_intro q8 q18 21 q4 2097167 rfl rfl) _ rfl q162
                                                       have q164 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q152 _ q163) 2
                                                       have q166 := Tropic.spot_intro q8 q18 22 (Tropic.Step.cost q8 q3) 2097167 rfl rfl
                                                       have q167 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q8 q152)
                                                       have q168 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q166 q167) 6
                                                       have q183 := Tropic.checked q8 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2097167 3)) 1) (Tropic.Pack.swap
                                                         (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2097167 4)) 1048576))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2097167 5)) (Tropic.Pack.spot (Nat.pow 2097167 6)))
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 2097167 5))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 4))) 1048576))) 2097167 rfl rfl
                                                       have q192 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q18 14 q15 2097167 rfl rfl) _ _ (Tropic.spot_intro q8 q18 9 q12 2097167 rfl rfl) (Classical.byContradiction q95)
                                                         (Tropic.Step.cmp_z _ _ _ _ q93) (Tropic.Mag.twoMark q8 q152)
                                                       have q193 := Tropic.Mag.plus _ _ _ _ q192 _ (@Tropic.Mag.plus q8 q18 q152 _ (@Tropic.Mag.weak q8 q18 q152 q31 q12 _ (Tropic.spot_intro q8 q18 9 q12 2097167 rfl rfl) q6 _
                                                         (Tropic.spot_intro q8 q18 1 q6 2097167 rfl rfl) (Classical.byContradiction q63) q67 (Tropic.Mag.twoMark q8 q152)) _ (@Tropic.Mag.times q8 q18 q152 _
                                                         (@Tropic.Mag.weak q8 q18 q152 q31 q6 _ (Tropic.spot_intro q8 q18 1 q6 2097167 rfl rfl) q11 _ (Tropic.spot_intro q8 q18 7 q11 2097167 rfl rfl) (Classical.byContradiction q135) q68
                                                         (Tropic.Mag.twoMark q8 q152)) 2))
                                                       have q204 := Tropic.checked q8 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2097167 11)) (Tropic.Pack.spot
                                                         (Nat.pow 2097167 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 1))) (Tropic.Pack.spot
                                                         (Nat.pow 2097167 11)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 12))) 1))) 2097167 rfl rfl
                                                       have q218 := fun (q216 : Tropic.Good q8 true false q11) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q135) q68 (Tropic.Step.sign_zero _ _ q216 q57)
                                                       have q233 := fun (q1 : ¬q5 ≤ q6) => have q212 := (fun (q210 : ¬Tropic.Good q8 true false (Tropic.Op.sub q8 q5 q6)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q8 q5 q6)
                                                         (@Tropic.Step.sign_cover q8 _ q210)) :); have q213 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q19 (Classical.byContradiction q212) :); have q214 := (Tropic.Lin.plus _ _ _ _
                                                         (Tropic.Pack.spot (Nat.pow 2097167 0)) q213 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 5))) (@Tropic.Lin.ofGood q8 q18 _ q11 _ _ _ q48 q49) :); have q220 := (fun
                                                         (q208 : ¬Tropic.Cmp q8 q31 q11 q5) => have q209 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q18 2 q5 2097167 rfl rfl) q208 :);
                                                         have q215 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 2))) q209 _ q214 :); (Tropic.Lin.finish q8 q18 true q11 false (Tropic.Pack.spot
                                                         (Nat.pow 2097167 7)) (Tropic.spot_intro q8 q18 7 q11 2097167 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2097167 0)) (Tropic.Pack.spot (Nat.pow 2097167 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 2))))) (Tropic.Pack.plus
                                                         (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2097167 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2097167 4)) 1048576)))) (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2097167 5)) (Tropic.Pack.spot (Nat.pow 2097167 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 3))))
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2097167 7)) (Tropic.Pack.spot (Nat.pow 2097167 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 6))))))
                                                         (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2097167 4)) 1048576)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 2))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                         (Nat.pow 2097167 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 5)))))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q215) 0 (@Tropic.checked q8 q18 _ 2097167 rfl rfl) q218 :) :);
                                                         have q221 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q18 7 q11 2097167 rfl rfl) _ _ (Tropic.spot_intro q8 q18 2 q5 2097167 rfl rfl) (Classical.byContradiction q220) q136
                                                         (Tropic.Mag.twoMark q8 q152) :); have q227 := (fun (q137 : ¬Tropic.Good q8 false false q5) => have q165 := (Tropic.Mag.plus _ _ _ _ q164 _ (@Tropic.Mag.times q8 q18 q152 _
                                                         (@Tropic.Mag.ofUnit q8 q18 q152 _ (@Tropic.Mag.ofMul q8 q18 q2 _ (Tropic.spot_intro q8 q18 4 q2 2097167 rfl rfl) q4 _ (Tropic.spot_intro q8 q18 21 q4 2097167 rfl rfl) q5 _
                                                         (Tropic.spot_intro q8 q18 2 q5 2097167 rfl rfl) rfl q137)) 2) :); have q173 := (fun (q170 : Tropic.Good q8 true true q2) => have q171 := (Tropic.Step.sign_zero q8 q2
                                                         (trop_hnatCast bit) q170 :); (q137 (Tropic.Step.prod_left q8 q2 q4 q5 rfl q171) :) :); have q175 := (fun (q169 : ¬Tropic.Promo q8 true q2 q13) => Tropic.Lin.finish q8 q18 true q2 true
                                                         (Tropic.Pack.spot (Nat.pow 2097167 4)) (Tropic.spot_intro q8 q18 4 q2 2097167 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                         (Nat.pow 2097167 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2097167 4)) 1048576))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                         (Nat.pow 2097167 5)) (Tropic.Pack.spot (Nat.pow 2097167 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 3)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                         (Nat.pow 2097167 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2097167 6)) 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 5)))
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 10))))) (@Tropic.Lin.plus q8 q18 _ q2 _ q47 _ (@Tropic.Lin.plus q8 q18 _ q2 _ (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q48 q49) _
                                                         (@Tropic.Lin.ofNotPromo q8 q18 q2 _ q13 _ (Tropic.spot_intro q8 q18 10 q13 2097167 rfl rfl) q169))) 1048575 (@Tropic.checked q8 q18 _ 2097167 rfl rfl) q173 :);
                                                         have q176 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q175) :); have q179 := (fun (q177 : Tropic.Good q8 false false q2) => q137
                                                         (Tropic.Step.prod_left q8 q2 q4 q5 rfl q177) :); have q185 := (fun (q180 : ¬Tropic.Cmp q8 q31 q2 q10) => have q181 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                         (Tropic.spot_intro q8 q18 6 q10 2097167 rfl rfl) q180 :); have q182 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 6))) q181 (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 2097167 5))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q48 q49) :); (Tropic.Lin.finish q8 q18 true q2 true (Tropic.Pack.spot (Nat.pow 2097167 4))
                                                         (Tropic.spot_intro q8 q18 4 q2 2097167 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2097167 3)) 1) (Tropic.Pack.swap
                                                         (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2097167 4)) 1048576))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2097167 5)) (Tropic.Pack.spot (Nat.pow 2097167 6)))
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 2097167 5))))) (Tropic.Lin.plus _ _ _ _ _ q36 _ q182) 1048575 q183 q173 :) :); have q186 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q185) q179 :);
                                                         have q187 := (Tropic.Step.prod_nz q8 q13 q10 q14 rfl (Tropic.Step.cmp_link _ q31 _ _ q176 q179) q186 :); have q188 := (Tropic.Mag.ofMul _ _ _ _
                                                         (Tropic.spot_intro q8 q18 10 q13 2097167 rfl rfl) _ _ (Tropic.spot_intro q8 q18 6 q10 2097167 rfl rfl) _ _ (Tropic.spot_intro q8 q18 12 q14 2097167 rfl rfl) rfl q187 :);
                                                         have q189 := (Tropic.Mag.ofUnit _ _ q152 _ (Tropic.Mag.negUnit _ _ _ q188) :); have q190 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q8 q18 q152 _
                                                         (@Tropic.Mag.weak q8 q18 q152 q31 q3 _ (Tropic.spot_intro q8 q18 20 q3 2097167 rfl rfl) _ _ q166 (@Tropic.Step.cost_lb q8 q3) q162 (Tropic.Mag.twoMark q8 q152)) 6) _ q189 :);
                                                         have q191 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q157 _ q165) _ (Tropic.Mag.plus _ _ _ _ q168 _ q190) :); have q198 := (fun (q196 : ¬Tropic.Good q8 true false q13) =>
                                                         Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q175) (Tropic.Step.sign_cover _ _ q196) :); have q199 := (Tropic.Step.prod_sign q8 q13 q10 q14 rfl false false
                                                         (Classical.byContradiction q198) (trop_hnatCast (Qbits 510000000)) :); have q201 := (fun (q195 : Tropic.Good q8 true true q14) => Tropic.Step.prod_nz q8 q13 q10 q14 rfl
                                                         (Tropic.Step.cmp_link _ q31 _ _ q176 q179) q186 (Tropic.Step.sign_zero _ _ q199 q195) :); have q206 := (fun (q194 : ¬Tropic.Cmp q8 q31 q14 q6) =>
                                                         have q202 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q18 1 q6 2097167 rfl rfl) q194 :); have q203 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 2097167 1))) q202 (Tropic.Pack.spot (Nat.pow 2097167 11)) q104 :); (Tropic.Lin.finish q8 q18 true q14 true (Tropic.Pack.spot (Nat.pow 2097167 12))
                                                         (Tropic.spot_intro q8 q18 12 q14 2097167 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2097167 11)) (Tropic.Pack.spot
                                                         (Nat.pow 2097167 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 1))) (Tropic.Pack.spot
                                                         (Nat.pow 2097167 11)))) (Tropic.Lin.plus _ _ _ _ _ q101 _ q203) 0 q204 q201 :) :); have q207 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q18 12 q14 2097167 rfl rfl) _ _
                                                         (Tropic.spot_intro q8 q18 1 q6 2097167 rfl rfl) (Classical.byContradiction q206) q187 (Tropic.Mag.twoMark q8 q152) :); have q222 := (Tropic.Mag.plus _ _ _ _ q207 _
                                                         (Tropic.Mag.times _ _ _ _ q221 2) :); have q223 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q18 q152 _ (@Tropic.Mag.weak q8 q18 q152 q31 q2 _
                                                         (Tropic.spot_intro q8 q18 4 q2 2097167 rfl rfl) q10 _ (Tropic.spot_intro q8 q18 6 q10 2097167 rfl rfl) (Classical.byContradiction q185) q179 (Tropic.Mag.twoMark q8 q152)) _
                                                         (@Tropic.Mag.weak q8 q18 q152 q31 q2 _ (Tropic.spot_intro q8 q18 4 q2 2097167 rfl rfl) q13 _ (Tropic.spot_intro q8 q18 10 q13 2097167 rfl rfl) q176 q179
                                                         (Tropic.Mag.twoMark q8 q152))) _ q222 :); have q224 := (Tropic.Mag.plus _ _ _ _ q191 _ (Tropic.Mag.plus _ _ _ _ q193 _ q223) :); have q225 := (Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _
                                                         (Tropic.spot_intro q8 q18 14 q15 2097167 rfl rfl) q93 q41 _ q224 (@Tropic.checked q8 q18 _ 2097167 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q156 q225) :) :);
                                                         have q229 := (fun (q30 : Tropic.Cmp q8 q31 q11 q5) => Tropic.Step.cmp_link _ _ _ _ q30 q136 (Classical.byContradiction q227) :); have q230 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                         (Tropic.spot_intro q8 q18 2 q5 2097167 rfl rfl) q229 :); have q231 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 2))) q230 _ q214 :);
                                                         (Tropic.Lin.finish q8 q18 true q11 false (Tropic.Pack.spot (Nat.pow 2097167 7)) (@Tropic.spot_intro _ _ 7 _ 2097167 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2097167 0)) (Tropic.Pack.spot (Nat.pow 2097167 1))) (Tropic.Pack.swap
                                                            (Tropic.Pack.spot (Nat.pow 2097167 2))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2097167 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                            (Nat.pow 2097167 4)) 1048576)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2097167 5)) (Tropic.Pack.spot (Nat.pow 2097167 6)))
                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2097167 7)) (Tropic.Pack.spot (Nat.pow 2097167 1)))
                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 6)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2097167 4)) 1048576)) (Tropic.Pack.plus (Tropic.Pack.swap
                                                            (Tropic.Pack.spot (Nat.pow 2097167 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2097167 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 5))))))
                                                            (Tropic.Lin.plus _ _ _ _ _ q29 _ q231) 0 (@Tropic.checked q8 q18 _ 2097167 rfl rfl) q218 :)
                                                       exact Classical.byContradiction q233)
  unfold phase EjN
  (suffices q0 : ∀ (capture capture_1 capture_2 : ℕ), Nat.cast capture * HPow.hPow (α := ℝ) (Nat.cast capture_1) (OfNat.ofNat (nat_lit 3)) ≤ Nat.cast capture_2 → HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) (capture * capture_1 ^ OfNat.ofNat
     (nat_lit 3)) ≤ HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) capture_2 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q8 := Ejbits 1
      let q9 : (Hy ℝ) := hnatCast idx ^ 3
      have q10 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast bit) q9
      have q14 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 3 (hnatCast idx)
      have q26 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q27 := bit * idx ^ 3
      have q30 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow 3 idx
      have q50 := fun (q1 : ShelfModel.Stage) => have q48 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 bit q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ bit _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast bit) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast bit) _ (fun i => Nat.cast (q2 i))
        (@Transfer.Prog.models_empty q1) q12 :); have q46 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 idx q4) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ idx _ q4 (@Transfer.Prog.models_empty q1) q5 :);
        have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast idx) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast idx) _ (fun i => Nat.cast (q4 i))
        (@Transfer.Prog.models_empty q1) q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q9 _ ((fun i => Nat.cast (q4 i) ^ 3 : (ShelfModel.Sample → ℝ)) :) q13 (Transfer.Prog.rep_read _ _ _ _ _ q14 _ q17) :);
        have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast bit * q9) _ ((fun i => Nat.cast (q2 i) * Nat.cast (q4 i) ^ 3 : (ShelfModel.Sample → ℝ)) :) (@Transfer.Prog.models_empty q1)
        (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q18) :); have q44 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 q8 q6) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q8 _ q6 (@Transfer.Prog.models_empty q1) q7 :);
        have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q8) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast q8) _ (fun i => Nat.cast (q6 i)) q19 q21 :);
        have q23 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q22 :); have q43 := (fun (q24 : Reidx q1) (q25 : ∀ (i : ShelfModel.Sample), Nat.cast (q2 (q24.run i)) * HPow.hPow (α := ℝ) (Nat.cast (q4 (q24.run i))) (OfNat.ofNat
        (nat_lit 3)) ≤ Nat.cast (q6 (q24.run i))) => have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q24.stage) (@Transfer.tr_std q24.stage ℕ (Nat.cast 2)) :);
        have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ bit _ (fun i => q2 (q24.run i)) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx q3 q24) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ idx _
        (fun i => q4 (q24.run i)) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx q5 q24) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (idx ^ 3 :) _ (fun i => q4 (q24.run i) ^ 3 :) q29
        (Transfer.Prog.rep_read _ _ _ _ _ q30 _ q31) :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat bit (idx ^ 3 :)) _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q27 _
        (fun i => q2 (q24.run i) * q4 (q24.run i) ^ 3 :) q28 q33 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q27) _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
        ((2 ^ q27 : (Obj.El (fixed ℕ))) :) _ ((fun i => Nat.cast 2 ^ (q2 (q24.run i) * q4 (q24.run i) ^ 3) : (ShelfModel.Sample → ℕ)) :) (@Transfer.Prog.models_empty q24.stage) q35 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q8) _ (@Transfer.Prog.models_push _ _ _ _ _ q8 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q24.stage) (@Transfer.tr_std q24.stage ℕ (Nat.cast 2)))
        (@Rep.reidx q1 _ _ q8 q6 q7 q24)) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((2 ^ q8 : (Obj.El (fixed ℕ))) :) _ ((fun i => Nat.cast 2 ^ q6 (q24.run i) : (ShelfModel.Sample → ℕ)) :) q36 q37 :);
        have q39 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q38 :); have q41 := (fun (q40 : ShelfModel.Sample) => q0 _ _ _ (q25 q40) :); (Transfer.doneBase q24.stage _ (Transfer.finish _ _ q39 q41) :) :);
        (Transfer.dischargeProof _ _ _ h _ q23 q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q46 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q48 :)
      exact Transfer.doneClose _ _ q50); clear h; intro capture capture capture h)
  exact pow_le_pow_right₀ (by decide) (by exact_mod_cast h)

private theorem gossip_bound : (2 : ℕˢ) ^ ((bit * idx)^2) ≤ EjN 2 := by
  have h : ((bit : ℝˢ) * (idx : ℝˢ))^2 ≤ Ejbits 2 := by (set_option backward.isDefEq.respectTransparency false in
                                                         let q2 : (Hy ℝ) := hnatCast bit
                                                         let q3 : (Hy ℝ) := hnatCast idx
                                                         let q4 := q2 * q3
                                                         let q5 := q4 ^ 2
                                                         let q6 : (Hy ℝ) := hnatCast (Ejbits 2)
                                                         have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                         let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                                         have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1048574)
                                                         let q10 : (Hy ℝ) := hnatCast (Qbits 510000000)
                                                         let q11 := Tropic.Op.sub q8 q10 q6
                                                         let q12 := hlog (Q 510000000)
                                                         let q13 := q10 ^ 2
                                                         let q14 := q13 * q10
                                                         let q15 := chainLog 510000000
                                                         let q16 := hlog (Q 0)
                                                         let q17 := chainLog 0
                                                         let q18 : (Tropic.Basis q8) := { base := 2097167, env := Tropic.fork q8 10 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => Tropic.Op.sub q8 q5 q6) fun h => q6)
                                                                                            (Tropic.fork q8 2 (fun h => q5) (Tropic.fork q8 3 (fun h => q2 * 1048576) fun h => q2))) (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h =>
                                                                                            Tropic.Op.sub q8 (q2 * 1048576) q10) (Tropic.fork q8 6 (fun h => q10) fun h => q11)) (Tropic.fork q8 8 (fun h => Tropic.Op.sub q8 q12 q10)
                                                                                            (Tropic.fork q8 9 (fun h => q12) fun h => Tropic.Op.sub q8 q6 q14)))) (Tropic.fork q8 16 (Tropic.fork q8 13 (Tropic.fork q8 11 (fun h => q14)
                                                           (Tropic.fork q8 12 (fun h => Tropic.Step.one q8) fun h => q15)) (Tropic.fork q8 14 (fun h => q13) (Tropic.fork q8 15 (fun h => Tropic.Op.sub q8 q12 q15) fun h =>
                                                           Tropic.Op.sub q8 q16 q17))) (Tropic.fork q8 19 (Tropic.fork q8 17 (fun h => q17) (Tropic.fork q8 18 (fun h => q16) fun h => Tropic.Step.cost q8 q17)) (Tropic.fork q8 20 (fun h =>
                                                           q3) (Tropic.fork q8 21 (fun h => q4) fun h => Tropic.Step.cost q8 q3)))) }
                                                         have q19 := Tropic.spot_intro q8 q18 0 (Tropic.Op.sub q8 q5 q6) 2097167 rfl rfl
                                                         have q20 := Tropic.Lin.radd _ _ _ _ q19 _ _ (Tropic.spot_intro q8 q18 1 q6 2097167 rfl rfl) _ _ (Tropic.spot_intro q8 q18 2 q5 2097167 rfl rfl) (Tropic.Op.subRow q8 q5 q6)
                                                         have q21 := Tropic.spot_intro q8 q18 3 (q2 * 1048576) 2097167 rfl rfl
                                                         have q22 := Tropic.Op.flipMul q8 q2 1048576 (q2 * 1048576) rfl
                                                         have q23 := Tropic.Op.scaleMul _ _ _ _ _ _ q22 (Tropic.Op.castRow q8 1048576)
                                                         have q24 := Tropic.Lin.rscale _ _ _ _ q21 _ _ (Tropic.spot_intro q8 q18 4 q2 2097167 rfl rfl) _ _ q23
                                                         have q25 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q20) _ q24
                                                         have q26 := Tropic.Lin.rzPlus _ _ _ q25 _ (@Tropic.Lin.rzPlus q8 q18 _ (@Tropic.Lin.radd q8 q18 _ _ (@Tropic.spot_intro q8 q18 5 _ 2097167 rfl rfl) q10 _
                                                           (@Tropic.spot_intro q8 q18 6 q10 2097167 rfl rfl) _ _ q21 (@Tropic.Op.subRow q8 _ q10)) _ (@Tropic.Lin.radd q8 q18 q11 _ (@Tropic.spot_intro q8 q18 7 q11 2097167 rfl rfl) q6 _
                                                           (Tropic.spot_intro q8 q18 1 q6 2097167 rfl rfl) q10 _ (@Tropic.spot_intro q8 q18 6 q10 2097167 rfl rfl) (@Tropic.Op.subRow q8 q10 q6)))
                                                         have q27 := Tropic.Lin.ofGood _ _ true q11 false _ _ (Tropic.spot_intro q8 q18 4 q2 2097167 rfl rfl) (trop_hnatCast bit)
                                                         have q28 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 2097167 4)) q27 1048576
                                                         have q29 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q26) _ q28
                                                         let q31 := Tropic.Step.two q8
                                                         have q33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q18 _ (@Tropic.Lin.radd q8 q18 _ _ (@Tropic.spot_intro q8 q18 5 _ 2097167 rfl rfl) q10 _
                                                           (@Tropic.spot_intro q8 q18 6 q10 2097167 rfl rfl) _ _ q21 (@Tropic.Op.subRow q8 _ q10))) _ (@Tropic.Lin.rzNeg q8 q18 _ (@Tropic.Lin.radd q8 q18 q11 _
                                                           (@Tropic.spot_intro q8 q18 7 q11 2097167 rfl rfl) q6 _ (Tropic.spot_intro q8 q18 1 q6 2097167 rfl rfl) q10 _ (@Tropic.spot_intro q8 q18 6 q10 2097167 rfl rfl)
                                                           (@Tropic.Op.subRow q8 q10 q6)))
                                                         have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q18 _ q24) _ q33
                                                         have q36 := Tropic.Lin.ofZero _ _ true q2 _ (@Tropic.Lin.rzPlus q8 q18 _ q24 _ (@Tropic.Lin.radd q8 q18 _ _ (@Tropic.spot_intro q8 q18 5 _ 2097167 rfl rfl) q10 _
                                                           (@Tropic.spot_intro q8 q18 6 q10 2097167 rfl rfl) _ _ q21 (@Tropic.Op.subRow q8 _ q10)))
                                                         have q38 := Tropic.spot_intro q8 q18 12 (Tropic.Step.one q8) 2097167 rfl rfl
                                                         have q41 := fun (q39 : Tropic.Good q8 false false (Tropic.Step.one q8)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q39)
                                                         have q42 := Tropic.Mag.ofUnit _ _ q17 _ (Tropic.Mag.ofOne _ _ _ q38)
                                                         have q44 := Tropic.Lin.ofZero _ _ true q12 _ (@Tropic.Lin.rzPlus q8 q18 _ (@Tropic.Lin.radd q8 q18 q11 _ (@Tropic.spot_intro q8 q18 7 q11 2097167 rfl rfl) q6 _
                                                           (Tropic.spot_intro q8 q18 1 q6 2097167 rfl rfl) q10 _ (Tropic.spot_intro q8 q18 6 q10 2097167 rfl rfl) (@Tropic.Op.subRow q8 q10 q6)) _ (@Tropic.Lin.radd q8 q18 _ _
                                                           (@Tropic.spot_intro q8 q18 8 _ 2097167 rfl rfl) q10 _ (Tropic.spot_intro q8 q18 6 q10 2097167 rfl rfl) q12 _ (Tropic.spot_intro q8 q18 9 q12 2097167 rfl rfl)
                                                           (@Tropic.Op.subRow q8 q12 q10)))
                                                         have q47 := @Iff.mp _ (Tropic.Good q8 true true q11) (Tropic.Op.leSub q8 q10 q6) (@And.left _ _ (@And.right _ _ (@Ejbits_trigger _)))
                                                         have q48 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q8 q18 7 q11 2097167 rfl rfl) q47
                                                         have q49 := Tropic.spot_intro q8 q18 8 (Tropic.Op.sub q8 q12 q10) 2097167 rfl rfl
                                                         have q50 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 q12 q10)) (Tropic.Op.leSub q8 q12 q10) (@And.left _ _ (@Qbits_cmp _))
                                                         have q51 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 7))) q48 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 8)))
                                                           (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q49 q50)
                                                         have q53 := fun (q43 : ¬Tropic.Cmp q8 q31 q12 q6) => have q45 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q18 1 q6 2097167 rfl rfl) q43 :);
                                                           have q46 := (Tropic.Lin.plus _ _ _ _ _ q44 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 1))) q45 :);
                                                           (Tropic.Lin.finish q8 q18 true q12 true (Tropic.Pack.spot (Nat.pow 2097167 9)) (Tropic.spot_intro q8 q18 9 q12 2097167 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2097167 7)) (Tropic.Pack.spot (Nat.pow 2097167 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 6))))
                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2097167 8)) (Tropic.Pack.spot (Nat.pow 2097167 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 9)))))
                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                              (Nat.pow 2097167 8))))) (Tropic.Lin.plus _ _ _ _ _ q46 _ q51) 0 (@Tropic.checked q8 q18 _ 2097167 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q8 _ q12) (@And.left _ _
                                                           (@logQ_large _))) :)
                                                         let q55 := Tropic.Step.zero q8
                                                         have q57 := fun (q54 : Tropic.Good q8 false false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q8 true true q12) (Tropic.Op.ltNot q8 q55 q12) (@And.left _ _ (@logQ_large _))
                                                           (Tropic.Step.of_zero q8 q12 true q54)
                                                         have q58 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q53) q57
                                                         have q68 := @Nat.le_of_ble_eq_true (Nat.succ 0) 510000000 rfl
                                                         have q69 := @Iff.mp _ (¬Tropic.Cmp q8 q17 q15 (Tropic.Step.one q8)) (@Iff.refl _) (chainLog_gap q68)
                                                         have q70 := Tropic.Mag.strong _ _ q17 _ _ _ q38 _ _ (Tropic.spot_intro q8 q18 13 q15 2097167 rfl rfl) q69 q41
                                                         have q73 := Tropic.Lin.ofZero _ _ false q15 _ (@Tropic.Lin.rzNeg q8 q18 _ (@Tropic.Lin.radd q8 q18 _ _ (@Tropic.spot_intro q8 q18 15 _ 2097167 rfl rfl) q15 _
                                                           (Tropic.spot_intro q8 q18 13 q15 2097167 rfl rfl) q12 _ (Tropic.spot_intro q8 q18 9 q12 2097167 rfl rfl) (@Tropic.Op.subRow q8 q12 q15)))
                                                         have q75 := Tropic.spot_intro q8 q18 15 (Tropic.Op.sub q8 q12 q15) 2097167 rfl rfl
                                                         have q76 := @Iff.mp _ (Tropic.Good q8 false false (Tropic.Op.sub q8 q12 q15)) (Tropic.Op.eqSub q8 q12 q15) (chainLog_def 510000000)
                                                         have q79 := fun (q72 : ¬Tropic.Cmp q8 q31 q15 q12) => have q74 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q8 q18 9 q12 2097167 rfl rfl) q72 :);
                                                           have q77 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 9))) q74 (Tropic.Pack.spot (Nat.pow 2097167 15))
                                                           (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q75 q76) :); (Tropic.Lin.finish q8 q18 false q15 true (Tropic.Pack.spot (Nat.pow 2097167 13)) (Tropic.spot_intro q8 q18 13 q15 2097167 rfl rfl)
                                                                                                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2097167 15)) (Tropic.Pack.spot
                                                                                                              (Nat.pow 2097167 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 9))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                              (Tropic.Pack.spot (Nat.pow 2097167 9))) (Tropic.Pack.spot (Nat.pow 2097167 15)))) (Tropic.Lin.plus _ _ _ _ _ q73 _ q77) 0
                                                                                                              (@Tropic.checked q8 q18 _ 2097167 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q69) :)
                                                         have q80 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q18 13 q15 2097167 rfl rfl) _ _ (Tropic.spot_intro q8 q18 9 q12 2097167 rfl rfl) (Classical.byContradiction q79)
                                                           (Tropic.Step.cmp_z _ _ _ _ q69) (Tropic.Mag.twoMark q8 q17)
                                                         have q81 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q80 2) _ (@Tropic.Mag.times q8 q18 q17 _ (@Tropic.Mag.weak q8 q18 q17 q31 q12 _
                                                           (Tropic.spot_intro q8 q18 9 q12 2097167 rfl rfl) q6 _ (Tropic.spot_intro q8 q18 1 q6 2097167 rfl rfl) (Classical.byContradiction q53) q57 (Tropic.Mag.twoMark q8 q17)) 2)
                                                         have q83 := Tropic.Lin.ofZero _ _ true q14 _ (@Tropic.Lin.rzNeg q8 q18 _ (@Tropic.Lin.radd q8 q18 _ _ (@Tropic.spot_intro q8 q18 10 _ 2097167 rfl rfl) q14 _
                                                           (Tropic.spot_intro q8 q18 11 q14 2097167 rfl rfl) q6 _ (Tropic.spot_intro q8 q18 1 q6 2097167 rfl rfl) (@Tropic.Op.subRow q8 q6 q14)))
                                                         have q85 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q6 q14) (@And.left _ _ (@Ejbits_trigger _)))
                                                         have q86 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q8 q18 10 _ 2097167 rfl rfl) q85
                                                         have q89 := Tropic.Step.prod_sign q8 q13 q10 q14 rfl false false (Tropic.Step.pow_even q8 q10 q13 1 rfl) (trop_hnatCast (Qbits 510000000))
                                                         have q98 := Tropic.checked q8 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2097167 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 12))))
                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2097167 12)) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                                           (Tropic.Pack.spot (Nat.pow 2097167 6)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 14)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                           (Tropic.Pack.spot (Nat.pow 2097167 14)) (Tropic.Pack.spot (Nat.pow 2097167 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 11))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                           (Nat.pow 2097167 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 12)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
                                                           (Nat.pow 2097167 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 13)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2097167 1)) (Tropic.Pack.swap
                                                           (Tropic.Pack.spot (Nat.pow 2097167 9)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2097167 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 2097167 1)))) 3) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2097167 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 4)))) 3)
                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2097167 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 11))))))))) 2097167 rfl rfl
                                                         have q102 := Tropic.spot_intro q8 q18 5 (Tropic.Op.sub q8 (q2 * 1048576) q10) 2097167 rfl rfl
                                                         have q103 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q8 _ q10) bit_trigger)
                                                         have q108 := fun (q106 : Tropic.Good q8 false false q3) => @Iff.mp (0 < q3) (¬Tropic.Good q8 true true q3) (Tropic.Op.ltNot q8 q55 q3) (@And.left _ _ idx_growth)
                                                           (Tropic.Step.of_zero q8 q3 true q106)
                                                         have q111 := fun (q109 : ¬Tropic.Good q8 true false q3) => @Iff.mp (0 < q3) (¬Tropic.Good q8 true true q3) (Tropic.Op.ltNot q8 q55 q3) (@And.left _ _ idx_growth)
                                                           (Tropic.Step.sign_cover _ _ q109)
                                                         have q112 := Tropic.Step.prod_sign q8 q2 q3 q4 rfl false false (trop_hnatCast bit) (Classical.byContradiction q111)
                                                         have q117 := fun (q35 : Tropic.Cmp q8 q31 q6 q2) => have q100 := (fun (q37 : Tropic.Cmp q8 q31 q2 q10) => have q59 := (Tropic.Step.cmp_link _ _ _ _ q37
                                                           (Tropic.Step.cmp_link _ _ _ _ q35 q58) :); have q60 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q8 q18 6 q10 2097167 rfl rfl) _ _
                                                           (Tropic.spot_intro q8 q18 14 q13 2097167 rfl rfl) _ rfl q59 :); have q61 := (Tropic.Mag.ofUnit _ _ q17 _ (Tropic.Mag.negUnit _ _ _ q60) :); have q62 := (Tropic.Mag.plus _ _ _ _
                                                           (Tropic.Mag.times _ _ _ _ q42 2) _ q61 :); have q65 := (fun (q63 : Tropic.Good q8 false false q13) => Tropic.Step.cmp_link _ _ _ _ q37 (Tropic.Step.cmp_link _ _ _ _ q35 q58)
                                                           (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q8 q10 q13 1 rfl) q63) :); have q66 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q18 14 q13 2097167 rfl rfl) _ _
                                                           (Tropic.spot_intro q8 q18 6 q10 2097167 rfl rfl) _ _ (Tropic.spot_intro q8 q18 11 q14 2097167 rfl rfl) rfl (Tropic.Step.prod_nz q8 q13 q10 q14 rfl q65 q59) :);
                                                           have q67 := (Tropic.Mag.ofUnit _ _ q17 _ (Tropic.Mag.negUnit _ _ _ q66) :); have q71 := (Tropic.Mag.plus _ _ _ _ q62 _ (Tropic.Mag.plus _ _ _ _ q67 _ q70) :); have q91 := (fun
                                                           (q88 : Tropic.Good q8 true true q14) => Tropic.Step.prod_nz q8 q13 q10 q14 rfl q65 q59 (Tropic.Step.sign_zero _ _ q89 q88) :); have q93 := (fun (q82 : ¬Tropic.Cmp q8 q31 q14 q6) =>
                                                           have q84 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q18 1 q6 2097167 rfl rfl) q82 :); have q87 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 2097167 1))) q84 (Tropic.Pack.spot (Nat.pow 2097167 10)) q86 :); (Tropic.Lin.finish q8 q18 true q14 true (Tropic.Pack.spot (Nat.pow 2097167 11))
                                                           (Tropic.spot_intro q8 q18 11 q14 2097167 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2097167 10)) (Tropic.Pack.spot
                                                           (Nat.pow 2097167 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 1))) (Tropic.Pack.spot
                                                           (Nat.pow 2097167 10)))) (Tropic.Lin.plus _ _ _ _ _ q83 _ q87) 0 (@Tropic.checked q8 q18 _ 2097167 rfl rfl) q91 :) :); have q94 := (Tropic.Mag.weak _ _ _ _ _ _
                                                           (Tropic.spot_intro q8 q18 11 q14 2097167 rfl rfl) _ _ (Tropic.spot_intro q8 q18 1 q6 2097167 rfl rfl) (Classical.byContradiction q93)
                                                           (Tropic.Step.prod_nz q8 q13 q10 q14 rfl q65 q59) (Tropic.Mag.twoMark q8 q17) :); have q95 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q8 q18 q17 _
                                                           (@Tropic.Mag.weak q8 q18 q17 q31 q2 _ (Tropic.spot_intro q8 q18 4 q2 2097167 rfl rfl) q10 _ (Tropic.spot_intro q8 q18 6 q10 2097167 rfl rfl) q37
                                                           (Tropic.Step.cmp_link _ _ _ _ q35 q58) (Tropic.Mag.twoMark q8 q17)) 3) _ q94 :); have q96 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q8 q18 q17 _
                                                           (@Tropic.Mag.weak q8 q18 q17 q31 q6 _ (Tropic.spot_intro q8 q18 1 q6 2097167 rfl rfl) q2 _ (Tropic.spot_intro q8 q18 4 q2 2097167 rfl rfl) q35 q58
                                                           (Tropic.Mag.twoMark q8 q17)) 3) _ q95 :); have q97 := (Tropic.Mag.plus _ _ _ _ q71 _ (Tropic.Mag.plus _ _ _ _ q81 _ q96) :); have q99 := (Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _
                                                           (Tropic.spot_intro q8 q18 13 q15 2097167 rfl rfl) q69 q41 _ q97 q98 :); (Tropic.Mag.finish _ _ q99 :) :); have q101 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                           (Tropic.spot_intro q8 q18 6 q10 2097167 rfl rfl) q100 :); have q104 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 6))) q101 (Tropic.Pack.swap
                                                           (Tropic.Pack.spot (Nat.pow 2097167 5))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q102 q103) :); have q115 := (fun (q105 : Tropic.Good q8 true true q2) =>
                                                           have q113 := (Tropic.Step.prod_sign q8 q2 q3 q4 rfl true false q105 (Classical.byContradiction q111) :); (Tropic.Step.prod_nz q8 q2 q3 q4 rfl
                                                           (Tropic.Step.cmp_link _ _ _ _ q35 q58) q108 (Tropic.Step.sign_zero _ _ q112 q113) :) :);
                                                           (Tropic.Lin.finish q8 q18 true q2 true (Tropic.Pack.spot (Nat.pow 2097167 4)) (Tropic.spot_intro q8 q18 4 q2 2097167 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                              (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2097167 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2097167 4)) 1048576))) (Tropic.Pack.plus
                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2097167 5)) (Tropic.Pack.spot (Nat.pow 2097167 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 3))))) (Tropic.Pack.plus
                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 5))))) (Tropic.Lin.plus _ _ _ _ _ q36 _ q104) 1048575
                                                              (@Tropic.checked q8 q18 _ 2097167 rfl rfl) q115 :)
                                                         have q118 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q18 4 q2 2097167 rfl rfl) q117
                                                         have q119 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 4))) q118 1048576
                                                         have q120 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q34) _ q119
                                                         have q121 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q8 _ q10) bit_trigger)
                                                         have q127 := fun (q124 : Tropic.Good q8 true true q6) => have q125 := (Tropic.Step.sign_zero q8 q6 (trop_hnatCast (Ejbits 2)) q124 :);
                                                           (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q53) q57 q125 :)
                                                         have q129 := fun (q32 : ¬Tropic.Cmp q8 q31 q6 q11) => have q122 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q8 q18 7 q11 2097167 rfl rfl) q32 :);
                                                           have q123 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 2097167 5)) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q102 q121) (Tropic.Pack.spot (Nat.pow 2097167 7)) q122 :);
                                                           (Tropic.Lin.finish q8 q18 true q6 true (Tropic.Pack.spot (Nat.pow 2097167 1)) (Tropic.spot_intro q8 q18 1 q6 2097167 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                              (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2097167 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                              (Nat.pow 2097167 4)) 1048576)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2097167 5)) (Tropic.Pack.spot
                                                              (Nat.pow 2097167 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 3))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2097167 7))
                                                              (Tropic.Pack.spot (Nat.pow 2097167 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 6))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                              (Nat.pow 2097167 4))) 1048576)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2097167 5)) (Tropic.Pack.spot (Nat.pow 2097167 7)))) (Tropic.Lin.plus _ _ _ _ _ q120 _ q123) 0
                                                              (@Tropic.checked q8 q18 _ 2097167 rfl rfl) q127 :)
                                                         have q130 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q129) q58
                                                         have q132 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q18 _ _ (Tropic.Mag.ofOne _ _ _ q38)) _ (@Tropic.Mag.marked q8 q18 _ q17 _ (@Tropic.spot_intro q8 q18 19 _ 2097167 rfl rfl)
                                                           (@Tropic.Mag.rightMark q8 _ q3 q17 (@Tropic.Mag.rootMark q8 _)))
                                                         have q133 := Tropic.spot_intro q8 q18 19 (Tropic.Step.cost q8 q17) 2097167 rfl rfl
                                                         have q136 := Tropic.spot_intro q8 q18 16 (Tropic.Op.sub q8 q16 q17) 2097167 rfl rfl
                                                         have q137 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q16 q17) (@chainLog_def _))
                                                         have q141 := fun (q134 : ¬Tropic.Promo q8 true q16 q17) => have q135 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q18 17 q17 2097167 rfl rfl) q134 :);
                                                           have q138 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 17))) q135 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 16)))
                                                           (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q136 q137) :); have q139 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q18 _ q16 _ (@Tropic.Lin.radd q8 q18 _ _
                                                           (@Tropic.spot_intro q8 q18 16 _ 2097167 rfl rfl) q17 _ (Tropic.spot_intro q8 q18 17 q17 2097167 rfl rfl) q16 _ (Tropic.spot_intro q8 q18 18 q16 2097167 rfl rfl)
                                                           (@Tropic.Op.subRow q8 q16 q17))) _ q138 :); (Tropic.Lin.finish q8 q18 true q16 true (Tropic.Pack.spot (Nat.pow 2097167 18)) (Tropic.spot_intro q8 q18 18 q16 2097167 rfl rfl)
                                                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2097167 16)) (Tropic.Pack.spot (Nat.pow 2097167 17)))
                                                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 18)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                          (Nat.pow 2097167 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 16))))) q139 0 (@Tropic.checked q8 q18 _ 2097167 rfl rfl)
                                                                                                          (@Iff.mp _ _ (@Tropic.Op.ltNot q8 q55 q16) (@And.left _ _ (@logQ_large _))) :)
                                                         have q142 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q141)
                                                         have q145 := fun (q143 : Tropic.Good q8 false false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q8 true true q16) (Tropic.Op.ltNot q8 q55 q16) (@And.left _ _ (@logQ_large _))
                                                           (Tropic.Step.of_zero q8 q16 true q143)
                                                         let q146 := Tropic.Mag.join q8 q3 q17
                                                         have q147 := Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q8 q18 17 q17 2097167 rfl rfl) _ _ q133 (Tropic.Step.cost_lb q8 q17) (Tropic.Step.cmp_link _ q31 _ _ q142 q145)
                                                           (Tropic.Mag.twoMark q8 q146)
                                                         have q148 := Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q8 q18 18 q16 2097167 rfl rfl) _ _ (Tropic.spot_intro q8 q18 17 q17 2097167 rfl rfl) q142 q145
                                                           (Tropic.Mag.twoMark q8 q146)
                                                         have q149 := Tropic.Mag.plus _ _ _ _ q132 _ (Tropic.Mag.plus _ _ _ _ q147 _ q148)
                                                         have q150 := Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ (Tropic.spot_intro q8 q18 18 q16 2097167 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                           (@And.right _ _ idx_growth))) q41 _ q149 (@Tropic.checked q8 q18 _ 2097167 rfl rfl)
                                                         have q151 := Tropic.Mag.ofUnit _ _ q146 _ (Tropic.Mag.ofOne _ _ _ q38)
                                                         have q155 := Tropic.spot_intro q8 q18 22 (Tropic.Step.cost q8 q3) 2097167 rfl rfl
                                                         have q156 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q8 q146)
                                                         have q157 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q155 q156) 6
                                                         have q165 := Tropic.checked q8 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2097167 3)) 1)
                                                           (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2097167 4)) 1048576))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2097167 5)) (Tropic.Pack.spot
                                                           (Nat.pow 2097167 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 6))) (Tropic.Pack.swap
                                                           (Tropic.Pack.spot (Nat.pow 2097167 5))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 4))) 1048576))) 2097167 rfl rfl
                                                         have q188 := Tropic.checked q8 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2097167 10)) (Tropic.Pack.spot
                                                           (Nat.pow 2097167 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 1))) (Tropic.Pack.spot
                                                           (Nat.pow 2097167 10)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 11))) 1))) 2097167 rfl rfl
                                                         have q202 := fun (q200 : Tropic.Good q8 true false q11) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q129) q58 (Tropic.Step.sign_zero _ _ q200 q47)
                                                         have q217 := fun (q1 : ¬q5 ≤ q6) => have q196 := (fun (q194 : ¬Tropic.Good q8 true false (Tropic.Op.sub q8 q5 q6)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q8 q5 q6)
                                                           (@Tropic.Step.sign_cover q8 _ q194)) :); have q197 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q19 (Classical.byContradiction q196) :); have q198 := (Tropic.Lin.plus _ _ _ _
                                                           (Tropic.Pack.spot (Nat.pow 2097167 0)) q197 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 5))) (@Tropic.Lin.ofGood q8 q18 _ q11 _ _ _ q102 q103) :); have q204 := (fun
                                                           (q192 : ¬Tropic.Cmp q8 q31 q11 q5) => have q193 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q18 2 q5 2097167 rfl rfl) q192 :);
                                                           have q199 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 2))) q193 _ q198 :); (Tropic.Lin.finish q8 q18 true q11 false (Tropic.Pack.spot
                                                           (Nat.pow 2097167 7)) (Tropic.spot_intro q8 q18 7 q11 2097167 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2097167 0)) (Tropic.Pack.spot (Nat.pow 2097167 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 2))))) (Tropic.Pack.plus
                                                           (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2097167 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2097167 4)) 1048576)))) (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2097167 5)) (Tropic.Pack.spot (Nat.pow 2097167 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 3))))
                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2097167 7)) (Tropic.Pack.spot (Nat.pow 2097167 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 6))))))
                                                           (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2097167 4)) 1048576)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 2))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                           (Nat.pow 2097167 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 5)))))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q199) 0 (@Tropic.checked q8 q18 _ 2097167 rfl rfl) q202 :) :);
                                                           have q205 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q18 7 q11 2097167 rfl rfl) _ _ (Tropic.spot_intro q8 q18 2 q5 2097167 rfl rfl) (Classical.byContradiction q204) q130
                                                           (Tropic.Mag.twoMark q8 q146) :); have q211 := (fun (q131 : ¬Tropic.Good q8 false false q4) => have q152 := (Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q8 q18 q146 _
                                                           (@Tropic.Mag.ofMul q8 q18 q2 _ (Tropic.spot_intro q8 q18 4 q2 2097167 rfl rfl) q3 _ (@Tropic.spot_intro q8 q18 20 q3 2097167 rfl rfl) q4 _
                                                           (@Tropic.spot_intro q8 q18 21 q4 2097167 rfl rfl) rfl q131)) 6 :); have q153 := (Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q8 q18 q146 _ (@Tropic.Mag.ofPow q8 q18 q4 _
                                                           (@Tropic.spot_intro q8 q18 21 q4 2097167 rfl rfl) q5 _ (Tropic.spot_intro q8 q18 2 q5 2097167 rfl rfl) 2 rfl q131)) 3 :); have q154 := (Tropic.Mag.plus _ _ _ _ q151 _
                                                           (Tropic.Mag.plus _ _ _ _ q152 _ q153) :); have q162 := (fun (q159 : Tropic.Good q8 true true q2) => have q160 := (Tropic.Step.sign_zero q8 q2 (trop_hnatCast bit) q159 :); (q131
                                                           (Tropic.Step.prod_left q8 q2 q3 q4 rfl q160) :) :); have q167 := (fun (q158 : ¬Tropic.Cmp q8 q31 q2 q10) => have q163 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                           (Tropic.spot_intro q8 q18 6 q10 2097167 rfl rfl) q158 :); have q164 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 6))) q163 (Tropic.Pack.swap
                                                           (Tropic.Pack.spot (Nat.pow 2097167 5))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q102 q103) :); (Tropic.Lin.finish q8 q18 true q2 true (Tropic.Pack.spot (Nat.pow 2097167 4))
                                                           (Tropic.spot_intro q8 q18 4 q2 2097167 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2097167 3)) 1) (Tropic.Pack.swap
                                                           (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2097167 4)) 1048576))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2097167 5)) (Tropic.Pack.spot
                                                           (Nat.pow 2097167 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 6))) (Tropic.Pack.swap
                                                           (Tropic.Pack.spot (Nat.pow 2097167 5))))) (Tropic.Lin.plus _ _ _ _ _ q36 _ q164) 1048575 q165 q162 :) :); have q170 := (fun (q168 : Tropic.Good q8 false false q2) => q131
                                                           (Tropic.Step.prod_left q8 q2 q3 q4 rfl q168) :); have q171 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q167) q170 :); have q172 := (Tropic.Mag.ofPow _ _ _ _
                                                           (Tropic.spot_intro q8 q18 6 q10 2097167 rfl rfl) _ _ (Tropic.spot_intro q8 q18 14 q13 2097167 rfl rfl) _ rfl q171 :); have q173 := (Tropic.Mag.ofUnit _ _ q146 _
                                                           (Tropic.Mag.negUnit _ _ _ q172) :); have q174 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q8 q18 q146 _ (@Tropic.Mag.weak q8 q18 q146 q31 q3 _
                                                           (@Tropic.spot_intro q8 q18 20 q3 2097167 rfl rfl) _ _ q155 (@Tropic.Step.cost_lb q8 q3) q108 (Tropic.Mag.twoMark q8 q146)) 6) _ (Tropic.Mag.times _ _ _ _ q173 2) :);
                                                           have q175 := (Tropic.Mag.plus _ _ _ _ q154 _ (Tropic.Mag.plus _ _ _ _ q157 _ q174) :); have q178 := (fun (q176 : Tropic.Good q8 false false q13) => Tropic.Step.cmp_link _ _ _ _
                                                           (Classical.byContradiction q167) q170 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q8 q10 q13 1 rfl) q176) :); have q179 := (Tropic.Mag.ofMul _ _ _ _
                                                           (Tropic.spot_intro q8 q18 14 q13 2097167 rfl rfl) _ _ (Tropic.spot_intro q8 q18 6 q10 2097167 rfl rfl) _ _ (Tropic.spot_intro q8 q18 11 q14 2097167 rfl rfl) rfl
                                                           (Tropic.Step.prod_nz q8 q13 q10 q14 rfl q178 q171) :); have q180 := (Tropic.Mag.ofUnit _ _ q146 _ (Tropic.Mag.negUnit _ _ _ q179) :); have q181 := (Tropic.Mag.plus _ _ _ _
                                                           (Tropic.Mag.times _ _ _ _ q180 2) _ (@Tropic.Mag.plus q8 q18 q146 _ (@Tropic.Mag.weak q8 q18 q146 q31 q15 _ (Tropic.spot_intro q8 q18 13 q15 2097167 rfl rfl) q12 _
                                                           (Tropic.spot_intro q8 q18 9 q12 2097167 rfl rfl) (Classical.byContradiction q79) (Tropic.Step.cmp_z _ _ _ _ q69) (Tropic.Mag.twoMark q8 q146)) _
                                                           (@Tropic.Mag.weak q8 q18 q146 q31 q12 _ (Tropic.spot_intro q8 q18 9 q12 2097167 rfl rfl) q6 _ (Tropic.spot_intro q8 q18 1 q6 2097167 rfl rfl) (Classical.byContradiction q53) q57
                                                           (Tropic.Mag.twoMark q8 q146))) :); have q185 := (fun (q183 : Tropic.Good q8 true true q14) => Tropic.Step.prod_nz q8 q13 q10 q14 rfl q178 q171
                                                           (Tropic.Step.sign_zero _ _ q89 q183) :); have q190 := (fun (q182 : ¬Tropic.Cmp q8 q31 q14 q6) => have q186 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                           (Tropic.spot_intro q8 q18 1 q6 2097167 rfl rfl) q182 :); have q187 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 1))) q186 (Tropic.Pack.spot
                                                           (Nat.pow 2097167 10)) q86 :); (Tropic.Lin.finish q8 q18 true q14 true (Tropic.Pack.spot (Nat.pow 2097167 11)) (Tropic.spot_intro q8 q18 11 q14 2097167 rfl rfl) (Tropic.Pack.plus
                                                           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2097167 10)) (Tropic.Pack.spot (Nat.pow 2097167 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 2097167 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 1))) (Tropic.Pack.spot (Nat.pow 2097167 10))))
                                                           (Tropic.Lin.plus _ _ _ _ _ q83 _ q187) 0 q188 q185 :) :); have q191 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q18 11 q14 2097167 rfl rfl) _ _
                                                           (Tropic.spot_intro q8 q18 1 q6 2097167 rfl rfl) (Classical.byContradiction q190) (Tropic.Step.prod_nz q8 q13 q10 q14 rfl q178 q171) (Tropic.Mag.twoMark q8 q146) :);
                                                           have q206 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q191 2) _ (Tropic.Mag.times _ _ _ _ q205 3) :); have q207 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q18 q146 _
                                                           (@Tropic.Mag.times q8 q18 q146 _ (@Tropic.Mag.weak q8 q18 q146 q31 q6 _ (Tropic.spot_intro q8 q18 1 q6 2097167 rfl rfl) q11 _ (Tropic.spot_intro q8 q18 7 q11 2097167 rfl rfl)
                                                           (Classical.byContradiction q129) q58 (Tropic.Mag.twoMark q8 q146)) 3) _ (@Tropic.Mag.times q8 q18 q146 _ (@Tropic.Mag.weak q8 q18 q146 q31 q2 _
                                                           (Tropic.spot_intro q8 q18 4 q2 2097167 rfl rfl) q10 _ (Tropic.spot_intro q8 q18 6 q10 2097167 rfl rfl) (Classical.byContradiction q167) q170
                                                           (Tropic.Mag.twoMark q8 q146)) 6)) _ q206 :); have q208 := (Tropic.Mag.plus _ _ _ _ q175 _ (Tropic.Mag.plus _ _ _ _ q181 _ q207) :);
                                                           have q209 := (Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ (Tropic.spot_intro q8 q18 13 q15 2097167 rfl rfl) q69 q41 _ q208 (@Tropic.checked q8 q18 _ 2097167 rfl rfl) :);
                                                           (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q150 q209) :) :); have q212 := (@Iff.mpr (Tropic.Good q8 false false q5) (Tropic.Good q8 false false q4)
                                                           (Tropic.Step.pow_zero_link q8 q4 q5 1 rfl) (Classical.byContradiction q211) :); have q213 := (fun (q30 : Tropic.Cmp q8 q31 q11 q5) => Tropic.Step.cmp_link _ _ _ _ q30 q130 q212 :);
                                                           have q214 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q18 2 q5 2097167 rfl rfl) q213 :); have q215 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                           (Tropic.Pack.spot (Nat.pow 2097167 2))) q214 _ q198 :); (Tropic.Lin.finish q8 q18 true q11 false (Tropic.Pack.spot (Nat.pow 2097167 7)) (@Tropic.spot_intro _ _ 7 _ 2097167 rfl rfl)
                                                                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2097167 0)) (Tropic.Pack.spot (Nat.pow 2097167 1))) (Tropic.Pack.swap
                                                                                                                      (Tropic.Pack.spot (Nat.pow 2097167 2))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2097167 3)) 1)
                                                                                                                      (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2097167 4)) 1048576)))) (Tropic.Pack.plus
                                                                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2097167 5)) (Tropic.Pack.spot (Nat.pow 2097167 6)))
                                                                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                      (Nat.pow 2097167 7)) (Tropic.Pack.spot (Nat.pow 2097167 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2097167 6))))))
                                                                                                                      (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2097167 4)) 1048576)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                      (Nat.pow 2097167 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2097167 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                      (Nat.pow 2097167 5)))))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q215) 0 (@Tropic.checked q8 q18 _ 2097167 rfl rfl) q202 :)
                                                         exact Classical.byContradiction q217)
  unfold EjN
  (suffices q0 : ∀ (capture capture_1 capture_2 : ℕ), HMul.hMul (α := ℝ) (Nat.cast capture) (Nat.cast capture_1) ^ OfNat.ofNat (nat_lit 2) ≤ Nat.cast capture_2 → HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) ((capture * capture_1) ^ OfNat.ofNat
     (nat_lit 2)) ≤ HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) capture_2 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q8 := Ejbits 2
      let q9 : (Hy ℝ) := hnatCast bit * hnatCast idx
      have q10 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 2 q9
      have q11 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast bit) (hnatCast idx)
      have q26 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q27 := (bit * idx) ^ 2
      have q29 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow 2 (bit * idx)
      have q48 := fun (q1 : ShelfModel.Stage) => have q46 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 bit q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ bit _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast bit) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast bit) _ (fun i => Nat.cast (q2 i))
        (@Transfer.Prog.models_empty q1) q13 :); have q44 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 idx q4) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ idx _ q4 (@Transfer.Prog.models_empty q1) q5 :);
        have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast idx) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast idx) _ (fun i => Nat.cast (q4 i)) q14 q16 :);
        have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q9 _ (fun i => Nat.cast (q2 i) * Nat.cast (q4 i)) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q11 _ q17) :);
        have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (q9 ^ 2 :) _ ((fun i => (Nat.cast (q2 i) * Nat.cast (q4 i)) ^ 2 : (ShelfModel.Sample → ℝ)) :) (@Transfer.Prog.models_empty q1)
        (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q18) :); have q42 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 q8 q6) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q8 _ q6 (@Transfer.Prog.models_empty q1) q7 :);
        have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q8) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast q8) _ (fun i => Nat.cast (q6 i)) q19 q21 :);
        have q23 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q22 :); have q41 := (fun (q24 : Reidx q1) (q25 : (∀ (i : ShelfModel.Sample), HMul.hMul (α := ℝ) (Nat.cast (q2 (q24.run i))) (Nat.cast (q4
        (q24.run i))) ^ OfNat.ofNat (nat_lit 2) ≤ Nat.cast (q6 (q24.run i)) :)) => have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q24.stage)
        (@Transfer.tr_std q24.stage ℕ (Nat.cast 2)) :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat bit idx) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q24.stage) (@Rep.reidx q1 _ _ _ q2 q3 q24)) (@Rep.reidx q1 _ _ _ q4 q5 q24)) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (bit * idx) _ (fun i => q2
        (q24.run i) * q4 (q24.run i)) (@Transfer.Prog.models_empty q24.stage) q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q27 _ (fun i => (q2 (q24.run i) * q4 (q24.run i)) ^ 2 :) q28
        (Transfer.Prog.rep_read _ _ _ _ _ q29 _ q31) :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q27) _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
        ((2 ^ q27 : (Obj.El (fixed ℕ))) :) _ ((fun i => Nat.cast 2 ^ (q2 (q24.run i) * q4 (q24.run i)) ^ 2 : (ShelfModel.Sample → ℕ)) :) (@Transfer.Prog.models_empty q24.stage) q33 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q8) _ (@Transfer.Prog.models_push _ _ _ _ _ q8 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q24.stage) (@Transfer.tr_std q24.stage ℕ (Nat.cast 2)))
        (@Rep.reidx q1 _ _ q8 q6 q7 q24)) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((2 ^ q8 : (Obj.El (fixed ℕ))) :) _ ((fun i => Nat.cast 2 ^ q6 (q24.run i) : (ShelfModel.Sample → ℕ)) :) q34 q35 :);
        have q37 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q36 :); have q39 := (fun (q38 : ShelfModel.Sample) => q0 _ _ _ (q25 q38) :); (Transfer.doneBase q24.stage _ (Transfer.finish _ _ q37 q39) :) :);
        (Transfer.dischargeProof _ _ _ h _ q23 q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q44 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q46 :)
      exact Transfer.doneClose _ _ q48); clear h; intro capture capture capture h)
  exact pow_le_pow_right₀ (by decide) (by exact_mod_cast h)

private theorem spare : (n : ℝˢ) ^ 11 ≤ logHorizonCore := by
  have np := n_trigger.1
  have h : 11 * hlog (n : ℝˢ) ≤ 57 / 100000 * hlog (Q 510000000) := by
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 9)
     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 55)
     have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 99998)
     let q5 : (Obj.El (fixed ℝ)) := 57 / 100000
     let q6 := hlog (Q 510000000)
     let q7 := q5 * q6
     have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q9 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
     have q10 := Tropic.Op.scaleMul _ _ _ _ _ _ (Tropic.Op.divRow q9 57 100000) (Tropic.Op.castRow q9 57)
     have q11 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q9 100000)
     have q12 := Tropic.Op.scaleMul q9 q5 q6 q7 100000 57 rfl (Tropic.Op.chain _ _ _ _ _ _ _ q10 q11)
     have q13 := @Cash.Proof.epsL (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q9) q6 (nat_lit 1) (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q9)))
     have q14 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨57, 0, 99999⟩) (⟨1, 0, 0⟩) (⟨57, 0, 99999⟩) q13 (@Eq.refl Bool true)
     have q15 := Tropic.X.NF.scale q9 q6 q7 (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q9) q6 (nat_lit 1) (@Cash.Proof.eps (Obj.El (fixed ℝ))
       (Tropic.X.NF.setup q9)))) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q9) (⟨57, 0, 99999⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q9) q6 (nat_lit 1) (@Cash.Proof.eps (Obj.El (fixed ℝ))
       (Tropic.X.NF.setup q9)))) 99999 57 56 99999 (@Eq.refl Bool true) q12 (Tropic.X.NF.atom q9 q6) q14
     have q16 := Tropic.Op.scaleMul q9 11 (hlog (hnatCast n)) (11 * hlog (hnatCast n)) 1 11 rfl (Tropic.Op.castRow q9 11)
     have q17 := @Cash.Proof.epsL (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q9) (hlog (hnatCast n)) (nat_lit 1) (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q9)))
     have q18 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨11, 0, 0⟩) (⟨1, 0, 0⟩) (⟨11, 0, 0⟩) q17 rfl
     have q19 := Tropic.X.NF.scale q9 (hlog (hnatCast n)) (11 * hlog (hnatCast n)) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q9) (hlog (hnatCast n))
       (nat_lit 1) (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q9)))) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q9) (⟨11, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q9) (hlog (hnatCast n))
       (nat_lit 1) (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q9)))) 0 11 10 0 rfl q16 (Tropic.X.NF.atom q9 (hlog (hnatCast n))) q18
     have q20 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q9) q6 (nat_lit 1) (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q9))) (⟨0, 57, 99999⟩)
       (⟨57, 0, 99999⟩) rfl
     have q21 := @Cash.Proof.azl (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q9) (⟨11, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q9) (hlog (hnatCast n)) (nat_lit 1)
       (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q9))))
     have q22 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q20 q21
     have q23 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 (11 * hlog (hnatCast n)) q7) q19 q15 q22
     have q28 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨3276800000, 0, 1833400⟩) (⟨11, 0, 0⟩) (⟨36044800000, 0, 1833400⟩) q17 rfl
     have q29 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨3276800000, 0, 1833400⟩) (⟨0, 57, 99999⟩) (⟨0, 1867776, 1833400⟩) q13 rfl
     have q30 := @Cash.Proof.aj (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q9) (⟨0, 1867776, 1833400⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q9) q6 (nat_lit 1)
       (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q9)))) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q9) (⟨36044800000, 0, 1833400⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q9) (hlog (hnatCast n))
       (nat_lit 1) (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q9))))
     have q31 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q29 q28 q30
     have q32 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1048574)
     have q33 := Tropic.Op.subRow q9 (hlog (hnatCast n) * 1048576) q6
     have q34 := Tropic.Op.flipMul q9 (hlog (hnatCast n)) 1048576 (hlog (hnatCast n) * 1048576) rfl
     have q35 := Tropic.Op.scaleMul _ _ _ _ _ _ q34 (Tropic.Op.castRow q9 1048576)
     have q36 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1048576, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1048576, 0, 0⟩) q17 rfl
     have q37 := Tropic.X.NF.scale q9 (hlog (hnatCast n)) (hlog (hnatCast n) * 1048576) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q9) (hlog (hnatCast n))
       (nat_lit 1) (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q9)))) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q9) (⟨1048576, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q9) (hlog (hnatCast n))
       (nat_lit 1) (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q9)))) 0 1048576 1048575 0 rfl q35 (Tropic.X.NF.atom q9 (hlog (hnatCast n))) q36
     have q38 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q9) q6 (nat_lit 1) (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q9))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q39 := @Cash.Proof.azl (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q9) (⟨1048576, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q9) (hlog (hnatCast n))
       (nat_lit 1) (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q9))))
     have q40 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q38 q39
     have q41 := Tropic.X.NF.sub _ _ _ _ _ _ _ q33 q37 (Tropic.X.NF.atom q9 q6) q40
     have q42 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q9 _ q6) hlog_n_trigger)
     have q43 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨0, 34375, 1833400⟩) (⟨1048576, 0, 0⟩) (⟨0, 36044800000, 1833400⟩) q17 rfl
     have q44 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨0, 34375, 1833400⟩) (⟨0, 1, 0⟩) (⟨34375, 0, 1833400⟩) q13 rfl
     have q45 := @Cash.Proof.aj (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q9) (⟨34375, 0, 1833400⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q9) q6 (nat_lit 1)
       (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q9)))) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q9) (⟨0, 36044800000, 1833400⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q9) (hlog (hnatCast n))
       (nat_lit 1) (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q9))))
     have q46 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q44 q43 q45
     have q47 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q6 _ _ _ q41 q42) q46
     have q48 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q9) (hlog (hnatCast n)) (nat_lit 1) (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q9)))
       (⟨36044800000, 0, 1833400⟩) (⟨0, 36044800000, 1833400⟩) rfl
     have q49 := @Cash.Proof.aLeaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q9) q6 (nat_lit 1) (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q9))) (⟨0, 1867776, 1833400⟩)
       (⟨34375, 0, 1833400⟩) (⟨0, 1, 0⟩) rfl
     have q50 := @Cash.Proof.azr (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q9) q6 (nat_lit 1) (@Cash.Proof.eps
       (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q9))))
     have q51 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q49 q48 q50
     have q55 := fun (q1 : ¬11 * hlog (hnatCast n) ≤ q7) => have q26 := (fun (q24 : ¬Tropic.Good q9 true false (Tropic.Op.sub q9 (11 * hlog (hnatCast n)) q7)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q9 _ q7)
       (@Tropic.Step.sign_cover q9 _ q24)) :); have q27 := (Tropic.X.D.good _ _ q6 _ _ _ q23 (Classical.byContradiction q26) :); have q52 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q27 q31) q47 q51 :);
       have q53 := (Tropic.X.D.doneNeg _ _ _ _ _ q52 (Tropic.X.NF.atom q9 q6) q38 :); (@Iff.mp (0 < q6) (¬Tropic.Good q9 true true q6) (Tropic.Op.ltNot q9 (Tropic.Step.zero q9) q6) (@And.left _ _ (@logQ_large _)) q53 :)
     exact Classical.byContradiction q55)
  unfold logHorizonCore
  (suffices q0 : ∀ (capture : ℕ), (@LT.lt ℝ _ 0 (Nat.cast capture)) → ∀ (capture_1 : ℝ), Nat.cast (nat_lit 11) * Real.log (Nat.cast capture) ≤ Nat.cast (nat_lit 57) / Nat.cast
     (nat_lit 100000) * Real.log capture_1 → Nat.cast capture ^ OfNat.ofNat (nat_lit 11) ≤ Real.exp (Nat.cast (nat_lit 57) / Nat.cast (nat_lit 100000) * Real.log capture_1) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed ℝ
      let q8 : (Hy ℝ) := hnatCast n
      let q15 := Q 510000000
      have q16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 9)
      have q25 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 55)
      have q26 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 99998)
      let q27 : (Obj.El q4) := 57 / 100000
      let q28 := hlog q15
      have q29 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv 57 100000
      have q40 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 11 q8
      let q45 : (Obj.El q4) := 57 / 100000
      let q46 := q45 * q28
      have q47 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv 57 100000
      have q65 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q63 := (fun (q2 : ShelfModel.Sample → ℕ)
        (q3 : Rep q1 n q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q6 :);
        have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q8 _ (fun i => Nat.cast (q2 i)) q5 q7 :); have q10 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q9 :); have q62 := (fun (q11 : Reidx q1)
        (q12 : ∀ (i : ShelfModel.Sample), @LT.lt ℝ _ 0 (Nat.cast (q2 (q11.run i)))) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 11 _ (fun i => Nat.cast 11) (@Transfer.Prog.models_empty q11.stage)
        (@Transfer.tr_std q11.stage ℝ (Nat.cast 11)) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q3 q11) :);
        have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q8 _ (fun i => Nat.cast (q2 (q11.run i)))
        (@Transfer.Prog.models_empty q11.stage) q19 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q8) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hlog q8) _ (fun i => Real.log (Nat.cast (q2
        (q11.run i)))) q17 q21 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul 11 (hlog q8)) _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (11 * hlog q8) _ (fun i =>
        Nat.cast 11 * Real.log (Nat.cast (q2 (q11.run i)))) (@Transfer.Prog.models_empty q11.stage) q23 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ q29 _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q11.stage) (@Transfer.tr_std _ ℝ _)) (@Transfer.tr_std _ ℝ _)) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q27 _ (fun i => Nat.cast 57 / Nat.cast 100000)
        (@Transfer.Prog.models_empty q11.stage) q30 :); have q60 := (fun (q13 : ShelfModel.Sample → ℝ) (q14 : Rep q11.stage q15 q13) => have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q15 _ q13
        (@Transfer.Prog.models_empty q11.stage) q14 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q15) _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q28 _ (fun i => Real.log (q13 i)) q31 q33 :);
        have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q27 q28) _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (q27 * q28) _ (fun i => Nat.cast 57 / Nat.cast 100000 * Real.log
        (q13 i)) q24 q35 :); have q37 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q36 :); have q59 := (fun (q38 : Reidx q11.stage) (q39 : ∀ (i : ShelfModel.Sample), Nat.cast 11 * Real.log (Nat.cast (q2 (q11.run
        (q38.run i)))) ≤ Nat.cast 57 / Nat.cast 100000 * Real.log (q13 (q38.run i))) => have q41 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q8 _ (fun i => Nat.cast (q2 (q11.run (q38.run i)))) (@Transfer.Prog.models_empty q38.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ q4 (@hnatCast._proof_1 ℝ Real.instNatCast n) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ n _ _ (@Transfer.Prog.models_empty q38.stage) (@Rep.reidx _ _ _ n _ (Rep.reidx q3 q11) q38))) :);
        have q42 := (@Transfer.Prog.models_empty q38.stage :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ q40 _ q41 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (q8 ^ 11 :) _ ((fun i => Nat.cast (q2 (q11.run
        (q38.run i))) ^ 11 : (ShelfModel.Sample → ℝ)) :) q42 q43 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ q47 _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ q42
        (@Transfer.tr_std _ ℝ _)) (@Transfer.tr_std _ ℝ _)) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q45 _ (fun i => Nat.cast 57 / Nat.cast 100000) q42 q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q4 _ q28 _ (fun i => Real.log (q13 (q38.run i))) q49 (@Transfer.Prog.rep_read _ _ _ _ _ q4 (hlog._proof_1 q15) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q15 _ _ q42 (@Rep.reidx _ q4 _ q15 q13 q14 q38))) :);
        have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q45 q28) _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q46 _ (fun i => Nat.cast 57 / Nat.cast 100000 * Real.log (q13
        (q38.run i))) q42 q51 :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 q46) _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hexp q46) _ (fun i => Real.exp
        (Nat.cast 57 / Nat.cast 100000 * Real.log (q13 (q38.run i)))) q44 q53 :); have q55 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q54 :); have q57 := (fun (q56 : ShelfModel.Sample) => q0 _ (q12 (q38.run q56)) _
        (q39 q56) :); (Transfer.doneBase q38.stage _ (Transfer.finish _ _ q55 q57) :) :); (Transfer.dischargeProof _ _ _ h _ q37 q59 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11.stage Type ℝ) q60 :) :);
        (Transfer.dischargeProof _ _ _ np _ q10 q62 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q63 :)
      exact Transfer.doneClose _ _ q65); clear np h; intro capture np capture h)
  rw [←Real.log_le_log_iff (pow_pos np _) (Real.exp_pos _), Real.log_exp, Real.log_pow]
  simpa

theorem room : (2 : ℕˢ) ^ (n ^ 10) ≤ horizonN := by
  have h : (n : ℝˢ) ^ 10 ≤ logHorizonCore := by (set_option backward.isDefEq.respectTransparency false in
                                                 let q2 : (Hy ℝ) := hnatCast n
                                                 let q3 := q2 ^ 10
                                                 have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                 let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                 have q8 := fun (q4 : Tropic.Good q6 false false (Tropic.Step.one q6)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
                                                 let q10 := Tropic.Step.zero q6
                                                 let q11 := q2 ^ 11
                                                 have q15 := fun (q9 : Tropic.Good q6 false false q2) => have q12 := (Tropic.Step.of_zero q6 q11 true (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q6 q2 q11 10 rfl) q9) :); have q13 := (Iff.mp
                                                   (Tropic.Step.pow_odd q6 q2 q11 5 rfl true) q12 :); (@Iff.mp (0 < q2) (¬Tropic.Good q6 true true q2) (Tropic.Op.ltNot q6 q10 q2) (@And.left _ _ n_trigger) q13 :)
                                                 let q16 := Q 510000000
                                                 let q17 : (Tropic.Basis q6) := { base := 27262983, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => q16) (Tropic.fork q6 2 (fun h => q2)
                                                                                    (Tropic.fork q6 3 (fun h => q3) fun h => q11))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => q2 ^ 1048576) fun h => Tropic.Op.sub q6 (q2 ^ 1048576) q16)
                                                   (Tropic.fork q6 7 (fun h => Tropic.Op.sub q6 q3 logHorizonCore) (Tropic.fork q6 8 (fun h => logHorizonCore) fun h => Tropic.Op.sub q6 q11 logHorizonCore))) }
                                                 have q18 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q6 q17 2 q2 27262983 rfl rfl) _ _ (Tropic.spot_intro q6 q17 3 q3 27262983 rfl rfl) _ (@Eq.refl (Obj.El (fixed ℝ)) q3) q15
                                                 let q19 := Tropic.Step.two q6
                                                 have q20 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q19 _ q18) 1048576
                                                 have q21 := Tropic.Mag.ofUnit _ _ q19 _ (@Tropic.Mag.negUnit q6 q17 _ (@Tropic.Mag.ofPow q6 q17 q2 _ (Tropic.spot_intro q6 q17 2 q2 27262983 rfl rfl) q11 _
                                                   (@Tropic.spot_intro q6 q17 4 q11 27262983 rfl rfl) 11 rfl q15))
                                                 have q22 := Tropic.Mag.plus _ _ _ _ q20 _ (Tropic.Mag.times _ _ _ _ q21 1048576)
                                                 have q23 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 _ 27262983 rfl rfl))) _ q22
                                                 have q24 := Tropic.spot_intro q6 q17 5 (q2 ^ 1048576 :) 27262983 rfl rfl
                                                 have q26 := Tropic.Lin.ofZero _ _ true q16 _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 6 _ 27262983 rfl rfl) q16 _
                                                   (Tropic.spot_intro q6 q17 1 q16 27262983 rfl rfl) _ _ q24 (@Tropic.Op.subRow q6 _ q16)))
                                                 have q27 := Tropic.spot_intro q6 q17 6 (Tropic.Op.sub q6 (q2 ^ 1048576) q16 :) 27262983 rfl rfl
                                                 have q28 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ q16) (@And.right _ _ n_trigger))
                                                 have q31 := fun (q25 : (¬Tropic.Cmp q6 q19 q16 (q2 ^ 1048576) :)) => have q29 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27262983 5)))
                                                   (Tropic.Lin.ofSmall _ _ true _ true _ _ q24 q25) (Tropic.Pack.spot (Nat.pow 27262983 6)) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q27 q28) :);
                                                   (Tropic.Lin.finish q6 q17 true q16 true (Tropic.Pack.spot (Nat.pow 27262983 1)) (Tropic.spot_intro q6 q17 1 q16 27262983 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27262983 6)) (Tropic.Pack.spot (Nat.pow 27262983 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27262983 5))))) (Tropic.Pack.plus
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27262983 5))) (Tropic.Pack.spot (Nat.pow 27262983 6)))) (Tropic.Lin.plus _ _ _ _ _ q26 _ q29) 0 (@Tropic.checked q6 q17 _ 27262983 rfl rfl)
                                                      (@Iff.mp _ _ (@Tropic.Op.ltNot q6 q10 q16) (@And.left _ _ (@Q_large _))) :)
                                                 have q34 := fun (q32 : Tropic.Good q6 false false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q6 true true q16) (Tropic.Op.ltNot q6 q10 q16) (@And.left _ _ (@Q_large _))
                                                   (Tropic.Step.of_zero q6 q16 true q32)
                                                 have q35 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 1 q16 27262983 rfl rfl) _ _ q24 (Classical.byContradiction q31) q34 (Tropic.Mag.rootMark q6 q19)
                                                 have q37 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 7 _ 27262983 rfl rfl) _ _
                                                   (@Tropic.spot_intro q6 q17 8 _ 27262983 rfl rfl) q3 _ (Tropic.spot_intro q6 q17 3 q3 27262983 rfl rfl) (@Tropic.Op.subRow q6 q3 _))) _ (@Tropic.Lin.radd q6 q17 _ _
                                                   (@Tropic.spot_intro q6 q17 9 _ 27262983 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 8 _ 27262983 rfl rfl) q11 _ (Tropic.spot_intro q6 q17 4 q11 27262983 rfl rfl) (@Tropic.Op.subRow q6 q11 _))
                                                 have q44 := Tropic.spot_intro q6 q17 9 (Tropic.Op.sub q6 q11 logHorizonCore) 27262983 rfl rfl
                                                 have q45 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q11 logHorizonCore)) (Tropic.Op.leSub q6 q11 logHorizonCore) spare
                                                 have q49 := fun (q47 : Tropic.Good q6 true true q11) => @Iff.mp (0 < q2) (¬Tropic.Good q6 true true q2) (Tropic.Op.ltNot q6 q10 q2) (@And.left _ _ n_trigger) (@Iff.mp _ _
                                                   (Tropic.Step.pow_odd q6 q2 q11 5 rfl true) q47)
                                                 have q54 := fun (q52 : Tropic.Good q6 false false q11) => @Iff.mp (0 < q2) (¬Tropic.Good q6 true true q2) (Tropic.Op.ltNot q6 q10 q2) (@And.left _ _ n_trigger) (@Iff.mp _ _
                                                   (Tropic.Step.pow_odd q6 q2 q11 5 rfl true) (@Tropic.Step.of_zero q6 q11 _ q52))
                                                 have q58 := Tropic.spot_intro q6 q17 0 (Tropic.Step.one q6) 27262983 rfl rfl
                                                 have q59 := @Iff.mp _ (¬Tropic.Cmp q6 q19 q16 (Tropic.Step.one q6)) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                                 have q60 := Tropic.checked q6 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27262983 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27262983 0)))) (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27262983 0)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27262983 2)) 10)
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27262983 3)))) 1048576) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27262983 2)) 11)
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27262983 4))))) 1048576))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27262983 2)) 1048576)
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27262983 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27262983 5)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 27262983 1)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27262983 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 27262983 4)))) 1048576))))) 27262983 rfl rfl
                                                 have q62 := fun (q1 : ¬q3 ≤ logHorizonCore) => have q42 := (fun (q40 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q3 logHorizonCore)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q3 _)
                                                   (@Tropic.Step.sign_cover q6 _ q40)) :); have q43 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _ (@Tropic.spot_intro q6 q17 7 _ 27262983 rfl rfl) (Classical.byContradiction q42) :);
                                                   have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27262983 7)) q43 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27262983 9))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q44 q45) :);
                                                   have q51 := (fun (q36 : ¬Tropic.Cmp q6 q19 q11 q3) => have q38 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q17 3 q3 27262983 rfl rfl) q36 :);
                                                   have q39 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q37) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27262983 3))) q38 :); (Tropic.Lin.finish q6 q17 true q11 true
                                                   (Tropic.Pack.spot (Nat.pow 27262983 4)) (Tropic.spot_intro q6 q17 4 q11 27262983 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27262983 7)) (Tropic.Pack.spot (Nat.pow 27262983 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27262983 3))))) (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27262983 9)) (Tropic.Pack.spot (Nat.pow 27262983 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27262983 4))))) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 27262983 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27262983 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27262983 9)))))
                                                   (Tropic.Lin.plus _ _ _ _ _ q39 _ q46) 0 (@Tropic.checked q6 q17 _ 27262983 rfl rfl) q49 :) :); have q55 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 4 q11 27262983 rfl rfl) _ _
                                                   (Tropic.spot_intro q6 q17 3 q3 27262983 rfl rfl) (Classical.byContradiction q51) q54 (Tropic.Mag.rootMark q6 q19) :); have q56 := (Tropic.Mag.plus _ _ _ _ q35 _
                                                   (Tropic.Mag.times _ _ _ _ q55 1048576) :); have q57 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q17 q19 _ (@Tropic.Mag.ofPow q6 q17 q2 _
                                                   (Tropic.spot_intro q6 q17 2 q2 27262983 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 5 _ 27262983 rfl rfl) 1048576 rfl q15)) _ q56 :); have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _ q58 _ _
                                                   (Tropic.spot_intro q6 q17 1 q16 27262983 rfl rfl) q59 q8 _ (Tropic.Mag.plus _ _ _ _ q23 _ q57) q60 :); (Tropic.Mag.finish _ _ q61 :)
                                                 exact Classical.byContradiction q62)
  have hb := horizonH_bounds.1
  change hexp _ ≤ (horizonN : ℝˢ) at hb
  (suffices q0 : ∀ (capture : ℕ) (capture_1 : ℝ), Nat.cast capture ^ OfNat.ofNat (nat_lit 10) ≤ capture_1 → ∀ (capture_2 : ℕ), Real.exp capture_1 ≤ Nat.cast capture_2 → Nat.cast (nat_lit 2) ^ capture ^ OfNat.ofNat
     (nat_lit 10) ≤ capture_2 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q6 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 10 (hnatCast n)
      have q28 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q30 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow 10 n
      have q48 := fun (q1 : ShelfModel.Stage) => have q10 := (@Transfer.Prog.models_empty q1 :); have q46 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast n) _ (fun i =>
        Nat.cast (q2 i)) (@Transfer.Prog.models_empty q1) q8 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ q6 _ q9 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ ((hnatCast n ^ 10 : (Obj.El (fixed ℝ))) :) _
        ((fun i => Nat.cast (q2 i) ^ 10 : (ShelfModel.Sample → ℝ)) :) q10 q11 :); have q44 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 logHorizonCore q4) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ logHorizonCore _ q4 q12 q5 :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q13 :); have q43 := (fun (q15 : Reidx q1) (q16 : (∀ (i : ShelfModel.Sample), Nat.cast (q2 (q15.run i)) ^ 10 ≤ q4
        (q15.run i) :)) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ logHorizonCore _ (fun i => q4 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q5 q15) :);
        have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 logHorizonCore) _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hexp logHorizonCore) _ (fun i => Real.exp (q4 (q15.run i)))
        (@Transfer.Prog.models_empty q15.stage) q20 :); have q41 := (fun (q17 : ShelfModel.Sample → ℕ) (q18 : Rep q15.stage horizonN q17) => have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ horizonN _ q17
        (@Transfer.Prog.models_empty q15.stage) q18 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast horizonN) _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
        (hnatCast horizonN) _ (fun i => Nat.cast (q17 i)) q21 q23 :); have q25 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q24 :); have q40 := (fun (q26 : Reidx q15.stage) (q27 : ∀ (i : ShelfModel.Sample), Real.exp (q4
        (q15.run (q26.run i))) ≤ Nat.cast (q17 (q26.run i))) => have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q26.stage) (@Transfer.tr_std q26.stage ℕ
        (Nat.cast 2)) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q15.run (q26.run i))) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx q3 q15) q26) :);
        have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n ^ 10 :) _ (fun i => q2 (q15.run (q26.run i)) ^ 10 :) q29 (Transfer.Prog.rep_read _ _ _ _ _ q30 _ q31) :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 (n ^ 10 :)) _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((2 ^ n ^ 10 : (Obj.El (fixed ℕ))) :) _ ((fun i => Nat.cast 2 ^ q2 (q15.run
        (q26.run i)) ^ 10 : (ShelfModel.Sample → ℕ)) :) (@Transfer.Prog.models_empty q26.stage) q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ horizonN _ (fun i => q17 (q26.run i)) q34 (Rep.reidx q18 q26) :);
        have q36 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q35 :); have q38 := (fun (q37 : ShelfModel.Sample) => q0 _ _ (q16 (q26.run q37)) _ (q27 q37) :); (Transfer.doneBase q26.stage _ (Transfer.finish _ _ q36 q38) :) :);
        (Transfer.dischargeProof _ _ _ hb _ q25 q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15.stage Type ℕ) q41 :) :); (Transfer.dischargeProof _ _ _ h _ q14 q43 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℝ) q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q46 :)
      exact Transfer.doneClose _ _ q48); clear h hb; intro capture capture h capture hb)
  have q : (2 : ℝ) ^ _ ≤ _ :=
    (show (2 : ℝ) ^ (_ ^ 10) ≤ Real.exp _ from
      (pow_le_pow_left₀ zero_le_two (show 2 ≤ Real.exp 1 by
        linarith [Real.add_one_le_exp (1:ℝ)]) _).trans (by
        rw [←Real.exp_nat_mul, Real.exp_le_exp]
        push_cast; simpa using h)).trans hb
  exact_mod_cast q

variable {G : Scale}

/-- Our specialization. -/
def clock (h : EjS 2 ≤ G) : SAM.Clock G where
  L := bit
  g := idx
  g_inf := by (set_option backward.isDefEq.respectTransparency false in
               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
               have q3 := fun (q1 : @Not (@Much (Hy ℝ) _ _ 2 1 (hnatCast idx))) => q1 (@And.left _ _ (@And.right _ _ idx_growth))
               exact Classical.byContradiction q3)
  g_le := by exact_mod_cast (show (idx : ℝˢ) ≤ bit by (set_option backward.isDefEq.respectTransparency false in
                                                       let q2 : (Hy ℝ) := hnatCast idx
                                                       have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                       let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                       let q6 := hlog (Q 0)
                                                       have q7 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 2 rfl)
                                                       have q8 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 0) (Ej 2) (Tropic.Step.one q5)) (@Iff.refl _) q7
                                                       have q9 := Tropic.Step.cmp_link q5 (Scale.v (EjS 2)) (Ej 2) (Tropic.Step.one q5) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
                                                       let q10 := chainLog 510000000
                                                       let q11 := hlog (Q 510000000)
                                                       have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1048574)
                                                       let q13 : (Tropic.Basis q5) := { base := 6291467, env := Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q6 (chainLog 0)) fun h =>
                                                                                          chainLog 0) (Tropic.fork q5 2 (fun h => q6) fun h => Tropic.Step.one q5)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5
                                                                                          (chainLog 0)) fun h => q10) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 q2) fun h => q2))) (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8
                                                         (fun h => q11) fun h => Tropic.Op.sub q5 q11 q10) (Tropic.fork q5 10 (fun h => Tropic.Op.sub q5 q2 (hnatCast bit)) fun h => hnatCast bit)) (Tropic.fork q5 13 (Tropic.fork q5 12
                                                         (fun h => hnatCast bit * 1048576) fun h => Tropic.Op.sub q5 (hnatCast bit * 1048576) (hnatCast (Qbits 510000000))) (Tropic.fork q5 14 (fun h => hnatCast (Qbits 510000000)) fun h =>
                                                         Tropic.Op.sub q5 q11 (hnatCast (Qbits 510000000))))) }
                                                       have q14 := Tropic.spot_intro q5 q13 3 (Tropic.Step.one q5) 6291467 rfl rfl
                                                       have q15 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q5 q2 (chainLog 0)) _ (Tropic.Mag.ofOne _ _ _ q14)
                                                       have q16 := Tropic.spot_intro q5 q13 4 (Tropic.Step.cost q5 (chainLog 0)) 6291467 rfl rfl
                                                       have q17 := Tropic.Mag.marked _ _ _ _ _ q16 (@Tropic.Mag.rightMark q5 _ q2 _ (@Tropic.Mag.rootMark q5 _))
                                                       have q18 := Tropic.spot_intro q5 q13 1 (chainLog 0) 6291467 rfl rfl
                                                       let q20 := Tropic.Step.zero q5
                                                       have q22 := fun (q19 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 q20 q6) (@And.left _ _ (@logQ_large _))
                                                         (Tropic.Step.of_zero q5 q6 true q19)
                                                       let q23 := Tropic.Step.two q5
                                                       have q25 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 q2 (chainLog 0))
                                                       have q29 := @Iff.mp _ (¬Tropic.Cmp q5 q2 q6 (Tropic.Step.one q5)) (@Iff.refl _) (@And.right _ _ (@And.right _ _ idx_growth))
                                                       have q30 := Tropic.checked q5 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6291467 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6291467 3)))) (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6291467 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6291467 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                         (Nat.pow 6291467 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6291467 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6291467 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 6291467 2))))))) 6291467 rfl rfl
                                                       have q32 := Tropic.Mag.plus _ _ _ _ q15 _ (@Tropic.Mag.marked q5 q13 _ q2 _ (@Tropic.spot_intro q5 q13 6 _ 6291467 rfl rfl) (@Tropic.Mag.leftMark q5 _ q2 _ (@Tropic.Mag.rootMark q5 _)))
                                                       have q33 := Tropic.spot_intro q5 q13 6 (Tropic.Step.cost q5 q2) 6291467 rfl rfl
                                                       have q36 := fun (q34 : Tropic.Good q5 false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q5 true true q2) (Tropic.Op.ltNot q5 q20 q2) (@And.left _ _ idx_growth)
                                                         (Tropic.Step.of_zero q5 q2 true q34)
                                                       have q37 := Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q5 q13 7 q2 6291467 rfl rfl) _ _ q33 (Tropic.Step.cost_lb q5 q2) q36 q25
                                                       have q39 := Tropic.Lin.ofZero _ _ false q10 _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 9 _ 6291467 rfl rfl) q10 _
                                                         (Tropic.spot_intro q5 q13 5 q10 6291467 rfl rfl) q11 _ (Tropic.spot_intro q5 q13 8 q11 6291467 rfl rfl) (@Tropic.Op.subRow q5 q11 q10)))
                                                       have q41 := Tropic.spot_intro q5 q13 9 (Tropic.Op.sub q5 q11 q10) 6291467 rfl rfl
                                                       have q42 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 q11 q10)) (Tropic.Op.eqSub q5 q11 q10) (chainLog_def 510000000)
                                                       have q44 := @Nat.le_of_ble_eq_true (Nat.succ 0) 510000000 rfl
                                                       have q45 := @Iff.mp _ (¬Tropic.Cmp q5 (chainLog 0) q10 (Tropic.Step.one q5)) (@Iff.refl _) (chainLog_gap q44)
                                                       have q47 := fun (q38 : ¬Tropic.Cmp q5 q23 q10 q11) => have q40 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q13 8 q11 6291467 rfl rfl) q38 :);
                                                         have q43 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6291467 8))) q40 (Tropic.Pack.spot (Nat.pow 6291467 9))
                                                         (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q41 q42) :); (Tropic.Lin.finish q5 q13 false q10 true (Tropic.Pack.spot (Nat.pow 6291467 5)) (Tropic.spot_intro q5 q13 5 q10 6291467 rfl rfl)
                                                                                                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6291467 9)) (Tropic.Pack.spot
                                                                                                            (Nat.pow 6291467 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6291467 8))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                            (Tropic.Pack.spot (Nat.pow 6291467 8))) (Tropic.Pack.spot (Nat.pow 6291467 9)))) (Tropic.Lin.plus _ _ _ _ _ q39 _ q43) 0
                                                                                                            (@Tropic.checked q5 q13 _ 6291467 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q45) :)
                                                       have q48 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 5 q10 6291467 rfl rfl) _ _ (Tropic.spot_intro q5 q13 8 q11 6291467 rfl rfl) (Classical.byContradiction q47)
                                                         (Tropic.Step.cmp_z _ _ _ _ q45) q25
                                                       have q50 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 10 _ 6291467 rfl rfl) _ _
                                                         (@Tropic.spot_intro q5 q13 11 _ 6291467 rfl rfl) q2 _ (Tropic.spot_intro q5 q13 7 q2 6291467 rfl rfl) (@Tropic.Op.subRow q5 q2 _))) 1048576
                                                       have q51 := Tropic.spot_intro q5 q13 12 (hnatCast bit * 1048576) 6291467 rfl rfl
                                                       have q52 := Tropic.spot_intro q5 q13 11 (hnatCast bit) 6291467 rfl rfl
                                                       have q53 := Tropic.Op.flipMul q5 (hnatCast bit) 1048576 (hnatCast bit * 1048576) rfl
                                                       have q54 := Tropic.Op.scaleMul _ _ _ _ _ _ q53 (Tropic.Op.castRow q5 1048576)
                                                       have q55 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q51 _ _ q52 _ _ q54)
                                                       have q56 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 13 _ 6291467 rfl rfl) _ _
                                                         (@Tropic.spot_intro q5 q13 14 _ 6291467 rfl rfl) _ _ q51 (@Tropic.Op.subRow q5 _ _))) _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 15 _ 6291467 rfl rfl) _ _
                                                         (@Tropic.spot_intro q5 q13 14 _ 6291467 rfl rfl) q11 _ (Tropic.spot_intro q5 q13 8 q11 6291467 rfl rfl) (@Tropic.Op.subRow q5 q11 _))
                                                       have q57 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q50 _ q55) _ q56
                                                       have q66 := Tropic.spot_intro q5 q13 13 (Tropic.Op.sub q5 (hnatCast bit * 1048576) (hnatCast (Qbits 510000000))) 6291467 rfl rfl
                                                       have q67 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ _) bit_trigger)
                                                       have q68 := Tropic.spot_intro q5 q13 15 (Tropic.Op.sub q5 q11 (hnatCast (Qbits 510000000))) 6291467 rfl rfl
                                                       have q69 := Tropic.Op.leSub q5 q11 (hnatCast (Qbits 510000000))
                                                       have q70 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q11 (hnatCast (Qbits 510000000)))) q69 (@And.left _ _ (@Qbits_cmp _))
                                                       have q71 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 6291467 13)) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q66 q67) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6291467 15)))
                                                         (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q68 q70)
                                                       have q77 := fun (q75 : Tropic.Good q5 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q5 true true q11) (Tropic.Op.ltNot q5 q20 q11) (@And.left _ _ (@logQ_large _))
                                                         (Tropic.Step.of_zero q5 q11 true q75)
                                                       have q80 := Tropic.checked q5 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6291467 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6291467 3)))) (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6291467 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6291467 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                         (Nat.pow 6291467 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6291467 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6291467 8)) (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 6291467 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6291467 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6291467 8)))))))) 6291467 rfl rfl
                                                       have q84 := Tropic.spot_intro q5 q13 0 (Tropic.Op.sub q5 q6 (chainLog 0)) 6291467 rfl rfl
                                                       have q85 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q6 _) (@chainLog_def _))
                                                       have q87 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.radd q5 q13 _ _ q84 _ _ q18 q6 _ (Tropic.spot_intro q5 q13 2 q6 6291467 rfl rfl) (@Tropic.Op.subRow q5 q6 _))
                                                       have q89 := fun (q1 : ¬q2 ≤ hnatCast bit) => have q63 := (fun (q61 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 q2 (hnatCast bit))) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q2 _)
                                                         (@Tropic.Step.sign_cover q5 _ q61)) :); have q64 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _ (@Tropic.spot_intro q5 q13 10 _ 6291467 rfl rfl) (Classical.byContradiction q63) :);
                                                         have q65 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 6291467 10)) q64 1048576 :); have q74 := (fun (q49 : ¬Tropic.Cmp q5 q23 q11 q2) =>
                                                         have q58 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q13 7 q2 6291467 rfl rfl) q49 :); have q59 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 6291467 7))) q58 1048576 :); have q60 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q57) _ q59 :); have q72 := (Tropic.Lin.plus _ _ _ _ _ q60 _
                                                         (Tropic.Lin.plus _ _ _ _ _ q65 _ q71) :); (Tropic.Lin.finish q5 q13 true q11 true (Tropic.Pack.spot (Nat.pow 6291467 8)) (Tropic.spot_intro q5 q13 8 q11 6291467 rfl rfl)
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                         (Nat.pow 6291467 10)) (Tropic.Pack.spot (Nat.pow 6291467 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6291467 7))))) 1048576) (Tropic.Pack.swap (Tropic.Pack.plus
                                                         (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6291467 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6291467 11)) 1048576))))) (Tropic.Pack.plus
                                                         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6291467 13)) (Tropic.Pack.spot (Nat.pow 6291467 14))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 6291467 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6291467 15)) (Tropic.Pack.spot (Nat.pow 6291467 14))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 6291467 8)))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6291467 7))) 1048576)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                         (Nat.pow 6291467 10)) 1048576) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6291467 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6291467 15)))))) q72 0
                                                         (@Tropic.checked q5 q13 _ 6291467 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q5 q20 q11) (@And.left _ _ (@logQ_large _))) :) :); have q78 := (Tropic.Mag.weak _ _ _ _ _ _
                                                         (Tropic.spot_intro q5 q13 8 q11 6291467 rfl rfl) _ _ (Tropic.spot_intro q5 q13 7 q2 6291467 rfl rfl) (Classical.byContradiction q74) q77 q25 :);
                                                         have q79 := (Tropic.Mag.plus _ _ _ _ q37 _ (Tropic.Mag.plus _ _ _ _ q48 _ q78) :); have q81 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _
                                                         (Tropic.spot_intro q5 q13 5 q10 6291467 rfl rfl) q45 q9 _ (Tropic.Mag.plus _ _ _ _ q32 _ q79) q80 :); have q83 := (fun (q3 : Tropic.Promo q5 true q6 (chainLog 0)) =>
                                                         have q24 := (Tropic.Step.cmp_link _ q23 _ _ (Tropic.Step.promo_cmp _ _ _ _ q3) q22 :); have q26 := (Tropic.Mag.weak _ _ _ q23 _ _ q18 _ _ q16 (Tropic.Step.cost_lb q5
                                                         (chainLog 0)) q24 q25 :); have q27 := (Tropic.Mag.plus _ _ _ _ q26 _ (@Tropic.Mag.weak q5 q13 _ q23 q6 _ (@Tropic.spot_intro q5 q13 2 q6 6291467 rfl rfl) _ _ q18
                                                         (Tropic.Step.promo_cmp _ _ _ _ q3) q22 q25) :); have q28 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q15 _ q17) _ q27 :); have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _
                                                         (Tropic.spot_intro q5 q13 2 q6 6291467 rfl rfl) q29 q9 _ q28 q30 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q31 q81) :) :); have q86 := (Tropic.Lin.plus _ _ _ _
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6291467 1))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q18 q83) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6291467 0)))
                                                         (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q84 q85) :); (Tropic.Lin.finish q5 q13 true q6 true (Tropic.Pack.spot (Nat.pow 6291467 2)) (@Tropic.spot_intro _ _ 2 _ 6291467 rfl rfl)
                                                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6291467 0)) (Tropic.Pack.spot (Nat.pow 6291467 1)))
                                                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6291467 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                           (Nat.pow 6291467 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6291467 0))))) (Tropic.Lin.plus _ _ _ _ _ q87 _ q86) 0
                                                                                                           (@Tropic.checked q5 q13 _ 6291467 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q5 q20 q6) (@And.left _ _ (@logQ_large _))) :)
                                                       exact Classical.byContradiction q89))
  N_mod := by
    change G.Mod phase
    have : (phase : ℝˢ) ≤ EjN 1 := hnatCast_le.mpr phase_bound
    (set_option backward.isDefEq.respectTransparency false in
     let q2 : (Hy ℝ) := hnatCast phase
     have q3 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 1) 2 rfl)
     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
     let q6 := Ej 1
     let q7 := Tropic.Step.one q5
     have q8 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Ej 2) q7) (@Iff.refl _) q3
     have q9 := Tropic.Step.cmp_link q5 (Scale.v (EjS 2)) (Ej 2) q7 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
     let q10 := Tropic.Step.cost q5 (Scale.v (EjS 2))
     have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q12 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q10) (Tropic.fork q5 1 (fun h => q7) fun h => Scale.v (EjS 2))) (Tropic.fork q5 3 (fun h => q2) (Tropic.fork q5 4
                                        (fun h => Tropic.Step.cost q5 q6) fun h => q6))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => Ej 2) (Tropic.fork q5 7 (fun h => 2) fun h => Tropic.Op.sub q5 2 (Scale.v (EjS 2)))) (Tropic.fork q5 9
       (fun h => Tropic.Op.sub q5 q2 (hnatCast (EjN 1))) (Tropic.fork q5 10 (fun h => hnatCast (EjN 1)) fun h => Tropic.Op.sub q5 (hnatCast (EjN 1)) q6))) }
     have q13 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q12 1 q7 11 rfl rfl)
     have q14 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q5 (Scale.v G) q6) _ q13
     have q15 := Tropic.spot_intro q5 q12 4 (Tropic.Step.cost q5 q6) 11 rfl rfl
     have q16 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Scale.v G) q6)
     have q17 := Tropic.Mag.marked _ _ _ _ _ q15 (Tropic.Mag.rightMark _ _ _ _ q16)
     have q18 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 1 rfl)
     have q19 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 0) q6 q7) (@Iff.refl _) q18
     let q20 := Tropic.Step.two q5
     have q21 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Scale.v G) q6)
     have q22 := Tropic.Mag.weak _ _ _ q20 _ _ (Tropic.spot_intro q5 q12 5 q6 11 rfl rfl) _ _ q15 (Tropic.Step.cost_lb q5 q6) (Tropic.Step.cmp_z _ _ _ _ q19) q21
     have q24 := Tropic.Lin.ofZero _ _ true q2 _ (@Tropic.Lin.rzPlus q5 q12 _ (@Tropic.Lin.radd q5 q12 _ _ (@Tropic.spot_intro q5 q12 9 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q5 q12 10 _ 11 rfl rfl) q2 _
       (Tropic.spot_intro q5 q12 3 q2 11 rfl rfl) (@Tropic.Op.subRow q5 q2 _)) _ (@Tropic.Lin.radd q5 q12 _ _ (@Tropic.spot_intro q5 q12 11 _ 11 rfl rfl) q6 _ (Tropic.spot_intro q5 q12 5 q6 11 rfl rfl) _ _
       (@Tropic.spot_intro q5 q12 10 _ 11 rfl rfl) (@Tropic.Op.subRow q5 _ q6)))
     have q25 := Tropic.spot_intro q5 q12 9 (Tropic.Op.sub q5 q2 (hnatCast (EjN 1))) 11 rfl rfl
     have q26 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 (hnatCast (EjN 1)))) (Tropic.Op.leSub q5 q2 (hnatCast (EjN 1))) this
     have q27 := Tropic.Lin.plus _ _ _ _ _ q24 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q25 q26)
     have q29 := Tropic.spot_intro q5 q12 11 (Tropic.Op.sub q5 (hnatCast (EjN 1)) q6) 11 rfl rfl
     have q30 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ q6) (@EjN_cast _))
     have q40 := Tropic.checked q5 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))))) 11 rfl rfl
     have q42 := Tropic.spot_intro q5 q12 2 (Scale.v (EjS 2)) 11 rfl rfl
     have q44 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzPlus q5 q12 _ (@Tropic.Lin.rscale q5 q12 _ _ (@Tropic.spot_intro q5 q12 7 _ 11 rfl rfl) q7 _ (Tropic.spot_intro q5 q12 1 q7 11 rfl rfl) 1 2 (@Tropic.Op.castRow q5 2)) _
       (@Tropic.Lin.radd q5 q12 _ _ (@Tropic.spot_intro q5 q12 8 _ 11 rfl rfl) _ _ q42 _ _ (@Tropic.spot_intro q5 q12 7 _ 11 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
     have q45 := Tropic.spot_intro q5 q12 8 (Tropic.Op.sub q5 2 (Scale.v (EjS 2))) 11 rfl rfl
     have q46 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 2 (Scale.v (EjS 2)))) (Tropic.Op.leSub q5 2 (Scale.v (EjS 2))) (Scale.two_le (EjS 2))
     have q49 := fun (q43 : ¬Tropic.Promo q5 true q7 (Scale.v (EjS 2))) => have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q42 q43) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q45 q46) :); (Tropic.Lin.finish q5 q12 true q7 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q5 q12 1 q7 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                            (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                            (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap
                                                                                            (Tropic.Pack.spot (Nat.pow 11 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                            (Nat.pow 11 8))))) (Tropic.Lin.plus _ _ _ _ _ q44 _ q47) 1 (@Tropic.checked q5 q12 _ 11 rfl rfl) (Tropic.Step.pos_one q5) :)
     have q50 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q49)
     have q51 := Tropic.Mag.weak _ _ _ _ _ _ q42 _ _ (Tropic.spot_intro q5 q12 1 q7 11 rfl rfl) h (Tropic.Step.cmp_link _ q20 _ _ q50 q9) (@Tropic.Mag.leftMark q5 _ _ q6 q16)
     have q53 := Tropic.Mag.ofUnit _ _ q6 _ (Tropic.Mag.negUnit _ _ _ q13)
     have q56 := fun (q54 : Tropic.Good q5 false false q10) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q54)
     have q61 := fun (q52 : Tropic.Cmp q5 q20 q10 q7) => have q57 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q12 0 q10 11 rfl rfl) _ _ (Tropic.spot_intro q5 q12 1 q7 11 rfl rfl) q52 q56 (Tropic.Mag.twoMark q5 q6) :);
       have q58 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q12 0 q10 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q53 _ q57) (@Tropic.checked q5 q12 _ 11 rfl rfl) :); have q59 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q5 q12 6 (Ej 2) 11 rfl rfl) _ _ (Tropic.spot_intro q5 q12 1 q7 11 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8) q58 :); have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q5 q12 1 q7 11 rfl rfl) _ _ (Tropic.spot_intro q5 q12 6 (Ej 2) 11 rfl rfl) q8 q9 _ q59 (@Tropic.checked q5 q12 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q60 :)
     have q62 := Tropic.Mag.weak _ _ _ q20 _ _ (Tropic.spot_intro q5 q12 0 q10 11 rfl rfl) _ _ q42 (Tropic.Step.cost_ub _ _ q61) q56 q21
     have q63 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q12 _ _ (@Tropic.Mag.negUnit q5 q12 _ q13)) _ (Tropic.Mag.plus _ _ _ _ q51 _ q62)
     have q64 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q12 0 q10 11 rfl rfl) _ q63 (@Tropic.checked q5 q12 _ 11 rfl rfl)
     have q65 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q12 6 (Ej 2) 11 rfl rfl) _ _ (Tropic.spot_intro q5 q12 1 q7 11 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8) q64
     have q66 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 1 q7 11 rfl rfl) _ _ (Tropic.spot_intro q5 q12 6 (Ej 2) 11 rfl rfl) q8 q9 _ q65 (@Tropic.checked q5 q12 _ 11 rfl rfl)
     have q68 := fun (q1 : ¬Scale.Mod G q2) => have q34 := (fun (q32 : Tropic.Good q5 true true q2) => have q33 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast phase) q32 :); (Tropic.Step.cmp_z q5 (Scale.v G) q2 q7 q1 q33 :) :);
       have q36 := (fun (q23 : ¬Tropic.Promo q5 true q2 q6) => have q28 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q12 5 q6 11 rfl rfl) q23 :); have q31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 11 5))) q28 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 11))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q29 q30) :); (Tropic.Lin.finish q5 q12 true q2 true (Tropic.Pack.spot (Nat.pow 11 3))
       (Tropic.spot_intro q5 q12 3 q2 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 9)) (Tropic.Pack.spot (Nat.pow 11 10))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 11)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 11 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 11))))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q31) 0 (@Tropic.checked q5 q12 _ 11 rfl rfl) q34 :) :);
       have q37 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q36) :); have q38 := (Tropic.Mag.weak _ _ _ q20 _ _ (Tropic.spot_intro q5 q12 3 q2 11 rfl rfl) _ _ (Tropic.spot_intro q5 q12 5 q6 11 rfl rfl) q37
       (Tropic.Step.cmp_z q5 (Scale.v G) q2 q7 q1) q21 :); have q39 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q14 _ q17) _ (Tropic.Mag.plus _ _ _ _ q22 _ q38) :); have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q5 q12 1 q7 11 rfl rfl) _ _ (Tropic.spot_intro q5 q12 3 q2 11 rfl rfl) q1 q9 _ q39 q40 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q41 q66) :)
     exact Classical.byContradiction q68)
  room := room

instance (h : EjS 2 ≤ G) : (clock h).Fast :=
  ⟨by
    change G.Mod ((2 ^ ((bit * idx)^2) : ℕˢ) : ℝˢ)
    have : ((2 ^ ((bit * idx)^2) : ℕˢ) : ℝˢ) ≤ EjN 2 := hnatCast_le.mpr gossip_bound
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q3 : (Hy ℝ) := hnatCast (2 ^ (bit * idx) ^ 2)
     have q4 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 2 rfl)
     have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
     let q7 := Tropic.Step.one q6
     have q8 := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 0) (Ej 2) q7) (@Iff.refl _) q4
     have q9 := Tropic.Step.cmp_link q6 (Scale.v (EjS 2)) (Ej 2) q7 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
     let q10 := Tropic.Step.cost q6 (Scale.v (EjS 2))
     let q11 : (Tropic.Basis q6) := { base := 11, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => q7) (Tropic.fork q6 2 (fun h => Scale.v (EjS 2)) (Tropic.fork q6 3 (fun h => q3) fun h => Ej 2)))
                                        (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => 2) fun h => Tropic.Op.sub q6 2 (Scale.v (EjS 2))) (Tropic.fork q6 7 (fun h => Tropic.Op.sub q6 q3 (hnatCast (EjN 2))) (Tropic.fork q6 8 (fun h => hnatCast
       (EjN 2)) fun h => Tropic.Op.sub q6 (hnatCast (EjN 2)) (Ej 2)))) }
     have q12 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q11 1 q7 11 rfl rfl)
     have q13 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q12)
     have q14 := Tropic.spot_intro q6 q11 2 (Scale.v (EjS 2)) 11 rfl rfl
     have q16 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzPlus q6 q11 _ (@Tropic.Lin.rscale q6 q11 _ _ (@Tropic.spot_intro q6 q11 5 _ 11 rfl rfl) q7 _ (Tropic.spot_intro q6 q11 1 q7 11 rfl rfl) 1 2 (@Tropic.Op.castRow q6 2)) _
       (@Tropic.Lin.radd q6 q11 _ _ (@Tropic.spot_intro q6 q11 6 _ 11 rfl rfl) _ _ q14 _ _ (@Tropic.spot_intro q6 q11 5 _ 11 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
     have q17 := Tropic.spot_intro q6 q11 6 (Tropic.Op.sub q6 2 (Scale.v (EjS 2))) 11 rfl rfl
     have q18 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 2 (Scale.v (EjS 2)))) (Tropic.Op.leSub q6 2 (Scale.v (EjS 2))) (Scale.two_le (EjS 2))
     have q21 := fun (q15 : ¬Tropic.Promo q6 true q7 (Scale.v (EjS 2))) => have q19 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q14 q15) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q17 q18) :); (Tropic.Lin.finish q6 q11 true q7 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q6 q11 1 q7 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                            (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                            (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap
                                                                                            (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                            (Nat.pow 11 6))))) (Tropic.Lin.plus _ _ _ _ _ q16 _ q19) 1 (@Tropic.checked q6 q11 _ 11 rfl rfl) (Tropic.Step.pos_one q6) :)
     have q22 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q21)
     let q23 := Tropic.Step.two q6
     have q24 := Tropic.Mag.weak _ _ _ _ _ _ q14 _ _ (Tropic.spot_intro q6 q11 1 q7 11 rfl rfl) h (Tropic.Step.cmp_link _ q23 _ _ q22 q9) (Tropic.Mag.rootMark q6 (Scale.v G))
     have q26 := Tropic.Mag.ofUnit _ _ (Ej 0) _ (Tropic.Mag.negUnit _ _ _ q12)
     have q29 := fun (q27 : Tropic.Good q6 false false q10) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q27)
     have q34 := fun (q25 : Tropic.Cmp q6 q23 q10 q7) => have q30 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q11 0 q10 11 rfl rfl) _ _ (Tropic.spot_intro q6 q11 1 q7 11 rfl rfl) q25 q29 (Tropic.Mag.twoMark q6 (Ej 0)) :);
       have q31 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q11 0 q10 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q26 _ q30) (@Tropic.checked q6 q11 _ 11 rfl rfl) :); have q32 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q6 q11 4 (Ej 2) 11 rfl rfl) _ _ (Tropic.spot_intro q6 q11 1 q7 11 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8) q31 :); have q33 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q6 q11 1 q7 11 rfl rfl) _ _ (Tropic.spot_intro q6 q11 4 (Ej 2) 11 rfl rfl) q8 q9 _ q32 (@Tropic.checked q6 q11 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q33 :)
     have q35 := Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q6 q11 0 q10 11 rfl rfl) _ _ q14 (Tropic.Step.cost_ub _ _ q34) q29 (Tropic.Mag.twoMark q6 (Scale.v G))
     have q36 := Tropic.Mag.plus _ _ _ _ q13 _ (Tropic.Mag.plus _ _ _ _ q24 _ q35)
     have q37 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 0 _ 11 rfl rfl) _ q36 (@Tropic.checked q6 q11 _ 11 rfl rfl)
     have q38 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q11 4 (Ej 2) 11 rfl rfl) _ _ (Tropic.spot_intro q6 q11 1 q7 11 rfl rfl) (And.right (EjS_cmp 2)) (Tropic.Step.cmp_z _ _ _ _ q8) q37
     have q40 := Tropic.Lin.ofZero _ _ true q3 _ (@Tropic.Lin.rzPlus q6 q11 _ (@Tropic.Lin.radd q6 q11 _ _ (@Tropic.spot_intro q6 q11 7 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q6 q11 8 _ 11 rfl rfl) q3 _
       (Tropic.spot_intro q6 q11 3 q3 11 rfl rfl) (@Tropic.Op.subRow q6 q3 _)) _ (@Tropic.Lin.radd q6 q11 _ _ (@Tropic.spot_intro q6 q11 9 _ 11 rfl rfl) _ _ (Tropic.spot_intro q6 q11 4 (Ej 2) 11 rfl rfl) _ _
       (@Tropic.spot_intro q6 q11 8 _ 11 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
     have q41 := Tropic.spot_intro q6 q11 7 (Tropic.Op.sub q6 q3 (hnatCast (EjN 2))) 11 rfl rfl
     have q42 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q3 (hnatCast (EjN 2)))) (Tropic.Op.leSub q6 q3 (hnatCast (EjN 2))) this
     have q43 := Tropic.Lin.plus _ _ _ _ _ q40 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q41 q42)
     have q45 := Tropic.spot_intro q6 q11 9 (Tropic.Op.sub q6 (hnatCast (EjN 2)) (Ej 2)) 11 rfl rfl
     have q46 := @Iff.mp _ (Tropic.Good q6 false false (Tropic.Op.sub q6 (hnatCast (EjN 2)) (Ej 2))) (Tropic.Op.eqSub q6 (hnatCast (EjN 2)) (Ej 2)) (EjN_cast 2)
     have q47 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ q45 (Tropic.Step.of_zero _ _ true q46)
     have q56 := Tropic.checked q6 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))))) 11 rfl rfl
     have q58 := fun (q1 : ¬Scale.Mod G q3) => have q51 := (fun (q49 : Tropic.Good q6 true true q3) => have q50 := (Tropic.Step.sign_zero q6 q3 (@trop_hnatCast _) q49 :); (Tropic.Step.cmp_z q6 (Scale.v G) q3 q7 q1 q50 :) :);
       have q53 := (fun (q39 : ¬Tropic.Promo q6 true q3 (Ej 2)) => have q44 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q11 4 (Ej 2) 11 rfl rfl) q39 :); have q48 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 11 4))) q44 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))) q47 :); (Tropic.Lin.finish q6 q11 true q3 true (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.spot_intro q6 q11 3 q3 11 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 11 9)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))))) (Tropic.Lin.plus _ _ _ _ _ q43 _ q48) 0 (@Tropic.checked q6 q11 _ 11 rfl rfl) q51 :) :); have q54 := (Tropic.Step.promo_cmp _ _ _ _
       (Classical.byContradiction q53) :); have q55 := (Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q6 q11 3 q3 11 rfl rfl) _ _ (Tropic.spot_intro q6 q11 4 (Ej 2) 11 rfl rfl) q54 (Tropic.Step.cmp_z q6 (Scale.v G) q3 q7 q1)
       (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q11 1 q7 11 rfl rfl) _ _ (Tropic.spot_intro q6 q11 3 q3 11 rfl rfl) q1 q9 _ (Tropic.Mag.plus _ _ _ _ q38 _ q55) q56 :);
       (Tropic.Mag.finish _ _ q57 :)
     exact Classical.byContradiction q58)⟩

theorem q_clock (h : EjS 2 ≤ G) : (clock h).q = n := rfl
theorem N_clock (h : EjS 2 ≤ G) : (clock h).N = phase := rfl

end OAI.NumberTheory.EllipticRank.Geo
