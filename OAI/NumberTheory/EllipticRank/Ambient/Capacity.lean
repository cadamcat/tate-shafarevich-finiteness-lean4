-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Ambient.Pitch
public import OAI.NumberTheory.EllipticRank.Ambient.Snapshot

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NSA Growth ScaleSeq StageSize

abbrev padCount := EjN 14

theorem pad_large : padCount ≠ 0 := by
  exact_mod_cast (show (padCount : ℝˢ) ≠ 0 by (set_option backward.isDefEq.respectTransparency false in
                                               have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                               let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                               let q4 := Q 510000000
                                               have q5 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (hnatCast padCount) (Ej 14)) (Tropic.fork q3 1 (fun h => Ej 14) fun h =>
                                                                                    hnatCast padCount)) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (Ej 0) (Ej 14)) fun h => Ej 0) (Tropic.fork q3 5 (fun h =>
                                                 Tropic.Op.sub q3 (Ej 0) q4) fun h => q4)) }) 3 (Tropic.Op.sub q3 (Ej 0) (Ej 14)) 15 rfl rfl
                                               have q6 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (hnatCast padCount) (Ej 14)) (Tropic.fork q3 1 (fun h => Ej 14) fun h =>
                                                                                    hnatCast padCount)) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (Ej 0) (Ej 14)) fun h => Ej 0) (Tropic.fork q3 5 (fun h =>
                                                 Tropic.Op.sub q3 (Ej 0) q4) fun h => q4)) }) 1 (Ej 14) 15 rfl rfl
                                               have q7 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (hnatCast padCount) (Ej 14)) (Tropic.fork q3 1 (fun h => Ej 14) fun h =>
                                                                                    hnatCast padCount)) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (Ej 0) (Ej 14)) fun h => Ej 0) (Tropic.fork q3 5 (fun h =>
                                                 Tropic.Op.sub q3 (Ej 0) q4) fun h => q4)) }) 4 (Ej 0) 15 rfl rfl
                                               have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (Tropic.Op.subRow q3 (Ej 0) (Ej 14))
                                               have q9 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 5 _ 15 rfl rfl) q4 _ (@Tropic.spot_intro q3 _ 6 q4 15 rfl rfl) _ _ q7 (@Tropic.Op.subRow q3 _ q4))
                                               have q10 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 0 _ 15 rfl rfl) _ _ q6 _ _ (@Tropic.spot_intro q3 _ 2 _ 15 rfl rfl) (@Tropic.Op.subRow q3 _ _))
                                               have q11 := Tropic.Lin.rzPlus _ _ _ q10 _ (Tropic.Lin.rzPlus _ _ _ q8 _ q9)
                                               have q15 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (hnatCast padCount) (Ej 14)) (Tropic.fork q3 1 (fun h => Ej 14) fun h =>
                                                                                     hnatCast padCount)) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (Ej 0) (Ej 14)) fun h => Ej 0) (Tropic.fork q3 5 (fun h =>
                                                 Tropic.Op.sub q3 (Ej 0) q4) fun h => q4)) }) 2 (hnatCast padCount) 15 rfl rfl
                                               have q17 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (hnatCast padCount) (Ej 14)) (Tropic.fork q3 1 (fun h => Ej 14) fun h =>
                                                                                     hnatCast padCount)) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (Ej 0) (Ej 14)) fun h => Ej 0) (Tropic.fork q3 5 (fun h =>
                                                 Tropic.Op.sub q3 (Ej 0) q4) fun h => q4)) }) 0 (Tropic.Op.sub q3 (hnatCast padCount) (Ej 14)) 15 rfl rfl
                                               have q18 := @Iff.mp _ (Tropic.Good q3 false false (Tropic.Op.sub q3 (hnatCast padCount) (Ej 14))) (Tropic.Op.eqSub q3 (hnatCast padCount) (Ej 14)) (EjN_cast 14)
                                               have q19 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ q17 (Tropic.Step.of_zero _ _ false q18)
                                               have q20 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 (Ej 0) (Ej 14))) (Tropic.Op.leSub q3 (Ej 0) (Ej 14)) (@And.left _ _ (@Ej_trigger _))
                                               have q21 := @Iff.mp _ (Tropic.Good q3 false false (Tropic.Op.sub q3 (Ej 0) q4)) (Tropic.Op.eqSub q3 (Ej 0) q4) (And.left (And.right (Ej_trigger 0)))
                                               have q22 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (hnatCast padCount) (Ej 14)) (Tropic.fork q3 1 (fun h => Ej 14) fun h =>
                                                                                     hnatCast padCount)) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (Ej 0) (Ej 14)) fun h => Ej 0) (Tropic.fork q3 5 (fun h =>
                                                 Tropic.Op.sub q3 (Ej 0) q4) fun h => q4)) }) 5 (Tropic.Op.sub q3 (Ej 0) q4) 15 rfl rfl
                                               have q23 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ q22 (Tropic.Step.of_zero _ _ false q21)
                                               have q24 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q5 q20) (Tropic.Pack.spot (Nat.pow 15 5)) q23
                                               have q25 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 0)) q19 _ q24
                                               have q27 := fun (q1 : @Not (@Ne (Hy ℝ) (hnatCast padCount) 0)) => have q13 := (fun (q12 : ¬Tropic.Good q3 false false (hnatCast padCount)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q12) :);
                                                 have q14 := (Tropic.Step.of_zero q3 (hnatCast padCount) true (Classical.byContradiction q13) :); have q16 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q11) (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q15 q14) :);
                                                 (Tropic.Lin.finish q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (hnatCast padCount) (Ej 14)) (Tropic.fork q3 1 (fun h => Ej 14) fun h =>
                                                                            hnatCast padCount)) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (Ej 0) (Ej 14)) fun h => Ej 0) (Tropic.fork q3 5 (fun h => Tropic.Op.sub q3
                                                    (Ej 0) q4) fun h => q4)) }) true q4 true (Tropic.Pack.spot (Nat.pow 15 6)) (@Tropic.spot_intro _ _ 6 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.swap
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))))) (Tropic.Pack.swap
                                                    (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.spot
                                                    (Nat.pow 15 5))))) (Tropic.Lin.plus _ _ _ _ _ q16 _ q25) 0 (@Tropic.checked q3 _ _ 15 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q3 _ q4) (@And.left _ _ (@Q_large _))) :)
                                               exact Classical.byContradiction q27))

namespace Soundstage
variable (z : Soundstage)

theorem degree : z.k.dg ≤ Cloud 640000000 := by
  have : hlog z.k.dg ≤ hlog (Cloud 640000000) := by (set_option backward.isDefEq.respectTransparency false in
                                                     let q2 := hlog (NF.dg z.k)
                                                     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                     let q5 := Q 509999999
                                                     let q6 := Slack 640000000
                                                     let q7 := Tropic.Step.one q4
                                                     have q8 := @Iff.mp _ (¬Tropic.Cmp q4 q5 q6 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                                                     let q10 := Q 200000000
                                                     let q11 := Tropic.Step.zero q4
                                                     have q13 := fun (q9 : Tropic.Good q4 false false q10) => @Iff.mp (0 < q10) (¬Tropic.Good q4 true true q10) (Tropic.Op.ltNot q4 q11 q10) (@And.left _ _ (@Q_large _))
                                                       (Tropic.Step.of_zero q4 q10 true q9)
                                                     have q14 := Tropic.Step.cmp_link q4 (Scale.v U) q10 q7 (@And.right _ _ (@QS_cmp _)) q13
                                                     let q16 := Tropic.Step.cost q4 (Scale.v U)
                                                     have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                     let q18 : (Tropic.Basis q4) := { base := 11, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q16) (Tropic.fork q4 1 (fun h => q7) fun h => Scale.v U))
                                                                                        (Tropic.fork q4 3 (fun h => q6) (Tropic.fork q4 4 (fun h => q2) fun h => q5))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => Tropic.Step.cost q4 q5)
                                                       (Tropic.fork q4 7 (fun h => Tropic.Op.sub q4 q2 (hlog (Cloud 640000000))) fun h => hlog (Cloud 640000000))) (Tropic.fork q4 9 (fun h => Tropic.Op.sub q4 (hlog (Cloud 640000000)) q6)
                                                       (Tropic.fork q4 10 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v U)))) }
                                                     have q19 := Tropic.spot_intro q4 q18 7 (Tropic.Op.sub q4 q2 (hlog (Cloud 640000000))) 11 rfl rfl
                                                     have q20 := Tropic.spot_intro q4 q18 8 (hlog (Cloud 640000000)) 11 rfl rfl
                                                     have q21 := Tropic.Lin.radd _ _ _ _ q19 _ _ q20 _ _ (Tropic.spot_intro q4 q18 4 q2 11 rfl rfl) (Tropic.Op.subRow q4 q2 (hlog (Cloud 640000000)))
                                                     have q22 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 q18 _ _ (@Tropic.spot_intro q4 q18 9 _ 11 rfl rfl) q6 _ (@Tropic.spot_intro q4 q18 3 q6 11 rfl rfl) _ _ q20
                                                       (@Tropic.Op.subRow q4 _ q6))
                                                     have q23 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q21) _ q22
                                                     have q30 := Tropic.spot_intro q4 q18 9 (Tropic.Op.sub q4 (hlog (Cloud 640000000)) q6) 11 rfl rfl
                                                     have q31 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ q6) (@hlog_Cloud _))
                                                     have q38 := fun (q36 : Tropic.Good q4 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q4 true true q6) (Tropic.Op.ltNot q4 q11 q6) (@And.left _ _ (@Slack_growth _))
                                                       (Tropic.Step.of_zero q4 q6 true q36)
                                                     let q39 := Tropic.Step.two q4
                                                     have q40 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q18 1 q7 11 rfl rfl)
                                                     have q41 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q4 q5 q10) _ (Tropic.Mag.negUnit _ _ _ q40)
                                                     have q42 := Tropic.spot_intro q4 q18 2 (Scale.v U) 11 rfl rfl
                                                     have q44 := Tropic.Mag.ofUnit _ _ q5 _ (Tropic.Mag.negUnit _ _ _ q40)
                                                     have q47 := fun (q45 : Tropic.Good q4 false false q16) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q45)
                                                     have q54 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 q5 q10)
                                                     have q57 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzPlus q4 q18 _ (@Tropic.Lin.rscale q4 q18 _ _ (@Tropic.spot_intro q4 q18 10 _ 11 rfl rfl) q7 _
                                                       (Tropic.spot_intro q4 q18 1 q7 11 rfl rfl) 1 2 (@Tropic.Op.castRow q4 2)) _ (@Tropic.Lin.radd q4 q18 _ _ (@Tropic.spot_intro q4 q18 11 _ 11 rfl rfl) _ _ q42 _ _
                                                       (@Tropic.spot_intro q4 q18 10 _ 11 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
                                                     have q58 := Tropic.spot_intro q4 q18 11 (Tropic.Op.sub q4 2 (Scale.v U)) 11 rfl rfl
                                                     have q59 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 (Scale.v U))) (Tropic.Op.leSub q4 2 (Scale.v U)) (Scale.two_le (QS 200000000))
                                                     have q62 := fun (q56 : ¬Tropic.Promo q4 true q7 (Scale.v U)) => have q60 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
                                                       (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q42 q56) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 11))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q58 q59) :);
                                                       (Tropic.Lin.finish q4 q18 true q7 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q4 q18 1 q7 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                          (Tropic.Pack.spot (Nat.pow 11 11)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                          (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 11))))) (Tropic.Lin.plus _ _ _ _ _ q57 _ q60) 1 (@Tropic.checked q4 q18 _ 11 rfl rfl) (Tropic.Step.pos_one q4) :)
                                                     have q63 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q62)
                                                     have q64 := Tropic.Mag.weak _ _ _ _ _ _ q42 _ _ (Tropic.spot_intro q4 q18 1 q7 11 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q39 _ _ q63 q14)
                                                       (@Tropic.Mag.rightMark q4 _ q5 q10 (@Tropic.Mag.rootMark q4 _))
                                                     have q70 := @Nat.le_of_ble_eq_true (Nat.succ 200000000) 509999999 rfl
                                                     have q71 := @Iff.mp _ (¬Tropic.Cmp q4 q10 q5 q7) (@Iff.refl _) (Q_gap q70)
                                                     have q72 := Tropic.Mag.weak _ _ _ q39 _ _ (Tropic.spot_intro q4 q18 5 q5 11 rfl rfl) _ _ (@Tropic.spot_intro q4 q18 6 _ 11 rfl rfl) (Tropic.Step.cost_lb q4 q5)
                                                       (Tropic.Step.cmp_z _ _ _ _ q71) q54
                                                     have q73 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 q18 _ q5 _ (@Tropic.spot_intro q4 q18 6 _ 11 rfl rfl) (@Tropic.Mag.leftMark q4 _ q5 q10 (@Tropic.Mag.rootMark q4 _))) _ q72
                                                     have q74 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q18 _ _ q40) _ q73
                                                     have q75 := Tropic.checked q4 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 11 5))))))) 11 rfl rfl
                                                     have q76 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q18 1 q7 11 rfl rfl) _ _ (Tropic.spot_intro q4 q18 5 q5 11 rfl rfl) q71 q14 _ q74 q75
                                                     have q78 := fun (q1 : ¬q2 ≤ hlog (Cloud 640000000)) => have q28 := (fun (q26 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 q2 (hlog (Cloud 640000000)))) => q1 (@Iff.mpr _ _
                                                       (@Tropic.Op.leSub q4 q2 _) (@Tropic.Step.sign_cover q4 _ q26)) :); have q29 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q19 (Classical.byContradiction q28) :);
                                                       have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 7)) q29 (Tropic.Pack.spot (Nat.pow 11 9)) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q30 q31) :); have q34 := (fun
                                                       (q15 : ¬Tropic.Promo q4 true q6 q2) => have q24 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q18 4 q2 11 rfl rfl) q15 :); have q25 := (Tropic.Lin.plus _ _ _ _ _
                                                       (Tropic.Lin.ofZero _ _ true q6 _ q23) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q24 :); (Tropic.Lin.finish q4 q18 true q6 true (Tropic.Pack.spot (Nat.pow 11 3))
                                                       (@Tropic.spot_intro q4 _ 3 q6 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7))
                                                       (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 9))
                                                       (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                       (Nat.pow 11 7)) (Tropic.Pack.spot (Nat.pow 11 9)))) (Tropic.Lin.plus _ _ _ _ _ q25 _ q32) 0 (@Tropic.checked q4 q18 _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 q11 q6)
                                                       (@And.left _ _ (@Slack_growth _))) :) :); have q35 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q34) :); have q51 := (Tropic.Mag.weak _ _ _ q39 _ _
                                                       (Tropic.spot_intro q4 q18 3 q6 11 rfl rfl) _ _ (Tropic.spot_intro q4 q18 4 q2 11 rfl rfl) q35 q38 (Tropic.Mag.twoMark q4 q5) :); have q53 := (fun (q43 : Tropic.Cmp q4 q39 q16 q7) =>
                                                       have q48 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q18 0 q16 11 rfl rfl) _ _ (Tropic.spot_intro q4 q18 1 q7 11 rfl rfl) q43 q47 (Tropic.Mag.twoMark q4 q5) :);
                                                       have q49 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q18 0 q16 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q44 _ q48) (@Tropic.checked q4 q18 _ 11 rfl rfl) :);
                                                       have q50 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q18 4 q2 11 rfl rfl) _ _ (Tropic.spot_intro q4 q18 1 q7 11 rfl rfl) (StageLimits.log_dg (size z))
                                                       (Tropic.Step.cmp_link _ q39 _ _ q35 q38) q49 :); have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q18 1 q7 11 rfl rfl) _ _
                                                       (Tropic.spot_intro q4 q18 3 q6 11 rfl rfl) q8 q14 _ (Tropic.Mag.plus _ _ _ _ q50 _ q51) (@Tropic.checked q4 q18 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q52 :) :);
                                                       have q55 := (Tropic.Mag.weak _ _ _ q39 _ _ (Tropic.spot_intro q4 q18 0 q16 11 rfl rfl) _ _ q42 (Tropic.Step.cost_ub _ _ q53) q47 q54 :); have q65 := (Tropic.Mag.plus _ _ _ _ q41 _
                                                       (Tropic.Mag.plus _ _ _ _ q55 _ q64) :); have q66 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q18 0 q16 11 rfl rfl) _ q65 (@Tropic.checked q4 q18 _ 11 rfl rfl) :);
                                                       have q67 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q18 4 q2 11 rfl rfl) _ _ (Tropic.spot_intro q4 q18 1 q7 11 rfl rfl) (StageLimits.log_dg (size z))
                                                       (Tropic.Step.cmp_link _ q39 _ _ q35 q38) q66 :); have q68 := (Tropic.Mag.plus _ _ _ _ q67 _ (@Tropic.Mag.weak q4 q18 _ q39 q6 _ (Tropic.spot_intro q4 q18 3 q6 11 rfl rfl) q2 _
                                                       (Tropic.spot_intro q4 q18 4 q2 11 rfl rfl) q35 q38 q54) :); have q69 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) _ _
                                                       (@Tropic.spot_intro _ _ 3 _ 11 rfl rfl) q8 q14 _ q68 (@Tropic.checked q4 q18 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q69 q76) :)
                                                     exact Classical.byContradiction q78)
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q3 : (Cash.Proof.Setup (Obj.El (fixed ℝ))) := { f := instFieldHy, o := instLinearOrderHy, h := q2 }
   have q4 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.azl _ _ _)) (@Cash.Proof.azr _ _ _))
     (Cloud_pos 640000000)
   have q5 := @Cash.Proof.normAtom (Obj.El (fixed ℝ)) q3 (NF.dg z.k)
   have q6 := @Cash.Proof.normAtom (Obj.El (fixed ℝ)) q3 (Cloud 640000000)
   have q7 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) q3 (Cash.Proof.pre (Cloud 640000000) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q8 := @Cash.Proof.aj (Obj.El (fixed ℝ)) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (NF.dg z.k) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cloud 640000000) 1 Cash.Proof.eps))
   have q9 := Cash.Proof.normSub _ _ _ _ _ q5 (Cash.Proof.normNeg _ _ _ q6 q7) q8
   have q11 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) q3 (Cash.Proof.pre (Cloud 640000000) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q12 := @Cash.Proof.azl (Obj.El (fixed ℝ)) q3 Cash.Proof.z
   have q13 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) q3 (Cash.Proof.pre (NF.dg z.k) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q15 := @Cash.Proof.normAtom (Obj.El (fixed ℝ)) q3 (hlog (Cloud 640000000))
   have q16 := @Cash.Proof.normAtom (Obj.El (fixed ℝ)) q3 (hlog (NF.dg z.k))
   have q17 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) q3 (Cash.Proof.pre (hlog (NF.dg z.k)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q18 := @Cash.Proof.ajs (Obj.El (fixed ℝ)) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (hlog (Cloud 640000000)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (hlog (NF.dg z.k)) 1 Cash.Proof.eps))
   have q19 := Cash.Proof.normSub _ _ _ _ _ q15 (Cash.Proof.normNeg _ _ _ q16 q17) q18
   have q20 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q19 this
   have q21 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) q3 (Cash.Proof.pre (hlog (NF.dg z.k)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q22 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) q3 (Cash.Proof.pre (hlog (Cloud 640000000)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q23 := Cash.L.negD _ _ 5 (Cash.Proof.both _ _ _ _ _ _ _ q21 q22 q12) (Cash.L.packD _ _ q20)
   have q24 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) q3 (Cash.Proof.pre (hlog (Cloud 640000000)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q25 := Cash.L.negD _ _ 6 (Cash.Proof.both _ _ _ _ _ _ _ q17 q24 q12) q23
   have q27 := fun (q1 : ¬NF.dg z.k ≤ Cloud 640000000) => have q10 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q9 (Cash.Proof.negLE _ _ _ q1) :); have q14 := (Cash.L.negD _ _ 1 (Cash.Proof.both _ _ _ _ _ _ _ q13 q11 q12)
     (Cash.L.packD _ _ q10) :); (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkGiven _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normAtom _ _ _)) (@Cash.L.linkGiven _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _)
                                   (@Cash.Proof.normAtom _ _ _)) (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azl _ _ _)) (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl)
                                   (@Cash.Proof.azl _ _ _)) 1 _ 2 5 (Cash.L.packD _ _ q4) (@Cash.L.topD _ _ _) q14 q25 rfl :)
   exact Classical.byContradiction q27)

def padCard : ℝˢ :=
  Transfer.Prog.read ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × StationField) (fun ρ => ℝ) (fun ρ => Nat.cast (Nat.card (Fin (delta% (delta% (delta% ρ.1).1).2) × (delta% (delta% ρ.1).2) × Arch (delta% ρ.2).K))) (Transfer.Prog.push
    ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty
    (EjN 14)) (delta% z.toStageData.6)) (delta% z.toStageData.1)) (fixed ℝ) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q18 := fun (q1 : ShelfModel.Stage) => have q16 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 z.L q2) => have q14 := (fun (q4 : ShelfModel.Sample → StationField) (q5 : Rep q1 z.k q4) => have q12 := (fun
         (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 (EjN 14) q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (EjN 14) _ q6 (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ =>
         Type) (GermKit.U.standard Type) _ z.L _ q2 q8 q3 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q4 q9 q5 :); have q11 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast
         (Nat.card (Fin ρ.1.1.2 × ρ.1.2 × Arch ρ.2.K))) _ (fixed ℝ) _ q10 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q12 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q16 :)
       exact Transfer.doneClose _ _ q18))

theorem pad_capacity : z.padCard ≤ Cloud 630000000 := by
  have e : z.padCard = padCount * (hcard z.L * z.k.dg) := by
    unfold padCard
    (suffices q0 : ∀ (capture : ℕ) (capture_1 : Type) (capture_2 : StationField), Nat.cast (Nat.card (Fin capture × capture_1 × Arch capture_2.K)) = Nat.cast capture * HMul.hMul (α := ℝ) (Nat.cast (Nat.card capture_1)) (Nat.cast
       (Module.finrank ℚ capture_2.K)) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q6 := z.L
        let q9 := z.k
        have q27 := fun (q10 : ShelfModel.Stage) => have q25 := (fun (q11 : ShelfModel.Sample → Type) (q12 : Rep q10 q6 q11) => have q23 := (fun (q13 : ShelfModel.Sample → StationField) (q14 : Rep q10 q9 q13) => have q21 := (fun
          (q15 : ShelfModel.Sample → ℕ) (q16 : Rep q10 (EjN 14) q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (EjN 14) _ q15 (@Transfer.Prog.models_empty q10) q16 :); have q18 := (Transfer.Prog.models_push _
          (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ q11 q17 q12 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q13 q18 q14 :); have q20 := (Transfer.Prog.fits _ (fun ρ => ℝ)
          (fun ρ => Nat.cast (Nat.card (Fin ρ.1.1.2 × ρ.1.2 × Arch ρ.2.K))) _ (fixed ℝ) _ q19 (@Transfer.tr_std q10 Type ℝ) :); (Transfer.doneBase q10 _ q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 Type ℕ) q21 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 (Type 1) StationField) q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 (Type 1) Type) q25 :)
        let q32 := hcard q6
        let q33 : (Hy ℝ) := hnatCast q32
        let q34 := NF.dg q9
        let q35 := q33 * q34
        have q36 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast padCount) q35
        have q60 := fun (q1 : ShelfModel.Stage) => have q58 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (EjN 14) q2) => have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (EjN 14) _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ padCount _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _
          (@hnatCast._proof_1 ℝ Real.instNatCast padCount) _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast padCount) _ (fun i => Nat.cast (q2 i)) (@Transfer.Prog.models_empty q1) q38 :);
          have q56 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 q6 q4) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ q4 q28 q5 :); have q40 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) (GermKit.U.standard Type) _ q6 _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 q6) _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q32 _
          (fun i => Nat.card (q4 i)) (@Transfer.Prog.models_empty q1) q41 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q32) _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
          (fixed ℝ) _ q33 _ (fun i => Nat.cast (Nat.card (q4 i))) (@Transfer.Prog.models_empty q1) q43 :); have q54 := (fun (q7 : ShelfModel.Sample → StationField) (q8 : Rep q1 q9 q7) => have q30 := (Transfer.Prog.models_push _ (fun ρ =>
          StationField) (fixed StationField) _ z.k _ q7 q29 q8 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q27) _ q30 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => StationField)
          (fixed StationField) _ q9 _ q7 (@Transfer.Prog.models_empty q1) q8 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.dg._proof_1 q9) _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q34 _ (fun i =>
          Nat.cast (Module.finrank ℚ (q7 i).K)) q44 q46 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q33 q34) _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q35 _
          (fun i => Nat.cast (Nat.card (q4 i)) * Nat.cast (Module.finrank ℚ (q7 i).K)) q39 q48 :); have q50 := (Transfer.tr_eq _ _ _ _ _ _ q31 (Transfer.Prog.rep_read _ _ _ _ _ q36 _ q49) :); have q52 := (fun (q51 : ShelfModel.Sample) => q0
          (q2 q51) (q4 q51) (q7 q51) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q50 q52) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q54 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q1 (Type 1) Type) q56 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q58 :)
        exact Transfer.doneClose _ _ q60); intro capture capture capture)
    simp only [Nat.card_prod,Nat.card_fin,Nat.cast_mul]
    rw [Nat.card_eq_fintype_card (α := Arch _), NumberField.Embeddings.card]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Cloud 630000000
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Q 300000000
   let q7 := Tropic.Step.zero q5
   have q9 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 q7 q6) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q6 true q3)
   let q10 := Tropic.Step.one q5
   have q11 := Tropic.Step.cmp_link q5 (Scale.v R) q6 q10 (@And.right _ _ (@QS_cmp _)) q9
   let q13 : (Hy ℝ) := hnatCast (hcard z.L)
   let q14 := NF.dg z.k
   let q15 := q13 * q14
   let q17 : (Hy ℝ) := hnatCast padCount
   let q18 := q17 * q15
   let q19 := Cloud 640000000
   let q20 : (Tropic.Basis q5) := { base := 27, env := Tropic.fork q5 10 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => q13) (Tropic.fork q5 3 (fun h => q14) fun h => q15)))
                                      (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => q17) (Tropic.fork q5 6 (fun h => q18) fun h => Tropic.Step.cost q5 (Ej 14))) (Tropic.fork q5 8 (fun h => Ej 14) (Tropic.fork q5 9 (fun h =>
                                      Tropic.Step.cost q5 q19) fun h => q19)))) (Tropic.fork q5 16 (Tropic.fork q5 13 (Tropic.fork q5 11 (fun h => Q 510000001) (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 (Q 510000001)) fun h =>
     Q 1000000000)) (Tropic.fork q5 14 (fun h => Tropic.Step.cost q5 (Q 1000000000)) (Tropic.fork q5 15 (fun h => Q 1000000000000) fun h => Tropic.Step.cost q5 (Q 1000000000000)))) (Tropic.fork q5 19 (Tropic.fork q5 17 (fun h =>
     Tropic.Op.sub q5 (padCard z) q2) (Tropic.fork q5 18 (fun h => padCard z) fun h => Tropic.Op.sub q5 (padCard z) q18)) (Tropic.fork q5 20 (fun h => Tropic.Op.sub q5 q17 (Ej 14)) (Tropic.fork q5 21 (fun h => Tropic.Op.sub q5 q14 q19)
     fun h => Tropic.Op.sub q5 q13 q19)))) }
   have q21 := Tropic.spot_intro q5 q20 17 (Tropic.Op.sub q5 (padCard z) q2) 27 rfl rfl
   have q22 := Tropic.spot_intro q5 q20 18 (padCard z) 27 rfl rfl
   have q23 := Tropic.Lin.radd _ _ _ _ q21 _ _ (Tropic.spot_intro q5 q20 1 q2 27 rfl rfl) _ _ q22 (Tropic.Op.subRow q5 (padCard z) q2)
   have q24 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q5 q20 19 _ 27 rfl rfl) _ _ (Tropic.spot_intro q5 q20 6 q18 27 rfl rfl) _ _ q22 (Tropic.Op.subRow q5 (padCard z) q18)
   have q25 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q23) _ q24
   have q32 := Tropic.spot_intro q5 q20 19 (Tropic.Op.sub q5 (padCard z) q18) 27 rfl rfl
   have q33 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ q18) e)
   have q38 := @Nat.le_of_ble_eq_true (Nat.succ 630000000) 640000000 rfl
   have q39 := @Iff.mp _ (¬Tropic.Cmp q5 q19 q2 q10) (@Iff.refl _) (Cloud_gap q38)
   let q40 := Tropic.Step.two q5
   have q46 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q19 (Ej 14)) (Q 510000001)) (Q 1000000000)) (Q 1000000000000))
   have q47 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q46)
   have q48 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q47)
   have q49 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q20 7 _ 27 rfl rfl) q48
   have q50 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 14 rfl)
   have q51 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 0) (Ej 14) q10) (@Iff.refl _) q50
   have q52 := Tropic.spot_intro q5 q20 7 (Tropic.Step.cost q5 (Ej 14)) 27 rfl rfl
   have q53 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q19 (Ej 14)) (Q 510000001)) (Q 1000000000)) (Q 1000000000000))
   have q54 := Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q5 q20 8 (Ej 14) 27 rfl rfl) _ _ q52 (Tropic.Step.cost_lb q5 (Ej 14)) (Tropic.Step.cmp_z _ _ _ _ q51) q53
   have q58 := fun (q56 : Tropic.Good q5 false false q19) => @Iff.mp (0 < q19) (¬Tropic.Good q5 true true q19) (Tropic.Op.ltNot q5 q7 q19) (@And.left _ _ (@Cloud_growth _)) (Tropic.Step.of_zero q5 q19 true q56)
   have q59 := Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q5 q20 10 q19 27 rfl rfl) _ _ (@Tropic.spot_intro q5 q20 9 _ 27 rfl rfl) (Tropic.Step.cost_lb q5 q19) q58 q53
   have q64 := Tropic.spot_intro q5 q20 20 (Tropic.Op.sub q5 q17 (Ej 14)) 27 rfl rfl
   have q65 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q17 _) (@EjN_cast _))
   have q80 := Tropic.spot_intro q5 q20 21 (Tropic.Op.sub q5 q14 q19) 27 rfl rfl
   have q81 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q14 q19)) (Tropic.Op.leSub q5 q14 q19) (degree z)
   have q98 := And.left (@And.right _ _ (@And.right _ _ (@facts z)))
   have q99 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q13 q19)) (Tropic.Op.leSub q5 q13 q19) q98
   have q100 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (@Tropic.spot_intro q5 q20 22 _ 27 rfl rfl) q99
   have q117 := Tropic.checked q5 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 27 0)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 27 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) 2) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10)))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))))))) 27 rfl rfl
   have q119 := Tropic.spot_intro q5 q20 11 (Q 510000001) 27 rfl rfl
   have q120 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 14) (Q 510000001) q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Ej_trigger _)))
   have q121 := @Nat.le_of_ble_eq_true (Nat.succ 510000000) 510000001 rfl
   have q122 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 510000000) (Q 510000001) q10) (@Iff.refl _) (Q_gap q121)
   have q123 := Tropic.Mag.weak _ _ _ q40 _ _ q119 _ _ (@Tropic.spot_intro q5 q20 12 _ 27 rfl rfl) (Tropic.Step.cost_lb q5 (Q 510000001)) (Tropic.Step.cmp_z _ _ _ _ q122) q53
   have q124 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q20 _ _ _ (@Tropic.spot_intro q5 q20 12 _ 27 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ q47)) _ q123
   have q125 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q20 _ _ (@Tropic.Mag.ofOne q5 q20 _ (Tropic.spot_intro q5 q20 0 q10 27 rfl rfl))) _ q124
   have q126 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q20 0 q10 27 rfl rfl) _ _ q119 q120 q11 _ q125 (@Tropic.checked q5 q20 _ 27 rfl rfl)
   have q127 := Tropic.spot_intro q5 q20 13 (Q 1000000000) 27 rfl rfl
   have q128 := @Nat.le_of_ble_eq_true (Nat.succ 510000001) 1000000000 rfl
   have q129 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 510000001) (Q 1000000000) q10) (@Iff.refl _) (Q_gap q128)
   have q130 := Tropic.Mag.weak _ _ _ q40 _ _ q127 _ _ (@Tropic.spot_intro q5 q20 14 _ 27 rfl rfl) (Tropic.Step.cost_lb q5 (Q 1000000000)) (Tropic.Step.cmp_z _ _ _ _ q129) q53
   have q131 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q20 _ _ _ (@Tropic.spot_intro q5 q20 14 _ 27 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q46))) _ q130
   have q132 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q20 _ _ (@Tropic.Mag.ofOne q5 q20 _ (Tropic.spot_intro q5 q20 0 q10 27 rfl rfl))) _ q131
   have q133 := Tropic.checked q5 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 14))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13))))))) 27 rfl rfl
   have q134 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q20 0 q10 27 rfl rfl) _ _ q127 q129 q11 _ q132 q133
   have q136 := Tropic.spot_intro q5 q20 15 (Q 1000000000000) 27 rfl rfl
   have q137 := @Nat.le_of_ble_eq_true (Nat.succ 1000000000) 1000000000000 rfl
   have q138 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 1000000000) (Q 1000000000000) q10) (@Iff.refl _) (Q_gap q137)
   have q139 := Tropic.Mag.weak _ _ _ q40 _ _ q136 _ _ (@Tropic.spot_intro q5 q20 16 _ 27 rfl rfl) (Tropic.Step.cost_lb q5 (Q 1000000000000)) (Tropic.Step.cmp_z _ _ _ _ q138) q53
   have q140 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q20 _ _ _ (@Tropic.spot_intro q5 q20 16 _ 27 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ q46)) _ q139
   have q141 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q20 _ _ (@Tropic.Mag.ofOne q5 q20 _ (Tropic.spot_intro q5 q20 0 q10 27 rfl rfl))) _ q140
   have q142 := Tropic.checked q5 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 16))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15))))))) 27 rfl rfl
   have q143 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q20 0 q10 27 rfl rfl) _ _ q136 q138 q11 _ q141 q142
   have q144 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 1000000000000) q19 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Cloud_growth _)))
   have q145 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q20 _ _ (@Tropic.Mag.ofOne q5 q20 _ (Tropic.spot_intro q5 q20 0 q10 27 rfl rfl))) _ (@Tropic.Mag.plus q5 q20 _ _ (@Tropic.Mag.marked q5 q20 _ q19 _
     (@Tropic.spot_intro q5 q20 9 _ 27 rfl rfl) (@Tropic.Mag.leftMark q5 _ q19 _ (Tropic.Mag.leftMark _ _ _ _ q47))) _ q59)
   have q146 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q20 0 q10 27 rfl rfl) _ _ (Tropic.spot_intro q5 q20 10 q19 27 rfl rfl) q144 q11 _ q145 (@Tropic.checked q5 q20 _ 27 rfl rfl)
   have q148 := fun (q1 : ¬padCard z ≤ q2) => have q28 := (fun (q26 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 (padCard z) q2)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 _ q2) (@Tropic.Step.sign_cover q5 _ q26)) :);
     have q29 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q21 (Classical.byContradiction q28) :); have q30 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q2 _ q25) (Tropic.Pack.spot (Nat.pow 27 17)) q29 :); have q36 := (fun
     (q16 : ¬Tropic.Promo q5 true q2 q18) => have q31 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q20 6 q18 27 rfl rfl) q16 :); have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))) q31
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 19))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q32 q33) :); (Tropic.Lin.finish q5 q20 true q2 true (Tropic.Pack.spot (Nat.pow 27 1)) (@Tropic.spot_intro q5 _ 1 q2 27 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 17)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 18))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 19)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 18))))) (Tropic.Pack.spot (Nat.pow 27 17))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 19))))) (Tropic.Lin.plus _ _ _ _ _ q30 _ q34) 0 (@Tropic.checked q5 q20 _ 27 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q5 q7 q2) (@And.left _ _ (@Cloud_growth _))) :) :);
     have q37 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q36) :); have q42 := (fun (q12 : Tropic.Good q5 false false q15) => Tropic.Step.cmp_link _ q40 _ _ q37 (Tropic.Step.cmp_z _ _ _ _ q39)
     (Tropic.Step.prod_right q5 q17 q15 q18 rfl q12) :); have q43 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q5 q20 2 q13 27 rfl rfl) _ _ (Tropic.spot_intro q5 q20 3 q14 27 rfl rfl) _ _ (Tropic.spot_intro q5 q20 4 q15 27 rfl rfl)
     (@Eq.refl (Obj.El (fixed ℝ)) q15) q42 :); have q44 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q19 (Ej 14)) (Q 510000001)) (Q 1000000000)) (Q 1000000000000)) _ q43 :);
     have q45 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q10 27 rfl rfl))) _ q44 :); have q55 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q20 _ _
     (@Tropic.Mag.ofMul q5 q20 q17 _ (@Tropic.spot_intro q5 q20 5 q17 27 rfl rfl) q15 _ (Tropic.spot_intro q5 q20 4 q15 27 rfl rfl) q18 _ (Tropic.spot_intro q5 q20 6 q18 27 rfl rfl) rfl (@Tropic.Step.cmp_link q5 q40 q2 q18 q37
     (Tropic.Step.cmp_z _ _ _ _ q39)))) _ (Tropic.Mag.plus _ _ _ _ q49 _ q54) :); have q60 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q59 2) _ (@Tropic.Mag.weak q5 q20 _ q40 q2 _ (Tropic.spot_intro q5 q20 1 q2 27 rfl rfl) q18 _
     (Tropic.spot_intro q5 q20 6 q18 27 rfl rfl) q37 (Tropic.Step.cmp_z _ _ _ _ q39) q53) :); have q61 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 q20 _ _ (@Tropic.Mag.marked q5 q20 _ q19 _ (@Tropic.spot_intro q5 q20 9 _ 27 rfl rfl)
     (@Tropic.Mag.leftMark q5 _ q19 _ (Tropic.Mag.leftMark _ _ _ _ q47))) 2) _ q60 :); have q71 := (fun (q68 : Tropic.Good q5 true true q17) => have q69 := (Tropic.Step.sign_zero q5 q17 (trop_hnatCast (EjN 14)) q68 :);
     (Tropic.Step.cmp_link _ q40 _ _ q37 (Tropic.Step.cmp_z _ _ _ _ q39) (Tropic.Step.prod_left q5 q17 q15 q18 rfl q69) :) :); have q73 := (fun (q62 : ¬Tropic.Cmp q5 q40 q17 (Ej 14)) => have q63 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q5 q20 8 (Ej 14) 27 rfl rfl) q62 :); have q66 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))) q63 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 20)))
     (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q64 q65) :); have q67 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q20 _ q17 _ (@Tropic.Lin.radd q5 q20 _ _ (@Tropic.spot_intro q5 q20 20 _ 27 rfl rfl) _ _ (Tropic.spot_intro q5 q20 8
     (Ej 14) 27 rfl rfl) q17 _ (Tropic.spot_intro q5 q20 5 q17 27 rfl rfl) (@Tropic.Op.subRow q5 q17 _))) _ q66 :); (Tropic.Lin.finish q5 q20 true q17 true (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.spot_intro q5 q20 5 q17 27 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 20)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 20))))) q67 0 (@Tropic.checked q5 q20 _ 27 rfl rfl) q71 :) :); have q76 := (fun (q74 : Tropic.Good q5 false false q17) => Tropic.Step.cmp_link _ q40 _ _ q37
     (Tropic.Step.cmp_z _ _ _ _ q39) (Tropic.Step.prod_left q5 q17 q15 q18 rfl q74) :); have q77 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q20 5 q17 27 rfl rfl) _ _ (Tropic.spot_intro q5 q20 8 (Ej 14) 27 rfl rfl)
     (Classical.byContradiction q73) q76 q53 :); have q88 := (fun (q84 : Tropic.Good q5 true true q14) => have q85 := (Tropic.Step.prod_sign q5 q13 q14 q15 rfl false true (trop_hnatCast (hcard z.L)) q84 :);
     have q86 := (Tropic.Step.prod_sign q5 q17 q15 q18 rfl false true (trop_hnatCast (EjN 14)) q85 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q36) q86 :) :); have q90 := (fun (q78 : ¬Tropic.Cmp q5 q40 q14 q19) =>
     have q79 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q20 10 q19 27 rfl rfl) q78 :); have q82 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))) q79 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 21))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q80 q81) :); have q83 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q20 _ q14 _ (@Tropic.Lin.radd q5 q20 _ _ (@Tropic.spot_intro q5 q20 21 _ 27 rfl rfl) q19 _
     (Tropic.spot_intro q5 q20 10 q19 27 rfl rfl) q14 _ (Tropic.spot_intro q5 q20 3 q14 27 rfl rfl) (@Tropic.Op.subRow q5 q14 q19))) _ q82 :); (Tropic.Lin.finish q5 q20 true q14 true (Tropic.Pack.spot (Nat.pow 27 3))
     (Tropic.spot_intro q5 q20 3 q14 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 21)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 21))))) q83 0 (@Tropic.checked q5 q20 _ 27 rfl rfl) q88 :) :); have q94 := (fun
     (q91 : Tropic.Good q5 false false q14) => have q92 := (Tropic.Step.prod_right q5 q17 q15 q18 rfl (Tropic.Step.prod_right q5 q13 q14 q15 rfl q91) :); (Tropic.Step.cmp_link _ q40 _ _ q37 (Tropic.Step.cmp_z _ _ _ _ q39) q92 :) :);
     have q95 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q20 3 q14 27 rfl rfl) _ _ (Tropic.spot_intro q5 q20 10 q19 27 rfl rfl) (Classical.byContradiction q90) q94 q53 :); have q107 := (fun
     (q103 : Tropic.Good q5 true true q13) => have q104 := (Tropic.Step.sign_zero q5 q13 (trop_hnatCast (hcard z.L)) q103 :); have q105 := (Tropic.Step.prod_right q5 q17 q15 q18 rfl (Tropic.Step.prod_left q5 q13 q14 q15 rfl q104) :);
     (Tropic.Step.cmp_link _ q40 _ _ q37 (Tropic.Step.cmp_z _ _ _ _ q39) q105 :) :); have q109 := (fun (q96 : ¬Tropic.Cmp q5 q40 q13 q19) => have q97 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q5 q20 10 q19 27 rfl rfl) q96 :); have q101 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))) q97 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 22))) q100 :);
     have q102 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q20 _ q13 _ (@Tropic.Lin.radd q5 q20 _ _ (@Tropic.spot_intro q5 q20 22 _ 27 rfl rfl) q19 _ (Tropic.spot_intro q5 q20 10 q19 27 rfl rfl) q13 _
     (Tropic.spot_intro q5 q20 2 q13 27 rfl rfl) (@Tropic.Op.subRow q5 q13 q19))) _ q101 :); (Tropic.Lin.finish q5 q20 true q13 true (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.spot_intro q5 q20 2 q13 27 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 22)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 22))))) q102 0 (@Tropic.checked q5 q20 _ 27 rfl rfl) q107 :) :); have q113 := (fun (q110 : Tropic.Good q5 false false q13) => have q111 := (Tropic.Step.prod_right q5 q17 q15 q18 rfl
     (Tropic.Step.prod_left q5 q13 q14 q15 rfl q110) :); (Tropic.Step.cmp_link _ q40 _ _ q37 (Tropic.Step.cmp_z _ _ _ _ q39) q111 :) :); have q114 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q20 2 q13 27 rfl rfl) _ _
     (Tropic.spot_intro q5 q20 10 q19 27 rfl rfl) (Classical.byContradiction q109) q113 q53 :); have q115 := (Tropic.Mag.plus _ _ _ _ q77 _ (Tropic.Mag.plus _ _ _ _ q95 _ q114) :); have q116 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q45 _ q55) _ (Tropic.Mag.plus _ _ _ _ q61 _ q115) :); have q118 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q20 0 q10 27 rfl rfl) _ _
     (Tropic.spot_intro q5 q20 1 q2 27 rfl rfl) q39 q11 _ q116 q117 :); have q135 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q118 q126) q134 :); have q147 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q135 q143) q146 :); (Tropic.Mag.finish _ _ q147 :)
   exact Classical.byContradiction q148)

theorem place_capacity :
    (HFinset.card z.primes : ℝˢ) * z.k.dg ≤ Cloud 630000000 := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := NF.dg z.k
   let q3 := hnatCast (HFinset.card z.primes) * q2
   let q4 := Cloud 630000000
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   let q8 := Q 200000000
   let q9 := Tropic.Step.zero q7
   have q11 := fun (q5 : Tropic.Good q7 false false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q7 true true q8) (Tropic.Op.ltNot q7 q9 q8) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q7 q8 true q5)
   let q12 := Tropic.Step.one q7
   have q13 := Tropic.Step.cmp_link q7 (Scale.v U) q8 q12 (@And.right _ _ (@QS_cmp _)) q11
   let q15 := Tropic.Step.cost q7 (Scale.v U)
   let q16 := Cloud 640000000
   have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q18 : (Tropic.Basis q7) := { base := 15, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q15) fun h => q12) (Tropic.fork q7 2 (fun h => Scale.v U) fun h => q4)) (Tropic.fork q7 5
                                      (Tropic.fork q7 4 (fun h => hnatCast (HFinset.card z.primes)) fun h => q2) (Tropic.fork q7 6 (fun h => q3) fun h => Tropic.Step.cost q7 q16))) (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8
     (fun h => q16) fun h => Q 1000000000000) (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 (Q 1000000000000)) fun h => q8)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => 2) fun h => Tropic.Op.sub q7 2 (Scale.v U)) (Tropic.fork q7 14
     (fun h => Tropic.Op.sub q7 q3 q4) fun h => Tropic.Op.sub q7 q2 q16))) }
   have q19 := Tropic.spot_intro q7 q18 14 (Tropic.Op.sub q7 q3 q4) 15 rfl rfl
   have q20 := Tropic.Lin.radd _ _ _ _ q19 _ _ (Tropic.spot_intro q7 q18 3 q4 15 rfl rfl) _ _ (Tropic.spot_intro q7 q18 6 q3 15 rfl rfl) (Tropic.Op.subRow q7 q3 q4)
   have q21 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzNeg _ _ _ q20)
   have q31 := @Nat.le_of_ble_eq_true (Nat.succ 630000000) 640000000 rfl
   have q32 := @Iff.mp _ (¬Tropic.Cmp q7 q16 q4 q12) (@Iff.refl _) (Cloud_gap q31)
   let q33 := Tropic.Step.two q7
   have q35 := Tropic.spot_intro q7 q18 4 (hnatCast (HFinset.card z.primes)) 15 rfl rfl
   let q37 := Tropic.Mag.join q7 (Tropic.Mag.join q7 q16 q8) (Q 1000000000000)
   have q41 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q18 1 q12 15 rfl rfl)
   have q42 := Tropic.Mag.ofUnit _ _ q37 _ (Tropic.Mag.negUnit _ _ _ q41)
   have q43 := Tropic.spot_intro q7 q18 2 (Scale.v U) 15 rfl rfl
   have q45 := Tropic.Mag.ofUnit _ _ q33 _ (Tropic.Mag.negUnit _ _ _ q41)
   have q48 := fun (q46 : Tropic.Good q7 false false q15) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q46)
   have q52 := @Iff.mp _ (¬Tropic.Cmp q7 q33 q8 q12) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q53 := Tropic.checked q7 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 15 11))))) 15 rfl rfl
   have q55 := fun (q44 : Tropic.Cmp q7 q33 q15 q12) => have q49 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q18 0 q15 15 rfl rfl) _ _ (Tropic.spot_intro q7 q18 1 q12 15 rfl rfl) q44 q48 (Tropic.Mag.rootMark q7 q33) :);
     have q50 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q18 0 q15 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q45 _ q49) (@Tropic.checked q7 q18 _ 15 rfl rfl) :); have q51 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q7 q18 11 q8 15 rfl rfl) _ _ (Tropic.spot_intro q7 q18 1 q12 15 rfl rfl) (@And.right _ _ (@QS_cmp _)) q11 q50 :); have q54 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q18 1 q12 15 rfl rfl) _ _
     (Tropic.spot_intro q7 q18 11 q8 15 rfl rfl) q52 q13 _ q51 q53 :); (Tropic.Mag.finish _ _ q54 :)
   have q56 := Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q7 q18 0 q15 15 rfl rfl) _ _ q43 (Tropic.Step.cost_ub _ _ q55) q48 (Tropic.Mag.twoMark q7 q37)
   have q58 := Tropic.Lin.ofZero _ _ true q12 _ (@Tropic.Lin.rzPlus q7 q18 _ (@Tropic.Lin.rscale q7 q18 _ _ (@Tropic.spot_intro q7 q18 12 _ 15 rfl rfl) q12 _ (Tropic.spot_intro q7 q18 1 q12 15 rfl rfl) 1 2 (@Tropic.Op.castRow q7 2)) _
     (@Tropic.Lin.radd q7 q18 _ _ (@Tropic.spot_intro q7 q18 13 _ 15 rfl rfl) _ _ q43 _ _ (@Tropic.spot_intro q7 q18 12 _ 15 rfl rfl) (@Tropic.Op.subRow q7 _ _)))
   have q59 := Tropic.spot_intro q7 q18 13 (Tropic.Op.sub q7 2 (Scale.v U)) 15 rfl rfl
   have q60 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 2 (Scale.v U))) (Tropic.Op.leSub q7 2 (Scale.v U)) (Scale.two_le (QS 200000000))
   have q63 := fun (q57 : ¬Tropic.Promo q7 true q12 (Scale.v U)) => have q61 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q43 q57) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 13))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q59 q60) :); (Tropic.Lin.finish q7 q18 true q12 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q7 q18 1 q12 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                          (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2)))
                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12)))))
                                                                          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))))) (Tropic.Lin.plus _ _ _ _ _ q58 _ q61) 1
                                                                          (@Tropic.checked q7 q18 _ 15 rfl rfl) (Tropic.Step.pos_one q7) :)
   have q64 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q63)
   have q65 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q7 q37 _ _ (@Tropic.Mag.rootMark q7 q37))
   have q66 := Tropic.Mag.weak _ _ _ _ _ _ q43 _ _ (Tropic.spot_intro q7 q18 1 q12 15 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q33 _ _ q64 q13) q65
   have q67 := Tropic.Mag.plus _ _ _ _ q42 _ (Tropic.Mag.plus _ _ _ _ q56 _ q66)
   have q68 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q18 0 q15 15 rfl rfl) _ q67 (@Tropic.checked q7 q18 _ 15 rfl rfl)
   have q70 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q7 q37 _ _ (@Tropic.Mag.rootMark q7 q37))
   have q71 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q18 7 _ 15 rfl rfl) q70
   have q75 := fun (q73 : Tropic.Good q7 false false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q7 true true q16) (Tropic.Op.ltNot q7 q9 q16) (@And.left _ _ (@Cloud_growth _)) (Tropic.Step.of_zero q7 q16 true q73)
   have q76 := Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q7 q18 8 q16 15 rfl rfl) _ _ (@Tropic.spot_intro q7 q18 7 _ 15 rfl rfl) (Tropic.Step.cost_lb q7 q16) q75 (Tropic.Mag.twoMark q7 q37)
   have q80 := Tropic.spot_intro q7 q18 15 (Tropic.Op.sub q7 q2 q16) 15 rfl rfl
   have q81 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q2 q16)) (Tropic.Op.leSub q7 q2 q16) (degree z)
   have q95 := Tropic.checked q7 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 4)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))))))) 15 rfl rfl
   have q97 := Tropic.spot_intro q7 q18 9 (Q 1000000000000) 15 rfl rfl
   have q98 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q18 10 _ 15 rfl rfl) (@Tropic.Mag.rightMark q7 q37 _ _ (@Tropic.Mag.rootMark q7 q37))
   have q99 := @Nat.le_of_ble_eq_true (Nat.succ 200000000) 1000000000000 rfl
   have q100 := @Iff.mp _ (¬Tropic.Cmp q7 q8 (Q 1000000000000) q12) (@Iff.refl _) (Q_gap q99)
   have q101 := Tropic.Mag.weak _ _ _ q33 _ _ q97 _ _ (@Tropic.spot_intro q7 q18 10 _ 15 rfl rfl) (Tropic.Step.cost_lb q7 (Q 1000000000000)) (Tropic.Step.cmp_z _ _ _ _ q100) (Tropic.Mag.twoMark q7 q37)
   have q102 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q37 _ q41) _ (Tropic.Mag.plus _ _ _ _ q98 _ q101)
   have q103 := Tropic.checked q7 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))))))) 15 rfl rfl
   have q104 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q18 1 q12 15 rfl rfl) _ _ q97 q100 q13 _ q102 q103
   have q105 := @Iff.mp _ (¬Tropic.Cmp q7 (Q 1000000000000) q16 q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Cloud_growth _)))
   have q106 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q18 1 q12 15 rfl rfl) _ _ (Tropic.spot_intro q7 q18 8 q16 15 rfl rfl) q105 q13 _ (@Tropic.Mag.plus q7 q18 q37 _ (Tropic.Mag.ofUnit _ _ q37 _ q41) _
     (@Tropic.Mag.plus q7 q18 q37 _ q71 _ q76)) (@Tropic.checked q7 q18 _ 15 rfl rfl)
   have q108 := fun (q1 : ¬q3 ≤ q4) => have q25 := (fun (q23 : ¬Tropic.Good q7 true false (Tropic.Op.sub q7 q3 q4)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q3 q4) (@Tropic.Step.sign_cover q7 _ q23)) :);
     have q26 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q19 (Classical.byContradiction q25) :); have q29 := (fun (q14 : ¬Tropic.Promo q7 true q4 q3) => have q22 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q7 q18 6 q3 15 rfl rfl) q14 :); have q27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) q22 (Tropic.Pack.spot (Nat.pow 15 14)) q26 :); (Tropic.Lin.finish q7 q18 true q4 true
     (Tropic.Pack.spot (Nat.pow 15 3)) (@Tropic.spot_intro q7 _ 3 q4 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 14)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.spot (Nat.pow 15 14)))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q27) 0 (@Tropic.checked q7 q18 _ 15 rfl rfl) (@Iff.mp _ _
     (@Tropic.Op.ltNot q7 q9 q4) (@And.left _ _ (@Cloud_growth _))) :) :); have q30 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q29) :); have q34 := (Tropic.Step.cmp_link _ q33 _ _ q30 (Tropic.Step.cmp_z _ _ _ _ q32) :);
     have q36 := (Tropic.Mag.ofMul _ _ _ _ q35 _ _ (Tropic.spot_intro q7 q18 5 q2 15 rfl rfl) _ _ (Tropic.spot_intro q7 q18 6 q3 15 rfl rfl) (@Eq.refl (Hy ℝ) q3) q34 :); have q40 := (fun (q38 : Tropic.Good q7 false false (hnatCast
     (HFinset.card z.primes))) => Tropic.Step.cmp_link _ q33 _ _ q30 (Tropic.Step.cmp_z _ _ _ _ q32) (@Tropic.Step.prod_left q7 _ q2 q3 (@Eq.refl (Hy ℝ) q3) q38) :); have q69 := (Tropic.Mag.weak _ _ _ _ _ _ q35 _ _
     (Tropic.spot_intro q7 q18 1 q12 15 rfl rfl) (@Scale.light_mod _ _ _ (light_u z)) q40 q68 :); have q72 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q37 _ q36) _ (Tropic.Mag.plus _ _ _ _ q69 _ q71) :);
     have q77 := (Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q7 q18 3 q4 15 rfl rfl) _ _ (Tropic.spot_intro q7 q18 6 q3 15 rfl rfl) q30 (Tropic.Step.cmp_z _ _ _ _ q32) (Tropic.Mag.twoMark q7 q37) :); have q87 := (fun
     (q84 : Tropic.Good q7 true true q2) => have q85 := (Tropic.Step.prod_sign q7 (hnatCast (HFinset.card z.primes)) q2 q3 rfl false true (trop_hnatCast (HFinset.card z.primes)) q84 :); (Tropic.Step.promo_sign _ _ _ _
     (Classical.byContradiction q29) q85 :) :); have q89 := (fun (q78 : ¬Tropic.Cmp q7 q33 q2 q16) => have q79 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q18 8 q16 15 rfl rfl) q78 :);
     have q82 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) q79 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 15))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q80 q81) :); have q83 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero q7 q18 _ q2 _ (@Tropic.Lin.radd q7 q18 _ _ (@Tropic.spot_intro q7 q18 15 _ 15 rfl rfl) q16 _ (Tropic.spot_intro q7 q18 8 q16 15 rfl rfl) q2 _ (Tropic.spot_intro q7 q18 5 q2 15 rfl rfl)
     (@Tropic.Op.subRow q7 q2 q16))) _ q82 :); (Tropic.Lin.finish q7 q18 true q2 true (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.spot_intro q7 q18 5 q2 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 15 15)) (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 15))))) q83 0 (@Tropic.checked q7 q18 _ 15 rfl rfl) q87 :) :); have q92 := (fun (q90 : Tropic.Good q7 false false q2) => Tropic.Step.cmp_link _ q33 _ _ q30 (Tropic.Step.cmp_z _ _ _ _ q32) (@Tropic.Step.prod_right q7 _ q2 q3
     (@Eq.refl (Hy ℝ) q3) q90) :); have q93 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q18 5 q2 15 rfl rfl) _ _ (Tropic.spot_intro q7 q18 8 q16 15 rfl rfl) (Classical.byContradiction q89) q92 (Tropic.Mag.twoMark q7 q37) :);
     have q94 := (Tropic.Mag.plus _ _ _ _ q76 _ (Tropic.Mag.plus _ _ _ _ q77 _ q93) :); have q96 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q18 1 q12 15 rfl rfl) _ _ (Tropic.spot_intro q7 q18 3 q4 15 rfl rfl) q32 q13 _
     (Tropic.Mag.plus _ _ _ _ q72 _ q94) q95 :); have q107 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q96 q104) q106 :); (Tropic.Mag.finish _ _ q107 :)
   exact Classical.byContradiction q108)

theorem lane_fit {x} (h : Pitch.On x) :
    z.padCard ≤ ((Transfer.Prog.read ((_ : PUnit.{1}) × Gate.Dial) (fun ρ => ℝ) (fun ρ => (delta% ρ.2).s) (Transfer.Prog.push PUnit.{1} (fun ρ => Gate.Dial) (fixed Gate.Dial) Transfer.Prog.empty x) (fixed ℝ) (by
                     (set_option backward.isDefEq.respectTransparency false in
                      have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Gate.Dial) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial) (fixed Gate.Dial) _ x _ q2
                        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.s) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Gate.Dial) q6 :)
                      exact Transfer.doneClose _ _ q8))))⁻¹ := by
  have hs : (Transfer.Prog.read ((_ : PUnit.{1}) × Gate.Dial) (fun ρ => ℝ) (fun ρ => (delta% ρ.2).s) (Transfer.Prog.push PUnit.{1} (fun ρ => Gate.Dial) (fixed Gate.Dial) Transfer.Prog.empty x) (fixed ℝ) (by
                (set_option backward.isDefEq.respectTransparency false in
                 have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Gate.Dial) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial) (fixed Gate.Dial) _ x _ q2
                   (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.s) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Gate.Dial) q6 :)
                 exact Transfer.doneClose _ _ q8))) = Pitch.s := by
    have f := h.env
    unfold Pitch.s
    (suffices q0 : ∀ {x : Gate.Dial} (capture : ℕ) (capture_1 : ℝ), x.toEnv = Geo.envelope capture capture_1 → x.s = (Geo.envelope capture capture_1).s from (by
        set_option backward.isDefEq.respectTransparency false in
        have q15 := fun (q8 : ShelfModel.Stage) => have q13 := (fun (q9 : ShelfModel.Sample → Gate.Dial) (q10 : Rep q8 x q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial) (fixed Gate.Dial) _ x _ q9
          (@Transfer.Prog.models_empty q8) q10 :); have q12 := (Transfer.Prog.fits _ (fun ρ => Housing.Env) (fun ρ => ρ.2.toEnv) _ (fixed Housing.Env) _ q11 (@Transfer.tr_std q8 Type Housing.Env) :); (Transfer.doneBase q8 _ q12 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 Type Gate.Dial) q13 :)
        have q30 := fun (q23 : ShelfModel.Stage) => have q28 := (fun (q24 : ShelfModel.Sample → Gate.Dial) (q25 : Rep q23 x q24) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial) (fixed Gate.Dial) _ x _ q24
          (@Transfer.Prog.models_empty q23) q25 :); have q27 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.s) _ (fixed ℝ) _ q26 (@Transfer.tr_std q23 Type ℝ) :); (Transfer.doneBase q23 _ q27 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23 Type Gate.Dial) q28 :)
        have q47 := fun (q1 : ShelfModel.Stage) => have q45 := (fun (q2 : ShelfModel.Sample → Gate.Dial) (q3 : Rep q1 x q2) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial) (fixed Gate.Dial) _ x _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q15) _ q16 :); have q43 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 Geo.N0 q4) =>
          have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ Geo.N0 _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q41 := (fun (q6 : ShelfModel.Sample → ℝ) (q7 : Rep q1 (Ej 20) q6) =>
          have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ Pitch.bell _ q6 q18 q7 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (Geo.env._proof_1 Pitch.bell) _ q19 :); have q39 := (fun (q21 : Reidx q1)
          (q22 : ∀ (i : ShelfModel.Sample), (q2 (q21.run i)).toEnv = Geo.envelope (q4 (q21.run i)) (q6 (q21.run i))) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial) (fixed Gate.Dial) _ x _ (fun i => q2 (q21.run i))
          (@Transfer.Prog.models_empty q21.stage) (Rep.reidx q3 q21) :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q30) _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ Geo.N0 _
          (fun i => q4 (q21.run i)) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx q5 q21) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Ej 20) _ (fun i => q6 (q21.run i)) q33 (Rep.reidx q7 q21) :);
          have q35 := (Transfer.Prog.rep_read _ _ _ _ _ Pitch.s._proof_1 _ q34 :); have q37 := (fun (q36 : ShelfModel.Sample) => q0 _ _ (q22 q36) :); have q38 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q32 q35) q37 :);
          (Transfer.doneBase q21.stage _ q38 :) :); (Transfer.dischargeProof _ _ _ f _ (Transfer.tr_eq _ _ _ Pitch.env _ _ q17 q20) q39 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q41 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Gate.Dial) q45 :)
        exact Transfer.doneClose _ _ q47); clear x h f; intro x capture capture f); exact congrArg Housing.Env.s f
  rw [hs]
  refine z.pad_capacity.trans ?_
  have : Slack 630000000 ≤ (Geo.N0 : ℝˢ)^40 := by (set_option backward.isDefEq.respectTransparency false in
                                                   let q2 := Slack 630000000
                                                   let q3 : (Obj.El (fixed ℝ)) := hnatCast Geo.N0 ^ 40
                                                   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                   let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                   have q8 := fun (q4 : Tropic.Good q6 false false (Tropic.Step.one q6)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
                                                   let q9 := Slack 0
                                                   let q10 : (Hy ℝ) := hnatCast Geo.n
                                                   let q11 := q10 ^ 128
                                                   let q12 := Tropic.Op.sub q6 q2 q9
                                                   let q13 := Tropic.Op.sub q6 q2 q3
                                                   let q14 : (Tropic.Basis q6) := { base := 10655785, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) (Tropic.fork q6 1 (fun h => q9) fun h =>
                                                                                      hnatCast Geo.N0)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q3) fun h => q10) (Tropic.fork q6 5 (fun h => q11) fun h => q10 ^ 1048576)))
                                                                                      (Tropic.fork q6 10 (Tropic.fork q6 8 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 q2) fun h => q2) (Tropic.fork q6 9 (fun h => q12) fun h =>
                                                     Tropic.Op.sub q6 (hnatCast Geo.N0) q11)) (Tropic.fork q6 12 (Tropic.fork q6 11 (fun h => q13) fun h => Tropic.Op.sub q6 q9 (Q 510000000)) (Tropic.fork q6 13 (fun h => Q 510000000)
                                                     fun h => Tropic.Op.sub q6 (q10 ^ 1048576) (Q 510000000)))) }
                                                   have q15 := Tropic.spot_intro q6 q14 0 (Tropic.Step.one q6) 10655785 rfl rfl
                                                   have q16 := Tropic.Mag.ofUnit _ _ q2 _ (Tropic.Mag.ofOne _ _ _ q15)
                                                   have q17 := Tropic.spot_intro q6 q14 2 (hnatCast Geo.N0) 10655785 rfl rfl
                                                   let q19 := Tropic.Step.two q6
                                                   have q20 := Tropic.Lin.ofZero _ _ true q11 _ (@Tropic.Lin.rzNeg q6 q14 _ (@Tropic.Lin.radd q6 q14 _ _ (@Tropic.spot_intro q6 q14 10 _ 10655785 rfl rfl) q11 _
                                                     (Tropic.spot_intro q6 q14 5 q11 10655785 rfl rfl) _ _ q17 (@Tropic.Op.subRow q6 _ q11)))
                                                   have q21 := Tropic.spot_intro q6 q14 10 (Tropic.Op.sub q6 (hnatCast Geo.N0) q11) 10655785 rfl rfl
                                                   have q22 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ q11) Geo.N0_trigger)
                                                   let q25 := Tropic.Step.zero q6
                                                   have q28 := fun (q24 : Tropic.Good q6 true true q11) => have q26 := (Tropic.Step.of_zero q6 q10 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 q10 q11 127 rfl)
                                                     (@Tropic.Step.sign_zero q6 q11 (@Tropic.Step.pow_even q6 q10 q11 64 rfl) q24)) :);
                                                     (@Iff.mp (0 < q10) (¬Tropic.Good q6 true true q10) (Tropic.Op.ltNot q6 q25 q10) (@And.left _ _ Geo.n_trigger) q26 :)
                                                   have q30 := fun (q18 : ¬Tropic.Cmp q6 q19 q11 (hnatCast Geo.N0)) => have q23 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10655785 2)))
                                                     (Tropic.Lin.ofSmall _ _ true _ true _ _ q17 q18) (Tropic.Pack.spot (Nat.pow 10655785 10)) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q21 q22) :);
                                                     (Tropic.Lin.finish q6 q14 true q11 true (Tropic.Pack.spot (Nat.pow 10655785 5)) (Tropic.spot_intro q6 q14 5 q11 10655785 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 10655785 10)) (Tropic.Pack.spot (Nat.pow 10655785 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10655785 2))))) (Tropic.Pack.plus
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10655785 2))) (Tropic.Pack.spot (Nat.pow 10655785 10)))) (Tropic.Lin.plus _ _ _ _ _ q20 _ q23) 0
                                                        (@Tropic.checked q6 q14 _ 10655785 rfl rfl) q28 :)
                                                   have q34 := fun (q31 : Tropic.Good q6 false false q11) => have q32 := (Tropic.Step.of_zero q6 q10 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 q10 q11 127 rfl) q31) :);
                                                     (@Iff.mp (0 < q10) (¬Tropic.Good q6 true true q10) (Tropic.Op.ltNot q6 q25 q10) (@And.left _ _ Geo.n_trigger) q32 :)
                                                   have q35 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30) q34
                                                   have q36 := Tropic.Mag.ofPow _ _ _ _ q17 _ _ (Tropic.spot_intro q6 q14 3 q3 10655785 rfl rfl) _ rfl q35
                                                   have q37 := Tropic.Mag.ofUnit _ _ q2 _ (Tropic.Mag.negUnit _ _ _ q36)
                                                   have q38 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q16 5) _ (Tropic.Mag.times _ _ _ _ q37 1024)
                                                   have q41 := fun (q39 : Tropic.Good q6 false false q10) => @Iff.mp (0 < q10) (¬Tropic.Good q6 true true q10) (Tropic.Op.ltNot q6 q25 q10) (@And.left _ _ Geo.n_trigger)
                                                     (Tropic.Step.of_zero q6 q10 true q39)
                                                   have q42 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q6 q14 4 q10 10655785 rfl rfl) _ _ (Tropic.spot_intro q6 q14 5 q11 10655785 rfl rfl) _ rfl q41
                                                   have q43 := Tropic.Mag.ofUnit _ _ q2 _ (Tropic.Mag.negUnit _ _ _ q42)
                                                   have q44 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q6 q14 q2 _ (@Tropic.Mag.ofPow q6 q14 q10 _ (Tropic.spot_intro q6 q14 4 q10 10655785 rfl rfl) _ _
                                                     (@Tropic.spot_intro q6 q14 6 _ 10655785 rfl rfl) 1048576 rfl q41)) 5
                                                   have q45 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q14 7 _ 10655785 rfl rfl) (Tropic.Mag.rootMark q6 q2)
                                                   have q46 := Tropic.Mag.plus _ _ _ _ q44 _ (Tropic.Mag.times _ _ _ _ q45 1024)
                                                   have q47 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q43 40960) _ q46
                                                   have q50 := fun (q48 : Tropic.Good q6 false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q6 true true q2) (Tropic.Op.ltNot q6 q25 q2) (@And.left _ _ (@Slack_growth _))
                                                     (Tropic.Step.of_zero q6 q2 true q48)
                                                   have q51 := Tropic.Mag.weak _ _ _ q19 _ _ (Tropic.spot_intro q6 q14 8 q2 10655785 rfl rfl) _ _ (@Tropic.spot_intro q6 q14 7 _ 10655785 rfl rfl) (Tropic.Step.cost_lb q6 q2) q50
                                                     (Tropic.Mag.twoMark q6 q2)
                                                   have q52 := @Nat.le_of_ble_eq_true (Nat.succ 0) 630000000 rfl
                                                   have q53 := @Iff.mp _ (¬Tropic.Cmp q6 q2 q9 (Tropic.Step.one q6)) (@Iff.refl _) (Slack_gap q52)
                                                   have q54 := Tropic.Mag.strong _ _ q2 _ _ _ q15 _ _ (Tropic.spot_intro q6 q14 1 q9 10655785 rfl rfl) q53 q8
                                                   have q56 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q14 11 q13 10655785 rfl rfl) _ _ (Tropic.spot_intro q6 q14 3 q3 10655785 rfl rfl) _ _
                                                     (Tropic.spot_intro q6 q14 8 q2 10655785 rfl rfl) (Tropic.Op.subRow q6 q2 q3)
                                                   have q57 := Tropic.Lin.rzPlus _ _ _ q56 _ (@Tropic.Lin.rzNeg q6 q14 _ (@Tropic.Lin.radd q6 q14 q12 _ (Tropic.spot_intro q6 q14 9 q12 10655785 rfl rfl) q9 _
                                                     (Tropic.spot_intro q6 q14 1 q9 10655785 rfl rfl) q2 _ (Tropic.spot_intro q6 q14 8 q2 10655785 rfl rfl) (@Tropic.Op.subRow q6 q2 q9)))
                                                   have q69 := Tropic.Step.pow_even q6 (hnatCast Geo.N0) q3 20 rfl
                                                   have q89 := Tropic.Lin.ofGood _ _ true q13 false _ _ (Tropic.spot_intro q6 q14 3 q3 10655785 rfl rfl) q69
                                                   have q92 := Tropic.checked q6 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 10655785 11)) (Tropic.Pack.spot
                                                     (Nat.pow 10655785 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10655785 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10655785 8))) (Tropic.Pack.spot
                                                     (Nat.pow 10655785 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10655785 11))) 1))) 10655785 rfl rfl
                                                   have q114 := fun (q112 : Tropic.Good q6 true true q3) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30) q34 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 _ q3 39 rfl)
                                                     (@Tropic.Step.sign_zero q6 q3 q69 q112))
                                                   have q118 := Tropic.checked q6 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 10655785 11)) (Tropic.Pack.spot
                                                     (Nat.pow 10655785 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10655785 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10655785 8))) (Tropic.Pack.spot
                                                     (Nat.pow 10655785 11)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10655785 3))) 1))) 10655785 rfl rfl
                                                   have q123 := fun (q121 : Tropic.Good q6 false false q3) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30) q34 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 _ q3 39 rfl) q121)
                                                   have q125 := Tropic.spot_intro q6 q14 6 (q10 ^ 1048576 :) 10655785 rfl rfl
                                                   have q127 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q14 9 q12 10655785 rfl rfl) _ _ (Tropic.spot_intro q6 q14 1 q9 10655785 rfl rfl) _ _
                                                     (Tropic.spot_intro q6 q14 8 q2 10655785 rfl rfl) (Tropic.Op.subRow q6 q2 q9)
                                                   have q128 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q14 _ _ (@Tropic.spot_intro q6 q14 12 _ 10655785 rfl rfl) _ _ (@Tropic.spot_intro q6 q14 13 _ 10655785 rfl rfl) q9 _
                                                     (Tropic.spot_intro q6 q14 1 q9 10655785 rfl rfl) (@Tropic.Op.subRow q6 q9 _)) _ (@Tropic.Lin.rzNeg q6 q14 _ (@Tropic.Lin.radd q6 q14 _ _
                                                     (@Tropic.spot_intro q6 q14 14 _ 10655785 rfl rfl) _ _ (@Tropic.spot_intro q6 q14 13 _ 10655785 rfl rfl) _ _ q125 (@Tropic.Op.subRow q6 _ _)))
                                                   have q129 := Tropic.Lin.ofZero _ _ true q12 _ (Tropic.Lin.rzPlus _ _ _ q127 _ q128)
                                                   have q132 := fun (q130 : ¬Tropic.Good q6 true false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q6 true true q2) (Tropic.Op.ltNot q6 q25 q2) (@And.left _ _ (@Slack_growth _))
                                                     (Tropic.Step.sign_cover _ _ q130)
                                                   have q133 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q6 q14 8 q2 10655785 rfl rfl) (Classical.byContradiction q132)
                                                   have q134 := Tropic.Lin.plus _ _ _ _ _ q129 (Tropic.Pack.spot (Nat.pow 10655785 8)) q133
                                                   have q135 := And.right (And.right (And.right (Slack_growth 0)))
                                                   have q136 := @Iff.mp _ (Tropic.Good q6 false false (Tropic.Op.sub q6 q9 (Q 510000000))) (Tropic.Op.eqSub q6 q9 (Q 510000000)) q135
                                                   have q137 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (@Tropic.spot_intro q6 q14 12 _ 10655785 rfl rfl) (Tropic.Step.of_zero _ _ true q136)
                                                   have q138 := Tropic.spot_intro q6 q14 14 (Tropic.Op.sub q6 (q10 ^ 1048576) (Q 510000000) :) 10655785 rfl rfl
                                                   have q139 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ _) (@And.right _ _ Geo.n_trigger))
                                                   have q143 := And.left (And.right (And.right (Slack_growth 630000000)))
                                                   have q144 := @Iff.mp _ (Tropic.Good q6 true true q12) (Tropic.Op.leSub q6 q2 q9) q143
                                                   have q154 := Tropic.checked q6 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 10655785 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10655785 0)))) (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 10655785 0)) 5) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                                     (Tropic.Pack.spot (Nat.pow 10655785 2)) 40) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10655785 3))))) 1024)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                                     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 10655785 4)) 128) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10655785 5))))) 40960) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                                                     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 10655785 4)) 1048576) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10655785 6)))) 5) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 10655785 7))) 1024)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 10655785 7)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 10655785 8)))) 1024) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 10655785 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10655785 0)))) 4)
                                                     (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 10655785 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10655785 1)))) 5))) (Tropic.Pack.plus (Tropic.Pack.times
                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 10655785 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10655785 3)))) 1024) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                                                     (Tropic.Pack.spot (Nat.pow 10655785 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10655785 9)))) 5) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 10655785 2))
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10655785 5)))) 40960)))))) 10655785 rfl rfl
                                                   have q156 := fun (q1 : ¬q2 ≤ q3) => have q64 := (fun (q62 : ¬Tropic.Good q6 true false q13) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q2 q3) (@Tropic.Step.sign_cover q6 q13 q62)) :);
                                                     have q65 := (Tropic.Lin.ofGood _ _ _ q3 _ _ _ (Tropic.spot_intro q6 q14 11 q13 10655785 rfl rfl) (Classical.byContradiction q64) :); have q79 := (fun (q58 : Tropic.Cmp q6 q19 q9 q3) =>
                                                     have q59 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q14 1 q9 10655785 rfl rfl) _ _ (Tropic.spot_intro q6 q14 3 q3 10655785 rfl rfl) q58 (Tropic.Step.cmp_z _ _ _ _ q53)
                                                     (Tropic.Mag.twoMark q6 q2) :); have q71 := (fun (q68 : Tropic.Good q6 true true q3) => Tropic.Step.cmp_link _ _ _ _ q58 (Tropic.Step.cmp_z _ _ _ _ q53)
                                                     (Tropic.Step.sign_zero _ _ q69 q68) :); have q73 := (fun (q60 : ¬Tropic.Cmp q6 q19 q3 q2) => have q61 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                     (Tropic.spot_intro q6 q14 8 q2 10655785 rfl rfl) q60 :); have q66 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10655785 8))) q61 (Tropic.Pack.spot
                                                     (Nat.pow 10655785 11)) q65 :); have q67 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q14 _ q3 _ (@Tropic.Lin.rzNeg q6 q14 _ q56)) _ q66 :); (Tropic.Lin.finish q6 q14 true q3 true
                                                     (Tropic.Pack.spot (Nat.pow 10655785 3)) (Tropic.spot_intro q6 q14 3 q3 10655785 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                     (Nat.pow 10655785 11)) (Tropic.Pack.spot (Nat.pow 10655785 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10655785 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 10655785 8))) (Tropic.Pack.spot (Nat.pow 10655785 11)))) q67 0 (@Tropic.checked q6 q14 _ 10655785 rfl rfl) q71 :) :); have q74 := (Tropic.Step.cmp_link _ _ _ _ q58
                                                     (Tropic.Step.cmp_z _ _ _ _ q53) :); have q75 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q14 3 q3 10655785 rfl rfl) _ _ (Tropic.spot_intro q6 q14 8 q2 10655785 rfl rfl)
                                                     (Classical.byContradiction q73) q74 (Tropic.Mag.twoMark q6 q2) :); have q76 := (Tropic.Mag.plus _ _ _ _ q51 _ (Tropic.Mag.plus _ _ _ _ q59 _ q75) :); have q77 := (Tropic.Mag.plus _ _ _ _
                                                     (Tropic.Mag.plus _ _ _ _ q16 _ q45) _ q76 :); have q78 := (Tropic.Mag.forceOut _ _ _ _ _ _ q15 _ _ (Tropic.spot_intro q6 q14 1 q9 10655785 rfl rfl) q53 q8 _ q77
                                                     (@Tropic.checked q6 q14 _ 10655785 rfl rfl) :); (Tropic.Mag.finish _ _ q78 :) :); have q80 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                     (Tropic.spot_intro q6 q14 3 q3 10655785 rfl rfl) q79 :); have q81 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q57) (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 10655785 3))) q80 :); have q87 := (fun (q85 : Tropic.Good q6 true true q13) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q2 q3) q85) :); have q94 := (fun
                                                     (q84 : ¬Tropic.Cmp q6 q19 q13 q2) => have q88 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q14 8 q2 10655785 rfl rfl) q84 :); have q90 := (Tropic.Lin.plus _ _ _ _
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10655785 8))) q88 (Tropic.Pack.spot (Nat.pow 10655785 3)) q89 :); have q91 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q14 _ q13 _
                                                     (@Tropic.Lin.rzNeg q6 q14 _ q56)) _ q90 :); (Tropic.Lin.finish q6 q14 true q13 true (Tropic.Pack.spot (Nat.pow 10655785 11)) (Tropic.spot_intro q6 q14 11 q13 10655785 rfl rfl)
                                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 10655785 11)) (Tropic.Pack.spot (Nat.pow 10655785 3))) (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 10655785 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10655785 8))) (Tropic.Pack.spot (Nat.pow 10655785 3)))) q91 0 q92 q87 :) :);
                                                     have q97 := (fun (q95 : Tropic.Good q6 false false q13) => have q96 := (@Iff.mpr _ (Tropic.Good q6 true true q13) (Tropic.Op.leSub q6 q2 q3) (Tropic.Step.of_zero _ _ true q95) :);
                                                     (q1 q96 :) :); have q98 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q14 11 q13 10655785 rfl rfl) _ _ (Tropic.spot_intro q6 q14 8 q2 10655785 rfl rfl)
                                                     (Classical.byContradiction q94) q97 (Tropic.Mag.twoMark q6 q2) :); have q102 := (fun (q82 : Tropic.Cmp q6 q19 q9 q13) => have q83 := (Tropic.Mag.weak _ _ _ _ _ _
                                                     (Tropic.spot_intro q6 q14 1 q9 10655785 rfl rfl) _ _ (Tropic.spot_intro q6 q14 11 q13 10655785 rfl rfl) q82 (Tropic.Step.cmp_z _ _ _ _ q53) (Tropic.Mag.twoMark q6 q2) :);
                                                     have q99 := (Tropic.Mag.plus _ _ _ _ q51 _ (Tropic.Mag.plus _ _ _ _ q83 _ q98) :); have q100 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q16 _ q45) _ q99 :);
                                                     have q101 := (Tropic.Mag.forceOut _ _ _ _ _ _ q15 _ _ (Tropic.spot_intro q6 q14 1 q9 10655785 rfl rfl) q53 q8 _ q100 (@Tropic.checked q6 q14 _ 10655785 rfl rfl) :);
                                                     (Tropic.Mag.finish _ _ q101 :) :); have q103 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q14 11 q13 10655785 rfl rfl) q102 :); have q107 := (fun
                                                     (q55 : ¬Tropic.Cmp q6 q19 q9 q12) => have q104 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q6 q14 9 q12 10655785 rfl rfl) q55 :); have q105 := (Tropic.Lin.plus _ _ _ _
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10655785 11))) q103 (Tropic.Pack.spot (Nat.pow 10655785 9)) q104 :); (Tropic.Lin.finish q6 q14 true q9 true (Tropic.Pack.spot
                                                     (Nat.pow 10655785 1)) (Tropic.spot_intro q6 q14 1 q9 10655785 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                     (Nat.pow 10655785 11)) (Tropic.Pack.spot (Nat.pow 10655785 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10655785 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                     (Tropic.Pack.spot (Nat.pow 10655785 9)) (Tropic.Pack.spot (Nat.pow 10655785 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10655785 8)))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 10655785 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10655785 11))) (Tropic.Pack.spot (Nat.pow 10655785 9)))) (Tropic.Lin.plus _ _ _ _ _ q81 _ q105) 0
                                                     (@Tropic.checked q6 q14 _ 10655785 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 q25 q9) (@And.left _ _ (@Slack_growth _))) :) :); have q108 := (Tropic.Mag.weak _ _ _ _ _ _
                                                     (Tropic.spot_intro q6 q14 1 q9 10655785 rfl rfl) _ _ (Tropic.spot_intro q6 q14 9 q12 10655785 rfl rfl) (Classical.byContradiction q107) (Tropic.Step.cmp_z _ _ _ _ q53)
                                                     (Tropic.Mag.twoMark q6 q2) :); have q109 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q54 4) _ (Tropic.Mag.times _ _ _ _ q108 5) :); have q110 := (Tropic.Mag.plus _ _ _ _
                                                     (Tropic.Mag.times _ _ _ _ q51 1024) _ q109 :); have q120 := (fun (q111 : ¬Tropic.Cmp q6 q19 q3 q2) => have q115 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                     (Tropic.spot_intro q6 q14 8 q2 10655785 rfl rfl) q111 :); have q116 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10655785 8))) q115 (Tropic.Pack.spot
                                                     (Nat.pow 10655785 11)) q65 :); have q117 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q14 _ q3 _ (@Tropic.Lin.rzNeg q6 q14 _ q56)) _ q116 :);
                                                     (Tropic.Lin.finish q6 q14 true q3 true (Tropic.Pack.spot (Nat.pow 10655785 3)) (Tropic.spot_intro q6 q14 3 q3 10655785 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 10655785 11)) (Tropic.Pack.spot (Nat.pow 10655785 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10655785 8))))) (Tropic.Pack.plus
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10655785 8))) (Tropic.Pack.spot (Nat.pow 10655785 11)))) q117 0 q118 q114 :) :); have q124 := (Tropic.Mag.weak _ _ _ _ _ _
                                                     (Tropic.spot_intro q6 q14 3 q3 10655785 rfl rfl) _ _ (Tropic.spot_intro q6 q14 8 q2 10655785 rfl rfl) (Classical.byContradiction q120) q123 (Tropic.Mag.twoMark q6 q2) :);
                                                     have q146 := (fun (q142 : Tropic.Good q6 true false q12) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q107) (Tropic.Step.cmp_z _ _ _ _ q53)
                                                     (Tropic.Step.sign_zero _ _ q142 q144) :); have q148 := (fun (q126 : (¬Tropic.Cmp q6 q19 q12 (q10 ^ 1048576) :)) => have q140 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 10655785 6))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q125 q126) (Tropic.Pack.spot (Nat.pow 10655785 14)) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q138 q139) :);
                                                     have q141 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10655785 12))) q137 _ q140 :); (Tropic.Lin.finish q6 q14 true q12 false (Tropic.Pack.spot
                                                     (Nat.pow 10655785 9)) (Tropic.spot_intro q6 q14 9 q12 10655785 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                     (Nat.pow 10655785 9)) (Tropic.Pack.spot (Nat.pow 10655785 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10655785 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                     (Tropic.Pack.spot (Nat.pow 10655785 12)) (Tropic.Pack.spot (Nat.pow 10655785 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10655785 1)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 10655785 14)) (Tropic.Pack.spot (Nat.pow 10655785 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10655785 6))))))) (Tropic.Pack.spot
                                                     (Nat.pow 10655785 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10655785 12))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10655785 6)))
                                                     (Tropic.Pack.spot (Nat.pow 10655785 14))))) (Tropic.Lin.plus _ _ _ _ _ q134 _ q141) 0 (@Tropic.checked q6 q14 _ 10655785 rfl rfl) q146 :) :); have q149 := (Tropic.Step.cmp_link _ _ _ _
                                                     (Classical.byContradiction q107) (Tropic.Step.cmp_z _ _ _ _ q53) :); have q150 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q14 9 q12 10655785 rfl rfl) _ _ q125
                                                     (Classical.byContradiction q148) q149 (Tropic.Mag.twoMark q6 q2) :); have q151 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q150 5) _ (@Tropic.Mag.times q6 q14 q2 _
                                                     (@Tropic.Mag.weak q6 q14 q2 q19 q11 _ (Tropic.spot_intro q6 q14 5 q11 10655785 rfl rfl) _ _ q17 (Classical.byContradiction q30) q34 (Tropic.Mag.twoMark q6 q2)) 40960) :);
                                                     have q152 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q124 1024) _ q151 :); have q153 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q38 _ q47) _
                                                     (Tropic.Mag.plus _ _ _ _ q110 _ q152) :); have q155 := (Tropic.Mag.forceOut _ _ _ _ _ _ q15 _ _ (Tropic.spot_intro q6 q14 1 q9 10655785 rfl rfl) q53 q8 _ q153 q154 :);
                                                     (Tropic.Mag.finish _ _ q155 :)
                                                   exact Classical.byContradiction q156)
  unfold Cloud
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := fixed ℝ
   have q3 := And.right (And.right (Cash.L.HRules.inv Pitch.s))
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : (Cash.Proof.Setup (Obj.El q2)) := { f := instFieldHy, o := instLinearOrderHy, h := q4 }
   have q6 := @Cash.Proof.normAtom (Obj.El q2) q5 (hlog Pitch.s)
   have q7 := @Cash.Proof.cLeaf (Obj.El q2) q5 (Cash.Proof.pre (hlog Pitch.s) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q8 := @Cash.Proof.normAtom (Obj.El q2) q5 (hlog Pitch.s⁻¹)
   let q9 := Cash.Proof.pre (hlog Pitch.s⁻¹) 1 Cash.Proof.eps
   have q10 := @Cash.Proof.cLeaf (Obj.El q2) q5 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q11 := @Cash.Proof.ajs (Obj.El q2) q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (hlog Pitch.s) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)
   have q12 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q6 q7) (Cash.Proof.normNeg _ _ _ q8 q10) q11
   have q13 := @Cash.Proof.certify _ q5 Cash.Proof.Kind.eq _ _ _ q12 q3
   have q14 := @Cash.Proof.cLeaf (Obj.El q2) q5 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q15 := @Cash.Proof.cLeaf (Obj.El q2) q5 (Cash.Proof.pre (hlog Pitch.s) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q16 := Cash.Proof.both _ _ _ _ _ _ _ q14 q15 (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)
   have q17 := @Cash.L.unpackD (Obj.El q2) q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q9) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (hlog Pitch.s) 1 Cash.Proof.eps))) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q16 (Cash.L.packD _ _ q13))
   let q18 : (Hy ℝ) := hnatCast Geo.N0
   have q19 := Cash.Proof.preB q18 _ _ _ 1 1 (@Cash.Proof.epsL (Obj.El q2) q5 Cash.Proof.eps)
   have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q19 rfl
   have q21 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ _ _ _ (@Cash.Proof.normAtom _ _ _)) q20
   have q22 := Cash.Proof.preB q18 _ _ _ 2 2 (@Cash.Proof.epsL (Obj.El q2) q5 Cash.Proof.eps)
   have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q22 rfl
   have q24 := Cash.Proof.preB q18 _ _ _ 4 1 (@Cash.Proof.epsL (Obj.El q2) q5 Cash.Proof.eps)
   have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q24 rfl
   have q26 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q21 q23) (@Cash.Proof.normAtom (Obj.El q2) q5 q18) q25
   have q27 := Cash.Proof.preB q18 _ _ _ 5 5 (@Cash.Proof.epsL (Obj.El q2) q5 Cash.Proof.eps)
   have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q27 rfl
   have q29 := Cash.Proof.preB q18 _ _ _ 10 10 (@Cash.Proof.epsL (Obj.El q2) q5 Cash.Proof.eps)
   have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q29 rfl
   have q31 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q26 q28) q30
   have q32 := Cash.Proof.preB q18 _ _ _ 20 20 (@Cash.Proof.epsL (Obj.El q2) q5 Cash.Proof.eps)
   have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q32 rfl
   have q34 := @Cash.Proof.normAtom (Obj.El q2) q5 (Slack 630000000)
   have q35 := @Cash.Proof.cLeaf (Obj.El q2) q5 (Cash.Proof.pre (Slack 630000000) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q36 := @Cash.Proof.aj (Obj.El q2) q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q18 40 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Slack 630000000) 1 Cash.Proof.eps))
   have q37 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q31 q33) (Cash.Proof.normNeg _ _ _ q34 q35) q36
   have q38 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q37 this
   have q39 := @Cash.Proof.normAtom (Obj.El q2) q5 (hlog (hexp (Slack 630000000)))
   let q40 := Cash.Proof.pre (hlog (hexp (Slack 630000000))) 1 Cash.Proof.eps
   have q41 := @Cash.Proof.cLeaf (Obj.El q2) q5 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q42 := @Cash.Proof.aj (Obj.El q2) q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Slack 630000000) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q40)
   have q43 := Cash.Proof.normSub _ _ _ _ _ q34 (Cash.Proof.normNeg _ _ _ q39 q41) q42
   have q44 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q43 (And.right (Cash.L.HRules.exp (Slack 630000000)))
   have q45 := Cash.Proof.hadd _ _ _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q38)) (Cash.L.unpackD _ _ (Cash.L.packD _ _ q44)) (@Cash.Proof.right0 _ _ _ _ _ _ _ (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl)
     (@Cash.Proof.azr _ _ _)) (@Cash.Proof.aj _ _ _ _))
   let q48 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre Pitch.s⁻¹ 1 Cash.Proof.eps)
   have q49 := And.right (@Cash.Rules.inv_rule (Obj.El q2) q5 Pitch.s)
   have q51 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q5 Pitch.s) (@Cash.Proof.normAtom (Obj.El q2) q5 Pitch.s) (@Cash.Proof.normAtom (Obj.El q2) q5 (Pitch.s⁻¹))
   have q52 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Obj.El q2) q5) (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)
   have q53 := Cash.Proof.normSub _ _ _ _ _ q51 q52 (@Cash.Proof.azr (Obj.El q2) q5 q48)
   have q58 := @Cash.Proof.cLeaf (Obj.El q2) q5 (Cash.Proof.pre Pitch.s 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q59 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q5 Pitch.s) q58
   have q60 := @Cash.Proof.azl (Obj.El q2) q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre Pitch.s 1 Cash.Proof.eps))
   have q61 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Obj.El q2) q5) q59 q60
   have q63 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Obj.El q2) q5) (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)
   have q64 := @Cash.Proof.azr (Obj.El q2) q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre Pitch.s 1 Cash.Proof.eps))
   have q65 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q5 Pitch.s) q63 q64
   have q66 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q65 (And.left Pitch.str)
   have q68 := fun (q57 : Pitch.s ≤ 0) => have q62 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q61 q57 :); have q67 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q62) (Cash.L.negD _ _ 1 q58 (Cash.L.packD _ _ q66)) :);
     (Cash.L.botD _ q67 :)
   have q69 := fun (q47 : Cash.L.D q48 6) => have q56 := (fun (q50 : 0 < Pitch.s⁻¹) => have q54 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q53 q50 :); have q55 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q54) q47 :);
     (Cash.L.botD _ q55 :) :); (Or.elim (And.left (And.right q49)) q56 q68 :)
   have q70 := @Cash.Proof.normAtom (Obj.El q2) q5 (hexp (Slack 630000000))
   have q71 := @Cash.Proof.cLeaf (Obj.El q2) q5 (Cash.Proof.pre Pitch.s⁻¹ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q72 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q5 (Pitch.s⁻¹)) q71
   have q73 := Cash.Proof.normSub _ _ _ _ _ q70 q72 (@Cash.Proof.aj _ _ _ _)
   have q77 := @Cash.Proof.cLeaf (Obj.El q2) q5 q40 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q78 := Cash.Proof.both _ _ _ _ _ _ _ q10 q77 (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)
   have q80 := @Cash.Proof.cLeaf (Obj.El q2) q5 (Cash.Proof.pre q18 40 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q81 := Cash.Proof.normNeg _ _ _ (Cash.Proof.powDouble _ _ _ _ q31 q33) q80
   have q82 := @Cash.Proof.aj (Obj.El q2) q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q18 40 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (hlog Pitch.s) 1 Cash.Proof.eps))
   have q83 := Cash.Proof.normSub _ _ _ _ _ q81 (Cash.Proof.normNeg _ _ _ q6 q7) q82
   have q84 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q83 (And.right Pitch.str)
   have q85 := @Cash.Proof.cLeaf (Obj.El q2) q5 (Cash.Proof.pre q18 40 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q86 := Cash.Proof.both _ _ _ _ _ _ _ q85 q15 (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)
   have q87 := @Cash.L.unpackD (Obj.El q2) q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q18 40 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (hlog Pitch.s) 1 Cash.Proof.eps))) Cash.Proof.Kind.eq
     (Cash.L.negD _ _ 4 q86 (Cash.L.packD _ _ q84))
   have q88 := @Cash.Proof.epsR (Obj.El q2) q5 (Cash.Proof.pre q18 40 Cash.Proof.eps)
   have q89 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q88 rfl
   have q90 := @Cash.Proof.epsR (Obj.El q2) q5 (Cash.Proof.pre (hlog Pitch.s) 1 Cash.Proof.eps)
   have q91 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q90 rfl
   have q92 := Cash.Proof.heqMul _ _ _ q87 (Cash.Proof.mulL _ _ _ _ _ _ q89 q91 q82)
   have q94 := @Cash.Proof.azr (Obj.El q2) q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)
   have q95 := @Cash.Proof.aj (Obj.El q2) q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q9) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (hlog Pitch.s) 1 Cash.Proof.eps))
   have q96 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q77 q94) q95
   have q97 := @Cash.Proof.azl (Obj.El q2) q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q9) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (hlog Pitch.s) 1 Cash.Proof.eps)))
   have q100 := fun (q1 : ¬hexp (Slack 630000000) ≤ Pitch.s⁻¹) => have q74 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q73 (Cash.Proof.negLE _ _ _ q1) :); have q76 := (fun (q46 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q9)
     (Cash.Proof.leaf ⟨0, 1, 0⟩ q40)) 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkGiven _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) q39) (@Cash.L.linkGiven _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) q8)
     (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azr _ _ _)) (@Cash.Proof.left0 _ _ _ _ _ _ _ q14 (@Cash.Proof.azl _ _ _)) _ _ 1 6 (@Cash.L.topD _ _ _) (Cash.L.refute _ _ q69) (Cash.L.packD _ _ q74)
     (@Cash.L.negD _ _ _ _ 5 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ q10 (@Cash.Proof.cLeaf _ _ q40 _ _ rfl) (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)) q46) rfl :); have q79 := (@Cash.L.unpackD (Obj.El q2) q5 (Cash.Proof.node
     (Cash.Proof.leaf ⟨0, 1, 0⟩ q9) (Cash.Proof.leaf ⟨1, 0, 0⟩ q40)) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q78 (Cash.L.refute _ _ q76)) :); have q93 := (Cash.Proof.hadd _ _ _ _ _ q79 q92 (@Cash.Proof.right1 _ _ _ _ _ _ _
     (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _)) :); have q98 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q45 q93 (Cash.Proof.both _ _ _ _ _ _ _ q80 q96 q97) :);
     have q99 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q17 q98 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ q10 q7 (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q99 :)
   exact Classical.byContradiction q100)

theorem pad_fit {x} (h : Pitch.On x) :
    padCount ≤ (Transfer.Prog.read ((_ : PUnit.{1}) × Gate.Dial) (fun ρ => ℕ) (fun ρ => (delta% ρ.2).I.G) (Transfer.Prog.push PUnit.{1} (fun ρ => Gate.Dial) (fixed Gate.Dial) Transfer.Prog.empty x) (fixed ℕ) (by
                   (set_option backward.isDefEq.respectTransparency false in
                    have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Gate.Dial) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial) (fixed Gate.Dial) _ x _ q2
                      (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.I.G) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q5 :) :);
                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Gate.Dial) q6 :)
                    exact Transfer.doneClose _ _ q8))) := by
  rw [show (Transfer.Prog.read ((_ : PUnit.{1}) × Gate.Dial) (fun ρ => ℕ) (fun ρ => (delta% ρ.2).I.G) (Transfer.Prog.push PUnit.{1} (fun ρ => Gate.Dial) (fixed Gate.Dial) Transfer.Prog.empty x) (fixed ℕ) (by
               (set_option backward.isDefEq.respectTransparency false in
                have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Gate.Dial) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial) (fixed Gate.Dial) _ x _ q2
                  (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.I.G) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q5 :) :);
                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Gate.Dial) q6 :)
                exact Transfer.doneClose _ _ q8))) = Drum.G from Eq.trans (by (suffices q0 : ∀ {x : Gate.Dial}, x.I.G = x.I.G from (by
                                                                                  set_option backward.isDefEq.respectTransparency false in
                                                                                  have q11 := fun (q4 : ShelfModel.Stage) => have q9 := (fun (q5 : ShelfModel.Sample → Gate.Dial) (q6 : Rep q4 x q5) => have q7 := (Transfer.Prog.models_push _
                                                                                    (fun ρ => Gate.Dial) (fixed Gate.Dial) _ x _ q5 (@Transfer.Prog.models_empty q4) q6 :); have q8 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.I.G) _
                                                                                    (fixed ℕ) _ q7 (@Transfer.tr_std q4 Type ℕ) :); (Transfer.doneBase q4 _ q8 :) :);
                                                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 Type Gate.Dial) q9 :)
                                                                                  have q21 := fun (q14 : ShelfModel.Stage) => have q19 := (fun (q15 : ShelfModel.Sample → Gate.Dial) (q16 : Rep q14 x q15) =>
                                                                                    have q17 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial) (fixed Gate.Dial) _ x _ q15 (@Transfer.Prog.models_empty q14) q16 :);
                                                                                    have q18 := (Transfer.Prog.fits _ (fun ρ => Inv.Scale) (fun ρ => ρ.2.I) _ (fixed Inv.Scale) _ q17 (@Transfer.tr_std q14 Type Inv.Scale) :);
                                                                                    (Transfer.doneBase q14 _ q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 Type Gate.Dial) q19 :)
                                                                                  have q22 := Transfer.doneClose _ _ q21
                                                                                  have q23 := Drum.On._proof_3 (Transfer.Prog.read ((_ : PUnit.{1}) × Gate.Dial) (fun ρ => Inv.Scale) (fun ρ => ρ.2.I) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                                    Gate.Dial) (fixed Gate.Dial) Transfer.Prog.empty x) (fixed Inv.Scale) q22)
                                                                                  have q29 := fun (q1 : ShelfModel.Stage) => have q27 := (fun (q2 : ShelfModel.Sample → Gate.Dial) (q3 : Rep q1 x q2) =>
                                                                                    have q12 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial) (fixed Gate.Dial) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                                                                    have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q11) _ q12 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ q23 _
                                                                                    (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_read q1 _ _ _ _ _ q22 _ q12)) :);
                                                                                    have q26 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q13 q24) (fun (q25 : ShelfModel.Sample) => @q0 (q2 q25)) :); (Transfer.doneBase q1 _ q26 :) :);
                                                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Gate.Dial) q27 :)
                                                                                  exact Transfer.doneClose _ _ q29); clear x h; intro x); rfl) h.drum.2.2.1]
  exact_mod_cast (show (padCount : ℝˢ) ≤ Drum.G by (set_option backward.isDefEq.respectTransparency false in
                                                    have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                    let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                    have q6 := fun (q2 : Tropic.Good q4 false false (Tropic.Step.one q4)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                                    let q7 := Ej 55
                                                    let q8 := Tropic.Op.sub q4 (Ej 0) q7
                                                    let q9 := Q 510000000
                                                    let q10 : (Tropic.Basis q4) := { base := 23, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => q7) fun h =>
                                                                                       Tropic.Step.cost q4 (Ej 14))) (Tropic.fork q4 3 (fun h => Ej 14) (Tropic.fork q4 4 (fun h => q8) fun h => Tropic.Op.sub q4 (Ej 0) q9))) (Tropic.fork q4 8
                                                      (Tropic.fork q4 6 (fun h => q9) (Tropic.fork q4 7 (fun h => Ej 0) fun h => Tropic.Op.sub q4 (hnatCast padCount) (hnatCast Drum.G))) (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h =>
                                                      hnatCast Drum.G) fun h => hnatCast padCount) (Tropic.fork q4 11 (fun h => Tropic.Op.sub q4 (hnatCast padCount) (Ej 14)) fun h => Tropic.Op.sub q4 (hnatCast Drum.G) q7))) }
                                                    have q11 := Tropic.spot_intro q4 q10 0 (Tropic.Step.one q4) 23 rfl rfl
                                                    have q12 := Tropic.Mag.ofUnit _ _ (Ej 14) _ (Tropic.Mag.ofOne _ _ _ q11)
                                                    have q13 := Tropic.spot_intro q4 q10 2 (Tropic.Step.cost q4 (Ej 14)) 23 rfl rfl
                                                    have q14 := Tropic.Mag.marked _ _ _ _ _ q13 (Tropic.Mag.rootMark q4 (Ej 14))
                                                    have q15 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 14 rfl)
                                                    have q16 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 0) (Ej 14) (Tropic.Step.one q4)) (@Iff.refl _) q15
                                                    let q17 := Tropic.Step.two q4
                                                    have q18 := Tropic.Mag.weak _ _ _ q17 _ _ (Tropic.spot_intro q4 q10 3 (Ej 14) 23 rfl rfl) _ _ q13 (Tropic.Step.cost_lb q4 (Ej 14)) (Tropic.Step.cmp_z _ _ _ _ q16) (Tropic.Mag.twoMark q4
                                                      (Ej 14))
                                                    have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q10 _ _ (@Tropic.spot_intro q4 q10 5 _ 23 rfl rfl) q9 _ (@Tropic.spot_intro q4 q10 6 q9 23 rfl rfl) _ _
                                                      (@Tropic.spot_intro q4 q10 7 _ 23 rfl rfl) (@Tropic.Op.subRow q4 _ q9)) _ (@Tropic.Lin.rzNeg q4 q10 _ (@Tropic.Lin.radd q4 q10 q8 _ (Tropic.spot_intro q4 q10 4 q8 23 rfl rfl) q7 _
                                                      (Tropic.spot_intro q4 q10 1 q7 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q10 7 _ 23 rfl rfl) (@Tropic.Op.subRow q4 _ q7)))
                                                    have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q10 _ (@Tropic.Lin.radd q4 q10 _ _ (@Tropic.spot_intro q4 q10 8 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q10 9 _ 23 rfl rfl) _ _
                                                      (@Tropic.spot_intro q4 q10 10 _ 23 rfl rfl) (@Tropic.Op.subRow q4 _ _))) _ (@Tropic.Lin.radd q4 q10 _ _ (@Tropic.spot_intro q4 q10 11 _ 23 rfl rfl) _ _ (Tropic.spot_intro q4 q10 3
                                                      (Ej 14) 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q10 10 _ 23 rfl rfl) (@Tropic.Op.subRow q4 _ _))
                                                    have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q10 4 q8 23 rfl rfl) _ _ (Tropic.spot_intro q4 q10 1 q7 23 rfl rfl) _ _ (Tropic.spot_intro q4 q10 7 (Ej 0) 23 rfl rfl)
                                                      (Tropic.Op.subRow q4 (Ej 0) q7)
                                                    have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q10 _ (@Tropic.Lin.radd q4 q10 _ _ (@Tropic.spot_intro q4 q10 5 _ 23 rfl rfl) q9 _ (Tropic.spot_intro q4 q10 6 q9 23 rfl rfl) _ _
                                                      (@Tropic.spot_intro q4 q10 7 _ 23 rfl rfl) (@Tropic.Op.subRow q4 _ q9))) _ q24
                                                    have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q10 _ (@Tropic.Lin.radd q4 q10 _ _ (@Tropic.spot_intro q4 q10 12 _ 23 rfl rfl) q7 _ (Tropic.spot_intro q4 q10 1 q7 23 rfl rfl) _ _
                                                      (@Tropic.spot_intro q4 q10 9 _ 23 rfl rfl) (@Tropic.Op.subRow q4 _ q7))) _ q25
                                                    have q27 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q23 _ q26)
                                                    have q34 := Tropic.spot_intro q4 q10 11 (Tropic.Op.sub q4 (hnatCast padCount) (Ej 14)) 23 rfl rfl
                                                    have q35 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 (hnatCast padCount) (Ej 14))) (Tropic.Op.eqSub q4 (hnatCast padCount) (Ej 14)) (EjN_cast 14)
                                                    have q36 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ q34 (Tropic.Step.of_zero _ _ true q35)
                                                    have q37 := Tropic.spot_intro q4 q10 12 (Tropic.Op.sub q4 (hnatCast Drum.G) q7) 23 rfl rfl
                                                    have q38 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ q7) (@EjN_cast _))
                                                    have q39 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))) q36 (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q37 q38)
                                                    have q40 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 (Ej 0) q9)) (Tropic.Op.eqSub q4 (Ej 0) q9) (And.left (And.right (Ej_trigger 0)))
                                                    have q41 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (@Tropic.spot_intro q4 q10 5 _ 23 rfl rfl) (Tropic.Step.of_zero _ _ false q40)
                                                    have q42 := @Iff.mp _ (Tropic.Good q4 true true q8) (Tropic.Op.leSub q4 (Ej 0) q7) (@And.left _ _ (@Ej_trigger _))
                                                    have q43 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q4 q10 4 q8 23 rfl rfl) q42
                                                    have q44 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 5)) q41 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) q43
                                                    have q51 := fun (q49 : Tropic.Good q4 false false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q4 true true q9) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q9) (@And.left _ _ (@Q_large _))
                                                      (Tropic.Step.of_zero q4 q9 true q49)
                                                    have q53 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 14) 55 rfl)
                                                    have q54 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 14) q7 (Tropic.Step.one q4)) (@Iff.refl _) q53
                                                    have q58 := Tropic.checked q4 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2))
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))
                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))))))) 23 rfl rfl
                                                    have q64 := Tropic.Lin.ofGood _ _ false q7 true _ _ (@Tropic.spot_intro q4 q10 5 _ 23 rfl rfl) q40
                                                    have q73 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))) (@Tropic.Lin.ofGood q4 q10 _ q8 _ _ _ q34 (Tropic.Step.of_zero _ _ true q35)) (Tropic.Pack.spot
                                                      (Nat.pow 23 12)) (@Tropic.Lin.ofGood q4 q10 _ q8 _ _ _ q37 q38)
                                                    have q76 := fun (q74 : ¬Tropic.Good q4 true false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q4 true true q9) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q9) (@And.left _ _ (@Q_large _))
                                                      (Tropic.Step.sign_cover _ _ q74)
                                                    have q77 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q4 q10 6 q9 23 rfl rfl) (Classical.byContradiction q76)
                                                    have q78 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 6)) q77 (Tropic.Pack.spot (Nat.pow 23 5)) (@Tropic.Lin.ofGood q4 q10 _ q8 _ _ _ (@Tropic.spot_intro q4 q10 5 _ 23 rfl rfl)
                                                      (Tropic.Step.of_zero _ _ false q40))
                                                    have q89 := Tropic.checked q4 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2))
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))
                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))))))) 23 rfl rfl
                                                    have q91 := fun (q1 : ¬LE.le (α := Hy ℝ) (hnatCast padCount) (hnatCast Drum.G)) => have q30 := (fun (q28 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 (hnatCast padCount)
                                                      (hnatCast Drum.G))) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ _) (@Tropic.Step.sign_cover q4 _ q28)) :); have q31 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _
                                                      (@Tropic.spot_intro q4 q10 8 _ 23 rfl rfl) (Classical.byContradiction q30) :); have q47 := (fun (q22 : ¬Tropic.Promo q4 true q9 (Ej 14)) => have q32 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                      (Tropic.spot_intro q4 q10 3 (Ej 14) 23 rfl rfl) q22 :); have q33 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 8)) q31 (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 23 3))) q32 :); have q45 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q27 _ q33) _ (Tropic.Lin.plus _ _ _ _ _ q39 _ q44) :); (Tropic.Lin.finish q4 q10 true q9 true
                                                      (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.spot_intro q4 q10 6 q9 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                      (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                      (Nat.pow 23 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.spot
                                                      (Nat.pow 23 12))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))))) q45 0 (@Tropic.checked q4 q10 _ 23 rfl rfl) (@Iff.mp _ _
                                                      (@Tropic.Op.ltNot q4 _ q9) (@And.left _ _ (@Q_large _))) :) :); have q48 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q47) :); have q52 := (Tropic.Mag.weak _ _ _ q17 _ _
                                                      (Tropic.spot_intro q4 q10 6 q9 23 rfl rfl) _ _ (Tropic.spot_intro q4 q10 3 (Ej 14) 23 rfl rfl) q48 q51 (Tropic.Mag.twoMark q4 (Ej 14)) :); have q60 := (fun
                                                      (q21 : Tropic.Cmp q4 q17 q7 q9) => have q55 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q10 1 q7 23 rfl rfl) _ _ (Tropic.spot_intro q4 q10 6 q9 23 rfl rfl) q21
                                                      (Tropic.Step.cmp_z _ _ _ _ q54) (Tropic.Mag.twoMark q4 (Ej 14)) :); have q56 := (Tropic.Mag.plus _ _ _ _ q18 _ (Tropic.Mag.plus _ _ _ _ q52 _ q55) :);
                                                      have q57 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q12 _ q14) _ q56 :); have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _
                                                      (Tropic.spot_intro q4 q10 1 q7 23 rfl rfl) q54 q6 _ q57 q58 :); (Tropic.Mag.finish _ _ q59 :) :); have q61 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                      (Tropic.spot_intro q4 q10 6 q9 23 rfl rfl) q60 :); have q62 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q7 _ q20) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 23 6))) q61 :); have q67 := (fun (q19 : ¬Tropic.Cmp q4 q17 q7 q8) => have q63 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q10 4 q8 23 rfl rfl) q19 :);
                                                      have q65 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) q64 (Tropic.Pack.spot (Nat.pow 23 4)) q63 :); (Tropic.Lin.finish q4 q10 false q7 true
                                                      (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.spot_intro q4 q10 1 q7 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                      (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                      (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.plus
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.spot (Nat.pow 23 4)))) (Tropic.Lin.plus _ _ _ _ _ q62 _ q65) 0 (@Tropic.checked q4 q10 _ 23 rfl rfl)
                                                      (Tropic.Step.cmp_z _ _ _ _ q54) :) :); have q68 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q10 1 q7 23 rfl rfl) _ _ (Tropic.spot_intro q4 q10 4 q8 23 rfl rfl)
                                                      (Classical.byContradiction q67) (Tropic.Step.cmp_z _ _ _ _ q54) (Tropic.Mag.twoMark q4 (Ej 14)) :); have q82 := (fun (q80 : Tropic.Good q4 true false q8) => Tropic.Step.cmp_link _ _ _ _
                                                      (Classical.byContradiction q67) (Tropic.Step.cmp_z _ _ _ _ q54) (Tropic.Step.sign_zero _ _ q80 q42) :); have q84 := (fun (q69 : ¬Tropic.Cmp q4 q17 q8 (Ej 14)) =>
                                                      have q70 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q10 3 (Ej 14) 23 rfl rfl) q69 :); have q71 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 8))
                                                      (@Tropic.Lin.ofGood q4 q10 _ q8 _ _ _ (@Tropic.spot_intro q4 q10 8 _ 23 rfl rfl) (Classical.byContradiction q30)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) q70 :);
                                                      have q72 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q10 _ q8 _ (Tropic.Lin.rzPlus _ _ _ q23 _ q26)) _ q71 :); have q79 := (Tropic.Lin.plus _ _ _ _ _ q72 _
                                                      (Tropic.Lin.plus _ _ _ _ _ q73 _ q78) :); (Tropic.Lin.finish q4 q10 true q8 false (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.spot_intro q4 q10 4 q8 23 rfl rfl) (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 9)))
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 23 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 1)))
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot
                                                      (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 1)))
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))))) (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot
                                                      (Nat.pow 23 5))))) q79 0 (@Tropic.checked q4 q10 _ 23 rfl rfl) q82 :) :); have q85 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q67) (Tropic.Step.cmp_z _ _ _ _ q54) :);
                                                      have q86 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q10 4 q8 23 rfl rfl) _ _ (Tropic.spot_intro q4 q10 3 (Ej 14) 23 rfl rfl) (Classical.byContradiction q84) q85
                                                      (Tropic.Mag.twoMark q4 (Ej 14)) :); have q87 := (Tropic.Mag.plus _ _ _ _ q18 _ (Tropic.Mag.plus _ _ _ _ q68 _ q86) :); have q88 := (Tropic.Mag.plus _ _ _ _
                                                      (Tropic.Mag.plus _ _ _ _ q12 _ q14) _ q87 :); have q90 := (Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ (Tropic.spot_intro q4 q10 1 q7 23 rfl rfl) q54 q6 _ q88 q89 :);
                                                      (Tropic.Mag.finish _ _ q90 :)
                                                    exact Classical.byContradiction q91))

theorem prime_fit {x} (h : Pitch.On x) :
    HFinset.card z.primes ≤ (Transfer.Prog.read ((_ : PUnit.{1}) × Gate.Dial) (fun ρ => ℕ) (fun ρ => (delta% ρ.2).I.l) (Transfer.Prog.push PUnit.{1} (fun ρ => Gate.Dial) (fixed Gate.Dial) Transfer.Prog.empty x) (fixed ℕ) (by
                                (set_option backward.isDefEq.respectTransparency false in
                                 have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Gate.Dial) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial) (fixed Gate.Dial) _ x _ q2
                                   (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.I.l) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q5 :) :);
                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Gate.Dial) q6 :)
                                 exact Transfer.doneClose _ _ q8))) := by
  rw [show (Transfer.Prog.read ((_ : PUnit.{1}) × Gate.Dial) (fun ρ => ℕ) (fun ρ => (delta% ρ.2).I.l) (Transfer.Prog.push PUnit.{1} (fun ρ => Gate.Dial) (fixed Gate.Dial) Transfer.Prog.empty x) (fixed ℕ) (by
               (set_option backward.isDefEq.respectTransparency false in
                have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Gate.Dial) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial) (fixed Gate.Dial) _ x _ q2
                  (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.I.l) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q5 :) :);
                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Gate.Dial) q6 :)
                exact Transfer.doneClose _ _ q8))) = Drum.l from Eq.trans (by (suffices q0 : ∀ {x : Gate.Dial}, x.I.l = x.I.l from (by
                                                                                  set_option backward.isDefEq.respectTransparency false in
                                                                                  have q11 := fun (q4 : ShelfModel.Stage) => have q9 := (fun (q5 : ShelfModel.Sample → Gate.Dial) (q6 : Rep q4 x q5) => have q7 := (Transfer.Prog.models_push _
                                                                                    (fun ρ => Gate.Dial) (fixed Gate.Dial) _ x _ q5 (@Transfer.Prog.models_empty q4) q6 :); have q8 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.I.l) _
                                                                                    (fixed ℕ) _ q7 (@Transfer.tr_std q4 Type ℕ) :); (Transfer.doneBase q4 _ q8 :) :);
                                                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 Type Gate.Dial) q9 :)
                                                                                  have q21 := fun (q14 : ShelfModel.Stage) => have q19 := (fun (q15 : ShelfModel.Sample → Gate.Dial) (q16 : Rep q14 x q15) =>
                                                                                    have q17 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial) (fixed Gate.Dial) _ x _ q15 (@Transfer.Prog.models_empty q14) q16 :);
                                                                                    have q18 := (Transfer.Prog.fits _ (fun ρ => Inv.Scale) (fun ρ => ρ.2.I) _ (fixed Inv.Scale) _ q17 (@Transfer.tr_std q14 Type Inv.Scale) :);
                                                                                    (Transfer.doneBase q14 _ q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 Type Gate.Dial) q19 :)
                                                                                  have q22 := Transfer.doneClose _ _ q21
                                                                                  have q23 := Drum.On._proof_2 (Transfer.Prog.read ((_ : PUnit.{1}) × Gate.Dial) (fun ρ => Inv.Scale) (fun ρ => ρ.2.I) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                                    Gate.Dial) (fixed Gate.Dial) Transfer.Prog.empty x) (fixed Inv.Scale) q22)
                                                                                  have q29 := fun (q1 : ShelfModel.Stage) => have q27 := (fun (q2 : ShelfModel.Sample → Gate.Dial) (q3 : Rep q1 x q2) =>
                                                                                    have q12 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial) (fixed Gate.Dial) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                                                                    have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q11) _ q12 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ q23 _
                                                                                    (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_read q1 _ _ _ _ _ q22 _ q12)) :);
                                                                                    have q26 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q13 q24) (fun (q25 : ShelfModel.Sample) => @q0 (q2 q25)) :); (Transfer.doneBase q1 _ q26 :) :);
                                                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Gate.Dial) q27 :)
                                                                                  exact Transfer.doneClose _ _ q29); clear x h; intro x); rfl) h.drum.2.1]
  exact_mod_cast (show (HFinset.card z.primes : ℝˢ) ≤ Drum.l by (set_option backward.isDefEq.respectTransparency false in
                                                                 let q2 : (Hy ℝ) := hnatCast (HFinset.card z.primes)
                                                                 have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                 let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                 let q6 := Q 200000000
                                                                 have q8 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _
                                                                   (@Q_large _)) (Tropic.Step.of_zero q5 q6 true q3)
                                                                 let q9 := Tropic.Step.one q5
                                                                 have q10 := Tropic.Step.cmp_link q5 (Scale.v U) q6 q9 (@And.right _ _ (@QS_cmp _)) q8
                                                                 let q12 := Tropic.Step.two q5
                                                                 let q13 := Q 510000000
                                                                 let q14 := Tropic.Step.cost q5 (Scale.v U)
                                                                 have q15 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                 let q16 : (Tropic.Basis q5) := { base := 19, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q14) (Tropic.fork q5 1 (fun h => q9) fun h => Scale.v U))
                                                                                                    (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q13) fun h => q2) (Tropic.fork q5 5 (fun h => Tropic.Op.sub q5 q2 (hnatCast Drum.l)) fun h =>
                                                                                                    hnatCast Drum.l))) (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 (hnatCast Drum.l) (Ej 15)) (Tropic.fork q5 8 (fun h =>
                                                                   Ej 15) fun h => Tropic.Op.sub q5 (Ej 0) (Ej 15))) (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => Ej 0) fun h => Tropic.Op.sub q5 (Ej 0) q13) (Tropic.fork q5 12 (fun h => 2)
                                                                   fun h => Tropic.Op.sub q5 2 (Scale.v U)))) }
                                                                 have q17 := Tropic.spot_intro q5 q16 5 (Tropic.Op.sub q5 q2 (hnatCast Drum.l)) 19 rfl rfl
                                                                 have q18 := Tropic.spot_intro q5 q16 6 (hnatCast Drum.l) 19 rfl rfl
                                                                 have q19 := Tropic.Lin.radd _ _ _ _ q17 _ _ q18 _ _ (Tropic.spot_intro q5 q16 4 q2 19 rfl rfl) (Tropic.Op.subRow q5 q2 (hnatCast Drum.l))
                                                                 have q20 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q5 q16 _ _ (@Tropic.spot_intro q5 q16 7 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 8 _ 19 rfl rfl) _ _ q18
                                                                   (@Tropic.Op.subRow q5 _ _))
                                                                 have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q19) _ q20
                                                                 have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q16 _ _ (@Tropic.spot_intro q5 q16 9 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 8 _ 19 rfl rfl) _ _
                                                                   (@Tropic.spot_intro q5 q16 10 _ 19 rfl rfl) (@Tropic.Op.subRow q5 _ _)) _ (@Tropic.Lin.rzNeg q5 q16 _ (@Tropic.Lin.radd q5 q16 _ _
                                                                   (@Tropic.spot_intro q5 q16 11 _ 19 rfl rfl) q13 _ (@Tropic.spot_intro q5 q16 3 q13 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 10 _ 19 rfl rfl) (@Tropic.Op.subRow q5 _ q13)))
                                                                 have q23 := Tropic.Lin.ofZero _ _ true q13 _ (Tropic.Lin.rzPlus _ _ _ q21 _ q22)
                                                                 have q30 := Tropic.spot_intro q5 q16 7 (Tropic.Op.sub q5 (hnatCast Drum.l) (Ej 15)) 19 rfl rfl
                                                                 have q31 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 (hnatCast Drum.l) (Ej 15))) (Tropic.Op.eqSub q5 (hnatCast Drum.l) (Ej 15)) (EjN_cast 15)
                                                                 have q32 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ q30 (Tropic.Step.of_zero _ _ false q31)
                                                                 have q33 := Tropic.spot_intro q5 q16 9 (Tropic.Op.sub q5 (Ej 0) (Ej 15)) 19 rfl rfl
                                                                 have q34 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (Ej 0) (Ej 15))) (Tropic.Op.leSub q5 (Ej 0) (Ej 15)) (@And.left _ _ (@Ej_trigger _))
                                                                 have q35 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 (Ej 0) q13)) (Tropic.Op.eqSub q5 (Ej 0) q13) (And.left (And.right (Ej_trigger 0)))
                                                                 have q36 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (@Tropic.spot_intro q5 q16 11 _ 19 rfl rfl) (Tropic.Step.of_zero _ _ false q35)
                                                                 have q37 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q33 q34) (Tropic.Pack.spot (Nat.pow 19 11)) q36
                                                                 have q38 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 7)) q32 _ q37
                                                                 have q42 := @Nat.le_of_ble_eq_true (Nat.succ 200000000) 510000000 rfl
                                                                 have q43 := @Iff.mp _ (¬Tropic.Cmp q5 q6 q13 q9) (@Iff.refl _) (Q_gap q42)
                                                                 have q45 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q16 1 q9 19 rfl rfl)
                                                                 have q46 := Tropic.Mag.ofUnit _ _ q6 _ (Tropic.Mag.negUnit _ _ _ q45)
                                                                 have q47 := Tropic.spot_intro q5 q16 2 (Scale.v U) 19 rfl rfl
                                                                 have q49 := Tropic.Mag.ofUnit _ _ q12 _ (Tropic.Mag.negUnit _ _ _ q45)
                                                                 have q52 := fun (q50 : Tropic.Good q5 false false q14) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q50)
                                                                 have q57 := @Iff.mp _ (¬Tropic.Cmp q5 q12 q13 q9) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                                                 have q58 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus
                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4))
                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))))) 19 rfl rfl
                                                                 have q63 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzPlus q5 q16 _ (@Tropic.Lin.rscale q5 q16 _ _ (@Tropic.spot_intro q5 q16 12 _ 19 rfl rfl) q9 _
                                                                   (Tropic.spot_intro q5 q16 1 q9 19 rfl rfl) 1 2 (@Tropic.Op.castRow q5 2)) _ (@Tropic.Lin.radd q5 q16 _ _ (@Tropic.spot_intro q5 q16 13 _ 19 rfl rfl) _ _ q47 _ _
                                                                   (@Tropic.spot_intro q5 q16 12 _ 19 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
                                                                 have q64 := Tropic.spot_intro q5 q16 13 (Tropic.Op.sub q5 2 (Scale.v U)) 19 rfl rfl
                                                                 have q65 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 2 (Scale.v U))) (Tropic.Op.leSub q5 2 (Scale.v U)) (Scale.two_le (QS 200000000))
                                                                 have q68 := fun (q62 : ¬Tropic.Promo q5 true q9 (Scale.v U)) => have q66 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))
                                                                   (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q47 q62) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q64 q65) :);
                                                                   (Tropic.Lin.finish q5 q16 true q9 true (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q5 q16 1 q9 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                      (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                      (Tropic.Pack.spot (Nat.pow 19 13)) (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                      (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))))) (Tropic.Lin.plus _ _ _ _ _ q63 _ q66) 1 (@Tropic.checked q5 q16 _ 19 rfl rfl)
                                                                      (Tropic.Step.pos_one q5) :)
                                                                 have q69 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q68)
                                                                 have q70 := Tropic.Mag.weak _ _ _ _ _ _ q47 _ _ (Tropic.spot_intro q5 q16 1 q9 19 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q12 _ _ q69 q10)
                                                                   (Tropic.Mag.rootMark q5 q6)
                                                                 have q76 := fun (q1 : ¬q2 ≤ hnatCast Drum.l) => have q27 := (fun (q25 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 q2 (hnatCast Drum.l))) => q1 (@Iff.mpr _ _
                                                                   (@Tropic.Op.leSub q5 q2 _) (@Tropic.Step.sign_cover q5 _ q25)) :); have q28 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q17 (Classical.byContradiction q27) :); have q41 := (fun
                                                                   (q11 : ¬Tropic.Cmp q5 q12 q13 q2) => have q24 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q16 4 q2 19 rfl rfl) q11 :);
                                                                   have q29 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) q24 (Tropic.Pack.spot (Nat.pow 19 5)) q28 :);
                                                                   have q39 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q23 _ q29) _ q38 :); (Tropic.Lin.finish q5 q16 true q13 true (Tropic.Pack.spot (Nat.pow 19 3))
                                                                   (@Tropic.spot_intro q5 _ 3 q13 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                   (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))))) (Tropic.Pack.plus
                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))))
                                                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 11)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                   (Nat.pow 19 10))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                   (Nat.pow 19 7)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.spot (Nat.pow 19 11))))) q39 0 (@Tropic.checked q5 q16 _ 19 rfl rfl)
                                                                   (@Iff.mp _ _ (@Tropic.Op.ltNot q5 _ q13) (@And.left _ _ (@Q_large _))) :) :); have q44 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41)
                                                                   (Tropic.Step.cmp_z _ _ _ _ q43) :); have q56 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 3 q13 19 rfl rfl) _ _ (Tropic.spot_intro q5 q16 4 q2 19 rfl rfl)
                                                                   (Classical.byContradiction q41) (Tropic.Step.cmp_z _ _ _ _ q43) (Tropic.Mag.rootMark q5 q12) :); have q60 := (fun (q48 : Tropic.Cmp q5 q12 q14 q9) =>
                                                                   have q53 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 0 q14 19 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q9 19 rfl rfl) q48 q52 (Tropic.Mag.rootMark q5 q12) :);
                                                                   have q54 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q16 0 q14 19 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q49 _ q53) (@Tropic.checked q5 q16 _ 19 rfl rfl) :);
                                                                   have q55 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 4 q2 19 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q9 19 rfl rfl) (@Scale.light_mod _ _ _
                                                                   (light_u z)) q44 q54 :); have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 1 q9 19 rfl rfl) _ _ (Tropic.spot_intro q5 q16 3 q13 19 rfl rfl) q57 q10 _
                                                                   (Tropic.Mag.plus _ _ _ _ q55 _ q56) q58 :); (Tropic.Mag.finish _ _ q59 :) :); have q61 := (Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q5 q16 0 q14 19 rfl rfl) _ _ q47
                                                                   (Tropic.Step.cost_ub _ _ q60) q52 (Tropic.Mag.twoMark q5 q6) :); have q71 := (Tropic.Mag.plus _ _ _ _ q46 _ (Tropic.Mag.plus _ _ _ _ q61 _ q70) :);
                                                                   have q72 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q16 0 q14 19 rfl rfl) _ q71 (@Tropic.checked q5 q16 _ 19 rfl rfl) :);
                                                                   have q73 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 4 q2 19 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q9 19 rfl rfl) (@Scale.light_mod _ _ _
                                                                   (light_u z)) q44 q72 :); have q74 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 3 q13 19 rfl rfl) _ _ (Tropic.spot_intro q5 q16 4 q2 19 rfl rfl)
                                                                   (Classical.byContradiction q41) (Tropic.Step.cmp_z _ _ _ _ q43) (Tropic.Mag.twoMark q5 q6) :); have q75 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                   (Tropic.spot_intro q5 q16 1 q9 19 rfl rfl) _ _ (Tropic.spot_intro q5 q16 3 q13 19 rfl rfl) q43 q10 _ (Tropic.Mag.plus _ _ _ _ q73 _ q74) q58 :);
                                                                   (Tropic.Mag.finish _ _ q75 :)
                                                                 exact Classical.byContradiction q76))

theorem depth_fit {x} (h : Pitch.On x) :
    0 ≤ z.bar ∧ 2 * z.bar ≤ (Transfer.Prog.read ((_ : PUnit.{1}) × Gate.Dial) (fun ρ => ℝ) (fun ρ => (delta% ρ.2).I.B) (Transfer.Prog.push PUnit.{1} (fun ρ => Gate.Dial) (fixed Gate.Dial) Transfer.Prog.empty x) (fixed ℝ) (by
                                (set_option backward.isDefEq.respectTransparency false in
                                 have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Gate.Dial) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial) (fixed Gate.Dial) _ x _ q2
                                   (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.I.B) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Gate.Dial) q6 :)
                                 exact Transfer.doneClose _ _ q8))) := by
  rw [show (Transfer.Prog.read ((_ : PUnit.{1}) × Gate.Dial) (fun ρ => ℝ) (fun ρ => (delta% ρ.2).I.B) (Transfer.Prog.push PUnit.{1} (fun ρ => Gate.Dial) (fixed Gate.Dial) Transfer.Prog.empty x) (fixed ℝ) (by
               (set_option backward.isDefEq.respectTransparency false in
                have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Gate.Dial) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial) (fixed Gate.Dial) _ x _ q2
                  (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.I.B) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Gate.Dial) q6 :)
                exact Transfer.doneClose _ _ q8))) = Drum.B from Eq.trans (by (suffices q0 : ∀ {x : Gate.Dial}, x.I.B = x.I.B from (by
                                                                                  set_option backward.isDefEq.respectTransparency false in
                                                                                  have q11 := fun (q4 : ShelfModel.Stage) => have q9 := (fun (q5 : ShelfModel.Sample → Gate.Dial) (q6 : Rep q4 x q5) => have q7 := (Transfer.Prog.models_push _
                                                                                    (fun ρ => Gate.Dial) (fixed Gate.Dial) _ x _ q5 (@Transfer.Prog.models_empty q4) q6 :); have q8 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.I.B) _
                                                                                    (fixed ℝ) _ q7 (@Transfer.tr_std q4 Type ℝ) :); (Transfer.doneBase q4 _ q8 :) :);
                                                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 Type Gate.Dial) q9 :)
                                                                                  have q21 := fun (q14 : ShelfModel.Stage) => have q19 := (fun (q15 : ShelfModel.Sample → Gate.Dial) (q16 : Rep q14 x q15) =>
                                                                                    have q17 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial) (fixed Gate.Dial) _ x _ q15 (@Transfer.Prog.models_empty q14) q16 :);
                                                                                    have q18 := (Transfer.Prog.fits _ (fun ρ => Inv.Scale) (fun ρ => ρ.2.I) _ (fixed Inv.Scale) _ q17 (@Transfer.tr_std q14 Type Inv.Scale) :);
                                                                                    (Transfer.doneBase q14 _ q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 Type Gate.Dial) q19 :)
                                                                                  have q22 := Transfer.doneClose _ _ q21
                                                                                  have q23 := Drum.On._proof_5 (Transfer.Prog.read ((_ : PUnit.{1}) × Gate.Dial) (fun ρ => Inv.Scale) (fun ρ => ρ.2.I) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                                    Gate.Dial) (fixed Gate.Dial) Transfer.Prog.empty x) (fixed Inv.Scale) q22)
                                                                                  have q29 := fun (q1 : ShelfModel.Stage) => have q27 := (fun (q2 : ShelfModel.Sample → Gate.Dial) (q3 : Rep q1 x q2) =>
                                                                                    have q12 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial) (fixed Gate.Dial) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                                                                    have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q11) _ q12 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ q23 _
                                                                                    (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_read q1 _ _ _ _ _ q22 _ q12)) :);
                                                                                    have q26 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q13 q24) (fun (q25 : ShelfModel.Sample) => @q0 (q2 q25)) :); (Transfer.doneBase q1 _ q26 :) :);
                                                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Gate.Dial) q27 :)
                                                                                  exact Transfer.doneClose _ _ q29); clear x h; intro x); rfl) h.drum.2.2.2.2.1]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := z.bar
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Q 300000000
   have q9 := fun (q4 : Tropic.Good q6 false false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q6 true true q7) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q7) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q6 q7 true q4)
   let q10 := Tropic.Step.one q6
   have q11 := Tropic.Step.cmp_link q6 (Scale.v R) q7 q10 (@And.right _ _ (@QS_cmp _)) q9
   let q13 := Q 510000000
   let q14 := Tropic.Op.sub q6 2 (Scale.v R)
   let q15 := Tropic.Op.sub q6 (2 * q2) (Ej 1)
   let q16 : (Tropic.Basis q6) := { base := 43, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q10) (Tropic.fork q6 1 (fun h => q13) fun h => Scale.v R)) (Tropic.fork q6 3 (fun h => q14) (Tropic.fork q6 4 (fun h => 2)
                                      fun h => 2 * q2))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q2) (Tropic.fork q6 7 (fun h => q15) fun h => Ej 1)) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => Tropic.Op.sub q6 q2 (Scale.v R))
     fun h => Tropic.Op.sub q6 (Ej 0) (Ej 1)) (Tropic.fork q6 11 (fun h => Ej 0) fun h => Tropic.Op.sub q6 (Ej 0) q13))) }
   have q17 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q16 4 2 43 rfl rfl) _ _ (Tropic.spot_intro q6 q16 0 q10 43 rfl rfl) _ _ (Tropic.Op.castRow q6 2)
   have q18 := Tropic.spot_intro q6 q16 2 (Scale.v R) 43 rfl rfl
   have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q16 3 q14 43 rfl rfl) _ _ q18 _ _ (Tropic.spot_intro q6 q16 4 2 43 rfl rfl) (Tropic.Op.subRow q6 2 (Scale.v R))
   have q20 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q17 _ q19)
   have q21 := @Iff.mp _ (Tropic.Good q6 true true q14) (Tropic.Op.leSub q6 2 (Scale.v R)) (Scale.two_le (QS 300000000))
   have q22 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q6 q16 3 q14 43 rfl rfl) q21
   have q25 := fun (q12 : ¬Tropic.Promo q6 true q10 (Scale.v R)) => have q23 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q18 q12) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 3))) q22 :); (Tropic.Lin.finish q6 q16 true q10 true (Tropic.Pack.spot (Nat.pow 43 0)) (@Tropic.spot_intro q6 _ 0 q10 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                 (Nat.pow 43 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.spot (Nat.pow 43 2)))
                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3)))))
                                 (Tropic.Lin.plus _ _ _ _ _ q20 _ q23) 1 (@Tropic.checked q6 q16 _ 43 rfl rfl) (Tropic.Step.pos_one q6) :)
   have q26 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q25)
   let q27 := Tropic.Step.two q6
   have q28 := Tropic.Mag.weak _ _ _ _ _ _ q18 _ _ (Tropic.spot_intro q6 q16 0 q10 43 rfl rfl) (And.left (QS_cmp 300000000)) (Tropic.Step.cmp_link _ q27 _ _ q26 q11) (Tropic.Mag.rootMark q6 q7)
   have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q16 _ (@Tropic.Lin.rscale q6 q16 _ _ (@Tropic.spot_intro q6 q16 5 _ 43 rfl rfl) q2 _ (@Tropic.spot_intro q6 q16 6 q2 43 rfl rfl) 1 2 (@Tropic.Op.scaleMul q6 _ q2 _ 1 2 rfl
     (Tropic.Op.castRow q6 2)))) _ (@Tropic.Lin.rzNeg q6 q16 _ (@Tropic.Lin.radd q6 q16 q15 _ (@Tropic.spot_intro q6 q16 7 q15 43 rfl rfl) _ _ (@Tropic.spot_intro q6 q16 8 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q6 q16 5 _ 43 rfl rfl)
     (@Tropic.Op.subRow q6 _ _)))
   have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q6 q16 _ (@Tropic.Lin.rzNeg q6 q16 _ q17) 2) _ q30
   have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q6 q16 _ (@Tropic.Lin.radd q6 q16 _ _ (@Tropic.spot_intro q6 q16 9 _ 43 rfl rfl) _ _ q18 q2 _ (@Tropic.spot_intro q6 q16 6 q2 43 rfl rfl) (@Tropic.Op.subRow q6 q2 _)) 2) _
     (@Tropic.Lin.radd q6 q16 _ _ (@Tropic.spot_intro q6 q16 10 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q6 q16 8 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q6 q16 11 _ 43 rfl rfl) (@Tropic.Op.subRow q6 _ _))
   have q33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q16 _ (@Tropic.Lin.radd q6 q16 _ _ (@Tropic.spot_intro q6 q16 12 _ 43 rfl rfl) q13 _ (Tropic.spot_intro q6 q16 1 q13 43 rfl rfl) _ _ (@Tropic.spot_intro q6 q16 11 _ 43 rfl rfl)
     (@Tropic.Op.subRow q6 _ q13))) _ (@Tropic.Lin.rzTimes q6 q16 _ (@Tropic.Lin.rzNeg q6 q16 _ q19) 2)
   have q34 := Tropic.Lin.rzPlus _ _ _ q31 _ (Tropic.Lin.rzPlus _ _ _ q32 _ q33)
   have q35 := @Iff.mp _ (¬Tropic.Cmp q6 q27 q13 q10) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q36 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q16 0 q10 43 rfl rfl) q35
   have q37 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0))) q36 4
   have q41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q16 _ (@Tropic.Lin.radd q6 q16 _ _ (@Tropic.spot_intro q6 q16 9 _ 43 rfl rfl) _ _ q18 q2 _ (@Tropic.spot_intro q6 q16 6 q2 43 rfl rfl) (@Tropic.Op.subRow q6 q2 _))) _ q19
   have q42 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q17 _ q41)
   have q45 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q2 _) (@StageLimits.bar _ (@size z)))
   have q46 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro q6 q16 9 _ 43 rfl rfl) q45
   have q47 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 9)) q46 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3))) q22
   have q49 := fun (q40 : ¬Tropic.Good q6 true false q2) => have q43 := (Tropic.Lin.ofGood _ _ true q10 true _ _ (Tropic.spot_intro q6 q16 6 q2 43 rfl rfl) (Tropic.Step.sign_cover _ _ q40) :); have q44 := (Tropic.Lin.plus _ _ _ _ _ q42
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6))) q43 :); (Tropic.Lin.finish q6 q16 true q10 true (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.spot_intro q6 q16 0 q10 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 0)) 2))) (Tropic.Pack.plus
                                                                     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 9)) (Tropic.Pack.spot (Nat.pow 43 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                     (Nat.pow 43 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.spot (Nat.pow 43 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                     (Nat.pow 43 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 9)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                     (Nat.pow 43 3))))) (Tropic.Lin.plus _ _ _ _ _ q44 _ q47) 1 (@Tropic.checked q6 q16 _ 43 rfl rfl) (Tropic.Step.pos_one q6) :)
   have q57 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q2 _) (@StageLimits.bar _ (@size z)))
   have q58 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (@Tropic.spot_intro q6 q16 9 _ 43 rfl rfl) q57
   have q59 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 9))) q58 2
   have q60 := Tropic.spot_intro q6 q16 10 (Tropic.Op.sub q6 (Ej 0) (Ej 1)) 43 rfl rfl
   have q61 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Ej 0) (Ej 1))) (Tropic.Op.leSub q6 (Ej 0) (Ej 1)) (@And.left _ _ (@Ej_trigger _))
   have q62 := Tropic.Lin.plus _ _ _ _ _ q59 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q60 q61)
   have q63 := @Iff.mp _ (Tropic.Good q6 false false (Tropic.Op.sub q6 (Ej 0) q13)) (Tropic.Op.eqSub q6 (Ej 0) q13) (And.left (And.right (Ej_trigger 0)))
   have q64 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (@Tropic.spot_intro q6 q16 12 _ 43 rfl rfl) (Tropic.Step.of_zero _ _ false q63)
   have q71 := @Nat.le_of_ble_eq_true (Nat.succ 300000000) 510000000 rfl
   have q72 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q13 q10) (@Iff.refl _) (Q_gap q71)
   have q77 := fun (q75 : ¬Tropic.Good q6 true false q10) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q75)
   have q78 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q6 q16 0 q10 43 rfl rfl) (Classical.byContradiction q77)
   have q79 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 0)) q78 2
   have q90 := Tropic.checked q6 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3))))))) 43 rfl rfl
   have q92 := fun (q1 : ¬(0 ≤ q2 ∧ 2 * q2 ≤ Drum.B)) => have q51 := (fun (q39 : ¬Tropic.Good q6 true false q15) => have q50 := (@And.intro (0 ≤ q2) _ (Classical.byContradiction q49) (@Iff.mpr _ _ (@Tropic.Op.leSub q6 _ _)
     (@Tropic.Step.sign_cover q6 q15 q39)) :); (q1 q50 :) :); have q53 := (fun (q38 : Tropic.Promo q6 false q13 q15) => Tropic.Step.promo_sign _ _ _ _ q38 (Classical.byContradiction q51) :); have q54 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q6 q16 7 q15 43 rfl rfl) q53 :); have q55 := (Tropic.Lin.plus _ _ _ _ _ q37 (Tropic.Pack.spot (Nat.pow 43 7)) q54 :); have q56 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q34) _ q55 :);
     have q70 := (fun (q29 : ¬Tropic.Cmp q6 q27 q13 q14) => have q65 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q6 q16 3 q14 43 rfl rfl) q29 :); have q66 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 43 3)) q65 2 :); have q67 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 12)) q64 _ q66 :); have q68 := (Tropic.Lin.plus _ _ _ _ _ q56 _ (Tropic.Lin.plus _ _ _ _ _ q62 _ q67) :);
     (Tropic.Lin.finish q6 q16 true q13 true (Tropic.Pack.spot (Nat.pow 43 1)) (Tropic.spot_intro q6 q16 1 q13 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 0)) 2)))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 43 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 6)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.Pack.spot
     (Nat.pow 43 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 5))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 9)) (Tropic.Pack.spot (Nat.pow 43 2)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 10)) (Tropic.Pack.spot (Nat.pow 43 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 11)))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 12)) (Tropic.Pack.spot (Nat.pow 43 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 11))))) (Tropic.Pack.times (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.spot (Nat.pow 43 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 4))))) 2)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 43 0))) 4) (Tropic.Pack.spot (Nat.pow 43 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 9))) 2) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 12)) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 3)) 2)))) q68 0 (@Tropic.checked q6 q16 _ 43 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 _ q13) (@And.left _ _
     (@Q_large _))) :) :); have q73 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q16 1 q13 43 rfl rfl) _ _ (Tropic.spot_intro q6 q16 3 q14 43 rfl rfl) (Classical.byContradiction q70) (Tropic.Step.cmp_z _ _ _ _ q72)
     (Tropic.Mag.twoMark q6 q7) :); have q84 := (fun (q82 : Tropic.Good q6 true false q14) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q70) (Tropic.Step.cmp_z _ _ _ _ q72) (Tropic.Step.sign_zero _ _ q82 q21) :);
     have q86 := (fun (q74 : ¬Tropic.Cmp q6 q27 q14 (Scale.v R)) => have q80 := (Tropic.Lin.plus _ _ _ _ _ q79 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q18 q74) :);
     have q81 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q16 _ q14 _ (Tropic.Lin.rzPlus _ _ _ q17 _ q19)) _ q80 :); (Tropic.Lin.finish q6 q16 true q14 false (Tropic.Pack.spot (Nat.pow 43 3))
     (Tropic.spot_intro q6 q16 3 q14 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 0)) 2)))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.spot (Nat.pow 43 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 4))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 0)) 2)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2))))) q81 0 (@Tropic.checked q6 q16 _ 43 rfl rfl) q84 :) :); have q87 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q70) (Tropic.Step.cmp_z _ _ _ _ q72) :);
     have q88 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q16 3 q14 43 rfl rfl) _ _ q18 (Classical.byContradiction q86) q87 (Tropic.Mag.twoMark q6 q7) :); have q89 := (Tropic.Mag.plus _ _ _ _ q28 _
     (Tropic.Mag.plus _ _ _ _ q73 _ q88) :); have q91 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q16 0 q10 43 rfl rfl) _ _ (Tropic.spot_intro q6 q16 1 q13 43 rfl rfl) q72 q11 _ q89 q90 :); (Tropic.Mag.finish _ _ q91 :)
   exact Classical.byContradiction q92)

end Soundstage
end OAI.NumberTheory.EllipticRank.Casting
