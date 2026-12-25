-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Walk
public import OAI.NumberTheory.EllipticRank.XTR.Play.Round

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

open Gain Finset

/-- Scaling per unit of temperature. -/
def launch (f : Fuel) : Gain :=
  ⟨hsqrt (hlog 2 / (f.val * J)),by (set_option backward.isDefEq.respectTransparency false in
                                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                    have q3 := fun (q1 : ¬0 ≤ hsqrt (hlog 2 / (f.val * hnatCast J))) => q1 (@And.left _ _ (@trop_hsqrt _))
                                    exact Classical.byContradiction q3),by (set_option backward.isDefEq.respectTransparency false in
                                                                            have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                            let q3 := hlog 2
                                                                            let q4 := f.val * hnatCast J
                                                                            let q5 := q3 / q4
                                                                            let q6 := hsqrt q5
                                                                            have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                            let q9 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                                                                            let q10 := Q 503000000
                                                                            let q11 := Tropic.Step.zero q9
                                                                            have q13 := fun (q7 : Tropic.Good q9 false false q10) => @Iff.mp (0 < q10) (¬Tropic.Good q9 true true q10) (Tropic.Op.ltNot q9 q11 q10) (@And.left _ _ (@Q_large _))
                                                                              (Tropic.Step.of_zero q9 q10 true q7)
                                                                            let q14 := Tropic.Step.one q9
                                                                            have q15 := Tropic.Step.cmp_link q9 (Scale.v accuracy) q10 q14 (@And.right _ _ (@QS_cmp _)) q13
                                                                            let q16 := Tropic.Step.cost q9 (Scale.v accuracy)
                                                                            let q17 := Q 505000000
                                                                            let q18 := q6 ^ 2
                                                                            let q19 := max q5 0
                                                                            let q20 := Tropic.Op.sub q9 q19 q5
                                                                            let q21 := Tropic.Op.inv q9 2
                                                                            let q22 : (Tropic.Basis q9) := { base := 29, env := Tropic.fork q9 10 (Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q16) fun h => q14)
                                                                                                               (Tropic.fork q9 2 (fun h => Scale.v accuracy) (Tropic.fork q9 3 (fun h => q17) fun h => q6))) (Tropic.fork q9 7 (Tropic.fork q9 5
                                                                                                               (fun h => q18) (Tropic.fork q9 6 (fun h => f.val) fun h => hnatCast J)) (Tropic.fork q9 8 (fun h => q4) (Tropic.fork q9 9
                                                                                                               (fun h => Tropic.Op.inv q9 q4) fun h => q3)))) (Tropic.fork q9 15 (Tropic.fork q9 12 (Tropic.fork q9 11 (fun h => q5) fun h =>
                                                                              q20) (Tropic.fork q9 13 (fun h => q19) (Tropic.fork q9 14 (fun h => Tropic.Op.sub q9 q18 q19) fun h => Tropic.Op.sub q9 q19 q11))) (Tropic.fork q9 18
                                                                              (Tropic.fork q9 16 (fun h => q11) (Tropic.fork q9 17 (fun h => Tropic.Op.sub q9 q3 q14) fun h => Tropic.Op.sub q9 (hnatCast J) q17)) (Tropic.fork q9 19 (fun h =>
                                                                              2) (Tropic.fork q9 20 (fun h => q21) fun h => Tropic.Op.sub q9 2 (Scale.v accuracy))))) }
                                                                            have q23 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q9 q22 1 q14 29 rfl rfl)
                                                                            have q24 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q10 _ q23) 3
                                                                            have q27 := Tropic.spot_intro q9 q22 7 (hnatCast J) 29 rfl rfl
                                                                            have q30 := Tropic.Lin.ofZero _ _ true q18 _ (@Tropic.Lin.rzPlus q9 q22 _ (@Tropic.Lin.radd q9 q22 q20 _ (@Tropic.spot_intro q9 q22 12 q20 29 rfl rfl) q5 _
                                                                              (@Tropic.spot_intro q9 q22 11 q5 29 rfl rfl) q19 _ (@Tropic.spot_intro q9 q22 13 q19 29 rfl rfl) (@Tropic.Op.subRow q9 q19 q5)) _ (@Tropic.Lin.radd q9 q22 _ _
                                                                              (@Tropic.spot_intro q9 q22 14 _ 29 rfl rfl) q19 _ (@Tropic.spot_intro q9 q22 13 q19 29 rfl rfl) q18 _ (Tropic.spot_intro q9 q22 5 q18 29 rfl rfl)
                                                                              (@Tropic.Op.subRow q9 q18 q19)))
                                                                            let q34 := Tropic.Step.two q9
                                                                            let q36 := Scale.v polish
                                                                            have q41 := Tropic.Lin.ofZero _ _ true q18 _ (@Tropic.Lin.rzPlus q9 q22 _ (@Tropic.Lin.radd q9 q22 _ _ (@Tropic.spot_intro q9 q22 15 _ 29 rfl rfl) q11 _
                                                                              (@Tropic.spot_intro q9 q22 16 q11 29 rfl rfl) q19 _ (@Tropic.spot_intro q9 q22 13 q19 29 rfl rfl) (@Tropic.Op.subRow q9 q19 q11)) _ (@Tropic.Lin.radd q9 q22 _ _
                                                                              (@Tropic.spot_intro q9 q22 14 _ 29 rfl rfl) q19 _ (@Tropic.spot_intro q9 q22 13 q19 29 rfl rfl) q18 _ (Tropic.spot_intro q9 q22 5 q18 29 rfl rfl)
                                                                              (@Tropic.Op.subRow q9 q18 q19)))
                                                                            have q42 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q11)
                                                                            have q43 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q9 q22 16 q11 29 rfl rfl) q42
                                                                            have q44 := Tropic.Lin.plus _ _ _ _ _ q41 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 16))) q43
                                                                            have q45 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q9 q18 q19) (@And.right _ _ (@trop_hsqrt q5)))
                                                                            have q46 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro q9 q22 14 _ 29 rfl rfl) q45
                                                                            have q73 := fun (q71 : ¬Tropic.Cmp q9 (Scale.v accuracy) q14 f.val) => @Iff.mp _ (¬¬Grow (Scale.v accuracy) 1 f.val) (Iff.refl (¬Scale.Tiny accuracy f.val))
                                                                              (And.right (@And.right _ _ (@fuel_spec f))) (@Iff.mpr _ _ (@Iff.refl _) q71)
                                                                            have q74 := Tropic.Mag.ofUnit _ _ q10 _ (Tropic.Mag.negUnit _ _ _ q23)
                                                                            have q75 := Tropic.spot_intro q9 q22 2 (Scale.v accuracy) 29 rfl rfl
                                                                            have q80 := Tropic.Mag.ofUnit _ _ q36 _ (Tropic.Mag.negUnit _ _ _ q23)
                                                                            have q83 := fun (q81 : Tropic.Good q9 false false q16) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q81)
                                                                            have q87 := Tropic.Mag.strong _ _ q36 _ _ _ (Tropic.spot_intro q9 q22 1 q14 29 rfl rfl) _ _ (Tropic.spot_intro q9 q22 3 q17 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                              (@And.right _ _ (@Q_large _))) q15
                                                                            have q92 := Tropic.spot_intro q9 q22 17 (Tropic.Op.sub q9 q3 q14) 29 rfl rfl
                                                                            have q93 := @Iff.mp (q3 ≤ 1) (Tropic.Good q9 true true (Tropic.Op.sub q9 q3 q14)) (Tropic.Op.leSub q9 q3 q14) (@And.right _ _ hlog_two)
                                                                            have q99 := fun (q97 : ¬Tropic.Good q9 true false f.val) => @Iff.mp (0 < f.val) (¬Tropic.Good q9 true true f.val) (Tropic.Op.ltNot q9 q11 f.val) (@And.left _ _
                                                                              (@fuel_spec f)) (Tropic.Step.sign_cover _ _ q97)
                                                                            have q100 := Tropic.Step.prod_sign q9 f.val (hnatCast J) q4 rfl false false (Classical.byContradiction q99) (trop_hnatCast (QN 505000000))
                                                                            have q101 := Tropic.Step.inv_good q9 q4 (Tropic.Op.inv q9 q4) rfl true false
                                                                            have q112 := Tropic.Lin.ofZero _ _ true q17 _ (@Tropic.Lin.rzNeg q9 q22 _ (@Tropic.Lin.radd q9 q22 _ _ (@Tropic.spot_intro q9 q22 18 _ 29 rfl rfl) q17 _
                                                                              (Tropic.spot_intro q9 q22 3 q17 29 rfl rfl) _ _ q27 (@Tropic.Op.subRow q9 _ q17)))
                                                                            have q113 := Tropic.spot_intro q9 q22 18 (Tropic.Op.sub q9 (hnatCast J) q17) 29 rfl rfl
                                                                            have q114 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q9 _ q17) (@QN_cast _))
                                                                            have q117 := fun (q111 : ¬Tropic.Cmp q9 q34 q17 (hnatCast J)) => have q115 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7)))
                                                                              (Tropic.Lin.ofSmall _ _ true _ true _ _ q27 q111) (Tropic.Pack.spot (Nat.pow 29 18)) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q113 q114) :);
                                                                              (Tropic.Lin.finish q9 q22 true q17 true (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.spot_intro q9 q22 3 q17 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 18)) (Tropic.Pack.spot (Nat.pow 29 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                 (Nat.pow 29 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Pack.spot (Nat.pow 29 18))))
                                                                                 (Tropic.Lin.plus _ _ _ _ _ q112 _ q115) 0 (@Tropic.checked q9 q22 _ 29 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q9 q11 q17) (@And.left _ _ (@Q_large _))) :)
                                                                            have q118 := @Nat.le_of_ble_eq_true (Nat.succ 503000000) 505000000 rfl
                                                                            have q119 := @Iff.mp _ (¬Tropic.Cmp q9 q10 q17 q14) (@Iff.refl _) (Q_gap q118)
                                                                            have q120 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q22 3 q17 29 rfl rfl) _ _ q27 (Classical.byContradiction q117) (Tropic.Step.cmp_z _ _ _ _ q119)
                                                                              (Tropic.Mag.twoMark q9 q36)
                                                                            have q127 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q22 19 2 29 rfl rfl) _ _ (Tropic.spot_intro q9 q22 1 q14 29 rfl rfl) _ _ (Tropic.Op.castRow q9 2)
                                                                            have q128 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q9 q22 _ (@Tropic.Lin.rscale q9 q22 q21 _ (Tropic.spot_intro q9 q22 20 q21 29 rfl rfl) q14 _
                                                                              (Tropic.spot_intro q9 q22 1 q14 29 rfl rfl) 2 1 (@Tropic.Op.scaleInv q9 _ 0 1 (Tropic.Op.castRow q9 2)))) 2
                                                                            have q129 := Tropic.Lin.rzPlus _ _ _ q128 _ (@Tropic.Lin.radd q9 q22 _ _ (@Tropic.spot_intro q9 q22 21 _ 29 rfl rfl) _ _ q75 _ _
                                                                              (Tropic.spot_intro q9 q22 19 2 29 rfl rfl) (@Tropic.Op.subRow q9 _ _))
                                                                            have q130 := Tropic.Lin.ofZero _ _ true q21 _ (Tropic.Lin.rzPlus _ _ _ q127 _ q129)
                                                                            have q131 := Tropic.spot_intro q9 q22 21 (Tropic.Op.sub q9 2 (Scale.v accuracy)) 29 rfl rfl
                                                                            have q132 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 2 (Scale.v accuracy))) (Tropic.Op.leSub q9 2 (Scale.v accuracy)) (Scale.two_le (QS 503000000))
                                                                            have q134 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q9 2)
                                                                            have q136 := fun (q126 : ¬Tropic.Promo q9 true q21 (Scale.v accuracy)) => have q133 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))
                                                                              (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q75 q126) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 21))) (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q131 q132) :);
                                                                              (Tropic.Lin.finish q9 q22 true q21 true (Tropic.Pack.spot (Nat.pow 29 20)) (Tropic.spot_intro q9 q22 20 q21 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 19)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 1)) 2)))
                                                                                 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 20)) 2) (Tropic.Pack.swap
                                                                                 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 1)) 1)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 21)) (Tropic.Pack.spot
                                                                                 (Nat.pow 29 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 19)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))
                                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 21))))) (Tropic.Lin.plus _ _ _ _ _ q130 _ q133) 3 (@Tropic.checked q9 q22 _ 29 rfl rfl)
                                                                                 (Tropic.Op.scalePos _ _ _ _ q134) :)
                                                                            have q137 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q136)
                                                                            have q140 := fun (q138 : Tropic.Good q9 false false q21) => Tropic.Op.scalePos _ _ _ _ q134 (Tropic.Step.of_zero _ _ true q138)
                                                                            have q141 := Tropic.Mag.weak _ _ _ _ _ _ q75 _ _ (Tropic.spot_intro q9 q22 1 q14 29 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q34 _ _ q137 q140)
                                                                              (Tropic.Mag.rootMark q9 q10)
                                                                            have q148 := Tropic.checked q9 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1))))
                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 1)) 3) (Tropic.Pack.times (Tropic.Pack.plus
                                                                              (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                              (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 4)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8)))))
                                                                              (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 9))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11)))) (Tropic.Pack.plus
                                                                              (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 11))
                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                              (Nat.pow 29 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))))))))) 29 rfl rfl
                                                                            have q150 := fun (q1 : ¬Scale.Mod polish q6) => have q25 := (Tropic.Mag.plus _ _ _ _ q24 _ (@Tropic.Mag.times q9 q22 q10 _ (@Tropic.Mag.strong q9 q22 q10 _ q14 _
                                                                              (Tropic.spot_intro q9 q22 1 q14 29 rfl rfl) q6 _ (@Tropic.spot_intro q9 q22 4 q6 29 rfl rfl) q1 q15) 2) :); have q26 := (Tropic.Mag.ofUnit _ _ q10 _
                                                                              (@Tropic.Mag.negUnit q9 q22 _ (@Tropic.Mag.ofPow q9 q22 q6 _ (@Tropic.spot_intro q9 q22 4 q6 29 rfl rfl) q18 _ (@Tropic.spot_intro q9 q22 5 q18 29 rfl rfl) 2 rfl
                                                                              (@Tropic.Step.cmp_z q9 _ q6 q14 q1))) :); have q38 := (fun (q35 : Tropic.Good q9 false false q18) => Tropic.Step.cmp_z q9 q36 q6 q14 q1 (@Iff.mp _ _
                                                                              (@Tropic.Step.pow_zero_link q9 q6 q18 1 rfl) q35) :); have q51 := (fun (q49 : Tropic.Good q9 true true q18) => Tropic.Step.cmp_z q9 q36 q6 q14 q1 (@Iff.mp _ _
                                                                              (@Tropic.Step.pow_zero_link q9 q6 q18 1 rfl) (@Tropic.Step.sign_zero q9 q18 (@Tropic.Step.pow_even q9 q6 q18 1 rfl) q49)) :); have q53 := (fun
                                                                              (q40 : ¬Tropic.Cmp q9 q34 q18 (Tropic.Op.sub q9 q19 q11)) => have q47 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                              (@Tropic.spot_intro q9 q22 15 _ 29 rfl rfl) q40 :); have q48 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 15))) q47
                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 14))) q46 :); (Tropic.Lin.finish q9 q22 true q18 true (Tropic.Pack.spot (Nat.pow 29 5))
                                                                              (Tropic.spot_intro q9 q22 5 q18 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                              (Nat.pow 29 15)) (Tropic.Pack.spot (Nat.pow 29 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                              (Nat.pow 29 14)) (Tropic.Pack.spot (Nat.pow 29 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 16))))
                                                                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 14)))))
                                                                              (Tropic.Lin.plus _ _ _ _ _ q44 _ q48) 0 (@Tropic.checked q9 q22 _ 29 rfl rfl) q51 :) :); have q55 := (fun (q39 : ¬Tropic.Good q9 false false q20) =>
                                                                              Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q53) q38 (Tropic.Op.maxComp q9 q5 q11 q39) :); have q57 := (fun (q33 : Tropic.Cmp q9 q34 q18 q20) =>
                                                                              Tropic.Step.cmp_link _ _ _ _ q33 q38 (Classical.byContradiction q55) :); have q58 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                              (Tropic.spot_intro q9 q22 12 q20 29 rfl rfl) q57 :); have q59 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))) q58
                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 14))) q46 :); have q61 := (fun (q29 : ¬Tropic.Promo q9 true q18 q5) =>
                                                                              have q31 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q22 11 q5 29 rfl rfl) q29 :); have q32 := (Tropic.Lin.plus _ _ _ _ _ q30 (Tropic.Pack.swap
                                                                              (Tropic.Pack.spot (Nat.pow 29 11))) q31 :); (Tropic.Lin.finish q9 q22 true q18 true (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.spot_intro q9 q22 5 q18 29 rfl rfl)
                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.spot (Nat.pow 29 11)))
                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 14)) (Tropic.Pack.spot (Nat.pow 29 13)))
                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                              (Tropic.Pack.spot (Nat.pow 29 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 14))))) (Tropic.Lin.plus _ _ _ _ _ q32 _ q59) 0
                                                                              (@Tropic.checked q9 q22 _ 29 rfl rfl) q51 :) :); have q62 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q61) :); have q65 := (fun
                                                                              (q28 : Tropic.Good q9 false false q4) => have q63 := (Iff.mpr (@Tropic.Step.inv_good q9 q4 _ rfl _ _) q28 :); have q64 := (Tropic.Step.prod_right _ q3 _ q5
                                                                              (Tropic.Op.divRow q9 q3 q4) q63 :); (Tropic.Step.cmp_link _ q34 _ _ q62 q38 q64 :) :); have q66 := (Tropic.Mag.ofMul _ _ _ _
                                                                              (Tropic.spot_intro q9 q22 6 f.val 29 rfl rfl) _ _ q27 _ _ (Tropic.spot_intro q9 q22 8 q4 29 rfl rfl) rfl q65 :); have q67 := (Tropic.Mag.ofUnit _ _ q10 _
                                                                              (Tropic.Mag.negUnit _ _ _ q66) :); have q68 := (Tropic.Mag.negUnit _ _ _ (@Tropic.Mag.ofInv q9 q22 q4 _ (Tropic.spot_intro q9 q22 8 q4 29 rfl rfl) _ _
                                                                              (@Tropic.spot_intro q9 q22 9 _ 29 rfl rfl) rfl q65) :); have q69 := (Tropic.Mag.ofUnit _ _ q10 _ q68 :); have q70 := (Tropic.Mag.plus _ _ _ _ q26 _
                                                                              (Tropic.Mag.plus _ _ _ _ q67 _ q69) :); have q77 := (Tropic.Mag.ofUnit _ _ q36 _ (@Tropic.Mag.negUnit q9 q22 _ (@Tropic.Mag.ofPow q9 q22 q6 _
                                                                              (Tropic.spot_intro q9 q22 4 q6 29 rfl rfl) q18 _ (Tropic.spot_intro q9 q22 5 q18 29 rfl rfl) 2 rfl (@Tropic.Step.cmp_z q9 q36 q6 q14 q1))) :);
                                                                              have q78 := (Tropic.Mag.plus _ _ _ _ q77 _ (@Tropic.Mag.plus q9 q22 q36 _ (@Tropic.Mag.ofUnit q9 q22 q36 _ (Tropic.Mag.negUnit _ _ _ q66)) _
                                                                              (@Tropic.Mag.ofUnit q9 q22 q36 _ q68)) :); have q79 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q22 q36 _ (@Tropic.Mag.times q9 q22 q36 _
                                                                              (@Tropic.Mag.ofUnit q9 q22 q36 _ q23) 3) _ (@Tropic.Mag.strong q9 q22 q36 q36 q14 _ (Tropic.spot_intro q9 q22 1 q14 29 rfl rfl) q6 _
                                                                              (Tropic.spot_intro q9 q22 4 q6 29 rfl rfl) q1 q15)) _ q78 :); have q89 := (Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q9 q22 5 q18 29 rfl rfl) _ _
                                                                              (Tropic.spot_intro q9 q22 11 q5 29 rfl rfl) q62 q38 (Tropic.Mag.twoMark q9 q36) :); have q104 := (fun (q96 : Tropic.Good q9 true true q3) =>
                                                                              have q102 := (Tropic.Step.prod_sign q9 q3 (Tropic.Op.inv q9 q4) q5 (Tropic.Op.divRow q9 q3 q4) true false q96 (Iff.mpr q101 q100) :);
                                                                              (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q61) q102 :) :); have q106 := (fun (q90 : ¬Tropic.Cmp q9 q34 q3 q14) =>
                                                                              have q91 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q22 1 q14 29 rfl rfl) q90 :); have q94 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                              (Tropic.Pack.spot (Nat.pow 29 1))) q91 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 17))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q92 q93) :);
                                                                              have q95 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q22 _ q3 _ (@Tropic.Lin.radd q9 q22 _ _ (@Tropic.spot_intro q9 q22 17 _ 29 rfl rfl) q14 _
                                                                              (Tropic.spot_intro q9 q22 1 q14 29 rfl rfl) q3 _ (Tropic.spot_intro q9 q22 10 q3 29 rfl rfl) (@Tropic.Op.subRow q9 q3 q14))) _ q94 :);
                                                                              (Tropic.Lin.finish q9 q22 true q3 true (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.spot_intro q9 q22 10 q3 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 17)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10)))) (Tropic.Pack.plus
                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 17))))) q95 0
                                                                              (@Tropic.checked q9 q22 _ 29 rfl rfl) q104 :) :); have q109 := (fun (q107 : Tropic.Good q9 false false q3) => Tropic.Step.cmp_link _ q34 _ _ q62 q38
                                                                              (@Tropic.Step.prod_left q9 q3 _ q5 (Tropic.Op.divRow q9 q3 q4) q107) :); have q110 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q22 10 q3 29 rfl rfl) _ _
                                                                              (Tropic.spot_intro q9 q22 1 q14 29 rfl rfl) (Classical.byContradiction q106) q109 (Tropic.Mag.twoMark q9 q36) :); have q121 := (Tropic.Mag.plus _ _ _ _ q89 _
                                                                              (Tropic.Mag.plus _ _ _ _ q110 _ q120) :); have q124 := (fun (q76 : Tropic.Cmp q9 q34 q16 q14) => have q84 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                              (Tropic.spot_intro q9 q22 0 q16 29 rfl rfl) _ _ (Tropic.spot_intro q9 q22 1 q14 29 rfl rfl) q76 q83 (Tropic.Mag.twoMark q9 q36) :);
                                                                              have q85 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q9 q22 0 q16 29 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q80 _ q84)
                                                                              (@Tropic.checked q9 q22 _ 29 rfl rfl) :); have q86 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q22 1 q14 29 rfl rfl) _ _
                                                                              (Tropic.spot_intro q9 q22 6 f.val 29 rfl rfl) (Classical.byContradiction q73) q15 q85 :); have q88 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q22 q36 _
                                                                              (@Tropic.Mag.ofMul q9 q22 q3 _ (@Tropic.spot_intro q9 q22 10 q3 29 rfl rfl) _ _ (@Tropic.spot_intro q9 q22 9 _ 29 rfl rfl) q5 _
                                                                              (Tropic.spot_intro q9 q22 11 q5 29 rfl rfl) (Tropic.Op.divRow q9 q3 q4) (@Tropic.Step.cmp_link q9 q34 q18 q5 q62 q38))) _ (Tropic.Mag.plus _ _ _ _ q86 _ q87) :);
                                                                              have q122 := (Tropic.Mag.plus _ _ _ _ q79 _ (Tropic.Mag.plus _ _ _ _ q88 _ q121) :); have q123 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                              (Tropic.spot_intro q9 q22 1 q14 29 rfl rfl) _ _ (Tropic.spot_intro q9 q22 4 q6 29 rfl rfl) q1 q15 _ q122 (@Tropic.checked q9 q22 _ 29 rfl rfl) :);
                                                                              (Tropic.Mag.finish _ _ q123 :) :); have q125 := (Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q9 q22 0 q16 29 rfl rfl) _ _ q75
                                                                              (Tropic.Step.cost_ub _ _ q124) q83 (Tropic.Mag.twoMark q9 q10) :); have q142 := (Tropic.Mag.plus _ _ _ _ q74 _ (Tropic.Mag.plus _ _ _ _ q125 _ q141) :);
                                                                              have q143 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q9 q22 0 q16 29 rfl rfl) _ q142 (@Tropic.checked q9 q22 _ 29 rfl rfl) :);
                                                                              have q144 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q22 1 q14 29 rfl rfl) _ _ (Tropic.spot_intro q9 q22 6 f.val 29 rfl rfl)
                                                                              (Classical.byContradiction q73) q15 q143 :); have q145 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q22 q10 _ (@Tropic.Mag.ofMul q9 q22 q3 _
                                                                              (@Tropic.spot_intro q9 q22 10 q3 29 rfl rfl) _ _ (@Tropic.spot_intro q9 q22 9 _ 29 rfl rfl) q5 _ (Tropic.spot_intro q9 q22 11 q5 29 rfl rfl)
                                                                              (Tropic.Op.divRow q9 q3 q4) (@Tropic.Step.cmp_link q9 q34 q18 q5 q62 q38))) _ q144 :); have q146 := (Tropic.Mag.plus _ _ _ _ q145 _ (@Tropic.Mag.plus q9 q22 q10 _
                                                                              (@Tropic.Mag.weak q9 q22 q10 q34 q18 _ (Tropic.spot_intro q9 q22 5 q18 29 rfl rfl) q5 _ (Tropic.spot_intro q9 q22 11 q5 29 rfl rfl) q62 q38
                                                                              (Tropic.Mag.twoMark q9 q10)) _ (@Tropic.Mag.plus q9 q22 q10 _ (@Tropic.Mag.weak q9 q22 q10 q34 q3 _ (Tropic.spot_intro q9 q22 10 q3 29 rfl rfl) q14 _
                                                                              (Tropic.spot_intro q9 q22 1 q14 29 rfl rfl) (Classical.byContradiction q106) q109 (Tropic.Mag.twoMark q9 q10)) _ (@Tropic.Mag.weak q9 q22 q10 q34 q17 _
                                                                              (Tropic.spot_intro q9 q22 3 q17 29 rfl rfl) _ _ q27 (Classical.byContradiction q117) (Tropic.Step.cmp_z _ _ _ _ q119) (Tropic.Mag.twoMark q9 q10)))) :);
                                                                              have q147 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q25 _ q70) _ q146 :); have q149 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                              (Tropic.spot_intro q9 q22 1 q14 29 rfl rfl) _ _ (Tropic.spot_intro q9 q22 3 q17 29 rfl rfl) q119 q15 _ q147 q148 :); (Tropic.Mag.finish _ _ q149 :)
                                                                            exact Classical.byContradiction q150)⟩

theorem launch_gain (f) :
    J * f.val * (launch f).val^2 = hlog 2 ∧
    accuracy.Mod (J * (launch f).val^2) ∧
    accuracy.Mod (launch f).val := by
  dsimp [launch]; (set_option backward.isDefEq.respectTransparency false in
                   let q2 := fixed ℝ
                   let q3 : (Hy ℝ) := hnatCast J
                   let q4 := q3 * f.val
                   have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                   let q6 := hlog 2
                   let q7 := f.val * q3
                   let q8 := q6 / q7
                   let q9 := hsqrt q8
                   let q10 := q9 ^ 2
                   let q11 := q4 * q10
                   let q12 := q3 * q10
                   have q14 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                   let q15 : Tropic.Kit := { K := NSA.Obj.El q2, field := instFieldHy, order := instLinearOrderHy, strict := q14 }
                   let q16 := Q 503000000
                   let q17 := Tropic.Step.zero q15
                   have q19 := fun (q13 : Tropic.Good q15 false false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q15 true true q16) (Tropic.Op.ltNot q15 q17 q16) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q15 q16 true q13)
                   let q20 := Scale.v accuracy
                   let q21 := Tropic.Step.one q15
                   have q22 := Tropic.Step.cmp_link q15 q20 q16 q21 (@And.right _ _ (@QS_cmp _)) q19
                   let q23 := Q 505000000
                   let q24 : (Tropic.Basis q15) := { base := 25, env := Tropic.fork q15 4 (Tropic.fork q15 1 (Tropic.fork q15 0 (fun h => q21) fun h => q16) (Tropic.fork q15 2 (fun h => q9) (Tropic.fork q15 3 (fun h => q3) fun h => f.val)))
                                                       (Tropic.fork q15 6 (Tropic.fork q15 5 (fun h => q4) fun h => q10) (Tropic.fork q15 7 (fun h => q11) (Tropic.fork q15 8 (fun h => q23) fun h => q12))) }
                   let q25 := Tropic.Step.two q15
                   have q26 := @Iff.mp _ (¬Tropic.Cmp q15 q25 q16 q21) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                   have q27 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q24 1 q16 25 rfl rfl) _ _ (Tropic.spot_intro q15 q24 0 q21 25 rfl rfl) (@And.right _ _ (@QS_cmp _)) q19 (@Tropic.Mag.rightMark q15 _ q25 q20
                     (@Tropic.Mag.rootMark q15 _))
                   have q28 := Tropic.checked q15 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0))
                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))))) 25 rfl rfl
                   have q29 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q24 0 q21 25 rfl rfl) _ _ (Tropic.spot_intro q15 q24 1 q16 25 rfl rfl) q26 q22 _ q27 q28
                   let q32 := Tropic.Op.sub q15 q11 q6
                   let q34 := Tropic.Op.inv q15 q7
                   have q36 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q23 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q15))) (⟨0, 1, 0⟩)
                     (⟨1, 0, 0⟩) rfl
                   let q37 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q3 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q15))
                   let q38 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q37
                   have q39 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q38
                   have q40 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q36 q39
                   have q41 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q15 q3 q23) (Tropic.X.NF.atom q15 q3) (Tropic.X.NF.atom q15 q23) q40
                   have q42 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q15 q3 q23) (@QN_cast _))
                   have q44 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have q46 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q37 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                   have q47 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q23 (nat_lit 1)
                     (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q15))))
                   have q48 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q46 q47
                   have q52 := fun (q35 : ¬Tropic.Cmp q15 q25 q23 q3) => have q43 := (Tropic.X.D.small q15 true q23 true q3 q38 (Tropic.X.NF.atom q15 q3) q35 :); have q45 := (Tropic.X.D.negate q15 true q23 q38 (@Cash.Proof.leaf
                     (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q37) q43 q44 :); have q49 := (Tropic.X.D.plus _ _ _ _ _ _ q45 (Tropic.X.D.good _ _ q23 _ _ _ q41 q42) q48 :); have q50 := (Tropic.X.D.doneNeg _ _ _ _ _ q49
                     (Tropic.X.NF.atom q15 q23) q36 :); (@Iff.mp (0 < q23) (¬Tropic.Good q15 true true q23) (Tropic.Op.ltNot q15 q17 q23) (@And.left _ _ (@Q_large _)) q50 :)
                   have q53 := @Nat.le_of_ble_eq_true (Nat.succ 503000000) 505000000 rfl
                   have q54 := @Iff.mp _ (¬Tropic.Cmp q15 q16 q23 q21) (@Iff.refl _) (Q_gap q53)
                   have q55 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q52) (Tropic.Step.cmp_z _ _ _ _ q54)
                   have q58 := fun (q56 : Tropic.Good q15 false false f.val) => @Iff.mp (0 < f.val) (¬Tropic.Good q15 true true f.val) (Tropic.Op.ltNot q15 q17 f.val) (@And.left _ _ (@fuel_spec f)) (Tropic.Step.of_zero q15 f.val true q56)
                   have q61 := fun (q59 : ¬Tropic.Good q15 true false f.val) => @Iff.mp (0 < f.val) (¬Tropic.Good q15 true true f.val) (Tropic.Op.ltNot q15 q17 f.val) (@And.left _ _ (@fuel_spec f)) (Tropic.Step.sign_cover _ _ q59)
                   have q62 := Tropic.Step.prod_sign q15 q3 f.val q4 rfl false false (trop_hnatCast (QN 505000000)) (Classical.byContradiction q61)
                   let q63 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) f.val (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q15))
                   have q64 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q63
                   have q65 := @Cash.Proof.preR _ (Tropic.X.NF.setup q15) q3 _ _ _ 1 q64
                   have q66 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q65 rfl
                   let q67 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q3 (nat_lit 1) q63
                   let q68 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q67
                   have q69 := Tropic.X.NF.mul q15 f.val q3 q7 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q63) q38 q68 (@Eq.refl (NSA.Obj.El q2) q7) (Tropic.X.NF.atom q15 f.val) (Tropic.X.NF.atom q15 q3) q66
                   have q71 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q67 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have q73 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q63
                   have q74 := @Cash.Proof.preL _ (Tropic.X.NF.setup q15) q3 _ _ _ 1 q73
                   have q75 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q74 rfl
                   have q76 := Tropic.X.NF.mul q15 q3 f.val q4 q38 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q63) q68 (@Eq.refl (NSA.Obj.El q2) q4) (Tropic.X.NF.atom q15 q3) (Tropic.X.NF.atom q15 f.val) q75
                   have q77 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q67 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                   have q80 := fun (q33 : Tropic.Good q15 false false q34) => have q70 := (Tropic.X.D.good q15 true q4 true q7 q68 q69 (@Iff.mp _ _ (@Tropic.Step.inv_good q15 q7 q34 rfl _ _) (@Tropic.Step.of_zero q15 q34 _ q33)) :);
                     have q72 := (Tropic.X.D.negate q15 true q4 q68 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q67) q70 q71 :); have q78 := (Tropic.X.D.doneNeg q15 true q4 (@Cash.Proof.leaf (NSA.Obj.El q2)
                     (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q67) q68 q72 q76 q77 :); (Tropic.Step.prod_nz q15 q3 f.val q4 rfl q55 q58 (Tropic.Step.sign_zero _ _ q62 q78) :)
                   let q81 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q34 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q15))
                   have q82 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q81
                   have q83 := @Cash.Proof.preL _ (Tropic.X.NF.setup q15) q6 _ _ _ 1 q82
                   have q84 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q83 (@Eq.refl Bool true)
                   have q85 := Tropic.X.NF.mul _ q6 _ q8 _ _ _ (Tropic.Op.divRow q15 q6 q7) (Tropic.X.NF.atom q15 q6) (Tropic.X.NF.atom q15 q34) q84
                   let q86 := max q8 0
                   let q87 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q6 (nat_lit 1) q81
                   have q88 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q87 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                   let q89 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q86 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q15))
                   let q90 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q89
                   have q91 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q90
                   have q92 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q88 q91
                   have q93 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q15 q86 q8) (Tropic.X.NF.atom q15 q86) q85 q92
                   let q95 := Tropic.Op.sub q15 q86 q8
                   have q98 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q15))
                   have q99 := @Cash.Proof.preB _ (Tropic.X.NF.setup q15) q9 _ _ _ 1 1 q98
                   have q100 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q99 rfl
                   let q101 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q9 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q15)))
                   let q102 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q9 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q15))
                   let q103 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q102
                   have q104 := Tropic.X.NF.mul q15 q9 q9 q10 q101 q101 q103 (Tropic.Op.powTwo q15 q9) (Tropic.X.NF.atom q15 q9) (Tropic.X.NF.atom q15 q9) q100
                   have q106 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q102
                   have q107 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q106 rfl
                   have q108 := Tropic.X.D.good _ true q34 false _ _ q93 (Tropic.Op.maxX q15 q8 q17)
                   have q109 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q87
                   have q110 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) q109 (@Eq.refl Bool true)
                   have q111 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q89
                   have q112 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q111 (@Eq.refl Bool true)
                   let q113 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 2, 0⟩) q87
                   let q114 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨2, 0, 0⟩) q89
                   have q115 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q113 q114
                   have q116 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q110 q112 q115
                   let q117 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 2, 0⟩) q102
                   have q118 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q117 q113
                   have q119 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q117 q113) q114
                   have q120 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q118 q119
                   have q122 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q15 q10 q86) (@And.right _ _ (@trop_hsqrt q8)))
                   have q123 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q89 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                   have q124 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q103
                   have q125 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q103 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q89) q90 (@Cash.Proof.z (NSA.Obj.El q2)
                     (Tropic.X.NF.setup q15)) q103 q123 q124
                   have q126 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q15 q10 q86) q104 (Tropic.X.NF.atom q15 q86) q125
                   have q127 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q106 rfl
                   have q128 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) q111 rfl
                   let q129 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨2, 0, 0⟩) q102
                   let q130 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 2, 0⟩) q89
                   have q131 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q129 q130
                   have q132 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q127 q128 q131
                   have q133 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q34 _ _ _ q126 q122) q132
                   let q134 : (NSA.Obj.El q2) := 1 / 2
                   have q135 := Tropic.Op.scaleMul _ _ _ q134 _ _ (Tropic.Op.divRow q15 q21 2) (Tropic.Op.oneRow q15)
                   have q136 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q15 2)
                   have q137 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q98 rfl
                   let q138 := Tropic.Op.inv q15 2
                   let q139 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 1⟩) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q15))
                   have q140 := Tropic.X.NF.scale q15 q21 q138 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q15))) q139 1 1 0 1 rfl q136 (Tropic.X.NF.one q15) q137
                   have q141 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q98 rfl
                   have q142 := Tropic.X.NF.scale q15 q138 q134 q139 q139 0 1 0 0 rfl q135 q140 q141
                   let q143 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q6 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q15))
                   have q144 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q143 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                   have q145 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q139
                   have q146 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q144 q145
                   have q147 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q15 q134 q6) q142 (Tropic.X.NF.atom q15 q6) q146
                   let q148 := Tropic.Op.sub q15 q134 q6
                   have q149 := @Eq.refl (NSA.Obj.El q2) (Tropic.Op.mul q15 q148 q34)
                   have q150 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q82 rfl
                   have q151 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q83 rfl
                   let q152 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q87
                   have q153 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 1⟩) q81) q152
                   have q154 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q150 q151 q153
                   have q155 := Tropic.X.NF.mul _ _ _ _ _ _ _ q149 q147 (Tropic.X.NF.atom q15 q34) q154
                   have q156 := @Iff.mp _ (Tropic.Good q15 true true q148) (Tropic.Op.leSub q15 q134 q6) (@And.left _ _ hlog_two)
                   have q157 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.good q15 true q7 false q4 q68 q76 q62) q69
                   have q158 := Iff.mpr (Tropic.Step.inv_good q15 q7 q34 rfl true false) q157
                   have q159 := Tropic.X.D.good _ _ q34 true _ _ q155 (Tropic.Step.prod_sign _ _ _ _ q149 _ _ q156 q158)
                   have q160 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q109 rfl
                   have q161 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) q82 rfl
                   let q162 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨2, 0, 0⟩) q87
                   let q163 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q81
                   have q164 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q162 q163
                   have q165 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q160 q161 q164
                   have q166 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q129 q162
                   have q167 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q130 q163
                   have q168 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q129 q162) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q163 q130)
                   have q169 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q166 q167 q168
                   have q170 := Tropic.X.D.plus _ _ _ _ _ _ q133 (Tropic.X.D.scale _ _ _ _ _ _ _ _ q159 q165) q169
                   have q171 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q102 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                   have q172 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q87 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                   have q173 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15))
                   have q174 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q117 q113 q129 q162 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) (@Cash.Proof.z
                     (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) q171 q172 q173
                   have q175 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q89 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                   have q176 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q163
                   have q177 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q163 q130 q114 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) q163 q175 q176
                   have q178 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q163
                   have q179 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q117 q113) q114 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q129 q162)
                     (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q163 q130) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) q163 q163 q174 q177 q178
                   have q180 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q81 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                   have q186 := fun (q97 : ¬Tropic.Cmp q15 q25 q34 q10) => have q105 := (Tropic.X.D.small q15 true q34 true q10 q103 q104 q97 :); have q121 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q105 q107)
                     (Tropic.X.D.scale _ _ _ _ _ _ _ _ q108 q116) q120 :); have q181 := (Tropic.X.D.doneNeg q15 true q34 q163 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q81)
                     (Tropic.X.D.plus _ _ _ _ _ _ q121 q170 q179) (Tropic.X.NF.atom q15 q34) q180 :); have q182 := (Iff.mp (Tropic.Step.inv_good q15 q7 q34 rfl true true) q181 :); have q183 := (Tropic.X.D.negate _ _ _ _ _
                     (Tropic.X.D.good q15 true q4 true q7 q68 q69 q182) q71 :); have q184 := (Tropic.Step.sign_zero _ _ q62 (Tropic.X.D.doneNeg _ _ _ _ _ q183 q76 q77) :); (Tropic.Step.prod_nz q15 q3 f.val q4 rfl q55 q58 q184 :)
                   have q187 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q186) q80
                   have q188 := Tropic.Step.square q15 q9 q10 (Tropic.Op.powTwo q15 q9)
                   have q189 := Tropic.Step.prod_sign q15 q4 q10 q11 rfl false false q62 q188
                   have q190 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q15 q10 q86) (@And.right _ _ (@trop_hsqrt q8)))
                   have q191 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q102 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have q192 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q191 q123 q173
                   have q193 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q10 _ _ _ q126 q190) q192
                   have q195 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q89 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   let q197 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q102
                   have q198 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q197
                   have q199 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q123 q198
                   have q200 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q102 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                   have q204 := fun (q96 : ¬Tropic.Cmp q15 q25 q10 q86) => have q194 := (Tropic.X.D.small q15 true q10 true q86 q90 (Tropic.X.NF.atom q15 q86) q96 :); have q196 := (Tropic.X.D.negate q15 true q10 q90 (@Cash.Proof.leaf
                     (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q89) q194 q195 :); have q201 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q196 q193 q199) q104 q200 :);
                     have q202 := (Tropic.Step.prod_sign q15 q4 q10 q11 rfl false true q62 q201 :); (Tropic.Step.prod_nz q15 q4 q10 q11 rfl (Tropic.Step.prod_nz q15 q3 f.val q4 rfl q55 q58) q187 (Tropic.Step.sign_zero _ _ q189 q202) :)
                   have q205 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q204) q187
                   have q206 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q90
                   have q207 := Tropic.X.NF.sub _ _ _ _ _ (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) _ (Tropic.Op.subRow q15 q86 q17) (Tropic.X.NF.atom q15 q86) (@Eq.refl (NSA.Obj.El q2) q17) q206
                   have q208 := Tropic.X.D.good _ true q86 false _ _ q207 (Tropic.Op.maxY q15 q8 q17)
                   have q209 := Tropic.X.D.donePos _ _ _ _ q208 (Tropic.X.NF.atom q15 q86)
                   let q210 := Tropic.Op.mul q15 q4 q86
                   have q211 := Tropic.Step.prod_sign _ _ _ q210 rfl false _ q62 q209
                   have q216 := fun (q94 : ¬Tropic.Good q15 false false q95) => have q212 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.good q15 _ q86 _ _ q90 q207 (@Tropic.Step.of_zero q15 _ _ (@Tropic.Op.maxComp q15 q8 q17 q94))) q195 :);
                     have q213 := (Tropic.X.D.doneNeg _ _ _ _ _ q212 (Tropic.X.NF.atom q15 q86) q123 :); have q214 := (Tropic.Step.prod_sign _ _ _ q210 rfl false _ q62 q213 :);
                     (Tropic.Step.prod_nz _ q4 q86 _ (@Eq.refl (NSA.Obj.El q2) q210) (Tropic.Step.prod_nz q15 q3 f.val q4 rfl q55 q58) q205 (Tropic.Step.sign_zero _ _ q211 q214) :)
                   let q217 := Tropic.Op.mul q15 q32 q34
                   have q218 := Tropic.X.D.good _ _ q217 _ _ _ q93 (Classical.byContradiction q216)
                   let q219 := Tropic.Op.sub q15 q10 q86
                   have q220 := @Iff.mp _ (Tropic.Good q15 false false q219) (Tropic.Op.eqSub q15 q10 q86) (@And.right _ _ (@trop_hsqrt q8))
                   let q221 := Tropic.Op.mul q15 q7 q34
                   have q222 := @Cash.Proof.preL _ (Tropic.X.NF.setup q15) f.val _ _ _ 1 q82
                   have q223 := @Cash.Proof.preL (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q3 q63 q81 (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) f.val (nat_lit 1) q81) 1 q222
                   have q224 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q223 (@Eq.refl Bool true)
                   have q225 := Tropic.X.NF.mul _ q7 _ q221 _ _ _ (@Eq.refl (NSA.Obj.El q2) q221) q69 (Tropic.X.NF.atom q15 q34) q224
                   have q226 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                   have q227 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q3 (nat_lit 1)
                     (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) f.val (nat_lit 1) q81)))
                   have q228 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q226 q227
                   have q229 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q15 q221 q21) q225 (Tropic.X.NF.one q15) q228
                   have q230 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q106 rfl
                   have q231 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q81
                   have q232 := @Cash.Proof.preR (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q9 q81 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) q81 2 q231
                   have q233 := @Cash.Proof.preL (NSA.Obj.El q2) (Tropic.X.NF.setup q15) f.val q81 q102 (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q9 (nat_lit 2) q81) 1 q232
                   have q234 := @Cash.Proof.preL _ (Tropic.X.NF.setup q15) q3 _ _ _ 1 q233
                   have q235 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q234 rfl
                   let q236 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q3 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) f.val
                     (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q9 (nat_lit 2) q81)))
                   have q237 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q197 q236
                   have q238 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q230 q235 q237
                   have q245 := fun (q239 : Tropic.Good q15 false false q7) => have q240 := (Iff.mpr (Tropic.Step.inv_good q15 q7 q34 rfl false false) q239 :); have q241 := (Iff.mp (Tropic.Step.inv_good q15 q7 q34 rfl true true)
                     (Tropic.Step.of_zero _ _ true q240) :); have q242 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good q15 true q4 true q7 q68 q69 q241) q71 :); have q243 := (Tropic.Step.sign_zero _ _ q62
                     (Tropic.X.D.doneNeg _ _ _ _ _ q242 q76 q77) :); (Tropic.Step.prod_nz q15 q3 f.val q4 rfl q55 q58 q243 :)
                   have q246 := Tropic.X.D.good _ _ q217 _ _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q229 rfl q238) (Tropic.X.clearEq _ _ q34 q103 rfl q245)
                   have q247 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q236
                   have q248 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q197 q236 q103 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) q236 q191 q247
                   have q249 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q236 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q89)
                   have q250 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q248 q249
                   have q251 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.good _ _ q217 _ _ _ q126 q220) q246 q250
                   have q252 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q152 q236
                   have q253 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q152 q236)
                   have q254 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q252 q195 q253
                   have q255 := @Cash.Proof.preL _ (Tropic.X.NF.setup q15) f.val _ _ _ 1 q106
                   have q256 := @Cash.Proof.preL _ (Tropic.X.NF.setup q15) q3 _ _ _ 1 q255
                   have q257 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q256 (@Eq.refl Bool true)
                   let q258 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q3 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) f.val (nat_lit 1) q102)
                   let q259 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q258
                   have q260 := Tropic.X.NF.mul q15 q4 q10 q11 q68 q103 q259 (@Eq.refl (NSA.Obj.El q2) q11) q76 q104 q257
                   have q261 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q259
                   let q262 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q143
                   have q263 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q259 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q143) q262 (@Cash.Proof.z (NSA.Obj.El q2)
                     (Tropic.X.NF.setup q15)) q259 q144 q261
                   have q264 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q15 q11 q6) q260 (Tropic.X.NF.atom q15 q6) q263
                   have q265 := @Cash.Proof.preL _ (Tropic.X.NF.setup q15) q9 _ _ _ 2 q82
                   have q266 := @Cash.Proof.preL (NSA.Obj.El q2) (Tropic.X.NF.setup q15) f.val q102 q81 (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q9 (nat_lit 2) q81) 1 q265
                   have q267 := @Cash.Proof.preL _ (Tropic.X.NF.setup q15) q3 _ _ _ 1 q266
                   have q268 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q267 (@Eq.refl Bool true)
                   have q269 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q236 q152
                   have q270 := @Cash.Proof.mulL (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q259 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q143) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15)
                     (⟨1, 0, 0⟩) q81) q236 q152 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q152 q236) q268 q151 q269
                   have q271 := Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q264 (Tropic.X.NF.atom q15 q34) q270
                   have q272 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q218 q251 q254) q271
                   have q273 := fun (q31 : ¬Tropic.Good q15 false false q32) => Tropic.Step.prod_nz _ _ _ _ rfl q31 q80 q272
                   have q274 := @Iff.mpr _ (Tropic.Good q15 false false q32) (Tropic.Op.eqSub q15 q11 q6) (Classical.byContradiction q273)
                   have q276 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q15 q24 3 q3 25 rfl rfl) _ _ (Tropic.spot_intro q15 q24 4 f.val 25 rfl rfl) _ _ (Tropic.spot_intro q15 q24 5 q4 25 rfl rfl) (@Eq.refl (NSA.Obj.El q2) q4)
                     (Tropic.Step.prod_nz q15 q3 f.val q4 rfl q55 q58)
                   have q277 := Tropic.Mag.negUnit q15 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))) q276
                   let q278 := Tropic.Mag.join q15 q25 q20
                   have q279 := Tropic.Mag.ofUnit _ _ q278 _ (@Tropic.Mag.negUnit q15 q24 _ (@Tropic.Mag.ofMul q15 q24 q4 _ (Tropic.spot_intro q15 q24 5 q4 25 rfl rfl) q10 _ (@Tropic.spot_intro q15 q24 6 q10 25 rfl rfl) q11 _
                     (@Tropic.spot_intro q15 q24 7 q11 25 (@Eq.refl (NSA.Obj.El q2) q11) rfl) (@Eq.refl (NSA.Obj.El q2) q11) (@Tropic.Step.prod_nz q15 q4 q10 q11 (@Eq.refl (NSA.Obj.El q2) q11)
                     (Tropic.Step.prod_nz q15 q3 f.val q4 rfl q55 q58) q187)))
                   have q280 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q278 _ q277) _ q279
                   have q281 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q15 q24 _ _ (@Tropic.Mag.ofOne q15 q24 _ (Tropic.spot_intro q15 q24 0 q21 25 rfl rfl))) _ q280
                   have q284 := fun (q282 : ¬Tropic.Cmp q15 q20 q21 f.val) => @Iff.mp _ (¬¬Grow q20 1 f.val) (Iff.refl (¬Scale.Tiny accuracy f.val)) (And.right (@And.right _ _ (@fuel_spec f))) (@Iff.mpr _ _ (@Iff.refl _) q282)
                   have q285 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q15 q278)
                   have q286 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q24 0 q21 25 rfl rfl) _ _ (Tropic.spot_intro q15 q24 4 f.val 25 rfl rfl) (Classical.byContradiction q284) q22 q285
                   have q289 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have q290 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q262
                   have q291 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q15))) q262
                     (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q15))) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) q262 q226 q290
                   have q292 := Tropic.X.NF.sub q15 q6 q21 (Tropic.Op.sub q15 q6 q21) q262 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q15))) (@Cash.Proof.node
                     (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q15))) q262) (Tropic.Op.subRow q15 q6 q21)
                     (Tropic.X.NF.atom q15 q6) (Tropic.X.NF.one q15) q291
                   have q293 := @Iff.mp (q6 ≤ 1) (Tropic.Good q15 true true (Tropic.Op.sub q15 q6 q21)) (Tropic.Op.leSub q15 q6 q21) (@And.right _ _ hlog_two)
                   have q294 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q143 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have q295 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q226 q294 q173
                   have q296 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q11 _ _ _ q292 q293) q295
                   have q297 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q143)
                   have q298 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q226 q297
                   have q300 := @Cash.Proof.preL _ (Tropic.X.NF.setup q15) f.val _ _ _ 1 q109
                   have q301 := @Cash.Proof.preL (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q3 q63 q87 (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) f.val (nat_lit 1) q87) 1 q300
                   have q302 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q301 (@Eq.refl Bool true)
                   have q303 := @Cash.Proof.preL _ (Tropic.X.NF.setup q15) f.val _ _ _ 1 q111
                   have q304 := @Cash.Proof.preL (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q3 q63 q89 (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) f.val (nat_lit 1) q89) 1 q303
                   have q305 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q304 (@Eq.refl Bool true)
                   let q306 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q3 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) f.val (nat_lit 1) q87)
                   let q307 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q306
                   let q308 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q3 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) f.val (nat_lit 1) q89)
                   let q309 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q308
                   have q310 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q307 q309
                   have q311 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q302 q305 q310
                   have q312 := Tropic.X.NF.mul _ q4 _ (Tropic.Op.mul q15 q4 q95) _ _ _ rfl q76 q93 q311
                   have q313 := Tropic.Step.of_zero _ _ true (@Tropic.Step.prod_right q15 q4 q95 _ rfl (Classical.byContradiction q216))
                   have q314 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q308 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have q315 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q306 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                   have q316 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q309 q307 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q308) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15)
                     (⟨1, 0, 0⟩) q306) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) q314 q315 q173
                   have q317 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q11 _ _ _ q312 q313) q316
                   let q318 := Tropic.Op.mul q15 q4 q219
                   have q319 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q304 rfl
                   have q320 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q259 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q308)
                   have q321 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q257 q319 q320
                   have q322 := Tropic.X.NF.mul _ q4 _ q318 _ _ _ (@Eq.refl (NSA.Obj.El q2) q318) q76 q126 q321
                   have q323 := Tropic.Step.of_zero _ _ true (Tropic.Step.prod_right _ q4 _ q318 rfl q220)
                   have q324 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q308 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                   have q325 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q258 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   let q326 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q258
                   have q327 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q308) q259 q309 q326 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15))
                     (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) q324 q325 q173
                   have q328 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q11 _ _ _ q322 q323) q327
                   have q329 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q143
                   have q330 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q329 rfl
                   have q331 := @Cash.Proof.preR _ (Tropic.X.NF.setup q15) q6 _ _ _ 1 q231
                   have q332 := @Cash.Proof.preL (NSA.Obj.El q2) (Tropic.X.NF.setup q15) f.val q81 q143 q87 1 q331
                   have q333 := @Cash.Proof.preL (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q3 (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) f.val (nat_lit 1) q81) q143 (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) f.val
                     (nat_lit 1) q87) 1 q332
                   have q334 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q333 (@Eq.refl Bool true)
                   have q335 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q143) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q306)
                   have q336 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q330 q334 q335
                   have q337 := Tropic.Step.of_zero _ (Tropic.Op.mul q15 (Tropic.Op.sub q15 q221 q21) q262) true (Tropic.X.clearEq _ _ q34 q262 rfl q245)
                   have q338 := Tropic.X.D.good _ _ q11 _ _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q229 rfl q336) q337
                   have q339 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q306 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have q340 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q306) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15)
                     (⟨0, 1, 0⟩) q143) q307 q262 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) q339 q144 q173
                   have q341 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q326 q307
                   let q342 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q307 q326
                   have q343 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q342 q262
                   have q344 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q341 q343
                   have q345 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q309 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q342 q262)
                   have q346 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q344 q345
                   have q347 := Tropic.X.D.plus _ _ _ _ _ _ q328 (Tropic.X.D.negate _ _ _ _ _ q338 q340) q346
                   have q348 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q326 q262
                   have q349 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q326
                   have q350 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q307 q326 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q306) (@Cash.Proof.z (NSA.Obj.El q2)
                     (Tropic.X.NF.setup q15)) q326 q339 q349
                   have q351 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q350 q348
                   have q352 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q326 q262)
                   have q353 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q324 q351 q352
                   have q354 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q326
                   have q355 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q326 q262 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q143) (@Cash.Proof.z (NSA.Obj.El q2)
                     (Tropic.X.NF.setup q15)) q326 q144 q354
                   have q357 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q258 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                   have q360 := fun (q287 : ¬Tropic.Cmp q15 q25 q11 q21) => have q288 := (Tropic.X.D.small _ true _ true q21 _ (Tropic.X.NF.one q15) q287 :); have q299 := (Tropic.X.D.plus _ _ _ _ _ _
                     (Tropic.X.D.negate _ _ _ _ _ q288 q289) q296 q298 :); have q356 := (Tropic.X.D.plus _ _ _ _ _ _ q299 (Tropic.X.D.plus _ _ _ _ _ _ q317 q347 q353) q355 :);
                     have q358 := (Tropic.X.D.doneNeg q15 true q11 q326 q259 q356 q260 q357 :); (Tropic.Step.prod_nz q15 q4 q10 q11 rfl (Tropic.Step.prod_nz q15 q3 f.val q4 rfl q55 q58) q187 (Tropic.Step.sign_zero _ _ q189 q358) :)
                   have q361 := Tropic.Step.prod_nz q15 q4 q10 q11 rfl (Tropic.Step.prod_nz q15 q3 f.val q4 rfl q55 q58) q187
                   have q362 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q15 q278)
                   have q363 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q24 7 q11 25 rfl rfl) _ _ (Tropic.spot_intro q15 q24 0 q21 25 rfl rfl) (Classical.byContradiction q360) q361 q362
                   have q364 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q15 q24 q278 _ (@Tropic.Mag.ofMul q15 q24 q3 _ (Tropic.spot_intro q15 q24 3 q3 25 rfl rfl) q10 _ (@Tropic.spot_intro q15 q24 6 q10 25 rfl rfl) q12 _
                     (Tropic.spot_intro q15 q24 9 q12 25 rfl rfl) rfl (@Tropic.Step.prod_nz q15 q3 q10 q12 rfl q55 q187))) _ (Tropic.Mag.plus _ _ _ _ q286 _ q363)
                   have q367 := fun (q275 : ¬Tropic.Cmp q15 q20 q12 q21) => have q365 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q24 0 q21 25 rfl rfl) _ _ (Tropic.spot_intro q15 q24 9 q12 25 rfl rfl) q275 q22 _
                     (Tropic.Mag.plus _ _ _ _ q281 _ q364) (@Tropic.checked q15 q24 _ 25 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q29 q365) :)
                   have q370 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q15 q24 0 q21 25 rfl rfl)
                   have q371 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q278 _ q370) 3
                   have q372 := Tropic.Mag.plus _ _ _ _ q371 _ (Tropic.Mag.ofUnit _ _ q278 _ q277)
                   have q373 := Tropic.Mag.ofMul q15 q24 q9 (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.spot_intro q15 q24 2 q9 25 rfl rfl) q9 (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.spot_intro q15 q24 2 q9 25 rfl rfl) q10 (Tropic.Pack.spot
                     (Nat.pow 25 6)) (Tropic.spot_intro q15 q24 6 q10 25 rfl rfl) (Tropic.Op.powTwo q15 q9) q187
                   have q374 := Tropic.Mag.negUnit q15 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))) q373
                   have q375 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q278 _ q374) _ q279
                   have q376 := Tropic.Mag.strong _ _ q278 _ _ _ (Tropic.spot_intro q15 q24 0 q21 25 rfl rfl) _ _ (Tropic.spot_intro q15 q24 8 q23 25 rfl rfl) q54 q22
                   have q377 := Tropic.Mag.plus _ _ _ _ q376 _ (@Tropic.Mag.plus q15 q24 q278 _ (@Tropic.Mag.weak q15 q24 q278 q25 q23 _ (Tropic.spot_intro q15 q24 8 q23 25 rfl rfl) q3 _ (Tropic.spot_intro q15 q24 3 q3 25 rfl rfl)
                     (Classical.byContradiction q52) (Tropic.Step.cmp_z _ _ _ _ q54) q362) _ q363)
                   have q382 := fun (q1 : ¬(q11 = q6 ∧ Scale.Mod accuracy q12 ∧ Scale.Mod accuracy q9)) => have q369 := (fun (q30 : Tropic.Cmp q15 q20 q9 q21) => have q368 := (@And.intro (Scale.Mod accuracy q12) (Scale.Mod accuracy q9)
                     (Classical.byContradiction q367) q30 :); (q1 (And.intro q274 q368) :) :); have q378 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q15 q24 q278 _ (@Tropic.Mag.strong q15 q24 q278 q20 q21 _
                     (Tropic.spot_intro q15 q24 0 q21 25 rfl rfl) q9 _ (Tropic.spot_intro q15 q24 2 q9 25 rfl rfl) q369 q22) _ q286) _ q377 :); have q379 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q372 _ q375) _ q378 :);
                     have q380 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q24 0 q21 25 rfl rfl) _ _ (Tropic.spot_intro q15 q24 2 q9 25 rfl rfl) q369 q22 _ q379 (@Tropic.checked q15 q24 _ 25 rfl (@Eq.refl Bool true)) :);
                     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q29 q380) :)
                   exact Classical.byContradiction q382)

/-- Per-unit gain for quantized coefficients. -/
def jump (f : Fuel) : Gain :=
  ⟨(launch f).val / δ, by (set_option backward.isDefEq.respectTransparency false in
                           have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                           let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                           let q4 := Q 503500000
                           have q7 := fun (q5 : ¬Tropic.Good q3 true false (Tropic.Op.inv q3 q4)) => @Iff.mp (0 < q4) (¬Tropic.Good q3 true true q4) (Tropic.Op.ltNot q3 (Tropic.Step.zero q3) q4) (@And.left _ _ (@Q_large _)) (@Iff.mp _ _
                             (@Tropic.Step.inv_good q3 q4 _ rfl _ _) (@Tropic.Step.sign_cover q3 _ q5))
                           have q8 := Tropic.Step.prod_sign q3 ((launch f).val) (Tropic.Op.inv q3 q4) ((launch f).val / δ) (Tropic.Op.divRow q3 ((launch f).val) q4) false false (And.left (cost (launch f))) (Classical.byContradiction q7)
                           exact Classical.byContradiction (fun (q1 : ¬0 ≤ (launch f).val / δ) => q1 q8)), by 
                                   (set_option backward.isDefEq.respectTransparency false in
                                    have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                    let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                    let q5 := Q 503000000
                                    have q7 := fun (q2 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _ (@Q_large _))
                                      (Tropic.Step.of_zero q4 q5 true q2)
                                    let q8 := Tropic.Step.one q4
                                    have q9 := Tropic.Step.cmp_link q4 (Scale.v accuracy) q5 q8 (@And.right _ _ (@QS_cmp _)) q7
                                    have q10 := @Nat.le_of_ble_eq_true (Nat.succ 503000000) 503500000 rfl
                                    have q11 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Q 503500000) q8) (@Iff.refl _) (Q_gap q10)
                                    have q12 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q8) fun h => (launch f).val / δ) (Tropic.fork q4 2 (fun h => Q 503500000) (Tropic.fork q4 3 (fun h =>
                                      Tropic.Op.inv q4 (Q 503500000)) fun h => (launch f).val)) }) 2 (Q 503500000) 13 rfl rfl
                                    have q13 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q8) fun h => (launch f).val / δ) (Tropic.fork q4 2 (fun h => Q 503500000) (Tropic.fork q4 3 (fun h =>
                                      Tropic.Op.inv q4 (Q 503500000)) fun h => (launch f).val)) }) 3 (Tropic.Op.inv q4 (Q 503500000)) 13 rfl rfl
                                    have q14 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Op.inv q4 (Q 503500000))
                                    have q15 := Tropic.Mag.ofInv _ _ _ _ q12 _ _ q13 q14 (Tropic.Step.cmp_z _ _ _ _ q11)
                                    have q16 := Tropic.Mag.ofUnit _ _ (Scale.v polish) _ (Tropic.Mag.negUnit _ _ _ q15)
                                    have q17 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 q8 13 rfl rfl))) _ q16
                                    have q21 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q8) fun h => (launch f).val / δ) (Tropic.fork q4 2 (fun h => Q 503500000) (Tropic.fork q4 3 (fun h =>
                                      Tropic.Op.inv q4 (Q 503500000)) fun h => (launch f).val)) }) 4 ((launch f).val) 13 rfl rfl
                                    have q22 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q8) fun h => (launch f).val / δ) (Tropic.fork q4 2 (fun h => Q 503500000) (Tropic.fork q4 3 (fun h =>
                                      Tropic.Op.inv q4 (Q 503500000)) fun h => (launch f).val)) }) 0 q8 13 rfl rfl
                                    have q24 := Tropic.Mag.strong _ _ (Scale.v polish) _ _ _ q22 _ _ q12 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q9
                                    have q26 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q8) fun h => (launch f).val / δ) (Tropic.fork q4 2 (fun h => Q 503500000) (Tropic.fork q4 3 (fun h =>
                                      Tropic.Op.inv q4 (Q 503500000)) fun h => (launch f).val)) }) 1 ((launch f).val / δ) 13 rfl rfl
                                    have q27 := Tropic.checked q4 ({ base := 13, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q8) fun h => (launch f).val / δ) (Tropic.fork q4 2 (fun h => Q 503500000) (Tropic.fork q4 3 (fun h =>
                                      Tropic.Op.inv q4 (Q 503500000)) fun h => (launch f).val)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus
                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                      (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))))))) 13 rfl rfl
                                    have q29 := fun (q1 : ¬Scale.Mod polish ((launch f).val / δ)) => have q20 := (fun (q18 : Tropic.Good q4 false false (launch f).val) => Tropic.Step.cmp_z q4 (Scale.v polish) ((launch f).val / δ) q8 q1
                                      (@Tropic.Step.prod_left q4 _ _ _ (@Tropic.Op.divRow q4 _ _) q18) :); have q23 := (Tropic.Mag.weak _ _ _ _ _ _ q21 _ _ q22 (And.right (cost (launch f))) q20 (Tropic.Mag.rootMark q4 (Scale.v polish)) :);
                                      have q25 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofMul q4 _ _ _ (@Tropic.spot_intro q4 _ 4 _ 13 rfl rfl) _ _ q13 _ _ (@Tropic.spot_intro q4 _ 1 _ 13 rfl rfl)
                                      (@Tropic.Op.divRow q4 _ _) (@Tropic.Step.cmp_z q4 _ _ q8 q1))) _ (Tropic.Mag.plus _ _ _ _ q23 _ q24) :); have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ q26 q1 q9 _
                                      (Tropic.Mag.plus _ _ _ _ q17 _ q25) q27 :); (Tropic.Mag.finish _ _ q28 :)
                                    exact Classical.byContradiction q29)⟩

theorem jump_gain (f) : (jump f).val = (launch f).val / δ := rfl

variable {I : NSA.Obj.{0}}

private theorem repeat_sum {m n : ℕ} {A : Type} [Fintype A]
    (e : Fin m × A ↪ Fin n) (v : A → ℤ) (c : ℝ) :
    ∑ i, (c * ((Function.extend e (fun t => v t.2) (fun _ => 0)) i : ℤ)) ^ 2 =
      m * ∑ j, (c*(v j : ℝ))^2 := by
  rw [←sum_subset (subset_univ (univ.map e)),sum_map]
  · simp [e.injective.extend_apply,Fintype.sum_prod_type]
  · intro i _ h
    simp at h
    rw [Function.extend_apply']
    · simp
    · rintro ⟨⟨j,a⟩,k⟩; exact h j a k

/-- Walk variance == target sigma squared (on grid). -/
theorem stamp_total [fin : HFinite I] (f : Fuel) (e : Seats I) (v w : IV I) :
    lineVar f.val (jump f).val (stamp e (changeBy v w)) 0 =
      sigma (point v) (point w) ^ 2 := by
  rw [jump_gain]
  have k := (launch_gain f).1
  generalize (launch f).val = c at *
  generalize f.val = r at *
  (suffices q0 : ∀ (capture : ℕ), ∀ (x11 : ℝ), ∀ (x12 : ℝ), (Nat.cast capture * x11 * x12 ^ OfNat.ofNat (nat_lit 2) = Real.log (Nat.cast
     (nat_lit 2))) → ∀ {x14 : Type}, ∀ [x15 : Finite x14], ∀ (x16 : ℕ), ∀ (x17 : ℝ), ∀ (x18 : Fin capture × x14 ↪ Fin x16), ∀ (x19 : x14 → ℤ), ∀ (x20 : x14 → ℤ), @Eq ℝ (@HMul.hMul ℝ ℝ ℝ _ x11 (@Finset.sum (Fin x16) ℝ _ univ (fun
     (i : Fin x16) => @ite ℝ (@LE.le ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) i.val) _ ((x12 / x17 * Int.cast (Function.extend (DFunLike.coe x18) (fun t => (fun i => x19 i - x20 i) t.2) (fun x => 0) i)) ^ 2) 0))) (@HPow.hPow ℝ ℕ ℝ _
     (@Real.sqrt (@HMul.hMul ℝ ℝ ℝ _ (@Real.log (@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) _ sigma._proof_1))) (∑' (i : x14), ((fun i => Int.cast (x19 i) / x17) i - (fun i => Int.cast (x20 i) / x17) i) ^ 2))) 2) from
     (by
      set_option backward.isDefEq.respectTransparency false in
      let q6 := fixed ℝ
      have q9 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast J * r) (c ^ 2 :)
      have q10 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast J) r
      have q16 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 2 c
      have q19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q60 := stamp e (changeBy v w)
      have q66 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv c δ
      have q81 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 2 (sigma (point v) (point w))
      have q112 := fun (q1 : ShelfModel.Stage) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ (Nat.cast 2)) :);
        have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 2) _ q20 :); have q110 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (QN 505000000) q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ J _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast J) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (hnatCast J) _ (fun i => Nat.cast
        (q2 i)) (@Transfer.Prog.models_empty q1) q12 :); have q108 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 r q4) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ r _ q4 q13 q5 :);
        have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (hnatCast J * r) _ (fun i => Nat.cast (q2 i) * q4 i) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q14) :); have q106 := (fun
        (q7 : ShelfModel.Sample → ℝ) (q8 : Rep q1 c q7) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ c _ q7 (@Transfer.Prog.models_empty q1) q8 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (c ^ 2 :) _
        (fun i => q7 i ^ 2 :) q15 (Transfer.Prog.rep_read _ _ _ _ _ q16 _ q17) :); have q22 := (Transfer.tr_eq _ _ _ (hlog 2) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q9 _ q18) q21 :); have q105 := (fun (q23 : Reidx q1)
        (q24 : (∀ (i : ShelfModel.Sample), Nat.cast (q2 (q23.run i)) * q4 (q23.run i) * q7 (q23.run i) ^ 2 = Real.log (Nat.cast 2) :)) => have q103 := (fun (q25 : ShelfModel.Sample → Type) (q26 : Rep q23.stage I q25) =>
        have q27 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ q25 (@Transfer.Prog.models_empty _) q26)) :); have q102 := (fun (q28 : Reidx q23.stage)
        (q29 : ∀ (i : ShelfModel.Sample), Finite (q25 (q28.run i))) => have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ J _ (fun i => q2 (q23.run (q28.run i))) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx
        (Rep.reidx q3 q23) q28) :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin J) _ (fun i => Fin (q2 (q23.run
        (q28.run i)))) (@Transfer.Prog.models_empty q28.stage) q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q25 (q28.run i)) q36 (Rep.reidx q26 q28) :);
        have q38 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (ProdObj (HFin J) I) _ (fun i => Fin (q2 (q23.run (q28.run i))) × q25
        (q28.run i)) (@Transfer.Prog.models_empty q28.stage) q38 :); have q100 := (fun (q30 : ShelfModel.Sample → ℕ) (q31 : Rep q28.stage (QN 506000000) q30) => have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q30
        (@Transfer.Prog.models_empty q28.stage) q31 :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bank _ (fun i => Fin
        (q30 i)) q39 q41 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ↪ ρ.2) _ _ q42 :); have q98 := (fun (q32 : ShelfModel.Sample → ℝ) (q33 : Rep q28.stage (Q 503500000) q32) => have q97 := (fun (q44 : Reidx q28.stage)
        (q45 : (i : ShelfModel.Sample) → Fin (q2 (q23.run (q28.run (q44.run i)))) × q25 (q28.run (q44.run i)) ↪ Fin (q30 (q44.run i))) (q46 : Rep q44.stage e q45) => have q47 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ I _ (fun i => q25 (q28.run (q44.run i))) (@Transfer.Prog.models_empty q44.stage) (Rep.reidx (Rep.reidx q26 q28) q44) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q47 (@Transfer.tr_std q44.stage Type ℤ) :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q48 :); have q96 := (fun (q50 : Reidx q44.stage)
        (q51 : (i : ShelfModel.Sample) → q25 (q28.run (q44.run (q50.run i))) → ℤ) (q52 : Rep q50.stage v q51) => have q53 := (Rep.reidx (Rep.reidx (Rep.reidx q26 q28) q44) q50 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ I _ (fun i => q25 (q28.run (q44.run (q50.run i)))) (@Transfer.Prog.models_empty q50.stage) q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℤ) _
        (fun i => ℤ) q54 (@Transfer.tr_std q50.stage Type ℤ) :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q55 :); have q61 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q23) q28) q44) q50 :);
        have q67 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q8 q23) q28) q44) q50 :); have q95 := (fun (q57 : Reidx q50.stage) (q58 : (i : ShelfModel.Sample) → q25 (q28.run (q44.run (q50.run (q57.run i)))) → ℤ)
        (q59 : Rep q57.stage w q58) => have q62 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ r _ (fun i => q4 (q23.run (q28.run (q44.run (q50.run (q57.run i)))))) (@Transfer.Prog.models_empty q57.stage) (Rep.reidx q61 q57) :);
        have q63 := (Rep.reidx (Rep.reidx (Rep.reidx q31 q44) q50) q57 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 506000000) _ (fun i => q30 (q44.run (q50.run (q57.run i)))) q62 q63 :);
        have q65 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) q64 (@Transfer.tr_std q57.stage ℕ 0) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ c _ (fun i => q7 (q23.run (q28.run (q44.run
        (q50.run (q57.run i)))))) (@Transfer.Prog.models_empty q57.stage) (Rep.reidx q67 q57) :); have q69 := (Rep.reidx (Rep.reidx (Rep.reidx q33 q44) q50) q57 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ δ _ (fun i =>
        q32 (q44.run (q50.run (q57.run i)))) q68 q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (c / δ) _ (fun i => q7 (q23.run (q28.run (q44.run (q50.run (q57.run i))))) / q32 (q44.run (q50.run (q57.run i)))) q65
        (Transfer.Prog.rep_read _ _ _ _ _ q66 _ q70) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 505000000) _ (fun i => q2 (q23.run (q28.run (q44.run (q50.run (q57.run i))))))
        (@Transfer.Prog.models_empty q57.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q23) q28) q44) q50) q57) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ I _ (fun i => q25 (q28.run (q44.run (q50.run (q57.run i))))) q72 (Rep.reidx q53 q57) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 506000000) _ (fun i => q30 (q44.run (q50.run
        (q57.run i)))) q73 q63 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.2 × ρ.1.2 ↪ Fin ρ.2) (Seats I) _ e _ (fun i => q45 (q50.run (q57.run i))) q74 (@Rep.reidx _ _ _ e _ (@Rep.reidx _ _ _ e q45 q46 q50) q57) :);
        have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (@changeBy._proof_1 I v w) _ (@Transfer.Prog.models_push _ _ _ _ _ w _ q58 (@Transfer.Prog.models_push _ _ _ _ _ v _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _
        (@Transfer.Prog.models_empty q57.stage) (Rep.reidx q53 q57)) (@Rep.reidx _ _ _ v q51 q52 q57)) q59) :); have q77 := (@Transfer.Prog.models_push q57.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × (Fin ρ.1.1.2 × ρ.1.2 ↪ Fin ρ.2)) (fun ρ => ρ.1.1.2 → ℤ) (IV I) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun ρ => Fin ρ.1.1.2 × ρ.1.2 ↪ Fin ρ.2) (Seats I)
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
        (fixed ℕ) Transfer.Prog.empty (QN 505000000)) I) (QN 506000000)) e) (changeBy v w) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q23.run (q28.run (q44.run (q50.run (q57.run i)))))⟩, q25 (q28.run (q44.run (q50.run (q57.run i))))⟩, q30 (q44.run
        (q50.run (q57.run i)))⟩, q45 (q50.run (q57.run i))⟩) (fun i i_1 => q51 (q57.run i) i_1 - q58 i i_1) q75 q76 :); have q78 := (Transfer.Prog.rep_read _ _ _ _ _ (@stamp._proof_1 I e (changeBy v w)) _ q77 :);
        have q79 := (@Transfer.Prog.models_push q57.stage ((_ : (_ : (_ : (_ : PUnit.{1}) × ℝ) × ℕ) × ℕ) × ℝ) (fun ρ => Fin ρ.1.1.2 → ℤ) Weights (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℝ) × ℕ) × ℕ) (fun ρ => ℝ) q6
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℝ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) q6 Transfer.Prog.empty r) (QN 506000000)) 0)
        (c / δ)) q60 (fun i => ⟨⟨⟨⟨PUnit.unit, q4 (q23.run (q28.run (q44.run (q50.run (q57.run i)))))⟩, q30 (q44.run (q50.run (q57.run i)))⟩, 0⟩, q7 (q23.run (q28.run (q44.run (q50.run (q57.run i))))) / q32 (q44.run (q50.run (q57.run i)))⟩)
        (fun i => Function.extend (DFunLike.coe (q45 (q50.run (q57.run i)))) (fun t => q51 (q57.run i) t.2 - q58 i t.2) fun x => 0) q71 q78 :); have q80 := (Transfer.Prog.rep_read _ _ _ _ _ (lineVar._proof_1 r (c / δ) q60 0) _ q79 :);
        have q82 := (Transfer.Prog.rep_read _ _ _ _ _ (@point._proof_1 I v) _ (@Transfer.Prog.models_push _ _ _ q6 _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ v _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _
        (@Transfer.Prog.models_empty q57.stage) (Rep.reidx q53 q57)) (@Rep.reidx _ _ _ v q51 q52 q57)) q69) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q25 (q28.run (q44.run
        (q50.run (q57.run i))))) (@Transfer.Prog.models_empty q57.stage) (Rep.reidx q53 q57) :); have q84 := (@Transfer.Prog.models_push q57.stage ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℝ) (Temp I) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (point v) (fun i => ⟨PUnit.unit, q25 (q28.run (q44.run (q50.run (q57.run i))))⟩) (fun i i_1 => Int.cast (q51 (q57.run i) i_1) / q32 (q44.run (q50.run (q57.run i)))) q83 q82 :);
        have q85 := (Transfer.Prog.rep_read _ _ _ _ _ (@point._proof_1 I w) _ (@Transfer.Prog.models_push _ _ _ q6 _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ w _ q58 q83 q59) q69) :); have q86 := (@Transfer.Prog.models_push q57.stage
        ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ)) (fun ρ => ρ.1.2 → ℝ) (Temp I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℝ) (Temp I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty I) (point v)) (point w) (fun i => ⟨⟨PUnit.unit, q25 (q28.run (q44.run (q50.run (q57.run i))))⟩, fun i_1 => Int.cast (q51 (q57.run i) i_1) / q32 (q44.run (q50.run (q57.run i)))⟩)
        (fun i i_1 => Int.cast (q58 i i_1) / q32 (q44.run (q50.run (q57.run i)))) q84 q85 :); have q87 := (Transfer.Prog.rep_read _ _ _ _ _ (@sigma._proof_2 I (point v) (point w)) _ q86 :); have q88 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q6 _ (sigma (point v) (point w)) _ (fun i => √(Real.log 2 * ∑' (i_1 : q25 (q28.run (q44.run (q50.run (q57.run i))))), (Int.cast (q51 (q57.run i) i_1) / q32 (q44.run (q50.run (q57.run i))) - Int.cast (q58 i i_1) / q32 (q44.run
        (q50.run (q57.run i)))) ^ 2) :) (@Transfer.Prog.models_empty q57.stage) q87 :); have q89 := (Transfer.tr_eq _ _ (lineVar r (c / δ) q60 0) _ _ _ q80 (Transfer.Prog.rep_read _ _ _ _ _ q81 _ q88) :);
        have q93 : (∀ (q90 : ShelfModel.Sample), (q4 (q23.run (q28.run (q44.run (q50.run (q57.run q90))))) * ∑ i, if 0 ≤ i.val then (q7 (q23.run (q28.run (q44.run (q50.run (q57.run q90))))) / q32 (q44.run (q50.run (q57.run q90))) * Int.cast
          (Function.extend (DFunLike.coe (q45 (q50.run (q57.run q90)))) (fun t => (fun i => q51 (q57.run q90) i - q58 q90 i) t.2) (fun x => 0) i)) ^ 2 else 0) = √(Real.log 2 * ∑' (i : q25 (q28.run (q44.run (q50.run
          (q57.run q90))))), ((fun i => Int.cast (q51 (q57.run q90) i) / q32 (q44.run (q50.run (q57.run q90)))) i - (fun i => Int.cast (q58 q90 i) / q32 (q44.run (q50.run (q57.run q90)))) i) ^ 2) ^ 2 :) := (fun (q90 : ShelfModel.Sample) =>
        let q91 := (q44.run (q50.run (q57.run q90)) :); (@q0 _ _ _ (q24 (q28.run q91)) _ (q29 q91) (q30 q91) (q32 q91) (q45 (q50.run (q57.run q90))) (q51 (q57.run q90)) (q58 q90) :) :); (Transfer.doneBase q57.stage _
        (Transfer.finish _ _ q89 q93) :) :); (Transfer.discharge _ _ (IV I) _ _ q56 q95 :) :); (Transfer.discharge _ _ (IV I) _ _ q49 q96 :) :); (Transfer.discharge _ _ (Seats I) _ _ q43 q97 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q28.stage Type ℝ) q98 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28.stage Type ℕ) q100 :) :); (Transfer.dischargeProof _ _ _ fin _ q27 q102 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q23.stage (Type 1) Type) q103 :) :); (Transfer.dischargeProof _ _ _ k _ q22 q105 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q106 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℝ) q108 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q110 :)
      exact Transfer.doneClose _ _ q112); clear I stamp_total fin e v w c r k; intro capture r c k I fin capture capture e v w)
  let := Fintype.ofFinite I
  rw [Real.sq_sqrt (by positivity),tsum_fintype]
  simp only [Nat.zero_le,if_true]
  push_cast at k
  rw [repeat_sum e (fun i => v i - w i),← k]
  simp only [mul_sum]
  apply sum_congr rfl; intro i _
  push_cast; ring

/-- Walk for difference of temperatures. -/
theorem Seating.walk [HFinite I] {e : Seats I} (h : Seating e) (f : Fuel) {v w : Temp I}
    (mv : ∀ i, accuracy.Mod (v i)) (mw : ∀ i, accuracy.Mod (w i)) :
    Walk f (jump f) (stamp e (changeBy (quant v) (quant w)))
      (spanN I) (sigma (point (quant v)) (point (quant w))) := by
  have V (i) : accuracy.Mod (point (quant v) i) := by (set_option backward.isDefEq.respectTransparency false in
                                                       let q2 := ieval (point (quant v)) i
                                                       have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                       let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                       let q6 := Q 503000000
                                                       have q8 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Q_large _))
                                                         (Tropic.Step.of_zero q5 q6 true q3)
                                                       let q9 := Tropic.Step.one q5
                                                       have q10 := Tropic.Step.cmp_link q5 (Scale.v accuracy) q6 q9 (@And.right _ _ (@QS_cmp _)) q8
                                                       let q12 := Tropic.Step.two q5
                                                       have q13 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q2) (Tropic.fork q5 2 (fun h => ieval v i - q2) fun h => ieval v i) }) 2
                                                         (ieval v i - q2) 7 rfl rfl
                                                       have q14 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q2) (Tropic.fork q5 2 (fun h => ieval v i - q2) fun h =>
                                                         ieval v i) }) 1 q2 7 rfl rfl
                                                       have q15 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q2) (Tropic.fork q5 2 (fun h => ieval v i - q2) fun h => ieval v i) }) 3
                                                         (ieval v i) 7 rfl rfl
                                                       have q16 := Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ q15 (Tropic.Op.subRow q5 (ieval v i) q2)
                                                       have q17 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzNeg _ _ _ q16)
                                                       have q28 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q2) (Tropic.fork q5 2 (fun h => ieval v i - q2) fun h =>
                                                         ieval v i) }) 0 q9 7 rfl rfl
                                                       have q29 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v accuracy) q9 (ieval v i - q2)) (@Iff.refl _) (point_near mv i)
                                                       have q32 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q2) (Tropic.fork q5 2 (fun h => ieval v i - q2) fun h => ieval v i) })
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                         (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                                       have q34 := fun (q1 : ¬Scale.Mod accuracy q2) => have q23 := (fun (q18 : Tropic.Cmp q5 q12 q2 (ieval v i)) => have q19 := (Tropic.Step.cmp_link _ _ _ _ q18 (Tropic.Step.cmp_z q5
                                                         (Scale.v accuracy) q2 q9 q1) :); have q20 := (Tropic.Mag.weak _ _ _ _ _ _ q15 _ _ (@Tropic.spot_intro q5 _ 0 q9 7 rfl rfl) (mv i) q19 (Tropic.Mag.rootMark q5 (Scale.v accuracy)) :);
                                                         have q21 := (Tropic.Mag.plus _ _ _ _ q20 _ (@Tropic.Mag.weak q5 _ _ q12 q2 _ q14 _ _ q15 q18 (Tropic.Step.cmp_z q5 (Scale.v accuracy) q2 q9 q1) (@Tropic.Mag.twoMark q5 _)) :);
                                                         have q22 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 q9 7 rfl rfl) _ _ q14 q1 q10 _ q21 (@Tropic.checked q5 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q22 :) :);
                                                         have q26 := (fun (q11 : ¬Tropic.Cmp q5 q12 q2 (ieval v i - q2)) => have q24 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3)))
                                                         (Tropic.Lin.ofSmall _ _ false _ true _ _ q15 q23) (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q13 q11) :); (Tropic.Lin.finish _ _ _ _ true _
                                                         (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q17 _ q24) 0 (@Tropic.checked q5 _ _ 7 rfl rfl) (Tropic.Step.cmp_z q5 (Scale.v accuracy) q2 q9 q1) :) :);
                                                         have q27 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q26) (Tropic.Step.cmp_z q5 (Scale.v accuracy) q2 q9 q1) :); have q30 := (Tropic.Mag.strong _ _
                                                         (Scale.v accuracy) _ _ _ q13 _ _ q28 q29 q27 :); have q31 := (Tropic.Mag.plus _ _ _ _ q30 _ (@Tropic.Mag.weak q5 _ _ q12 q2 _ q14 _ _ q13 (Classical.byContradiction q26)
                                                         (Tropic.Step.cmp_z q5 (Scale.v accuracy) q2 q9 q1) (@Tropic.Mag.twoMark q5 _)) :); have q33 := (Tropic.Mag.forceOut _ _ _ _ _ _ q28 _ _ q14 q1 q10 _ q31 q32 :);
                                                         (Tropic.Mag.finish _ _ q33 :)
                                                       exact Classical.byContradiction q34)
  have W (i) : accuracy.Mod (point (quant w) i) := by (set_option backward.isDefEq.respectTransparency false in
                                                       let q2 := ieval (point (quant w)) i
                                                       have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                       let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                       let q6 := Q 503000000
                                                       have q8 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Q_large _))
                                                         (Tropic.Step.of_zero q5 q6 true q3)
                                                       let q9 := Tropic.Step.one q5
                                                       have q10 := Tropic.Step.cmp_link q5 (Scale.v accuracy) q6 q9 (@And.right _ _ (@QS_cmp _)) q8
                                                       let q12 := Tropic.Step.two q5
                                                       have q13 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q2) (Tropic.fork q5 2 (fun h => ieval w i - q2) fun h => ieval w i) }) 2
                                                         (ieval w i - q2) 7 rfl rfl
                                                       have q14 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q2) (Tropic.fork q5 2 (fun h => ieval w i - q2) fun h =>
                                                         ieval w i) }) 1 q2 7 rfl rfl
                                                       have q15 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q2) (Tropic.fork q5 2 (fun h => ieval w i - q2) fun h => ieval w i) }) 3
                                                         (ieval w i) 7 rfl rfl
                                                       have q16 := Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ q15 (Tropic.Op.subRow q5 (ieval w i) q2)
                                                       have q17 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzNeg _ _ _ q16)
                                                       have q28 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q2) (Tropic.fork q5 2 (fun h => ieval w i - q2) fun h =>
                                                         ieval w i) }) 0 q9 7 rfl rfl
                                                       have q29 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v accuracy) q9 (ieval w i - q2)) (@Iff.refl _) (point_near mw i)
                                                       have q32 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q2) (Tropic.fork q5 2 (fun h => ieval w i - q2) fun h => ieval w i) })
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                         (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                                       have q34 := fun (q1 : ¬Scale.Mod accuracy q2) => have q23 := (fun (q18 : Tropic.Cmp q5 q12 q2 (ieval w i)) => have q19 := (Tropic.Step.cmp_link _ _ _ _ q18 (Tropic.Step.cmp_z q5
                                                         (Scale.v accuracy) q2 q9 q1) :); have q20 := (Tropic.Mag.weak _ _ _ _ _ _ q15 _ _ (@Tropic.spot_intro q5 _ 0 q9 7 rfl rfl) (mw i) q19 (Tropic.Mag.rootMark q5 (Scale.v accuracy)) :);
                                                         have q21 := (Tropic.Mag.plus _ _ _ _ q20 _ (@Tropic.Mag.weak q5 _ _ q12 q2 _ q14 _ _ q15 q18 (Tropic.Step.cmp_z q5 (Scale.v accuracy) q2 q9 q1) (@Tropic.Mag.twoMark q5 _)) :);
                                                         have q22 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 q9 7 rfl rfl) _ _ q14 q1 q10 _ q21 (@Tropic.checked q5 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q22 :) :);
                                                         have q26 := (fun (q11 : ¬Tropic.Cmp q5 q12 q2 (ieval w i - q2)) => have q24 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3)))
                                                         (Tropic.Lin.ofSmall _ _ false _ true _ _ q15 q23) (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q13 q11) :); (Tropic.Lin.finish _ _ _ _ true _
                                                         (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q17 _ q24) 0 (@Tropic.checked q5 _ _ 7 rfl rfl) (Tropic.Step.cmp_z q5 (Scale.v accuracy) q2 q9 q1) :) :);
                                                         have q27 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q26) (Tropic.Step.cmp_z q5 (Scale.v accuracy) q2 q9 q1) :); have q30 := (Tropic.Mag.strong _ _
                                                         (Scale.v accuracy) _ _ _ q13 _ _ q28 q29 q27 :); have q31 := (Tropic.Mag.plus _ _ _ _ q30 _ (@Tropic.Mag.weak q5 _ _ q12 q2 _ q14 _ _ q13 (Classical.byContradiction q26)
                                                         (Tropic.Step.cmp_z q5 (Scale.v accuracy) q2 q9 q1) (@Tropic.Mag.twoMark q5 _)) :); have q33 := (Tropic.Mag.forceOut _ _ _ _ _ _ q28 _ _ q14 q1 q10 _ q31 q32 :);
                                                         (Tropic.Mag.finish _ _ q33 :)
                                                       exact Classical.byContradiction q34)
  refine ⟨stamp_change_valid e v w,h.le,h.span,h.short _,?_,stamp_total ..,
    Sigma.nn .., Sigma.mild h.size V W⟩
  intro b
  rw [stepGain_val _ (stamp_change_valid _ _ _ _)]
  rcases bank_cases e b with ⟨j,i,rfl⟩|k
  · rw [stamp_hit,show isnd (ipair j i) = i by simp,change_apply,hintCast_sub]
    specialize V i; specialize W i; rw [point_apply] at V W
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := (jump f).val
     let q3 : (Hy ℝ) := hintCast (ieval (quant v) i)
     let q4 : (Hy ℝ) := hintCast (ieval (quant w) i)
     let q5 := q3 - q4
     let q6 := |q5|
     let q7 := q2 * q6
     let q8 := q7 ^ 2
     let q9 := hnatCast J * q8
     have q11 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q12 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q11 }
     let q15 := Scale.v accuracy
     let q16 := Tropic.Step.one q12
     have q18 := @Nat.le_of_ble_eq_true (Nat.succ 503000000) 503500000 rfl
     let q19 := Q 503000000
     let q20 := Q 503500000
     have q21 := @Iff.mp _ (¬Tropic.Cmp q12 q19 q20 q16) (@Iff.refl _) (Q_gap q18)
     let q23 := Tropic.Op.inv q12 q20
     let q24 := Tropic.Step.zero q12
     have q26 := fun (q22 : ¬Tropic.Good q12 true false q23) => @Iff.mp (0 < q20) (¬Tropic.Good q12 true true q20) (Tropic.Op.ltNot q12 q24 q20) (@And.left _ _ (@Q_large _)) (@Iff.mp _ _ (@Tropic.Step.inv_good q12 q20 q23 rfl _ _)
       (@Tropic.Step.sign_cover q12 q23 q22))
     have q27 := Iff.mp (@Tropic.Step.inv_good q12 q20 _ rfl _ _) (Classical.byContradiction q26)
     let q28 := Tropic.Op.mul q12 q2 q20
     have q29 := Tropic.Step.prod_sign q12 q2 q20 q28 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q28) false false (And.left (cost (jump f))) q27
     let q30 := (launch f).val
     let q32 := Tropic.Step.two q12
     have q35 := fun (q33 : Tropic.Good q12 false false f.val) => @Iff.mp (0 < f.val) (¬Tropic.Good q12 true true f.val) (Tropic.Op.ltNot q12 q24 f.val) (@And.left _ _ (@fuel_spec f)) (Tropic.Step.of_zero q12 f.val true q33)
     have q36 := Tropic.Step.cmp_link q12 q15 f.val q16 (And.left (@And.right _ _ (@fuel_spec f))) q35
     have q39 := fun (q37 : Tropic.Good q12 false false q19) => @Iff.mp (0 < q19) (¬Tropic.Good q12 true true q19) (Tropic.Op.ltNot q12 q24 q19) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q12 q19 true q37)
     let q40 := hintCast (ieval (quant v) i) / δ
     let q41 := q30 ^ 2
     let q42 := Tropic.Op.sub q12 q6 q5
     let q43 := Tropic.Op.mul q12 q2 q42
     let q44 := Tropic.Op.mul q12 q42 q23
     let q45 := hintCast (ieval (quant w) i) / δ
     let q46 := Tropic.Op.sub q12 q6 (Tropic.Op.neg q12 q5)
     let q47 := Tropic.Op.mul q12 q2 q46
     let q48 := Tropic.Op.mul q12 q46 q23
     have q49 := Tropic.spot_intro q12 ({ base := 57, env := Tropic.fork q12 9 (Tropic.fork q12 4 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q16) fun h => q19) (Tropic.fork q12 2 (fun h => q9) (Tropic.fork q12 3 (fun h => q7) fun h =>
                                            q8))) (Tropic.fork q12 6 (Tropic.fork q12 5 (fun h => hnatCast J) fun h => q20) (Tropic.fork q12 7 (fun h => q23) (Tropic.fork q12 8 (fun h => q40) fun h => q30)))) (Tropic.fork q12 14
       (Tropic.fork q12 11 (Tropic.fork q12 10 (fun h => q41) fun h => hnatCast J * q41) (Tropic.fork q12 12 (fun h => q2) (Tropic.fork q12 13 (fun h => q42) fun h => q43))) (Tropic.fork q12 17 (Tropic.fork q12 15 (fun h => q44)
       (Tropic.fork q12 16 (fun h => q28) fun h => q45)) (Tropic.fork q12 18 (fun h => q46) (Tropic.fork q12 19 (fun h => q47) fun h => q48)))) }) 1 q19 57 rfl rfl
     have q50 := Tropic.spot_intro q12 ({ base := 57, env := Tropic.fork q12 9 (Tropic.fork q12 4 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q16) fun h => q19) (Tropic.fork q12 2 (fun h => q9) (Tropic.fork q12 3 (fun h => q7) fun h =>
                                            q8))) (Tropic.fork q12 6 (Tropic.fork q12 5 (fun h => hnatCast J) fun h => q20) (Tropic.fork q12 7 (fun h => q23) (Tropic.fork q12 8 (fun h => q40) fun h => q30)))) (Tropic.fork q12 14
       (Tropic.fork q12 11 (Tropic.fork q12 10 (fun h => q41) fun h => hnatCast J * q41) (Tropic.fork q12 12 (fun h => q2) (Tropic.fork q12 13 (fun h => q42) fun h => q43))) (Tropic.fork q12 17 (Tropic.fork q12 15 (fun h => q44)
       (Tropic.fork q12 16 (fun h => q28) fun h => q45)) (Tropic.fork q12 18 (fun h => q46) (Tropic.fork q12 19 (fun h => q47) fun h => q48)))) }) 0 q16 57 rfl rfl
     let q51 := Tropic.Mag.join q12 q32 q15
     have q52 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q12 q51)
     have q53 := Tropic.Mag.weak _ _ _ _ _ _ q49 _ _ q50 (And.right (QS_cmp 503000000)) q39 q52
     have q54 := @Iff.mp _ (¬Tropic.Cmp q12 q32 q19 q16) (@Iff.refl _) (@And.right _ _ (@Q_large _))
     have q55 := Tropic.checked q12 ({ base := 57, env := Tropic.fork q12 9 (Tropic.fork q12 4 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q16) fun h => q19) (Tropic.fork q12 2 (fun h => q9) (Tropic.fork q12 3 (fun h => q7) fun h =>
                                         q8))) (Tropic.fork q12 6 (Tropic.fork q12 5 (fun h => hnatCast J) fun h => q20) (Tropic.fork q12 7 (fun h => q23) (Tropic.fork q12 8 (fun h => q40) fun h => q30)))) (Tropic.fork q12 14
       (Tropic.fork q12 11 (Tropic.fork q12 10 (fun h => q41) fun h => hnatCast J * q41) (Tropic.fork q12 12 (fun h => q2) (Tropic.fork q12 13 (fun h => q42) fun h => q43))) (Tropic.fork q12 17 (Tropic.fork q12 15 (fun h => q44)
       (Tropic.fork q12 16 (fun h => q28) fun h => q45)) (Tropic.fork q12 18 (fun h => q46) (Tropic.fork q12 19 (fun h => q47) fun h => q48)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 1)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 57 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 1))))) 57 rfl rfl
     have q56 := Tropic.Mag.forceOut _ _ _ _ _ _ q50 _ _ q49 q54 q36 _ q53 q55
     have q57 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q12 _ q51 _ (@Tropic.Mag.negUnit q12 _ _ (@Tropic.Mag.ofOne q12 _ _ q50))) 2
     have q61 := Tropic.spot_intro q12 ({ base := 57, env := Tropic.fork q12 9 (Tropic.fork q12 4 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q16) fun h => q19) (Tropic.fork q12 2 (fun h => q9) (Tropic.fork q12 3 (fun h => q7) fun h =>
                                            q8))) (Tropic.fork q12 6 (Tropic.fork q12 5 (fun h => hnatCast J) fun h => q20) (Tropic.fork q12 7 (fun h => q23) (Tropic.fork q12 8 (fun h => q40) fun h => q30)))) (Tropic.fork q12 14
       (Tropic.fork q12 11 (Tropic.fork q12 10 (fun h => q41) fun h => hnatCast J * q41) (Tropic.fork q12 12 (fun h => q2) (Tropic.fork q12 13 (fun h => q42) fun h => q43))) (Tropic.fork q12 17 (Tropic.fork q12 15 (fun h => q44)
       (Tropic.fork q12 16 (fun h => q28) fun h => q45)) (Tropic.fork q12 18 (fun h => q46) (Tropic.fork q12 19 (fun h => q47) fun h => q48)))) }) 3 q7 57 rfl rfl
     have q62 := Tropic.spot_intro q12 ({ base := 57, env := Tropic.fork q12 9 (Tropic.fork q12 4 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q16) fun h => q19) (Tropic.fork q12 2 (fun h => q9) (Tropic.fork q12 3 (fun h => q7) fun h =>
                                            q8))) (Tropic.fork q12 6 (Tropic.fork q12 5 (fun h => hnatCast J) fun h => q20) (Tropic.fork q12 7 (fun h => q23) (Tropic.fork q12 8 (fun h => q40) fun h => q30)))) (Tropic.fork q12 14
       (Tropic.fork q12 11 (Tropic.fork q12 10 (fun h => q41) fun h => hnatCast J * q41) (Tropic.fork q12 12 (fun h => q2) (Tropic.fork q12 13 (fun h => q42) fun h => q43))) (Tropic.fork q12 17 (Tropic.fork q12 15 (fun h => q44)
       (Tropic.fork q12 16 (fun h => q28) fun h => q45)) (Tropic.fork q12 18 (fun h => q46) (Tropic.fork q12 19 (fun h => q47) fun h => q48)))) }) 4 q8 57 rfl rfl
     have q65 := Tropic.spot_intro q12 ({ base := 57, env := Tropic.fork q12 9 (Tropic.fork q12 4 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q16) fun h => q19) (Tropic.fork q12 2 (fun h => q9) (Tropic.fork q12 3 (fun h => q7) fun h =>
                                            q8))) (Tropic.fork q12 6 (Tropic.fork q12 5 (fun h => hnatCast J) fun h => q20) (Tropic.fork q12 7 (fun h => q23) (Tropic.fork q12 8 (fun h => q40) fun h => q30)))) (Tropic.fork q12 14
       (Tropic.fork q12 11 (Tropic.fork q12 10 (fun h => q41) fun h => hnatCast J * q41) (Tropic.fork q12 12 (fun h => q2) (Tropic.fork q12 13 (fun h => q42) fun h => q43))) (Tropic.fork q12 17 (Tropic.fork q12 15 (fun h => q44)
       (Tropic.fork q12 16 (fun h => q28) fun h => q45)) (Tropic.fork q12 18 (fun h => q46) (Tropic.fork q12 19 (fun h => q47) fun h => q48)))) }) 6 q20 57 rfl rfl
     have q66 := Tropic.spot_intro q12 ({ base := 57, env := Tropic.fork q12 9 (Tropic.fork q12 4 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q16) fun h => q19) (Tropic.fork q12 2 (fun h => q9) (Tropic.fork q12 3 (fun h => q7) fun h =>
                                            q8))) (Tropic.fork q12 6 (Tropic.fork q12 5 (fun h => hnatCast J) fun h => q20) (Tropic.fork q12 7 (fun h => q23) (Tropic.fork q12 8 (fun h => q40) fun h => q30)))) (Tropic.fork q12 14
       (Tropic.fork q12 11 (Tropic.fork q12 10 (fun h => q41) fun h => hnatCast J * q41) (Tropic.fork q12 12 (fun h => q2) (Tropic.fork q12 13 (fun h => q42) fun h => q43))) (Tropic.fork q12 17 (Tropic.fork q12 15 (fun h => q44)
       (Tropic.fork q12 16 (fun h => q28) fun h => q45)) (Tropic.fork q12 18 (fun h => q46) (Tropic.fork q12 19 (fun h => q47) fun h => q48)))) }) 7 q23 57 rfl rfl
     have q67 := Tropic.Mag.ofInv _ _ _ _ q65 _ _ q66 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q23) (Tropic.Step.cmp_z _ _ _ _ q21)
     have q68 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q51 _ q67) 2
     have q72 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q4 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12))) (⟨0, 1, 0⟩)
       (⟨1, 0, 0⟩) rfl
     have q73 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q3 (nat_lit 1)
       (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12))))
     have q74 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q72 q73
     have q75 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q12 q3 q4) (Tropic.X.NF.atom q12 q3) (Tropic.X.NF.atom q12 q4) q74
     have q76 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q4 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12))) (⟨1, 0, 0⟩)
       (⟨0, 1, 0⟩) rfl
     have q77 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q3 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12))) (⟨0, 1, 0⟩)
       (⟨1, 0, 0⟩) rfl
     let q78 := @Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q6 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12))
     have q79 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) q78)
     have q80 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q77 q79
     have q81 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) q78)
     have q82 := @Cash.Proof.both _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ _ q76 q80 q81
     have q83 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q12 q6 q5) (Tropic.X.NF.atom q12 q6) q75 q82
     have q84 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q78
     have q85 := @Cash.Proof.preL _ (Tropic.X.NF.setup q12) q2 _ _ _ 1 q84
     have q86 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q85 rfl
     have q87 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q3 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12)))
     have q88 := @Cash.Proof.preL _ (Tropic.X.NF.setup q12) q2 _ _ _ 1 q87
     have q89 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q88 (@Eq.refl Bool true)
     have q90 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q2 (nat_lit 1) q78))
       (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q2 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q3
       (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12)))))
     have q91 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ q86 q89 q90
     have q92 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q4 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12)))
     have q93 := @Cash.Proof.preL _ (Tropic.X.NF.setup q12) q2 _ _ _ 1 q92
     have q94 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q93 (@Eq.refl Bool true)
     have q95 := @Cash.Proof.ajs (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q2 (nat_lit 1)
       (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q4 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12))))) (@Cash.Proof.node (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.leaf
       (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q2 (nat_lit 1) q78)) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨0, 1, 0⟩)
       (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q2 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q3 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12))))))
     have q96 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ q94 q91 q95
     have q97 := Tropic.X.NF.mul _ q2 _ q43 _ _ _ rfl (Tropic.X.NF.atom q12 q2) q83 q96
     have q109 := fun (q107 : Tropic.Good q12 false false q23) => Tropic.Step.cmp_z _ _ _ _ q21 (@Iff.mp _ _ (@Tropic.Step.inv_good q12 q20 q23 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q23) _ _) q107)
     have q110 := Tropic.Step.prod_sign _ _ _ _ (@Eq.refl (NSA.Obj.El (fixed ℝ)) q44) false _ (Tropic.Op.maxX q12 q5 (Tropic.Op.neg q12 q5)) (Classical.byContradiction q26)
     let q111 := @Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q23 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12))
     have q112 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q111
     have q113 := @Cash.Proof.preL _ (Tropic.X.NF.setup q12) q3 _ _ _ 1 q112
     have q114 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q113 (@Eq.refl Bool true)
     have q115 := Tropic.X.NF.mul _ q3 _ q40 _ _ _ (Tropic.Op.divRow q12 q3 q20) (Tropic.X.NF.atom q12 q3) (Tropic.X.NF.atom q12 q23) q114
     have q120 := Tropic.spot_intro q12 ({ base := 57, env := Tropic.fork q12 9 (Tropic.fork q12 4 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q16) fun h => q19) (Tropic.fork q12 2 (fun h => q9) (Tropic.fork q12 3 (fun h => q7) fun h =>
                                             q8))) (Tropic.fork q12 6 (Tropic.fork q12 5 (fun h => hnatCast J) fun h => q20) (Tropic.fork q12 7 (fun h => q23) (Tropic.fork q12 8 (fun h => q40) fun h => q30)))) (Tropic.fork q12 14
       (Tropic.fork q12 11 (Tropic.fork q12 10 (fun h => q41) fun h => hnatCast J * q41) (Tropic.fork q12 12 (fun h => q2) (Tropic.fork q12 13 (fun h => q42) fun h => q43))) (Tropic.fork q12 17 (Tropic.fork q12 15 (fun h => q44)
       (Tropic.fork q12 16 (fun h => q28) fun h => q45)) (Tropic.fork q12 18 (fun h => q46) (Tropic.fork q12 19 (fun h => q47) fun h => q48)))) }) 9 q30 57 rfl rfl
     have q121 := Tropic.spot_intro q12 ({ base := 57, env := Tropic.fork q12 9 (Tropic.fork q12 4 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q16) fun h => q19) (Tropic.fork q12 2 (fun h => q9) (Tropic.fork q12 3 (fun h => q7) fun h =>
                                             q8))) (Tropic.fork q12 6 (Tropic.fork q12 5 (fun h => hnatCast J) fun h => q20) (Tropic.fork q12 7 (fun h => q23) (Tropic.fork q12 8 (fun h => q40) fun h => q30)))) (Tropic.fork q12 14
       (Tropic.fork q12 11 (Tropic.fork q12 10 (fun h => q41) fun h => hnatCast J * q41) (Tropic.fork q12 12 (fun h => q2) (Tropic.fork q12 13 (fun h => q42) fun h => q43))) (Tropic.fork q12 17 (Tropic.fork q12 15 (fun h => q44)
       (Tropic.fork q12 16 (fun h => q28) fun h => q45)) (Tropic.fork q12 18 (fun h => q46) (Tropic.fork q12 19 (fun h => q47) fun h => q48)))) }) 10 q41 57 rfl rfl
     have q133 := Tropic.spot_intro q12 ({ base := 57, env := Tropic.fork q12 9 (Tropic.fork q12 4 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q16) fun h => q19) (Tropic.fork q12 2 (fun h => q9) (Tropic.fork q12 3 (fun h => q7) fun h =>
                                             q8))) (Tropic.fork q12 6 (Tropic.fork q12 5 (fun h => hnatCast J) fun h => q20) (Tropic.fork q12 7 (fun h => q23) (Tropic.fork q12 8 (fun h => q40) fun h => q30)))) (Tropic.fork q12 14
       (Tropic.fork q12 11 (Tropic.fork q12 10 (fun h => q41) fun h => hnatCast J * q41) (Tropic.fork q12 12 (fun h => q2) (Tropic.fork q12 13 (fun h => q42) fun h => q43))) (Tropic.fork q12 17 (Tropic.fork q12 15 (fun h => q44)
       (Tropic.fork q12 16 (fun h => q28) fun h => q45)) (Tropic.fork q12 18 (fun h => q46) (Tropic.fork q12 19 (fun h => q47) fun h => q48)))) }) 12 q2 57 rfl rfl
     have q134 := Tropic.spot_intro q12 ({ base := 57, env := Tropic.fork q12 9 (Tropic.fork q12 4 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q16) fun h => q19) (Tropic.fork q12 2 (fun h => q9) (Tropic.fork q12 3 (fun h => q7) fun h =>
                                             q8))) (Tropic.fork q12 6 (Tropic.fork q12 5 (fun h => hnatCast J) fun h => q20) (Tropic.fork q12 7 (fun h => q23) (Tropic.fork q12 8 (fun h => q40) fun h => q30)))) (Tropic.fork q12 14
       (Tropic.fork q12 11 (Tropic.fork q12 10 (fun h => q41) fun h => hnatCast J * q41) (Tropic.fork q12 12 (fun h => q2) (Tropic.fork q12 13 (fun h => q42) fun h => q43))) (Tropic.fork q12 17 (Tropic.fork q12 15 (fun h => q44)
       (Tropic.fork q12 16 (fun h => q28) fun h => q45)) (Tropic.fork q12 18 (fun h => q46) (Tropic.fork q12 19 (fun h => q47) fun h => q48)))) }) 13 q42 57 rfl rfl
     have q135 := Tropic.spot_intro q12 ({ base := 57, env := Tropic.fork q12 9 (Tropic.fork q12 4 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q16) fun h => q19) (Tropic.fork q12 2 (fun h => q9) (Tropic.fork q12 3 (fun h => q7) fun h =>
                                             q8))) (Tropic.fork q12 6 (Tropic.fork q12 5 (fun h => hnatCast J) fun h => q20) (Tropic.fork q12 7 (fun h => q23) (Tropic.fork q12 8 (fun h => q40) fun h => q30)))) (Tropic.fork q12 14
       (Tropic.fork q12 11 (Tropic.fork q12 10 (fun h => q41) fun h => hnatCast J * q41) (Tropic.fork q12 12 (fun h => q2) (Tropic.fork q12 13 (fun h => q42) fun h => q43))) (Tropic.fork q12 17 (Tropic.fork q12 15 (fun h => q44)
       (Tropic.fork q12 16 (fun h => q28) fun h => q45)) (Tropic.fork q12 18 (fun h => q46) (Tropic.fork q12 19 (fun h => q47) fun h => q48)))) }) 14 q43 57 rfl rfl
     let q147 := @Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q3 (nat_lit 1) q111)
     have q148 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q3 (nat_lit 1) q111)
     have q149 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q148 (@Eq.refl Bool true)
     have q151 := @Cash.Proof.preL _ (Tropic.X.NF.setup q12) q4 _ _ _ 1 q112
     have q152 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q151 rfl
     have q153 := Tropic.X.NF.mul _ q4 _ q45 _ _ _ (Tropic.Op.divRow q12 q4 q20) (Tropic.X.NF.atom q12 q4) (Tropic.X.NF.atom q12 q23) q152
     have q155 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q4 (nat_lit 1) q111)
     have q156 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q155 (@Eq.refl Bool true)
     have q157 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.z (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12))
     have q158 := @Cash.Proof.both _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ _ q76 q77 q157
     have q159 := Tropic.X.NF.sub _ q24 _ _ (@Cash.Proof.z (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12)) _ _ (Tropic.Op.negRow q12 q5) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q24) q75 q158
     have q160 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q3 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12))) (⟨1, 0, 0⟩)
       (⟨0, 1, 0⟩) rfl
     have q161 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q160 q79
     have q162 := @Cash.Proof.both _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ _ q72 q161 q81
     have q163 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q12 q6 (Tropic.Op.neg q12 q5)) (Tropic.X.NF.atom q12 q6) q159 q162
     have q164 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q151 rfl
     have q165 := @Cash.Proof.preL _ (Tropic.X.NF.setup q12) q6 _ _ _ 1 q112
     have q166 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q165 rfl
     have q167 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q6
       (nat_lit 1) q111)) q147
     have q168 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ q166 q114 q167
     have q169 := @Cash.Proof.ajs (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q4
       (nat_lit 1) q111)) (@Cash.Proof.node (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q6
       (nat_lit 1) q111)) q147)
     have q170 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ q164 q168 q169
     have q171 := Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q163 (Tropic.X.NF.atom q12 q23) q170
     have q175 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q6 (nat_lit 1) q111) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q176 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q3 (nat_lit 1) q111) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q177 := @Cash.Proof.both _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ _ q175 q176 q157
     have q178 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q4 (nat_lit 1) q111) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q179 := @Cash.Proof.both _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ _ q177 q178 q157
     have q180 := @Cash.Proof.aLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q4 (nat_lit 1) q111) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q181 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.node (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨0, 1, 0⟩) (@Cash.Proof.pre
       (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q6 (nat_lit 1) q111)) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q3 (nat_lit 1) q111)))
       (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q4 (nat_lit 1) q111))
     have q182 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q180 q181
     have q184 := @Cash.Proof.aLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q3 (nat_lit 1) q111) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q185 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q6
       (nat_lit 1) q111)) q147
     have q186 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q184 q185
     have q187 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.node (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨0, 1, 0⟩) (@Cash.Proof.pre
       (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q6 (nat_lit 1) q111)) q147) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q4
       (nat_lit 1) q111))
     have q188 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q186 q187
     have q189 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q113 rfl
     have q190 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q6
       (nat_lit 1) q111)) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q3 (nat_lit 1) q111))
     have q191 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ q166 q189 q190
     have q192 := @Cash.Proof.ajs (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q4
       (nat_lit 1) q111)) (@Cash.Proof.node (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q6
       (nat_lit 1) q111)) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q3 (nat_lit 1) q111)))
     have q193 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ q152 q191 q192
     have q194 := Tropic.X.NF.mul _ _ _ _ _ _ _ (@Eq.refl (NSA.Obj.El (fixed ℝ)) q44) q83 (Tropic.X.NF.atom q12 q23) q193
     have q195 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q6 (nat_lit 1) q111) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q196 := @Cash.Proof.both _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ _ q195 q176 q157
     have q197 := @Cash.Proof.both _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ _ q196 q178 q157
     have q212 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q2 (nat_lit 1) q78)
     have q213 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q212 (@Eq.refl Bool true)
     have q214 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q2 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q3 (nat_lit 1)
       (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12))))
     have q215 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) q214 (@Eq.refl Bool true)
     have q216 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨0, 1, 1⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q2
       (nat_lit 1) q78)) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨1, 0, 1⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q2 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
       (Tropic.X.NF.setup q12) q3 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12)))))
     have q217 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ q213 q215 q216
     have q218 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q2 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q4 (nat_lit 1)
       (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12))))
     have q219 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q218 (@Eq.refl Bool true)
     have q220 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.node (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨0, 1, 1⟩) (@Cash.Proof.pre
       (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q2 (nat_lit 1) q78)) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨1, 0, 1⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q2 (nat_lit 1)
       (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q3 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12)))))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨0, 1, 1⟩)
       (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q2 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q4 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12)))))
     have q221 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ q217 q219 q220
     have q223 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q93 rfl
     have q224 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q88 rfl
     have q225 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q2
       (nat_lit 1) q78)) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q2 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
       (Tropic.X.NF.setup q12) q3 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12)))))
     have q226 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ q86 q224 q225
     have q227 := @Cash.Proof.ajs (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q2 (nat_lit 1)
       (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q4 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12))))) (@Cash.Proof.node (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.leaf
       (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q2 (nat_lit 1) q78)) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩)
       (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q2 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q3 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12))))))
     have q228 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ q223 q226 q227
     have q229 := Tropic.X.NF.mul _ q2 _ q47 _ _ _ (@Eq.refl (NSA.Obj.El (fixed ℝ)) q47) (Tropic.X.NF.atom q12 q2) q163 q228
     have q230 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q214 rfl
     have q231 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨0, 1, 1⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q2
       (nat_lit 1) q78)) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨0, 1, 1⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q2 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
       (Tropic.X.NF.setup q12) q3 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12)))))
     have q232 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ q213 q230 q231
     have q233 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) q218 rfl
     have q234 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.node (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨0, 1, 1⟩) (@Cash.Proof.pre
       (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q2 (nat_lit 1) q78)) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨0, 1, 1⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q2 (nat_lit 1)
       (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q3 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12)))))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨1, 0, 1⟩)
       (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q2 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q4 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12)))))
     have q235 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ q232 q233 q234
     have q237 := @Cash.Proof.aLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q2 (nat_lit 1) q78) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) rfl
     have q238 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q2 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q3 (nat_lit 1)
       (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12)))) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q239 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q2
       (nat_lit 1) q78))
     have q240 := @Cash.Proof.both _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ _ q237 q238 q239
     have q241 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q2 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q4 (nat_lit 1)
       (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12)))) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q242 := @Cash.Proof.both _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ _ q240 q241 q239
     have q243 := Tropic.X.NF.mul q12 q2 q6 q7 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q2 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El
       (fixed ℝ)) (Tropic.X.NF.setup q12)))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) q78) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El
       (fixed ℝ)) (Tropic.X.NF.setup q12) q2 (nat_lit 1) q78)) rfl (Tropic.X.NF.atom q12 q2) (Tropic.X.NF.atom q12 q6) q86
     have q244 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q2 (nat_lit 1) q78) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q251 := Tropic.Step.prod_sign _ _ _ _ (@Eq.refl (NSA.Obj.El (fixed ℝ)) q48) false _ (Tropic.Op.maxY q12 q5 (Tropic.Op.neg q12 q5)) (Classical.byContradiction q26)
     have q264 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q148 rfl
     have q272 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q3 (nat_lit 1) q111) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q273 := @Cash.Proof.both _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ _ q175 q272 q157
     have q274 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q4 (nat_lit 1) q111) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q275 := @Cash.Proof.both _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ _ q273 q274 q157
     have q277 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q155 rfl
     have q278 := @Cash.Proof.aLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q4 (nat_lit 1) q111) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q279 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.node (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨0, 1, 0⟩) (@Cash.Proof.pre
       (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q6 (nat_lit 1) q111)) q147) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q4
       (nat_lit 1) q111))
     have q280 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q278 q279
     have q282 := @Cash.Proof.aLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q3 (nat_lit 1) q111) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q283 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q6
       (nat_lit 1) q111)) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q3 (nat_lit 1) q111))
     have q284 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q282 q283
     have q285 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.node (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨0, 1, 0⟩) (@Cash.Proof.pre
       (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q6 (nat_lit 1) q111)) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q3 (nat_lit 1) q111)))
       (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q4 (nat_lit 1) q111))
     have q286 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q284 q285
     have q287 := @Cash.Proof.both _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ _ q195 q272 q157
     have q288 := @Cash.Proof.both _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ _ q287 q274 q157
     let q303 := @Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q30 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12))
     have q305 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q303 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q306 := q30 / δ
     have q307 := @Cash.Proof.epsR (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q303
     have q308 := @Cash.Proof.preR _ (Tropic.X.NF.setup q12) q23 _ _ _ 1 q307
     have q309 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q308 rfl
     have q310 := Tropic.X.NF.mul _ q30 _ q306 _ _ _ (Tropic.Op.divRow q12 q30 q20) (Tropic.X.NF.atom q12 q30) (Tropic.X.NF.atom q12 q23) q309
     have q311 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q23 (nat_lit 1) q303) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q312 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q2 (nat_lit 1)
       (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12))))
     have q313 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q311 q312
     have q314 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q12 q2 q306) (Tropic.X.NF.atom q12 q2) q310 q313
     have q315 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q23 (nat_lit 1) q303)
     have q316 := @Cash.Proof.preL _ (Tropic.X.NF.setup q12) q20 _ _ _ 1 q315
     have q317 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q316 (@Eq.refl Bool true)
     have q318 := @Cash.Proof.epsR (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q20 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12)))
     have q319 := @Cash.Proof.preR _ (Tropic.X.NF.setup q12) q2 _ _ _ 1 q318
     have q320 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q319 rfl
     have q321 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q20 (nat_lit 1)
       (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q23 (nat_lit 1) q303))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q2
       (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q20 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12)))))
     have q322 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ q317 q320 q321
     have q323 := Tropic.X.NF.mul _ q20 _ (Tropic.Op.mul q12 q20 (Tropic.Op.sub q12 q2 q306)) _ _ _ rfl (Tropic.X.NF.atom q12 q20) q314 q322
     have q324 := Tropic.Step.of_zero _ _ true (@Tropic.Step.prod_right q12 q20 _ _ rfl (@Iff.mp _ _ (@Tropic.Op.eqSub q12 q2 q306) (@jump_gain f)))
     have q325 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q20 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q23
       (nat_lit 1) q303)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q326 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q2 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q20
       (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12)))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q327 := @Cash.Proof.both _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ _ q325 q326 q157
     have q328 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q28 _ _ _ q323 q324) q327
     have q329 := Tropic.Op.subRow q12 (Tropic.Op.mul q12 q20 q23) q16
     have q330 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Op.mul q12 q20 q23)
     have q331 := @Cash.Proof.preL _ (Tropic.X.NF.setup q12) q20 _ _ _ 1 q112
     have q332 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q331 rfl
     have q333 := Tropic.X.NF.mul _ q20 _ (Tropic.Op.mul q12 q20 q23) _ _ _ q330 (Tropic.X.NF.atom q12 q20) (Tropic.X.NF.atom q12 q23) q332
     have q334 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q335 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q20
       (nat_lit 1) q111))
     have q336 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q334 q335
     have q337 := Tropic.X.NF.sub _ _ _ _ _ _ _ q329 q333 (Tropic.X.NF.one q12) q336
     have q338 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q303
     have q339 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q338 rfl
     have q340 := @Cash.Proof.preL _ (Tropic.X.NF.setup q12) q23 _ _ _ 1 q338
     have q341 := @Cash.Proof.preL _ (Tropic.X.NF.setup q12) q20 _ _ _ 1 q340
     have q342 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q341 (@Eq.refl Bool true)
     have q343 := @Cash.Proof.ajs (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨0, 1, 0⟩) q303) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩)
       (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q20 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q23 (nat_lit 1) q303)))
     have q344 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ q339 q342 q343
     have q345 := Tropic.Step.of_zero _ (@Tropic.Op.mul q12 (Tropic.Op.sub q12 (Tropic.Op.mul q12 q20 q23) q16) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) q303)) true (@Tropic.X.clearEq q12 q20 q23 _
       (@Eq.refl (NSA.Obj.El (fixed ℝ)) q23) (Tropic.Step.cmp_z _ _ _ _ q21))
     have q346 := Tropic.X.D.good _ _ q28 _ _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q337 rfl q344) q345
     have q347 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q303 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q348 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q20 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q23
       (nat_lit 1) q303)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q349 := @Cash.Proof.both _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ _ q348 q347 q157
     have q350 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q2 (nat_lit 1)
       (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q20 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12)))))
     have q351 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q348 q350
     have q352 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q2 (nat_lit 1)
       (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q20 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12))))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) q303)
     have q353 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q351 q352
     have q354 := Tropic.X.D.plus _ _ _ _ _ _ q328 (Tropic.X.D.negate _ _ _ _ _ q346 q349) q353
     have q355 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q2 (nat_lit 1)
       (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q20 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12)))))
     have q356 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q347 q355
     have q358 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q20 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12)))
     have q359 := @Cash.Proof.preL _ (Tropic.X.NF.setup q12) q2 _ _ _ 1 q358
     have q360 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q359 rfl
     have q361 := Tropic.X.NF.mul q12 q2 q20 q28 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q2 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El
       (fixed ℝ)) (Tropic.X.NF.setup q12)))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q20 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El
       (fixed ℝ)) (Tropic.X.NF.setup q12)))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q2 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
       (Tropic.X.NF.setup q12) q20 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12))))) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q28) (Tropic.X.NF.atom q12 q2) (Tropic.X.NF.atom q12 q20) q360
     have q362 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q2 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q20
       (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12)))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q365 := fun (q1 : ¬Scale.Mod accuracy q9) => have q17 := (fun (q10 : Tropic.Good q12 false false q2) => have q13 := (Tropic.Step.prod_left q12 q7 q7 q8 (Tropic.Op.powTwo q12 q7) (Tropic.Step.prod_left q12 q2 q6 q7 rfl q10) :);
       have q14 := (Tropic.Step.prod_right q12 (hnatCast J) q8 q9 rfl q13 :); (Tropic.Step.cmp_z q12 q15 q9 q16 q1 q14 :) :); have q60 := (fun (q58 : Tropic.Good q12 false false q8) => have q59 := (Tropic.Step.prod_right q12
       (hnatCast J) q8 q9 rfl q58 :); (Tropic.Step.cmp_z q12 q15 q9 q16 q1 q59 :) :); have q63 := (Tropic.Mag.ofMul _ _ _ _ q61 _ _ q61 _ _ q62 (Tropic.Op.powTwo q12 q7) q60 :); have q64 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.ofUnit _ _ q51 _ q63) _ (@Tropic.Mag.ofUnit q12 _ q51 _ (@Tropic.Mag.ofMul q12 _ _ _ (@Tropic.spot_intro q12 _ 5 _ 57 rfl rfl) q8 _ q62 q9 _ (@Tropic.spot_intro q12 _ 2 q9 57 rfl rfl) rfl
       (@Tropic.Step.cmp_z q12 q15 q9 q16 q1))) :); have q104 := (fun (q101 : Tropic.Good q12 false false q7) => have q102 := (Tropic.Step.prod_left q12 q7 q7 q8 (Tropic.Op.powTwo q12 q7) q101 :); have q103 := (Tropic.Step.prod_right q12
       (hnatCast J) q8 q9 rfl q102 :); (Tropic.Step.cmp_z q12 q15 q9 q16 q1 q103 :) :); have q118 := (Tropic.Step.prod_nz q12 q2 q20 q28 rfl q17 (Tropic.Step.cmp_z _ _ _ _ q21) :); have q126 := (fun (q124 : Tropic.Good q12 false false
       (hnatCast J)) => have q125 := (Tropic.Step.prod_left q12 (hnatCast J) q8 q9 rfl q124 :); (Tropic.Step.cmp_z q12 q15 q9 q16 q1 q125 :) :); have q140 := (Tropic.Mag.ofUnit _ _ q51 _ (@Tropic.Mag.negUnit q12 _ _
       (@Tropic.Mag.ofMul q12 _ q2 _ q133 q20 _ q65 q28 _ (@Tropic.spot_intro q12 _ 16 q28 57 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q28) rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q28) q118)) :); have q302 := (fun
       (q31 : Tropic.Cmp q12 q32 q28 q30) => have q119 := (Tropic.Step.prod_nz q12 q30 q30 q41 (Tropic.Op.powTwo q12 q30) (Tropic.Step.cmp_link _ _ _ _ q31 q118) (Tropic.Step.cmp_link _ _ _ _ q31 q118) :);
       have q122 := (Tropic.Mag.ofMul _ _ _ _ q120 _ _ q120 _ _ q121 (Tropic.Op.powTwo q12 q30) q119 :); have q123 := (Tropic.Mag.ofUnit _ _ q51 _ (Tropic.Mag.negUnit _ _ _ q122) :); have q127 := (Tropic.Step.prod_nz q12 (hnatCast J) q41
       (hnatCast J * q41) rfl q126 q119 :); have q128 := (Tropic.Mag.ofMul _ _ _ _ (@Tropic.spot_intro q12 _ 5 _ 57 rfl rfl) _ _ q121 _ _ (@Tropic.spot_intro q12 _ 11 _ 57 rfl rfl) rfl q127 :); have q129 := (Tropic.Mag.ofUnit _ _ q51 _
       (Tropic.Mag.negUnit _ _ _ q128) :); have q132 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q12 _ 11 _ 57 rfl rfl) _ _ q50 (@And.left _ _ (@And.right _ _ (@launch_gain f))) q127 q52 :); have q141 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.times _ _ _ _ q140 2) _ (@Tropic.Mag.times q12 _ q51 _ (@Tropic.Mag.weak q12 _ q51 q32 q28 _ (@Tropic.spot_intro q12 _ 16 q28 57 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q28) rfl) q30 _ q120 q31 q118
       (@Tropic.Mag.leftMark q12 q51 q32 q15 (Tropic.Mag.rootMark q12 q51))) 2) :); have q211 := (fun (q98 : Tropic.Cmp q12 q32 q7 q43) => have q106 := (fun (q100 : Tropic.Good q12 false false q42) => Tropic.Step.cmp_link _ _ _ _ q98 q104
       (Tropic.Step.prod_right _ q2 _ q43 rfl q100) :); have q136 := (Tropic.Mag.ofMul _ _ _ _ q133 _ _ q134 _ _ q135 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q43) (Tropic.Step.cmp_link _ _ _ _ q98 q104) :); have q137 := (Tropic.Mag.times _ _ _ _
       (Tropic.Mag.ofUnit _ _ q51 _ q136) 2 :); have q138 := (Tropic.Mag.ofUnit _ _ q51 _ (@Tropic.Mag.negUnit q12 _ _ (@Tropic.Mag.ofMul q12 _ q42 _ q134 q23 _ q66 q44 _ (@Tropic.spot_intro q12 _ 15 q44 57 (@Eq.refl (NSA.Obj.El
       (fixed ℝ)) q44) rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q44) (@Tropic.Step.prod_nz q12 q42 q23 q44 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q44) q106 q109))) :); have q139 := (Tropic.Mag.plus _ _ _ _ q137 _
       (Tropic.Mag.times _ _ _ _ q138 2) :); have q146 := (fun (q116 : Tropic.Promo q12 false q44 q40) => have q117 := (Tropic.Mag.times _ _ _ _ (@Tropic.Mag.weak q12 _ q51 q15 q40 _ (@Tropic.spot_intro q12 _ 8 q40 57 rfl rfl) q16 _ q50 V
       (@Tropic.Step.cmp_link q12 q32 q44 q40 (@Tropic.Step.promo_cmp q12 q44 q40 _ q116) (@Tropic.Step.prod_nz q12 q42 q23 q44 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q44) q106 q109)) q52) 2 :); have q130 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.plus _ _ _ _ q68 _ q117) _ (Tropic.Mag.plus _ _ _ _ q123 _ q129) :); have q131 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q57 _ q64) _ q130 :); have q142 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.times q12 _ q51 _ (@Tropic.Mag.weak q12 _ q51 q32 q7 _ q61 q43 _ q135 q98 q104 (@Tropic.Mag.leftMark q12 q51 q32 q15 (Tropic.Mag.rootMark q12 q51))) 2) _ (@Tropic.Mag.times q12 _ q51 _
       (@Tropic.Mag.weak q12 _ q51 q32 q44 _ (@Tropic.spot_intro q12 _ 15 q44 57 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q44) rfl) q40 _ (@Tropic.spot_intro q12 _ 8 q40 57 rfl rfl) (@Tropic.Step.promo_cmp q12 q44 q40 _ q116)
       (@Tropic.Step.prod_nz q12 q42 q23 q44 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q44) q106 q109) (@Tropic.Mag.leftMark q12 q51 q32 q15 (Tropic.Mag.rootMark q12 q51))) 2) :); have q143 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.plus _ _ _ _ q132 _ q139) _ (Tropic.Mag.plus _ _ _ _ q141 _ q142) :); have q144 := (Tropic.Mag.forceOut _ _ _ _ _ _ q50 _ _ (@Tropic.spot_intro q12 _ 2 q9 57 rfl rfl) q1 q36 _ (Tropic.Mag.plus _ _ _ _ q131 _ q143)
       (@Tropic.checked q12 _ _ 57 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q56 q144) :) :); have q150 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.lack q12 q44 false q40 q147 q115 q146) q149 :);
       have q172 := (Tropic.Op.maxComp q12 q5 (Tropic.Op.neg q12 q5) q106 :); have q173 := (Tropic.Step.prod_left _ _ _ _ (@Eq.refl (NSA.Obj.El (fixed ℝ)) q48) q172 :); have q174 := (Tropic.X.D.good _ _ q44 _ _ _ q171
       (Tropic.Step.of_zero _ _ true q173) :); have q200 := (fun (q99 : ¬Tropic.Promo q12 true q44 q45) => have q154 := (Tropic.X.D.lack q12 q44 true q45 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩)
       (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q4 (nat_lit 1) q111)) q153 q99 :); have q183 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q154 q156)
       (Tropic.X.D.negate _ _ _ _ _ q174 q179) q182 :); have q198 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q150 q183 q188) q194 q197 :); (Tropic.Step.prod_nz _ _ _ _ rfl q106 q109
       (Tropic.Step.sign_zero _ _ q110 q198) :) :); have q201 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q200) :); have q202 := (Tropic.Step.cmp_link _ q32 _ _ q201 (Tropic.Step.prod_nz _ _ _ _ rfl q106 q109) :);
       have q203 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q12 _ 17 q45 57 rfl rfl) _ _ q50 W q202 q52 :); have q204 := (Tropic.Mag.plus _ _ _ _ q68 _ (Tropic.Mag.times _ _ _ _ q203 2) :);
       have q205 := (Tropic.Mag.plus _ _ _ _ q204 _ (Tropic.Mag.plus _ _ _ _ q123 _ q129) :); have q206 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q57 _ q64) _ q205 :); have q207 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.times q12 _ q51 _ (@Tropic.Mag.weak q12 _ q51 q32 q7 _ q61 q43 _ q135 q98 q104 (@Tropic.Mag.leftMark q12 q51 q32 q15 (Tropic.Mag.rootMark q12 q51))) 2) _ (@Tropic.Mag.times q12 _ q51 _
       (@Tropic.Mag.weak q12 _ q51 q32 q44 _ (@Tropic.spot_intro q12 _ 15 q44 57 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q44) rfl) q45 _ (@Tropic.spot_intro q12 _ 17 q45 57 rfl rfl) q201 (Tropic.Step.prod_nz _ _ _ _ rfl q106 q109)
       (@Tropic.Mag.leftMark q12 q51 q32 q15 (Tropic.Mag.rootMark q12 q51))) 2) :); have q208 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q132 _ q139) _ (Tropic.Mag.plus _ _ _ _ q141 _ q207) :);
       have q209 := (Tropic.Mag.forceOut _ _ _ _ _ _ q50 _ _ (@Tropic.spot_intro q12 _ 2 q9 57 rfl rfl) q1 q36 _ (Tropic.Mag.plus _ _ _ _ q206 _ q208) (@Tropic.checked q12 _ _ 57 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _
       (Tropic.Mag.joinOut _ _ _ _ q56 q209) :) :); have q222 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q97 q211) q221 :); have q248 := (fun (q71 : ¬Tropic.Cmp q12 q32 q7 q47) =>
       have q236 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q229 q71) q235 :); have q245 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q222 q236 q242) q243 q244 :);
       have q246 := (Tropic.Step.prod_left q12 q7 q7 q8 (Tropic.Op.powTwo q12 q7) q245 :); have q247 := (Tropic.Step.prod_right q12 (hnatCast J) q8 q9 rfl q246 :); (Tropic.Step.cmp_z q12 q15 q9 q16 q1 q247 :) :); have q250 := (fun
       (q70 : Tropic.Good q12 false false q46) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q248) q104 (Tropic.Step.prod_right _ q2 _ q47 rfl q70) :); have q256 := (Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q12 _ q51 _
       (@Tropic.Mag.ofMul q12 _ q2 _ q133 q46 _ (@Tropic.spot_intro q12 _ 18 q46 57 rfl rfl) q47 _ (@Tropic.spot_intro q12 _ 19 q47 57 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q47) rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q47)
       (@Tropic.Step.cmp_link q12 q32 q7 q47 (Classical.byContradiction q248) q104))) 2 :); have q257 := (Tropic.Mag.ofUnit _ _ q51 _ (@Tropic.Mag.negUnit q12 _ _ (@Tropic.Mag.ofMul q12 _ q46 _
       (@Tropic.spot_intro q12 _ 18 q46 57 rfl rfl) q23 _ q66 q48 _ (@Tropic.spot_intro q12 _ 20 q48 57 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q48) rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q48) (@Tropic.Step.prod_nz q12 q46 q23 q48 (@Eq.refl
       (NSA.Obj.El (fixed ℝ)) q48) q250 q109))) :); have q258 := (Tropic.Mag.plus _ _ _ _ q256 _ (Tropic.Mag.times _ _ _ _ q257 2) :); have q263 := (fun (q252 : Tropic.Promo q12 true q48 q40) => have q253 := (Tropic.Mag.times _ _ _ _
       (@Tropic.Mag.weak q12 _ q51 q15 q40 _ (@Tropic.spot_intro q12 _ 8 q40 57 rfl rfl) q16 _ q50 V (@Tropic.Step.cmp_link q12 q32 q48 q40 (@Tropic.Step.promo_cmp q12 q48 q40 _ q252) (@Tropic.Step.prod_nz q12 q46 q23 q48 (@Eq.refl
       (NSA.Obj.El (fixed ℝ)) q48) q250 q109)) q52) 2 :); have q254 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q68 _ q253) _ (Tropic.Mag.plus _ _ _ _ q123 _ q129) :); have q255 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.plus _ _ _ _ q57 _ q64) _ q254 :); have q259 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q12 _ q51 _ (@Tropic.Mag.weak q12 _ q51 q32 q7 _ q61 q47 _ (@Tropic.spot_intro q12 _ 19 q47 57 (@Eq.refl (NSA.Obj.El
       (fixed ℝ)) q47) rfl) (Classical.byContradiction q248) q104 (@Tropic.Mag.leftMark q12 q51 q32 q15 (Tropic.Mag.rootMark q12 q51))) 2) _ (@Tropic.Mag.times q12 _ q51 _ (@Tropic.Mag.weak q12 _ q51 q32 q48 _
       (@Tropic.spot_intro q12 _ 20 q48 57 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q48) rfl) q40 _ (@Tropic.spot_intro q12 _ 8 q40 57 rfl rfl) (@Tropic.Step.promo_cmp q12 q48 q40 _ q252) (@Tropic.Step.prod_nz q12 q46 q23 q48 (@Eq.refl (NSA.Obj.El
       (fixed ℝ)) q48) q250 q109) (@Tropic.Mag.leftMark q12 q51 q32 q15 (Tropic.Mag.rootMark q12 q51))) 2) :); have q260 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q132 _ q258) _ (Tropic.Mag.plus _ _ _ _ q141 _ q259) :);
       have q261 := (Tropic.Mag.forceOut _ _ _ _ _ _ q50 _ _ (@Tropic.spot_intro q12 _ 2 q9 57 rfl rfl) q1 q36 _ (Tropic.Mag.plus _ _ _ _ q255 _ q260) (@Tropic.checked q12 _ _ 57 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _
       (Tropic.Mag.joinOut _ _ _ _ q56 q261) :) :); have q265 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.lack q12 q48 true q40 q147 q115 q263) q264 :); have q269 := (fun (q266 : ¬Tropic.Good q12 false false q42) =>
       have q267 := (Tropic.Step.prod_right _ q2 q46 q47 rfl (@Tropic.Op.maxComp q12 q5 _ q266) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q248) q104 q267 :) :); have q270 := (Tropic.Step.prod_left _ _ _ _ (@Eq.refl
       (NSA.Obj.El (fixed ℝ)) q44) (Classical.byContradiction q269) :); have q271 := (Tropic.X.D.good _ _ q48 _ _ _ q194 (Tropic.Step.of_zero _ _ true q270) :); have q291 := (fun (q69 : ¬Tropic.Promo q12 false q48 q45) =>
       have q276 := (Tropic.X.D.lack q12 q48 false q45 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) q4 (nat_lit 1) q111)) q153 q69 :);
       have q281 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q276 q277) (Tropic.X.D.negate _ _ _ _ _ q271 q275) q280 :); have q289 := (Tropic.X.D.doneNeg _ _ _ _ _
       (Tropic.X.D.plus _ _ _ _ _ _ q265 q281 q286) q171 q288 :); (Tropic.Step.prod_nz _ _ _ _ rfl q250 q109 (Tropic.Step.sign_zero _ _ q251 q289) :) :); have q292 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q291) :);
       have q293 := (Tropic.Step.cmp_link _ q32 _ _ q292 (Tropic.Step.prod_nz _ _ _ _ rfl q250 q109) :); have q294 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q12 _ 17 q45 57 rfl rfl) _ _ q50 W q293 q52 :);
       have q295 := (Tropic.Mag.plus _ _ _ _ q68 _ (Tropic.Mag.times _ _ _ _ q294 2) :); have q296 := (Tropic.Mag.plus _ _ _ _ q295 _ (Tropic.Mag.plus _ _ _ _ q123 _ q129) :); have q297 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.plus _ _ _ _ q57 _ q64) _ q296 :); have q298 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q12 _ q51 _ (@Tropic.Mag.weak q12 _ q51 q32 q7 _ q61 q47 _ (@Tropic.spot_intro q12 _ 19 q47 57 (@Eq.refl (NSA.Obj.El
       (fixed ℝ)) q47) rfl) (Classical.byContradiction q248) q104 (@Tropic.Mag.leftMark q12 q51 q32 q15 (Tropic.Mag.rootMark q12 q51))) 2) _ (@Tropic.Mag.times q12 _ q51 _ (@Tropic.Mag.weak q12 _ q51 q32 q48 _
       (@Tropic.spot_intro q12 _ 20 q48 57 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q48) rfl) q45 _ (@Tropic.spot_intro q12 _ 17 q45 57 rfl rfl) q292 (Tropic.Step.prod_nz _ _ _ _ rfl q250 q109) (@Tropic.Mag.leftMark q12 q51 q32 q15
       (Tropic.Mag.rootMark q12 q51))) 2) :); have q299 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q132 _ q258) _ (Tropic.Mag.plus _ _ _ _ q141 _ q298) :); have q300 := (Tropic.Mag.forceOut _ _ _ _ _ _ q50 _ _
       (@Tropic.spot_intro q12 _ 2 q9 57 rfl rfl) q1 q36 _ (Tropic.Mag.plus _ _ _ _ q297 _ q299) (@Tropic.checked q12 _ _ 57 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q56 q300) :) :);
       have q304 := (Tropic.X.D.small q12 true q28 true q30 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) q303) (Tropic.X.NF.atom q12 q30) q302 :); have q357 := (Tropic.X.D.plus _ _ _ _ _ _
       (Tropic.X.D.negate _ _ _ _ _ q304 q305) q354 q356 :); have q363 := (Tropic.Step.sign_zero _ _ q29 (Tropic.X.D.doneNeg _ _ _ _ _ q357 q361 q362) :);
       (Tropic.Step.prod_nz q12 q2 q20 q28 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q28) q17 (Tropic.Step.cmp_z _ _ _ _ q21) q363 :)
     exact Classical.byContradiction q365)
  · rw [stamp_miss _ _ _ k]; push_cast; (set_option backward.isDefEq.respectTransparency false in
                                         let q2 : (Hy ℝ) := |0|
                                         let q3 := hnatCast J * ((jump f).val * q2) ^ 2
                                         have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                         let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                         let q6 := Tropic.Step.zero q5
                                         let q7 := Tropic.Op.sub q5 q2 (Tropic.Op.neg q5 q6)
                                         let q8 : (Tropic.Basis q5) := { base := 13, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Op.neg q5 q6) fun h => q6) (Tropic.fork q5 2 (fun h => Tropic.Op.sub q5 q2 q6) (Tropic.fork q5 3
                                           (fun h => q2) fun h => q7)) }
                                         have q9 := Tropic.spot_intro q5 q8 2 (Tropic.Op.sub q5 q2 q6) 13 rfl rfl
                                         have q10 := Tropic.Lin.radd _ _ _ _ q9 _ _ (Tropic.spot_intro q5 q8 1 q6 13 rfl rfl) _ _ (Tropic.spot_intro q5 q8 3 q2 13 rfl rfl) (Tropic.Op.subRow q5 q2 q6)
                                         have q11 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q5 q8 q7 _ (@Tropic.spot_intro q5 q8 4 q7 13 rfl rfl) _ _ (@Tropic.spot_intro q5 q8 0 _ 13 rfl rfl) q2 _ (Tropic.spot_intro q5 q8 3 q2 13 rfl rfl)
                                           (@Tropic.Op.subRow q5 q2 _))
                                         have q12 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl)
                                           (@Tropic.Op.negRow _ _)) _ (Tropic.Lin.rzPlus _ _ _ q10 _ q11)
                                         have q13 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q6)
                                         have q14 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q5 q8 1 q6 13 rfl rfl) q13
                                         have q17 := Tropic.Lin.ofZero _ _ false q2 _ (@Tropic.Lin.rzPlus q5 q8 _ (@Tropic.Lin.radd q5 q8 _ _ (@Tropic.spot_intro q5 q8 0 _ 13 rfl rfl) q6 _ (Tropic.spot_intro q5 q8 1 q6 13 rfl rfl) q6 _
                                           (Tropic.spot_intro q5 q8 1 q6 13 rfl rfl) (@Tropic.Op.negRow q5 q6)) _ q11)
                                         have q35 := fun (q1 : ¬Scale.Mod accuracy q3) => have q22 := (fun (q20 : Tropic.Good q5 false false q2) => Tropic.Step.cmp_z q5 (Scale.v accuracy) q3 (Tropic.Step.one q5) q1
                                           (@Tropic.Step.prod_right q5 _ _ q3 rfl (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q5 _ _ 1 rfl) (@Tropic.Step.prod_right q5 _ q2 _ rfl q20))) :); have q24 := (fun (q16 : ¬Tropic.Cmp q5
                                           (Tropic.Step.two q5) q2 q7) => have q18 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q8 4 q7 13 rfl rfl) q16 :); have q19 := (Tropic.Lin.plus _ _ _ _ _ q17 (Tropic.Pack.spot
                                           (Nat.pow 13 4)) q18 :); (Tropic.Lin.finish q5 q8 false q2 false (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.spot_intro q5 q8 3 q2 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))) (Tropic.Pack.spot (Nat.pow 13 4))) q19 0
                                           (@Tropic.checked q5 q8 _ 13 rfl rfl) q22 :) :); have q26 := (fun (q15 : ¬Tropic.Good q5 false false (Tropic.Op.sub q5 q2 q6)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24) q22
                                           (@Tropic.Op.maxComp q5 q6 _ q15) :); have q27 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q26) :); have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 13 1))) q14 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q9 q27) :); have q29 := (Tropic.Lin.plus _ _ _ _ _
                                           (Tropic.Lin.ofZero _ _ true q7 _ q12) _ q28 :); have q33 := (fun (q30 : Tropic.Good q5 true true q7) => have q31 := (Tropic.Step.sign_zero _ q7 (@Tropic.Op.maxY q5 q6 _) q30 :);
                                           (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24) q22 q31 :) :);
                                           (Tropic.Lin.finish q5 q8 true q7 true (Tropic.Pack.spot (Nat.pow 13 4)) (@Tropic.spot_intro _ _ 4 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                              (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4))
                                              (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap
                                              (Tropic.Pack.spot (Nat.pow 13 2))))) q29 0 (@Tropic.checked q5 q8 _ 13 rfl rfl) q33 :)
                                         exact Classical.byContradiction q35)

end OAI.NumberTheory.RankCircuits.XTR.Player
