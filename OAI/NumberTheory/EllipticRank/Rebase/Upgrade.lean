-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Rebase.Peer
public import OAI.NumberTheory.EllipticRank.Rebase.Mesh

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

namespace Params


/-- Weaker eligibility than `Buys`, for final price page. -/
def Wants (z : Params) (s : Slot) (x y : ℝˢ) (A : z.branch) :=
  A = 0 ∨ ∃ B, A = z.booked B ∧ z.Dyad s ∧ z.OkB B ∧
    (x + z.htB B + z.logSize z.bookingNum ≤ₐ[z.sharp.v] y)

private theorem buy_gap {x y u v a g : ℝˢ}
    (hu : |u-x| ≤ quoteMesh⁻¹)
    (hv : |v - (y + 8*quoteMesh⁻¹)| ≤ quoteMesh⁻¹)
    (h : x+a+g ≤ₐ[(EjS 54).v] y) :
    u+a+g+(Ej 0)⁻¹ ≤ v := by
  obtain ⟨_,i⟩ := abs_le.mp hu
  obtain ⟨j,_⟩ := abs_le.mp hv
  have k : x+a+g - y ≤ quoteMesh⁻¹ := by (set_option backward.isDefEq.respectTransparency false in
                                          let q2 := quoteMesh⁻¹
                                          have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                          let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                          let q6 := Tropic.Op.sub q5 (x + a + g - y) q2
                                          let q7 := max (x + a + g - y) 0
                                          let q8 := Slack 590000000
                                          let q9 := Slack 0
                                          let q10 := Q 510000000
                                          let q11 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => Tropic.Step.one q5) fun h => q8)) (Tropic.fork q5 4
                                                                             (Tropic.fork q5 3 (fun h => q2) fun h => Tropic.Step.cost q5 q8) (Tropic.fork q5 5 (fun h => q9) fun h => Ej 54))) (Tropic.fork q5 10 (Tropic.fork q5 8
                                            (Tropic.fork q5 7 (fun h => q10) fun h => q6) (Tropic.fork q5 9 (fun h => x + a + g - y) fun h => Tropic.Op.sub q5 q7 (x + a + g - y))) (Tropic.fork q5 12 (Tropic.fork q5 11 (fun h =>
                                            Tropic.Op.sub q5 q9 q10) fun h => Tropic.Op.sub q5 (Ej 0) (Ej 54)) (Tropic.fork q5 13 (fun h => Ej 0) fun h => Tropic.Op.sub q5 (Ej 0) q10))) }
                                          have q12 := Tropic.spot_intro q5 q11 9 (x + a + g - y) 11 rfl rfl
                                          have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q11 8 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q11 3 q2 11 rfl rfl) _ _ q12 (Tropic.Op.subRow q5 (x + a + g - y) q2)
                                          have q14 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q5 q11 _ _ (@Tropic.spot_intro q5 q11 10 _ 11 rfl rfl) _ _ q12 q7 _ (@Tropic.spot_intro q5 q11 0 q7 11 rfl rfl) (@Tropic.Op.subRow q5 q7 _))
                                          have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ q14
                                          have q18 := fun (q16 : ¬Tropic.Good q5 true false q2) => @Iff.mp (0 < q8) (¬Tropic.Good q5 true true q8) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q8) (@And.left _ _ (@Slack_growth _)) (@Iff.mp _ _
                                            (@Tropic.Step.inv_good q5 q8 q2 rfl _ _) (@Tropic.Step.sign_cover q5 q2 q16))
                                          have q19 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q5 q11 3 q2 11 rfl rfl) (Classical.byContradiction q18)
                                          have q20 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q15) (Tropic.Pack.spot (Nat.pow 11 3)) q19
                                          have q22 := Tropic.Op.maxX q5 (x + a + g - y) (Tropic.Step.zero q5)
                                          have q23 := Tropic.Lin.ofGood _ _ true q6 false _ _ (@Tropic.spot_intro q5 q11 10 _ 11 rfl rfl) q22
                                          let q33 := Tropic.Step.two q5
                                          have q34 := Tropic.spot_intro q5 q11 1 (Tropic.Step.one q5) 11 rfl rfl
                                          have q35 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q34)
                                          let q36 := Tropic.Mag.join q5 (Scale.v (EjS 54)) q8
                                          have q41 := fun (q37 : Tropic.Good q5 false false q8) => have q38 := (Iff.mpr (Tropic.Step.inv_good q5 q8 q2 rfl false false) q37 :); have q39 := (Iff.mp
                                            (Tropic.Step.inv_good q5 q8 q2 rfl true true) (Tropic.Step.of_zero q5 q2 true q38) :);
                                            (@Iff.mp (0 < q8) (¬Tropic.Good q5 true true q8) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q8) (@And.left _ _ (@Slack_growth _)) q39 :)
                                          have q42 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q5 q11 2 q8 11 rfl rfl) _ _ (Tropic.spot_intro q5 q11 3 q2 11 rfl rfl) rfl q41
                                          have q43 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q36 _ q35) _ (Tropic.Mag.ofUnit _ _ q36 _ q42)
                                          have q44 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q5 q36)
                                          have q45 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q11 4 _ 11 rfl rfl) q44
                                          have q53 := Tropic.Lin.ofGood _ _ true q2 false _ _ (@Tropic.spot_intro q5 q11 10 _ 11 rfl rfl) q22
                                          have q57 := fun (q55 : Tropic.Good q5 true true q2) => @Iff.mp (0 < q8) (¬Tropic.Good q5 true true q8) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q8) (@And.left _ _ (@Slack_growth _)) (@Iff.mp _ _
                                            (Tropic.Step.inv_good q5 q8 q2 rfl true true) q55)
                                          have q62 := fun (q60 : Tropic.Good q5 false false q2) => @Iff.mp (0 < q8) (¬Tropic.Good q5 true true q8) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q8) (@And.left _ _ (@Slack_growth _)) (@Iff.mp _ _
                                            (Tropic.Step.inv_good q5 q8 q2 rfl true true) (@Tropic.Step.of_zero q5 q2 _ q60))
                                          have q66 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v (EjS 54)) (Tropic.Step.one q5) q7) (@Iff.refl _) h
                                          have q67 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 11 4))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))))))) 11 rfl rfl
                                          have q69 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 54 rfl)
                                          have q70 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 0) (Ej 54) (Tropic.Step.one q5)) (@Iff.refl _) q69
                                          have q71 := Tropic.Step.cmp_link q5 (Scale.v (EjS 54)) (Ej 54) (Tropic.Step.one q5) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q70)
                                          have q72 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q36)
                                          have q73 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q11 6 (Ej 54) 11 rfl rfl) _ _ q34 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q70) q72
                                          have q76 := And.right (And.right (And.right (Slack_growth 0)))
                                          have q77 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 q9 q10)) (Tropic.Op.eqSub q5 q9 q10) q76
                                          have q78 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (@Tropic.spot_intro q5 q11 11 _ 11 rfl rfl) (Tropic.Step.of_zero _ _ true q77)
                                          have q82 := fun (q74 : ¬Tropic.Cmp q5 q33 q9 q10) => have q75 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q11 7 q10 11 rfl rfl) q74 :); have q79 := (Tropic.Lin.plus _ _ _ _
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))) q75 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 11))) q78 :); have q80 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q11 _ q9 _
                                            (@Tropic.Lin.radd q5 q11 _ _ (@Tropic.spot_intro q5 q11 11 _ 11 rfl rfl) q10 _ (Tropic.spot_intro q5 q11 7 q10 11 rfl rfl) q9 _ (Tropic.spot_intro q5 q11 5 q9 11 rfl rfl)
                                            (@Tropic.Op.subRow q5 q9 q10))) _ q79 :); (Tropic.Lin.finish q5 q11 true q9 true (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.spot_intro q5 q11 5 q9 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 11)) (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))
                                                                                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 11))))) q80 0
                                                                                         (@Tropic.checked q5 q11 _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q5 _ q9) (@And.left _ _ (Slack_growth 0))) :)
                                          have q83 := @Nat.le_of_ble_eq_true (Nat.succ 0) 590000000 rfl
                                          have q84 := @Iff.mp _ (¬Tropic.Cmp q5 q8 q9 (Tropic.Step.one q5)) (@Iff.refl _) (Slack_gap q83)
                                          have q85 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q11 5 q9 11 rfl rfl) _ _ (Tropic.spot_intro q5 q11 7 q10 11 rfl rfl) (Classical.byContradiction q82) (Tropic.Step.cmp_z _ _ _ _ q84)
                                            (Tropic.Mag.twoMark q5 q36)
                                          have q87 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q11 _ _ (@Tropic.spot_intro q5 q11 12 _ 11 rfl rfl) _ _ (Tropic.spot_intro q5 q11 6 (Ej 54) 11 rfl rfl) _ _
                                            (@Tropic.spot_intro q5 q11 13 _ 11 rfl rfl) (@Tropic.Op.subRow q5 _ _)) _ (@Tropic.Lin.rzNeg q5 q11 _ (@Tropic.Lin.radd q5 q11 _ _ (@Tropic.spot_intro q5 q11 14 _ 11 rfl rfl) q10 _
                                            (Tropic.spot_intro q5 q11 7 q10 11 rfl rfl) _ _ (@Tropic.spot_intro q5 q11 13 _ 11 rfl rfl) (@Tropic.Op.subRow q5 _ q10)))
                                          have q90 := Tropic.spot_intro q5 q11 12 (Tropic.Op.sub q5 (Ej 0) (Ej 54)) 11 rfl rfl
                                          have q91 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (Ej 0) (Ej 54))) (Tropic.Op.leSub q5 (Ej 0) (Ej 54)) (@And.left _ _ (@Ej_trigger _))
                                          have q92 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 (Ej 0) q10)) (Tropic.Op.eqSub q5 (Ej 0) q10) (And.left (And.right (Ej_trigger 0)))
                                          have q93 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro q5 q11 14 _ 11 rfl rfl) (Tropic.Step.of_zero _ _ false q92)
                                          have q94 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 12))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q90 q91) (Tropic.Pack.spot (Nat.pow 11 14)) q93
                                          have q96 := fun (q86 : ¬Tropic.Promo q5 true q10 (Ej 54)) => have q88 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q11 6 (Ej 54) 11 rfl rfl) q86 :);
                                            have q89 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q87) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) q88 :);
                                            (Tropic.Lin.finish q5 q11 true q10 true (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.spot_intro q5 q11 7 q10 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 12)) (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 13)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 14)) (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 13)))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 11 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 12))) (Tropic.Pack.spot (Nat.pow 11 14)))) (Tropic.Lin.plus _ _ _ _ _ q89 _ q94) 0
                                               (@Tropic.checked q5 q11 _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q5 _ q10) (@And.left _ _ (@Q_large _))) :)
                                          have q97 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q96)
                                          have q98 := @Nat.le_of_ble_eq_true (Nat.succ 509999999) 510000000 rfl
                                          have q99 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 509999999) q10 (Tropic.Step.one q5)) (@Iff.refl _) (Q_gap q98)
                                          have q100 := Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q5 q11 7 q10 11 rfl rfl) _ _ (Tropic.spot_intro q5 q11 6 (Ej 54) 11 rfl rfl) q97 (Tropic.Step.cmp_z _ _ _ _ q99)
                                            (Tropic.Mag.twoMark q5 q36)
                                          have q101 := Tropic.Mag.plus _ _ _ _ q73 _ (Tropic.Mag.plus _ _ _ _ q85 _ q100)
                                          have q102 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 11 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))))))) 11 rfl rfl
                                          have q103 := Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ (Tropic.spot_intro q5 q11 5 q9 11 rfl rfl) q84 q71 _ q101 q102
                                          have q105 := fun (q1 : ¬x + a + g - y ≤ q2) => have q26 := (fun (q25 : Tropic.Good q5 true true q6) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 _ q2) q25) :); have q28 := (fun
                                            (q3 : ¬Tropic.Promo q5 true q6 q7) => have q21 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q11 0 q7 11 rfl rfl) q3 :); have q24 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                            (Tropic.Pack.spot (Nat.pow 11 0))) q21 (Tropic.Pack.spot (Nat.pow 11 10)) q23 :); (Tropic.Lin.finish q5 q11 true q6 true (Tropic.Pack.spot (Nat.pow 11 8)) (@Tropic.spot_intro q5 _ 8 q6 11 rfl rfl)
                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap
                                            (Tropic.Pack.spot (Nat.pow 11 9))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 10)) (Tropic.Pack.spot (Nat.pow 11 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 11 0)))))) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.spot (Nat.pow 11 10))))
                                            (Tropic.Lin.plus _ _ _ _ _ q20 _ q24) 0 (@Tropic.checked q5 q11 _ 11 rfl rfl) q26 :) :); have q29 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q28) :); have q32 := (fun
                                            (q30 : Tropic.Good q5 false false q6) => have q31 := (@Iff.mpr _ (Tropic.Good q5 true true q6) (Tropic.Op.leSub q5 (x + a + g - y) q2) (Tropic.Step.of_zero _ _ true q30) :); (q1 q31 :) :);
                                            have q49 := (fun (q47 : ¬Tropic.Good q5 true false q6) => q1 (@Iff.mpr _ _ (Tropic.Op.leSub q5 (x + a + g - y) q2) (@Tropic.Step.sign_cover q5 q6 q47)) :);
                                            have q50 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q5 q11 8 q6 11 rfl rfl) (Classical.byContradiction q49) :); have q51 := (Tropic.Lin.plus _ _ _ _ _
                                            (@Tropic.Lin.ofZero q5 q11 _ q2 _ q15) (Tropic.Pack.spot (Nat.pow 11 8)) q50 :); have q59 := (fun (q46 : ¬Tropic.Cmp q5 q33 q2 q7) => have q52 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                            (Tropic.spot_intro q5 q11 0 q7 11 rfl rfl) q46 :); have q54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q52 (Tropic.Pack.spot (Nat.pow 11 10)) q53 :);
                                            (Tropic.Lin.finish q5 q11 true q2 true (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.spot_intro q5 q11 3 q2 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 10)) (Tropic.Pack.spot (Nat.pow 11 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))))) (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Pack.plus
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.spot (Nat.pow 11 10)))) (Tropic.Lin.plus _ _ _ _ _ q51 _ q54) 0 (@Tropic.checked q5 q11 _ 11 rfl rfl) q57 :) :);
                                            have q63 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q11 3 q2 11 rfl rfl) _ _ (Tropic.spot_intro q5 q11 0 q7 11 rfl rfl) (Classical.byContradiction q59) q62
                                            (Tropic.Mag.twoMark q5 q36) :); have q64 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q11 q36 q33 q8 _ (Tropic.spot_intro q5 q11 2 q8 11 rfl rfl) _ _ (@Tropic.spot_intro q5 q11 4 _ 11 rfl rfl)
                                            (@Tropic.Step.cost_lb q5 q8) q41 (@Tropic.Mag.twoMark q5 q36)) _ q63 :); have q65 := (Tropic.Mag.plus _ _ _ _ q43 _ (Tropic.Mag.plus _ _ _ _ q45 _ q64) :);
                                            have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q11 0 q7 11 rfl rfl) _ _ q34 q66 (Tropic.Step.cmp_link _ q33 _ _ q29 q32) _ q65 q67 :);
                                            (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q68 q103) :)
                                          exact Classical.byContradiction q105)
  have m : (Ej 0)⁻¹ ≤ quoteMesh⁻¹ := by (set_option backward.isDefEq.respectTransparency false in
                                         let q2 := Ej 0
                                         let q3 := quoteMesh⁻¹
                                         have q4 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 54 rfl)
                                         have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                         let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                         have q7 := @Iff.mp _ (¬Tropic.Cmp q6 q2 (Ej 54) (Tropic.Step.one q6)) (@Iff.refl _) q4
                                         have q8 := Tropic.Step.cmp_link q6 (Scale.v (EjS 54)) (Ej 54) (Tropic.Step.one q6) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q7)
                                         let q10 := Slack 590000000
                                         let q11 := Slack 0
                                         let q12 := Tropic.Op.sub q6 q10 q11
                                         let q13 := Q 510000000
                                         let q14 : (Tropic.Basis q6) := { base := 19, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) (Tropic.fork q6 1 (fun h => q11) fun h => q2)) (Tropic.fork q6 3
                                                                            (fun h => q2⁻¹) (Tropic.fork q6 4 (fun h => q10) fun h => q3))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 q10) (Tropic.fork q6 7 (fun h =>
                                           q13) fun h => q12)) (Tropic.fork q6 9 (fun h => Tropic.Op.sub q6 q2 q13) (Tropic.fork q6 10 (fun h => Tropic.Op.sub q6 q11 q13) fun h => Tropic.Op.sub q6 q2⁻¹ q3))) }
                                         have q15 := Tropic.spot_intro q6 q14 9 (Tropic.Op.sub q6 q2 q13) 19 rfl rfl
                                         have q16 := Tropic.Lin.radd _ _ _ _ q15 _ _ (Tropic.spot_intro q6 q14 7 q13 19 rfl rfl) _ _ (Tropic.spot_intro q6 q14 2 q2 19 rfl rfl) (Tropic.Op.subRow q6 q2 q13)
                                         have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q14 8 q12 19 rfl rfl) _ _ (Tropic.spot_intro q6 q14 1 q11 19 rfl rfl) _ _ (Tropic.spot_intro q6 q14 4 q10 19 rfl rfl)
                                           (Tropic.Op.subRow q6 q10 q11)
                                         have q18 := Tropic.Lin.rzPlus _ _ _ q17 _ (@Tropic.Lin.radd q6 q14 _ _ (@Tropic.spot_intro q6 q14 10 _ 19 rfl rfl) q13 _ (Tropic.spot_intro q6 q14 7 q13 19 rfl rfl) q11 _
                                           (Tropic.spot_intro q6 q14 1 q11 19 rfl rfl) (@Tropic.Op.subRow q6 q11 q13))
                                         have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q16) _ q18
                                         have q24 := fun (q22 : ¬Tropic.Good q6 true false q3) => @Iff.mp (0 < q10) (¬Tropic.Good q6 true true q10) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q10) (@And.left _ _ (@Slack_growth _))
                                           (@Iff.mp _ _ (@Tropic.Step.inv_good q6 q10 q3 rfl _ _) (@Tropic.Step.sign_cover q6 q3 q22))
                                         have q25 := Iff.mp (Tropic.Step.inv_good q6 q10 q3 rfl true false) (Classical.byContradiction q24)
                                         have q26 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q6 q14 4 q10 19 rfl rfl) q25
                                         have q27 := @Iff.mp _ (Tropic.Good q6 false false (Tropic.Op.sub q6 q2 q13)) (Tropic.Op.eqSub q6 q2 q13) (And.left (And.right (Ej_trigger 54)))
                                         have q28 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ q15 (Tropic.Step.of_zero _ _ false q27)
                                         have q29 := And.right (And.right (And.right (Slack_growth 0)))
                                         have q30 := @Iff.mp _ (Tropic.Good q6 false false (Tropic.Op.sub q6 q11 q13)) (Tropic.Op.eqSub q6 q11 q13) q29
                                         have q31 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (@Tropic.spot_intro q6 q14 10 _ 19 rfl rfl) (Tropic.Step.of_zero _ _ true q30)
                                         have q32 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 9)) q28 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))) q31
                                         have q33 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 4)) q26 _ q32
                                         let q36 := Tropic.Step.two q6
                                         have q37 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q14 _ q17) _ (@Tropic.Lin.rzNeg q6 q14 _ (@Tropic.Lin.radd q6 q14 _ _ (@Tropic.spot_intro q6 q14 10 _ 19 rfl rfl) q13 _
                                           (Tropic.spot_intro q6 q14 7 q13 19 rfl rfl) q11 _ (Tropic.spot_intro q6 q14 1 q11 19 rfl rfl) (@Tropic.Op.subRow q6 q11 q13)))
                                         have q39 := Tropic.spot_intro q6 q14 0 (Tropic.Step.one q6) 19 rfl rfl
                                         have q40 := Tropic.Mag.ofUnit _ _ q10 _ (Tropic.Mag.ofOne _ _ _ q39)
                                         have q41 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q14 6 _ 19 rfl rfl) (Tropic.Mag.rootMark q6 q10)
                                         have q46 := fun (q42 : Tropic.Good q6 false false q10) => have q43 := (Iff.mpr (Tropic.Step.inv_good q6 q10 q3 rfl false false) q42 :); have q44 := (Iff.mp
                                           (Tropic.Step.inv_good q6 q10 q3 rfl true true) (Tropic.Step.of_zero q6 q3 true q43) :);
                                           (@Iff.mp (0 < q10) (¬Tropic.Good q6 true true q10) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q10) (@And.left _ _ (@Slack_growth _)) q44 :)
                                         have q47 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q6 q14 4 q10 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q14 6 _ 19 rfl rfl) (Tropic.Step.cost_lb q6 q10) q46 (Tropic.Mag.twoMark q6 q10)
                                         have q53 := fun (q48 : ¬Tropic.Cmp q6 q36 q11 q13) => have q49 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q14 7 q13 19 rfl rfl) q48 :); have q50 := (Tropic.Lin.plus _ _ _ _
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) q49 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))) (@Tropic.Lin.ofGood q6 q14 _ q11 _ _ _ (@Tropic.spot_intro q6 q14 10 _ 19 rfl rfl)
                                           (Tropic.Step.of_zero _ _ true q30)) :); have q51 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q14 _ q11 _ (@Tropic.Lin.radd q6 q14 _ _ (@Tropic.spot_intro q6 q14 10 _ 19 rfl rfl) q13 _
                                           (Tropic.spot_intro q6 q14 7 q13 19 rfl rfl) q11 _ (Tropic.spot_intro q6 q14 1 q11 19 rfl rfl) (@Tropic.Op.subRow q6 q11 q13))) _ q50 :);
                                           (Tropic.Lin.finish q6 q14 true q11 true (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q6 q14 1 q11 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                              (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap
                                              (Tropic.Pack.spot (Nat.pow 19 10))))) q51 0 (@Tropic.checked q6 q14 _ 19 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 _ q11) (@And.left _ _ (Slack_growth 0))) :)
                                         have q54 := @Nat.le_of_ble_eq_true (Nat.succ 0) 590000000 rfl
                                         have q55 := @Iff.mp _ (¬Tropic.Cmp q6 q10 q11 (Tropic.Step.one q6)) (@Iff.refl _) (Slack_gap q54)
                                         have q56 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q14 1 q11 19 rfl rfl) _ _ (Tropic.spot_intro q6 q14 7 q13 19 rfl rfl) (Classical.byContradiction q53) (Tropic.Step.cmp_z _ _ _ _ q55)
                                           (Tropic.Mag.twoMark q6 q10)
                                         have q57 := @Nat.le_of_ble_eq_true (Nat.succ 509999999) 510000000 rfl
                                         have q58 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 509999999) q13 (Tropic.Step.one q6)) (@Iff.refl _) (Q_gap q57)
                                         have q62 := Tropic.checked q6 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 19 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4))
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))))))) 19 rfl rfl
                                         have q64 := fun (q38 : Tropic.Cmp q6 q36 q13 q10) => have q59 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q14 7 q13 19 rfl rfl) _ _ (Tropic.spot_intro q6 q14 4 q10 19 rfl rfl) q38
                                           (Tropic.Step.cmp_z _ _ _ _ q58) (Tropic.Mag.twoMark q6 q10) :); have q60 := (Tropic.Mag.plus _ _ _ _ q47 _ (Tropic.Mag.plus _ _ _ _ q56 _ q59) :); have q61 := (Tropic.Mag.plus _ _ _ _
                                           (Tropic.Mag.plus _ _ _ _ q40 _ q41) _ q60 :); have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ q39 _ _ (Tropic.spot_intro q6 q14 1 q11 19 rfl rfl) q55 q8 _ q61 q62 :); (Tropic.Mag.finish _ _ q63 :)
                                         have q65 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q14 4 q10 19 rfl rfl) q64
                                         have q66 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q37) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) q65
                                         have q68 := Tropic.spot_intro q6 q14 10 (Tropic.Op.sub q6 q11 q13) 19 rfl rfl
                                         have q69 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ q68 (Tropic.Step.of_zero _ _ false q30)
                                         have q72 := fun (q35 : ¬Tropic.Cmp q6 q36 q13 q12) => have q67 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q6 q14 8 q12 19 rfl rfl) q35 :); have q70 := (Tropic.Lin.plus _ _ _ _
                                           (Tropic.Pack.spot (Nat.pow 19 8)) q67 (Tropic.Pack.spot (Nat.pow 19 10)) q69 :);
                                           (Tropic.Lin.finish q6 q14 true q13 true (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.spot_intro q6 q14 7 q13 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.swap
                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))))) (Tropic.Pack.swap
                                              (Tropic.Pack.spot (Nat.pow 19 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 10)))) (Tropic.Lin.plus _ _ _ _ _ q66 _ q70) 0
                                              (@Tropic.checked q6 q14 _ 19 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 _ q13) (@And.left _ _ (@Q_large _))) :)
                                         have q73 := And.left (And.right (And.right (Slack_growth 590000000)))
                                         have q74 := @Iff.mp _ (Tropic.Good q6 true true q12) (Tropic.Op.leSub q6 q10 q11) q73
                                         have q76 := fun (q34 : Tropic.Good q6 true false q12) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q72) (Tropic.Step.cmp_z _ _ _ _ q58) (Tropic.Step.sign_zero _ _ q34 q74)
                                         have q78 := fun (q9 : ¬Tropic.Promo q6 true q12 q2) => have q20 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q14 2 q2 19 rfl rfl) q9 :); have q21 := (Tropic.Lin.plus _ _ _ _ _
                                           (Tropic.Lin.ofZero _ _ true q12 _ q19) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) q20 :);
                                           (Tropic.Lin.finish q6 q14 true q12 false (Tropic.Pack.spot (Nat.pow 19 8)) (@Tropic.spot_intro q6 _ 8 q12 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.plus
                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))
                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))))))
                                              (Tropic.Lin.plus _ _ _ _ _ q21 _ q33) 0 (@Tropic.checked q6 q14 _ 19 rfl rfl) q76 :)
                                         have q79 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q78)
                                         have q80 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q72) (Tropic.Step.cmp_z _ _ _ _ q58)
                                         have q81 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q6 q14 2 q2 19 rfl rfl) _ _ (Tropic.spot_intro q6 q14 3 (q2⁻¹) 19 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) (q2⁻¹))
                                           (Tropic.Step.cmp_link _ q36 _ _ q79 q80)
                                         have q82 := Tropic.Mag.ofUnit _ _ q10 _ (Tropic.Mag.negUnit _ _ _ q81)
                                         have q83 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 _ 19 rfl rfl))) _ q82
                                         have q84 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q6 q14 4 q10 19 rfl rfl) _ _ (Tropic.spot_intro q6 q14 5 q3 19 rfl rfl) rfl q46
                                         have q85 := Tropic.Mag.ofUnit _ _ q10 _ q84
                                         have q86 := Tropic.Mag.plus _ _ _ _ q83 _ (Tropic.Mag.plus _ _ _ _ q85 _ q41)
                                         have q87 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q14 7 q13 19 rfl rfl) _ _ (Tropic.spot_intro q6 q14 8 q12 19 rfl rfl) (Classical.byContradiction q72) (Tropic.Step.cmp_z _ _ _ _ q58)
                                           (Tropic.Mag.twoMark q6 q10)
                                         have q88 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q6 q14 8 q12 19 rfl rfl) _ _ (Tropic.spot_intro q6 q14 2 q2 19 rfl rfl) q79 q80 (Tropic.Mag.twoMark q6 q10)
                                         have q90 := Tropic.Lin.ofZero _ _ true q3 _ (@Tropic.Lin.rzNeg q6 q14 _ (@Tropic.Lin.radd q6 q14 _ _ (@Tropic.spot_intro q6 q14 11 _ 19 rfl rfl) q3 _ (Tropic.spot_intro q6 q14 5 q3 19 rfl rfl) _ _
                                           (Tropic.spot_intro q6 q14 3 (q2⁻¹) 19 rfl rfl) (@Tropic.Op.subRow q6 _ q3)))
                                         have q99 := fun (q97 : Tropic.Good q6 true true q3) => @Iff.mp (0 < q10) (¬Tropic.Good q6 true true q10) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q10) (@And.left _ _ (Slack_growth 590000000))
                                           (@Iff.mp _ _ (Tropic.Step.inv_good q6 q10 q3 rfl true true) q97)
                                         have q104 := fun (q102 : Tropic.Good q6 false false q3) => @Iff.mp (0 < q10) (¬Tropic.Good q6 true true q10) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q10) (@And.left _ _ (Slack_growth 590000000))
                                           (@Iff.mp _ _ (Tropic.Step.inv_good q6 q10 q3 rfl true true) (@Tropic.Step.of_zero q6 q3 _ q102))
                                         have q108 := Tropic.checked q6 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 3))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                           (Nat.pow 19 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))) (Tropic.Pack.plus
                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap
                                           (Tropic.Pack.spot (Nat.pow 19 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))))))) 19 rfl rfl
                                         have q110 := fun (q1 : ¬q2⁻¹ ≤ q3) => have q94 := (fun (q92 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q2⁻¹ q3)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q6 _ q3)
                                           (@Tropic.Step.sign_cover q6 _ q92)) :); have q95 := (Tropic.Lin.ofGood _ _ _ q3 _ _ _ (@Tropic.spot_intro q6 q14 11 _ 19 rfl rfl) (Classical.byContradiction q94) :); have q101 := (fun
                                           (q89 : ¬Tropic.Cmp q6 q36 q3 q2⁻¹) => have q91 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q14 3 (q2⁻¹) 19 rfl rfl) q89 :); have q96 := (Tropic.Lin.plus _ _ _ _
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) q91 (Tropic.Pack.spot (Nat.pow 19 11)) q95 :); (Tropic.Lin.finish q6 q14 true q3 true (Tropic.Pack.spot (Nat.pow 19 5))
                                           (Tropic.spot_intro q6 q14 5 q3 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 11)) (Tropic.Pack.spot (Nat.pow 19 5)))
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.spot (Nat.pow 19 11))))
                                           (Tropic.Lin.plus _ _ _ _ _ q90 _ q96) 0 (@Tropic.checked q6 q14 _ 19 rfl rfl) q99 :) :); have q105 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q14 5 q3 19 rfl rfl) _ _
                                           (Tropic.spot_intro q6 q14 3 (q2⁻¹) 19 rfl rfl) (Classical.byContradiction q101) q104 (Tropic.Mag.twoMark q6 q10) :); have q106 := (Tropic.Mag.plus _ _ _ _ q87 _
                                           (Tropic.Mag.plus _ _ _ _ q88 _ q105) :); have q107 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q14 q10 _ q47 _ q56) _ q106 :); have q109 := (Tropic.Mag.forceOut _ _ _ _ _ _ q39 _ _
                                           (Tropic.spot_intro q6 q14 1 q11 19 rfl rfl) q55 q8 _ (Tropic.Mag.plus _ _ _ _ q86 _ q107) q108 :); (Tropic.Mag.finish _ _ q109 :)
                                         exact Classical.byContradiction q110)
  linarith only [i,j,k,m, show 0 ≤ quoteMesh⁻¹ by (set_option backward.isDefEq.respectTransparency false in
                                                   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                   let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                   have q5 := Tropic.Op.ltNot q4 (Tropic.Step.zero q4) (Slack 590000000)
                                                   have q7 := fun (q2 : ¬Tropic.Good q4 true false quoteMesh⁻¹) => @Iff.mp (0 < Slack 590000000) (¬Tropic.Good q4 true true (Slack 590000000)) q5 (@And.left _ _ (@Slack_growth _)) (@Iff.mp _ _
                                                     (@Tropic.Step.inv_good q4 _ _ rfl _ _) (@Tropic.Step.sign_cover q4 _ q2))
                                                   have q8 := fun (q1 : ¬0 ≤ quoteMesh⁻¹) => q1 (Classical.byContradiction q7)
                                                   exact Classical.byContradiction q8)]

variable {z : Params} {q : QuoteSheet} {s : Slot} {x y : ℝˢ} {A : z.branch}

private theorem wide_near (hx : z.Wide x) (w : z.floorWide ≤ y) (h : x =ₐ[z.G.v] y) :
    z.Wide y := by (set_option backward.isDefEq.respectTransparency false in
                    have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                    let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                    let q5 := Tropic.Step.one q4
                    let q6 : (Tropic.Basis q4) := { base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => x - y) (Tropic.fork q4 1 (fun h => q5) fun h => y)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => x) fun h =>
                      Tropic.Op.sub q4 (floorWide z) y) (Tropic.fork q4 5 (fun h => floorWide z) fun h => Tropic.Op.sub q4 (floorWide z) q5)) }
                    have q7 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q6 0 (x - y) 11 rfl rfl) _ _ (Tropic.spot_intro q4 q6 2 y 11 rfl rfl) _ _ (Tropic.spot_intro q4 q6 3 x 11 rfl rfl) (Tropic.Op.subRow q4 x y)
                    have q8 := Tropic.Lin.ofZero _ _ true y _ (Tropic.Lin.rzNeg _ _ _ q7)
                    let q10 := Tropic.Step.two q4
                    have q14 := Tropic.spot_intro q4 q6 4 (Tropic.Op.sub q4 (floorWide z) y) 11 rfl rfl
                    have q15 := Tropic.spot_intro q4 q6 5 (floorWide z) 11 rfl rfl
                    have q16 := Tropic.Lin.radd _ _ _ _ q14 _ _ (Tropic.spot_intro q4 q6 2 y 11 rfl rfl) _ _ q15 (Tropic.Op.subRow q4 (floorWide z) y)
                    have q17 := Tropic.Lin.rzPlus _ _ _ q16 _ (@Tropic.Lin.rzNeg q4 q6 _ (@Tropic.Lin.radd q4 q6 _ _ (@Tropic.spot_intro q4 q6 6 _ 11 rfl rfl) q5 _ (Tropic.spot_intro q4 q6 1 q5 11 rfl rfl) _ _ q15
                      (@Tropic.Op.subRow q4 _ q5)))
                    have q20 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (floorWide z) y)) (Tropic.Op.leSub q4 (floorWide z) y) w
                    have q23 := fun (q21 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 (floorWide z) q5)) => @Iff.mp (1 < floorWide z) _ (Tropic.Op.ltNot q4 q5 (floorWide z)) (@And.left _ _ (@gaps_floorWide z)) (@Iff.mpr _ _
                      (@Tropic.Op.leSub q4 _ q5) (@Tropic.Step.sign_cover q4 _ q21))
                    have q24 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (@Tropic.spot_intro q4 q6 6 _ 11 rfl rfl) (Classical.byContradiction q23)
                    have q25 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q14 q20) (Tropic.Pack.spot (Nat.pow 11 6)) q24
                    have q27 := fun (q13 : ¬Tropic.Promo q4 true q5 y) => have q18 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q6 2 y 11 rfl rfl) q13 :); have q19 := (Tropic.Lin.plus _ _ _ _ _
                      (Tropic.Lin.ofZero _ _ true q5 _ q17) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q18 :);
                      (Tropic.Lin.finish q4 q6 true q5 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q4 q6 1 q5 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                         (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6))
                         (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))
                         (Tropic.Pack.spot (Nat.pow 11 6)))) (Tropic.Lin.plus _ _ _ _ _ q19 _ q25) 0 (@Tropic.checked q4 q6 _ 11 rfl rfl) (Tropic.Step.pos_one q4) :)
                    have q29 := fun (q12 : ¬Tropic.Good q4 true false y) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q27) (Tropic.Step.sign_cover _ _ q12)
                    have q32 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v z.h) (Scale.v z.G) q5) (@Iff.refl _) (@And.left _ _ (@Settings.on_h _))
                    have q33 := Tropic.Step.cmp_link q4 (Scale.v z.sharp) (Scale.v z.G) q5 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q32)
                    have q34 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q27)
                    have q43 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q27)
                    have q48 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v z.G) q5 (x - y)) (@Iff.refl _) h
                    have q51 := Tropic.checked q4 q6 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                      (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) 11 rfl rfl
                    have q53 := fun (q1 : ¬Wide z y) => have q31 := (fun (q11 : Tropic.Cmp q4 (Scale.v (d z)) y q5) => have q30 := (@And.intro (0 ≤ y) (Scale.Mod (d z) y) (Classical.byContradiction q29) q11 :); (q1 (@And.intro
                      (Width z y) _ q30 w) :) :); have q39 := (fun (q9 : Tropic.Cmp q4 q10 y x) => have q35 := (Tropic.Step.cmp_link _ _ _ _ q9 (Tropic.Step.cmp_link _ q10 _ _ q34 q33) :); have q36 := (Tropic.Mag.weak _ _ _ _ _ _
                      (Tropic.spot_intro q4 q6 3 x 11 rfl rfl) _ _ (Tropic.spot_intro q4 q6 1 q5 11 rfl rfl) (And.right (And.left hx)) q35 (Tropic.Mag.rootMark q4 (Scale.v (d z))) :); have q37 := (Tropic.Mag.weak _ _ _ _ _ _
                      (Tropic.spot_intro q4 q6 2 y 11 rfl rfl) _ _ (Tropic.spot_intro q4 q6 3 x 11 rfl rfl) q9 (Tropic.Step.cmp_link _ q10 _ _ q34 q33) (Tropic.Mag.twoMark q4 (Scale.v (d z))) :); have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _
                      (Tropic.spot_intro q4 q6 1 q5 11 rfl rfl) _ _ (Tropic.spot_intro q4 q6 2 y 11 rfl rfl) q31 q33 _ (Tropic.Mag.plus _ _ _ _ q36 _ q37) (@Tropic.checked q4 q6 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q38 :) :);
                      have q40 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q6 3 x 11 rfl rfl) q39 :); have q45 := (fun (q2 : ¬Tropic.Promo q4 false y (x - y)) => have q41 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                      (Tropic.spot_intro q4 q6 0 (x - y) 11 rfl rfl) q2 :); have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q40 (Tropic.Pack.spot (Nat.pow 11 0)) q41 :);
                      (Tropic.Lin.finish q4 q6 true y true (Tropic.Pack.spot (Nat.pow 11 2)) (@Tropic.spot_intro q4 _ 2 y 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                      (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.spot (Nat.pow 11 0))))
                      (Tropic.Lin.plus _ _ _ _ _ q8 _ q42) 0 (@Tropic.checked q4 q6 _ 11 rfl rfl) q43 :) :); have q46 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q45) :); have q47 := (Tropic.Step.cmp_link _ q10 _ _ q46
                      (Tropic.Step.cmp_link _ q10 _ _ q34 q33) :); have q49 := (Tropic.Mag.strong _ _ (Scale.v z.G) _ _ _ (Tropic.spot_intro q4 q6 1 q5 11 rfl rfl) _ _ (Tropic.spot_intro q4 q6 2 y 11 rfl rfl) q31 q33 :);
                      have q50 := (Tropic.Mag.weak _ _ _ q10 _ _ (Tropic.spot_intro q4 q6 2 y 11 rfl rfl) _ _ (Tropic.spot_intro q4 q6 0 (x - y) 11 rfl rfl) q46 (Tropic.Step.cmp_link _ q10 _ _ q34 q33) (Tropic.Mag.twoMark q4
                      (Scale.v z.G)) :); have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q6 0 (x - y) 11 rfl rfl) _ _ (Tropic.spot_intro q4 q6 1 q5 11 rfl rfl) q48 q47 _ (Tropic.Mag.plus _ _ _ _ q49 _ q50) q51 :);
                      (Tropic.Mag.finish _ _ q52 :)
                    exact Classical.byContradiction q53)

set_option maxHeartbeats 4000000 in
theorem Net.fills (n : z.Net q)
    (G : z.G = SlackS 600000000) (sharp : z.sharp = EjS 54) (r : z.roomy = false)
    (hs : z.Live s) (hx : z.Wide x) (hy : z.Wide y)
    (m : 1 ≼ₐ[z.G.v] s.mu)
    (h : z.Wants s x y A) :
    ∃ j, let c : Quote := q.ask j
      z.Peer s c.s ∧ (x =ₐ[z.G.v] c.x) ∧ (y =ₐ[z.G.v] c.y) ∧
      z.Wide c.x ∧ z.Wide c.y ∧ z.Buys c A := by
  have gm := congrArg Scale.v G
  have d := congrArg Scale.v (z.d_small r)
  have k : z.Client (Quote.mk s x (y + 8*quoteMesh⁻¹)) := by
    rw [Client, Quote.s_mk,Quote.x_mk,Quote.y_mk]
    refine ⟨hs, ?_, hx.2, ?_, ?_, ?_⟩ <;> (first
                                           | (set_option backward.isDefEq.respectTransparency false in
                                              have qq2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                              let qq3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 }
                                              let qq4 := Scale.v z.G
                                              let qq5 := Tropic.Step.one qq3
                                              have qq6 := @Iff.mp _ (¬Tropic.Cmp qq3 (Scale.v z.h) qq4 qq5) (@Iff.refl _) (@And.left _ _ (@Settings.on_h _))
                                              have qq7 := Tropic.Step.cmp_link qq3 (Scale.v z.sharp) qq4 qq5 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ qq6)
                                              let qq8 := Slack 600000000
                                              let qq9 := Slot.t s * Slot.ell s
                                              let qq10 : (Tropic.Basis qq3) := { base := 11, env := Tropic.fork qq3 3 (Tropic.fork qq3 1 (Tropic.fork qq3 0 (fun h => Tropic.Step.cost qq3 qq4) fun h => qq5) (Tropic.fork qq3 2 (fun h => qq4)
                                                                                   fun h => Scale.v (SlackS 600000000))) (Tropic.fork qq3 5 (Tropic.fork qq3 4 (fun h => Slack 590000000) fun h => quoteMesh⁻¹) (Tropic.fork qq3 6 (fun h =>
                                                qq9) (Tropic.fork qq3 7 (fun h => Tropic.Op.sub qq3 qq4 (Scale.v (SlackS 600000000))) fun h => Tropic.Op.sub qq3 quoteMesh⁻¹ qq9))) }
                                              have qq11 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq3 qq10 1 qq5 11 rfl rfl)
                                              have qq12 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ qq8 _ qq11) 2
                                              have qq13 := Tropic.spot_intro qq3 qq10 4 (Slack 590000000) 11 rfl rfl
                                              have qq14 := Tropic.spot_intro qq3 qq10 5 (quoteMesh⁻¹) 11 rfl rfl
                                              have qq15 := @Nat.le_of_ble_eq_true (Nat.succ 590000000) 600000000 rfl
                                              have qq16 := @Iff.mp _ (¬Tropic.Cmp qq3 qq8 (Slack 590000000) qq5) (@Iff.refl _) (Slack_gap qq15)
                                              have qq17 := Tropic.Mag.ofInv _ _ _ _ qq13 _ _ qq14 rfl (Tropic.Step.cmp_z _ _ _ _ qq16)
                                              have qq18 := Tropic.Mag.ofUnit _ _ qq8 _ (Tropic.Mag.negUnit _ _ _ qq17)
                                              have qq19 := Tropic.Mag.ofUnit _ _ qq8 _ (Tropic.Mag.negUnit _ _ _ qq11)
                                              let qq21 := Tropic.Step.two qq3
                                              have qq22 := Tropic.Mag.ofUnit _ _ (Scale.v z.h) _ (Tropic.Mag.negUnit _ _ _ qq11)
                                              have qq27 := Tropic.Mag.ofUnit _ _ (Scale.v z.h) _ qq11
                                              have qq29 := fun (qq20 : Tropic.Cmp qq3 qq21 (Tropic.Step.cost qq3 qq4) qq5) => have qq23 := (Tropic.Mag.plus _ _ _ _ qq22 _ (@Tropic.Mag.weak qq3 qq10 _ qq21 _ _
                                                (@Tropic.spot_intro qq3 qq10 0 _ 11 rfl rfl) qq5 _ (Tropic.spot_intro qq3 qq10 1 qq5 11 rfl rfl) qq20 (@Tropic.Step.cmp_link qq3 qq21 qq4 _ (@Tropic.Step.cost_lb qq3 qq4)
                                                (Tropic.Step.cmp_z _ _ _ _ qq6)) (@Tropic.Mag.twoMark qq3 _)) :); have qq24 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq3 qq10 0 _ 11 rfl rfl) _ qq23
                                                (@Tropic.checked qq3 qq10 _ 11 rfl rfl) :); have qq25 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq3 qq10 0 _ 11 rfl rfl) qq24 :); have qq26 := (Tropic.Mag.plus _ _ _ _ qq25 _
                                                (@Tropic.Mag.weak qq3 qq10 _ qq21 qq4 _ (Tropic.spot_intro qq3 qq10 2 qq4 11 rfl rfl) _ _ (@Tropic.spot_intro qq3 qq10 0 _ 11 rfl rfl) (@Tropic.Step.cost_lb qq3 qq4)
                                                (Tropic.Step.cmp_z _ _ _ _ qq6) (@Tropic.Mag.twoMark qq3 _)) :); have qq28 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq3 qq10 1 qq5 11 rfl rfl) _ _
                                                (Tropic.spot_intro qq3 qq10 2 qq4 11 rfl rfl) qq6 qq7 _ (Tropic.Mag.plus _ _ _ _ qq27 _ qq26) (@Tropic.checked qq3 qq10 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ qq28 :)
                                              have qq30 := Tropic.Mag.weak _ _ _ qq21 _ _ (@Tropic.spot_intro qq3 qq10 0 _ 11 rfl rfl) _ _ (Tropic.spot_intro qq3 qq10 2 qq4 11 rfl rfl) (Tropic.Step.cost_ub _ _ qq29)
                                                (@Tropic.Step.cmp_link qq3 qq21 qq4 _ (@Tropic.Step.cost_lb qq3 qq4) (Tropic.Step.cmp_z _ _ _ _ qq6)) (Tropic.Mag.twoMark qq3 qq8)
                                              have qq31 := Tropic.spot_intro qq3 qq10 3 (Scale.v (SlackS 600000000)) 11 rfl rfl
                                              have qq34 := Tropic.Lin.ofGood _ _ false qq4 true _ _ (@Tropic.spot_intro qq3 qq10 7 _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.eqSub qq3 qq4 _) gm)
                                              have qq38 := fun (qq32 : ¬Tropic.Cmp qq3 qq21 qq4 (Scale.v (SlackS 600000000))) => have qq33 := (Tropic.Lin.ofSmall _ _ false _ true _ _ qq31 qq32 :); have qq35 := (Tropic.Lin.plus _ _ _ _
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) qq33 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))) qq34 :); have qq36 := (Tropic.Lin.plus _ _ _ _ _
                                                (@Tropic.Lin.ofZero qq3 qq10 _ qq4 _ (@Tropic.Lin.radd qq3 qq10 _ _ (@Tropic.spot_intro qq3 qq10 7 _ 11 rfl rfl) _ _ qq31 qq4 _ (Tropic.spot_intro qq3 qq10 2 qq4 11 rfl rfl)
                                                (@Tropic.Op.subRow qq3 qq4 _))) _ qq35 :); (Tropic.Lin.finish qq3 qq10 false qq4 true (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro qq3 qq10 2 qq4 11 rfl rfl) (Tropic.Pack.plus
                                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                              (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                              (Nat.pow 11 7))))) qq36 0 (@Tropic.checked qq3 qq10 _ 11 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ qq6) :)
                                              have qq39 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq38) (Tropic.Step.cmp_z _ _ _ _ qq6)
                                              have qq40 := Tropic.Mag.weak _ _ _ _ _ _ qq31 _ _ (Tropic.spot_intro qq3 qq10 1 qq5 11 rfl rfl) (@And.left _ _ (@SlackS_cmp _)) qq39 (Tropic.Mag.rootMark qq3 qq8)
                                              have qq41 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq3 qq10 2 qq4 11 rfl rfl) _ _ qq31 (Classical.byContradiction qq38) (Tropic.Step.cmp_z _ _ _ _ qq6) (Tropic.Mag.twoMark qq3 qq8)
                                              have qq42 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq19 _ qq30) _ (Tropic.Mag.plus _ _ _ _ qq40 _ qq41)
                                              have qq43 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq3 qq10 0 _ 11 rfl rfl) _ qq42 (@Tropic.checked qq3 qq10 _ 11 rfl rfl)
                                              have qq44 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq3 qq10 1 qq5 11 rfl rfl) _ _ (Tropic.spot_intro qq3 qq10 6 qq9 11 rfl rfl) m qq7 qq43
                                              have qq46 := Tropic.Lin.ofZero _ _ true qq9 _ (@Tropic.Lin.rzNeg qq3 qq10 _ (@Tropic.Lin.radd qq3 qq10 _ _ (@Tropic.spot_intro qq3 qq10 8 _ 11 rfl rfl) qq9 _
                                                (Tropic.spot_intro qq3 qq10 6 qq9 11 rfl rfl) _ _ qq14 (@Tropic.Op.subRow qq3 _ qq9)))
                                              let qq54 := Tropic.Step.zero qq3
                                              have qq56 := fun (qq53 : Tropic.Good qq3 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good qq3 true true (Slot.t s)) (Tropic.Op.ltNot qq3 qq54 (Slot.t s)) (Slot.t_pos s)
                                                (Tropic.Step.of_zero qq3 (Slot.t s) true qq53)
                                              let qq58 := HB.ell (Slot.I s)
                                              have qq60 := fun (qq57 : Tropic.Good qq3 false false qq58) => @Iff.mp (0 < qq58) (¬Tropic.Good qq3 true true qq58) (Tropic.Op.ltNot qq3 qq54 qq58) (HB.ell_pos (Slot.I s))
                                                (Tropic.Step.of_zero qq3 qq58 true qq57)
                                              have qq63 := fun (qq61 : ¬Tropic.Good qq3 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good qq3 true true (Slot.t s)) (Tropic.Op.ltNot qq3 qq54 (Slot.t s)) (Slot.t_pos s)
                                                (Tropic.Step.sign_cover _ _ qq61)
                                              have qq66 := fun (qq64 : ¬Tropic.Good qq3 true false qq58) => @Iff.mp (0 < qq58) (¬Tropic.Good qq3 true true qq58) (Tropic.Op.ltNot qq3 qq54 qq58) (HB.ell_pos (Slot.I s))
                                                (Tropic.Step.sign_cover _ _ qq64)
                                              have qq67 := Tropic.Step.prod_sign qq3 (Slot.t s) qq58 qq9 rfl false false (Classical.byContradiction qq63) (Classical.byContradiction qq66)
                                              have qq69 := fun (qq52 : Tropic.Good qq3 true true qq9) => Tropic.Step.prod_nz qq3 (Slot.t s) qq58 qq9 rfl qq56 qq60 (Tropic.Step.sign_zero _ _ qq67 qq52)
                                              have qq72 := Tropic.Step.prod_nz qq3 (Slot.t s) qq58 qq9 rfl qq56 qq60
                                              have qq75 := Tropic.checked qq3 qq10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 5)))))
                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5))
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))))) 11 rfl rfl
                                              have qq77 := fun (qq1 : ¬quoteMesh⁻¹ ≤ Slot.mu s) => have qq49 := (fun (qq47 : ¬Tropic.Good qq3 true false (Tropic.Op.sub qq3 quoteMesh⁻¹ qq9)) => qq1 (@Iff.mpr _ _ (@Tropic.Op.leSub qq3 _ qq9)
                                                (@Tropic.Step.sign_cover qq3 _ qq47)) :); have qq50 := (Tropic.Lin.ofGood _ _ _ qq9 _ _ _ (@Tropic.spot_intro qq3 qq10 8 _ 11 rfl rfl) (Classical.byContradiction qq49) :); have qq71 := (fun
                                                (qq45 : ¬Tropic.Cmp qq3 qq21 qq9 quoteMesh⁻¹) => have qq51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Lin.ofSmall _ _ true _ true _ _ qq14 qq45)
                                                (Tropic.Pack.spot (Nat.pow 11 8)) qq50 :); (Tropic.Lin.finish qq3 qq10 true qq9 true (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.spot_intro qq3 qq10 6 qq9 11 rfl rfl) (Tropic.Pack.plus
                                                (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))))
                                                (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.spot (Nat.pow 11 8)))) (Tropic.Lin.plus _ _ _ _ _ qq46 _ qq51) 0
                                                (@Tropic.checked qq3 qq10 _ 11 rfl rfl) qq69 :) :); have qq73 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq3 qq10 6 qq9 11 rfl rfl) _ _ qq14 (Classical.byContradiction qq71) qq72
                                                (Tropic.Mag.twoMark qq3 qq8) :); have qq74 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq12 _ qq18) _ (Tropic.Mag.plus _ _ _ _ qq44 _ qq73) :);
                                                have qq76 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq3 qq10 1 qq5 11 rfl rfl) _ _ qq13 qq16 qq7 _ qq74 qq75 :); (Tropic.Mag.finish _ _ qq76 :)
                                              exact Classical.byContradiction qq77)
                                           | (set_option backward.isDefEq.respectTransparency false in
                                              let qq2 := ledge z
                                              have qq3 := And.left (@And.right _ _ (@And.right _ _ (@ledge_gaps z)))
                                              have qq4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                              let qq5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq4 }
                                              let qq6 := Scale.v (basic z)
                                              let qq7 := Tropic.Step.one qq5
                                              have qq8 := @Iff.mp _ (¬Tropic.Cmp qq5 qq6 qq2 qq7) (@Iff.refl _) qq3
                                              have qq9 := @Iff.mp _ (¬Tropic.Cmp qq5 (Scale.v (bigger z)) z.bar qq7) (@Iff.refl _) (@And.right _ _ (@gaps_bigger z))
                                              have qq10 := Tropic.Step.cmp_link qq5 (Scale.v z.r) z.bar qq7 (@And.right _ _ (@Settings.on_r _)) (Tropic.Step.cmp_z _ _ _ _ qq9)
                                              let qq12 := Tropic.Step.two qq5
                                              let qq13 := HB.ell (Slot.I s)
                                              let qq14 := Tropic.Op.sub qq5 qq7 qq13
                                              let qq15 := Tropic.Op.sub qq5 qq2 qq7
                                              have qq16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                              let qq17 := Scale.v (Params.d z)
                                              let qq18 := Tropic.Op.sub qq5 x qq2
                                              let qq19 : (Tropic.Basis qq5) := { base := 23, env := Tropic.fork qq5 7 (Tropic.fork qq5 3 (Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => qq7) fun h => qq2) (Tropic.fork qq5 2 (fun h => qq14)
                                                                                   fun h => qq13)) (Tropic.fork qq5 5 (Tropic.fork qq5 4 (fun h => qq15) fun h => Scale.v (Scale.of 2 Scale.instBot._proof_1)) (Tropic.fork qq5 6 (fun h => 2)
                                                                                   fun h => Tropic.Op.sub qq5 (Scale.v ⊥) 2))) (Tropic.fork qq5 11 (Tropic.fork qq5 9 (Tropic.fork qq5 8 (fun h => Scale.v ⊥) fun h => Tropic.Op.sub qq5
                                                (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))) (Tropic.fork qq5 10 (fun h => Tropic.Step.cost qq5 qq17) fun h => x)) (Tropic.fork qq5 13 (Tropic.fork qq5 12 (fun h => qq18)
                                                fun h => Tropic.Op.sub qq5 qq17 qq6) (Tropic.fork qq5 14 (fun h => qq6) (Tropic.fork qq5 15 (fun h => qq17) fun h => Tropic.Step.cost qq5 qq6)))) }
                                              have qq20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq5 qq19 2 qq14 23 rfl rfl) _ _ (Tropic.spot_intro qq5 qq19 3 qq13 23 rfl rfl) _ _ (Tropic.spot_intro qq5 qq19 0 qq7 23 rfl rfl)
                                                (Tropic.Op.subRow qq5 qq7 qq13)
                                              have qq21 := Tropic.Lin.ofZero _ _ true qq14 _ (Tropic.Lin.rzNeg _ _ _ qq20)
                                              have qq25 := fun (qq23 : ¬Tropic.Good qq5 true false qq13) => @Iff.mp (0 < qq13) (¬Tropic.Good qq5 true true qq13) (Tropic.Op.ltNot qq5 (Tropic.Step.zero qq5) qq13) (HB.ell_pos (Slot.I s))
                                                (Tropic.Step.sign_cover _ _ qq23)
                                              have qq26 := Tropic.Lin.ofGood _ _ _ qq14 _ _ _ (Tropic.spot_intro qq5 qq19 3 qq13 23 rfl rfl) (Classical.byContradiction qq25)
                                              have qq30 := fun (qq28 : Tropic.Good qq5 true true qq14) => @Iff.mp (qq13 < 1) _ (Tropic.Op.ltNot qq5 qq13 qq7) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub qq5 qq7 qq13) qq28)
                                              have qq32 := fun (qq11 : ¬Tropic.Cmp qq5 qq12 qq14 qq7) => have qq22 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq5 qq19 0 qq7 23 rfl rfl) qq11 :);
                                                have qq27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) qq22 (Tropic.Pack.spot (Nat.pow 23 3)) qq26 :);
                                                (Tropic.Lin.finish qq5 qq19 true qq14 true (Tropic.Pack.spot (Nat.pow 23 2)) (@Tropic.spot_intro qq5 _ 2 qq14 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Lin.plus _ _ _ _ _ qq21 _ qq27) 0 (@Tropic.checked qq5 qq19 _ 23 rfl rfl) qq30 :)
                                              have qq36 := fun (qq33 : Tropic.Good qq5 false false qq14) => have qq34 := (@Iff.mpr _ (Tropic.Good qq5 true true qq14) (Tropic.Op.leSub qq5 qq7 qq13) (Tropic.Step.of_zero _ _ true qq33) :);
                                                (@Iff.mp (qq13 < 1) _ (Tropic.Op.ltNot qq5 qq13 qq7) (Slot.ell_lt s) qq34 :)
                                              have qq37 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq19 2 qq14 23 rfl rfl) _ _ (Tropic.spot_intro qq5 qq19 0 qq7 23 rfl rfl) (Classical.byContradiction qq32) qq36
                                                (Tropic.Mag.twoMark qq5 qq6)
                                              have qq39 := Tropic.Lin.ofZero _ _ false qq2 _ (@Tropic.Lin.rzPlus qq5 qq19 _ (@Tropic.Lin.radd qq5 qq19 qq15 _ (@Tropic.spot_intro qq5 qq19 4 qq15 23 rfl rfl) qq7 _
                                                (Tropic.spot_intro qq5 qq19 0 qq7 23 rfl rfl) qq2 _ (Tropic.spot_intro qq5 qq19 1 qq2 23 rfl rfl) (@Tropic.Op.subRow qq5 qq2 qq7)) _ qq20)
                                              have qq41 := Tropic.spot_intro qq5 qq19 5 (Scale.v (Scale.of 2 Scale.instBot._proof_1)) 23 rfl rfl
                                              have qq43 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq5 qq19 _ (@Tropic.Lin.radd qq5 qq19 _ _ (@Tropic.spot_intro qq5 qq19 7 _ 23 rfl rfl) _ _
                                                (@Tropic.spot_intro qq5 qq19 6 _ 23 rfl rfl) _ _ (@Tropic.spot_intro qq5 qq19 8 _ 23 rfl rfl) (@Tropic.Op.subRow qq5 _ _))) _ (@Tropic.Lin.radd qq5 qq19 _ _
                                                (@Tropic.spot_intro qq5 qq19 9 _ 23 rfl rfl) _ _ qq41 _ _ (@Tropic.spot_intro qq5 qq19 8 _ 23 rfl rfl) (@Tropic.Op.subRow qq5 _ _))
                                              have qq44 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus qq5 qq19 _ (@Tropic.Lin.rscale qq5 qq19 _ _ (@Tropic.spot_intro qq5 qq19 6 _ 23 rfl rfl) qq7 _
                                                (Tropic.spot_intro qq5 qq19 0 qq7 23 rfl rfl) 1 2 (@Tropic.Op.castRow qq5 2)) _ (@Tropic.Lin.rzTimes qq5 qq19 _ (Tropic.Lin.rzNeg _ _ _ qq20) 2)) _ qq43
                                              have qq47 := fun (qq45 : ¬Tropic.Good qq5 true false qq14) => @Iff.mp (qq13 < 1) _ (Tropic.Op.ltNot qq5 qq13 qq7) (Slot.ell_lt s) (@Iff.mpr _ _ (Tropic.Op.leSub qq5 qq7 qq13)
                                                (@Tropic.Step.sign_cover qq5 qq14 qq45))
                                              have qq48 := Tropic.Lin.ofGood _ _ _ qq13 _ _ _ (Tropic.spot_intro qq5 qq19 2 qq14 23 rfl rfl) (Classical.byContradiction qq47)
                                              have qq49 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 2)) qq48 2
                                              have qq50 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq13 _ qq44) _ qq49
                                              have qq51 := Tropic.spot_intro qq5 qq19 7 (Tropic.Op.sub qq5 (Scale.v ⊥) 2) 23 rfl rfl
                                              have qq52 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub qq5 _ _) Scale.v_bot)
                                              have qq53 := Tropic.spot_intro qq5 qq19 9 (Tropic.Op.sub qq5 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))) 23 rfl rfl
                                              have qq54 := Tropic.Op.eqSub qq5 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))
                                              have qq55 := @Iff.mp _ (Tropic.Good qq5 false false (Tropic.Op.sub qq5 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1)))) qq54 rfl
                                              have qq56 := Tropic.Lin.ofGood _ _ _ qq13 _ _ _ qq53 (Tropic.Step.of_zero _ _ true qq55)
                                              have qq60 := fun (qq42 : ¬Tropic.Promo qq5 true qq13 (Scale.v (Scale.of 2 Scale.instBot._proof_1))) => have qq57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))
                                                (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq41 qq42) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) qq56 :); have qq58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 7))
                                                (Tropic.Lin.ofGood _ _ _ qq13 _ _ _ qq51 qq52) _ qq57 :); (Tropic.Lin.finish qq5 qq19 true qq13 true (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.spot_intro qq5 qq19 3 qq13 23 rfl rfl)
                                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                             (Nat.pow 23 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 0)) 2))) (Tropic.Pack.times (Tropic.Pack.swap
                                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap
                                                                                                             (Tropic.Pack.spot (Nat.pow 23 0))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                             (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))) (Tropic.Pack.plus
                                                                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                             (Nat.pow 23 8)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 2)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7))
                                                                                                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))))
                                                                                                             (Tropic.Lin.plus _ _ _ _ _ qq50 _ qq58) 1 (@Tropic.checked qq5 qq19 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot qq5
                                                (Tropic.Step.zero qq5) qq13) (HB.ell_pos (Slot.I s))) :)
                                              have qq61 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq60)
                                              have qq64 := fun (qq62 : Tropic.Good qq5 false false qq13) => @Iff.mp (0 < qq13) (¬Tropic.Good qq5 true true qq13) (Tropic.Op.ltNot qq5 (Tropic.Step.zero qq5) qq13) (HB.ell_pos (Slot.I s))
                                                (Tropic.Step.of_zero qq5 qq13 true qq62)
                                              have qq65 := Tropic.Mag.weak _ _ _ qq12 _ _ qq41 _ _ (Tropic.spot_intro qq5 qq19 0 qq7 23 rfl rfl) (@And.left _ _ (@Scale.v_of _ Scale.instBot._proof_1))
                                                (Tropic.Step.cmp_link _ qq12 _ _ qq61 qq64) (Tropic.Mag.twoMark qq5 qq6)
                                              have qq68 := fun (qq40 : Tropic.Cmp qq5 qq12 qq2 qq13) => have qq66 := (Tropic.Mag.plus _ _ _ _ qq65 _ (@Tropic.Mag.plus qq5 qq19 qq6 _ (@Tropic.Mag.weak qq5 qq19 qq6 qq12 qq13 _
                                                (Tropic.spot_intro qq5 qq19 3 qq13 23 rfl rfl) _ _ qq41 qq61 qq64 (Tropic.Mag.twoMark qq5 qq6)) _ (@Tropic.Mag.weak qq5 qq19 qq6 qq12 qq2 _ (Tropic.spot_intro qq5 qq19 1 qq2 23 rfl rfl) qq13 _
                                                (Tropic.spot_intro qq5 qq19 3 qq13 23 rfl rfl) qq40 (@Tropic.Step.cmp_z qq5 qq6 qq2 qq7 qq8) (Tropic.Mag.twoMark qq5 qq6))) :); have qq67 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                (Tropic.spot_intro qq5 qq19 0 qq7 23 rfl rfl) _ _ (Tropic.spot_intro qq5 qq19 1 qq2 23 rfl rfl) qq8 qq10 _ qq66 (@Tropic.checked qq5 qq19 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ qq67 :)
                                              have qq69 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro qq5 qq19 3 qq13 23 rfl rfl) qq68
                                              have qq70 := Tropic.Lin.plus _ _ _ _ _ qq39 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) qq69
                                              have qq73 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq5 qq19 _ (@Tropic.Lin.radd qq5 qq19 qq15 _ (Tropic.spot_intro qq5 qq19 4 qq15 23 rfl rfl) qq7 _
                                                (Tropic.spot_intro qq5 qq19 0 qq7 23 rfl rfl) qq2 _ (Tropic.spot_intro qq5 qq19 1 qq2 23 rfl rfl) (@Tropic.Op.subRow qq5 qq2 qq7))) _ (Tropic.Lin.rzNeg _ _ _ qq20)
                                              have qq74 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq5 qq19 _ (@Tropic.Lin.radd qq5 qq19 qq18 _ (Tropic.spot_intro qq5 qq19 12 qq18 23 rfl rfl) qq2 _
                                                (Tropic.spot_intro qq5 qq19 1 qq2 23 rfl rfl) x _ (Tropic.spot_intro qq5 qq19 11 x 23 rfl rfl) (@Tropic.Op.subRow qq5 x qq2))) _ qq73
                                              have qq77 := Tropic.Lin.ofGood _ _ _ qq18 _ _ _ (Tropic.spot_intro qq5 qq19 3 qq13 23 rfl rfl) (Classical.byContradiction qq25)
                                              have qq80 := fun (qq78 : ¬Tropic.Good qq5 true false qq15) => @Iff.mp (1 < qq2) _ (Tropic.Op.ltNot qq5 qq7 qq2) (@And.left _ _ (@ledge_gaps z)) (@Iff.mpr _ _ (@Tropic.Op.leSub qq5 qq2 qq7)
                                                (@Tropic.Step.sign_cover qq5 qq15 qq78))
                                              have qq81 := Tropic.Lin.ofGood _ _ _ qq18 _ _ _ (Tropic.spot_intro qq5 qq19 4 qq15 23 rfl rfl) (Classical.byContradiction qq80)
                                              have qq82 := Tropic.Lin.ofGood _ _ _ qq18 _ _ _ (Tropic.spot_intro qq5 qq19 2 qq14 23 rfl rfl) (Classical.byContradiction qq47)
                                              have qq83 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 4)) qq81 (Tropic.Pack.spot (Nat.pow 23 2)) qq82
                                              have qq84 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 3)) qq77 _ qq83
                                              have qq94 := Tropic.spot_intro qq5 qq19 10 (Tropic.Step.cost qq5 qq17) 23 rfl rfl
                                              have qq96 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq5 qq19 0 qq7 23 rfl rfl)
                                              have qq97 := Tropic.Mag.ofUnit _ _ qq6 _ (Tropic.Mag.negUnit _ _ _ qq96)
                                              have qq98 := @Iff.mp _ (¬Tropic.Cmp qq5 (floorWide z) qq17 qq7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide z)))
                                              have qq99 := Tropic.Step.cmp_link _ qq12 _ _ (Tropic.Step.cost_lb qq5 qq17) (Tropic.Step.cmp_z _ _ _ _ qq98)
                                              have qq105 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq5 qq19 _ (@Tropic.Lin.radd qq5 qq19 qq18 _ (Tropic.spot_intro qq5 qq19 12 qq18 23 rfl rfl) qq2 _
                                                (Tropic.spot_intro qq5 qq19 1 qq2 23 rfl rfl) x _ (Tropic.spot_intro qq5 qq19 11 x 23 rfl rfl) (@Tropic.Op.subRow qq5 x qq2))) _ (@Tropic.Lin.rzNeg qq5 qq19 _ (@Tropic.Lin.radd qq5 qq19 qq15 _
                                                (Tropic.spot_intro qq5 qq19 4 qq15 23 rfl rfl) qq7 _ (Tropic.spot_intro qq5 qq19 0 qq7 23 rfl rfl) qq2 _ (Tropic.spot_intro qq5 qq19 1 qq2 23 rfl rfl) (@Tropic.Op.subRow qq5 qq2 qq7)))
                                              have qq108 := fun (qq106 : ¬Tropic.Good qq5 true false qq7) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ qq106)
                                              have qq109 := Tropic.Lin.ofGood _ _ _ qq15 _ _ _ (Tropic.spot_intro qq5 qq19 0 qq7 23 rfl rfl) (Classical.byContradiction qq108)
                                              have qq110 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq15 _ qq105) (Tropic.Pack.spot (Nat.pow 23 0)) qq109
                                              have qq119 := fun (qq117 : Tropic.Good qq5 true true qq15) => @Iff.mp (1 < qq2) _ (Tropic.Op.ltNot qq5 qq7 qq2) (@And.left _ _ (@ledge_gaps z)) (@Iff.mpr _ _
                                                (@Tropic.Op.leSub qq5 qq2 qq7) qq117)
                                              have qq125 := fun (qq122 : Tropic.Good qq5 false false qq15) => have qq123 := (@Iff.mpr _ (Tropic.Good qq5 true true qq15) (Tropic.Op.leSub qq5 qq2 qq7) (Tropic.Step.of_zero _ _ true qq122) :);
                                                (@Iff.mp (1 < qq2) _ (Tropic.Op.ltNot qq5 qq7 qq2) (And.left (ledge_gaps z)) qq123 :)
                                              have qq131 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq5 qq19 16 _ 23 rfl rfl) (Tropic.Mag.rootMark qq5 qq6)
                                              have qq132 := @Iff.mp _ (¬Tropic.Cmp qq5 (Scale.v z.u) qq6 qq7) (@Iff.refl _) (@And.left _ _ (@gaps_basic z))
                                              have qq133 := Tropic.Mag.weak _ _ _ qq12 _ _ (Tropic.spot_intro qq5 qq19 14 qq6 23 rfl rfl) _ _ (@Tropic.spot_intro qq5 qq19 16 _ 23 rfl rfl) (Tropic.Step.cost_lb qq5 qq6)
                                                (Tropic.Step.cmp_z _ _ _ _ qq132) (Tropic.Mag.twoMark qq5 qq6)
                                              have qq135 := Tropic.Lin.ofZero _ _ false qq17 _ (@Tropic.Lin.rzNeg qq5 qq19 _ (@Tropic.Lin.radd qq5 qq19 _ _ (@Tropic.spot_intro qq5 qq19 13 _ 23 rfl rfl) qq6 _
                                                (Tropic.spot_intro qq5 qq19 14 qq6 23 rfl rfl) qq17 _ (Tropic.spot_intro qq5 qq19 15 qq17 23 rfl rfl) (@Tropic.Op.subRow qq5 qq17 qq6)))
                                              have qq137 := Tropic.spot_intro qq5 qq19 13 (Tropic.Op.sub qq5 qq17 qq6) 23 rfl rfl
                                              have qq138 := @Iff.mp _ (Tropic.Good qq5 false false (Tropic.Op.sub qq5 qq17 qq6)) (Tropic.Op.eqSub qq5 qq17 qq6) d
                                              have qq141 := fun (qq134 : ¬Tropic.Cmp qq5 qq12 qq17 qq6) => have qq136 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq5 qq19 14 qq6 23 rfl rfl) qq134 :);
                                                have qq139 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 14)) qq136 (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Lin.ofGood _ _ _ qq17 _ _ _ qq137 qq138) :);
                                                (Tropic.Lin.finish qq5 qq19 false qq17 false (Tropic.Pack.spot (Nat.pow 23 15)) (Tropic.spot_intro qq5 qq19 15 qq17 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 23 14)) (Tropic.Pack.spot (Nat.pow 23 13)))) (Tropic.Lin.plus _ _ _ _ _ qq135 _ qq139) 0 (@Tropic.checked qq5 qq19 _ 23 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ qq98) :)
                                              have qq142 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq19 15 qq17 23 rfl rfl) _ _ (Tropic.spot_intro qq5 qq19 14 qq6 23 rfl rfl) (Classical.byContradiction qq141)
                                                (Tropic.Step.cmp_z _ _ _ _ qq98) (Tropic.Mag.twoMark qq5 qq6)
                                              have qq156 := fun (qq1 : ¬x ≤ qq2) => have qq87 := (fun (qq85 : Tropic.Good qq5 true true qq18) => qq1 (@Iff.mpr _ _ (@Tropic.Op.leSub qq5 x qq2) qq85) :); have qq89 := (fun
                                                (qq72 : ¬Tropic.Cmp qq5 qq12 qq18 x) => have qq75 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq5 qq19 11 x 23 rfl rfl) qq72 :); have qq76 := (Tropic.Lin.plus _ _ _ _ _
                                                (Tropic.Lin.ofZero _ _ true qq18 _ qq74) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))) qq75 :); (Tropic.Lin.finish qq5 qq19 true qq18 true (Tropic.Pack.spot (Nat.pow 23 12))
                                                (Tropic.spot_intro qq5 qq19 12 qq18 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12))
                                                (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11)))) (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Lin.plus _ _ _ _ _ qq76 _ qq84) 0
                                                (@Tropic.checked qq5 qq19 _ 23 rfl rfl) qq87 :) :); have qq92 := (fun (qq90 : Tropic.Good qq5 false false qq18) => have qq91 := (@Iff.mpr _ (Tropic.Good qq5 true true qq18)
                                                (Tropic.Op.leSub qq5 x qq2) (Tropic.Step.of_zero _ _ true qq90) :); (qq1 qq91 :) :); have qq93 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq89) qq92 :); have qq114 := (fun
                                                (qq112 : ¬Tropic.Good qq5 true false qq18) => qq1 (@Iff.mpr _ _ (Tropic.Op.leSub qq5 x qq2) (@Tropic.Step.sign_cover qq5 qq18 qq112)) :); have qq115 := (Tropic.Lin.ofGood _ _ _ qq15 _ _ _
                                                (Tropic.spot_intro qq5 qq19 12 qq18 23 rfl rfl) (Classical.byContradiction qq114) :); have qq121 := (fun (qq104 : ¬Tropic.Cmp qq5 qq12 qq15 x) =>
                                                have qq111 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq5 qq19 11 x 23 rfl rfl) qq104 :); have qq116 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 23 11))) qq111 (Tropic.Pack.spot (Nat.pow 23 12)) qq115 :); (Tropic.Lin.finish qq5 qq19 true qq15 true (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.spot_intro qq5 qq19 4 qq15 23 rfl rfl)
                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 1)))
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 0)))
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))))) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.spot
                                                (Nat.pow 23 12)))) (Tropic.Lin.plus _ _ _ _ _ qq110 _ qq116) 0 (@Tropic.checked qq5 qq19 _ 23 rfl rfl) qq119 :) :); have qq126 := (Tropic.Mag.weak _ _ _ _ _ _
                                                (Tropic.spot_intro qq5 qq19 4 qq15 23 rfl rfl) _ _ (Tropic.spot_intro qq5 qq19 11 x 23 rfl rfl) (Classical.byContradiction qq121) qq125 (Tropic.Mag.twoMark qq5 qq6) :); have qq148 := (fun
                                                (qq71 : Tropic.Cmp qq5 qq12 qq2 qq15) => have qq103 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq19 1 qq2 23 rfl rfl) _ _ (Tropic.spot_intro qq5 qq19 4 qq15 23 rfl rfl) qq71
                                                (Tropic.Step.cmp_z _ _ _ _ qq8) (Tropic.Mag.twoMark qq5 qq6) :); have qq129 := (fun (qq95 : Tropic.Cmp qq5 qq12 (Tropic.Step.cost qq5 qq17) qq7) =>
                                                have qq100 := (Tropic.Mag.weak _ _ _ _ _ _ qq94 _ _ (Tropic.spot_intro qq5 qq19 0 qq7 23 rfl rfl) qq95 qq99 (Tropic.Mag.twoMark qq5 qq6) :);
                                                have qq101 := (Tropic.Mag.forceMark _ _ _ _ _ qq94 _ (Tropic.Mag.plus _ _ _ _ qq97 _ qq100) (@Tropic.checked qq5 qq19 _ 23 rfl rfl) :); have qq102 := (Tropic.Mag.weak _ _ _ _ _ _
                                                (Tropic.spot_intro qq5 qq19 11 x 23 rfl rfl) _ _ (Tropic.spot_intro qq5 qq19 0 qq7 23 rfl rfl) (And.right (And.left hx)) qq93 qq101 :); have qq127 := (Tropic.Mag.plus _ _ _ _ qq102 _
                                                (Tropic.Mag.plus _ _ _ _ qq103 _ qq126) :); have qq128 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq5 qq19 0 qq7 23 rfl rfl) _ _
                                                (Tropic.spot_intro qq5 qq19 1 qq2 23 rfl rfl) qq8 qq10 _ qq127 (@Tropic.checked qq5 qq19 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ qq128 :) :);
                                                have qq130 := (Tropic.Mag.weak _ _ _ qq12 _ _ qq94 _ _ (Tropic.spot_intro qq5 qq19 15 qq17 23 rfl rfl) (Tropic.Step.cost_ub _ _ qq129) qq99 (Tropic.Mag.twoMark qq5 qq6) :);
                                                have qq143 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq130 _ qq131) _ (Tropic.Mag.plus _ _ _ _ qq133 _ qq142) :); have qq144 := (Tropic.Mag.forceMark _ _ _ _ _ qq94 _ qq143
                                                (@Tropic.checked qq5 qq19 _ 23 rfl rfl) :); have qq145 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq19 11 x 23 rfl rfl) _ _ (Tropic.spot_intro qq5 qq19 0 qq7 23 rfl rfl) (And.right
                                                (And.left hx)) qq93 qq144 :); have qq146 := (Tropic.Mag.plus _ _ _ _ qq145 _ (Tropic.Mag.plus _ _ _ _ qq103 _ qq126) :); have qq147 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                (Tropic.spot_intro qq5 qq19 0 qq7 23 rfl rfl) _ _ (Tropic.spot_intro qq5 qq19 1 qq2 23 rfl rfl) qq8 qq10 _ qq146 (@Tropic.checked qq5 qq19 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ qq147 :) :);
                                                have qq149 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro qq5 qq19 4 qq15 23 rfl rfl) qq148 :); have qq153 := (fun (qq38 : ¬Tropic.Cmp qq5 qq12 qq2 qq14) =>
                                                have qq150 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro qq5 qq19 2 qq14 23 rfl rfl) qq38 :); have qq151 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 23 4))) qq149 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) qq150 :); (Tropic.Lin.finish qq5 qq19 false qq2 true (Tropic.Pack.spot (Nat.pow 23 1))
                                                (Tropic.spot_intro qq5 qq19 1 qq2 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot
                                                (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 3)))
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Lin.plus _ _ _ _ _ qq70 _ qq151) 0 (@Tropic.checked qq5 qq19 _ 23 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ qq8) :) :);
                                                have qq154 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq19 1 qq2 23 rfl rfl) _ _ (Tropic.spot_intro qq5 qq19 2 qq14 23 rfl rfl) (Classical.byContradiction qq153)
                                                (Tropic.Step.cmp_z _ _ _ _ qq8) (Tropic.Mag.twoMark qq5 qq6) :); have qq155 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 23 rfl rfl) _ _
                                                (@Tropic.spot_intro _ _ 1 qq2 23 rfl rfl) qq8 qq10 _ (Tropic.Mag.plus _ _ _ _ qq37 _ qq154) (@Tropic.checked qq5 qq19 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ qq155 :)
                                              exact Classical.byContradiction qq156)
                                           | (set_option backward.isDefEq.respectTransparency false in
                                              have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
                                              let qq3 := quoteMesh⁻¹
                                              have qq4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                              let qq5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq4 }
                                              have qq6 := Tropic.Op.scaleMul qq5 8 qq3 (8 * qq3) 1 8 rfl (Tropic.Op.castRow qq5 8)
                                              have qq7 := Tropic.spot_intro qq5 ({ base := 29, env := Tropic.fork qq5 2 (Tropic.fork qq5 0 (fun h => 8 * qq3) (Tropic.fork qq5 1 (fun h => qq3) fun h => y)) (Tropic.fork qq5 4
                                                (Tropic.fork qq5 3 (fun h => y + 8 * qq3) fun h => Tropic.Op.sub qq5 (floorWide z) (y + 8 * qq3)) (Tropic.fork qq5 5 (fun h => floorWide z) fun h => Tropic.Op.sub qq5 (floorWide z) y)) }) 0
                                                (8 * qq3) 29 rfl rfl
                                              have qq8 := Tropic.spot_intro qq5 ({ base := 29, env := Tropic.fork qq5 2 (Tropic.fork qq5 0 (fun h => 8 * qq3) (Tropic.fork qq5 1 (fun h => qq3) fun h => y)) (Tropic.fork qq5 4
                                                (Tropic.fork qq5 3 (fun h => y + 8 * qq3) fun h => Tropic.Op.sub qq5 (floorWide z) (y + 8 * qq3)) (Tropic.fork qq5 5 (fun h => floorWide z) fun h => Tropic.Op.sub qq5
                                                (floorWide z) y)) }) 1 qq3 29 rfl rfl
                                              have qq9 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd qq5 _ y _ (@Tropic.spot_intro qq5 _ 2 y 29 rfl rfl) _ _ qq7 _ _ (@Tropic.spot_intro qq5 _ 3 _ 29 rfl rfl) rfl)
                                              have qq10 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rscale _ _ _ _ qq7 _ _ qq8 _ _ qq6) _ qq9
                                              have qq11 := Tropic.spot_intro qq5 ({ base := 29, env := Tropic.fork qq5 2 (Tropic.fork qq5 0 (fun h => 8 * qq3) (Tropic.fork qq5 1 (fun h => qq3) fun h => y)) (Tropic.fork qq5 4
                                                (Tropic.fork qq5 3 (fun h => y + 8 * qq3) fun h => Tropic.Op.sub qq5 (floorWide z) (y + 8 * qq3)) (Tropic.fork qq5 5 (fun h => floorWide z) fun h => Tropic.Op.sub qq5 (floorWide z) y)) }) 4
                                                (Tropic.Op.sub qq5 (floorWide z) (y + 8 * qq3)) 29 rfl rfl
                                              have qq12 := Tropic.spot_intro qq5 ({ base := 29, env := Tropic.fork qq5 2 (Tropic.fork qq5 0 (fun h => 8 * qq3) (Tropic.fork qq5 1 (fun h => qq3) fun h => y)) (Tropic.fork qq5 4
                                                (Tropic.fork qq5 3 (fun h => y + 8 * qq3) fun h => Tropic.Op.sub qq5 (floorWide z) (y + 8 * qq3)) (Tropic.fork qq5 5 (fun h => floorWide z) fun h => Tropic.Op.sub qq5 (floorWide z) y)) }) 3
                                                (y + 8 * qq3) 29 rfl rfl
                                              have qq13 := Tropic.spot_intro qq5 ({ base := 29, env := Tropic.fork qq5 2 (Tropic.fork qq5 0 (fun h => 8 * qq3) (Tropic.fork qq5 1 (fun h => qq3) fun h => y)) (Tropic.fork qq5 4
                                                (Tropic.fork qq5 3 (fun h => y + 8 * qq3) fun h => Tropic.Op.sub qq5 (floorWide z) (y + 8 * qq3)) (Tropic.fork qq5 5 (fun h => floorWide z) fun h => Tropic.Op.sub qq5 (floorWide z) y)) }) 5
                                                (floorWide z) 29 rfl rfl
                                              have qq14 := Tropic.Lin.radd _ _ _ _ qq11 _ _ qq12 _ _ qq13 (Tropic.Op.subRow qq5 (floorWide z) (y + 8 * qq3))
                                              have qq15 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro qq5 _ 6 _ 29 rfl rfl) _ _ (@Tropic.spot_intro qq5 _ 2 y 29 rfl rfl) _ _ qq13 (Tropic.Op.subRow qq5 (floorWide z) y)
                                              have qq16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq14) _ qq15
                                              have qq17 := Tropic.Lin.ofZero _ _ true qq3 _ (Tropic.Lin.rzPlus _ _ _ qq10 _ qq16)
                                              have qq22 := Tropic.spot_intro qq5 ({ base := 29, env := Tropic.fork qq5 2 (Tropic.fork qq5 0 (fun h => 8 * qq3) (Tropic.fork qq5 1 (fun h => qq3) fun h => y)) (Tropic.fork qq5 4
                                                (Tropic.fork qq5 3 (fun h => y + 8 * qq3) fun h => Tropic.Op.sub qq5 (floorWide z) (y + 8 * qq3)) (Tropic.fork qq5 5 (fun h => floorWide z) fun h => Tropic.Op.sub qq5 (floorWide z) y)) }) 6
                                                (Tropic.Op.sub qq5 (floorWide z) y) 29 rfl rfl
                                              have qq23 := @Iff.mp _ (Tropic.Good qq5 true true (Tropic.Op.sub qq5 (floorWide z) y)) (Tropic.Op.leSub qq5 (floorWide z) y) (And.right hy)
                                              have qq26 := Tropic.Op.ltNot qq5 (Tropic.Step.zero qq5) (Slack 590000000)
                                              have qq28 := fun (qq25 : Tropic.Good qq5 true true qq3) => @Iff.mp (0 < Slack 590000000) (¬Tropic.Good qq5 true true (Slack 590000000)) qq26 (@And.left _ _ (@Slack_growth _)) (@Iff.mp _ _
                                                (@Tropic.Step.inv_good qq5 _ qq3 rfl _ _) qq25)
                                              have qq29 := Tropic.checked qq5 ({ base := 29, env := Tropic.fork qq5 2 (Tropic.fork qq5 0 (fun h => 8 * qq3) (Tropic.fork qq5 1 (fun h => qq3) fun h => y)) (Tropic.fork qq5 4 (Tropic.fork qq5 3
                                                (fun h => y + 8 * qq3) fun h => Tropic.Op.sub qq5 (floorWide z) (y + 8 * qq3)) (Tropic.fork qq5 5 (fun h => floorWide z) fun h => Tropic.Op.sub qq5 (floorWide z) y)) }) (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                (Nat.pow 29 1)) 8))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 29 3)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.spot (Nat.pow 29 3))) (Tropic.Pack.swap
                                                (Tropic.Pack.spot (Nat.pow 29 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.Pack.spot (Nat.pow 29 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 29 5)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap
                                                (Tropic.Pack.spot (Nat.pow 29 1))) 8))) 29 rfl rfl
                                              have qq31 := fun (qq1 : ¬floorWide z ≤ y + 8 * qq3) => have qq20 := (fun (qq18 : ¬Tropic.Good qq5 true false (Tropic.Op.sub qq5 (floorWide z) (y + 8 * qq3))) => qq1 (@Iff.mpr _ _
                                                (@Tropic.Op.leSub qq5 _ _) (@Tropic.Step.sign_cover qq5 _ qq18)) :); have qq21 := (Tropic.Lin.ofGood _ _ _ qq3 _ _ _ qq11 (Classical.byContradiction qq20) :);
                                                have qq24 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 4)) qq21 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Lin.ofGood _ _ _ qq3 _ _ _ qq22 qq23) :);
                                                (Tropic.Lin.finish qq5 ({ base := 29, env := Tropic.fork qq5 2 (Tropic.fork qq5 0 (fun h => 8 * qq3) (Tropic.fork qq5 1 (fun h => qq3) fun h => y)) (Tropic.fork qq5 4 (Tropic.fork qq5 3
                                                   (fun h => y + 8 * qq3) fun h => Tropic.Op.sub qq5 (floorWide z) (y + 8 * qq3)) (Tropic.fork qq5 5 (fun h => floorWide z) fun h => Tropic.Op.sub qq5 (floorWide z) y)) }) true qq3 true
                                                   (Tropic.Pack.spot (Nat.pow 29 1)) qq8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 0)) 1) (Tropic.Pack.swap
                                                   (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 1)) 8))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.Pack.spot (Nat.pow 29 0)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.spot
                                                   (Nat.pow 29 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.Pack.spot (Nat.pow 29 2)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6)))))
                                                   (Tropic.Lin.plus _ _ _ _ _ qq17 _ qq24) 7 qq29 qq28 :)
                                              exact Classical.byContradiction qq31)
                                           | (set_option backward.isDefEq.respectTransparency false in
                                              have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
                                              let qq3 := ledge z
                                              have qq4 := And.left (@And.right _ _ (@And.right _ _ (@ledge_gaps z)))
                                              have qq5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                              let qq6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq5 }
                                              let qq7 := Scale.v (basic z)
                                              let qq8 := Tropic.Step.one qq6
                                              have qq9 := @Iff.mp _ (¬Tropic.Cmp qq6 qq7 qq3 qq8) (@Iff.refl _) qq4
                                              have qq10 := @Iff.mp _ (¬Tropic.Cmp qq6 (Scale.v (bigger z)) z.bar qq8) (@Iff.refl _) (@And.right _ _ (@gaps_bigger z))
                                              have qq11 := Tropic.Step.cmp_link qq6 (Scale.v z.r) z.bar qq8 (@And.right _ _ (@Settings.on_r _)) (Tropic.Step.cmp_z _ _ _ _ qq10)
                                              let qq13 := Tropic.Step.two qq6
                                              let qq14 := HB.ell (Slot.I s)
                                              let qq15 := Tropic.Op.sub qq6 qq8 qq14
                                              let qq16 := Tropic.Op.sub qq6 qq3 qq8
                                              have qq17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                              let qq18 := floorWide z
                                              let qq19 := Tropic.Op.sub qq6 qq18 qq8
                                              let qq20 := Tropic.Op.sub qq6 qq18 y
                                              let qq21 := Scale.v (Params.d z)
                                              let qq22 : (Tropic.Basis qq6) := { base := 37, env := Tropic.fork qq6 11 (Tropic.fork qq6 5 (Tropic.fork qq6 2 (Tropic.fork qq6 0 (fun h => qq8) (Tropic.fork qq6 1 (fun h => qq3) fun h => qq15))
                                                                                   (Tropic.fork qq6 3 (fun h => qq14) (Tropic.fork qq6 4 (fun h => qq16) fun h => Scale.v (Scale.of 2 Scale.instBot._proof_1)))) (Tropic.fork qq6 8
                                                                                   (Tropic.fork qq6 6 (fun h => 2) (Tropic.fork qq6 7 (fun h => Tropic.Op.sub qq6 (Scale.v ⊥) 2) fun h => Scale.v ⊥)) (Tropic.fork qq6 9 (fun h =>
                                                                                   Tropic.Op.sub qq6 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))) (Tropic.fork qq6 10 (fun h => Slack 590000000) fun h => quoteMesh⁻¹))))
                                                                                   (Tropic.fork qq6 17 (Tropic.fork qq6 14 (Tropic.fork qq6 12 (fun h => qq19) (Tropic.fork qq6 13 (fun h => qq18) fun h => Tropic.Step.cost qq6 qq18))
                                                (Tropic.fork qq6 15 (fun h => qq7) (Tropic.fork qq6 16 (fun h => Tropic.Step.cost qq6 qq7) fun h => 8 * quoteMesh⁻¹))) (Tropic.fork qq6 20 (Tropic.fork qq6 18 (fun h => y) (Tropic.fork qq6 19
                                                (fun h => y + 8 * quoteMesh⁻¹) fun h => Tropic.Op.sub qq6 (y + 8 * quoteMesh⁻¹) qq3)) (Tropic.fork qq6 22 (Tropic.fork qq6 21 (fun h => qq20) fun h => Tropic.Step.cost qq6 qq21)
                                                (Tropic.fork qq6 23 (fun h => Tropic.Op.sub qq6 qq21 qq7) fun h => qq21)))) }
                                              have qq23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq6 qq22 2 qq15 37 rfl rfl) _ _ (Tropic.spot_intro qq6 qq22 3 qq14 37 rfl rfl) _ _ (Tropic.spot_intro qq6 qq22 0 qq8 37 rfl rfl)
                                                (Tropic.Op.subRow qq6 qq8 qq14)
                                              have qq24 := Tropic.Lin.ofZero _ _ true qq15 _ (Tropic.Lin.rzNeg _ _ _ qq23)
                                              have qq28 := fun (qq26 : ¬Tropic.Good qq6 true false qq14) => @Iff.mp (0 < qq14) (¬Tropic.Good qq6 true true qq14) (Tropic.Op.ltNot qq6 (Tropic.Step.zero qq6) qq14) (HB.ell_pos (Slot.I s))
                                                (Tropic.Step.sign_cover _ _ qq26)
                                              have qq29 := Tropic.Lin.ofGood _ _ _ qq15 _ _ _ (Tropic.spot_intro qq6 qq22 3 qq14 37 rfl rfl) (Classical.byContradiction qq28)
                                              have qq33 := fun (qq31 : Tropic.Good qq6 true true qq15) => @Iff.mp (qq14 < 1) _ (Tropic.Op.ltNot qq6 qq14 qq8) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub qq6 qq8 qq14) qq31)
                                              have qq35 := fun (qq12 : ¬Tropic.Cmp qq6 qq13 qq15 qq8) => have qq25 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq6 qq22 0 qq8 37 rfl rfl) qq12 :);
                                                have qq30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0))) qq25 (Tropic.Pack.spot (Nat.pow 37 3)) qq29 :);
                                                (Tropic.Lin.finish qq6 qq22 true qq15 true (Tropic.Pack.spot (Nat.pow 37 2)) (@Tropic.spot_intro qq6 _ 2 qq15 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 2)) (Tropic.Pack.spot (Nat.pow 37 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 37 0))) (Tropic.Pack.spot (Nat.pow 37 3)))) (Tropic.Lin.plus _ _ _ _ _ qq24 _ qq30) 0 (@Tropic.checked qq6 qq22 _ 37 rfl rfl) qq33 :)
                                              have qq39 := fun (qq36 : Tropic.Good qq6 false false qq15) => have qq37 := (@Iff.mpr _ (Tropic.Good qq6 true true qq15) (Tropic.Op.leSub qq6 qq8 qq14) (Tropic.Step.of_zero _ _ true qq36) :);
                                                (@Iff.mp (qq14 < 1) _ (Tropic.Op.ltNot qq6 qq14 qq8) (Slot.ell_lt s) qq37 :)
                                              have qq40 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq22 2 qq15 37 rfl rfl) _ _ (Tropic.spot_intro qq6 qq22 0 qq8 37 rfl rfl) (Classical.byContradiction qq35) qq39
                                                (Tropic.Mag.twoMark qq6 qq7)
                                              have qq42 := Tropic.Lin.ofZero _ _ false qq3 _ (@Tropic.Lin.rzPlus qq6 qq22 _ (@Tropic.Lin.radd qq6 qq22 qq16 _ (@Tropic.spot_intro qq6 qq22 4 qq16 37 rfl rfl) qq8 _
                                                (Tropic.spot_intro qq6 qq22 0 qq8 37 rfl rfl) qq3 _ (Tropic.spot_intro qq6 qq22 1 qq3 37 rfl rfl) (@Tropic.Op.subRow qq6 qq3 qq8)) _ qq23)
                                              have qq44 := Tropic.spot_intro qq6 qq22 5 (Scale.v (Scale.of 2 Scale.instBot._proof_1)) 37 rfl rfl
                                              have qq46 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq6 qq22 _ (@Tropic.Lin.radd qq6 qq22 _ _ (@Tropic.spot_intro qq6 qq22 7 _ 37 rfl rfl) _ _
                                                (@Tropic.spot_intro qq6 qq22 6 _ 37 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq22 8 _ 37 rfl rfl) (@Tropic.Op.subRow qq6 _ _))) _ (@Tropic.Lin.radd qq6 qq22 _ _
                                                (@Tropic.spot_intro qq6 qq22 9 _ 37 rfl rfl) _ _ qq44 _ _ (@Tropic.spot_intro qq6 qq22 8 _ 37 rfl rfl) (@Tropic.Op.subRow qq6 _ _))
                                              have qq47 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus qq6 qq22 _ (@Tropic.Lin.rscale qq6 qq22 _ _ (@Tropic.spot_intro qq6 qq22 6 _ 37 rfl rfl) qq8 _
                                                (Tropic.spot_intro qq6 qq22 0 qq8 37 rfl rfl) 1 2 (@Tropic.Op.castRow qq6 2)) _ (@Tropic.Lin.rzTimes qq6 qq22 _ (Tropic.Lin.rzNeg _ _ _ qq23) 2)) _ qq46
                                              have qq50 := fun (qq48 : ¬Tropic.Good qq6 true false qq15) => @Iff.mp (qq14 < 1) _ (Tropic.Op.ltNot qq6 qq14 qq8) (Slot.ell_lt s) (@Iff.mpr _ _ (Tropic.Op.leSub qq6 qq8 qq14)
                                                (@Tropic.Step.sign_cover qq6 qq15 qq48))
                                              have qq51 := Tropic.Lin.ofGood _ _ _ qq14 _ _ _ (Tropic.spot_intro qq6 qq22 2 qq15 37 rfl rfl) (Classical.byContradiction qq50)
                                              have qq52 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 2)) qq51 2
                                              have qq53 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq14 _ qq47) _ qq52
                                              have qq54 := Tropic.spot_intro qq6 qq22 7 (Tropic.Op.sub qq6 (Scale.v ⊥) 2) 37 rfl rfl
                                              have qq55 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub qq6 _ _) Scale.v_bot)
                                              have qq56 := Tropic.spot_intro qq6 qq22 9 (Tropic.Op.sub qq6 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))) 37 rfl rfl
                                              have qq57 := Tropic.Op.eqSub qq6 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))
                                              have qq58 := @Iff.mp _ (Tropic.Good qq6 false false (Tropic.Op.sub qq6 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1)))) qq57 rfl
                                              have qq59 := Tropic.Lin.ofGood _ _ _ qq14 _ _ _ qq56 (Tropic.Step.of_zero _ _ true qq58)
                                              have qq63 := fun (qq45 : ¬Tropic.Promo qq6 true qq14 (Scale.v (Scale.of 2 Scale.instBot._proof_1))) => have qq60 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 5)))
                                                (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq44 qq45) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 9))) qq59 :); have qq61 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 7))
                                                (Tropic.Lin.ofGood _ _ _ qq14 _ _ _ qq54 qq55) _ qq60 :); (Tropic.Lin.finish qq6 qq22 true qq14 true (Tropic.Pack.spot (Nat.pow 37 3)) (Tropic.spot_intro qq6 qq22 3 qq14 37 rfl rfl)
                                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                             (Nat.pow 37 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 0)) 2))) (Tropic.Pack.times (Tropic.Pack.swap
                                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 2)) (Tropic.Pack.spot (Nat.pow 37 3))) (Tropic.Pack.swap
                                                                                                             (Tropic.Pack.spot (Nat.pow 37 0))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                             (Nat.pow 37 7)) (Tropic.Pack.spot (Nat.pow 37 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 8))))) (Tropic.Pack.plus
                                                                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 9)) (Tropic.Pack.spot (Nat.pow 37 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                             (Nat.pow 37 8)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 2)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7))
                                                                                                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 9))))))
                                                                                                             (Tropic.Lin.plus _ _ _ _ _ qq53 _ qq61) 1 (@Tropic.checked qq6 qq22 _ 37 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot qq6
                                                (Tropic.Step.zero qq6) qq14) (HB.ell_pos (Slot.I s))) :)
                                              have qq64 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq63)
                                              have qq67 := fun (qq65 : Tropic.Good qq6 false false qq14) => @Iff.mp (0 < qq14) (¬Tropic.Good qq6 true true qq14) (Tropic.Op.ltNot qq6 (Tropic.Step.zero qq6) qq14) (HB.ell_pos (Slot.I s))
                                                (Tropic.Step.of_zero qq6 qq14 true qq65)
                                              have qq68 := Tropic.Mag.weak _ _ _ qq13 _ _ qq44 _ _ (Tropic.spot_intro qq6 qq22 0 qq8 37 rfl rfl) (@And.left _ _ (@Scale.v_of _ Scale.instBot._proof_1))
                                                (Tropic.Step.cmp_link _ qq13 _ _ qq64 qq67) (Tropic.Mag.twoMark qq6 qq7)
                                              have qq71 := fun (qq43 : Tropic.Cmp qq6 qq13 qq3 qq14) => have qq69 := (Tropic.Mag.plus _ _ _ _ qq68 _ (@Tropic.Mag.plus qq6 qq22 qq7 _ (@Tropic.Mag.weak qq6 qq22 qq7 qq13 qq14 _
                                                (Tropic.spot_intro qq6 qq22 3 qq14 37 rfl rfl) _ _ qq44 qq64 qq67 (Tropic.Mag.twoMark qq6 qq7)) _ (@Tropic.Mag.weak qq6 qq22 qq7 qq13 qq3 _ (Tropic.spot_intro qq6 qq22 1 qq3 37 rfl rfl) qq14 _
                                                (Tropic.spot_intro qq6 qq22 3 qq14 37 rfl rfl) qq43 (@Tropic.Step.cmp_z qq6 qq7 qq3 qq8 qq9) (Tropic.Mag.twoMark qq6 qq7))) :); have qq70 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                (Tropic.spot_intro qq6 qq22 0 qq8 37 rfl rfl) _ _ (Tropic.spot_intro qq6 qq22 1 qq3 37 rfl rfl) qq9 qq11 _ qq69 (@Tropic.checked qq6 qq22 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ qq70 :)
                                              have qq72 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro qq6 qq22 3 qq14 37 rfl rfl) qq71
                                              have qq73 := Tropic.Lin.plus _ _ _ _ _ qq42 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 3))) qq72
                                              have qq76 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq6 qq22 21 qq20 37 rfl rfl) _ _ (Tropic.spot_intro qq6 qq22 18 y 37 rfl rfl) _ _ (Tropic.spot_intro qq6 qq22 13 qq18 37 rfl rfl)
                                                (Tropic.Op.subRow qq6 qq18 y)
                                              have qq77 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq6 qq22 _ (@Tropic.Lin.radd qq6 qq22 qq19 _ (@Tropic.spot_intro qq6 qq22 12 qq19 37 rfl rfl) qq8 _
                                                (Tropic.spot_intro qq6 qq22 0 qq8 37 rfl rfl) qq18 _ (Tropic.spot_intro qq6 qq22 13 qq18 37 rfl rfl) (@Tropic.Op.subRow qq6 qq18 qq8))) _ (Tropic.Lin.rzNeg _ _ _ qq23)
                                              have qq78 := Tropic.Lin.ofZero _ _ true qq14 _ (Tropic.Lin.rzPlus _ _ _ qq76 _ qq77)
                                              have qq81 := @Iff.mp _ (Tropic.Good qq6 true true qq20) (Tropic.Op.leSub qq6 qq18 y) (And.right hy)
                                              have qq82 := Tropic.Lin.ofGood _ _ _ qq14 _ _ _ (Tropic.spot_intro qq6 qq22 21 qq20 37 rfl rfl) qq81
                                              have qq85 := fun (qq83 : ¬Tropic.Good qq6 true false qq19) => @Iff.mp (1 < qq18) _ (Tropic.Op.ltNot qq6 qq8 qq18) (@And.left _ _ (@gaps_floorWide z)) (@Iff.mpr _ _
                                                (@Tropic.Op.leSub qq6 qq18 qq8) (@Tropic.Step.sign_cover qq6 qq19 qq83))
                                              have qq86 := Tropic.Lin.ofGood _ _ _ qq14 _ _ _ (Tropic.spot_intro qq6 qq22 12 qq19 37 rfl rfl) (Classical.byContradiction qq85)
                                              have qq87 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 12)) qq86 (Tropic.Pack.spot (Nat.pow 37 2)) qq51
                                              have qq88 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 21))) qq82 _ qq87
                                              have qq90 := fun (qq75 : ¬Tropic.Cmp qq6 qq13 qq14 y) => have qq79 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq6 qq22 18 y 37 rfl rfl) qq75 :);
                                                have qq80 := (Tropic.Lin.plus _ _ _ _ _ qq78 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 18))) qq79 :);
                                                (Tropic.Lin.finish qq6 qq22 true qq14 true (Tropic.Pack.spot (Nat.pow 37 3)) (Tropic.spot_intro qq6 qq22 3 qq14 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 21)) (Tropic.Pack.spot (Nat.pow 37 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 13)))) (Tropic.Pack.plus
                                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 12)) (Tropic.Pack.spot (Nat.pow 37 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 13)))))
                                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 2)) (Tropic.Pack.spot (Nat.pow 37 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0)))))))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 18)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 21))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 12))
                                                   (Tropic.Pack.spot (Nat.pow 37 2))))) (Tropic.Lin.plus _ _ _ _ _ qq80 _ qq88) 0 (@Tropic.checked qq6 qq22 _ 37 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot qq6 (Tropic.Step.zero qq6) qq14)
                                                (HB.ell_pos (Slot.I s))) :)
                                              have qq91 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq90) qq67
                                              have qq92 := Tropic.spot_intro qq6 qq22 22 (Tropic.Step.cost qq6 qq21) 37 rfl rfl
                                              have qq94 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq6 qq22 0 qq8 37 rfl rfl)
                                              have qq95 := Tropic.Mag.ofUnit _ _ qq7 _ (Tropic.Mag.negUnit _ _ _ qq94)
                                              have qq96 := @Iff.mp _ (¬Tropic.Cmp qq6 qq18 qq21 qq8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide z)))
                                              have qq97 := Tropic.Step.cmp_link _ qq13 _ _ (Tropic.Step.cost_lb qq6 qq21) (Tropic.Step.cmp_z _ _ _ _ qq96)
                                              have qq103 := Tropic.spot_intro qq6 qq22 17 (8 * quoteMesh⁻¹) 37 rfl rfl
                                              have qq104 := Tropic.spot_intro qq6 qq22 11 (quoteMesh⁻¹) 37 rfl rfl
                                              have qq105 := Tropic.Op.scaleMul qq6 8 (quoteMesh⁻¹) (8 * quoteMesh⁻¹) 1 8 rfl (Tropic.Op.castRow qq6 8)
                                              have qq106 := Tropic.Lin.rscale _ _ _ _ qq103 _ _ qq104 _ _ qq105
                                              have qq107 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq6 qq22 y _ (Tropic.spot_intro qq6 qq22 18 y 37 rfl rfl) _ _ qq103 _ _ (@Tropic.spot_intro qq6 qq22 19 _ 37 rfl rfl) rfl) _
                                                (@Tropic.Lin.rzNeg qq6 qq22 _ (@Tropic.Lin.radd qq6 qq22 _ _ (@Tropic.spot_intro qq6 qq22 20 _ 37 rfl rfl) qq3 _ (Tropic.spot_intro qq6 qq22 1 qq3 37 rfl rfl) _ _
                                                (@Tropic.spot_intro qq6 qq22 19 _ 37 rfl rfl) (@Tropic.Op.subRow qq6 _ qq3)))
                                              have qq108 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq106) _ qq107
                                              have qq109 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq6 qq22 12 qq19 37 rfl rfl) _ _ (Tropic.spot_intro qq6 qq22 0 qq8 37 rfl rfl) _ _ (Tropic.spot_intro qq6 qq22 13 qq18 37 rfl rfl)
                                                (Tropic.Op.subRow qq6 qq18 qq8)
                                              have qq110 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq6 qq22 _ (@Tropic.Lin.radd qq6 qq22 qq16 _ (Tropic.spot_intro qq6 qq22 4 qq16 37 rfl rfl) qq8 _
                                                (Tropic.spot_intro qq6 qq22 0 qq8 37 rfl rfl) qq3 _ (Tropic.spot_intro qq6 qq22 1 qq3 37 rfl rfl) (@Tropic.Op.subRow qq6 qq3 qq8))) _ qq109
                                              have qq111 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq6 qq22 _ qq76) _ qq110
                                              have qq112 := Tropic.Lin.ofZero _ _ true qq16 _ (Tropic.Lin.rzPlus _ _ _ qq108 _ qq111)
                                              have qq114 := Tropic.spot_intro qq6 qq22 10 (Slack 590000000) 37 rfl rfl
                                              have qq115 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Slack 600000000) _ qq94) 2
                                              have qq116 := @Nat.le_of_ble_eq_true (Nat.succ 590000000) 600000000 rfl
                                              have qq117 := @Iff.mp _ (¬Tropic.Cmp qq6 (Slack 600000000) (Slack 590000000) qq8) (@Iff.refl _) (Slack_gap qq116)
                                              have qq118 := Tropic.Mag.ofInv _ _ _ _ qq114 _ _ qq104 rfl (Tropic.Step.cmp_z _ _ _ _ qq117)
                                              have qq119 := Tropic.Mag.ofUnit _ _ (Slack 600000000) _ (Tropic.Mag.negUnit _ _ _ qq118)
                                              have qq120 := Tropic.Mag.strong _ _ (Slack 600000000) _ _ _ (Tropic.spot_intro qq6 qq22 0 qq8 37 rfl rfl) _ _ (Tropic.spot_intro qq6 qq22 1 qq3 37 rfl rfl) qq9 qq11
                                              have qq125 := fun (qq122 : Tropic.Good qq6 false false qq16) => have qq123 := (@Iff.mpr _ (Tropic.Good qq6 true true qq16) (Tropic.Op.leSub qq6 qq3 qq8) (Tropic.Step.of_zero _ _ true qq122) :);
                                                (@Iff.mp (1 < qq3) _ (Tropic.Op.ltNot qq6 qq8 qq3) (And.left (ledge_gaps z)) qq123 :)
                                              have qq129 := Tropic.checked qq6 qq22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0)))) (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 0)) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 10)) (Tropic.Pack.spot (Nat.pow 37 11)))))
                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                (Nat.pow 37 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4)))))))) 37 rfl rfl
                                              have qq140 := Tropic.spot_intro qq6 qq22 14 (Tropic.Step.cost qq6 qq18) 37 rfl rfl
                                              have qq141 := @Iff.mp _ (¬Tropic.Cmp qq6 (Scale.v z.u) qq18 qq8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide z)))
                                              have qq142 := Tropic.Mag.twoMark qq6 (Tropic.Mag.join qq6 qq7 qq18)
                                              have qq143 := Tropic.Mag.weak _ _ _ qq13 _ _ (Tropic.spot_intro qq6 qq22 13 qq18 37 rfl rfl) _ _ qq140 (Tropic.Step.cost_lb qq6 qq18) (Tropic.Step.cmp_z _ _ _ _ qq141) qq142
                                              have qq144 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked qq6 qq22 _ qq18 _ (@Tropic.spot_intro qq6 qq22 14 _ 37 rfl rfl) (@Tropic.Mag.rightMark qq6 _ qq7 qq18
                                                (@Tropic.Mag.rootMark qq6 _))) _ qq143
                                              have qq145 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq6 qq22 _ _ qq94) _ qq144
                                              have qq149 := fun (qq147 : ¬Tropic.Good qq6 true false qq8) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ qq147)
                                              have qq150 := Tropic.Lin.ofGood _ _ _ qq19 _ _ _ (Tropic.spot_intro qq6 qq22 0 qq8 37 rfl rfl) (Classical.byContradiction qq149)
                                              have qq156 := fun (qq154 : Tropic.Good qq6 true true qq19) => @Iff.mp (1 < qq18) _ (Tropic.Op.ltNot qq6 qq8 qq18) (@And.left _ _ (@gaps_floorWide z)) (@Iff.mpr _ _
                                                (@Tropic.Op.leSub qq6 qq18 qq8) qq154)
                                              have qq158 := fun (qq146 : ¬Tropic.Promo qq6 true qq19 qq18) => have qq151 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq6 qq22 13 qq18 37 rfl rfl) qq146 :);
                                                have qq152 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 0)) qq150 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 13))) qq151 :); have qq153 := (Tropic.Lin.plus _ _ _ _ _
                                                (@Tropic.Lin.ofZero qq6 qq22 _ qq19 _ (@Tropic.Lin.rzNeg qq6 qq22 _ qq109)) _ qq152 :);
                                                (Tropic.Lin.finish qq6 qq22 true qq19 true (Tropic.Pack.spot (Nat.pow 37 12)) (Tropic.spot_intro qq6 qq22 12 qq19 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 12)) (Tropic.Pack.spot (Nat.pow 37 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 13))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 37 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 13))))) qq153 0 (@Tropic.checked qq6 qq22 _ 37 rfl rfl) qq156 :)
                                              have qq159 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq158)
                                              have qq163 := fun (qq160 : Tropic.Good qq6 false false qq19) => have qq161 := (@Iff.mpr _ (Tropic.Good qq6 true true qq19) (Tropic.Op.leSub qq6 qq18 qq8) (Tropic.Step.of_zero _ _ true qq160) :);
                                                (@Iff.mp (1 < qq18) _ (Tropic.Op.ltNot qq6 qq8 qq18) (And.left (gaps_floorWide z)) qq161 :)
                                              have qq164 := Tropic.Mag.weak _ _ _ qq13 _ _ (Tropic.spot_intro qq6 qq22 12 qq19 37 rfl rfl) _ _ (Tropic.spot_intro qq6 qq22 13 qq18 37 rfl rfl) qq159 qq163 qq142
                                              have qq168 := @Iff.mp _ (¬Tropic.Cmp qq6 (Scale.v z.u) qq7 qq8) (@Iff.refl _) (@And.left _ _ (@gaps_basic z))
                                              have qq169 := Tropic.Mag.weak _ _ _ qq13 _ _ (Tropic.spot_intro qq6 qq22 15 qq7 37 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq22 16 _ 37 rfl rfl) (Tropic.Step.cost_lb qq6 qq7)
                                                (Tropic.Step.cmp_z _ _ _ _ qq168) qq142
                                              have qq170 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked qq6 qq22 _ qq7 _ (@Tropic.spot_intro qq6 qq22 16 _ 37 rfl rfl) (@Tropic.Mag.leftMark qq6 _ qq7 qq18
                                                (@Tropic.Mag.rootMark qq6 _))) _ qq169
                                              have qq171 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq6 qq22 _ _ qq94) _ qq170
                                              have qq172 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq22 0 qq8 37 rfl rfl) _ _ (Tropic.spot_intro qq6 qq22 15 qq7 37 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                                (@And.right _ _ (ledge_gaps z)))) qq11 _ qq171 (@Tropic.checked qq6 qq22 _ 37 rfl rfl)
                                              have qq181 := fun (qq179 : Tropic.Good qq6 true true qq16) => @Iff.mp (1 < qq3) _ (Tropic.Op.ltNot qq6 qq8 qq3) (And.left (ledge_gaps z)) (@Iff.mpr _ _ (Tropic.Op.leSub qq6 qq3 qq8) qq179)
                                              have qq206 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq6 qq22 16 _ 37 rfl rfl) (Tropic.Mag.rootMark qq6 qq7)
                                              have qq208 := Tropic.Lin.ofZero _ _ false qq21 _ (@Tropic.Lin.rzNeg qq6 qq22 _ (@Tropic.Lin.radd qq6 qq22 _ _ (@Tropic.spot_intro qq6 qq22 23 _ 37 rfl rfl) qq7 _
                                                (Tropic.spot_intro qq6 qq22 15 qq7 37 rfl rfl) qq21 _ (Tropic.spot_intro qq6 qq22 24 qq21 37 rfl rfl) (@Tropic.Op.subRow qq6 qq21 qq7)))
                                              have qq210 := Tropic.spot_intro qq6 qq22 23 (Tropic.Op.sub qq6 qq21 qq7) 37 rfl rfl
                                              have qq211 := @Iff.mp _ (Tropic.Good qq6 false false (Tropic.Op.sub qq6 qq21 qq7)) (Tropic.Op.eqSub qq6 qq21 qq7) d
                                              have qq214 := fun (qq207 : ¬Tropic.Cmp qq6 qq13 qq21 qq7) => have qq209 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq6 qq22 15 qq7 37 rfl rfl) qq207 :);
                                                have qq212 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 15)) qq209 (Tropic.Pack.spot (Nat.pow 37 23)) (Tropic.Lin.ofGood _ _ _ qq21 _ _ _ qq210 qq211) :);
                                                (Tropic.Lin.finish qq6 qq22 false qq21 false (Tropic.Pack.spot (Nat.pow 37 24)) (Tropic.spot_intro qq6 qq22 24 qq21 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 23)) (Tropic.Pack.spot (Nat.pow 37 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 24))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 37 15)) (Tropic.Pack.spot (Nat.pow 37 23)))) (Tropic.Lin.plus _ _ _ _ _ qq208 _ qq212) 0 (@Tropic.checked qq6 qq22 _ 37 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ qq96) :)
                                              have qq215 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq22 24 qq21 37 rfl rfl) _ _ (Tropic.spot_intro qq6 qq22 15 qq7 37 rfl rfl) (Classical.byContradiction qq214)
                                                (Tropic.Step.cmp_z _ _ _ _ qq96) (Tropic.Mag.twoMark qq6 qq7)
                                              have qq216 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak qq6 qq22 qq7 qq13 qq7 _ (Tropic.spot_intro qq6 qq22 15 qq7 37 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq22 16 _ 37 rfl rfl)
                                                (Tropic.Step.cost_lb qq6 qq7) (Tropic.Step.cmp_z _ _ _ _ qq168) (Tropic.Mag.twoMark qq6 qq7)) _ qq215
                                              have qq230 := fun (qq1 : ¬y + 8 * quoteMesh⁻¹ ≤ qq3) => have qq136 := (fun (qq134 : ¬Tropic.Good qq6 true false (Tropic.Op.sub qq6 (y + 8 * quoteMesh⁻¹) qq3)) => qq1 (@Iff.mpr _ _
                                                (@Tropic.Op.leSub qq6 _ qq3) (@Tropic.Step.sign_cover qq6 _ qq134)) :); have qq137 := (Tropic.Lin.ofGood _ _ _ qq16 _ _ _ (@Tropic.spot_intro qq6 qq22 20 _ 37 rfl rfl)
                                                (Classical.byContradiction qq136) :); have qq222 := (fun (qq74 : Tropic.Cmp qq6 qq13 qq3 qq16) => have qq101 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq22 1 qq3 37 rfl rfl) _ _
                                                (Tropic.spot_intro qq6 qq22 4 qq16 37 rfl rfl) qq74 (Tropic.Step.cmp_z _ _ _ _ qq9) (Tropic.Mag.twoMark qq6 qq7) :); have qq121 := (Tropic.Mag.weak _ _ _ _ _ _
                                                (Tropic.spot_intro qq6 qq22 1 qq3 37 rfl rfl) _ _ (Tropic.spot_intro qq6 qq22 4 qq16 37 rfl rfl) qq74 (Tropic.Step.cmp_z _ _ _ _ qq9) (Tropic.Mag.twoMark qq6 (Slack 600000000)) :);
                                                have qq131 := (fun (qq113 : Tropic.Cmp qq6 qq13 qq16 quoteMesh⁻¹) => have qq126 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq22 4 qq16 37 rfl rfl) _ _ qq104 qq113 qq125
                                                (Tropic.Mag.twoMark qq6 (Slack 600000000)) :); have qq127 := (Tropic.Mag.plus _ _ _ _ qq120 _ (Tropic.Mag.plus _ _ _ _ qq121 _ qq126) :); have qq128 := (Tropic.Mag.plus _ _ _ _
                                                (Tropic.Mag.plus _ _ _ _ qq115 _ qq119) _ qq127 :); have qq130 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq22 0 qq8 37 rfl rfl) _ _ qq114 qq117 qq11 _ qq128 qq129 :);
                                                (Tropic.Mag.finish _ _ qq130 :) :); have qq132 := (Tropic.Lin.ofSmall _ _ true _ true _ _ qq104 qq131 :); have qq133 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 37 11))) qq132 8 :); have qq174 := (fun (qq139 : Tropic.Cmp qq6 qq13 qq16 qq19) => have qq165 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak qq6 qq22 _ qq13 qq16 _
                                                (Tropic.spot_intro qq6 qq22 4 qq16 37 rfl rfl) qq19 _ (Tropic.spot_intro qq6 qq22 12 qq19 37 rfl rfl) qq139 qq125 qq142) _ qq164 :); have qq166 := (Tropic.Mag.plus _ _ _ _
                                                (@Tropic.Mag.weak qq6 qq22 _ qq13 qq3 _ (Tropic.spot_intro qq6 qq22 1 qq3 37 rfl rfl) qq16 _ (Tropic.spot_intro qq6 qq22 4 qq16 37 rfl rfl) qq74
                                                (Tropic.Step.cmp_z _ _ _ _ qq9) qq142) _ qq165 :); have qq167 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq22 0 qq8 37 rfl rfl) _ _
                                                (Tropic.spot_intro qq6 qq22 1 qq3 37 rfl rfl) qq9 qq11 _ (Tropic.Mag.plus _ _ _ _ qq145 _ qq166) (@Tropic.checked qq6 qq22 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _
                                                (Tropic.Mag.joinOut _ _ _ _ qq167 qq172) :) :); have qq175 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq6 qq22 12 qq19 37 rfl rfl) qq174 :); have qq183 := (fun
                                                (qq102 : ¬Tropic.Cmp qq6 qq13 qq16 qq20) => have qq138 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro qq6 qq22 21 qq20 37 rfl rfl) qq102 :);
                                                have qq176 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 21)) qq138 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12))) qq175 :); have qq177 := (Tropic.Lin.plus _ _ _ _
                                                (Tropic.Pack.spot (Nat.pow 37 20)) qq137 _ qq176 :); have qq178 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ qq112 _ qq133) _ qq177 :); (Tropic.Lin.finish qq6 qq22 true qq16 true
                                                (Tropic.Pack.spot (Nat.pow 37 4)) (Tropic.spot_intro qq6 qq22 4 qq16 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 17)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 11)) 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 37 18)) (Tropic.Pack.spot (Nat.pow 37 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 19)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 37 20)) (Tropic.Pack.spot (Nat.pow 37 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 19))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 21)) (Tropic.Pack.spot (Nat.pow 37 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 13))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 4)) (Tropic.Pack.spot (Nat.pow 37 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 1))))) (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 12)) (Tropic.Pack.spot (Nat.pow 37 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 13))))))) (Tropic.Pack.times (Tropic.Pack.swap
                                                (Tropic.Pack.spot (Nat.pow 37 11))) 8)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 20)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 21)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 37 12)))))) qq178 0 (@Tropic.checked qq6 qq22 _ 37 rfl rfl) qq181 :) :); have qq184 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq22 4 qq16 37 rfl rfl) _ _
                                                (Tropic.spot_intro qq6 qq22 21 qq20 37 rfl rfl) (Classical.byContradiction qq183) qq125 (Tropic.Mag.twoMark qq6 qq7) :); have qq191 := (fun (qq187 : Tropic.Promo qq6 false qq20 qq18) =>
                                                have qq188 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak qq6 qq22 _ qq13 qq3 _ (Tropic.spot_intro qq6 qq22 1 qq3 37 rfl rfl) qq16 _ (Tropic.spot_intro qq6 qq22 4 qq16 37 rfl rfl) qq74
                                                (Tropic.Step.cmp_z _ _ _ _ qq9) qq142) _ (@Tropic.Mag.plus qq6 qq22 _ _ (@Tropic.Mag.weak qq6 qq22 _ qq13 qq16 _ (Tropic.spot_intro qq6 qq22 4 qq16 37 rfl rfl) qq20 _
                                                (Tropic.spot_intro qq6 qq22 21 qq20 37 rfl rfl) (Classical.byContradiction qq183) qq125 qq142) _ (@Tropic.Mag.weak qq6 qq22 _ qq13 qq20 _ (Tropic.spot_intro qq6 qq22 21 qq20 37 rfl rfl) qq18 _
                                                (Tropic.spot_intro qq6 qq22 13 qq18 37 rfl rfl) (@Tropic.Step.promo_cmp qq6 qq20 qq18 _ qq187) (@Tropic.Step.cmp_link qq6 qq13 qq16 qq20 (Classical.byContradiction qq183) qq125) qq142)) :);
                                                have qq189 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq22 0 qq8 37 rfl rfl) _ _ (Tropic.spot_intro qq6 qq22 1 qq3 37 rfl rfl) qq9 qq11 _
                                                (Tropic.Mag.plus _ _ _ _ qq145 _ qq188) (@Tropic.checked qq6 qq22 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq189 qq172) :) :);
                                                have qq192 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq6 qq22 13 qq18 37 rfl rfl) qq191 :); have qq197 := (fun (qq195 : Tropic.Good qq6 true false qq20) =>
                                                Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq183) qq125 (Tropic.Step.sign_zero _ _ qq195 qq81) :); have qq199 := (fun (qq185 : ¬Tropic.Cmp qq6 qq13 qq20 y) =>
                                                have qq186 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq6 qq22 18 y 37 rfl rfl) qq185 :); have qq193 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 37 18))) qq186 (Tropic.Pack.spot (Nat.pow 37 13)) qq192 :); have qq194 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq6 qq22 _ qq20 _ qq76) _ qq193 :);
                                                (Tropic.Lin.finish qq6 qq22 true qq20 false (Tropic.Pack.spot (Nat.pow 37 21)) (Tropic.spot_intro qq6 qq22 21 qq20 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 37 21)) (Tropic.Pack.spot (Nat.pow 37 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 37 18))) (Tropic.Pack.spot (Nat.pow 37 13)))) qq194 0 (@Tropic.checked qq6 qq22 _ 37 rfl rfl) qq197 :) :); have qq200 := (Tropic.Step.cmp_link _ _ _ _
                                                (Classical.byContradiction qq183) qq125 :); have qq201 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq22 21 qq20 37 rfl rfl) _ _ (Tropic.spot_intro qq6 qq22 18 y 37 rfl rfl)
                                                (Classical.byContradiction qq199) qq200 (Tropic.Mag.twoMark qq6 qq7) :); have qq204 := (fun (qq93 : Tropic.Cmp qq6 qq13 (Tropic.Step.cost qq6 qq21) qq8) =>
                                                have qq98 := (Tropic.Mag.weak _ _ _ _ _ _ qq92 _ _ (Tropic.spot_intro qq6 qq22 0 qq8 37 rfl rfl) qq93 qq97 (Tropic.Mag.twoMark qq6 qq7) :); have qq99 := (Tropic.Mag.forceMark _ _ _ _ _ qq92 _
                                                (Tropic.Mag.plus _ _ _ _ qq95 _ qq98) (@Tropic.checked qq6 qq22 _ 37 rfl rfl) :); have qq100 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq22 18 y 37 rfl rfl) _ _
                                                (Tropic.spot_intro qq6 qq22 0 qq8 37 rfl rfl) (And.right (And.left hy)) qq91 qq99 :); have qq202 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq100 _ qq101) _
                                                (Tropic.Mag.plus _ _ _ _ qq184 _ qq201) :); have qq203 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq22 0 qq8 37 rfl rfl) _ _
                                                (Tropic.spot_intro qq6 qq22 1 qq3 37 rfl rfl) qq9 qq11 _ qq202 (@Tropic.checked qq6 qq22 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ qq203 :) :);
                                                have qq205 := (Tropic.Mag.weak _ _ _ qq13 _ _ qq92 _ _ (Tropic.spot_intro qq6 qq22 24 qq21 37 rfl rfl) (Tropic.Step.cost_ub _ _ qq204) qq97 (Tropic.Mag.twoMark qq6 qq7) :);
                                                have qq217 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq205 _ qq206) _ qq216 :); have qq218 := (Tropic.Mag.forceMark _ _ _ _ _ qq92 _ qq217
                                                (@Tropic.checked qq6 qq22 _ 37 rfl rfl) :); have qq219 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq22 18 y 37 rfl rfl) _ _ (Tropic.spot_intro qq6 qq22 0 qq8 37 rfl rfl) (And.right
                                                (And.left hy)) qq91 qq218 :); have qq220 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq219 _ qq101) _ (Tropic.Mag.plus _ _ _ _ qq184 _ qq201) :);
                                                have qq221 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq22 0 qq8 37 rfl rfl) _ _ (Tropic.spot_intro qq6 qq22 1 qq3 37 rfl rfl) qq9 qq11 _ qq220
                                                (@Tropic.checked qq6 qq22 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ qq221 :) :); have qq223 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro qq6 qq22 4 qq16 37 rfl rfl) qq222 :);
                                                have qq227 := (fun (qq41 : ¬Tropic.Cmp qq6 qq13 qq3 qq15) => have qq224 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro qq6 qq22 2 qq15 37 rfl rfl) qq41 :);
                                                have qq225 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4))) qq223 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2))) qq224 :);
                                                (Tropic.Lin.finish qq6 qq22 false qq3 true (Tropic.Pack.spot (Nat.pow 37 1)) (Tropic.spot_intro qq6 qq22 1 qq3 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 4)) (Tropic.Pack.spot (Nat.pow 37 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 1)))) (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 2)) (Tropic.Pack.spot (Nat.pow 37 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 37 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2))))) (Tropic.Lin.plus _ _ _ _ _ qq73 _ qq225) 0
                                                (@Tropic.checked qq6 qq22 _ 37 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ qq9) :) :); have qq228 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq22 1 qq3 37 rfl rfl) _ _
                                                (Tropic.spot_intro qq6 qq22 2 qq15 37 rfl rfl) (Classical.byContradiction qq227) (Tropic.Step.cmp_z _ _ _ _ qq9) (Tropic.Mag.twoMark qq6 qq7) :); have qq229 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                (@Tropic.spot_intro _ _ 0 _ 37 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 qq3 37 rfl rfl) qq9 qq11 _ (Tropic.Mag.plus _ _ _ _ qq40 _ qq228) (@Tropic.checked qq6 qq22 _ 37 rfl rfl) :);
                                                (Tropic.Mag.finish _ _ qq229 :)
                                              exact Classical.byContradiction qq230))
  obtain ⟨j,j'⟩ := n.2 _ k
  refine ⟨j, ?_⟩
  generalize hc : q.ask j = c at j' ⊢
  have lc := hc ▸ n.1 j
  clear hc
  simp only [Quote.s_mk,Quote.x_mk,Quote.y_mk] at j'
  obtain ⟨a,b,t,u,v,dy⟩ := j'
  have i : x =ₐ[z.G.v] Quote.x c := by (set_option backward.isDefEq.respectTransparency false in
                                        let qq2 := Scale.v z.G
                                        have qq3 := And.right (And.right (Settings.gaps z.toSettings))
                                        have qq4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                        let qq5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq4 }
                                        let qq6 := Tropic.Step.one qq5
                                        have qq7 := @Iff.mp _ (¬Tropic.Cmp qq5 (Scale.v z.u) z.bar qq6) (@Iff.refl _) (@And.left _ _ (And.right (Settings.gaps z.toSettings)))
                                        have qq8 := Tropic.Step.cmp_link qq5 (Scale.v z.r) z.bar qq6 (And.left (And.right qq3)) (Tropic.Step.cmp_z _ _ _ _ qq7)
                                        let qq9 := Slack 600000000
                                        let qq10 := x - Quote.x c
                                        let qq11 := Tropic.Op.sub qq5 |Quote.x c - x| quoteMesh⁻¹
                                        let qq12 := Tropic.Op.sub qq5 |Quote.x c - x| (Quote.x c - x)
                                        let qq13 : (Tropic.Basis qq5) := { base := 23, env := Tropic.fork qq5 7 (Tropic.fork qq5 3 (Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => Tropic.Step.cost qq5 qq2) fun h => qq6) (Tropic.fork qq5 2
                                                                             (fun h => qq2) fun h => Scale.v (SlackS 600000000))) (Tropic.fork qq5 5 (Tropic.fork qq5 4 (fun h => Slack 590000000) fun h => qq10) (Tropic.fork qq5 6 (fun h =>
                                                                             quoteMesh⁻¹) fun h => qq11))) (Tropic.fork qq5 11 (Tropic.fork qq5 9 (Tropic.fork qq5 8 (fun h => Tropic.Op.sub qq5 qq2 (Scale.v (SlackS 600000000))) fun h =>
                                          Quote.x c) (Tropic.fork qq5 10 (fun h => x) fun h => Quote.x c - x)) (Tropic.fork qq5 13 (Tropic.fork qq5 12 (fun h => qq12) fun h => |Quote.x c - x|) (Tropic.fork qq5 14 (fun h => Tropic.Op.neg qq5
                                          (Quote.x c - x)) (Tropic.fork qq5 15 (fun h => Tropic.Step.zero qq5) fun h => Tropic.Op.sub qq5 |Quote.x c - x| (Tropic.Op.neg qq5 (Quote.x c - x)))))) }
                                        have qq14 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq5 qq13 1 qq6 23 rfl rfl)
                                        have qq15 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ qq9 _ qq14) 2
                                        have qq18 := Tropic.Mag.ofUnit _ _ qq9 _ (Tropic.Mag.negUnit _ _ _ qq14)
                                        let qq20 := Tropic.Step.two qq5
                                        have qq21 := Tropic.Mag.ofUnit _ _ qq20 _ (Tropic.Mag.negUnit _ _ _ qq14)
                                        have qq22 := @Iff.mp _ (¬Tropic.Cmp qq5 (Scale.v z.h) qq2 qq6) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (And.right qq3)))
                                        have qq23 := Tropic.Step.cmp_link _ qq20 _ _ (Tropic.Step.cost_lb qq5 qq2) (Tropic.Step.cmp_z _ _ _ _ qq22)
                                        have qq29 := @Iff.mp _ (¬Tropic.Cmp qq5 qq20 qq2 qq6) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                        have qq30 := Tropic.checked qq5 qq13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                          (Nat.pow 23 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                          (Nat.pow 23 2))))))) 23 rfl rfl
                                        have qq32 := fun (qq19 : Tropic.Cmp qq5 qq20 (Tropic.Step.cost qq5 qq2) qq6) => have qq24 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq5 qq13 0 _ 23 rfl rfl) _ _
                                          (Tropic.spot_intro qq5 qq13 1 qq6 23 rfl rfl) qq19 qq23 (Tropic.Mag.rootMark qq5 qq20) :); have qq25 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq5 qq13 0 _ 23 rfl rfl) _
                                          (Tropic.Mag.plus _ _ _ _ qq21 _ qq24) (@Tropic.checked qq5 qq13 _ 23 rfl rfl) :); have qq26 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq5 qq13 0 _ 23 rfl rfl) qq25 :);
                                          have qq27 := (Tropic.Mag.plus _ _ _ _ qq26 _ (@Tropic.Mag.weak qq5 qq13 qq20 qq20 qq2 _ (Tropic.spot_intro qq5 qq13 2 qq2 23 rfl rfl) _ _ (@Tropic.spot_intro qq5 qq13 0 _ 23 rfl rfl)
                                          (Tropic.Step.cost_lb qq5 qq2) (Tropic.Step.cmp_z _ _ _ _ qq22) (Tropic.Mag.rootMark qq5 qq20)) :); have qq28 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq20 _ qq14) _ qq27 :);
                                          have qq31 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq5 qq13 1 qq6 23 rfl rfl) _ _ (Tropic.spot_intro qq5 qq13 2 qq2 23 rfl rfl) qq29 qq8 _ qq28 qq30 :); (Tropic.Mag.finish _ _ qq31 :)
                                        have qq33 := Tropic.Mag.weak _ _ _ qq20 _ _ (@Tropic.spot_intro qq5 qq13 0 _ 23 rfl rfl) _ _ (Tropic.spot_intro qq5 qq13 2 qq2 23 rfl rfl) (Tropic.Step.cost_ub _ _ qq32) qq23
                                          (Tropic.Mag.twoMark qq5 qq9)
                                        have qq34 := Tropic.spot_intro qq5 qq13 3 (Scale.v (SlackS 600000000)) 23 rfl rfl
                                        have qq37 := Tropic.Lin.ofGood _ _ false qq2 true _ _ (@Tropic.spot_intro qq5 qq13 8 _ 23 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.eqSub qq5 qq2 _) gm)
                                        have qq41 := fun (qq35 : ¬Tropic.Cmp qq5 qq20 qq2 (Scale.v (SlackS 600000000))) => have qq36 := (Tropic.Lin.ofSmall _ _ false _ true _ _ qq34 qq35 :); have qq38 := (Tropic.Lin.plus _ _ _ _
                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) qq36 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) qq37 :); have qq39 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq5 qq13 _ qq2 _
                                          (@Tropic.Lin.radd qq5 qq13 _ _ (@Tropic.spot_intro qq5 qq13 8 _ 23 rfl rfl) _ _ qq34 qq2 _ (Tropic.spot_intro qq5 qq13 2 qq2 23 rfl rfl) (@Tropic.Op.subRow qq5 qq2 _))) _ qq38 :);
                                          (Tropic.Lin.finish qq5 qq13 false qq2 true (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro qq5 qq13 2 qq2 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                             (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap
                                             (Tropic.Pack.spot (Nat.pow 23 8))))) qq39 0 (@Tropic.checked qq5 qq13 _ 23 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ qq22) :)
                                        have qq42 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq41) (Tropic.Step.cmp_z _ _ _ _ qq22)
                                        have qq43 := Tropic.Mag.weak _ _ _ _ _ _ qq34 _ _ (Tropic.spot_intro qq5 qq13 1 qq6 23 rfl rfl) (@And.left _ _ (@SlackS_cmp _)) qq42 (Tropic.Mag.rootMark qq5 qq9)
                                        have qq44 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq13 2 qq2 23 rfl rfl) _ _ qq34 (Classical.byContradiction qq41) (Tropic.Step.cmp_z _ _ _ _ qq22) (Tropic.Mag.twoMark qq5 qq9)
                                        have qq45 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq18 _ qq33) _ (Tropic.Mag.plus _ _ _ _ qq43 _ qq44)
                                        have qq46 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq5 qq13 0 _ 23 rfl rfl) _ qq45 (@Tropic.checked qq5 qq13 _ 23 rfl rfl)
                                        have qq48 := Tropic.spot_intro qq5 qq13 4 (Slack 590000000) 23 rfl rfl
                                        have qq49 := Tropic.spot_intro qq5 qq13 6 (quoteMesh⁻¹) 23 rfl rfl
                                        have qq50 := @Nat.le_of_ble_eq_true (Nat.succ 590000000) 600000000 rfl
                                        have qq51 := @Iff.mp _ (¬Tropic.Cmp qq5 qq9 (Slack 590000000) qq6) (@Iff.refl _) (Slack_gap qq50)
                                        have qq52 := Tropic.Mag.ofInv _ _ _ _ qq48 _ _ qq49 rfl (Tropic.Step.cmp_z _ _ _ _ qq51)
                                        have qq53 := Tropic.Mag.ofUnit _ _ qq9 _ (Tropic.Mag.negUnit _ _ _ qq52)
                                        have qq55 := Tropic.spot_intro qq5 qq13 13 (|Quote.x c - x|) 23 rfl rfl
                                        have qq56 := Tropic.Op.subRow qq5 (|Quote.x c - x|) (quoteMesh⁻¹)
                                        have qq57 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq5 qq13 7 qq11 23 rfl rfl) _ _ qq49 _ _ qq55 qq56
                                        have qq58 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq5 qq13 _ (@Tropic.Lin.radd qq5 qq13 qq12 _ (@Tropic.spot_intro qq5 qq13 12 qq12 23 rfl rfl) _ _
                                          (@Tropic.spot_intro qq5 qq13 11 _ 23 rfl rfl) _ _ (@Tropic.spot_intro qq5 qq13 13 _ 23 rfl rfl) (@Tropic.Op.subRow qq5 _ _))) _ qq57
                                        have qq59 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus qq5 qq13 _ (@Tropic.Lin.radd qq5 qq13 qq10 _ (Tropic.spot_intro qq5 qq13 5 qq10 23 rfl rfl) _ _
                                          (@Tropic.spot_intro qq5 qq13 9 _ 23 rfl rfl) x _ (@Tropic.spot_intro qq5 qq13 10 x 23 rfl rfl) (@Tropic.Op.subRow qq5 x _)) _ (@Tropic.Lin.radd qq5 qq13 _ _
                                          (@Tropic.spot_intro qq5 qq13 11 _ 23 rfl rfl) x _ (@Tropic.spot_intro qq5 qq13 10 x 23 rfl rfl) _ _ (@Tropic.spot_intro qq5 qq13 9 _ 23 rfl rfl) (@Tropic.Op.subRow qq5 _ x))) _ qq58
                                        have qq64 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq5 qq13 _ _ (@Tropic.spot_intro qq5 qq13 14 _ 23 rfl rfl) _ _ (@Tropic.spot_intro qq5 qq13 11 _ 23 rfl rfl) _ _
                                          (@Tropic.spot_intro qq5 qq13 15 _ 23 rfl rfl) (@Tropic.Op.negRow qq5 _)) _ (@Tropic.Lin.rzNeg qq5 qq13 _ (@Tropic.Lin.radd qq5 qq13 qq12 _ (Tropic.spot_intro qq5 qq13 12 qq12 23 rfl rfl) _ _
                                          (@Tropic.spot_intro qq5 qq13 11 _ 23 rfl rfl) _ _ qq55 (@Tropic.Op.subRow qq5 _ _)))
                                        have qq65 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq5 qq13 _ (@Tropic.Lin.radd qq5 qq13 _ _ (@Tropic.spot_intro qq5 qq13 16 _ 23 rfl rfl) _ _
                                          (@Tropic.spot_intro qq5 qq13 14 _ 23 rfl rfl) _ _ qq55 (@Tropic.Op.subRow qq5 _ _))) _ (@Tropic.Lin.rzTimes qq5 qq13 _ qq57 2)
                                        have qq66 := Tropic.Lin.ofZero _ _ true qq12 _ (Tropic.Lin.rzPlus _ _ _ qq64 _ qq65)
                                        have qq67 := Tropic.spot_intro qq5 qq13 15 (Tropic.Step.zero qq5) 23 rfl rfl
                                        have qq68 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero qq5)
                                        have qq69 := Tropic.Lin.ofGood _ _ _ qq12 _ _ _ qq67 (Tropic.Step.of_zero _ _ false qq68)
                                        have qq70 := Tropic.Lin.plus _ _ _ _ _ qq66 (Tropic.Pack.spot (Nat.pow 23 15)) qq69
                                        have qq72 := Tropic.Op.leSub qq5 (|Quote.x c - x|) (quoteMesh⁻¹)
                                        have qq73 := @Iff.mp _ (Tropic.Good qq5 true true qq11) qq72 u
                                        have qq74 := Tropic.Lin.ofGood _ _ _ qq12 _ _ _ (Tropic.spot_intro qq5 qq13 7 qq11 23 rfl rfl) qq73
                                        have qq75 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) qq74 2
                                        have qq76 := Tropic.Lin.ofGood _ _ true qq12 false _ _ (@Tropic.spot_intro qq5 qq13 16 _ 23 rfl rfl) (@Tropic.Op.maxY qq5 _ _)
                                        have qq100 := Tropic.Lin.ofGood _ _ true qq11 false _ _ (Tropic.spot_intro qq5 qq13 12 qq12 23 rfl rfl) (@Tropic.Op.maxX qq5 _ _)
                                        have qq102 := Tropic.Lin.ofGood _ _ true qq11 false _ _ (@Tropic.spot_intro qq5 qq13 16 _ 23 rfl rfl) (@Tropic.Op.maxY qq5 _ _)
                                        have qq105 := Tropic.Lin.ofGood _ _ _ qq11 _ _ _ qq67 (Tropic.Step.of_zero _ _ false qq68)
                                        have qq106 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq5 qq13 _ qq11 _ (Tropic.Lin.rzPlus _ _ _ qq64 _ qq65)) (Tropic.Pack.spot (Nat.pow 23 15)) qq105
                                        have qq116 := Tropic.checked qq5 qq13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.swap (Tropic.Pack.spot
                                          (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))))))) 23 rfl rfl
                                        have qq118 := fun (qq1 : ¬AlmostEq qq2 x (Quote.x c)) => have qq17 := (fun (qq16 : ¬Tropic.Cmp qq5 qq2 qq6 qq10) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq16) :); have qq47 := (Tropic.Mag.weak _ _ _ _ _ _
                                          (Tropic.spot_intro qq5 qq13 1 qq6 23 rfl rfl) _ _ (Tropic.spot_intro qq5 qq13 5 qq10 23 rfl rfl) (Classical.byContradiction qq17) qq8 qq46 :); have qq61 := (Tropic.Step.cmp_link _ _ _ _
                                          (Classical.byContradiction qq17) qq8 :); have qq87 := (fun (qq60 : Tropic.Cmp qq5 qq20 qq10 qq12) => have qq62 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq13 5 qq10 23 rfl rfl) _ _
                                          (Tropic.spot_intro qq5 qq13 12 qq12 23 rfl rfl) qq60 qq61 (Tropic.Mag.twoMark qq5 qq9) :); have qq80 := (fun (qq78 : Tropic.Good qq5 true true qq12) => have qq79 := (Tropic.Step.sign_zero _ qq12
                                          (@Tropic.Op.maxX qq5 _ _) qq78 :); (Tropic.Step.cmp_link _ _ _ _ qq60 qq61 qq79 :) :); have qq82 := (fun (qq63 : ¬Tropic.Cmp qq5 qq20 qq12 quoteMesh⁻¹) => have qq71 := (Tropic.Lin.times _ _ _ _
                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Lin.ofSmall _ _ true _ true _ _ qq49 qq63) 2 :); have qq77 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 16)) qq76 _
                                          (Tropic.Lin.plus _ _ _ _ _ qq71 _ qq75) :); (Tropic.Lin.finish qq5 qq13 true qq12 true (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.spot_intro qq5 qq13 12 qq12 23 rfl rfl) (Tropic.Pack.plus
                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 14)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                                          (Nat.pow 23 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                                          (Nat.pow 23 13)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Pack.swap
                                          (Tropic.Pack.spot (Nat.pow 23 13))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                          (Nat.pow 23 13)))) 2))) (Tropic.Pack.spot (Nat.pow 23 15))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                          (Nat.pow 23 6))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) 2)))) (Tropic.Lin.plus _ _ _ _ _ qq70 _ qq77) 0 (@Tropic.checked qq5 qq13 _ 23 rfl rfl) qq80 :) :);
                                          have qq83 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq13 12 qq12 23 rfl rfl) _ _ qq49 (Classical.byContradiction qq82) (Tropic.Step.cmp_link _ _ _ _ qq60 qq61)
                                          (Tropic.Mag.twoMark qq5 qq9) :); have qq84 := (Tropic.Mag.plus _ _ _ _ qq53 _ (Tropic.Mag.plus _ _ _ _ qq62 _ qq83) :); have qq85 := (Tropic.Mag.plus _ _ _ _
                                          (Tropic.Mag.plus _ _ _ _ qq15 _ qq47) _ qq84 :); have qq86 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq5 qq13 1 qq6 23 rfl rfl) _ _ qq48 qq51 qq8 _ qq85
                                          (@Tropic.checked qq5 qq13 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ qq86 :) :); have qq88 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq5 qq13 12 qq12 23 rfl rfl) qq87 :);
                                          have qq89 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false qq10 _ qq59) (Tropic.Pack.spot (Nat.pow 23 12)) qq88 :); have qq92 := (fun (qq90 : Tropic.Cmp qq5 qq20 qq10 quoteMesh⁻¹) =>
                                          have qq91 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq5 qq13 1 qq6 23 rfl rfl) _ _ qq48 qq51 qq8 _ (@Tropic.Mag.plus qq5 qq13 qq9 _ (Tropic.Mag.plus _ _ _ _ qq15 _ qq47) _
                                          (@Tropic.Mag.plus qq5 qq13 qq9 _ qq53 _ (@Tropic.Mag.weak qq5 qq13 qq9 qq20 qq10 _ (Tropic.spot_intro qq5 qq13 5 qq10 23 rfl rfl) _ _ qq49 qq90 qq61 (Tropic.Mag.twoMark qq5 qq9))))
                                          (@Tropic.checked qq5 qq13 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ qq91 :) :); have qq93 := (Tropic.Lin.ofSmall _ _ false _ true _ _ qq49 qq92 :); have qq97 := (fun
                                          (qq54 : ¬Tropic.Cmp qq5 qq20 qq10 qq11) => have qq94 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro qq5 qq13 7 qq11 23 rfl rfl) qq54 :); have qq95 := (Tropic.Lin.plus _ _ _ _
                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) qq93 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) qq94 :); (Tropic.Lin.finish qq5 qq13 false qq10 false (Tropic.Pack.spot (Nat.pow 23 5))
                                          (Tropic.spot_intro qq5 qq13 5 qq10 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5))
                                          (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 10)))
                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 11)))
                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                          (Nat.pow 23 13)))))) (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))))
                                          (Tropic.Lin.plus _ _ _ _ _ qq89 _ qq95) 0 (@Tropic.checked qq5 qq13 _ 23 rfl rfl) qq61 :) :); have qq98 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq13 5 qq10 23 rfl rfl) _ _
                                          (Tropic.spot_intro qq5 qq13 7 qq11 23 rfl rfl) (Classical.byContradiction qq97) qq61 (Tropic.Mag.twoMark qq5 qq9) :); have qq109 := (fun (qq107 : Tropic.Good qq5 true false qq11) =>
                                          Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq97) qq61 (Tropic.Step.sign_zero _ _ qq107 qq73) :); have qq111 := (fun (qq99 : ¬Tropic.Cmp qq5 qq20 qq11 quoteMesh⁻¹) =>
                                          have qq101 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Lin.ofSmall _ _ true _ true _ _ qq49 qq99) 2 :); have qq103 := (Tropic.Lin.plus _ _ _ _
                                          (Tropic.Pack.spot (Nat.pow 23 16)) qq102 _ qq101 :); have qq104 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 12)) qq100 _ qq103 :); (Tropic.Lin.finish qq5 qq13 true qq11 false
                                          (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.spot_intro qq5 qq13 7 qq11 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                          (Tropic.Pack.spot (Nat.pow 23 14)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                          (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                          (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
                                          (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13)))) 2))) (Tropic.Pack.spot (Nat.pow 23 15))) (Tropic.Pack.plus
                                          (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) 2))))
                                          (Tropic.Lin.plus _ _ _ _ _ qq106 _ qq104) 1 (@Tropic.checked qq5 qq13 _ 23 rfl rfl) qq109 :) :); have qq112 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq97) qq61 :);
                                          have qq113 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq13 7 qq11 23 rfl rfl) _ _ qq49 (Classical.byContradiction qq111) qq112 (Tropic.Mag.twoMark qq5 qq9) :);
                                          have qq114 := (Tropic.Mag.plus _ _ _ _ qq53 _ (Tropic.Mag.plus _ _ _ _ qq98 _ qq113) :); have qq115 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq15 _ qq47) _ qq114 :);
                                          have qq117 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq5 qq13 1 qq6 23 rfl rfl) _ _ qq48 qq51 qq8 _ qq115 qq116 :); (Tropic.Mag.finish _ _ qq117 :)
                                        exact Classical.byContradiction qq118)
  have l : y =ₐ[z.G.v] Quote.y c := by (set_option backward.isDefEq.respectTransparency false in
                                        let qq2 := Scale.v z.G
                                        have qq3 := And.right (And.right (Settings.gaps z.toSettings))
                                        have qq4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                        let qq5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq4 }
                                        let qq6 := Tropic.Step.one qq5
                                        have qq7 := @Iff.mp _ (¬Tropic.Cmp qq5 (Scale.v z.u) z.bar qq6) (@Iff.refl _) (@And.left _ _ (And.right (Settings.gaps z.toSettings)))
                                        have qq8 := Tropic.Step.cmp_link qq5 (Scale.v z.r) z.bar qq6 (And.left (And.right qq3)) (Tropic.Step.cmp_z _ _ _ _ qq7)
                                        let qq9 := Slack 600000000
                                        let qq10 := y - Quote.y c
                                        let qq11 := quoteMesh⁻¹
                                        have qq12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
                                        let qq13 := Quote.y c - (y + 8 * qq11)
                                        let qq14 := |qq13|
                                        let qq15 := Tropic.Op.sub qq5 qq14 qq11
                                        let qq16 := Tropic.Op.sub qq5 qq14 (Tropic.Op.neg qq5 qq13)
                                        let qq17 : (Tropic.Basis qq5) := { base := 39, env := Tropic.fork qq5 8 (Tropic.fork qq5 3 (Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => Tropic.Step.cost qq5 qq2) fun h => qq6) (Tropic.fork qq5 2
                                                                             (fun h => qq2) fun h => Scale.v (SlackS 600000000))) (Tropic.fork qq5 5 (Tropic.fork qq5 4 (fun h => Slack 590000000) fun h => qq10) (Tropic.fork qq5 6 (fun h =>
                                                                             qq11) (Tropic.fork qq5 7 (fun h => qq15) fun h => Tropic.Op.sub qq5 qq2 (Scale.v (SlackS 600000000)))))) (Tropic.fork qq5 13 (Tropic.fork qq5 10 (Tropic.fork qq5 9
                                          (fun h => Quote.y c) fun h => y) (Tropic.fork qq5 11 (fun h => 8 * qq11) (Tropic.fork qq5 12 (fun h => y + 8 * qq11) fun h => qq13))) (Tropic.fork qq5 15 (Tropic.fork qq5 14 (fun h =>
                                          Tropic.Op.neg qq5 qq13) fun h => Tropic.Step.zero qq5) (Tropic.fork qq5 16 (fun h => qq16) (Tropic.fork qq5 17 (fun h => qq14) fun h => Tropic.Op.sub qq5 qq14 qq13)))) }
                                        have qq18 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq5 qq17 1 qq6 39 rfl rfl)
                                        have qq19 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ qq9 _ qq18) 2
                                        have qq22 := Tropic.Mag.ofUnit _ _ qq9 _ (Tropic.Mag.negUnit _ _ _ qq18)
                                        let qq24 := Tropic.Step.two qq5
                                        have qq25 := Tropic.Mag.ofUnit _ _ qq24 _ (Tropic.Mag.negUnit _ _ _ qq18)
                                        have qq26 := @Iff.mp _ (¬Tropic.Cmp qq5 (Scale.v z.h) qq2 qq6) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (And.right qq3)))
                                        have qq27 := Tropic.Step.cmp_link _ qq24 _ _ (Tropic.Step.cost_lb qq5 qq2) (Tropic.Step.cmp_z _ _ _ _ qq26)
                                        have qq33 := @Iff.mp _ (¬Tropic.Cmp qq5 qq24 qq2 qq6) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                        have qq34 := Tropic.checked qq5 qq17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                          (Nat.pow 39 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                          (Nat.pow 39 2))))))) 39 rfl rfl
                                        have qq36 := fun (qq23 : Tropic.Cmp qq5 qq24 (Tropic.Step.cost qq5 qq2) qq6) => have qq28 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq5 qq17 0 _ 39 rfl rfl) _ _
                                          (Tropic.spot_intro qq5 qq17 1 qq6 39 rfl rfl) qq23 qq27 (Tropic.Mag.rootMark qq5 qq24) :); have qq29 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq5 qq17 0 _ 39 rfl rfl) _
                                          (Tropic.Mag.plus _ _ _ _ qq25 _ qq28) (@Tropic.checked qq5 qq17 _ 39 rfl rfl) :); have qq30 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq5 qq17 0 _ 39 rfl rfl) qq29 :);
                                          have qq31 := (Tropic.Mag.plus _ _ _ _ qq30 _ (@Tropic.Mag.weak qq5 qq17 qq24 qq24 qq2 _ (Tropic.spot_intro qq5 qq17 2 qq2 39 rfl rfl) _ _ (@Tropic.spot_intro qq5 qq17 0 _ 39 rfl rfl)
                                          (Tropic.Step.cost_lb qq5 qq2) (Tropic.Step.cmp_z _ _ _ _ qq26) (Tropic.Mag.rootMark qq5 qq24)) :); have qq32 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq24 _ qq18) _ qq31 :);
                                          have qq35 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq5 qq17 1 qq6 39 rfl rfl) _ _ (Tropic.spot_intro qq5 qq17 2 qq2 39 rfl rfl) qq33 qq8 _ qq32 qq34 :); (Tropic.Mag.finish _ _ qq35 :)
                                        have qq37 := Tropic.Mag.weak _ _ _ qq24 _ _ (@Tropic.spot_intro qq5 qq17 0 _ 39 rfl rfl) _ _ (Tropic.spot_intro qq5 qq17 2 qq2 39 rfl rfl) (Tropic.Step.cost_ub _ _ qq36) qq27
                                          (Tropic.Mag.twoMark qq5 qq9)
                                        have qq38 := Tropic.spot_intro qq5 qq17 3 (Scale.v (SlackS 600000000)) 39 rfl rfl
                                        have qq41 := Tropic.Lin.ofGood _ _ false qq2 true _ _ (@Tropic.spot_intro qq5 qq17 8 _ 39 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.eqSub qq5 qq2 _) gm)
                                        have qq45 := fun (qq39 : ¬Tropic.Cmp qq5 qq24 qq2 (Scale.v (SlackS 600000000))) => have qq40 := (Tropic.Lin.ofSmall _ _ false _ true _ _ qq38 qq39 :); have qq42 := (Tropic.Lin.plus _ _ _ _
                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 3))) qq40 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8))) qq41 :); have qq43 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq5 qq17 _ qq2 _
                                          (@Tropic.Lin.radd qq5 qq17 _ _ (@Tropic.spot_intro qq5 qq17 8 _ 39 rfl rfl) _ _ qq38 qq2 _ (Tropic.spot_intro qq5 qq17 2 qq2 39 rfl rfl) (@Tropic.Op.subRow qq5 qq2 _))) _ qq42 :);
                                          (Tropic.Lin.finish qq5 qq17 false qq2 true (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.spot_intro qq5 qq17 2 qq2 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                             (Nat.pow 39 8)) (Tropic.Pack.spot (Nat.pow 39 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 3))) (Tropic.Pack.swap
                                             (Tropic.Pack.spot (Nat.pow 39 8))))) qq43 0 (@Tropic.checked qq5 qq17 _ 39 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ qq26) :)
                                        have qq46 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq45) (Tropic.Step.cmp_z _ _ _ _ qq26)
                                        have qq47 := Tropic.Mag.weak _ _ _ _ _ _ qq38 _ _ (Tropic.spot_intro qq5 qq17 1 qq6 39 rfl rfl) (@And.left _ _ (@SlackS_cmp _)) qq46 (Tropic.Mag.rootMark qq5 qq9)
                                        have qq48 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq17 2 qq2 39 rfl rfl) _ _ qq38 (Classical.byContradiction qq45) (Tropic.Step.cmp_z _ _ _ _ qq26) (Tropic.Mag.twoMark qq5 qq9)
                                        have qq49 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq22 _ qq37) _ (Tropic.Mag.plus _ _ _ _ qq47 _ qq48)
                                        have qq50 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq5 qq17 0 _ 39 rfl rfl) _ qq49 (@Tropic.checked qq5 qq17 _ 39 rfl rfl)
                                        have qq52 := Tropic.spot_intro qq5 qq17 4 (Slack 590000000) 39 rfl rfl
                                        have qq53 := @Nat.le_of_ble_eq_true (Nat.succ 590000000) 600000000 rfl
                                        have qq54 := @Iff.mp _ (¬Tropic.Cmp qq5 qq9 (Slack 590000000) qq6) (@Iff.refl _) (Slack_gap qq53)
                                        have qq55 := Tropic.Mag.ofInv _ _ _ _ qq52 _ _ (Tropic.spot_intro qq5 qq17 6 qq11 39 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ qq54)
                                        have qq56 := Tropic.Mag.ofUnit _ _ qq9 _ (Tropic.Mag.negUnit _ _ _ qq55)
                                        have qq58 := Tropic.spot_intro qq5 qq17 11 (8 * qq11) 39 rfl rfl
                                        have qq59 := Tropic.Op.scaleMul qq5 8 qq11 (8 * qq11) 1 8 rfl (Tropic.Op.castRow qq5 8)
                                        have qq60 := Tropic.Lin.rscale _ _ _ _ qq58 _ _ (Tropic.spot_intro qq5 qq17 6 qq11 39 rfl rfl) _ _ qq59
                                        have qq61 := Tropic.Lin.rzPlus _ _ _ qq60 _ (@Tropic.Lin.rzNeg qq5 qq17 _ (@Tropic.Lin.radd qq5 qq17 y _ (@Tropic.spot_intro qq5 qq17 10 y 39 rfl rfl) _ _ qq58 _ _
                                          (@Tropic.spot_intro qq5 qq17 12 _ 39 rfl rfl) rfl))
                                        have qq62 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq5 qq17 _ (@Tropic.Lin.radd qq5 qq17 qq10 _ (Tropic.spot_intro qq5 qq17 5 qq10 39 rfl rfl) _ _ (@Tropic.spot_intro qq5 qq17 9 _ 39 rfl rfl) y _
                                          (@Tropic.spot_intro qq5 qq17 10 y 39 rfl rfl) (@Tropic.Op.subRow qq5 y _))) _ qq61
                                        have qq63 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq5 qq17 _ (@Tropic.Lin.radd qq5 qq17 qq13 _ (@Tropic.spot_intro qq5 qq17 13 qq13 39 rfl rfl) _ _
                                          (@Tropic.spot_intro qq5 qq17 12 _ 39 rfl rfl) _ _ (@Tropic.spot_intro qq5 qq17 9 _ 39 rfl rfl) (@Tropic.Op.subRow qq5 _ _))) _ (@Tropic.Lin.radd qq5 qq17 _ _
                                          (@Tropic.spot_intro qq5 qq17 14 _ 39 rfl rfl) qq13 _ (@Tropic.spot_intro qq5 qq17 13 qq13 39 rfl rfl) _ _ (@Tropic.spot_intro qq5 qq17 15 _ 39 rfl rfl) (@Tropic.Op.negRow qq5 qq13))
                                        have qq64 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq5 qq17 7 qq15 39 rfl rfl) _ _ (Tropic.spot_intro qq5 qq17 6 qq11 39 rfl rfl) _ _ (Tropic.spot_intro qq5 qq17 17 qq14 39 rfl rfl)
                                          (Tropic.Op.subRow qq5 qq14 qq11)
                                        have qq65 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq5 qq17 _ (@Tropic.Lin.radd qq5 qq17 qq16 _ (@Tropic.spot_intro qq5 qq17 16 qq16 39 rfl rfl) _ _
                                          (@Tropic.spot_intro qq5 qq17 14 _ 39 rfl rfl) qq14 _ (@Tropic.spot_intro qq5 qq17 17 qq14 39 rfl rfl) (@Tropic.Op.subRow qq5 qq14 _))) _ qq64
                                        have qq66 := Tropic.Lin.rzPlus _ _ _ qq62 _ (Tropic.Lin.rzPlus _ _ _ qq63 _ qq65)
                                        have qq67 := Tropic.spot_intro qq5 qq17 15 (Tropic.Step.zero qq5) 39 rfl rfl
                                        have qq68 := Tropic.Lin.ofGood _ _ false qq10 false _ _ qq67 rfl
                                        have qq69 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false qq10 _ qq66) (Tropic.Pack.spot (Nat.pow 39 15)) qq68
                                        have qq80 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq5 qq17 _ _ (@Tropic.spot_intro qq5 qq17 14 _ 39 rfl rfl) qq13 _ (@Tropic.spot_intro qq5 qq17 13 qq13 39 rfl rfl) _ _ qq67
                                          (@Tropic.Op.negRow qq5 qq13)) _ (@Tropic.Lin.rzNeg qq5 qq17 _ (@Tropic.Lin.radd qq5 qq17 _ _ (@Tropic.spot_intro qq5 qq17 18 _ 39 rfl rfl) qq13 _
                                          (@Tropic.spot_intro qq5 qq17 13 qq13 39 rfl rfl) qq14 _ (Tropic.spot_intro qq5 qq17 17 qq14 39 rfl rfl) (@Tropic.Op.subRow qq5 qq14 qq13)))
                                        have qq81 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq5 qq17 _ (@Tropic.Lin.radd qq5 qq17 qq16 _ (Tropic.spot_intro qq5 qq17 16 qq16 39 rfl rfl) _ _
                                          (@Tropic.spot_intro qq5 qq17 14 _ 39 rfl rfl) qq14 _ (Tropic.spot_intro qq5 qq17 17 qq14 39 rfl rfl) (@Tropic.Op.subRow qq5 qq14 _))) _ (@Tropic.Lin.rzTimes qq5 qq17 _ qq64 2)
                                        have qq82 := Tropic.Lin.ofZero _ _ true qq16 _ (Tropic.Lin.rzPlus _ _ _ qq80 _ qq81)
                                        have qq83 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero qq5)
                                        have qq84 := Tropic.Lin.ofGood _ _ _ qq16 _ _ _ qq67 (Tropic.Step.of_zero _ _ false qq83)
                                        have qq85 := Tropic.Lin.plus _ _ _ _ _ qq82 (Tropic.Pack.spot (Nat.pow 39 15)) qq84
                                        have qq88 := @Iff.mp _ (Tropic.Good qq5 true true qq15) (Tropic.Op.leSub qq5 qq14 qq11) v
                                        have qq89 := Tropic.Lin.ofGood _ _ _ qq16 _ _ _ (Tropic.spot_intro qq5 qq17 7 qq15 39 rfl rfl) qq88
                                        have qq90 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7))) qq89 2
                                        have qq91 := Tropic.Lin.ofGood _ _ true qq16 false _ _ (@Tropic.spot_intro qq5 qq17 18 _ 39 rfl rfl) (@Tropic.Op.maxX qq5 qq13 _)
                                        have qq92 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 18)) qq91 _ qq90
                                        have qq114 := Tropic.Lin.ofGood _ _ true qq15 false _ _ (Tropic.spot_intro qq5 qq17 16 qq16 39 rfl rfl) (@Tropic.Op.maxY qq5 qq13 _)
                                        have qq115 := Tropic.Lin.ofGood _ _ true qq15 false _ _ (@Tropic.spot_intro qq5 qq17 18 _ 39 rfl rfl) (@Tropic.Op.maxX qq5 qq13 _)
                                        have qq116 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 18)) qq115 (Tropic.Pack.spot (Nat.pow 39 16)) qq114
                                        have qq117 := Tropic.Lin.ofGood _ _ _ qq15 _ _ _ qq67 (Tropic.Step.of_zero _ _ false qq83)
                                        have qq118 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq5 qq17 _ qq15 _ (Tropic.Lin.rzPlus _ _ _ qq80 _ qq81)) (Tropic.Pack.spot (Nat.pow 39 15)) qq117
                                        have qq129 := Tropic.checked qq5 qq17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 1)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 1)) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 1))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 4)) (Tropic.Pack.spot (Nat.pow 39 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 7)) (Tropic.Pack.swap (Tropic.Pack.spot
                                          (Nat.pow 39 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7)))))))) 39 rfl rfl
                                        have qq131 := fun (qq1 : ¬AlmostEq qq2 y (Quote.y c)) => have qq21 := (fun (qq20 : ¬Tropic.Cmp qq5 qq2 qq6 qq10) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq20) :); have qq51 := (Tropic.Mag.weak _ _ _ _ _ _
                                          (Tropic.spot_intro qq5 qq17 1 qq6 39 rfl rfl) _ _ (Tropic.spot_intro qq5 qq17 5 qq10 39 rfl rfl) (Classical.byContradiction qq21) qq8 qq50 :); have qq73 := (fun
                                          (qq70 : Tropic.Cmp qq5 qq24 qq10 qq11) => have qq71 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq19 _ qq51) _ (@Tropic.Mag.plus qq5 qq17 qq9 _ qq56 _
                                          (@Tropic.Mag.weak qq5 qq17 qq9 qq24 qq10 _ (Tropic.spot_intro qq5 qq17 5 qq10 39 rfl rfl) qq11 _ (Tropic.spot_intro qq5 qq17 6 qq11 39 rfl rfl) qq70 (@Tropic.Step.cmp_link qq5 qq2 qq6 qq10
                                          (Classical.byContradiction qq21) qq8) (Tropic.Mag.twoMark qq5 qq9))) :); have qq72 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq5 qq17 1 qq6 39 rfl rfl) _ _ qq52 qq54 qq8 _ qq71
                                          (@Tropic.checked qq5 qq17 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ qq72 :) :); have qq74 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq5 qq17 6 qq11 39 rfl rfl) qq73 :);
                                          have qq75 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 6)) qq74 7 :); have qq77 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq21) qq8 :); have qq103 := (fun
                                          (qq76 : Tropic.Cmp qq5 qq24 qq10 qq16) => have qq78 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq17 5 qq10 39 rfl rfl) _ _ (Tropic.spot_intro qq5 qq17 16 qq16 39 rfl rfl) qq76 qq77
                                          (Tropic.Mag.twoMark qq5 qq9) :); have qq96 := (fun (qq94 : Tropic.Good qq5 true true qq16) => have qq95 := (Tropic.Step.sign_zero _ qq16 (@Tropic.Op.maxY qq5 qq13 _) qq94 :);
                                          (Tropic.Step.cmp_link _ _ _ _ qq76 qq77 qq95 :) :); have qq98 := (fun (qq79 : ¬Tropic.Cmp qq5 qq24 qq16 qq11) => have qq86 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                          (Tropic.spot_intro qq5 qq17 6 qq11 39 rfl rfl) qq79 :); have qq87 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 6))) qq86 2 :);
                                          have qq93 := (Tropic.Lin.plus _ _ _ _ _ qq85 _ (Tropic.Lin.plus _ _ _ _ _ qq87 _ qq92) :); (Tropic.Lin.finish qq5 qq17 true qq16 true (Tropic.Pack.spot (Nat.pow 39 16))
                                          (Tropic.spot_intro qq5 qq17 16 qq16 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 14))
                                          (Tropic.Pack.spot (Nat.pow 39 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 18)) (Tropic.Pack.spot
                                          (Nat.pow 39 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 17)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 16))
                                          (Tropic.Pack.spot (Nat.pow 39 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 17))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 7)) (Tropic.Pack.spot
                                          (Nat.pow 39 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 17)))) 2))) (Tropic.Pack.spot (Nat.pow 39 15))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                          (Nat.pow 39 6))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 18)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7))) 2)))) qq93 0
                                          (@Tropic.checked qq5 qq17 _ 39 rfl rfl) qq96 :) :); have qq99 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq17 16 qq16 39 rfl rfl) _ _ (Tropic.spot_intro qq5 qq17 6 qq11 39 rfl rfl)
                                          (Classical.byContradiction qq98) (Tropic.Step.cmp_link _ _ _ _ qq76 qq77) (Tropic.Mag.twoMark qq5 qq9) :); have qq100 := (Tropic.Mag.plus _ _ _ _ qq56 _ (Tropic.Mag.plus _ _ _ _ qq78 _ qq99) :);
                                          have qq101 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq19 _ qq51) _ qq100 :); have qq102 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                          (Tropic.spot_intro qq5 qq17 1 qq6 39 rfl rfl) _ _ qq52 qq54 qq8 _ qq101 (@Tropic.checked qq5 qq17 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ qq102 :) :);
                                          have qq104 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq5 qq17 16 qq16 39 rfl rfl) qq103 :); have qq109 := (fun (qq57 : ¬Tropic.Cmp qq5 qq24 qq10 qq15) =>
                                          have qq105 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro qq5 qq17 7 qq15 39 rfl rfl) qq57 :); have qq106 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 16)) qq104
                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7))) qq105 :); have qq107 := (Tropic.Lin.plus _ _ _ _ _ qq69 _ (Tropic.Lin.plus _ _ _ _ _ qq75 _ qq106) :);
                                          (Tropic.Lin.finish qq5 qq17 false qq10 true (Tropic.Pack.spot (Nat.pow 39 5)) (Tropic.spot_intro qq5 qq17 5 qq10 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 5)) (Tropic.Pack.spot (Nat.pow 39 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 10))))) (Tropic.Pack.plus
                                          (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 6)) 8))) (Tropic.Pack.swap (Tropic.Pack.plus
                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 10)) (Tropic.Pack.spot (Nat.pow 39 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 12))))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 13)) (Tropic.Pack.spot (Nat.pow 39 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9))))) (Tropic.Pack.plus
                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 14)) (Tropic.Pack.spot (Nat.pow 39 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 16)) (Tropic.Pack.spot (Nat.pow 39 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                          (Nat.pow 39 7)) (Tropic.Pack.spot (Nat.pow 39 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 17))))))) (Tropic.Pack.spot (Nat.pow 39 15))) (Tropic.Pack.plus (Tropic.Pack.times
                                          (Tropic.Pack.spot (Nat.pow 39 6)) 7) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7)))))) qq107 0
                                          (@Tropic.checked qq5 qq17 _ 39 rfl rfl) qq77 :) :); have qq110 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq17 5 qq10 39 rfl rfl) _ _ (Tropic.spot_intro qq5 qq17 7 qq15 39 rfl rfl)
                                          (Classical.byContradiction qq109) qq77 (Tropic.Mag.twoMark qq5 qq9) :); have qq122 := (fun (qq120 : Tropic.Good qq5 true false qq15) => Tropic.Step.cmp_link _ _ _ _
                                          (Classical.byContradiction qq109) qq77 (Tropic.Step.sign_zero _ _ qq120 qq88) :); have qq124 := (fun (qq111 : ¬Tropic.Cmp qq5 qq24 qq15 qq11) => have qq112 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                          (Tropic.spot_intro qq5 qq17 6 qq11 39 rfl rfl) qq111 :); have qq113 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 6))) qq112 2 :);
                                          have qq119 := (Tropic.Lin.plus _ _ _ _ _ qq118 _ (Tropic.Lin.plus _ _ _ _ _ qq113 _ qq116) :); (Tropic.Lin.finish qq5 qq17 true qq15 false (Tropic.Pack.spot (Nat.pow 39 7))
                                          (Tropic.spot_intro qq5 qq17 7 qq15 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 14))
                                          (Tropic.Pack.spot (Nat.pow 39 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 18)) (Tropic.Pack.spot
                                          (Nat.pow 39 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 17)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 16))
                                          (Tropic.Pack.spot (Nat.pow 39 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 17))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 7)) (Tropic.Pack.spot
                                          (Nat.pow 39 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 17)))) 2))) (Tropic.Pack.spot (Nat.pow 39 15))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                          (Nat.pow 39 6))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 18)) (Tropic.Pack.spot (Nat.pow 39 16))))) qq119 1 (@Tropic.checked qq5 qq17 _ 39 rfl rfl) qq122 :) :);
                                          have qq125 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq109) qq77 :); have qq126 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq17 7 qq15 39 rfl rfl) _ _
                                          (Tropic.spot_intro qq5 qq17 6 qq11 39 rfl rfl) (Classical.byContradiction qq124) qq125 (Tropic.Mag.twoMark qq5 qq9) :); have qq127 := (Tropic.Mag.plus _ _ _ _ qq56 _
                                          (Tropic.Mag.plus _ _ _ _ qq110 _ qq126) :); have qq128 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq19 _ qq51) _ qq127 :); have qq130 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                          (Tropic.spot_intro qq5 qq17 1 qq6 39 rfl rfl) _ _ qq52 qq54 qq8 _ qq128 qq129 :); (Tropic.Mag.finish _ _ qq130 :)
                                        exact Classical.byContradiction qq131)
  obtain ⟨ls,_,wx,_,wy,_⟩ := lc
  refine ⟨⟨hs,ls,m,by (set_option backward.isDefEq.respectTransparency false in
                       let qq2 := Scale.v z.G
                       have qq3 := And.right (And.right (Settings.gaps z.toSettings))
                       have qq4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                       let qq5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq4 }
                       let qq6 := Tropic.Step.one qq5
                       have qq7 := @Iff.mp _ (¬Tropic.Cmp qq5 (Scale.v z.u) z.bar qq6) (@Iff.refl _) (@And.left _ _ (And.right (Settings.gaps z.toSettings)))
                       have qq8 := Tropic.Step.cmp_link qq5 (Scale.v z.r) z.bar qq6 (And.left (And.right qq3)) (Tropic.Step.cmp_z _ _ _ _ qq7)
                       let qq9 := Slack 600000000
                       let qq10 := Slot.a s - Slot.a (Quote.s c)
                       let qq11 := Slot.a (Quote.s c) - Slot.a s
                       let qq12 := Tropic.Op.sub qq5 |qq11| quoteMesh⁻¹
                       let qq13 := Tropic.Op.sub qq5 |qq11| qq11
                       let qq14 : (Tropic.Basis qq5) := { base := 23, env := Tropic.fork qq5 7 (Tropic.fork qq5 3 (Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => Tropic.Step.cost qq5 qq2) fun h => qq6) (Tropic.fork qq5 2 (fun h => qq2)
                                                            fun h => Scale.v (SlackS 600000000))) (Tropic.fork qq5 5 (Tropic.fork qq5 4 (fun h => Slack 590000000) fun h => qq10) (Tropic.fork qq5 6 (fun h => quoteMesh⁻¹) fun h => qq12)))
                                                            (Tropic.fork qq5 11 (Tropic.fork qq5 9 (Tropic.fork qq5 8 (fun h => Tropic.Op.sub qq5 qq2 (Scale.v (SlackS 600000000))) fun h => HB.a (Slot.I (Quote.s c))) (Tropic.fork qq5 10
                         (fun h => HB.a (Slot.I s)) fun h => qq11)) (Tropic.fork qq5 13 (Tropic.fork qq5 12 (fun h => qq13) fun h => |qq11|) (Tropic.fork qq5 14 (fun h => Tropic.Op.neg qq5 qq11) (Tropic.fork qq5 15 (fun h =>
                         Tropic.Step.zero qq5) fun h => Tropic.Op.sub qq5 |qq11| (Tropic.Op.neg qq5 qq11))))) }
                       have qq15 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq5 qq14 1 qq6 23 rfl rfl)
                       have qq16 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ qq9 _ qq15) 2
                       have qq19 := Tropic.Mag.ofUnit _ _ qq9 _ (Tropic.Mag.negUnit _ _ _ qq15)
                       let qq21 := Tropic.Step.two qq5
                       have qq22 := Tropic.Mag.ofUnit _ _ qq21 _ (Tropic.Mag.negUnit _ _ _ qq15)
                       have qq23 := @Iff.mp _ (¬Tropic.Cmp qq5 (Scale.v z.h) qq2 qq6) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (And.right qq3)))
                       have qq24 := Tropic.Step.cmp_link _ qq21 _ _ (Tropic.Step.cost_lb qq5 qq2) (Tropic.Step.cmp_z _ _ _ _ qq23)
                       have qq30 := @Iff.mp _ (¬Tropic.Cmp qq5 qq21 qq2 qq6) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                       have qq31 := Tropic.checked qq5 qq14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1))
                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))))) 23 rfl rfl
                       have qq33 := fun (qq20 : Tropic.Cmp qq5 qq21 (Tropic.Step.cost qq5 qq2) qq6) => have qq25 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq5 qq14 0 _ 23 rfl rfl) _ _
                         (Tropic.spot_intro qq5 qq14 1 qq6 23 rfl rfl) qq20 qq24 (Tropic.Mag.rootMark qq5 qq21) :); have qq26 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq5 qq14 0 _ 23 rfl rfl) _
                         (Tropic.Mag.plus _ _ _ _ qq22 _ qq25) (@Tropic.checked qq5 qq14 _ 23 rfl rfl) :); have qq27 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq5 qq14 0 _ 23 rfl rfl) qq26 :);
                         have qq28 := (Tropic.Mag.plus _ _ _ _ qq27 _ (@Tropic.Mag.weak qq5 qq14 qq21 qq21 qq2 _ (Tropic.spot_intro qq5 qq14 2 qq2 23 rfl rfl) _ _ (@Tropic.spot_intro qq5 qq14 0 _ 23 rfl rfl) (Tropic.Step.cost_lb qq5 qq2)
                         (Tropic.Step.cmp_z _ _ _ _ qq23) (Tropic.Mag.rootMark qq5 qq21)) :); have qq29 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq21 _ qq15) _ qq28 :); have qq32 := (Tropic.Mag.forceOut _ _ _ _ _ _
                         (Tropic.spot_intro qq5 qq14 1 qq6 23 rfl rfl) _ _ (Tropic.spot_intro qq5 qq14 2 qq2 23 rfl rfl) qq30 qq8 _ qq29 qq31 :); (Tropic.Mag.finish _ _ qq32 :)
                       have qq34 := Tropic.Mag.weak _ _ _ qq21 _ _ (@Tropic.spot_intro qq5 qq14 0 _ 23 rfl rfl) _ _ (Tropic.spot_intro qq5 qq14 2 qq2 23 rfl rfl) (Tropic.Step.cost_ub _ _ qq33) qq24 (Tropic.Mag.twoMark qq5 qq9)
                       have qq35 := Tropic.spot_intro qq5 qq14 3 (Scale.v (SlackS 600000000)) 23 rfl rfl
                       have qq38 := Tropic.Lin.ofGood _ _ false qq2 true _ _ (@Tropic.spot_intro qq5 qq14 8 _ 23 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.eqSub qq5 qq2 _) gm)
                       have qq42 := fun (qq36 : ¬Tropic.Cmp qq5 qq21 qq2 (Scale.v (SlackS 600000000))) => have qq37 := (Tropic.Lin.ofSmall _ _ false _ true _ _ qq35 qq36 :); have qq39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                         (Tropic.Pack.spot (Nat.pow 23 3))) qq37 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) qq38 :); have qq40 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq5 qq14 _ qq2 _ (@Tropic.Lin.radd qq5 qq14 _ _
                         (@Tropic.spot_intro qq5 qq14 8 _ 23 rfl rfl) _ _ qq35 qq2 _ (Tropic.spot_intro qq5 qq14 2 qq2 23 rfl rfl) (@Tropic.Op.subRow qq5 qq2 _))) _ qq39 :);
                         (Tropic.Lin.finish qq5 qq14 false qq2 true (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro qq5 qq14 2 qq2 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8))
                            (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 23 8))))) qq40 0 (@Tropic.checked qq5 qq14 _ 23 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ qq23) :)
                       have qq43 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq42) (Tropic.Step.cmp_z _ _ _ _ qq23)
                       have qq44 := Tropic.Mag.weak _ _ _ _ _ _ qq35 _ _ (Tropic.spot_intro qq5 qq14 1 qq6 23 rfl rfl) (@And.left _ _ (@SlackS_cmp _)) qq43 (Tropic.Mag.rootMark qq5 qq9)
                       have qq45 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq14 2 qq2 23 rfl rfl) _ _ qq35 (Classical.byContradiction qq42) (Tropic.Step.cmp_z _ _ _ _ qq23) (Tropic.Mag.twoMark qq5 qq9)
                       have qq46 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq19 _ qq34) _ (Tropic.Mag.plus _ _ _ _ qq44 _ qq45)
                       have qq47 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq5 qq14 0 _ 23 rfl rfl) _ qq46 (@Tropic.checked qq5 qq14 _ 23 rfl rfl)
                       have qq49 := Tropic.spot_intro qq5 qq14 4 (Slack 590000000) 23 rfl rfl
                       have qq50 := Tropic.spot_intro qq5 qq14 6 (quoteMesh⁻¹) 23 rfl rfl
                       have qq51 := @Nat.le_of_ble_eq_true (Nat.succ 590000000) 600000000 rfl
                       have qq52 := @Iff.mp _ (¬Tropic.Cmp qq5 qq9 (Slack 590000000) qq6) (@Iff.refl _) (Slack_gap qq51)
                       have qq53 := Tropic.Mag.ofInv _ _ _ _ qq49 _ _ qq50 rfl (Tropic.Step.cmp_z _ _ _ _ qq52)
                       have qq54 := Tropic.Mag.ofUnit _ _ qq9 _ (Tropic.Mag.negUnit _ _ _ qq53)
                       have qq56 := Tropic.spot_intro qq5 qq14 13 (|qq11|) 23 rfl rfl
                       have qq57 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq5 qq14 7 qq12 23 rfl rfl) _ _ qq50 _ _ qq56 (Tropic.Op.subRow qq5 (|qq11|) (quoteMesh⁻¹))
                       have qq58 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq5 qq14 _ (@Tropic.Lin.radd qq5 qq14 qq13 _ (@Tropic.spot_intro qq5 qq14 12 qq13 23 rfl rfl) qq11 _ (@Tropic.spot_intro qq5 qq14 11 qq11 23 rfl rfl) _ _
                         (@Tropic.spot_intro qq5 qq14 13 _ 23 rfl rfl) (@Tropic.Op.subRow qq5 _ qq11))) _ qq57
                       have qq59 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus qq5 qq14 _ (@Tropic.Lin.radd qq5 qq14 qq10 _ (Tropic.spot_intro qq5 qq14 5 qq10 23 rfl rfl) _ _ (@Tropic.spot_intro qq5 qq14 9 _ 23 rfl rfl) _ _
                         (@Tropic.spot_intro qq5 qq14 10 _ 23 rfl rfl) (@Tropic.Op.subRow qq5 _ _)) _ (@Tropic.Lin.radd qq5 qq14 qq11 _ (@Tropic.spot_intro qq5 qq14 11 qq11 23 rfl rfl) _ _ (@Tropic.spot_intro qq5 qq14 10 _ 23 rfl rfl) _ _
                         (@Tropic.spot_intro qq5 qq14 9 _ 23 rfl rfl) (@Tropic.Op.subRow qq5 _ _))) _ qq58
                       have qq64 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq5 qq14 _ _ (@Tropic.spot_intro qq5 qq14 14 _ 23 rfl rfl) qq11 _ (@Tropic.spot_intro qq5 qq14 11 qq11 23 rfl rfl) _ _
                         (@Tropic.spot_intro qq5 qq14 15 _ 23 rfl rfl) (@Tropic.Op.negRow qq5 qq11)) _ (@Tropic.Lin.rzNeg qq5 qq14 _ (@Tropic.Lin.radd qq5 qq14 qq13 _ (Tropic.spot_intro qq5 qq14 12 qq13 23 rfl rfl) qq11 _
                         (@Tropic.spot_intro qq5 qq14 11 qq11 23 rfl rfl) _ _ qq56 (@Tropic.Op.subRow qq5 _ qq11)))
                       have qq65 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq5 qq14 _ (@Tropic.Lin.radd qq5 qq14 _ _ (@Tropic.spot_intro qq5 qq14 16 _ 23 rfl rfl) _ _ (@Tropic.spot_intro qq5 qq14 14 _ 23 rfl rfl) _ _ qq56
                         (@Tropic.Op.subRow qq5 _ _))) _ (@Tropic.Lin.rzTimes qq5 qq14 _ qq57 2)
                       have qq66 := Tropic.Lin.ofZero _ _ true qq13 _ (Tropic.Lin.rzPlus _ _ _ qq64 _ qq65)
                       have qq67 := Tropic.spot_intro qq5 qq14 15 (Tropic.Step.zero qq5) 23 rfl rfl
                       have qq68 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero qq5)
                       have qq69 := Tropic.Lin.ofGood _ _ _ qq13 _ _ _ qq67 (Tropic.Step.of_zero _ _ false qq68)
                       have qq70 := Tropic.Lin.plus _ _ _ _ _ qq66 (Tropic.Pack.spot (Nat.pow 23 15)) qq69
                       have qq72 := @Iff.mp _ (Tropic.Good qq5 true true qq12) (Tropic.Op.leSub qq5 (|qq11|) (quoteMesh⁻¹)) a
                       have qq73 := Tropic.Lin.ofGood _ _ _ qq13 _ _ _ (Tropic.spot_intro qq5 qq14 7 qq12 23 rfl rfl) qq72
                       have qq74 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) qq73 2
                       have qq75 := Tropic.Lin.ofGood _ _ true qq13 false _ _ (@Tropic.spot_intro qq5 qq14 16 _ 23 rfl rfl) (@Tropic.Op.maxY qq5 qq11 _)
                       have qq99 := Tropic.Lin.ofGood _ _ true qq12 false _ _ (Tropic.spot_intro qq5 qq14 12 qq13 23 rfl rfl) (@Tropic.Op.maxX qq5 qq11 _)
                       have qq101 := Tropic.Lin.ofGood _ _ true qq12 false _ _ (@Tropic.spot_intro qq5 qq14 16 _ 23 rfl rfl) (@Tropic.Op.maxY qq5 qq11 _)
                       have qq104 := Tropic.Lin.ofGood _ _ _ qq12 _ _ _ qq67 (Tropic.Step.of_zero _ _ false qq68)
                       have qq105 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq5 qq14 _ qq12 _ (Tropic.Lin.rzPlus _ _ _ qq64 _ qq65)) (Tropic.Pack.spot (Nat.pow 23 15)) qq104
                       have qq115 := Tropic.checked qq5 qq14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                         (Tropic.Pack.spot (Nat.pow 23 1)) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot
                         (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.spot
                         (Nat.pow 23 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))))))) 23 rfl rfl
                       have qq117 := fun (qq1 : ¬AlmostEq qq2 (Slot.a s) (Slot.a (Quote.s c))) => have qq18 := (fun (qq17 : ¬Tropic.Cmp qq5 qq2 qq6 qq10) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq17) :); have qq48 := (Tropic.Mag.weak _ _ _ _ _ _
                         (Tropic.spot_intro qq5 qq14 1 qq6 23 rfl rfl) _ _ (Tropic.spot_intro qq5 qq14 5 qq10 23 rfl rfl) (Classical.byContradiction qq18) qq8 qq47 :); have qq61 := (Tropic.Step.cmp_link _ _ _ _
                         (Classical.byContradiction qq18) qq8 :); have qq86 := (fun (qq60 : Tropic.Cmp qq5 qq21 qq10 qq13) => have qq62 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq14 5 qq10 23 rfl rfl) _ _
                         (Tropic.spot_intro qq5 qq14 12 qq13 23 rfl rfl) qq60 qq61 (Tropic.Mag.twoMark qq5 qq9) :); have qq79 := (fun (qq77 : Tropic.Good qq5 true true qq13) => have qq78 := (Tropic.Step.sign_zero _ qq13
                         (@Tropic.Op.maxX qq5 qq11 _) qq77 :); (Tropic.Step.cmp_link _ _ _ _ qq60 qq61 qq78 :) :); have qq81 := (fun (qq63 : ¬Tropic.Cmp qq5 qq21 qq13 quoteMesh⁻¹) => have qq71 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                         (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Lin.ofSmall _ _ true _ true _ _ qq50 qq63) 2 :); have qq76 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 16)) qq75 _ (Tropic.Lin.plus _ _ _ _ _ qq71 _ qq74) :);
                         (Tropic.Lin.finish qq5 qq14 true qq13 true (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.spot_intro qq5 qq14 12 qq13 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 14)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                         (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                         (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot
                         (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13)))) 2))) (Tropic.Pack.spot (Nat.pow 23 15))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.plus (Tropic.Pack.times
                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) 2)))) (Tropic.Lin.plus _ _ _ _ _ qq70 _ qq76) 0
                         (@Tropic.checked qq5 qq14 _ 23 rfl rfl) qq79 :) :); have qq82 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq14 12 qq13 23 rfl rfl) _ _ qq50 (Classical.byContradiction qq81)
                         (Tropic.Step.cmp_link _ _ _ _ qq60 qq61) (Tropic.Mag.twoMark qq5 qq9) :); have qq83 := (Tropic.Mag.plus _ _ _ _ qq54 _ (Tropic.Mag.plus _ _ _ _ qq62 _ qq82) :); have qq84 := (Tropic.Mag.plus _ _ _ _
                         (Tropic.Mag.plus _ _ _ _ qq16 _ qq48) _ qq83 :); have qq85 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq5 qq14 1 qq6 23 rfl rfl) _ _ qq49 qq52 qq8 _ qq84 (@Tropic.checked qq5 qq14 _ 23 rfl rfl) :);
                         (Tropic.Mag.finish _ _ qq85 :) :); have qq87 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq5 qq14 12 qq13 23 rfl rfl) qq86 :); have qq88 := (Tropic.Lin.plus _ _ _ _ _
                         (Tropic.Lin.ofZero _ _ false qq10 _ qq59) (Tropic.Pack.spot (Nat.pow 23 12)) qq87 :); have qq91 := (fun (qq89 : Tropic.Cmp qq5 qq21 qq10 quoteMesh⁻¹) => have qq90 := (Tropic.Mag.forceOut _ _ _ _ _ _
                         (Tropic.spot_intro qq5 qq14 1 qq6 23 rfl rfl) _ _ qq49 qq52 qq8 _ (@Tropic.Mag.plus qq5 qq14 qq9 _ (Tropic.Mag.plus _ _ _ _ qq16 _ qq48) _ (@Tropic.Mag.plus qq5 qq14 qq9 _ qq54 _
                         (@Tropic.Mag.weak qq5 qq14 qq9 qq21 qq10 _ (Tropic.spot_intro qq5 qq14 5 qq10 23 rfl rfl) _ _ qq50 qq89 qq61 (Tropic.Mag.twoMark qq5 qq9)))) (@Tropic.checked qq5 qq14 _ 23 rfl rfl) :);
                         (Tropic.Mag.finish _ _ qq90 :) :); have qq92 := (Tropic.Lin.ofSmall _ _ false _ true _ _ qq50 qq91 :); have qq96 := (fun (qq55 : ¬Tropic.Cmp qq5 qq21 qq10 qq12) =>
                         have qq93 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro qq5 qq14 7 qq12 23 rfl rfl) qq55 :); have qq94 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) qq92
                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) qq93 :); (Tropic.Lin.finish qq5 qq14 false qq10 false (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.spot_intro qq5 qq14 5 qq10 23 rfl rfl) (Tropic.Pack.plus
                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))
                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7))
                         (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13)))))) (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))
                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Lin.plus _ _ _ _ _ qq88 _ qq94) 0 (@Tropic.checked qq5 qq14 _ 23 rfl rfl) qq61 :) :); have qq97 := (Tropic.Mag.weak _ _ _ _ _ _
                         (Tropic.spot_intro qq5 qq14 5 qq10 23 rfl rfl) _ _ (Tropic.spot_intro qq5 qq14 7 qq12 23 rfl rfl) (Classical.byContradiction qq96) qq61 (Tropic.Mag.twoMark qq5 qq9) :); have qq108 := (fun
                         (qq106 : Tropic.Good qq5 true false qq12) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq96) qq61 (Tropic.Step.sign_zero _ _ qq106 qq72) :); have qq110 := (fun
                         (qq98 : ¬Tropic.Cmp qq5 qq21 qq12 quoteMesh⁻¹) => have qq100 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Lin.ofSmall _ _ true _ true _ _ qq50 qq98) 2 :);
                         have qq102 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 16)) qq101 _ qq100 :); have qq103 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 12)) qq99 _ qq102 :);
                         (Tropic.Lin.finish qq5 qq14 true qq12 false (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.spot_intro qq5 qq14 7 qq12 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 14)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                         (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                         (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot
                         (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13)))) 2))) (Tropic.Pack.spot (Nat.pow 23 15))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.plus (Tropic.Pack.spot
                         (Nat.pow 23 16)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) 2)))) (Tropic.Lin.plus _ _ _ _ _ qq105 _ qq103) 1 (@Tropic.checked qq5 qq14 _ 23 rfl rfl) qq108 :) :);
                         have qq111 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq96) qq61 :); have qq112 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq14 7 qq12 23 rfl rfl) _ _ qq50
                         (Classical.byContradiction qq110) qq111 (Tropic.Mag.twoMark qq5 qq9) :); have qq113 := (Tropic.Mag.plus _ _ _ _ qq54 _ (Tropic.Mag.plus _ _ _ _ qq97 _ qq112) :); have qq114 := (Tropic.Mag.plus _ _ _ _
                         (Tropic.Mag.plus _ _ _ _ qq16 _ qq48) _ qq113 :); have qq116 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq5 qq14 1 qq6 23 rfl rfl) _ _ qq49 qq52 qq8 _ qq114 qq115 :); (Tropic.Mag.finish _ _ qq116 :)
                       exact Classical.byContradiction qq117), by (set_option backward.isDefEq.respectTransparency false in
                                                                   let qq2 := Scale.v z.G
                                                                   have qq3 := And.right (And.right (Settings.gaps z.toSettings))
                                                                   have qq4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                   let qq5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq4 }
                                                                   let qq6 := Tropic.Step.one qq5
                                                                   have qq7 := @Iff.mp _ (¬Tropic.Cmp qq5 (Scale.v z.u) z.bar qq6) (@Iff.refl _) (@And.left _ _ (And.right (Settings.gaps z.toSettings)))
                                                                   have qq8 := Tropic.Step.cmp_link qq5 (Scale.v z.r) z.bar qq6 (And.left (And.right qq3)) (Tropic.Step.cmp_z _ _ _ _ qq7)
                                                                   let qq9 := Slack 600000000
                                                                   let qq10 := Slot.b s - Slot.b (Quote.s c)
                                                                   let qq11 := Slot.b (Quote.s c) - Slot.b s
                                                                   let qq12 := Tropic.Op.sub qq5 |qq11| quoteMesh⁻¹
                                                                   let qq13 := Tropic.Op.sub qq5 |qq11| qq11
                                                                   let qq14 : (Tropic.Basis qq5) := { base := 23, env := Tropic.fork qq5 7 (Tropic.fork qq5 3 (Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => Tropic.Step.cost qq5 qq2) fun h =>
                                                                                                        qq6) (Tropic.fork qq5 2 (fun h => qq2) fun h => Scale.v (SlackS 600000000))) (Tropic.fork qq5 5 (Tropic.fork qq5 4 (fun h =>
                                                                                                        Slack 590000000) fun h => qq10) (Tropic.fork qq5 6 (fun h => quoteMesh⁻¹) fun h => qq12))) (Tropic.fork qq5 11 (Tropic.fork qq5 9
                                                                     (Tropic.fork qq5 8 (fun h => Tropic.Op.sub qq5 qq2 (Scale.v (SlackS 600000000))) fun h => HB.b (Slot.I (Quote.s c))) (Tropic.fork qq5 10 (fun h => HB.b (Slot.I s))
                                                                     fun h => qq11)) (Tropic.fork qq5 13 (Tropic.fork qq5 12 (fun h => qq13) fun h => |qq11|) (Tropic.fork qq5 14 (fun h => Tropic.Op.neg qq5 qq11) (Tropic.fork qq5 15
                                                                     (fun h => Tropic.Step.zero qq5) fun h => Tropic.Op.sub qq5 |qq11| (Tropic.Op.neg qq5 qq11))))) }
                                                                   have qq15 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq5 qq14 1 qq6 23 rfl rfl)
                                                                   have qq16 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ qq9 _ qq15) 2
                                                                   have qq19 := Tropic.Mag.ofUnit _ _ qq9 _ (Tropic.Mag.negUnit _ _ _ qq15)
                                                                   let qq21 := Tropic.Step.two qq5
                                                                   have qq22 := Tropic.Mag.ofUnit _ _ qq21 _ (Tropic.Mag.negUnit _ _ _ qq15)
                                                                   have qq23 := @Iff.mp _ (¬Tropic.Cmp qq5 (Scale.v z.h) qq2 qq6) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (And.right qq3)))
                                                                   have qq24 := Tropic.Step.cmp_link _ qq21 _ _ (Tropic.Step.cost_lb qq5 qq2) (Tropic.Step.cmp_z _ _ _ _ qq23)
                                                                   have qq30 := @Iff.mp _ (¬Tropic.Cmp qq5 qq21 qq2 qq6) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                                                   have qq31 := Tropic.checked qq5 qq14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))
                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                     (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))))) 23 rfl rfl
                                                                   have qq33 := fun (qq20 : Tropic.Cmp qq5 qq21 (Tropic.Step.cost qq5 qq2) qq6) => have qq25 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq5 qq14 0 _ 23 rfl rfl) _ _
                                                                     (Tropic.spot_intro qq5 qq14 1 qq6 23 rfl rfl) qq20 qq24 (Tropic.Mag.rootMark qq5 qq21) :); have qq26 := (Tropic.Mag.forceMark _ _ _ _ _
                                                                     (@Tropic.spot_intro qq5 qq14 0 _ 23 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq22 _ qq25) (@Tropic.checked qq5 qq14 _ 23 rfl rfl) :); have qq27 := (Tropic.Mag.marked _ _ _ _ _
                                                                     (@Tropic.spot_intro qq5 qq14 0 _ 23 rfl rfl) qq26 :); have qq28 := (Tropic.Mag.plus _ _ _ _ qq27 _ (@Tropic.Mag.weak qq5 qq14 qq21 qq21 qq2 _
                                                                     (Tropic.spot_intro qq5 qq14 2 qq2 23 rfl rfl) _ _ (@Tropic.spot_intro qq5 qq14 0 _ 23 rfl rfl) (Tropic.Step.cost_lb qq5 qq2) (Tropic.Step.cmp_z _ _ _ _ qq23)
                                                                     (Tropic.Mag.rootMark qq5 qq21)) :); have qq29 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq21 _ qq15) _ qq28 :); have qq32 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                     (Tropic.spot_intro qq5 qq14 1 qq6 23 rfl rfl) _ _ (Tropic.spot_intro qq5 qq14 2 qq2 23 rfl rfl) qq30 qq8 _ qq29 qq31 :); (Tropic.Mag.finish _ _ qq32 :)
                                                                   have qq34 := Tropic.Mag.weak _ _ _ qq21 _ _ (@Tropic.spot_intro qq5 qq14 0 _ 23 rfl rfl) _ _ (Tropic.spot_intro qq5 qq14 2 qq2 23 rfl rfl)
                                                                     (Tropic.Step.cost_ub _ _ qq33) qq24 (Tropic.Mag.twoMark qq5 qq9)
                                                                   have qq35 := Tropic.spot_intro qq5 qq14 3 (Scale.v (SlackS 600000000)) 23 rfl rfl
                                                                   have qq38 := Tropic.Lin.ofGood _ _ false qq2 true _ _ (@Tropic.spot_intro qq5 qq14 8 _ 23 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.eqSub qq5 qq2 _) gm)
                                                                   have qq42 := fun (qq36 : ¬Tropic.Cmp qq5 qq21 qq2 (Scale.v (SlackS 600000000))) => have qq37 := (Tropic.Lin.ofSmall _ _ false _ true _ _ qq35 qq36 :);
                                                                     have qq39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) qq37 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) qq38 :);
                                                                     have qq40 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq5 qq14 _ qq2 _ (@Tropic.Lin.radd qq5 qq14 _ _ (@Tropic.spot_intro qq5 qq14 8 _ 23 rfl rfl) _ _ qq35 qq2 _
                                                                     (Tropic.spot_intro qq5 qq14 2 qq2 23 rfl rfl) (@Tropic.Op.subRow qq5 qq2 _))) _ qq39 :);
                                                                     (Tropic.Lin.finish qq5 qq14 false qq2 true (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro qq5 qq14 2 qq2 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus
                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))) qq40 0 (@Tropic.checked qq5 qq14 _ 23 rfl rfl)
                                                                        (Tropic.Step.cmp_z _ _ _ _ qq23) :)
                                                                   have qq43 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq42) (Tropic.Step.cmp_z _ _ _ _ qq23)
                                                                   have qq44 := Tropic.Mag.weak _ _ _ _ _ _ qq35 _ _ (Tropic.spot_intro qq5 qq14 1 qq6 23 rfl rfl) (@And.left _ _ (@SlackS_cmp _)) qq43 (Tropic.Mag.rootMark qq5 qq9)
                                                                   have qq45 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq14 2 qq2 23 rfl rfl) _ _ qq35 (Classical.byContradiction qq42) (Tropic.Step.cmp_z _ _ _ _ qq23)
                                                                     (Tropic.Mag.twoMark qq5 qq9)
                                                                   have qq46 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq19 _ qq34) _ (Tropic.Mag.plus _ _ _ _ qq44 _ qq45)
                                                                   have qq47 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq5 qq14 0 _ 23 rfl rfl) _ qq46 (@Tropic.checked qq5 qq14 _ 23 rfl rfl)
                                                                   have qq49 := Tropic.spot_intro qq5 qq14 4 (Slack 590000000) 23 rfl rfl
                                                                   have qq50 := Tropic.spot_intro qq5 qq14 6 (quoteMesh⁻¹) 23 rfl rfl
                                                                   have qq51 := @Nat.le_of_ble_eq_true (Nat.succ 590000000) 600000000 rfl
                                                                   have qq52 := @Iff.mp _ (¬Tropic.Cmp qq5 qq9 (Slack 590000000) qq6) (@Iff.refl _) (Slack_gap qq51)
                                                                   have qq53 := Tropic.Mag.ofInv _ _ _ _ qq49 _ _ qq50 rfl (Tropic.Step.cmp_z _ _ _ _ qq52)
                                                                   have qq54 := Tropic.Mag.ofUnit _ _ qq9 _ (Tropic.Mag.negUnit _ _ _ qq53)
                                                                   have qq56 := Tropic.spot_intro qq5 qq14 13 (|qq11|) 23 rfl rfl
                                                                   have qq57 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq5 qq14 7 qq12 23 rfl rfl) _ _ qq50 _ _ qq56 (Tropic.Op.subRow qq5 (|qq11|) (quoteMesh⁻¹))
                                                                   have qq58 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq5 qq14 _ (@Tropic.Lin.radd qq5 qq14 qq13 _ (@Tropic.spot_intro qq5 qq14 12 qq13 23 rfl rfl) qq11 _
                                                                     (@Tropic.spot_intro qq5 qq14 11 qq11 23 rfl rfl) _ _ (@Tropic.spot_intro qq5 qq14 13 _ 23 rfl rfl) (@Tropic.Op.subRow qq5 _ qq11))) _ qq57
                                                                   have qq59 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus qq5 qq14 _ (@Tropic.Lin.radd qq5 qq14 qq10 _ (Tropic.spot_intro qq5 qq14 5 qq10 23 rfl rfl) _ _
                                                                     (@Tropic.spot_intro qq5 qq14 9 _ 23 rfl rfl) _ _ (@Tropic.spot_intro qq5 qq14 10 _ 23 rfl rfl) (@Tropic.Op.subRow qq5 _ _)) _ (@Tropic.Lin.radd qq5 qq14 qq11 _
                                                                     (@Tropic.spot_intro qq5 qq14 11 qq11 23 rfl rfl) _ _ (@Tropic.spot_intro qq5 qq14 10 _ 23 rfl rfl) _ _ (@Tropic.spot_intro qq5 qq14 9 _ 23 rfl rfl)
                                                                     (@Tropic.Op.subRow qq5 _ _))) _ qq58
                                                                   have qq64 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq5 qq14 _ _ (@Tropic.spot_intro qq5 qq14 14 _ 23 rfl rfl) qq11 _ (@Tropic.spot_intro qq5 qq14 11 qq11 23 rfl rfl) _ _
                                                                     (@Tropic.spot_intro qq5 qq14 15 _ 23 rfl rfl) (@Tropic.Op.negRow qq5 qq11)) _ (@Tropic.Lin.rzNeg qq5 qq14 _ (@Tropic.Lin.radd qq5 qq14 qq13 _
                                                                     (Tropic.spot_intro qq5 qq14 12 qq13 23 rfl rfl) qq11 _ (@Tropic.spot_intro qq5 qq14 11 qq11 23 rfl rfl) _ _ qq56 (@Tropic.Op.subRow qq5 _ qq11)))
                                                                   have qq65 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq5 qq14 _ (@Tropic.Lin.radd qq5 qq14 _ _ (@Tropic.spot_intro qq5 qq14 16 _ 23 rfl rfl) _ _
                                                                     (@Tropic.spot_intro qq5 qq14 14 _ 23 rfl rfl) _ _ qq56 (@Tropic.Op.subRow qq5 _ _))) _ (@Tropic.Lin.rzTimes qq5 qq14 _ qq57 2)
                                                                   have qq66 := Tropic.Lin.ofZero _ _ true qq13 _ (Tropic.Lin.rzPlus _ _ _ qq64 _ qq65)
                                                                   have qq67 := Tropic.spot_intro qq5 qq14 15 (Tropic.Step.zero qq5) 23 rfl rfl
                                                                   have qq68 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero qq5)
                                                                   have qq69 := Tropic.Lin.ofGood _ _ _ qq13 _ _ _ qq67 (Tropic.Step.of_zero _ _ false qq68)
                                                                   have qq70 := Tropic.Lin.plus _ _ _ _ _ qq66 (Tropic.Pack.spot (Nat.pow 23 15)) qq69
                                                                   have qq72 := @Iff.mp _ (Tropic.Good qq5 true true qq12) (Tropic.Op.leSub qq5 (|qq11|) (quoteMesh⁻¹)) b
                                                                   have qq73 := Tropic.Lin.ofGood _ _ _ qq13 _ _ _ (Tropic.spot_intro qq5 qq14 7 qq12 23 rfl rfl) qq72
                                                                   have qq74 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) qq73 2
                                                                   have qq75 := Tropic.Lin.ofGood _ _ true qq13 false _ _ (@Tropic.spot_intro qq5 qq14 16 _ 23 rfl rfl) (@Tropic.Op.maxY qq5 qq11 _)
                                                                   have qq99 := Tropic.Lin.ofGood _ _ true qq12 false _ _ (Tropic.spot_intro qq5 qq14 12 qq13 23 rfl rfl) (@Tropic.Op.maxX qq5 qq11 _)
                                                                   have qq101 := Tropic.Lin.ofGood _ _ true qq12 false _ _ (@Tropic.spot_intro qq5 qq14 16 _ 23 rfl rfl) (@Tropic.Op.maxY qq5 qq11 _)
                                                                   have qq104 := Tropic.Lin.ofGood _ _ _ qq12 _ _ _ qq67 (Tropic.Step.of_zero _ _ false qq68)
                                                                   have qq105 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq5 qq14 _ qq12 _ (Tropic.Lin.rzPlus _ _ _ qq64 _ qq65)) (Tropic.Pack.spot (Nat.pow 23 15)) qq104
                                                                   have qq115 := Tropic.checked qq5 qq14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.swap
                                                                     (Tropic.Pack.spot (Nat.pow 23 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 6))))
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                     (Nat.pow 23 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))))))) 23 rfl rfl
                                                                   have qq117 := fun (qq1 : ¬AlmostEq qq2 (Slot.b s) (Slot.b (Quote.s c))) => have qq18 := (fun (qq17 : ¬Tropic.Cmp qq5 qq2 qq6 qq10) => qq1 (@Iff.mpr _ _
                                                                     (@Iff.refl _) qq17) :); have qq48 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq14 1 qq6 23 rfl rfl) _ _ (Tropic.spot_intro qq5 qq14 5 qq10 23 rfl rfl)
                                                                     (Classical.byContradiction qq18) qq8 qq47 :); have qq61 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq18) qq8 :); have qq86 := (fun
                                                                     (qq60 : Tropic.Cmp qq5 qq21 qq10 qq13) => have qq62 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq14 5 qq10 23 rfl rfl) _ _
                                                                     (Tropic.spot_intro qq5 qq14 12 qq13 23 rfl rfl) qq60 qq61 (Tropic.Mag.twoMark qq5 qq9) :); have qq79 := (fun (qq77 : Tropic.Good qq5 true true qq13) =>
                                                                     have qq78 := (Tropic.Step.sign_zero _ qq13 (@Tropic.Op.maxX qq5 qq11 _) qq77 :); (Tropic.Step.cmp_link _ _ _ _ qq60 qq61 qq78 :) :); have qq81 := (fun
                                                                     (qq63 : ¬Tropic.Cmp qq5 qq21 qq13 quoteMesh⁻¹) => have qq71 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))
                                                                     (Tropic.Lin.ofSmall _ _ true _ true _ _ qq50 qq63) 2 :); have qq76 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 16)) qq75 _
                                                                     (Tropic.Lin.plus _ _ _ _ _ qq71 _ qq74) :); (Tropic.Lin.finish qq5 qq14 true qq13 true (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.spot_intro qq5 qq14 12 qq13 23 rfl rfl)
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 14)) (Tropic.Pack.spot
                                                                     (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12))
                                                                     (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                     (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))))) (Tropic.Pack.times (Tropic.Pack.plus
                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13)))) 2))) (Tropic.Pack.spot
                                                                     (Nat.pow 23 15))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) 2)
                                                                     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) 2)))) (Tropic.Lin.plus _ _ _ _ _ qq70 _ qq76) 0 (@Tropic.checked qq5 qq14 _ 23 rfl rfl) qq79 :) :);
                                                                     have qq82 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq14 12 qq13 23 rfl rfl) _ _ qq50 (Classical.byContradiction qq81)
                                                                     (Tropic.Step.cmp_link _ _ _ _ qq60 qq61) (Tropic.Mag.twoMark qq5 qq9) :); have qq83 := (Tropic.Mag.plus _ _ _ _ qq54 _ (Tropic.Mag.plus _ _ _ _ qq62 _ qq82) :);
                                                                     have qq84 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq16 _ qq48) _ qq83 :); have qq85 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                     (Tropic.spot_intro qq5 qq14 1 qq6 23 rfl rfl) _ _ qq49 qq52 qq8 _ qq84 (@Tropic.checked qq5 qq14 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ qq85 :) :);
                                                                     have qq87 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq5 qq14 12 qq13 23 rfl rfl) qq86 :); have qq88 := (Tropic.Lin.plus _ _ _ _ _
                                                                     (Tropic.Lin.ofZero _ _ false qq10 _ qq59) (Tropic.Pack.spot (Nat.pow 23 12)) qq87 :); have qq91 := (fun (qq89 : Tropic.Cmp qq5 qq21 qq10 quoteMesh⁻¹) =>
                                                                     have qq90 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq5 qq14 1 qq6 23 rfl rfl) _ _ qq49 qq52 qq8 _ (@Tropic.Mag.plus qq5 qq14 qq9 _
                                                                     (Tropic.Mag.plus _ _ _ _ qq16 _ qq48) _ (@Tropic.Mag.plus qq5 qq14 qq9 _ qq54 _ (@Tropic.Mag.weak qq5 qq14 qq9 qq21 qq10 _
                                                                     (Tropic.spot_intro qq5 qq14 5 qq10 23 rfl rfl) _ _ qq50 qq89 qq61 (Tropic.Mag.twoMark qq5 qq9)))) (@Tropic.checked qq5 qq14 _ 23 rfl rfl) :);
                                                                     (Tropic.Mag.finish _ _ qq90 :) :); have qq92 := (Tropic.Lin.ofSmall _ _ false _ true _ _ qq50 qq91 :); have qq96 := (fun (qq55 : ¬Tropic.Cmp qq5 qq21 qq10 qq12) =>
                                                                     have qq93 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro qq5 qq14 7 qq12 23 rfl rfl) qq55 :); have qq94 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                     (Tropic.Pack.spot (Nat.pow 23 6))) qq92 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) qq93 :); (Tropic.Lin.finish qq5 qq14 false qq10 false (Tropic.Pack.spot
                                                                     (Nat.pow 23 5)) (Tropic.spot_intro qq5 qq14 5 qq10 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                     (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                     (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13)))))
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))))))
                                                                     (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))))
                                                                     (Tropic.Lin.plus _ _ _ _ _ qq88 _ qq94) 0 (@Tropic.checked qq5 qq14 _ 23 rfl rfl) qq61 :) :); have qq97 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                     (Tropic.spot_intro qq5 qq14 5 qq10 23 rfl rfl) _ _ (Tropic.spot_intro qq5 qq14 7 qq12 23 rfl rfl) (Classical.byContradiction qq96) qq61 (Tropic.Mag.twoMark qq5 qq9) :);
                                                                     have qq108 := (fun (qq106 : Tropic.Good qq5 true false qq12) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq96) qq61
                                                                     (Tropic.Step.sign_zero _ _ qq106 qq72) :); have qq110 := (fun (qq98 : ¬Tropic.Cmp qq5 qq21 qq12 quoteMesh⁻¹) => have qq100 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                                                                     (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Lin.ofSmall _ _ true _ true _ _ qq50 qq98) 2 :); have qq102 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                     (Nat.pow 23 16)) qq101 _ qq100 :); have qq103 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 12)) qq99 _ qq102 :); (Tropic.Lin.finish qq5 qq14 true qq12 false
                                                                     (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.spot_intro qq5 qq14 7 qq12 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 14)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15)))) (Tropic.Pack.swap
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))))))
                                                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Pack.swap
                                                                     (Tropic.Pack.spot (Nat.pow 23 13))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 6)))
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13)))) 2))) (Tropic.Pack.spot (Nat.pow 23 15))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.plus
                                                                     (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) 2)))) (Tropic.Lin.plus _ _ _ _ _ qq105 _ qq103) 1
                                                                     (@Tropic.checked qq5 qq14 _ 23 rfl rfl) qq108 :) :); have qq111 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq96) qq61 :);
                                                                     have qq112 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq14 7 qq12 23 rfl rfl) _ _ qq50 (Classical.byContradiction qq110) qq111 (Tropic.Mag.twoMark qq5 qq9) :);
                                                                     have qq113 := (Tropic.Mag.plus _ _ _ _ qq54 _ (Tropic.Mag.plus _ _ _ _ qq97 _ qq112) :); have qq114 := (Tropic.Mag.plus _ _ _ _
                                                                     (Tropic.Mag.plus _ _ _ _ qq16 _ qq48) _ qq113 :); have qq116 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                     (Tropic.spot_intro qq5 qq14 1 qq6 23 rfl rfl) _ _ qq49 qq52 qq8 _ qq114 qq115 :); (Tropic.Mag.finish _ _ qq116 :)
                                                                   exact Classical.byContradiction qq117), by (set_option backward.isDefEq.respectTransparency false in
                                                                                                               let qq2 := Scale.v z.G
                                                                                                               have qq3 := And.right (And.right (Settings.gaps z.toSettings))
                                                                                                               have qq4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                               let qq5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq4 }
                                                                                                               let qq6 := Tropic.Step.one qq5
                                                                                                               have qq7 := @Iff.mp _ (¬Tropic.Cmp qq5 (Scale.v z.u) z.bar qq6) (@Iff.refl _) (@And.left _ _ (And.right
                                                                                                                 (Settings.gaps z.toSettings)))
                                                                                                               have qq8 := Tropic.Step.cmp_link qq5 (Scale.v z.r) z.bar qq6 (And.left (And.right qq3)) (Tropic.Step.cmp_z _ _ _ _ qq7)
                                                                                                               let qq9 := Slack 600000000
                                                                                                               let qq10 := Slot.t s - Slot.t (Quote.s c)
                                                                                                               let qq11 := Slot.t (Quote.s c) - Slot.t s
                                                                                                               let qq12 := Tropic.Op.sub qq5 |qq11| quoteMesh⁻¹
                                                                                                               let qq13 := Tropic.Op.sub qq5 |qq11| qq11
                                                                                                               let qq14 : (Tropic.Basis qq5) := { base := 23, env := Tropic.fork qq5 7 (Tropic.fork qq5 3 (Tropic.fork qq5 1 (Tropic.fork qq5 0
                                                                                                                                                    (fun h => Tropic.Step.cost qq5 qq2) fun h => qq6) (Tropic.fork qq5 2 (fun h => qq2) fun h =>
                                                                                                                                                    Scale.v (SlackS 600000000))) (Tropic.fork qq5 5 (Tropic.fork qq5 4 (fun h =>
                                                                                                                                                    Slack 590000000) fun h => qq10) (Tropic.fork qq5 6 (fun h => quoteMesh⁻¹) fun h => qq12)))
                                                                                                                                                    (Tropic.fork qq5 11 (Tropic.fork qq5 9 (Tropic.fork qq5 8 (fun h => Tropic.Op.sub qq5 qq2
                                                                                                                 (Scale.v (SlackS 600000000))) fun h => Slot.t (Quote.s c)) (Tropic.fork qq5 10 (fun h => Slot.t s) fun h => qq11))
                                                                                                                 (Tropic.fork qq5 13 (Tropic.fork qq5 12 (fun h => qq13) fun h => |qq11|) (Tropic.fork qq5 14 (fun h => Tropic.Op.neg qq5 qq11)
                                                                                                                 (Tropic.fork qq5 15 (fun h => Tropic.Step.zero qq5) fun h => Tropic.Op.sub qq5 |qq11| (Tropic.Op.neg qq5 qq11))))) }
                                                                                                               have qq15 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq5 qq14 1 qq6 23 rfl rfl)
                                                                                                               have qq16 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ qq9 _ qq15) 2
                                                                                                               have qq19 := Tropic.Mag.ofUnit _ _ qq9 _ (Tropic.Mag.negUnit _ _ _ qq15)
                                                                                                               let qq21 := Tropic.Step.two qq5
                                                                                                               have qq22 := Tropic.Mag.ofUnit _ _ qq21 _ (Tropic.Mag.negUnit _ _ _ qq15)
                                                                                                               have qq23 := @Iff.mp _ (¬Tropic.Cmp qq5 (Scale.v z.h) qq2 qq6) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (And.right qq3)))
                                                                                                               have qq24 := Tropic.Step.cmp_link _ qq21 _ _ (Tropic.Step.cost_lb qq5 qq2) (Tropic.Step.cmp_z _ _ _ _ qq23)
                                                                                                               have qq30 := @Iff.mp _ (¬Tropic.Cmp qq5 qq21 qq2 qq6) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                                                                                               have qq31 := Tropic.checked qq5 qq14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap
                                                                                                                 (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                                 (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                 (Nat.pow 23 2))))))) 23 rfl rfl
                                                                                                               have qq33 := fun (qq20 : Tropic.Cmp qq5 qq21 (Tropic.Step.cost qq5 qq2) qq6) => have qq25 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                                 (@Tropic.spot_intro qq5 qq14 0 _ 23 rfl rfl) _ _ (Tropic.spot_intro qq5 qq14 1 qq6 23 rfl rfl) qq20 qq24
                                                                                                                 (Tropic.Mag.rootMark qq5 qq21) :); have qq26 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq5 qq14 0 _ 23 rfl rfl) _
                                                                                                                 (Tropic.Mag.plus _ _ _ _ qq22 _ qq25) (@Tropic.checked qq5 qq14 _ 23 rfl rfl) :); have qq27 := (Tropic.Mag.marked _ _ _ _ _
                                                                                                                 (@Tropic.spot_intro qq5 qq14 0 _ 23 rfl rfl) qq26 :); have qq28 := (Tropic.Mag.plus _ _ _ _ qq27 _
                                                                                                                 (@Tropic.Mag.weak qq5 qq14 qq21 qq21 qq2 _ (Tropic.spot_intro qq5 qq14 2 qq2 23 rfl rfl) _ _
                                                                                                                 (@Tropic.spot_intro qq5 qq14 0 _ 23 rfl rfl) (Tropic.Step.cost_lb qq5 qq2) (Tropic.Step.cmp_z _ _ _ _ qq23)
                                                                                                                 (Tropic.Mag.rootMark qq5 qq21)) :); have qq29 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq21 _ qq15) _ qq28 :);
                                                                                                                 have qq32 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq5 qq14 1 qq6 23 rfl rfl) _ _
                                                                                                                 (Tropic.spot_intro qq5 qq14 2 qq2 23 rfl rfl) qq30 qq8 _ qq29 qq31 :); (Tropic.Mag.finish _ _ qq32 :)
                                                                                                               have qq34 := Tropic.Mag.weak _ _ _ qq21 _ _ (@Tropic.spot_intro qq5 qq14 0 _ 23 rfl rfl) _ _
                                                                                                                 (Tropic.spot_intro qq5 qq14 2 qq2 23 rfl rfl) (Tropic.Step.cost_ub _ _ qq33) qq24 (Tropic.Mag.twoMark qq5 qq9)
                                                                                                               have qq35 := Tropic.spot_intro qq5 qq14 3 (Scale.v (SlackS 600000000)) 23 rfl rfl
                                                                                                               have qq38 := Tropic.Lin.ofGood _ _ false qq2 true _ _ (@Tropic.spot_intro qq5 qq14 8 _ 23 rfl rfl) (@Iff.mp _ _
                                                                                                                 (@Tropic.Op.eqSub qq5 qq2 _) gm)
                                                                                                               have qq42 := fun (qq36 : ¬Tropic.Cmp qq5 qq21 qq2 (Scale.v (SlackS 600000000))) =>
                                                                                                                 have qq37 := (Tropic.Lin.ofSmall _ _ false _ true _ _ qq35 qq36 :); have qq39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                                                                 (Tropic.Pack.spot (Nat.pow 23 3))) qq37 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) qq38 :);
                                                                                                                 have qq40 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq5 qq14 _ qq2 _ (@Tropic.Lin.radd qq5 qq14 _ _
                                                                                                                 (@Tropic.spot_intro qq5 qq14 8 _ 23 rfl rfl) _ _ qq35 qq2 _ (Tropic.spot_intro qq5 qq14 2 qq2 23 rfl rfl)
                                                                                                                 (@Tropic.Op.subRow qq5 qq2 _))) _ qq39 :);
                                                                                                                 (Tropic.Lin.finish qq5 qq14 false qq2 true (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro qq5 qq14 2 qq2 23 rfl rfl)
                                                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 3)))
                                                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))
                                                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))) qq40 0 (@Tropic.checked qq5 qq14 _ 23 rfl rfl)
                                                                                                                    (Tropic.Step.cmp_z _ _ _ _ qq23) :)
                                                                                                               have qq43 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq42) (Tropic.Step.cmp_z _ _ _ _ qq23)
                                                                                                               have qq44 := Tropic.Mag.weak _ _ _ _ _ _ qq35 _ _ (Tropic.spot_intro qq5 qq14 1 qq6 23 rfl rfl) (@And.left _ _
                                                                                                                 (@SlackS_cmp _)) qq43 (Tropic.Mag.rootMark qq5 qq9)
                                                                                                               have qq45 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq14 2 qq2 23 rfl rfl) _ _ qq35 (Classical.byContradiction qq42)
                                                                                                                 (Tropic.Step.cmp_z _ _ _ _ qq23) (Tropic.Mag.twoMark qq5 qq9)
                                                                                                               have qq46 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq19 _ qq34) _ (Tropic.Mag.plus _ _ _ _ qq44 _ qq45)
                                                                                                               have qq47 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq5 qq14 0 _ 23 rfl rfl) _ qq46
                                                                                                                 (@Tropic.checked qq5 qq14 _ 23 rfl rfl)
                                                                                                               have qq49 := Tropic.spot_intro qq5 qq14 4 (Slack 590000000) 23 rfl rfl
                                                                                                               have qq50 := Tropic.spot_intro qq5 qq14 6 (quoteMesh⁻¹) 23 rfl rfl
                                                                                                               have qq51 := @Nat.le_of_ble_eq_true (Nat.succ 590000000) 600000000 rfl
                                                                                                               have qq52 := @Iff.mp _ (¬Tropic.Cmp qq5 qq9 (Slack 590000000) qq6) (@Iff.refl _) (Slack_gap qq51)
                                                                                                               have qq53 := Tropic.Mag.ofInv _ _ _ _ qq49 _ _ qq50 rfl (Tropic.Step.cmp_z _ _ _ _ qq52)
                                                                                                               have qq54 := Tropic.Mag.ofUnit _ _ qq9 _ (Tropic.Mag.negUnit _ _ _ qq53)
                                                                                                               have qq56 := Tropic.spot_intro qq5 qq14 13 (|qq11|) 23 rfl rfl
                                                                                                               have qq57 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq5 qq14 7 qq12 23 rfl rfl) _ _ qq50 _ _ qq56 (Tropic.Op.subRow qq5
                                                                                                                 (|qq11|) (quoteMesh⁻¹))
                                                                                                               have qq58 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq5 qq14 _ (@Tropic.Lin.radd qq5 qq14 qq13 _
                                                                                                                 (@Tropic.spot_intro qq5 qq14 12 qq13 23 rfl rfl) qq11 _ (@Tropic.spot_intro qq5 qq14 11 qq11 23 rfl rfl) _ _
                                                                                                                 (@Tropic.spot_intro qq5 qq14 13 _ 23 rfl rfl) (@Tropic.Op.subRow qq5 _ qq11))) _ qq57
                                                                                                               have qq59 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus qq5 qq14 _ (@Tropic.Lin.radd qq5 qq14 qq10 _
                                                                                                                 (Tropic.spot_intro qq5 qq14 5 qq10 23 rfl rfl) _ _ (@Tropic.spot_intro qq5 qq14 9 _ 23 rfl rfl) _ _
                                                                                                                 (@Tropic.spot_intro qq5 qq14 10 _ 23 rfl rfl) (@Tropic.Op.subRow qq5 _ _)) _ (@Tropic.Lin.radd qq5 qq14 qq11 _
                                                                                                                 (@Tropic.spot_intro qq5 qq14 11 qq11 23 rfl rfl) _ _ (@Tropic.spot_intro qq5 qq14 10 _ 23 rfl rfl) _ _
                                                                                                                 (@Tropic.spot_intro qq5 qq14 9 _ 23 rfl rfl) (@Tropic.Op.subRow qq5 _ _))) _ qq58
                                                                                                               have qq64 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq5 qq14 _ _ (@Tropic.spot_intro qq5 qq14 14 _ 23 rfl rfl) qq11 _
                                                                                                                 (@Tropic.spot_intro qq5 qq14 11 qq11 23 rfl rfl) _ _ (@Tropic.spot_intro qq5 qq14 15 _ 23 rfl rfl)
                                                                                                                 (@Tropic.Op.negRow qq5 qq11)) _ (@Tropic.Lin.rzNeg qq5 qq14 _ (@Tropic.Lin.radd qq5 qq14 qq13 _
                                                                                                                 (Tropic.spot_intro qq5 qq14 12 qq13 23 rfl rfl) qq11 _ (@Tropic.spot_intro qq5 qq14 11 qq11 23 rfl rfl) _ _ qq56
                                                                                                                 (@Tropic.Op.subRow qq5 _ qq11)))
                                                                                                               have qq65 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq5 qq14 _ (@Tropic.Lin.radd qq5 qq14 _ _
                                                                                                                 (@Tropic.spot_intro qq5 qq14 16 _ 23 rfl rfl) _ _ (@Tropic.spot_intro qq5 qq14 14 _ 23 rfl rfl) _ _ qq56
                                                                                                                 (@Tropic.Op.subRow qq5 _ _))) _ (@Tropic.Lin.rzTimes qq5 qq14 _ qq57 2)
                                                                                                               have qq66 := Tropic.Lin.ofZero _ _ true qq13 _ (Tropic.Lin.rzPlus _ _ _ qq64 _ qq65)
                                                                                                               have qq67 := Tropic.spot_intro qq5 qq14 15 (Tropic.Step.zero qq5) 23 rfl rfl
                                                                                                               have qq68 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero qq5)
                                                                                                               have qq69 := Tropic.Lin.ofGood _ _ _ qq13 _ _ _ qq67 (Tropic.Step.of_zero _ _ false qq68)
                                                                                                               have qq70 := Tropic.Lin.plus _ _ _ _ _ qq66 (Tropic.Pack.spot (Nat.pow 23 15)) qq69
                                                                                                               have qq72 := @Iff.mp _ (Tropic.Good qq5 true true qq12) (Tropic.Op.leSub qq5 (|qq11|) (quoteMesh⁻¹)) t
                                                                                                               have qq73 := Tropic.Lin.ofGood _ _ _ qq13 _ _ _ (Tropic.spot_intro qq5 qq14 7 qq12 23 rfl rfl) qq72
                                                                                                               have qq74 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) qq73 2
                                                                                                               have qq75 := Tropic.Lin.ofGood _ _ true qq13 false _ _ (@Tropic.spot_intro qq5 qq14 16 _ 23 rfl rfl) (@Tropic.Op.maxY qq5 qq11 _)
                                                                                                               have qq99 := Tropic.Lin.ofGood _ _ true qq12 false _ _ (Tropic.spot_intro qq5 qq14 12 qq13 23 rfl rfl)
                                                                                                                 (@Tropic.Op.maxX qq5 qq11 _)
                                                                                                               have qq101 := Tropic.Lin.ofGood _ _ true qq12 false _ _ (@Tropic.spot_intro qq5 qq14 16 _ 23 rfl rfl)
                                                                                                                 (@Tropic.Op.maxY qq5 qq11 _)
                                                                                                               have qq104 := Tropic.Lin.ofGood _ _ _ qq12 _ _ _ qq67 (Tropic.Step.of_zero _ _ false qq68)
                                                                                                               have qq105 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq5 qq14 _ qq12 _ (Tropic.Lin.rzPlus _ _ _ qq64 _ qq65))
                                                                                                                 (Tropic.Pack.spot (Nat.pow 23 15)) qq104
                                                                                                               have qq115 := Tropic.checked qq5 qq14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.swap
                                                                                                                 (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 2)
                                                                                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))) (Tropic.Pack.plus
                                                                                                                 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.plus
                                                                                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus
                                                                                                                 (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))))))) 23 rfl rfl
                                                                                                               have qq117 := fun (qq1 : ¬AlmostEq qq2 (Slot.t s) (Slot.t (Quote.s c))) => have qq18 := (fun
                                                                                                                 (qq17 : ¬Tropic.Cmp qq5 qq2 qq6 qq10) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq17) :); have qq48 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                                 (Tropic.spot_intro qq5 qq14 1 qq6 23 rfl rfl) _ _ (Tropic.spot_intro qq5 qq14 5 qq10 23 rfl rfl)
                                                                                                                 (Classical.byContradiction qq18) qq8 qq47 :); have qq61 := (Tropic.Step.cmp_link _ _ _ _
                                                                                                                 (Classical.byContradiction qq18) qq8 :); have qq86 := (fun (qq60 : Tropic.Cmp qq5 qq21 qq10 qq13) =>
                                                                                                                 have qq62 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq14 5 qq10 23 rfl rfl) _ _
                                                                                                                 (Tropic.spot_intro qq5 qq14 12 qq13 23 rfl rfl) qq60 qq61 (Tropic.Mag.twoMark qq5 qq9) :); have qq79 := (fun
                                                                                                                 (qq77 : Tropic.Good qq5 true true qq13) => have qq78 := (Tropic.Step.sign_zero _ qq13 (@Tropic.Op.maxX qq5 qq11 _) qq77 :);
                                                                                                                 (Tropic.Step.cmp_link _ _ _ _ qq60 qq61 qq78 :) :); have qq81 := (fun (qq63 : ¬Tropic.Cmp qq5 qq21 qq13 quoteMesh⁻¹) =>
                                                                                                                 have qq71 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))
                                                                                                                 (Tropic.Lin.ofSmall _ _ true _ true _ _ qq50 qq63) 2 :); have qq76 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                                                                 (Nat.pow 23 16)) qq75 _ (Tropic.Lin.plus _ _ _ _ _ qq71 _ qq74) :); (Tropic.Lin.finish qq5 qq14 true qq13 true
                                                                                                                 (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.spot_intro qq5 qq14 12 qq13 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 14)) (Tropic.Pack.spot
                                                                                                                 (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                 (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))))))
                                                                                                                 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot
                                                                                                                 (Nat.pow 23 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))))) (Tropic.Pack.times (Tropic.Pack.plus
                                                                                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                 (Nat.pow 23 13)))) 2))) (Tropic.Pack.spot (Nat.pow 23 15))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16))
                                                                                                                 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) 2) (Tropic.Pack.times
                                                                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) 2)))) (Tropic.Lin.plus _ _ _ _ _ qq70 _ qq76) 0
                                                                                                                 (@Tropic.checked qq5 qq14 _ 23 rfl rfl) qq79 :) :); have qq82 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                                 (Tropic.spot_intro qq5 qq14 12 qq13 23 rfl rfl) _ _ qq50 (Classical.byContradiction qq81)
                                                                                                                 (Tropic.Step.cmp_link _ _ _ _ qq60 qq61) (Tropic.Mag.twoMark qq5 qq9) :); have qq83 := (Tropic.Mag.plus _ _ _ _ qq54 _
                                                                                                                 (Tropic.Mag.plus _ _ _ _ qq62 _ qq82) :); have qq84 := (Tropic.Mag.plus _ _ _ _
                                                                                                                 (Tropic.Mag.plus _ _ _ _ qq16 _ qq48) _ qq83 :); have qq85 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                                 (Tropic.spot_intro qq5 qq14 1 qq6 23 rfl rfl) _ _ qq49 qq52 qq8 _ qq84 (@Tropic.checked qq5 qq14 _ 23 rfl rfl) :);
                                                                                                                 (Tropic.Mag.finish _ _ qq85 :) :); have qq87 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                                                                 (Tropic.spot_intro qq5 qq14 12 qq13 23 rfl rfl) qq86 :); have qq88 := (Tropic.Lin.plus _ _ _ _ _
                                                                                                                 (Tropic.Lin.ofZero _ _ false qq10 _ qq59) (Tropic.Pack.spot (Nat.pow 23 12)) qq87 :); have qq91 := (fun
                                                                                                                 (qq89 : Tropic.Cmp qq5 qq21 qq10 quoteMesh⁻¹) => have qq90 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                                 (Tropic.spot_intro qq5 qq14 1 qq6 23 rfl rfl) _ _ qq49 qq52 qq8 _ (@Tropic.Mag.plus qq5 qq14 qq9 _
                                                                                                                 (Tropic.Mag.plus _ _ _ _ qq16 _ qq48) _ (@Tropic.Mag.plus qq5 qq14 qq9 _ qq54 _ (@Tropic.Mag.weak qq5 qq14 qq9 qq21 qq10 _
                                                                                                                 (Tropic.spot_intro qq5 qq14 5 qq10 23 rfl rfl) _ _ qq50 qq89 qq61 (Tropic.Mag.twoMark qq5 qq9))))
                                                                                                                 (@Tropic.checked qq5 qq14 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ qq90 :) :);
                                                                                                                 have qq92 := (Tropic.Lin.ofSmall _ _ false _ true _ _ qq50 qq91 :); have qq96 := (fun
                                                                                                                 (qq55 : ¬Tropic.Cmp qq5 qq21 qq10 qq12) => have qq93 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                                                                                 (Tropic.spot_intro qq5 qq14 7 qq12 23 rfl rfl) qq55 :); have qq94 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                                                                 (Tropic.Pack.spot (Nat.pow 23 6))) qq92 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) qq93 :);
                                                                                                                 (Tropic.Lin.finish qq5 qq14 false qq10 false (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.spot_intro qq5 qq14 5 qq10 23 rfl rfl)
                                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                 (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Pack.plus
                                                                                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                 (Nat.pow 23 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12))
                                                                                                                 (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                 (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))))))
                                                                                                                 (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap
                                                                                                                 (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Lin.plus _ _ _ _ _ qq88 _ qq94) 0
                                                                                                                 (@Tropic.checked qq5 qq14 _ 23 rfl rfl) qq61 :) :); have qq97 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                                 (Tropic.spot_intro qq5 qq14 5 qq10 23 rfl rfl) _ _ (Tropic.spot_intro qq5 qq14 7 qq12 23 rfl rfl)
                                                                                                                 (Classical.byContradiction qq96) qq61 (Tropic.Mag.twoMark qq5 qq9) :); have qq108 := (fun
                                                                                                                 (qq106 : Tropic.Good qq5 true false qq12) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq96) qq61
                                                                                                                 (Tropic.Step.sign_zero _ _ qq106 qq72) :); have qq110 := (fun (qq98 : ¬Tropic.Cmp qq5 qq21 qq12 quoteMesh⁻¹) =>
                                                                                                                 have qq100 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))
                                                                                                                 (Tropic.Lin.ofSmall _ _ true _ true _ _ qq50 qq98) 2 :); have qq102 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                                                                 (Nat.pow 23 16)) qq101 _ qq100 :); have qq103 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 12)) qq99 _ qq102 :);
                                                                                                                 (Tropic.Lin.finish qq5 qq14 true qq12 false (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.spot_intro qq5 qq14 7 qq12 23 rfl rfl)
                                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                 (Nat.pow 23 14)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15)))) (Tropic.Pack.swap
                                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap
                                                                                                                 (Tropic.Pack.spot (Nat.pow 23 13)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                 (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13)))))
                                                                                                                 (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 6)))
                                                                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13)))) 2))) (Tropic.Pack.spot (Nat.pow 23 15))) (Tropic.Pack.plus
                                                                                                                 (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.times (Tropic.Pack.swap
                                                                                                                 (Tropic.Pack.spot (Nat.pow 23 6))) 2)))) (Tropic.Lin.plus _ _ _ _ _ qq105 _ qq103) 1
                                                                                                                 (@Tropic.checked qq5 qq14 _ 23 rfl rfl) qq108 :) :); have qq111 := (Tropic.Step.cmp_link _ _ _ _
                                                                                                                 (Classical.byContradiction qq96) qq61 :); have qq112 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                                 (Tropic.spot_intro qq5 qq14 7 qq12 23 rfl rfl) _ _ qq50 (Classical.byContradiction qq110) qq111
                                                                                                                 (Tropic.Mag.twoMark qq5 qq9) :); have qq113 := (Tropic.Mag.plus _ _ _ _ qq54 _ (Tropic.Mag.plus _ _ _ _ qq97 _ qq112) :);
                                                                                                                 have qq114 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq16 _ qq48) _ qq113 :);
                                                                                                                 have qq116 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                                 (Tropic.spot_intro qq5 qq14 1 qq6 23 rfl rfl) _ _ qq49 qq52 qq8 _ qq114 qq115 :); (Tropic.Mag.finish _ _ qq116 :)
                                                                                                               exact Classical.byContradiction qq117)⟩,
    i,l,wide_near hx wx i,wide_near hy wy l,?_⟩
  rcases h with h | ⟨B,o,f,k,h⟩
  · exact Or.inl h
  rw [sharp] at h
  exact Or.inr ⟨B,o,dy f,k,buy_gap u v h⟩

end Params

namespace Plates
variable (z : Plates true) [Pages z]

private theorem mm_tiny {s} (hs : z.Live s) (tiny : s.mu ≺ₐ[z.G.v] 1) (x y A) :
    z.height (z.MM s x y A) = 0 := by
  have e : (⊤ : (z.X s).Sub) = ⊥ := by
    rw [← Obj.Sub.dim_eq_zero, Obj.Sub.dim_top,z.dim_X_mass hs,
        show z.G.res s.mu = 0 by (set_option backward.isDefEq.respectTransparency false in
                                  let q2 := z.toSettings
                                  let q3 := q2.G
                                  let q4 := Scale.res q3 (Slot.mu s)
                                  have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                  let q8 := Scale.v q3
                                  let q9 := Tropic.Step.one q7
                                  let q11 := Tropic.Step.zero q7
                                  have q13 := fun (q10 : Tropic.Good q7 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q7 true true (Slot.t s)) (Tropic.Op.ltNot q7 q11 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q7
                                    (Slot.t s) true q10)
                                  let q15 := HB.ell (Slot.I s)
                                  have q17 := fun (q14 : Tropic.Good q7 false false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q7 true true q15) (Tropic.Op.ltNot q7 q11 q15) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero q7 q15 true q14)
                                  have q18 := Tropic.Step.prod_nz q7 (Slot.t s) q15 (Slot.t s * Slot.ell s) rfl q13 q17
                                  have q19 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                  have q20 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v (Params.d z.toParams)) q2.bar q9) (@Iff.refl _) (@And.right _ _ (@Params.gaps_d _))
                                  have q21 := Tropic.Step.cmp_link q7 (Scale.v q2.r) q2.bar q9 (And.left q19) (Tropic.Step.cmp_z _ _ _ _ q20)
                                  let q22 := Scale.R.val q4
                                  let q23 := Slot.mu s - q22
                                  let q24 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q22 (@Scale.R.val q3 0)
                                  have q25 := Tropic.spot_intro q7 ({ base := 11, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q23) (Tropic.fork q7 1 (fun h => q9) fun h => q24)) (Tropic.fork q7 3 (fun h => Slot.t s * Slot.ell s)
                                    (Tropic.fork q7 4 (fun h => q11) fun h => q22)) }) 1 q9 11 rfl rfl
                                  have q26 := Tropic.spot_intro q7 ({ base := 11, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q23) (Tropic.fork q7 1 (fun h => q9) fun h => q24)) (Tropic.fork q7 3 (fun h => Slot.t s * Slot.ell s)
                                    (Tropic.fork q7 4 (fun h => q11) fun h => q22)) }) 3 (Slot.t s * Slot.ell s) 11 rfl rfl
                                  have q28 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q9 (Slot.t s * Slot.ell s)) (@Iff.refl _) tiny
                                  have q29 := Tropic.checked q7 ({ base := 11, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q23) (Tropic.fork q7 1 (fun h => q9) fun h => q24)) (Tropic.fork q7 3 (fun h => Slot.t s * Slot.ell s)
                                    (Tropic.fork q7 4 (fun h => q11) fun h => q22)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) 11 rfl rfl
                                  have q31 := fun (q5 : ¬Tropic.Cmp q7 q8 (Slot.t s * Slot.ell s) q9) => have q27 := (Tropic.Mag.strong _ _ q8 _ _ _ q25 _ _ q26 q5 q21 :);
                                    have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ q26 _ _ q25 q28 q18 _ q27 q29 :); (Tropic.Mag.finish _ _ q30 :)
                                  have q32 := Tropic.Op.impApp _ _ (@Scale.res_approx q3 (Slot.mu s)) (Classical.byContradiction q31)
                                  have q33 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q9 q23) (@Iff.refl _) q32
                                  let q35 := Tropic.Step.two q7
                                  have q36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 _ _ (@Tropic.Lin.radd q7 _ q24 _ (@Tropic.spot_intro q7 _ 2 q24 11 rfl rfl) q11 _ (@Tropic.spot_intro q7 _ 4 q11 11 rfl rfl) q22 _
                                    (@Tropic.spot_intro q7 _ 5 q22 11 rfl rfl) (@Tropic.Op.subRow q7 q22 q11))) _ (@Tropic.Lin.rzNeg q7 _ _ (@Tropic.Lin.radd q7 _ q23 _ (@Tropic.spot_intro q7 _ 0 q23 11 rfl rfl) q22 _
                                    (@Tropic.spot_intro q7 _ 5 q22 11 rfl rfl) _ _ q26 (@Tropic.Op.subRow q7 _ q22)))
                                  have q37 := Tropic.spot_intro q7 ({ base := 11, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q23) (Tropic.fork q7 1 (fun h => q9) fun h => q24)) (Tropic.fork q7 3 (fun h => Slot.t s * Slot.ell s)
                                    (Tropic.fork q7 4 (fun h => q11) fun h => q22)) }) 4 q11 11 rfl rfl
                                  have q38 := Tropic.Lin.ofGood _ _ false q24 false _ _ q37 (@Eq.refl (Hy ℝ) q11)
                                  have q39 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q24 _ q36) (Tropic.Pack.spot (Nat.pow 11 4)) q38
                                  have q44 := Iff.refl (@Not (@Eq (NSA.Obj.El (fixed ℝ)) q22 (@Scale.R.val q3 0)))
                                  have q52 := Tropic.spot_intro q7 ({ base := 11, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q23) (Tropic.fork q7 1 (fun h => q9) fun h => q24)) (Tropic.fork q7 3 (fun h => Slot.t s * Slot.ell s)
                                    (Tropic.fork q7 4 (fun h => q11) fun h => q22)) }) 0 q23 11 rfl rfl
                                  have q59 := fun (q1 : ¬q4 = 0) => have q43 := (fun (q42 : Tropic.Good q7 false false q22) => q1 (@Iff.mpr _ _ (@RTrop.eq q3 q4 _) q42) :); have q45 := (@Iff.mpr _
                                    (¬Tropic.Good q7 false false q22) q44 q43 :); have q47 := (fun (q41 : ¬Tropic.Cmp q7 q8 q9 q24) => @Iff.mp _ (¬¬Grow q8 1 q24) (@Iff.refl _) (Tropic.Op.impApp _ _ (@Scale.R.gap q3 q4 0) q45) (@Iff.mpr _ _
                                    (@Iff.refl _) q41) :); have q48 := (Tropic.Mag.weak _ _ _ _ _ _ q25 _ _ (@Tropic.spot_intro q7 _ 2 q24 11 rfl rfl) (Classical.byContradiction q47) q21 (Tropic.Mag.rootMark q7 q8) :); have q51 := (fun
                                    (q40 : Tropic.Cmp q7 q35 q24 (Slot.t s * Slot.ell s)) => have q49 := (Tropic.Mag.plus _ _ _ _ q48 _ (@Tropic.Mag.weak q7 _ q8 q35 q24 _ (@Tropic.spot_intro q7 _ 2 q24 11 rfl rfl) _ _ q26 q40
                                    (@Tropic.Step.cmp_link q7 q8 q9 q24 (Classical.byContradiction q47) q21) (@Tropic.Mag.twoMark q7 q8)) :); have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _ q26 _ _ q25 q28 q18 _ q49
                                    (@Tropic.checked q7 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q50 :) :); have q54 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q47) q21 :); have q56 := (fun
                                    (q34 : ¬Tropic.Cmp q7 q35 q24 q23) => have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q26 q51) (Tropic.Pack.spot
                                    (Nat.pow 11 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q52 q34) :); (Tropic.Lin.finish q7
                                    ({ base := 11, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q23) (Tropic.fork q7 1 (fun h => q9) fun h => q24)) (Tropic.fork q7 3 (fun h => Slot.t s * Slot.ell s) (Tropic.fork q7 4 (fun h => q11)
                                    fun h => q22)) }) false q24 true (Tropic.Pack.spot (Nat.pow 11 2)) (@Tropic.spot_intro q7 _ 2 q24 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))))) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.plus (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Lin.plus _ _ _ _ _ q39 _ q53) 0 (@Tropic.checked q7 _ _ 11 rfl rfl) q54 :) :); have q57 := (Tropic.Step.cmp_link _ _ _ _
                                    (Classical.byContradiction q56) q54 :); have q58 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) q33 q57 _
                                    (@Tropic.Mag.plus q7 _ q8 _ q48 _ (@Tropic.Mag.weak q7 _ q8 q35 q24 _ (@Tropic.spot_intro q7 _ 2 q24 11 rfl rfl) q23 _ q52 (Classical.byContradiction q56) q54 (@Tropic.Mag.twoMark q7 q8)))
                                    (@Tropic.checked q7 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q58 :)
                                  exact Classical.byContradiction q59), mul_zero]
  have k (a : (z.X s).El ⊤) : a = 0 := by
    rw [← Obj.Sub.mem_bot, ← e]
    exact Obj.Sub.mem_top
  have h : z.MM s x y A = (z.v x).prod (z.v y) := by
    ext a
    rw [z.mem_MM,Zone.mem_prod]
    constructor
    · rintro ⟨h,g,_⟩; exact ⟨h,g⟩
    · rintro ⟨h,g⟩; exact ⟨h,g,(k _).trans (k _).symm⟩
  rw [h, Chassis.height,z.Q.ht_prod]
  change z.height (z.v x) + z.height (z.v y) = _
  rw [z.ht_v,z.ht_v, zero_add]

variable (G : z.G = SlackS 600000000) (sharp : z.sharp = EjS 54)
  (r : z.roomy = false) (unit : z.unit = 1)
include G sharp r unit

set_option maxHeartbeats 4000000 in
private theorem worth {s x y A} {q} (n : z.Net q) (sale : MeshSale z q)
    (hs : z.Live s) (hx : z.Wide x) (hy : z.Wide y)
    (h : z.Wants s x y A) :
    z.height (z.MM s x y A) ≤ z.G.res (y*s.nu + z.K0*s.self) := by
  by_cases m : 1 ≼ₐ[z.G.v] s.mu
  swap
  · rw [z.mm_tiny hs m x y A]
    (set_option backward.isDefEq.respectTransparency false in
     let qq2 := z.toParams
     let qq3 := qq2.toSettings
     let qq4 := qq3.G
     let qq5 := y * Slot.nu s
     let qq6 := qq2.K0
     let qq7 := qq6 * Slot.self s
     let qq8 := qq5 + qq7
     let qq9 := Scale.res qq4 qq8
     have qq10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let qq11 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq10 }
     let qq12 := Scale.v qq3.u
     let qq13 := qq3.bar
     let qq14 := Tropic.Step.one qq11
     have qq15 := @Iff.mp _ (¬Tropic.Cmp qq11 qq12 qq13 qq14) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps qq3)))
     let qq16 := Scale.v qq3.r
     have qq17 := Tropic.Step.cmp_link qq11 qq16 qq13 qq14 (@And.right _ _ (@Settings.on_r qq3)) (Tropic.Step.cmp_z _ _ _ _ qq15)
     let qq18 := Scale.v (Params.d qq2)
     let qq19 := Scale.v qq3.h
     let qq20 := Scale.v qq4
     let qq21 := Params.slotCap qq2
     let qq22 := Params.floorWide qq2
     let qq23 := Tropic.Mag.join qq11 (Tropic.Mag.join qq11 (Tropic.Mag.join qq11 (Tropic.Mag.join qq11 (Tropic.Mag.join qq11 qq18 qq16) qq19) qq20) qq21) qq22
     have qq24 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark qq11 qq23)
     have qq25 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq24)
     have qq26 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq25)
     let qq27 := Slot.t s * Slot.ell s
     let qq28 := (Slot.a s)⁻¹
     let qq29 := HB.ell (Slot.I s)
     let qq30 := Scale.R.val qq9
     let qq31 := qq8 - qq30
     let qq32 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val qq4 0) qq30
     let qq33 := HB.b (Slot.I s)
     let qq34 := HB.a (Slot.I s)
     let qq35 := Slot.t s * Slot.nu s
     have qq36 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let qq37 := Tropic.Step.zero qq11
     let qq38 := Slot.t s * 2
     let qq39 : (Tropic.Basis qq11) := { base := 33, env := Tropic.fork qq11 22 (Tropic.fork qq11 10 (Tropic.fork qq11 4 (Tropic.fork qq11 1 (Tropic.fork qq11 0 (fun h => qq14) fun h => qq13) (Tropic.fork qq11 2 (fun h => qq19)
                                           (Tropic.fork qq11 3 (fun h => Tropic.Step.cost qq11 qq19) fun h => qq20))) (Tropic.fork qq11 7 (Tropic.fork qq11 5 (fun h => Tropic.Step.cost qq11 qq20) (Tropic.fork qq11 6 (fun h => qq27) fun h =>
                                           y)) (Tropic.fork qq11 8 (fun h => Slot.nu s) (Tropic.fork qq11 9 (fun h => qq5) fun h => qq8)))) (Tropic.fork qq11 16 (Tropic.fork qq11 13 (Tropic.fork qq11 11 (fun h => Tropic.Step.cost qq11 qq21)
                                           (Tropic.fork qq11 12 (fun h => qq21) fun h => qq28)) (Tropic.fork qq11 14 (fun h => Slot.mu s / Slot.a s) (Tropic.fork qq11 15 (fun h => qq22) fun h => Tropic.Step.cost qq11 qq22)))
                                           (Tropic.fork qq11 19 (Tropic.fork qq11 17 (fun h => qq18) (Tropic.fork qq11 18 (fun h => Tropic.Step.cost qq11 qq18) fun h => Tropic.Op.sub qq11 qq22 y)) (Tropic.fork qq11 20 (fun h =>
                                           Tropic.Op.sub qq11 qq22 qq14) (Tropic.fork qq11 21 (fun h => Tropic.Op.sub qq11 qq14 qq29) fun h => qq29))))) (Tropic.fork qq11 34 (Tropic.fork qq11 28 (Tropic.fork qq11 25 (Tropic.fork qq11 23
       (fun h => qq7) (Tropic.fork qq11 24 (fun h => qq31) fun h => qq32)) (Tropic.fork qq11 26 (fun h => qq30) (Tropic.fork qq11 27 (fun h => Tropic.Op.sub qq11 (Slot.mu s / Slot.b s) (Slot.nu s)) fun h => Slot.mu s / Slot.b s)))
       (Tropic.fork qq11 31 (Tropic.fork qq11 29 (fun h => Tropic.Op.sub qq11 qq33 qq34) (Tropic.fork qq11 30 (fun h => qq34) fun h => qq33)) (Tropic.fork qq11 32 (fun h => Tropic.Op.sub qq11 qq14 qq6) (Tropic.fork qq11 33 (fun h => qq6)
       fun h => qq35 / 2)))) (Tropic.fork qq11 40 (Tropic.fork qq11 37 (Tropic.fork qq11 35 (fun h => qq35) (Tropic.fork qq11 36 (fun h => Tropic.Op.sub qq11 (qq35 / 2) (Slot.self s)) fun h => Slot.self s)) (Tropic.fork qq11 38 (fun h =>
       qq37) (Tropic.fork qq11 39 (fun h => Tropic.Op.sub qq11 (Slot.self s) (Slot.t s * (qq38 / Slot.a s))) fun h => Slot.t s * (qq38 / Slot.a s)))) (Tropic.fork qq11 43 (Tropic.fork qq11 41 (fun h => Tropic.Op.sub qq11 (Slot.t s) qq21)
       (Tropic.fork qq11 42 (fun h => Slot.t s) fun h => qq38)) (Tropic.fork qq11 44 (fun h => Tropic.Op.sub qq11 (Slot.nu s) (Slot.mu s / Slot.a s)) (Tropic.fork qq11 45 (fun h => Tropic.Op.sub qq11 qq28 qq21) fun h =>
       qq38 / Slot.a s))))) }
     have qq40 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq11 qq39 1 qq13 33 rfl rfl) _ _ (Tropic.spot_intro qq11 qq39 0 qq14 33 rfl rfl) (And.right (Settings.on_r qq3)) (Tropic.Step.cmp_z _ _ _ _ qq15) qq26
     have qq41 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 33 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d qq2))) qq17 _ qq40
       (@Tropic.checked qq11 qq39 _ 33 rfl rfl)
     have qq42 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps qq3)))
     have qq43 := @Iff.mp _ (¬Tropic.Cmp qq11 qq16 qq19 qq14) (@Iff.refl _) (And.left (And.right qq42))
     have qq44 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq11 qq39 0 qq14 33 rfl rfl)
     have qq45 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq23 _ qq44) _ (@Tropic.Mag.plus qq11 qq39 qq23 _ (@Tropic.Mag.marked qq11 qq39 qq23 qq19 _ (@Tropic.spot_intro qq11 qq39 3 _ 33 rfl rfl)
       (@Tropic.Mag.rightMark qq11 qq23 _ qq19 qq25)) _ (@Tropic.Mag.weak qq11 qq39 qq23 _ qq19 _ (Tropic.spot_intro qq11 qq39 2 qq19 33 rfl rfl) _ _ (@Tropic.spot_intro qq11 qq39 3 _ 33 rfl rfl) (@Tropic.Step.cost_lb qq11 qq19)
       (@Tropic.Step.cmp_z qq11 qq16 qq19 qq14 qq43) (@Tropic.Mag.twoMark qq11 qq23)))
     have qq46 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq11 qq39 0 qq14 33 rfl rfl) _ _ (Tropic.spot_intro qq11 qq39 2 qq19 33 rfl rfl) qq43 qq17 _ qq45 (@Tropic.checked qq11 qq39 _ 33 rfl rfl)
     have qq47 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq11 qq39 5 _ 33 rfl rfl) (@Tropic.Mag.rightMark qq11 qq23 _ qq20 (Tropic.Mag.leftMark _ _ _ _ qq24))
     have qq48 := @Iff.mp _ (¬Tropic.Cmp qq11 qq19 qq20 qq14) (@Iff.refl _) (@And.right _ _ (And.right qq42))
     let qq49 := Tropic.Step.two qq11
     have qq50 := Tropic.Mag.weak _ _ _ qq49 _ _ (Tropic.spot_intro qq11 qq39 4 qq20 33 rfl rfl) _ _ (@Tropic.spot_intro qq11 qq39 5 _ 33 rfl rfl) (Tropic.Step.cost_lb qq11 qq20) (Tropic.Step.cmp_z _ _ _ _ qq48)
       (Tropic.Mag.twoMark qq11 qq23)
     have qq51 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq23 _ qq44) _ (Tropic.Mag.plus _ _ _ _ qq47 _ qq50)
     have qq52 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq11 qq39 0 qq14 33 rfl rfl) _ _ (Tropic.spot_intro qq11 qq39 4 qq20 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (And.right qq42))) qq17 _ qq51
       (@Tropic.checked qq11 qq39 _ 33 rfl rfl)
     have qq53 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq41 qq46) qq52
     have qq56 := fun (qq54 : Tropic.Good qq11 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good qq11 true true (Slot.t s)) (Tropic.Op.ltNot qq11 qq37 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero qq11 (Slot.t s) true qq54)
     have qq59 := fun (qq57 : Tropic.Good qq11 false false qq29) => @Iff.mp (0 < qq29) (¬Tropic.Good qq11 true true qq29) (Tropic.Op.ltNot qq11 qq37 qq29) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero qq11 qq29 true qq57)
     have qq60 := Tropic.Step.prod_nz qq11 (Slot.t s) qq29 qq27 rfl qq56 qq59
     have qq61 := Tropic.Mag.ofUnit _ _ qq23 _ (Tropic.Mag.negUnit _ _ _ qq44)
     have qq63 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq11 qq39 _ (@Tropic.Lin.radd qq11 qq39 _ _ (@Tropic.spot_intro qq11 qq39 20 _ 33 rfl rfl) qq14 _ (Tropic.spot_intro qq11 qq39 0 qq14 33 rfl rfl) qq22 _
       (@Tropic.spot_intro qq11 qq39 15 qq22 33 rfl rfl) (@Tropic.Op.subRow qq11 qq22 qq14))) _ (@Tropic.Lin.rzNeg qq11 qq39 _ (@Tropic.Lin.radd qq11 qq39 _ _ (@Tropic.spot_intro qq11 qq39 21 _ 33 rfl rfl) qq29 _
       (Tropic.spot_intro qq11 qq39 22 qq29 33 rfl rfl) qq14 _ (Tropic.spot_intro qq11 qq39 0 qq14 33 rfl rfl) (@Tropic.Op.subRow qq11 qq14 qq29)))
     have qq64 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq11 qq39 _ _ (@Tropic.spot_intro qq11 qq39 19 _ 33 rfl rfl) y _ (Tropic.spot_intro qq11 qq39 7 y 33 rfl rfl) qq22 _ (@Tropic.spot_intro qq11 qq39 15 qq22 33 rfl rfl)
       (@Tropic.Op.subRow qq11 qq22 y)) _ qq63
     have qq69 := fun (qq67 : ¬Tropic.Good qq11 true false (Tropic.Op.sub qq11 qq22 qq14)) => @Iff.mp (1 < qq22) _ (Tropic.Op.ltNot qq11 qq14 qq22) (@And.left _ _ (@Params.gaps_floorWide qq2)) (@Iff.mpr _ _ (@Tropic.Op.leSub qq11 qq22 qq14)
       (@Tropic.Step.sign_cover qq11 _ qq67))
     have qq70 := Tropic.Lin.ofGood _ _ _ qq29 _ _ _ (@Tropic.spot_intro qq11 qq39 20 _ 33 rfl rfl) (Classical.byContradiction qq69)
     have qq73 := fun (qq71 : ¬Tropic.Good qq11 true false (Tropic.Op.sub qq11 qq14 qq29)) => @Iff.mp (qq29 < 1) _ (Tropic.Op.ltNot qq11 qq29 qq14) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub qq11 qq14 qq29)
       (@Tropic.Step.sign_cover qq11 _ qq71))
     have qq74 := Tropic.Lin.ofGood _ _ _ qq29 _ _ _ (@Tropic.spot_intro qq11 qq39 21 _ 33 rfl rfl) (Classical.byContradiction qq73)
     have qq75 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 20)) qq70 (Tropic.Pack.spot (Nat.pow 33 21)) qq74
     have qq76 := Tropic.spot_intro qq11 qq39 19 (Tropic.Op.sub qq11 qq22 y) 33 rfl rfl
     have qq77 := @Iff.mp _ (Tropic.Good qq11 true true (Tropic.Op.sub qq11 qq22 y)) (Tropic.Op.leSub qq11 qq22 y) (@And.right _ _ hy)
     have qq78 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 19))) (Tropic.Lin.ofGood _ _ _ qq29 _ _ _ qq76 qq77) _ qq75
     have qq80 := fun (qq62 : ¬Tropic.Cmp qq11 qq49 qq29 y) => have qq65 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq11 qq39 7 y 33 rfl rfl) qq62 :); have qq66 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.ofZero _ _ true qq29 _ qq64) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7))) qq65 :);
       (Tropic.Lin.finish qq11 qq39 true qq29 true (Tropic.Pack.spot (Nat.pow 33 22)) (Tropic.spot_intro qq11 qq39 22 qq29 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 33 19)) (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 33 20)) (Tropic.Pack.spot (Nat.pow 33 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 15))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 21)) (Tropic.Pack.spot
          (Nat.pow 33 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 19))) (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 33 20)) (Tropic.Pack.spot (Nat.pow 33 21))))) (Tropic.Lin.plus _ _ _ _ _ qq66 _ qq78) 0 (@Tropic.checked qq11 qq39 _ 33 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot qq11 qq37 qq29) (HB.ell_pos (Slot.I s))) :)
     have qq81 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq80) qq59
     have qq82 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq25)
     have qq83 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq11 qq39 7 y 33 rfl rfl) _ _ (Tropic.spot_intro qq11 qq39 0 qq14 33 rfl rfl) (@And.right _ _ (@And.left _ _ hy)) qq81 qq82
     have qq84 := Tropic.spot_intro qq11 qq39 8 (Slot.nu s) 33 rfl rfl
     have qq91 := Tropic.Lin.ofZero _ _ true qq30 _ (@Tropic.Lin.rzPlus qq11 qq39 _ (@Tropic.Lin.rzNeg qq11 qq39 _ (@Tropic.Lin.radd qq11 qq39 qq5 _ (Tropic.spot_intro qq11 qq39 9 qq5 33 rfl rfl) qq7 _
       (Tropic.spot_intro qq11 qq39 23 qq7 33 rfl rfl) qq8 _ (Tropic.spot_intro qq11 qq39 10 qq8 33 rfl rfl) rfl)) _ (@Tropic.Lin.radd qq11 qq39 qq31 _ (Tropic.spot_intro qq11 qq39 24 qq31 33 rfl rfl) qq30 _
       (Tropic.spot_intro qq11 qq39 26 qq30 33 rfl rfl) qq8 _ (Tropic.spot_intro qq11 qq39 10 qq8 33 rfl rfl) (@Tropic.Op.subRow qq11 qq8 qq30)))
     have qq94 := Tropic.spot_intro qq11 qq39 28 (Slot.mu s / Slot.b s) 33 rfl rfl
     have qq97 := fun (qq95 : ¬Tropic.Good qq11 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good qq11 true true (Slot.t s)) (Tropic.Op.ltNot qq11 qq37 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.sign_cover _ _ qq95)
     have qq100 := fun (qq98 : ¬Tropic.Good qq11 true false qq29) => @Iff.mp (0 < qq29) (¬Tropic.Good qq11 true true qq29) (Tropic.Op.ltNot qq11 qq37 qq29) (HB.ell_pos (Slot.I s)) (Tropic.Step.sign_cover _ _ qq98)
     have qq101 := Tropic.Step.prod_sign qq11 (Slot.t s) qq29 qq27 rfl false false (Classical.byContradiction qq97) (Classical.byContradiction qq100)
     let qq102 := Tropic.Op.inv qq11 qq33
     have qq103 := Tropic.Step.inv_good qq11 qq33 qq102 rfl true false
     have qq105 := Tropic.Lin.ofZero _ _ true qq33 _ (@Tropic.Lin.rzNeg qq11 qq39 _ (@Tropic.Lin.radd qq11 qq39 _ _ (@Tropic.spot_intro qq11 qq39 29 _ 33 rfl rfl) qq34 _ (@Tropic.spot_intro qq11 qq39 30 qq34 33 rfl rfl) qq33 _
       (Tropic.spot_intro qq11 qq39 31 qq33 33 rfl rfl) (@Tropic.Op.subRow qq11 qq33 qq34)))
     have qq106 := Tropic.Step.inv_good qq11 qq34 qq28 rfl true false
     have qq109 := fun (qq107 : ¬Tropic.Good qq11 true false qq28) => @Iff.mp (0 < qq34) (¬Tropic.Good qq11 true true qq34) (Tropic.Op.ltNot qq11 qq37 qq34) (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (@Tropic.Step.inv_good qq11 qq34 qq28 rfl _ _)
       (@Tropic.Step.sign_cover qq11 qq28 qq107))
     have qq110 := Tropic.Lin.ofGood _ _ _ qq33 _ _ _ (Tropic.spot_intro qq11 qq39 30 qq34 33 rfl rfl) (Iff.mp qq106 (Classical.byContradiction qq109))
     have qq111 := Tropic.spot_intro qq11 qq39 29 (Tropic.Op.sub qq11 qq33 qq34) 33 rfl rfl
     have qq114 := fun (qq112 : ¬Tropic.Good qq11 true false (Tropic.Op.sub qq11 qq33 qq34)) => Iff.mp (Tropic.Op.ltNot qq11 qq34 qq33) (HB.lt (Slot.I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub qq11 qq33 qq34)
       (@Tropic.Step.sign_cover qq11 _ qq112))
     have qq115 := Tropic.Lin.ofGood _ _ _ qq33 _ _ _ qq111 (Classical.byContradiction qq114)
     have qq116 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 30)) qq110 (Tropic.Pack.spot (Nat.pow 33 29)) qq115
     have qq118 := fun (qq104 : ¬Tropic.Good qq11 true false qq33) => Tropic.Lin.finish qq11 qq39 true qq33 false (Tropic.Pack.spot (Nat.pow 33 31)) (Tropic.spot_intro qq11 qq39 31 qq33 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 29)) (Tropic.Pack.spot (Nat.pow 33 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 31))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 30)) (Tropic.Pack.spot
       (Nat.pow 33 29)))) (Tropic.Lin.plus _ _ _ _ _ qq105 _ qq116) 0 (@Tropic.checked qq11 qq39 _ 33 rfl rfl) qq104
     have qq119 := Tropic.Step.prod_sign qq11 qq27 qq102 (Slot.mu s / Slot.b s) (Tropic.Op.divRow qq11 qq27 qq33) false false qq101 (Iff.mpr qq103 (Classical.byContradiction qq118))
     have qq120 := Tropic.Lin.ofGood _ _ _ (Slot.nu s) false _ _ qq94 qq119
     have qq121 := Tropic.spot_intro qq11 qq39 27 (Tropic.Op.sub qq11 (Slot.mu s / Slot.b s) (Slot.nu s)) 33 rfl rfl
     have qq122 := Tropic.Op.leSub qq11 (Slot.mu s / Slot.b s) (Slot.nu s)
     have qq123 := @Iff.mp _ (Tropic.Good qq11 true true (Tropic.Op.sub qq11 (Slot.mu s / Slot.b s) (Slot.nu s))) qq122 (And.left (Slot.nu_bounds s))
     have qq124 := Tropic.Lin.ofGood _ _ _ (Slot.nu s) _ _ _ qq121 qq123
     have qq125 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 28)) qq120 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 27))) qq124
     have qq126 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq11 qq39 _ _ _ (@Tropic.Lin.radd qq11 qq39 _ _ (@Tropic.spot_intro qq11 qq39 27 _ 33 rfl rfl) _ _ qq84 _ _ (@Tropic.spot_intro qq11 qq39 28 _ 33 rfl rfl)
       (@Tropic.Op.subRow qq11 _ _))) _ qq125
     have qq128 := fun (qq93 : ¬Tropic.Good qq11 true false (Slot.nu s)) => Tropic.Lin.finish qq11 qq39 true (Slot.nu s) false (Tropic.Pack.spot (Nat.pow 33 8)) qq84 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 33 27)) (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 28)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 28)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 27))))) qq126 0
       (@Tropic.checked qq11 qq39 _ 33 rfl rfl) qq93
     have qq129 := Tropic.Step.prod_sign qq11 y (Slot.nu s) qq5 rfl false false (@And.left _ _ (@And.left _ _ hy)) (Classical.byContradiction qq128)
     have qq130 := fun (qq92 : Tropic.Promo qq11 false qq30 qq5) => Tropic.Step.promo_sign _ _ _ _ qq92 qq129
     have qq131 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq11 qq39 9 qq5 33 rfl rfl) qq130
     have qq132 := Tropic.Lin.plus _ _ _ _ _ qq91 (Tropic.Pack.spot (Nat.pow 33 9)) qq131
     have qq135 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq11 qq39 _ (@Tropic.Lin.radd qq11 qq39 _ _ (@Tropic.spot_intro qq11 qq39 21 _ 33 rfl rfl) qq29 _ (Tropic.spot_intro qq11 qq39 22 qq29 33 rfl rfl) qq14 _
       (Tropic.spot_intro qq11 qq39 0 qq14 33 rfl rfl) (@Tropic.Op.subRow qq11 qq14 qq29))) _ (@Tropic.Lin.radd qq11 qq39 _ _ (@Tropic.spot_intro qq11 qq39 32 _ 33 rfl rfl) qq6 _ (@Tropic.spot_intro qq11 qq39 33 qq6 33 rfl rfl) qq14 _
       (Tropic.spot_intro qq11 qq39 0 qq14 33 rfl rfl) (@Tropic.Op.subRow qq11 qq14 qq6))
     have qq138 := Tropic.spot_intro qq11 qq39 32 (Tropic.Op.sub qq11 qq14 qq6) 33 rfl rfl
     have qq139 := @Iff.mp (1 ≤ qq6) (Tropic.Good qq11 true true (Tropic.Op.sub qq11 qq14 qq6)) (Tropic.Op.leSub qq11 qq14 qq6) (@And.left _ _ (@Ambient.bound_K0 _))
     have qq140 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 21)) qq74 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 32))) (Tropic.Lin.ofGood _ _ _ qq29 _ _ _ qq138 qq139)
     have qq142 := fun (qq134 : ¬Tropic.Promo qq11 true qq29 qq6) => have qq136 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq11 qq39 33 qq6 33 rfl rfl) qq134 :); have qq137 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.ofZero _ _ true qq29 _ qq135) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 33))) qq136 :);
       (Tropic.Lin.finish qq11 qq39 true qq29 true (Tropic.Pack.spot (Nat.pow 33 22)) (Tropic.spot_intro qq11 qq39 22 qq29 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 21)) (Tropic.Pack.spot (Nat.pow 33 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 32))
          (Tropic.Pack.spot (Nat.pow 33 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 33)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 21)) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 33 32))))) (Tropic.Lin.plus _ _ _ _ _ qq137 _ qq140) 0 (@Tropic.checked qq11 qq39 _ 33 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot qq11 qq37 qq29) (HB.ell_pos (Slot.I s))) :)
     have qq144 := fun (qq133 : ¬Tropic.Good qq11 true false qq6) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction qq142) (Tropic.Step.sign_cover _ _ qq133)
     have qq146 := Tropic.spot_intro qq11 qq39 37 (Slot.self s) 33 rfl rfl
     have qq147 := Tropic.spot_intro qq11 qq39 34 (qq35 / 2) 33 rfl rfl
     have qq148 := Tropic.Op.flipMul qq11 qq35 (Tropic.Op.inv qq11 2) (qq35 / 2) (Tropic.Op.divRow qq11 qq35 2)
     have qq149 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow qq11 2)
     have qq150 := Tropic.Lin.rscale _ _ _ _ qq147 _ _ (Tropic.spot_intro qq11 qq39 35 qq35 33 rfl rfl) _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ qq148 qq149)
     have qq151 := Tropic.Lin.rzPlus _ _ _ qq150 _ (@Tropic.Lin.rzTimes qq11 qq39 _ (@Tropic.Lin.radd qq11 qq39 _ _ (@Tropic.spot_intro qq11 qq39 36 _ 33 rfl rfl) _ _ qq146 _ _ qq147 (@Tropic.Op.subRow qq11 _ _)) 2)
     have qq152 := Tropic.Step.prod_sign qq11 (Slot.t s) (Slot.nu s) qq35 rfl false false (Classical.byContradiction qq97) (Classical.byContradiction qq128)
     have qq153 := Tropic.Lin.ofGood _ _ _ (Slot.self s) false _ _ (Tropic.spot_intro qq11 qq39 35 qq35 33 rfl rfl) qq152
     have qq154 := Tropic.spot_intro qq11 qq39 36 (Tropic.Op.sub qq11 (qq35 / 2) (Slot.self s)) 33 rfl rfl
     have qq155 := @Iff.mp _ (Tropic.Good qq11 true true (Tropic.Op.sub qq11 (qq35 / 2) (Slot.self s))) (Tropic.Op.leSub qq11 (qq35 / 2) (Slot.self s)) (@And.left _ _ (@Slot.self_bounds s))
     have qq156 := Tropic.Lin.ofGood _ _ _ (Slot.self s) _ _ _ qq154 qq155
     have qq157 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 36))) qq156 2
     have qq158 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 35)) qq153 _ qq157
     have qq159 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true (Slot.self s) _ qq151) _ qq158
     have qq161 := fun (qq145 : ¬Tropic.Good qq11 true false (Slot.self s)) => Tropic.Lin.finish qq11 qq39 true (Slot.self s) false (Tropic.Pack.spot (Nat.pow 33 37)) qq146 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 34)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 35)) 1))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 36))
       (Tropic.Pack.spot (Nat.pow 33 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 34)))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 35)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 36))) 2))) qq159 1
       (@Tropic.checked qq11 qq39 _ 33 rfl rfl) qq145
     have qq162 := Tropic.Step.prod_sign qq11 qq6 (Slot.self s) qq7 rfl false false (Classical.byContradiction qq144) (Classical.byContradiction qq161)
     have qq163 := Tropic.Lin.ofGood _ _ _ qq30 false _ _ (Tropic.spot_intro qq11 qq39 23 qq7 33 rfl rfl) qq162
     have qq185 := Tropic.Lin.ofZero _ _ true qq32 _ (@Tropic.Lin.rzNeg qq11 qq39 _ (@Tropic.Lin.radd qq11 qq39 qq32 _ (Tropic.spot_intro qq11 qq39 25 qq32 33 rfl rfl) qq30 _ (Tropic.spot_intro qq11 qq39 26 qq30 33 rfl rfl) qq37 _
       (@Tropic.spot_intro qq11 qq39 38 qq37 33 rfl rfl) (@Tropic.Op.subRow qq11 qq37 qq30)))
     have qq186 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) qq37)
     have qq187 := Tropic.Lin.ofGood _ _ _ qq32 _ _ _ (Tropic.spot_intro qq11 qq39 38 qq37 33 rfl rfl) qq186
     have qq191 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) qq37)
     have qq192 := Tropic.Lin.ofGood _ _ _ qq30 _ _ _ (Tropic.spot_intro qq11 qq39 38 qq37 33 rfl rfl) qq191
     let qq209 := Tropic.Mag.join qq11 (Tropic.Mag.join qq11 (Tropic.Mag.join qq11 (Tropic.Mag.join qq11 (Tropic.Mag.join qq11 qq20 qq21) qq22) qq18) qq16) qq19
     have qq210 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark qq11 qq209)
     have qq211 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq210)
     have qq212 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq211)
     have qq213 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq11 qq39 5 _ 33 rfl rfl) qq212
     have qq214 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq142)
     have qq218 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq211)
     have qq219 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq11 qq39 11 _ 33 rfl rfl) qq218
     have qq220 := @Iff.mp _ (¬Tropic.Cmp qq11 qq12 qq21 qq14) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap qq2)))
     have qq221 := Tropic.Mag.weak _ _ _ qq49 _ _ (Tropic.spot_intro qq11 qq39 12 qq21 33 rfl rfl) _ _ (@Tropic.spot_intro qq11 qq39 11 _ 33 rfl rfl) (Tropic.Step.cost_lb qq11 qq21) (Tropic.Step.cmp_z _ _ _ _ qq220)
       (Tropic.Mag.twoMark qq11 qq209)
     have qq222 := Tropic.Mag.weak _ _ _ qq49 _ _ (Tropic.spot_intro qq11 qq39 33 qq6 33 rfl rfl) _ _ (Tropic.spot_intro qq11 qq39 0 qq14 33 rfl rfl) (@And.right _ _ (@Ambient.bound_K0 _)) (Tropic.Step.cmp_link _ qq49 _ _ qq214 qq59)
       (Tropic.Mag.twoMark qq11 qq209)
     have qq223 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ qq221 2) _ qq222
     have qq224 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ qq219 2) _ qq223
     have qq226 := Tropic.spot_intro qq11 qq39 46 (qq38 / Slot.a s) 33 rfl rfl
     have qq228 := Tropic.spot_intro qq11 qq39 42 (Slot.t s) 33 rfl rfl
     have qq229 := Tropic.Op.scaleMul _ _ _ _ _ _ (Tropic.Op.flipMul qq11 (Slot.t s) 2 qq38 rfl) (Tropic.Op.castRow qq11 2)
     have qq230 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro qq11 qq39 43 qq38 33 rfl rfl) _ _ qq228 _ _ qq229
     have qq234 := fun (qq227 : ¬Tropic.Promo qq11 true (Slot.t s) qq38) => have qq231 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq11 qq39 43 qq38 33 rfl rfl) qq227 :); have qq232 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.ofZero _ _ true (Slot.t s) _ qq230) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 43))) qq231 :);
       (Tropic.Lin.finish qq11 qq39 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 33 42)) qq228 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 43)) 1) (Tropic.Pack.swap (Tropic.Pack.times
          (Tropic.Pack.spot (Nat.pow 33 42)) 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 43)))) qq232 1 (@Tropic.checked qq11 qq39 _ 33 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot qq11 qq37 (Slot.t s)) (Slot.t_pos s)) :)
     have qq235 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq234)
     have qq238 := fun (qq236 : Tropic.Good qq11 false false qq28) => @Iff.mp (0 < qq34) (¬Tropic.Good qq11 true true qq34) (Tropic.Op.ltNot qq11 qq37 qq34) (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (@Tropic.Step.inv_good qq11 qq34 qq28 rfl _ _)
       (@Tropic.Step.of_zero qq11 qq28 _ qq236))
     have qq239 := Tropic.Step.prod_nz qq11 qq38 qq28 (qq38 / Slot.a s) (Tropic.Op.divRow qq11 qq38 qq34) (Tropic.Step.cmp_link _ qq49 _ _ qq235 qq56) qq238
     have qq240 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq11 qq39 43 qq38 33 rfl rfl) _ _ (Tropic.spot_intro qq11 qq39 13 qq28 33 rfl rfl) _ _ qq226 (Tropic.Op.divRow qq11 qq38 qq34) qq239
     have qq243 := Tropic.spot_intro qq11 qq39 45 (Tropic.Op.sub qq11 qq28 qq21) 33 rfl rfl
     have qq244 := @Iff.mp _ (Tropic.Good qq11 true true (Tropic.Op.sub qq11 qq28 qq21)) (Tropic.Op.leSub qq11 qq28 qq21) (@And.left _ _ (@And.right _ _ hs))
     have qq249 := fun (qq247 : Tropic.Good qq11 true true qq28) => @Iff.mp (0 < qq34) (¬Tropic.Good qq11 true true qq34) (Tropic.Op.ltNot qq11 qq37 qq34) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
       (@Tropic.Step.inv_good qq11 qq34 qq28 rfl _ _) qq247)
     have qq251 := fun (qq241 : ¬Tropic.Promo qq11 true qq28 qq21) => have qq242 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq11 qq39 12 qq21 33 rfl rfl) qq241 :); have qq245 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 33 12))) qq242 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 45))) (Tropic.Lin.ofGood _ _ _ qq28 _ _ _ qq243 qq244) :); have qq246 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq11 qq39 _ qq28 _
       (@Tropic.Lin.radd qq11 qq39 _ _ (@Tropic.spot_intro qq11 qq39 45 _ 33 rfl rfl) qq21 _ (Tropic.spot_intro qq11 qq39 12 qq21 33 rfl rfl) qq28 _ (Tropic.spot_intro qq11 qq39 13 qq28 33 rfl rfl)
       (@Tropic.Op.subRow qq11 qq28 qq21))) _ qq245 :); (Tropic.Lin.finish qq11 qq39 true qq28 true (Tropic.Pack.spot (Nat.pow 33 13)) (Tropic.spot_intro qq11 qq39 13 qq28 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                           (Tropic.Pack.spot (Nat.pow 33 45)) (Tropic.Pack.spot (Nat.pow 33 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 33 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 45))))) qq246 0 (@Tropic.checked qq11 qq39 _ 33 rfl rfl) qq249 :)
     have qq252 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq251)
     have qq253 := Tropic.Mag.weak _ _ _ qq49 _ _ (Tropic.spot_intro qq11 qq39 13 qq28 33 rfl rfl) _ _ (Tropic.spot_intro qq11 qq39 12 qq21 33 rfl rfl) qq252 qq238 (Tropic.Mag.twoMark qq11 qq209)
     have qq254 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq11 qq39 qq209 _ (@Tropic.Mag.ofMul qq11 qq39 _ _ qq228 _ _ qq226 _ _ (@Tropic.spot_intro qq11 qq39 40 _ 33 rfl rfl) rfl
       (@Tropic.Step.prod_nz qq11 _ _ _ rfl qq56 qq239))) _ qq253
     have qq255 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq209 _ qq240) _ qq254
     have qq257 := Tropic.Mag.rootMark qq11 (Tropic.Mag.join qq11 (Tropic.Mag.join qq11 (Tropic.Mag.join qq11 (Tropic.Mag.join qq11 qq19 qq21) qq22) qq18) qq16)
     have qq258 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq257)
     have qq259 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq258)
     have qq260 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq11 qq39 11 _ 33 rfl rfl) qq259
     have qq261 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq11 qq39 _ _ qq44) _ qq260
     have qq264 := Tropic.spot_intro qq11 qq39 41 (Tropic.Op.sub qq11 (Slot.t s) qq21) 33 rfl rfl
     have qq265 := @Iff.mp _ (Tropic.Good qq11 true true (Tropic.Op.sub qq11 (Slot.t s) qq21)) (Tropic.Op.leSub qq11 (Slot.t s) qq21) (@And.right _ _ (@And.right _ _ hs))
     have qq266 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ qq264 qq265
     have qq270 := fun (qq262 : ¬Tropic.Cmp qq11 qq49 (Slot.t s) qq21) => have qq263 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq11 qq39 12 qq21 33 rfl rfl) qq262 :); have qq267 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 12))) qq263 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 41))) qq266 :); have qq268 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq11 qq39 _ _ _ (@Tropic.Lin.radd qq11 qq39 _ _
       (@Tropic.spot_intro qq11 qq39 41 _ 33 rfl rfl) qq21 _ (Tropic.spot_intro qq11 qq39 12 qq21 33 rfl rfl) _ _ qq228 (@Tropic.Op.subRow qq11 _ qq21))) _ qq267 :);
       (Tropic.Lin.finish qq11 qq39 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 33 42)) qq228 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 41)) (Tropic.Pack.spot (Nat.pow 33 12))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 33 42)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 41))))) qq268 0 (@Tropic.checked qq11 qq39 _ 33 rfl rfl) (@Iff.mp _ _
       (Tropic.Op.ltNot qq11 qq37 (Slot.t s)) (Slot.t_pos s)) :)
     have qq271 := Tropic.Mag.twoMark qq11 (Tropic.Mag.join qq11 (Tropic.Mag.join qq11 (Tropic.Mag.join qq11 (Tropic.Mag.join qq11 qq19 qq21) qq22) qq18) qq16)
     have qq272 := Tropic.Mag.weak _ _ _ _ _ _ qq228 _ _ (Tropic.spot_intro qq11 qq39 12 qq21 33 rfl rfl) (Classical.byContradiction qq270) qq56 qq271
     have qq276 := @Iff.mp _ (¬Tropic.Cmp qq11 qq21 qq22 qq14) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap qq2)))
     have qq277 := @Iff.mp _ (¬Tropic.Cmp qq11 qq12 qq22 qq14) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide qq2)))
     have qq278 := Tropic.Mag.weak _ _ _ qq49 _ _ (Tropic.spot_intro qq11 qq39 15 qq22 33 rfl rfl) _ _ (@Tropic.spot_intro qq11 qq39 16 _ 33 rfl rfl) (Tropic.Step.cost_lb qq11 qq22) (Tropic.Step.cmp_z _ _ _ _ qq277) qq271
     have qq279 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked qq11 qq39 _ qq22 _ (@Tropic.spot_intro qq11 qq39 16 _ 33 rfl rfl) (@Tropic.Mag.rightMark qq11 _ _ qq22 qq258)) _ qq278
     have qq280 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq11 qq39 _ _ qq44) _ qq279
     have qq281 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq11 qq39 0 qq14 33 rfl rfl) _ _ (Tropic.spot_intro qq11 qq39 15 qq22 33 rfl rfl) qq276 qq17 _ qq280 (@Tropic.checked qq11 qq39 _ 33 rfl rfl)
     have qq282 := @Iff.mp _ (¬Tropic.Cmp qq11 qq22 qq18 qq14) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide qq2)))
     have qq283 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq11 qq39 _ _ qq44) _ (@Tropic.Mag.plus qq11 qq39 _ _ (@Tropic.Mag.marked qq11 qq39 _ qq18 _ (@Tropic.spot_intro qq11 qq39 18 _ 33 rfl rfl) (@Tropic.Mag.rightMark qq11 _ _ qq18
       (Tropic.Mag.leftMark _ _ _ _ qq257))) _ (@Tropic.Mag.weak qq11 qq39 _ qq49 qq18 _ (Tropic.spot_intro qq11 qq39 17 qq18 33 rfl rfl) _ _ (@Tropic.spot_intro qq11 qq39 18 _ 33 rfl rfl) (@Tropic.Step.cost_lb qq11 qq18)
       (@Tropic.Step.cmp_z qq11 qq22 qq18 qq14 qq282) qq271))
     have qq284 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq11 qq39 0 qq14 33 rfl rfl) _ _ (Tropic.spot_intro qq11 qq39 17 qq18 33 rfl rfl) qq282 qq17 _ qq283 (@Tropic.checked qq11 qq39 _ 33 rfl rfl)
     have qq286 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq11 qq39 0 qq14 33 rfl rfl) _ _ (Tropic.spot_intro qq11 qq39 1 qq13 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d qq2))) qq17 _
       (@Tropic.Mag.weak qq11 qq39 _ qq16 qq13 _ (Tropic.spot_intro qq11 qq39 1 qq13 33 rfl rfl) qq14 _ (Tropic.spot_intro qq11 qq39 0 qq14 33 rfl rfl) (And.right (Settings.on_r qq3)) (Tropic.Step.cmp_z _ _ _ _ qq15)
       (@Tropic.Mag.rightMark qq11 _ _ qq16 qq257)) (@Tropic.checked qq11 qq39 _ 33 rfl rfl)
     have qq287 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq11 qq39 _ _ qq44) _ (@Tropic.Mag.plus qq11 qq39 _ _ (@Tropic.Mag.marked qq11 qq39 _ qq19 _ (@Tropic.spot_intro qq11 qq39 3 _ 33 rfl rfl) (@Tropic.Mag.leftMark qq11 _ qq19 qq21
       (Tropic.Mag.leftMark _ _ _ _ qq258))) _ (@Tropic.Mag.weak qq11 qq39 _ qq49 qq19 _ (Tropic.spot_intro qq11 qq39 2 qq19 33 rfl rfl) _ _ (@Tropic.spot_intro qq11 qq39 3 _ 33 rfl rfl) (@Tropic.Step.cost_lb qq11 qq19)
       (@Tropic.Step.cmp_z qq11 qq16 qq19 qq14 qq43) qq271))
     have qq288 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq11 qq39 0 qq14 33 rfl rfl) _ _ (Tropic.spot_intro qq11 qq39 2 qq19 33 rfl rfl) qq43 qq17 _ qq287 (@Tropic.checked qq11 qq39 _ 33 rfl rfl)
     have qq290 := fun (qq256 : Tropic.Cmp qq11 qq49 qq20 (Slot.t s)) => have qq273 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak qq11 qq39 _ qq49 qq20 _ (Tropic.spot_intro qq11 qq39 4 qq20 33 rfl rfl) _ _ qq228 qq256
       (Tropic.Step.cmp_z _ _ _ _ qq48) (@Tropic.Mag.twoMark qq11 _)) _ qq272 :); have qq274 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak qq11 qq39 _ qq49 qq21 _ (Tropic.spot_intro qq11 qq39 12 qq21 33 rfl rfl) _ _
       (@Tropic.spot_intro qq11 qq39 11 _ 33 rfl rfl) (Tropic.Step.cost_lb qq11 qq21) (Tropic.Step.cmp_z _ _ _ _ qq220) (@Tropic.Mag.twoMark qq11 _)) _ qq273 :); have qq275 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro qq11 qq39 0 qq14 33 rfl rfl) _ _ (Tropic.spot_intro qq11 qq39 4 qq20 33 rfl rfl) qq48 qq17 _ (Tropic.Mag.plus _ _ _ _ qq261 _ qq274) (@Tropic.checked qq11 qq39 _ 33 rfl rfl) :);
       have qq285 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq275 qq281) qq284 :); have qq289 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq285 qq286) qq288 :); (Tropic.Mag.finish _ _ qq289 :)
     have qq291 := Tropic.Mag.strong _ _ qq209 _ _ _ qq228 _ _ (Tropic.spot_intro qq11 qq39 4 qq20 33 rfl rfl) qq290 qq56
     have qq295 := Tropic.Lin.ofGood _ _ _ qq7 false _ _ (Tropic.spot_intro qq11 qq39 9 qq5 33 rfl rfl) qq129
     have qq307 := Tropic.spot_intro qq11 qq39 14 (Slot.mu s / Slot.a s) 33 rfl rfl
     have qq308 := Tropic.Step.prod_nz qq11 qq27 qq28 (Slot.mu s / Slot.a s) (Tropic.Op.divRow qq11 qq27 qq34) qq60 qq238
     have qq309 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq11 qq39 6 qq27 33 rfl rfl) _ _ (Tropic.spot_intro qq11 qq39 13 qq28 33 rfl rfl) _ _ qq307 (Tropic.Op.divRow qq11 qq27 qq34) qq308
     have qq310 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak qq11 qq39 qq23 qq49 qq21 _ (Tropic.spot_intro qq11 qq39 12 qq21 33 rfl rfl) _ _ (@Tropic.spot_intro qq11 qq39 11 _ 33 rfl rfl) (Tropic.Step.cost_lb qq11 qq21)
       (Tropic.Step.cmp_z _ _ _ _ qq220) (Tropic.Mag.twoMark qq11 qq23)) _ (Tropic.Mag.ofUnit _ _ qq23 _ qq309)
     have qq311 := Tropic.Mag.weak _ _ _ qq49 _ _ (Tropic.spot_intro qq11 qq39 13 qq28 33 rfl rfl) _ _ (Tropic.spot_intro qq11 qq39 12 qq21 33 rfl rfl) qq252 qq238 (Tropic.Mag.twoMark qq11 qq23)
     have qq314 := Tropic.spot_intro qq11 qq39 44 (Tropic.Op.sub qq11 (Slot.nu s) (Slot.mu s / Slot.a s)) 33 rfl rfl
     have qq315 := Tropic.Op.leSub qq11 (Slot.nu s) (Slot.mu s / Slot.a s)
     have qq316 := @Iff.mp _ (Tropic.Good qq11 true true (Tropic.Op.sub qq11 (Slot.nu s) (Slot.mu s / Slot.a s))) qq315 (And.right (Slot.nu_bounds s))
     have qq317 := Tropic.Lin.ofGood _ _ _ (Slot.nu s) _ _ _ qq314 qq316
     have qq334 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq23 _ qq44) _ (@Tropic.Mag.plus qq11 qq39 qq23 _ (@Tropic.Mag.marked qq11 qq39 qq23 qq22 _ (@Tropic.spot_intro qq11 qq39 16 _ 33 rfl rfl)
       (@Tropic.Mag.rightMark qq11 qq23 _ qq22 (Tropic.Mag.rootMark qq11 qq23))) _ (@Tropic.Mag.weak qq11 qq39 qq23 qq49 qq22 _ (Tropic.spot_intro qq11 qq39 15 qq22 33 rfl rfl) _ _ (@Tropic.spot_intro qq11 qq39 16 _ 33 rfl rfl)
       (Tropic.Step.cost_lb qq11 qq22) (Tropic.Step.cmp_z _ _ _ _ qq277) (Tropic.Mag.twoMark qq11 qq23)))
     have qq335 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq11 qq39 0 qq14 33 rfl rfl) _ _ (Tropic.spot_intro qq11 qq39 15 qq22 33 rfl rfl) qq276 qq17 _ qq334 (@Tropic.checked qq11 qq39 _ 33 rfl rfl)
     have qq337 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq23 _ qq44) _ (@Tropic.Mag.plus qq11 qq39 qq23 _ (@Tropic.Mag.marked qq11 qq39 qq23 qq18 _ (@Tropic.spot_intro qq11 qq39 18 _ 33 rfl rfl) qq82) _
       (@Tropic.Mag.weak qq11 qq39 qq23 qq49 qq18 _ (Tropic.spot_intro qq11 qq39 17 qq18 33 rfl rfl) _ _ (@Tropic.spot_intro qq11 qq39 18 _ 33 rfl rfl) (@Tropic.Step.cost_lb qq11 qq18) (@Tropic.Step.cmp_z qq11 qq22 qq18 qq14 qq282)
       (Tropic.Mag.twoMark qq11 qq23)))
     have qq338 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq11 qq39 0 qq14 33 rfl rfl) _ _ (Tropic.spot_intro qq11 qq39 17 qq18 33 rfl rfl) qq282 qq17 _ qq337 (@Tropic.checked qq11 qq39 _ 33 rfl rfl)
     have qq355 := Tropic.spot_intro qq11 qq39 39 (Tropic.Op.sub qq11 (Slot.self s) (Slot.t s * (qq38 / Slot.a s))) 33 rfl rfl
     have qq356 := @Iff.mp _ (Tropic.Good qq11 true true (Tropic.Op.sub qq11 (Slot.self s) (Slot.t s * (qq38 / Slot.a s)))) (@Tropic.Op.leSub qq11 _ _) (@And.right _ _ (@Slot.self_bounds s))
     have qq357 := Tropic.Lin.ofGood _ _ _ (Slot.self s) _ _ _ qq355 qq356
     have qq369 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes qq11 qq39 _ (@Tropic.Lin.radd qq11 qq39 _ _ qq264 qq21 _ (Tropic.spot_intro qq11 qq39 12 qq21 33 rfl rfl) _ _ qq228 (@Tropic.Op.subRow qq11 _ qq21)) 2) _
       (@Tropic.Lin.rzNeg qq11 qq39 _ qq230)
     have qq372 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 41))) (@Tropic.Lin.ofGood qq11 qq39 _ qq38 _ _ _ qq264 qq265) 2
     have qq374 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction qq234)
     have qq376 := fun (qq368 : ¬Tropic.Cmp qq11 qq49 qq38 qq21) => have qq370 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq11 qq39 12 qq21 33 rfl rfl) qq368 :); have qq371 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 33 12))) qq370 2 :); have qq373 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq38 _ qq369) _ (Tropic.Lin.plus _ _ _ _ _ qq371 _ qq372) :);
       (Tropic.Lin.finish qq11 qq39 true qq38 true (Tropic.Pack.spot (Nat.pow 33 43)) (Tropic.spot_intro qq11 qq39 43 qq38 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 33 41)) (Tropic.Pack.spot (Nat.pow 33 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 42)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 43)) 1)
          (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 42)) 2))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 12))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 33 41))) 2))) qq373 0 (@Tropic.checked qq11 qq39 _ 33 rfl rfl) qq374 :)
     have qq377 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq11 qq39 43 qq38 33 rfl rfl) _ _ (Tropic.spot_intro qq11 qq39 12 qq21 33 rfl rfl) (Classical.byContradiction qq376) (Tropic.Step.cmp_link _ qq49 _ _ qq235 qq56)
       (Tropic.Mag.twoMark qq11 qq209)
     have qq381 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq209 _ qq44) _ (@Tropic.Mag.plus qq11 qq39 qq209 _ (@Tropic.Mag.marked qq11 qq39 qq209 qq22 _ (@Tropic.spot_intro qq11 qq39 16 _ 33 rfl rfl)
       (@Tropic.Mag.rightMark qq11 qq209 _ qq22 qq211)) _ (@Tropic.Mag.weak qq11 qq39 qq209 qq49 qq22 _ (Tropic.spot_intro qq11 qq39 15 qq22 33 rfl rfl) _ _ (@Tropic.spot_intro qq11 qq39 16 _ 33 rfl rfl) (Tropic.Step.cost_lb qq11 qq22)
       (Tropic.Step.cmp_z _ _ _ _ qq277) (Tropic.Mag.twoMark qq11 qq209)))
     have qq382 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq11 qq39 0 qq14 33 rfl rfl) _ _ (Tropic.spot_intro qq11 qq39 15 qq22 33 rfl rfl) qq276 qq17 _ qq381 (@Tropic.checked qq11 qq39 _ 33 rfl rfl)
     have qq383 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq209 _ qq44) _ (@Tropic.Mag.plus qq11 qq39 qq209 _ (@Tropic.Mag.marked qq11 qq39 qq209 qq18 _ (@Tropic.spot_intro qq11 qq39 18 _ 33 rfl rfl)
       (@Tropic.Mag.rightMark qq11 qq209 _ qq18 (Tropic.Mag.leftMark _ _ _ _ qq210))) _ (@Tropic.Mag.weak qq11 qq39 qq209 qq49 qq18 _ (Tropic.spot_intro qq11 qq39 17 qq18 33 rfl rfl) _ _ (@Tropic.spot_intro qq11 qq39 18 _ 33 rfl rfl)
       (@Tropic.Step.cost_lb qq11 qq18) (@Tropic.Step.cmp_z qq11 qq22 qq18 qq14 qq282) (Tropic.Mag.twoMark qq11 qq209)))
     have qq384 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq11 qq39 0 qq14 33 rfl rfl) _ _ (Tropic.spot_intro qq11 qq39 17 qq18 33 rfl rfl) qq282 qq17 _ qq383 (@Tropic.checked qq11 qq39 _ 33 rfl rfl)
     have qq386 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq11 qq39 1 qq13 33 rfl rfl) _ _ (Tropic.spot_intro qq11 qq39 0 qq14 33 rfl rfl) (And.right (Settings.on_r qq3)) (Tropic.Step.cmp_z _ _ _ _ qq15)
       (@Tropic.Mag.rightMark qq11 qq209 _ qq16 qq210)
     have qq387 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq11 qq39 0 qq14 33 rfl rfl) _ _ (Tropic.spot_intro qq11 qq39 1 qq13 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d qq2))) qq17 _ qq386
       (@Tropic.checked qq11 qq39 _ 33 rfl rfl)
     have qq388 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq209 _ qq44) _ (@Tropic.Mag.plus qq11 qq39 qq209 _ (@Tropic.Mag.marked qq11 qq39 qq209 qq19 _ (@Tropic.spot_intro qq11 qq39 3 _ 33 rfl rfl)
       (@Tropic.Mag.rightMark qq11 qq209 _ qq19 (Tropic.Mag.rootMark qq11 qq209))) _ (@Tropic.Mag.weak qq11 qq39 qq209 qq49 qq19 _ (Tropic.spot_intro qq11 qq39 2 qq19 33 rfl rfl) _ _ (@Tropic.spot_intro qq11 qq39 3 _ 33 rfl rfl)
       (@Tropic.Step.cost_lb qq11 qq19) (@Tropic.Step.cmp_z qq11 qq16 qq19 qq14 qq43) (Tropic.Mag.twoMark qq11 qq209)))
     have qq389 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq11 qq39 0 qq14 33 rfl rfl) _ _ (Tropic.spot_intro qq11 qq39 2 qq19 33 rfl rfl) qq43 qq17 _ qq388 (@Tropic.checked qq11 qq39 _ 33 rfl rfl)
     have qq391 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq209 _ qq44) _ (@Tropic.Mag.plus qq11 qq39 qq209 _ qq213 _ (@Tropic.Mag.weak qq11 qq39 qq209 qq49 qq20 _ (Tropic.spot_intro qq11 qq39 4 qq20 33 rfl rfl) _ _
       (@Tropic.spot_intro qq11 qq39 5 _ 33 rfl rfl) (Tropic.Step.cost_lb qq11 qq20) (Tropic.Step.cmp_z _ _ _ _ qq48) (Tropic.Mag.twoMark qq11 qq209)))
     have qq392 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq11 qq39 0 qq14 33 rfl rfl) _ _ (Tropic.spot_intro qq11 qq39 4 qq20 33 rfl rfl) qq48 qq17 _ qq391 (@Tropic.checked qq11 qq39 _ 33 rfl rfl)
     have qq403 := Tropic.Lin.ofGood _ _ _ qq8 false _ _ (Tropic.spot_intro qq11 qq39 9 qq5 33 rfl rfl) qq129
     have qq438 := fun (qq1 : ¬0 ≤ qq9) => have qq167 := (fun (qq166 : Tropic.Good qq11 true false qq30) => qq1 (@Iff.mpr _ _ (@RTrop.le qq4 _ qq9) qq166) :); have qq169 := (fun (qq90 : ¬Tropic.Promo qq11 true qq30 qq31) =>
       have qq164 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq11 qq39 24 qq31 33 rfl rfl) qq90 :); have qq165 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 23)) qq163 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 33 24))) qq164 :); (Tropic.Lin.finish qq11 qq39 true qq30 false (Tropic.Pack.spot (Nat.pow 33 26)) (Tropic.spot_intro qq11 qq39 26 qq30 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.spot (Nat.pow 33 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 24))
       (Tropic.Pack.spot (Nat.pow 33 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))))) (Tropic.Pack.spot (Nat.pow 33 9))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 23)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 33 24))))) (Tropic.Lin.plus _ _ _ _ _ qq132 _ qq165) 0 (@Tropic.checked qq11 qq39 _ 33 rfl rfl) qq167 :) :); have qq170 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq169) :); have qq173 := (fun
       (qq171 : Tropic.Good qq11 false false qq30) => have qq172 := (@Iff.mpr _ (Tropic.Good qq11 true false qq30) (@RTrop.le qq4 0 qq9) (Tropic.Step.of_zero qq11 qq30 false qq171) :); (qq1 qq172 :) :); have qq178 := (fun (qq175 : @Eq
       (NSA.Obj.El (fixed ℝ)) (@Scale.R.val qq4 0) qq30) => have qq176 := (Tropic.Step.of_zero qq11 qq30 false (@Iff.mp _ _ (@Tropic.Op.eqZero qq11 qq30) qq175) :); have qq177 := (@Iff.mpr _ (Tropic.Good qq11 true false qq30)
       (@RTrop.le qq4 0 qq9) qq176 :); (qq1 qq177 :) :); have qq179 := (Tropic.Op.impApp _ _ (@Scale.R.gap qq4 0 qq9) (Iff.mpr (@Iff.refl _) qq178) :); have qq181 := (fun (qq174 : ¬Tropic.Cmp qq11 qq20 qq14 qq32) => @Iff.mp _
       (¬¬Grow qq20 1 qq32) (@Iff.refl _) qq179 (@Iff.mpr _ _ (@Iff.refl _) qq174) :); have qq182 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq11 qq39 0 qq14 33 rfl rfl) _ _ (Tropic.spot_intro qq11 qq39 25 qq32 33 rfl rfl)
       (Classical.byContradiction qq181) qq17 (Tropic.Mag.rootMark qq11 qq20) :); have qq183 := (Tropic.Mag.weak _ _ _ qq49 _ _ (Tropic.spot_intro qq11 qq39 26 qq30 33 rfl rfl) _ _
       (Tropic.spot_intro qq11 qq39 24 qq31 33 rfl rfl) qq170 qq173 (Tropic.Mag.twoMark qq11 qq20) :); have qq197 := (fun (qq190 : ¬Tropic.Promo qq11 true qq30 qq32) => have qq193 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
       (Tropic.spot_intro qq11 qq39 25 qq32 33 rfl rfl) qq190 :); have qq194 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 38)) qq192 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 25))) qq193 :);
       have qq195 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq11 qq39 _ qq30 _ (@Tropic.Lin.radd qq11 qq39 qq32 _ (Tropic.spot_intro qq11 qq39 25 qq32 33 rfl rfl) qq30 _ (Tropic.spot_intro qq11 qq39 26 qq30 33 rfl rfl) qq37 _
       (Tropic.spot_intro qq11 qq39 38 qq37 33 rfl rfl) (@Tropic.Op.subRow qq11 qq37 qq30))) _ qq194 :); (Tropic.Lin.finish qq11 qq39 true qq30 false (Tropic.Pack.spot (Nat.pow 33 26)) (Tropic.spot_intro qq11 qq39 26 qq30 33 rfl rfl)
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 25)) (Tropic.Pack.spot (Nat.pow 33 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 38)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 38))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 25))))) qq195 0 (@Tropic.checked qq11 qq39 _ 33 rfl rfl) qq167 :) :); have qq198 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction qq197) :); have qq200 := (fun
       (qq184 : ¬Tropic.Cmp qq11 qq49 qq32 qq30) => have qq188 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro qq11 qq39 26 qq30 33 rfl rfl) qq184 :); have qq189 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 33 38))) qq187 (Tropic.Pack.spot (Nat.pow 33 26)) qq188 :); (Tropic.Lin.finish qq11 qq39 true qq32 true (Tropic.Pack.spot (Nat.pow 33 25)) (Tropic.spot_intro qq11 qq39 25 qq32 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 25)) (Tropic.Pack.spot (Nat.pow 33 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 38))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 33 38))) (Tropic.Pack.spot (Nat.pow 33 26)))) (Tropic.Lin.plus _ _ _ _ _ qq185 _ qq189) 0 (@Tropic.checked qq11 qq39 _ 33 rfl rfl) qq198 :) :); have qq201 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction qq181) qq17 :); have qq202 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq11 qq39 25 qq32 33 rfl rfl) _ _ (Tropic.spot_intro qq11 qq39 26 qq30 33 rfl rfl) (Classical.byContradiction qq200) qq201
       (Tropic.Mag.twoMark qq11 qq20) :); have qq203 := (Tropic.Mag.plus _ _ _ _ qq182 _ (Tropic.Mag.plus _ _ _ _ qq183 _ qq202) :); have qq205 := (fun (qq89 : ¬Tropic.Cmp qq11 qq20 qq14 qq31) =>
       have qq204 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq11 qq39 24 qq31 33 rfl rfl) _ _ (Tropic.spot_intro qq11 qq39 0 qq14 33 rfl rfl) qq89 (Tropic.Step.cmp_link _ qq49 _ _ qq170 qq173) _ qq203
       (@Tropic.checked qq11 qq39 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ qq204 :) :); have qq207 := (fun (qq88 : Tropic.Cmp qq11 qq20 qq8 qq14) => @Iff.mp _ (¬Tropic.Cmp qq11 qq20 qq14 qq31) (@Iff.refl _) (@Tropic.Op.impApp _ _
       (@Scale.res_approx qq4 qq8) qq88) (Classical.byContradiction qq205) :); have qq394 := (fun (qq208 : ¬Tropic.Good qq11 false false (Slot.self s)) => have qq215 := (Tropic.Step.prod_nz qq11 qq6 (Slot.self s) qq7 rfl
       (Tropic.Step.cmp_link _ qq49 _ _ qq214 qq59) qq208 :); have qq216 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq11 qq39 33 qq6 33 rfl rfl) _ _ qq146 _ _ (Tropic.spot_intro qq11 qq39 23 qq7 33 rfl rfl) rfl qq215 :);
       have qq217 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak qq11 qq39 qq209 qq49 qq20 _ (Tropic.spot_intro qq11 qq39 4 qq20 33 rfl rfl) _ _ (@Tropic.spot_intro qq11 qq39 5 _ 33 rfl rfl) (Tropic.Step.cost_lb qq11 qq20)
       (Tropic.Step.cmp_z _ _ _ _ qq48) (@Tropic.Mag.twoMark qq11 qq209)) _ (Tropic.Mag.ofUnit _ _ qq209 _ qq216) :); have qq225 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq213 _ qq217) _ qq224 :); have qq301 := (fun
       (qq299 : Tropic.Good qq11 true true qq7) => Tropic.Step.prod_nz qq11 qq6 (Slot.self s) qq7 rfl (Tropic.Step.cmp_link _ qq49 _ _ qq214 qq59) qq208 (Tropic.Step.sign_zero _ _ qq162 qq299) :); have qq303 := (fun
       (qq294 : Tropic.Good qq11 false false qq8) => have qq296 := (Tropic.Lin.ofGood _ _ _ qq7 _ _ _ (Tropic.spot_intro qq11 qq39 10 qq8 33 rfl rfl) (Tropic.Step.of_zero qq11 qq8 true qq294) :); have qq297 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.spot (Nat.pow 33 9)) qq295 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))) qq296 :); have qq298 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq11 qq39 _ qq7 _ (@Tropic.Lin.rzNeg qq11 qq39 _
       (@Tropic.Lin.radd qq11 qq39 qq5 _ (Tropic.spot_intro qq11 qq39 9 qq5 33 rfl rfl) qq7 _ (Tropic.spot_intro qq11 qq39 23 qq7 33 rfl rfl) qq8 _ (Tropic.spot_intro qq11 qq39 10 qq8 33 rfl rfl) rfl))) _ qq297 :);
       (Tropic.Lin.finish qq11 qq39 true qq7 true (Tropic.Pack.spot (Nat.pow 33 23)) (Tropic.spot_intro qq11 qq39 23 qq7 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9))
       (Tropic.Pack.spot (Nat.pow 33 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))))) qq298 0
       (@Tropic.checked qq11 qq39 _ 33 rfl rfl) qq301 :) :); have qq340 := (fun (qq293 : Tropic.Cmp qq11 qq49 qq8 qq5) => have qq304 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq11 qq39 7 y 33 rfl rfl) _ _ qq84 _ _
       (Tropic.spot_intro qq11 qq39 9 qq5 33 rfl rfl) rfl (Tropic.Step.cmp_link _ _ _ _ qq293 qq303) :); have qq305 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq23 _ qq304) _ (@Tropic.Mag.plus qq11 qq39 qq23 _
       (@Tropic.Mag.strong qq11 qq39 qq23 qq20 qq14 _ (Tropic.spot_intro qq11 qq39 0 qq14 33 rfl rfl) qq8 _ (Tropic.spot_intro qq11 qq39 10 qq8 33 rfl rfl) qq207 qq17) _ (@Tropic.Mag.marked qq11 qq39 qq23 qq21 _
       (@Tropic.spot_intro qq11 qq39 11 _ 33 rfl rfl) (@Tropic.Mag.rightMark qq11 qq23 _ qq21 qq24))) :); have qq306 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq61 _ qq83) _ qq305 :); have qq323 := (fun
       (qq321 : Tropic.Good qq11 false false (Slot.nu s)) => have qq322 := (Tropic.Step.prod_right qq11 y (Slot.nu s) qq5 rfl qq321 :); (Tropic.Step.cmp_link _ _ _ _ qq293 qq303 qq322 :) :); have qq326 := (fun
       (qq320 : Tropic.Good qq11 true true (Slot.nu s)) => have qq324 := (Tropic.Step.prod_sign qq11 (Slot.t s) (Slot.nu s) qq35 rfl false true (Classical.byContradiction qq97) qq320 :); (Tropic.Step.prod_nz qq11 (Slot.t s)
       (Slot.nu s) qq35 rfl qq56 qq323 (Tropic.Step.sign_zero _ _ qq152 qq324) :) :); have qq328 := (fun (qq312 : ¬Tropic.Cmp qq11 qq49 (Slot.nu s) (Slot.mu s / Slot.a s)) =>
       have qq313 := (Tropic.Lin.ofSmall _ _ true _ true _ _ qq307 qq312 :); have qq318 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14))) qq313 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 44))) qq317 :);
       have qq319 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq11 qq39 _ _ _ (@Tropic.Lin.radd qq11 qq39 _ _ (@Tropic.spot_intro qq11 qq39 44 _ 33 rfl rfl) _ _ qq307 _ _ qq84 (@Tropic.Op.subRow qq11 _ _))) _ qq318 :);
       (Tropic.Lin.finish qq11 qq39 true (Slot.nu s) true (Tropic.Pack.spot (Nat.pow 33 8)) qq84 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 44)) (Tropic.Pack.spot (Nat.pow 33 14))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 33 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 44))))) qq319 0 (@Tropic.checked qq11 qq39 _ 33 rfl rfl) qq326 :) :);
       have qq329 := (Tropic.Mag.weak _ _ _ _ _ _ qq84 _ _ qq307 (Classical.byContradiction qq328) qq323 (Tropic.Mag.twoMark qq11 qq23) :); have qq330 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq11 qq39 10 qq8 33 rfl rfl) _ _
       (Tropic.spot_intro qq11 qq39 9 qq5 33 rfl rfl) qq293 qq303 (Tropic.Mag.twoMark qq11 qq23) :); have qq331 := (Tropic.Mag.plus _ _ _ _ qq311 _ (Tropic.Mag.plus _ _ _ _ qq329 _ qq330) :); have qq332 := (Tropic.Mag.plus _ _ _ _ qq306 _
       (Tropic.Mag.plus _ _ _ _ qq310 _ qq331) :); have qq333 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq11 qq39 6 qq27 33 rfl rfl) _ _ (Tropic.spot_intro qq11 qq39 0 qq14 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) m) qq60 _ qq332
       (@Tropic.checked qq11 qq39 _ 33 rfl rfl) :); have qq336 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq53 qq333) qq335 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq336 qq338) :) :);
       have qq341 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq11 qq39 9 qq5 33 rfl rfl) qq340 :); have qq350 := (fun (qq345 : Tropic.Good qq11 true true qq8) => have qq346 := (Tropic.Lin.ofGood _ _ _ qq7 _ _ _
       (Tropic.spot_intro qq11 qq39 10 qq8 33 rfl rfl) qq345 :); have qq347 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 9)) qq295 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))) qq346 :);
       have qq348 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq11 qq39 _ qq7 _ (@Tropic.Lin.rzNeg qq11 qq39 _ (@Tropic.Lin.radd qq11 qq39 qq5 _ (Tropic.spot_intro qq11 qq39 9 qq5 33 rfl rfl) qq7 _
       (Tropic.spot_intro qq11 qq39 23 qq7 33 rfl rfl) qq8 _ (Tropic.spot_intro qq11 qq39 10 qq8 33 rfl rfl) rfl))) _ qq347 :); (Tropic.Lin.finish qq11 qq39 true qq7 true (Tropic.Pack.spot (Nat.pow 33 23))
       (Tropic.spot_intro qq11 qq39 23 qq7 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.spot (Nat.pow 33 23))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 33 10))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))))) qq348 0 (@Tropic.checked qq11 qq39 _ 33 rfl rfl) qq301 :) :); have qq352 := (fun
       (qq292 : ¬Tropic.Cmp qq11 qq49 qq8 qq7) => have qq342 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq11 qq39 23 qq7 33 rfl rfl) qq292 :); have qq343 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 33 9))) qq341 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 23))) qq342 :); have qq344 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq11 qq39 _ qq8 _ (@Tropic.Lin.radd qq11 qq39 qq5 _
       (Tropic.spot_intro qq11 qq39 9 qq5 33 rfl rfl) qq7 _ (Tropic.spot_intro qq11 qq39 23 qq7 33 rfl rfl) qq8 _ (Tropic.spot_intro qq11 qq39 10 qq8 33 rfl rfl) rfl)) _ qq343 :); (Tropic.Lin.finish qq11 qq39 true qq8 true (Tropic.Pack.spot
       (Nat.pow 33 10)) (Tropic.spot_intro qq11 qq39 10 qq8 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.spot (Nat.pow 33 23))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 33 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 23))))) qq344 0 (@Tropic.checked qq11 qq39 _ 33 rfl rfl) qq350 :) :);
       have qq353 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq11 qq39 10 qq8 33 rfl rfl) _ _ (Tropic.spot_intro qq11 qq39 23 qq7 33 rfl rfl) (Classical.byContradiction qq352) qq303 (Tropic.Mag.twoMark qq11 qq209) :);
       have qq364 := (fun (qq361 : Tropic.Good qq11 true true (Slot.self s)) => have qq362 := (Tropic.Step.prod_sign qq11 qq6 (Slot.self s) qq7 rfl false true (Classical.byContradiction qq144) qq361 :); (Tropic.Step.prod_nz qq11 qq6
       (Slot.self s) qq7 rfl (Tropic.Step.cmp_link _ qq49 _ _ qq214 qq59) qq208 (Tropic.Step.sign_zero _ _ qq162 qq362) :) :); have qq366 := (fun (qq354 : ¬Tropic.Cmp qq11 qq49 (Slot.self s) (Slot.t s * (qq38 / Slot.a s))) =>
       have qq358 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro qq11 qq39 40 _ 33 rfl rfl) qq354 :); have qq359 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 40))) qq358 (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 33 39))) qq357 :); have qq360 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq11 qq39 _ _ _ (@Tropic.Lin.radd qq11 qq39 _ _ (@Tropic.spot_intro qq11 qq39 39 _ 33 rfl rfl) _ _
       (@Tropic.spot_intro qq11 qq39 40 _ 33 rfl rfl) _ _ qq146 (@Tropic.Op.subRow qq11 _ _))) _ qq359 :); (Tropic.Lin.finish qq11 qq39 true (Slot.self s) true (Tropic.Pack.spot (Nat.pow 33 37)) qq146 (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 39)) (Tropic.Pack.spot (Nat.pow 33 40))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 37)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 40))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 33 39))))) qq360 0 (@Tropic.checked qq11 qq39 _ 33 rfl rfl) qq364 :) :); have qq367 := (Tropic.Mag.weak _ _ _ _ _ _ qq146 _ _ (@Tropic.spot_intro qq11 qq39 40 _ 33 rfl rfl)
       (Classical.byContradiction qq366) qq208 (Tropic.Mag.twoMark qq11 qq209) :); have qq378 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq291 _ qq353) _ (Tropic.Mag.plus _ _ _ _ qq367 _ qq377) :);
       have qq379 := (Tropic.Mag.plus _ _ _ _ qq225 _ (Tropic.Mag.plus _ _ _ _ qq255 _ qq378) :); have qq380 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq11 qq39 0 qq14 33 rfl rfl) _ _
       (Tropic.spot_intro qq11 qq39 10 qq8 33 rfl rfl) qq207 qq17 _ qq379 (@Tropic.checked qq11 qq39 _ 33 rfl rfl) :); have qq385 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq380 qq382) qq384 :);
       have qq390 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq385 qq387) qq389 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq390 qq392) :) :); have qq395 := (Tropic.Step.prod_right qq11 qq6 (Slot.self s) qq7 rfl
       (Classical.byContradiction qq394) :); have qq397 := (fun (qq87 : Tropic.Cmp qq11 qq49 qq8 qq7) => Tropic.Step.cmp_link _ _ _ _ qq87 (Tropic.Step.cmp_z _ _ _ _ qq207) qq395 :); have qq398 := (Tropic.Lin.ofSmall _ _ true _ true _ _
       (Tropic.spot_intro qq11 qq39 23 qq7 33 rfl rfl) qq397 :); have qq404 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro qq11 qq39 23 qq7 33 rfl rfl) qq397 :); have qq405 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
       (Nat.pow 33 9)) qq403 (Tropic.Pack.spot (Nat.pow 33 23)) qq404 :); have qq406 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq11 qq39 _ qq8 _ (@Tropic.Lin.rzNeg qq11 qq39 _ (@Tropic.Lin.radd qq11 qq39 qq5 _
       (Tropic.spot_intro qq11 qq39 9 qq5 33 rfl rfl) qq7 _ (Tropic.spot_intro qq11 qq39 23 qq7 33 rfl rfl) qq8 _ (Tropic.spot_intro qq11 qq39 10 qq8 33 rfl rfl) rfl))) _ qq405 :); have qq408 := (fun
       (qq402 : ¬Tropic.Good qq11 true false qq8) => Tropic.Lin.finish qq11 qq39 true qq8 false (Tropic.Pack.spot (Nat.pow 33 10)) (Tropic.spot_intro qq11 qq39 10 qq8 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.spot (Nat.pow 33 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.spot
       (Nat.pow 33 23)))) qq406 0 (@Tropic.checked qq11 qq39 _ 33 rfl rfl) qq402 :); have qq410 := (fun (qq401 : Tropic.Good qq11 true true qq8) => have qq409 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction qq408) qq401 :);
       (Tropic.Step.cmp_z _ _ _ _ qq207 qq409 :) :); have qq412 := (fun (qq85 : ¬Tropic.Cmp qq11 qq49 qq8 qq5) => have qq86 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq11 qq39 9 qq5 33 rfl rfl) qq85 :);
       have qq399 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))) qq86 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 23))) qq398 :); have qq400 := (Tropic.Lin.plus _ _ _ _ _
       (@Tropic.Lin.ofZero qq11 qq39 _ qq8 _ (@Tropic.Lin.radd qq11 qq39 qq5 _ (Tropic.spot_intro qq11 qq39 9 qq5 33 rfl rfl) qq7 _ (@Tropic.spot_intro qq11 qq39 23 qq7 33 rfl rfl) qq8 _
       (Tropic.spot_intro qq11 qq39 10 qq8 33 rfl rfl) rfl)) _ qq399 :); (Tropic.Lin.finish qq11 qq39 true qq8 true (Tropic.Pack.spot (Nat.pow 33 10)) (Tropic.spot_intro qq11 qq39 10 qq8 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.spot (Nat.pow 33 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 33 23))))) qq400 0 (@Tropic.checked qq11 qq39 _ 33 rfl rfl) qq410 :) :); have qq413 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq412) (Tropic.Step.cmp_z _ _ _ _ qq207) :);
       have qq414 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq11 qq39 7 y 33 rfl rfl) _ _ qq84 _ _ (Tropic.spot_intro qq11 qq39 9 qq5 33 rfl rfl) rfl qq413 :); have qq415 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.ofUnit _ _ qq23 _ qq414) _ (@Tropic.Mag.plus qq11 qq39 qq23 _ (@Tropic.Mag.strong qq11 qq39 qq23 qq20 qq14 _ (Tropic.spot_intro qq11 qq39 0 qq14 33 rfl rfl) qq8 _
       (Tropic.spot_intro qq11 qq39 10 qq8 33 rfl rfl) qq207 qq17) _ (@Tropic.Mag.marked qq11 qq39 qq23 qq21 _ (@Tropic.spot_intro qq11 qq39 11 _ 33 rfl rfl) (@Tropic.Mag.rightMark qq11 qq23 _ qq21 qq24))) :);
       have qq416 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq61 _ qq83) _ qq415 :); have qq425 := (fun (qq422 : Tropic.Good qq11 false false (Slot.nu s)) => have qq423 := (Tropic.Step.prod_right qq11 y
       (Slot.nu s) qq5 rfl qq422 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq412) (Tropic.Step.cmp_z _ _ _ _ qq207) qq423 :) :); have qq428 := (fun (qq421 : Tropic.Good qq11 true true (Slot.nu s)) =>
       have qq426 := (Tropic.Step.prod_sign qq11 (Slot.t s) (Slot.nu s) qq35 rfl false true (Classical.byContradiction qq97) qq421 :); (Tropic.Step.prod_nz qq11 (Slot.t s) (Slot.nu s) qq35 rfl qq56 qq425
       (Tropic.Step.sign_zero _ _ qq152 qq426) :) :); have qq430 := (fun (qq417 : ¬Tropic.Cmp qq11 qq49 (Slot.nu s) (Slot.mu s / Slot.a s)) => have qq418 := (Tropic.Lin.ofSmall _ _ true _ true _ _ qq307 qq417 :);
       have qq419 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14))) qq418 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 44))) qq317 :); have qq420 := (Tropic.Lin.plus _ _ _ _ _
       (@Tropic.Lin.ofZero qq11 qq39 _ _ _ (@Tropic.Lin.radd qq11 qq39 _ _ qq314 _ _ qq307 _ _ qq84 (@Tropic.Op.subRow qq11 _ _))) _ qq419 :); (Tropic.Lin.finish qq11 qq39 true (Slot.nu s) true (Tropic.Pack.spot (Nat.pow 33 8)) qq84
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 44)) (Tropic.Pack.spot (Nat.pow 33 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 33 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 44))))) qq420 0 (@Tropic.checked qq11 qq39 _ 33 rfl rfl) qq428 :) :); have qq431 := (Tropic.Mag.weak _ _ _ _ _ _ qq84 _ _ qq307 (Classical.byContradiction qq430) qq425
       (Tropic.Mag.twoMark qq11 qq23) :); have qq432 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq11 qq39 10 qq8 33 rfl rfl) _ _ (Tropic.spot_intro qq11 qq39 9 qq5 33 rfl rfl) (Classical.byContradiction qq412)
       (Tropic.Step.cmp_z _ _ _ _ qq207) (Tropic.Mag.twoMark qq11 qq23) :); have qq433 := (Tropic.Mag.plus _ _ _ _ qq311 _ (Tropic.Mag.plus _ _ _ _ qq431 _ qq432) :); have qq434 := (Tropic.Mag.plus _ _ _ _ qq416 _
       (Tropic.Mag.plus _ _ _ _ qq310 _ qq433) :); have qq435 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq11 qq39 6 qq27 33 rfl rfl) _ _ (Tropic.spot_intro qq11 qq39 0 qq14 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) m) qq60 _ qq434
       (@Tropic.checked qq11 qq39 _ 33 rfl rfl) :); have qq436 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq53 qq435) qq335 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq436 qq338) :)
     exact Classical.byContradiction qq438)
  obtain ⟨j,p,xx,yy,wx,wy,b⟩ := n.fills G sharp r hs hx hy m h
  let c : Quote := q.ask j
  change z.Peer s c.s at p
  change x =ₐ[z.G.v] c.x at xx
  change y =ₐ[z.G.v] c.y at yy
  have cheap := b.cheap (n.1 j) wy
  rw [z.MM_width hs hx.1 wx.1 hy.1 wy.1 xx yy, z.MM_peer p wx.1 wy.1 cheap]
  have gap := sale j wx wy A b
  rw [unit,div_one] at gap
  have same : y*s.nu + z.K0*s.self =ₐ[z.G.v] z.limit c :=
    (yy.mul p.nu (by (set_option backward.isDefEq.respectTransparency false in
                      let qq2 := z.toSettings
                      have qq3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                      let qq4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq3 }
                      let qq5 := qq2.bar
                      let qq6 := Tropic.Step.one qq4
                      have qq7 := @Iff.mp _ (¬Tropic.Cmp qq4 (Scale.v qq2.u) qq5 qq6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps qq2)))
                      let qq8 := Scale.v qq2.r
                      have qq9 := Tropic.Step.cmp_link qq4 qq8 qq5 qq6 (@And.right _ _ (@Settings.on_r qq2)) (Tropic.Step.cmp_z _ _ _ _ qq7)
                      have qq10 := Tropic.Mag.rootMark qq4 (Tropic.Mag.join qq4 (Tropic.Mag.join qq4 (Tropic.Mag.join qq4 (Scale.v (Params.d z.toParams)) qq8) (Scale.v qq2.h)) (Scale.v qq2.G))
                      have qq11 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq10)
                      have qq12 := Tropic.spot_intro qq4 ({ base := 7, env := Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => qq6) (Tropic.fork qq4 1 (fun h => qq5) fun h => Scale.v qq2.h)) (Tropic.fork qq4 4 (Tropic.fork qq4 3 (fun h =>
                        Tropic.Step.cost qq4 (Scale.v qq2.h)) fun h => Scale.v qq2.G) (Tropic.fork qq4 5 (fun h => Tropic.Step.cost qq4 (Scale.v qq2.G)) fun h => y)) }) 1 qq5 7 rfl rfl
                      have qq13 := Tropic.spot_intro qq4 ({ base := 7, env := Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => qq6) (Tropic.fork qq4 1 (fun h => qq5) fun h => Scale.v qq2.h)) (Tropic.fork qq4 4 (Tropic.fork qq4 3 (fun h =>
                        Tropic.Step.cost qq4 (Scale.v qq2.h)) fun h => Scale.v qq2.G) (Tropic.fork qq4 5 (fun h => Tropic.Step.cost qq4 (Scale.v qq2.G)) fun h => y)) }) 0 qq6 7 rfl rfl
                      have qq14 := Tropic.Mag.weak _ _ _ _ _ _ qq12 _ _ qq13 (And.right (Settings.on_r qq2)) (Tropic.Step.cmp_z _ _ _ _ qq7) (Tropic.Mag.rightMark _ _ _ _ qq11)
                      have qq15 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d _))) qq9 _ qq14
                        (@Tropic.checked qq4 _ _ 7 rfl rfl)
                      have qq16 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps qq2)))
                      have qq17 := @Iff.mp _ (¬Tropic.Cmp qq4 qq8 (Scale.v qq2.h) qq6) (@Iff.refl _) (And.left (And.right qq16))
                      have qq18 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq4 _ _ _ (@Tropic.Mag.ofOne qq4 _ _ qq13)) _ (@Tropic.Mag.plus qq4 _ _ _ (@Tropic.Mag.marked qq4 _ _ _ _ (@Tropic.spot_intro qq4 _ 3 _ 7 rfl rfl)
                        (@Tropic.Mag.rightMark qq4 _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq10))) _ (@Tropic.Mag.weak qq4 _ _ _ _ _ (@Tropic.spot_intro qq4 _ 2 _ 7 rfl rfl) _ _ (@Tropic.spot_intro qq4 _ 3 _ 7 rfl rfl)
                        (@Tropic.Step.cost_lb qq4 _) (@Tropic.Step.cmp_z qq4 qq8 _ qq6 qq17) (@Tropic.Mag.twoMark qq4 _)))
                      have qq19 := Tropic.Mag.forceOut _ _ _ _ _ _ qq13 _ _ (@Tropic.spot_intro qq4 _ 2 _ 7 rfl rfl) qq17 qq9 _ qq18 (@Tropic.checked qq4 _ _ 7 rfl rfl)
                      have qq20 := Tropic.spot_intro qq4 ({ base := 7, env := Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => qq6) (Tropic.fork qq4 1 (fun h => qq5) fun h => Scale.v qq2.h)) (Tropic.fork qq4 4 (Tropic.fork qq4 3 (fun h =>
                        Tropic.Step.cost qq4 (Scale.v qq2.h)) fun h => Scale.v qq2.G) (Tropic.fork qq4 5 (fun h => Tropic.Step.cost qq4 (Scale.v qq2.G)) fun h => y)) }) 4 (Scale.v qq2.G) 7 rfl rfl
                      have qq21 := Tropic.spot_intro qq4 ({ base := 7, env := Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => qq6) (Tropic.fork qq4 1 (fun h => qq5) fun h => Scale.v qq2.h)) (Tropic.fork qq4 4 (Tropic.fork qq4 3 (fun h =>
                        Tropic.Step.cost qq4 (Scale.v qq2.h)) fun h => Scale.v qq2.G) (Tropic.fork qq4 5 (fun h => Tropic.Step.cost qq4 (Scale.v qq2.G)) fun h => y)) }) 5 (Tropic.Step.cost qq4 (Scale.v qq2.G)) 7 rfl rfl
                      have qq22 := @Iff.mp _ (¬Tropic.Cmp qq4 (Scale.v qq2.h) (Scale.v qq2.G) qq6) (@Iff.refl _) (@And.right _ _ (And.right qq16))
                      have qq23 := Tropic.Mag.twoMark qq4 (Tropic.Mag.join qq4 (Tropic.Mag.join qq4 (Tropic.Mag.join qq4 (Scale.v (Params.d z.toParams)) qq8) (Scale.v qq2.h)) (Scale.v qq2.G))
                      have qq24 := Tropic.Mag.weak _ _ _ (Tropic.Step.two qq4) _ _ qq20 _ _ qq21 (Tropic.Step.cost_lb qq4 (Scale.v qq2.G)) (Tropic.Step.cmp_z _ _ _ _ qq22) qq23
                      have qq25 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked qq4 _ _ _ _ (@Tropic.spot_intro qq4 _ 5 _ 7 rfl rfl) (@Tropic.Mag.rightMark qq4 _ _ _ qq10)) _ qq24
                      have qq26 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq4 _ _ _ (@Tropic.Mag.ofOne qq4 _ _ qq13)) _ qq25
                      have qq27 := Tropic.Mag.forceOut _ _ _ _ _ _ qq13 _ _ (@Tropic.spot_intro qq4 _ 4 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (And.right qq16))) qq9 _ qq26 (@Tropic.checked qq4 _ _ 7 rfl rfl)
                      have qq28 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq15 qq19) qq27
                      have qq31 := fun (qq1 : ¬Grow (Scale.v qq2.G) y 1) => have qq29 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq13 _ _ (@Tropic.spot_intro qq4 _ 6 y 7 rfl rfl) qq1 qq9 _ (@Tropic.Mag.weak qq4 _ _ _ y _
                        (@Tropic.spot_intro qq4 _ 6 y 7 rfl rfl) qq6 _ qq13 (@And.right _ _ (@And.left _ _ hy)) (@Tropic.Step.cmp_z qq4 _ y qq6 qq1) (@Tropic.Mag.leftMark qq4 _ _ qq8 qq11)) (@Tropic.checked qq4 _ _ 7 rfl rfl) :);
                        (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq28 qq29) :)
                      exact Classical.byContradiction qq31)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                  let qq2 := z.toParams
                                                                  let qq3 := qq2.toSettings
                                                                  let qq4 := Scale.v qq3.G
                                                                  have qq5 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps qq3)))
                                                                  have qq6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                  let qq7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq6 }
                                                                  let qq8 := Scale.v (Params.d qq2)
                                                                  let qq9 := Tropic.Step.one qq7
                                                                  have qq10 := @Iff.mp _ (¬Tropic.Cmp qq7 qq8 qq3.bar qq9) (@Iff.refl _) (@And.right _ _ (@Params.gaps_d qq2))
                                                                  let qq11 := Scale.v qq3.r
                                                                  have qq12 := Tropic.Step.cmp_link qq7 qq11 qq3.bar qq9 (And.left qq5) (Tropic.Step.cmp_z _ _ _ _ qq10)
                                                                  let qq14 := Tropic.Step.zero qq7
                                                                  have qq16 := fun (qq13 : Tropic.Good qq7 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good qq7 true true (Slot.t s)) (Tropic.Op.ltNot qq7 qq14 (Slot.t s))
                                                                    (Slot.t_pos s) (Tropic.Step.of_zero qq7 (Slot.t s) true qq13)
                                                                  let qq18 := HB.ell (Slot.I s)
                                                                  have qq20 := fun (qq17 : Tropic.Good qq7 false false qq18) => @Iff.mp (0 < qq18) (¬Tropic.Good qq7 true true qq18) (Tropic.Op.ltNot qq7 qq14 qq18) (HB.ell_pos (Slot.I s))
                                                                    (Tropic.Step.of_zero qq7 qq18 true qq17)
                                                                  let qq21 := Slot.t s * Slot.ell s
                                                                  have qq22 := Tropic.Step.prod_nz qq7 (Slot.t s) qq18 qq21 rfl qq16 qq20
                                                                  let qq23 := (Slot.a s)⁻¹
                                                                  let qq24 := Slot.mu s / Slot.a s
                                                                  let qq25 := Params.slotCap qq2
                                                                  let qq26 := Tropic.Op.sub qq7 (Slot.nu s) qq24
                                                                  let qq27 := Params.floorWide qq2
                                                                  have qq28 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                  let qq29 := HB.b (Slot.I s)
                                                                  let qq30 := HB.a (Slot.I s)
                                                                  let qq31 : (Tropic.Basis qq7) := { base := 27, env := Tropic.fork qq7 16 (Tropic.fork qq7 7 (Tropic.fork qq7 3 (Tropic.fork qq7 1 (Tropic.fork qq7 0 (fun h => qq9) fun h =>
                                                                                                       Slot.nu s) (Tropic.fork qq7 2 (fun h => Slot.t s) fun h => qq18)) (Tropic.fork qq7 5 (Tropic.fork qq7 4 (fun h => qq21) fun h => qq23)
                                                                                                       (Tropic.fork qq7 6 (fun h => qq24) fun h => Tropic.Step.cost qq7 qq25))) (Tropic.fork qq7 11 (Tropic.fork qq7 9 (Tropic.fork qq7 8
                                                                                                       (fun h => qq25) fun h => Scale.v (Scale.of 2 Scale.instBot._proof_1)) (Tropic.fork qq7 10 (fun h => qq26) fun h => qq27))
                                                                                                       (Tropic.fork qq7 13 (Tropic.fork qq7 12 (fun h => Tropic.Step.cost qq7 qq27) fun h => qq8) (Tropic.fork qq7 14 (fun h =>
                                                                                                       Tropic.Step.cost qq7 qq8) (Tropic.fork qq7 15 (fun h => qq3.bar) fun h => Scale.v qq3.h))))) (Tropic.fork qq7 25 (Tropic.fork qq7 20
                                                                    (Tropic.fork qq7 18 (Tropic.fork qq7 17 (fun h => Tropic.Step.cost qq7 (Scale.v qq3.h)) fun h => qq4) (Tropic.fork qq7 19 (fun h => Tropic.Step.cost qq7 qq4) fun h => 2))
                                                                    (Tropic.fork qq7 22 (Tropic.fork qq7 21 (fun h => Tropic.Op.sub qq7 qq9 qq18) fun h => Tropic.Op.sub qq7 (Scale.v ⊥) 2) (Tropic.fork qq7 23 (fun h => Scale.v ⊥)
                                                                    (Tropic.fork qq7 24 (fun h => Tropic.Op.sub qq7 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))) fun h => Tropic.Op.sub qq7 qq23 qq25)))) (Tropic.fork qq7 29
                                                                    (Tropic.fork qq7 27 (Tropic.fork qq7 26 (fun h => Tropic.Op.sub qq7 (Slot.t s) qq25) fun h => Tropic.Step.cost qq7 qq11) (Tropic.fork qq7 28 (fun h => qq11) fun h =>
                                                                    Tropic.Op.sub qq7 2 qq11)) (Tropic.fork qq7 31 (Tropic.fork qq7 30 (fun h => Tropic.Op.sub qq7 (Slot.mu s / Slot.b s) (Slot.nu s)) fun h => Slot.mu s / Slot.b s)
                                                                    (Tropic.fork qq7 32 (fun h => Tropic.Op.sub qq7 qq29 qq30) (Tropic.fork qq7 33 (fun h => qq30) fun h => qq29))))) }
                                                                  have qq32 := Tropic.spot_intro qq7 qq31 2 (Slot.t s) 27 rfl rfl
                                                                  have qq33 := Tropic.Mag.ofMul _ _ _ _ qq32 _ _ (Tropic.spot_intro qq7 qq31 3 qq18 27 rfl rfl) _ _ (Tropic.spot_intro qq7 qq31 4 qq21 27 rfl rfl) (@Eq.refl (NSA.Obj.El
                                                                    (fixed ℝ)) qq21) qq22
                                                                  let qq34 := Tropic.Mag.join qq7 (Tropic.Mag.join qq7 (Tropic.Mag.join qq7 (Tropic.Mag.join qq7 (Tropic.Mag.join qq7 qq4 qq25) qq27) qq8) qq11) (Scale.v qq3.h)
                                                                  have qq37 := fun (qq35 : Tropic.Good qq7 false false qq23) => @Iff.mp (0 < qq30) (¬Tropic.Good qq7 true true qq30) (Tropic.Op.ltNot qq7 qq14 qq30) (HB.a_pos (Slot.I s))
                                                                    (@Iff.mp _ _ (@Tropic.Step.inv_good qq7 qq30 qq23 rfl _ _) (@Tropic.Step.of_zero qq7 qq23 _ qq35))
                                                                  have qq38 := Tropic.Step.prod_nz qq7 qq21 qq23 qq24 (Tropic.Op.divRow qq7 qq21 qq30) qq22 qq37
                                                                  have qq39 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq7 qq31 4 qq21 27 rfl rfl) _ _ (Tropic.spot_intro qq7 qq31 5 qq23 27 rfl rfl) _ _
                                                                    (Tropic.spot_intro qq7 qq31 6 qq24 27 rfl rfl) (Tropic.Op.divRow qq7 qq21 qq30) qq38
                                                                  have qq40 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq34 _ qq33) _ (Tropic.Mag.ofUnit _ _ qq34 _ qq39)
                                                                  have qq41 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark qq7 qq34 _ qq11 (@Tropic.Mag.leftMark qq7 qq34 _ _ (@Tropic.Mag.rootMark qq7 qq34)))
                                                                  have qq42 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq41)
                                                                  have qq43 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq7 qq31 7 _ 27 rfl rfl) qq42
                                                                  let qq44 := Scale.v qq3.u
                                                                  have qq45 := @Iff.mp _ (¬Tropic.Cmp qq7 qq44 qq25 qq9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap qq2)))
                                                                  let qq46 := Tropic.Step.two qq7
                                                                  have qq47 := Tropic.Mag.weak _ _ _ qq46 _ _ (Tropic.spot_intro qq7 qq31 8 qq25 27 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq31 7 _ 27 rfl rfl) (Tropic.Step.cost_lb qq7 qq25)
                                                                    (Tropic.Step.cmp_z _ _ _ _ qq45) (Tropic.Mag.twoMark qq7 qq34)
                                                                  have qq48 := Tropic.spot_intro qq7 qq31 9 (Scale.v (Scale.of 2 Scale.instBot._proof_1)) 27 rfl rfl
                                                                  have qq50 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro qq7 qq31 20 2 27 rfl rfl) _ _ (Tropic.spot_intro qq7 qq31 0 qq9 27 rfl rfl) _ _ (Tropic.Op.castRow qq7 2)
                                                                  have qq51 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg qq7 qq31 _ (@Tropic.Lin.radd qq7 qq31 _ _ (@Tropic.spot_intro qq7 qq31 21 _ 27 rfl rfl) qq18 _
                                                                    (Tropic.spot_intro qq7 qq31 3 qq18 27 rfl rfl) qq9 _ (Tropic.spot_intro qq7 qq31 0 qq9 27 rfl rfl) (@Tropic.Op.subRow qq7 qq9 qq18))) 2
                                                                  have qq52 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq7 qq31 _ (@Tropic.Lin.radd qq7 qq31 _ _ (@Tropic.spot_intro qq7 qq31 22 _ 27 rfl rfl) _ _
                                                                    (Tropic.spot_intro qq7 qq31 20 2 27 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq31 23 _ 27 rfl rfl) (@Tropic.Op.subRow qq7 _ _))) _ (@Tropic.Lin.radd qq7 qq31 _ _
                                                                    (@Tropic.spot_intro qq7 qq31 24 _ 27 rfl rfl) _ _ qq48 _ _ (@Tropic.spot_intro qq7 qq31 23 _ 27 rfl rfl) (@Tropic.Op.subRow qq7 _ _))
                                                                  have qq53 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq50 _ qq51) _ qq52
                                                                  have qq56 := fun (qq54 : ¬Tropic.Good qq7 true false (Tropic.Op.sub qq7 qq9 qq18)) => @Iff.mp (qq18 < 1) _ (Tropic.Op.ltNot qq7 qq18 qq9) (Slot.ell_lt s) (@Iff.mpr _ _
                                                                    (@Tropic.Op.leSub qq7 qq9 qq18) (@Tropic.Step.sign_cover qq7 _ qq54))
                                                                  have qq57 := Tropic.Lin.ofGood _ _ _ qq18 _ _ _ (@Tropic.spot_intro qq7 qq31 21 _ 27 rfl rfl) (Classical.byContradiction qq56)
                                                                  have qq58 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 21)) qq57 2
                                                                  have qq59 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq18 _ qq53) _ qq58
                                                                  have qq60 := Tropic.spot_intro qq7 qq31 22 (Tropic.Op.sub qq7 (Scale.v ⊥) 2) 27 rfl rfl
                                                                  have qq61 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub qq7 _ _) Scale.v_bot)
                                                                  have qq62 := Tropic.spot_intro qq7 qq31 24 (Tropic.Op.sub qq7 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))) 27 rfl rfl
                                                                  have qq63 := Tropic.Op.eqSub qq7 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))
                                                                  have qq64 := @Iff.mp _ (Tropic.Good qq7 false false (Tropic.Op.sub qq7 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1)))) qq63 rfl
                                                                  have qq65 := Tropic.Lin.ofGood _ _ _ qq18 _ _ _ qq62 (Tropic.Step.of_zero _ _ true qq64)
                                                                  have qq69 := fun (qq49 : ¬Tropic.Promo qq7 true qq18 (Scale.v (Scale.of 2 Scale.instBot._proof_1))) => have qq66 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                    (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq48 qq49) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 24))) qq65 :);
                                                                    have qq67 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 22)) (Tropic.Lin.ofGood _ _ _ qq18 _ _ _ qq60 qq61) _ qq66 :);
                                                                    (Tropic.Lin.finish qq7 qq31 true qq18 true (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.spot_intro qq7 qq31 3 qq18 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 20)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                       (Nat.pow 27 0)) 2))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 21)) (Tropic.Pack.spot (Nat.pow 27 3)))
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 22))
                                                                       (Tropic.Pack.spot (Nat.pow 27 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 23))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 24))
                                                                       (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 23)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 21)) 2)) (Tropic.Pack.plus
                                                                       (Tropic.Pack.spot (Nat.pow 27 22)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 24))))))
                                                                       (Tropic.Lin.plus _ _ _ _ _ qq59 _ qq67) 1 (@Tropic.checked qq7 qq31 _ 27 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot qq7 qq14 qq18) (HB.ell_pos (Slot.I s))) :)
                                                                  have qq70 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq69)
                                                                  have qq71 := Tropic.Mag.weak _ _ _ qq46 _ _ qq48 _ _ (Tropic.spot_intro qq7 qq31 0 qq9 27 rfl rfl) (@And.left _ _ (@Scale.v_of _ Scale.instBot._proof_1))
                                                                    (Tropic.Step.cmp_link _ qq46 _ _ qq70 qq20) (Tropic.Mag.twoMark qq7 qq34)
                                                                  have qq72 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ qq47 2) _ qq71
                                                                  have qq73 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ qq43 2) _ qq72
                                                                  have qq74 := Tropic.Mag.weak _ _ _ qq46 _ _ (Tropic.spot_intro qq7 qq31 3 qq18 27 rfl rfl) _ _ qq48 qq70 qq20 (Tropic.Mag.twoMark qq7 qq34)
                                                                  have qq75 := Tropic.spot_intro qq7 qq31 1 (Slot.nu s) 27 rfl rfl
                                                                  have qq77 := Tropic.Lin.ofZero _ _ false (Slot.nu s) _ (@Tropic.Lin.rzNeg qq7 qq31 _ (@Tropic.Lin.radd qq7 qq31 qq26 _ (Tropic.spot_intro qq7 qq31 10 qq26 27 rfl rfl) qq24 _
                                                                    (Tropic.spot_intro qq7 qq31 6 qq24 27 rfl rfl) _ _ qq75 (@Tropic.Op.subRow qq7 _ qq24)))
                                                                  have qq79 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq7 qq31 qq34 _ (@Tropic.Mag.ofUnit qq7 qq31 qq34 _ (@Tropic.Mag.ofOne qq7 qq31 _
                                                                    (Tropic.spot_intro qq7 qq31 0 qq9 27 rfl rfl))) _ (Tropic.Mag.ofUnit _ _ qq34 _ qq33)) _ (@Tropic.Mag.plus qq7 qq31 qq34 _ (Tropic.Mag.ofUnit _ _ qq34 _ qq39) _
                                                                    (@Tropic.Mag.plus qq7 qq31 qq34 _ (Tropic.Mag.times _ _ _ _ qq43 2) _ (Tropic.Mag.times _ _ _ _ qq47 2)))
                                                                  have qq80 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq7 qq31 27 _ 27 rfl rfl) (@Tropic.Mag.rightMark qq7 qq34 _ qq11 (@Tropic.Mag.leftMark qq7 qq34 _ _
                                                                    (@Tropic.Mag.rootMark qq7 qq34)))
                                                                  have qq82 := Tropic.Lin.rzPlus _ _ _ qq50 _ (@Tropic.Lin.rzPlus qq7 qq31 _ qq51 _ (@Tropic.Lin.radd qq7 qq31 _ _ (@Tropic.spot_intro qq7 qq31 29 _ 27 rfl rfl) qq11 _
                                                                    (Tropic.spot_intro qq7 qq31 28 qq11 27 rfl rfl) _ _ (Tropic.spot_intro qq7 qq31 20 2 27 rfl rfl) (@Tropic.Op.subRow qq7 _ qq11)))
                                                                  have qq85 := Tropic.spot_intro qq7 qq31 29 (Tropic.Op.sub qq7 2 qq11) 27 rfl rfl
                                                                  have qq86 := @Iff.mp _ (Tropic.Good qq7 true true (Tropic.Op.sub qq7 2 qq11)) (Tropic.Op.leSub qq7 2 qq11) (@Scale.two_le _)
                                                                  have qq87 := Tropic.Lin.plus _ _ _ _ _ qq58 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 29))) (Tropic.Lin.ofGood _ _ _ qq18 _ _ _ qq85 qq86)
                                                                  have qq89 := fun (qq81 : ¬Tropic.Promo qq7 true qq18 qq11) => have qq83 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq7 qq31 28 qq11 27 rfl rfl) qq81 :);
                                                                    have qq84 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq18 _ qq82) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 28))) qq83 :);
                                                                    (Tropic.Lin.finish qq7 qq31 true qq18 true (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.spot_intro qq7 qq31 3 qq18 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 20)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 0)) 2)))
                                                                       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 21)) (Tropic.Pack.spot (Nat.pow 27 3)))
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 29)) (Tropic.Pack.spot (Nat.pow 27 28)))
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 20)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 28)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                       (Nat.pow 27 21)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 29))))) (Tropic.Lin.plus _ _ _ _ _ qq84 _ qq87) 1 (@Tropic.checked qq7 qq31 _ 27 rfl rfl)
                                                                       (@Iff.mp _ _ (Tropic.Op.ltNot qq7 qq14 qq18) (HB.ell_pos (Slot.I s))) :)
                                                                  have qq90 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq89)
                                                                  have qq91 := Tropic.Mag.weak _ _ _ qq46 _ _ (Tropic.spot_intro qq7 qq31 28 qq11 27 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq31 27 _ 27 rfl rfl) (Tropic.Step.cost_lb qq7 qq11)
                                                                    (Tropic.Step.cmp_link _ qq46 _ _ qq90 qq20) (Tropic.Mag.twoMark qq7 qq34)
                                                                  have qq92 := Tropic.Mag.weak _ _ _ qq46 _ _ (Tropic.spot_intro qq7 qq31 3 qq18 27 rfl rfl) _ _ (Tropic.spot_intro qq7 qq31 28 qq11 27 rfl rfl) qq90 qq20
                                                                    (Tropic.Mag.twoMark qq7 qq34)
                                                                  have qq93 := Tropic.Mag.plus _ _ _ _ qq80 _ (Tropic.Mag.plus _ _ _ _ qq91 _ qq92)
                                                                  have qq97 := Tropic.spot_intro qq7 qq31 25 (Tropic.Op.sub qq7 qq23 qq25) 27 rfl rfl
                                                                  have qq98 := @Iff.mp _ (Tropic.Good qq7 true true (Tropic.Op.sub qq7 qq23 qq25)) (Tropic.Op.leSub qq7 qq23 qq25) (@And.left _ _ (@And.right _ _ hs))
                                                                  have qq103 := fun (qq101 : Tropic.Good qq7 true true qq23) => @Iff.mp (0 < qq30) (¬Tropic.Good qq7 true true qq30) (Tropic.Op.ltNot qq7 qq14 qq30) (HB.a_pos (Slot.I s))
                                                                    (@Iff.mp _ _ (@Tropic.Step.inv_good qq7 qq30 qq23 rfl _ _) qq101)
                                                                  have qq105 := fun (qq95 : ¬Tropic.Promo qq7 true qq23 qq25) => have qq96 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq7 qq31 8 qq25 27 rfl rfl) qq95 :);
                                                                    have qq99 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))) qq96 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 25)))
                                                                    (Tropic.Lin.ofGood _ _ _ qq23 _ _ _ qq97 qq98) :); have qq100 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq7 qq31 _ qq23 _ (@Tropic.Lin.radd qq7 qq31 _ _
                                                                    (@Tropic.spot_intro qq7 qq31 25 _ 27 rfl rfl) qq25 _ (Tropic.spot_intro qq7 qq31 8 qq25 27 rfl rfl) qq23 _ (Tropic.spot_intro qq7 qq31 5 qq23 27 rfl rfl)
                                                                    (@Tropic.Op.subRow qq7 qq23 qq25))) _ qq99 :); (Tropic.Lin.finish qq7 qq31 true qq23 true (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.spot_intro qq7 qq31 5 qq23 27 rfl rfl)
                                                                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 25)) (Tropic.Pack.spot
                                                                                                                      (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                                      (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 25))))) qq100 0
                                                                                                                      (@Tropic.checked qq7 qq31 _ 27 rfl rfl) qq103 :)
                                                                  have qq106 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq105)
                                                                  have qq107 := Tropic.Mag.weak _ _ _ qq46 _ _ (Tropic.spot_intro qq7 qq31 5 qq23 27 rfl rfl) _ _ (Tropic.spot_intro qq7 qq31 8 qq25 27 rfl rfl) qq106 qq37
                                                                    (Tropic.Mag.twoMark qq7 qq34)
                                                                  have qq110 := Tropic.spot_intro qq7 qq31 26 (Tropic.Op.sub qq7 (Slot.t s) qq25) 27 rfl rfl
                                                                  have qq111 := @Iff.mp _ (Tropic.Good qq7 true true (Tropic.Op.sub qq7 (Slot.t s) qq25)) (Tropic.Op.leSub qq7 (Slot.t s) qq25) (@And.right _ _ (@And.right _ _ hs))
                                                                  have qq112 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ qq110 qq111
                                                                  have qq116 := fun (qq108 : ¬Tropic.Cmp qq7 qq46 (Slot.t s) qq25) => have qq109 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                    (Tropic.spot_intro qq7 qq31 8 qq25 27 rfl rfl) qq108 :); have qq113 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))) qq109 (Tropic.Pack.swap
                                                                    (Tropic.Pack.spot (Nat.pow 27 26))) qq112 :); have qq114 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq7 qq31 _ _ _ (@Tropic.Lin.radd qq7 qq31 _ _
                                                                    (@Tropic.spot_intro qq7 qq31 26 _ 27 rfl rfl) qq25 _ (Tropic.spot_intro qq7 qq31 8 qq25 27 rfl rfl) _ _ qq32 (@Tropic.Op.subRow qq7 _ qq25))) _ qq113 :);
                                                                    (Tropic.Lin.finish qq7 qq31 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 27 2)) qq32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                       (Nat.pow 27 26)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 26))))) qq114 0 (@Tropic.checked qq7 qq31 _ 27 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot qq7 qq14
                                                                    (Slot.t s)) (Slot.t_pos s)) :)
                                                                  have qq117 := Tropic.Mag.weak _ _ _ _ _ _ qq32 _ _ (Tropic.spot_intro qq7 qq31 8 qq25 27 rfl rfl) (Classical.byContradiction qq116) qq16 (Tropic.Mag.twoMark qq7 qq34)
                                                                  have qq121 := @Iff.mp _ (¬Tropic.Cmp qq7 qq25 qq27 qq9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap qq2)))
                                                                  have qq122 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq7 qq31 0 qq9 27 rfl rfl)
                                                                  have qq123 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq7 qq31 12 _ 27 rfl rfl) (@Tropic.Mag.rightMark qq7 qq34 _ qq27 qq41)
                                                                  have qq124 := @Iff.mp _ (¬Tropic.Cmp qq7 qq44 qq27 qq9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide qq2)))
                                                                  have qq125 := Tropic.Mag.weak _ _ _ qq46 _ _ (Tropic.spot_intro qq7 qq31 11 qq27 27 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq31 12 _ 27 rfl rfl) (Tropic.Step.cost_lb qq7 qq27)
                                                                    (Tropic.Step.cmp_z _ _ _ _ qq124) (Tropic.Mag.twoMark qq7 qq34)
                                                                  have qq126 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq34 _ qq122) _ (Tropic.Mag.plus _ _ _ _ qq123 _ qq125)
                                                                  have qq127 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq31 0 qq9 27 rfl rfl) _ _ (Tropic.spot_intro qq7 qq31 11 qq27 27 rfl rfl) qq121 qq12 _ qq126
                                                                    (@Tropic.checked qq7 qq31 _ 27 rfl rfl)
                                                                  have qq128 := @Iff.mp _ (¬Tropic.Cmp qq7 qq27 qq8 qq9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide qq2)))
                                                                  have qq129 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark qq7 qq34 _ qq11 (@Tropic.Mag.leftMark qq7 qq34 _ _ (@Tropic.Mag.rootMark qq7 qq34)))
                                                                  have qq130 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq7 qq31 14 _ 27 rfl rfl) qq129
                                                                  have qq131 := @Iff.mp _ (¬Tropic.Cmp qq7 qq44 qq8 qq9) (@Iff.refl _) (@And.left _ _ (@Params.gaps_d qq2))
                                                                  have qq132 := Tropic.Mag.weak _ _ _ qq46 _ _ (Tropic.spot_intro qq7 qq31 13 qq8 27 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq31 14 _ 27 rfl rfl) (Tropic.Step.cost_lb qq7 qq8)
                                                                    (Tropic.Step.cmp_z _ _ _ _ qq131) (Tropic.Mag.twoMark qq7 qq34)
                                                                  have qq133 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq34 _ qq122) _ (Tropic.Mag.plus _ _ _ _ qq130 _ qq132)
                                                                  have qq134 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq31 0 qq9 27 rfl rfl) _ _ (Tropic.spot_intro qq7 qq31 13 qq8 27 rfl rfl) qq128 qq12 _ qq133
                                                                    (@Tropic.checked qq7 qq31 _ 27 rfl rfl)
                                                                  have qq136 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq7 qq31 15 _ 27 rfl rfl) _ _ (Tropic.spot_intro qq7 qq31 0 qq9 27 rfl rfl) (And.left qq5)
                                                                    (Tropic.Step.cmp_z _ _ _ _ qq10) (@Tropic.Mag.rightMark qq7 qq34 _ qq11 (@Tropic.Mag.leftMark qq7 qq34 _ _ (@Tropic.Mag.rootMark qq7 qq34)))
                                                                  have qq137 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq31 0 qq9 27 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq31 15 _ 27 rfl rfl) qq10 qq12 _ qq136
                                                                    (@Tropic.checked qq7 qq31 _ 27 rfl rfl)
                                                                  have qq138 := @Iff.mp _ (¬Tropic.Cmp qq7 qq11 (Scale.v qq3.h) qq9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ qq5))
                                                                  have qq139 := Tropic.Mag.weak _ _ _ qq46 _ _ (@Tropic.spot_intro qq7 qq31 16 _ 27 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq31 17 _ 27 rfl rfl) (@Tropic.Step.cost_lb qq7 _)
                                                                    (Tropic.Step.cmp_z _ _ _ _ qq138) (Tropic.Mag.twoMark qq7 qq34)
                                                                  have qq140 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked qq7 qq31 qq34 _ _ (@Tropic.spot_intro qq7 qq31 17 _ 27 rfl rfl) (@Tropic.Mag.rightMark qq7 qq34 _ _
                                                                    (@Tropic.Mag.rootMark qq7 qq34))) _ qq139
                                                                  have qq141 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq34 _ qq122) _ qq140
                                                                  have qq142 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq31 0 qq9 27 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq31 16 _ 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                    (@And.left _ _ (@And.right _ _ qq5))) qq12 _ qq141 (@Tropic.checked qq7 qq31 _ 27 rfl rfl)
                                                                  have qq144 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq41)
                                                                  have qq145 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq7 qq31 19 _ 27 rfl rfl) qq144
                                                                  have qq146 := @Iff.mp _ (¬Tropic.Cmp qq7 (Scale.v qq3.h) qq4 qq9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ qq5))
                                                                  have qq147 := Tropic.Mag.weak _ _ _ qq46 _ _ (Tropic.spot_intro qq7 qq31 18 qq4 27 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq31 19 _ 27 rfl rfl) (Tropic.Step.cost_lb qq7 qq4)
                                                                    (Tropic.Step.cmp_z _ _ _ _ qq146) (Tropic.Mag.twoMark qq7 qq34)
                                                                  have qq148 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq34 _ qq122) _ (Tropic.Mag.plus _ _ _ _ qq145 _ qq147)
                                                                  have qq149 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq31 0 qq9 27 rfl rfl) _ _ (Tropic.spot_intro qq7 qq31 18 qq4 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                    (@And.right _ _ (@And.right _ _ qq5))) qq12 _ qq148 (@Tropic.checked qq7 qq31 _ 27 rfl rfl)
                                                                  have qq159 := Tropic.Lin.ofZero _ _ true qq26 _ (@Tropic.Lin.rzPlus qq7 qq31 _ (@Tropic.Lin.radd qq7 qq31 _ _ (@Tropic.spot_intro qq7 qq31 30 _ 27 rfl rfl) _ _ qq75 _ _
                                                                    (@Tropic.spot_intro qq7 qq31 31 _ 27 rfl rfl) (@Tropic.Op.subRow qq7 _ _)) _ (@Tropic.Lin.radd qq7 qq31 qq26 _ (Tropic.spot_intro qq7 qq31 10 qq26 27 rfl rfl) qq24 _
                                                                    (Tropic.spot_intro qq7 qq31 6 qq24 27 rfl rfl) _ _ qq75 (@Tropic.Op.subRow qq7 _ qq24)))
                                                                  have qq160 := Tropic.spot_intro qq7 qq31 31 (Slot.mu s / Slot.b s) 27 rfl rfl
                                                                  have qq164 := fun (qq162 : ¬Tropic.Good qq7 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good qq7 true true (Slot.t s)) (Tropic.Op.ltNot qq7 qq14 (Slot.t s))
                                                                    (Slot.t_pos s) (Tropic.Step.sign_cover _ _ qq162)
                                                                  have qq167 := fun (qq165 : ¬Tropic.Good qq7 true false qq18) => @Iff.mp (0 < qq18) (¬Tropic.Good qq7 true true qq18) (Tropic.Op.ltNot qq7 qq14 qq18) (HB.ell_pos (Slot.I s))
                                                                    (Tropic.Step.sign_cover _ _ qq165)
                                                                  have qq168 := Tropic.Step.prod_sign qq7 (Slot.t s) qq18 qq21 rfl false false (Classical.byContradiction qq164) (Classical.byContradiction qq167)
                                                                  let qq169 := Tropic.Op.inv qq7 qq29
                                                                  have qq170 := Tropic.Step.inv_good qq7 qq29 qq169 rfl true false
                                                                  have qq172 := Tropic.Lin.ofZero _ _ true qq29 _ (@Tropic.Lin.rzNeg qq7 qq31 _ (@Tropic.Lin.radd qq7 qq31 _ _ (@Tropic.spot_intro qq7 qq31 32 _ 27 rfl rfl) qq30 _
                                                                    (@Tropic.spot_intro qq7 qq31 33 qq30 27 rfl rfl) qq29 _ (Tropic.spot_intro qq7 qq31 34 qq29 27 rfl rfl) (@Tropic.Op.subRow qq7 qq29 qq30)))
                                                                  have qq173 := Tropic.Step.inv_good qq7 qq30 qq23 rfl true false
                                                                  have qq176 := fun (qq174 : ¬Tropic.Good qq7 true false qq23) => @Iff.mp (0 < qq30) (¬Tropic.Good qq7 true true qq30) (Tropic.Op.ltNot qq7 qq14 qq30) (HB.a_pos (Slot.I s))
                                                                    (@Iff.mp _ _ (@Tropic.Step.inv_good qq7 qq30 qq23 rfl _ _) (@Tropic.Step.sign_cover qq7 qq23 qq174))
                                                                  have qq177 := Tropic.Lin.ofGood _ _ _ qq29 _ _ _ (Tropic.spot_intro qq7 qq31 33 qq30 27 rfl rfl) (Iff.mp qq173 (Classical.byContradiction qq176))
                                                                  have qq180 := fun (qq178 : ¬Tropic.Good qq7 true false (Tropic.Op.sub qq7 qq29 qq30)) => Iff.mp (Tropic.Op.ltNot qq7 qq30 qq29) (HB.lt (Slot.I s)) (@Iff.mpr _ _
                                                                    (@Tropic.Op.leSub qq7 qq29 qq30) (@Tropic.Step.sign_cover qq7 _ qq178))
                                                                  have qq181 := Tropic.Lin.ofGood _ _ _ qq29 _ _ _ (@Tropic.spot_intro qq7 qq31 32 _ 27 rfl rfl) (Classical.byContradiction qq180)
                                                                  have qq182 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 33)) qq177 (Tropic.Pack.spot (Nat.pow 27 32)) qq181
                                                                  have qq184 := fun (qq171 : ¬Tropic.Good qq7 true false qq29) => Tropic.Lin.finish qq7 qq31 true qq29 false (Tropic.Pack.spot (Nat.pow 27 34))
                                                                    (Tropic.spot_intro qq7 qq31 34 qq29 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 32)) (Tropic.Pack.spot
                                                                    (Nat.pow 27 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 34))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 33)) (Tropic.Pack.spot (Nat.pow 27 32))))
                                                                    (Tropic.Lin.plus _ _ _ _ _ qq172 _ qq182) 0 (@Tropic.checked qq7 qq31 _ 27 rfl rfl) qq171
                                                                  have qq185 := Tropic.Step.prod_sign qq7 qq21 qq169 (Slot.mu s / Slot.b s) (Tropic.Op.divRow qq7 qq21 qq29) false false qq168 (Iff.mpr qq170 (Classical.byContradiction qq184))
                                                                  have qq186 := fun (qq161 : Tropic.Promo qq7 false qq26 (Slot.mu s / Slot.b s)) => Tropic.Step.promo_sign _ _ _ _ qq161 qq185
                                                                  have qq187 := Tropic.Lin.plus _ _ _ _ _ qq159 (Tropic.Pack.spot (Nat.pow 27 31)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq160 qq186)
                                                                  have qq188 := Tropic.spot_intro qq7 qq31 30 (Tropic.Op.sub qq7 (Slot.mu s / Slot.b s) (Slot.nu s)) 27 rfl rfl
                                                                  have qq189 := Tropic.Op.leSub qq7 (Slot.mu s / Slot.b s) (Slot.nu s)
                                                                  have qq190 := @Iff.mp _ (Tropic.Good qq7 true true (Tropic.Op.sub qq7 (Slot.mu s / Slot.b s) (Slot.nu s))) qq189 (And.left (Slot.nu_bounds s))
                                                                  have qq204 := Tropic.checked qq7 qq31 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))))
                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.spot (Nat.pow 27 3)))
                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.spot (Nat.pow 27 5)))
                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) 2) (Tropic.Pack.plus
                                                                    (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))) 2) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                    (Nat.pow 27 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9))
                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))))
                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                    (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.swap
                                                                    (Tropic.Pack.spot (Nat.pow 27 10))))))))) 27 rfl rfl
                                                                  have qq209 := fun (qq1 : ¬Grow qq4 (Slot.nu s) 1) => have qq151 := (fun (qq78 : Tropic.Cmp qq7 qq46 (Slot.nu s) qq24) => have qq94 := (Tropic.Mag.weak _ _ _ _ _ _ qq75 _ _
                                                                    (Tropic.spot_intro qq7 qq31 6 qq24 27 rfl rfl) qq78 (Tropic.Step.cmp_z qq7 qq4 (Slot.nu s) qq9 qq1) (Tropic.Mag.twoMark qq7 qq34) :);
                                                                    have qq118 := (Tropic.Mag.plus _ _ _ _ qq94 _ (Tropic.Mag.plus _ _ _ _ qq107 _ qq117) :); have qq119 := (Tropic.Mag.plus _ _ _ _ qq79 _
                                                                    (Tropic.Mag.plus _ _ _ _ qq93 _ qq118) :); have qq120 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq31 0 qq9 27 rfl rfl) _ _ qq75 qq1 qq12 _ qq119
                                                                    (@Tropic.checked qq7 qq31 _ 27 rfl rfl) :); have qq135 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq120 qq127) qq134 :);
                                                                    have qq143 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq135 qq137) qq142 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq143 qq149) :) :);
                                                                    have qq152 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq7 qq31 6 qq24 27 rfl rfl) qq151 :); have qq156 := (fun (qq76 : ¬Tropic.Cmp qq7 qq46
                                                                    (Slot.nu s) qq26) => have qq153 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq7 qq31 10 qq26 27 rfl rfl) qq76 :); have qq154 := (Tropic.Lin.plus _ _ _ _
                                                                    (Tropic.Pack.spot (Nat.pow 27 6)) qq152 (Tropic.Pack.spot (Nat.pow 27 10)) qq153 :); (Tropic.Lin.finish qq7 qq31 false (Slot.nu s) false (Tropic.Pack.spot
                                                                    (Nat.pow 27 1)) qq75 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 6)))
                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.spot (Nat.pow 27 10))))
                                                                    (Tropic.Lin.plus _ _ _ _ _ qq77 _ qq154) 0 (@Tropic.checked qq7 qq31 _ 27 rfl rfl) (Tropic.Step.cmp_z qq7 qq4 (Slot.nu s) qq9 qq1) :) :);
                                                                    have qq157 := (Tropic.Mag.weak _ _ _ _ _ _ qq75 _ _ (Tropic.spot_intro qq7 qq31 10 qq26 27 rfl rfl) (Classical.byContradiction qq156) (Tropic.Step.cmp_z qq7 qq4
                                                                    (Slot.nu s) qq9 qq1) (Tropic.Mag.twoMark qq7 qq34) :); have qq196 := (fun (qq193 : Tropic.Good qq7 true false qq26) => have qq194 := (Tropic.Step.sign_zero _ _ qq193
                                                                    (@Iff.mp _ _ (@Tropic.Op.leSub qq7 _ qq24) (@And.right _ _ (Slot.nu_bounds s))) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq156)
                                                                    (Tropic.Step.cmp_z qq7 qq4 (Slot.nu s) qq9 qq1) qq194 :) :); have qq198 := (fun (qq158 : ¬Tropic.Cmp qq7 qq46 qq26 qq24) =>
                                                                    have qq191 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq7 qq31 6 qq24 27 rfl rfl) qq158 :); have qq192 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                    (Tropic.Pack.spot (Nat.pow 27 30))) (Tropic.Lin.ofGood _ _ _ qq26 _ _ _ qq188 qq190) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))) qq191 :);
                                                                    (Tropic.Lin.finish qq7 qq31 true qq26 false (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.spot_intro qq7 qq31 10 qq26 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 30)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                    (Nat.pow 27 31)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                    (Nat.pow 27 1))))) (Tropic.Pack.spot (Nat.pow 27 31))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 30))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                    (Nat.pow 27 6))))) (Tropic.Lin.plus _ _ _ _ _ qq187 _ qq192) 0 (@Tropic.checked qq7 qq31 _ 27 rfl rfl) qq196 :) :); have qq199 := (Tropic.Step.cmp_link _ _ _ _
                                                                    (Classical.byContradiction qq156) (Tropic.Step.cmp_z qq7 qq4 (Slot.nu s) qq9 qq1) :); have qq200 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                    (Tropic.spot_intro qq7 qq31 10 qq26 27 rfl rfl) _ _ (Tropic.spot_intro qq7 qq31 6 qq24 27 rfl rfl) (Classical.byContradiction qq198) qq199 (Tropic.Mag.twoMark qq7 qq34) :);
                                                                    have qq201 := (Tropic.Mag.plus _ _ _ _ qq107 _ (Tropic.Mag.plus _ _ _ _ qq117 _ qq200) :); have qq202 := (Tropic.Mag.plus _ _ _ _
                                                                    (Tropic.Mag.plus _ _ _ _ qq74 _ qq157) _ qq201 :); have qq203 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq40 _ qq73) _ qq202 :);
                                                                    have qq205 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq31 0 qq9 27 rfl rfl) _ _ qq75 qq1 qq12 _ qq203 qq204 :); have qq206 := (Tropic.Mag.joinOut _ _ _ _
                                                                    (Tropic.Mag.joinOut _ _ _ _ qq205 qq127) qq134 :); have qq207 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq206 qq137) qq142 :);
                                                                    (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq207 qq149) :)
                                                                  exact Classical.byContradiction qq209))).add (p.self.mul_left (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                                                     let qq2 := z.toSettings
                                                                                                                                     have qq3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                                                     let qq4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq3 }
                                                                                                                                     let qq5 := qq2.bar
                                                                                                                                     let qq6 := Tropic.Step.one qq4
                                                                                                                                     have qq7 := @Iff.mp _ (¬Tropic.Cmp qq4 (Scale.v qq2.u) qq5 qq6) (@Iff.refl _) (@And.left _ _
                                                                                                                                       (@And.right _ _ (@Settings.gaps qq2)))
                                                                                                                                     have qq8 := Tropic.Step.cmp_link qq4 (Scale.v qq2.r) qq5 qq6 (@And.right _ _ (@Settings.on_r qq2))
                                                                                                                                       (Tropic.Step.cmp_z _ _ _ _ qq7)
                                                                                                                                     have qq9 := Tropic.spot_intro qq4
                                                                                                                                       ({ base := 5, env := Tropic.fork qq4 0 (fun h => qq6) fun h => z.K0 }) 0 qq6 5 rfl rfl
                                                                                                                                     have qq10 := Tropic.spot_intro qq4
                                                                                                                                       ({ base := 5, env := Tropic.fork qq4 0 (fun h => qq6) fun h => z.K0 }) 1 z.K0 5 rfl rfl
                                                                                                                                     have qq13 := Tropic.checked qq4 ({ base := 5, env := Tropic.fork qq4 0 (fun h => qq6) fun h => z.K0 })
                                                                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                       (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                       (Nat.pow 5 1))))) 5 rfl rfl
                                                                                                                                     have qq15 := fun (qq1 : ¬Grow (Scale.v qq2.G) z.K0 1) => have qq11 := (Tropic.Step.cmp_z qq4
                                                                                                                                       (Scale.v qq2.G) z.K0 qq6 qq1 :); have qq12 := (Tropic.Mag.weak _ _ _
                                                                                                                                       (Tropic.Step.two qq4) _ _ qq10 _ _ qq9 (And.right (Ambient.bound_K0 z.toAmbient)) qq11
                                                                                                                                       (Tropic.Mag.twoMark qq4 (Scale.v qq2.G)) :);
                                                                                                                                       have qq14 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq9 _ _ qq10 qq1 qq8 _ qq12 qq13 :);
                                                                                                                                       (Tropic.Mag.finish _ _ qq14 :)
                                                                                                                                     exact Classical.byContradiction qq15)))
  change z.height (z.MM c.s c.x c.y A) ≤ _
  change (z.height (z.MM c.s c.x c.y A)).val ≤ₐ[Slack 600000000] z.limit c at gap
  (set_option backward.isDefEq.respectTransparency false in
   let qq2 := z.toParams
   let qq3 := qq2.toSettings
   let qq4 := qq3.G
   let qq5 := Chassis.height z.toChassis (MM z (Quote.s c) (Quote.x c) (Quote.y c) A)
   let qq6 := y * Slot.nu s
   let qq7 := qq2.K0
   let qq8 := qq7 * Slot.self s
   let qq9 := qq6 + qq8
   let qq10 := Scale.res qq4 qq9
   have qq12 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let qq13 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq12 }
   let qq14 := Scale.R.val qq10
   let qq15 := qq9 - qq14
   let qq16 := Params.limit qq2 c
   let qq17 := qq9 - qq16
   let qq18 := Tropic.Step.one qq13
   let qq19 := Scale.R.val qq5
   let qq20 := Tropic.Op.sub qq13 qq19 qq14
   let qq21 := qq19 - qq16
   let qq22 := max qq21 0
   let qq23 := Tropic.Op.sub qq13 qq22 qq21
   let qq24 := Scale.v qq4
   let qq25 := Slot.t s * Slot.nu s
   have qq26 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let qq27 := HB.ell (Slot.I s)
   let qq28 := Slot.t s * 2
   let qq29 := qq28 / Slot.a s
   let qq30 := Slot.t s * qq29
   let qq31 := Params.slotCap qq2
   let qq32 := (Slot.a s)⁻¹
   let qq33 := qq3.bar
   let qq34 := Scale.v qq3.h
   let qq35 := Params.floorWide qq2
   let qq36 := Scale.v (Params.d qq2)
   let qq37 := Tropic.Step.zero qq13
   let qq38 : (Tropic.Basis qq13) := { base := 37, env := Tropic.fork qq13 23 (Tropic.fork qq13 11 (Tropic.fork qq13 5 (Tropic.fork qq13 2 (Tropic.fork qq13 0 (fun h => qq17) (Tropic.fork qq13 1 (fun h => qq18) fun h => qq9))
                                         (Tropic.fork qq13 3 (fun h => qq15) (Tropic.fork qq13 4 (fun h => qq20) fun h => qq14))) (Tropic.fork qq13 8 (Tropic.fork qq13 6 (fun h => qq19) (Tropic.fork qq13 7 (fun h => qq21) fun h => qq16))
                                         (Tropic.fork qq13 9 (fun h => qq23) (Tropic.fork qq13 10 (fun h => qq22) fun h => Tropic.Step.cost qq13 qq24)))) (Tropic.fork qq13 17 (Tropic.fork qq13 14 (Tropic.fork qq13 12 (fun h => qq24)
                                         (Tropic.fork qq13 13 (fun h => Scale.v (SlackS 600000000)) fun h => Tropic.Op.sub qq13 qq24 (Scale.v (SlackS 600000000)))) (Tropic.fork qq13 15 (fun h => qq25 / 2) (Tropic.fork qq13 16 (fun h =>
                                         qq25) fun h => Tropic.Op.sub qq13 (qq25 / 2) (Slot.self s)))) (Tropic.fork qq13 20 (Tropic.fork qq13 18 (fun h => Slot.self s) (Tropic.fork qq13 19 (fun h => Tropic.Op.sub qq13 qq18 qq7) fun h =>
                                         qq7)) (Tropic.fork qq13 21 (fun h => Tropic.Op.sub qq13 qq18 qq27) (Tropic.fork qq13 22 (fun h => qq27) fun h => Tropic.Op.sub qq13 (Slot.self s) qq30))))) (Tropic.fork qq13 35 (Tropic.fork qq13 29
     (Tropic.fork qq13 26 (Tropic.fork qq13 24 (fun h => qq30) (Tropic.fork qq13 25 (fun h => Tropic.Op.sub qq13 (Slot.t s) qq31) fun h => qq31)) (Tropic.fork qq13 27 (fun h => Slot.t s) (Tropic.fork qq13 28 (fun h => qq28) fun h => y)))
     (Tropic.fork qq13 32 (Tropic.fork qq13 30 (fun h => Slot.nu s) (Tropic.fork qq13 31 (fun h => qq6) fun h => qq32)) (Tropic.fork qq13 33 (fun h => qq29) (Tropic.fork qq13 34 (fun h => Tropic.Step.cost qq13 qq31) fun h => qq33))))
     (Tropic.fork qq13 41 (Tropic.fork qq13 38 (Tropic.fork qq13 36 (fun h => qq34) (Tropic.fork qq13 37 (fun h => Tropic.Step.cost qq13 qq34) fun h => qq35)) (Tropic.fork qq13 39 (fun h => Tropic.Step.cost qq13 qq35) (Tropic.fork qq13 40
     (fun h => qq36) fun h => Tropic.Step.cost qq13 qq36))) (Tropic.fork qq13 44 (Tropic.fork qq13 42 (fun h => Tropic.Op.sub qq13 qq35 y) (Tropic.fork qq13 43 (fun h => Tropic.Op.sub qq13 qq35 qq18) fun h => Tropic.Op.sub qq13 qq32 qq31))
     (Tropic.fork qq13 45 (fun h => qq8) (Tropic.fork qq13 46 (fun h => Tropic.Op.sub qq13 qq22 qq37) fun h => qq37))))) }
   have qq39 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq13 qq38 4 qq20 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 5 qq14 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 6 qq19 37 rfl rfl) (Tropic.Op.subRow qq13 qq19 qq14)
   have qq40 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq13 qq38 7 qq21 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 8 qq16 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 6 qq19 37 rfl rfl) (Tropic.Op.subRow qq13 qq19 qq16)
   have qq41 := Tropic.Lin.rzPlus _ _ _ qq39 _ (Tropic.Lin.rzNeg _ _ _ qq40)
   have qq42 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq13 qq38 9 qq23 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 7 qq21 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 10 qq22 37 rfl rfl) (Tropic.Op.subRow qq13 qq22 qq21)
   have qq43 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq13 qq38 0 qq17 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 8 qq16 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) (Tropic.Op.subRow qq13 qq9 qq16)
   have qq44 := Tropic.Lin.rzPlus _ _ _ qq43 _ (@Tropic.Lin.rzNeg qq13 qq38 _ (@Tropic.Lin.radd qq13 qq38 qq15 _ (@Tropic.spot_intro qq13 qq38 3 qq15 37 rfl rfl) qq14 _ (Tropic.spot_intro qq13 qq38 5 qq14 37 rfl rfl) qq9 _
     (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) (@Tropic.Op.subRow qq13 qq9 qq14)))
   have qq45 := Tropic.Lin.rzPlus _ _ _ qq41 _ (Tropic.Lin.rzPlus _ _ _ qq42 _ qq44)
   let qq47 := Tropic.Step.two qq13
   have qq51 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq13 qq38 _ qq42) _ (@Tropic.Lin.rzPlus qq13 qq38 _ (@Tropic.Lin.rzNeg qq13 qq38 _ qq43) _ (@Tropic.Lin.radd qq13 qq38 qq15 _ (Tropic.spot_intro qq13 qq38 3 qq15 37 rfl rfl) qq14 _
     (Tropic.spot_intro qq13 qq38 5 qq14 37 rfl rfl) qq9 _ (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) (@Tropic.Op.subRow qq13 qq9 qq14)))
   have qq52 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus qq13 qq38 _ (@Tropic.Lin.rzNeg qq13 qq38 _ qq39) _ qq40) _ qq51
   let qq66 := Scale.v qq3.u
   have qq67 := @Iff.mp _ (¬Tropic.Cmp qq13 qq66 qq33 qq18) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps qq3)))
   let qq68 := Scale.v qq3.r
   have qq69 := Tropic.Step.cmp_link qq13 qq68 qq33 qq18 (@And.right _ _ (@Settings.on_r qq3)) (Tropic.Step.cmp_z _ _ _ _ qq67)
   have qq70 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl)
   have qq71 := Tropic.Mag.ofUnit _ _ (Slack 600000000) _ (Tropic.Mag.negUnit _ _ _ qq70)
   have qq73 := Tropic.Mag.ofUnit _ _ qq47 _ (Tropic.Mag.negUnit _ _ _ qq70)
   have qq74 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps qq3)))
   have qq75 := @Iff.mp _ (¬Tropic.Cmp qq13 qq34 qq24 qq18) (@Iff.refl _) (And.right (And.right qq74))
   have qq76 := Tropic.Step.cmp_link _ qq47 _ _ (Tropic.Step.cost_lb qq13 qq24) (Tropic.Step.cmp_z _ _ _ _ qq75)
   have qq82 := @Iff.mp _ (¬Tropic.Cmp qq13 qq47 qq24 qq18) (@Iff.refl _) (@And.left _ _ (@Settings.on_G qq3))
   have qq83 := Tropic.checked qq13 qq38 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 1)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 11))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12))))))) 37 rfl rfl
   have qq85 := fun (qq72 : Tropic.Cmp qq13 qq47 (Tropic.Step.cost qq13 qq24) qq18) => have qq77 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq13 qq38 11 _ 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) qq72 qq76
     (Tropic.Mag.rootMark qq13 qq47) :); have qq78 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq13 qq38 11 _ 37 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq73 _ qq77) (@Tropic.checked qq13 qq38 _ 37 rfl rfl) :);
     have qq79 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq13 qq38 11 _ 37 rfl rfl) qq78 :); have qq80 := (Tropic.Mag.plus _ _ _ _ qq79 _ (@Tropic.Mag.weak qq13 qq38 qq47 qq47 qq24 _
     (Tropic.spot_intro qq13 qq38 12 qq24 37 rfl rfl) _ _ (@Tropic.spot_intro qq13 qq38 11 _ 37 rfl rfl) (Tropic.Step.cost_lb qq13 qq24) (Tropic.Step.cmp_z _ _ _ _ qq75) (Tropic.Mag.rootMark qq13 qq47)) :);
     have qq81 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq47 _ qq70) _ qq80 :); have qq84 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) _ _
     (Tropic.spot_intro qq13 qq38 12 qq24 37 rfl rfl) qq82 qq69 _ qq81 qq83 :); (Tropic.Mag.finish _ _ qq84 :)
   have qq86 := Tropic.Mag.weak _ _ _ qq47 _ _ (@Tropic.spot_intro qq13 qq38 11 _ 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 12 qq24 37 rfl rfl) (Tropic.Step.cost_ub _ _ qq85) qq76 (Tropic.Mag.twoMark qq13 (Slack 600000000))
   have qq87 := Tropic.spot_intro qq13 qq38 13 (Scale.v (SlackS 600000000)) 37 rfl rfl
   have qq90 := Tropic.spot_intro qq13 qq38 14 (Tropic.Op.sub qq13 qq24 (Scale.v (SlackS 600000000))) 37 rfl rfl
   have qq91 := Tropic.Op.eqSub qq13 qq24 (Scale.v (SlackS 600000000))
   have qq92 := @Iff.mp _ (Tropic.Good qq13 false false (Tropic.Op.sub qq13 qq24 (Scale.v (SlackS 600000000)))) qq91 (@congrArg _ (NSA.Obj.El (fixed ℝ)) _ _ Scale.v G)
   have qq93 := Tropic.Lin.ofGood _ _ false qq24 true _ _ qq90 qq92
   have qq97 := fun (qq88 : ¬Tropic.Cmp qq13 qq47 qq24 (Scale.v (SlackS 600000000))) => have qq89 := (Tropic.Lin.ofSmall _ _ false _ true _ _ qq87 qq88 :); have qq94 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 37 13))) qq89 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 14))) qq93 :); have qq95 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq13 qq38 _ qq24 _ (@Tropic.Lin.radd qq13 qq38 _ _
     (@Tropic.spot_intro qq13 qq38 14 _ 37 rfl rfl) _ _ qq87 qq24 _ (Tropic.spot_intro qq13 qq38 12 qq24 37 rfl rfl) (@Tropic.Op.subRow qq13 qq24 _))) _ qq94 :);
     (Tropic.Lin.finish qq13 qq38 false qq24 true (Tropic.Pack.spot (Nat.pow 37 12)) (Tropic.spot_intro qq13 qq38 12 qq24 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 14)) (Tropic.Pack.spot
        (Nat.pow 37 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 14))))) qq95 0
        (@Tropic.checked qq13 qq38 _ 37 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ qq75) :)
   have qq98 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq97) (Tropic.Step.cmp_z _ _ _ _ qq75)
   have qq99 := Tropic.Mag.weak _ _ _ _ _ _ qq87 _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) (@And.left _ _ (@SlackS_cmp _)) qq98 (Tropic.Mag.rootMark qq13 (Slack 600000000))
   have qq100 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 12 qq24 37 rfl rfl) _ _ qq87 (Classical.byContradiction qq97) (Tropic.Step.cmp_z _ _ _ _ qq75) (Tropic.Mag.twoMark qq13 (Slack 600000000))
   have qq101 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq71 _ qq86) _ (Tropic.Mag.plus _ _ _ _ qq99 _ qq100)
   have qq102 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq13 qq38 11 _ 37 rfl rfl) _ qq101 (@Tropic.checked qq13 qq38 _ 37 rfl rfl)
   have qq109 := Tropic.Lin.ofGood _ _ true qq20 false _ _ (Tropic.spot_intro qq13 qq38 9 qq23 37 rfl rfl) (Tropic.Op.maxX qq13 qq21 qq37)
   have qq136 := Tropic.Lin.rzPlus _ _ _ qq39 _ (@Tropic.Lin.rzNeg qq13 qq38 _ (@Tropic.Lin.radd qq13 qq38 qq15 _ (Tropic.spot_intro qq13 qq38 3 qq15 37 rfl rfl) qq14 _ (Tropic.spot_intro qq13 qq38 5 qq14 37 rfl rfl) qq9 _
     (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) (@Tropic.Op.subRow qq13 qq9 qq14)))
   have qq165 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq13 qq38 _ _ (@Tropic.spot_intro qq13 qq38 46 _ 37 rfl rfl) qq37 _ (@Tropic.spot_intro qq13 qq38 47 qq37 37 rfl rfl) qq22 _ (Tropic.spot_intro qq13 qq38 10 qq22 37 rfl rfl)
     (@Tropic.Op.subRow qq13 qq22 qq37)) _ (@Tropic.Lin.rzPlus qq13 qq38 _ (@Tropic.Lin.radd qq13 qq38 qq6 _ (@Tropic.spot_intro qq13 qq38 31 qq6 37 rfl rfl) qq8 _ (@Tropic.spot_intro qq13 qq38 45 qq8 37 rfl rfl) qq9 _
     (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg qq13 qq38 _ qq43))
   have qq166 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus qq13 qq38 _ qq40 _ (@Tropic.Lin.rzNeg qq13 qq38 _ qq42)) _ qq165
   have qq167 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) qq37)
   have qq168 := Tropic.Lin.ofGood _ _ _ qq23 _ _ _ (Tropic.spot_intro qq13 qq38 47 qq37 37 rfl rfl) qq167
   have qq175 := Tropic.spot_intro qq13 qq38 46 (Tropic.Op.sub qq13 qq22 qq37) 37 rfl rfl
   have qq179 := Tropic.spot_intro qq13 qq38 30 (Slot.nu s) 37 rfl rfl
   let qq182 := Tropic.Mag.join qq13 (Tropic.Mag.join qq13 (Tropic.Mag.join qq13 (Tropic.Mag.join qq13 (Tropic.Mag.join qq13 qq24 qq36) qq68) qq34) qq31) qq35
   have qq184 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq13 qq38 _ (@Tropic.Lin.radd qq13 qq38 _ _ (@Tropic.spot_intro qq13 qq38 43 _ 37 rfl rfl) qq18 _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) qq35 _
     (@Tropic.spot_intro qq13 qq38 38 qq35 37 rfl rfl) (@Tropic.Op.subRow qq13 qq35 qq18))) _ (@Tropic.Lin.rzNeg qq13 qq38 _ (@Tropic.Lin.radd qq13 qq38 _ _ (@Tropic.spot_intro qq13 qq38 21 _ 37 rfl rfl) qq27 _
     (Tropic.spot_intro qq13 qq38 22 qq27 37 rfl rfl) qq18 _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) (@Tropic.Op.subRow qq13 qq18 qq27)))
   have qq185 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq13 qq38 _ _ (@Tropic.spot_intro qq13 qq38 42 _ 37 rfl rfl) y _ (Tropic.spot_intro qq13 qq38 29 y 37 rfl rfl) qq35 _ (@Tropic.spot_intro qq13 qq38 38 qq35 37 rfl rfl)
     (@Tropic.Op.subRow qq13 qq35 y)) _ qq184
   have qq190 := fun (qq188 : ¬Tropic.Good qq13 true false (Tropic.Op.sub qq13 qq35 qq18)) => @Iff.mp (1 < qq35) _ (Tropic.Op.ltNot qq13 qq18 qq35) (@And.left _ _ (@Params.gaps_floorWide qq2)) (@Iff.mpr _ _ (@Tropic.Op.leSub qq13 qq35 qq18)
     (@Tropic.Step.sign_cover qq13 _ qq188))
   have qq191 := Tropic.Lin.ofGood _ _ _ qq27 _ _ _ (@Tropic.spot_intro qq13 qq38 43 _ 37 rfl rfl) (Classical.byContradiction qq190)
   have qq194 := fun (qq192 : ¬Tropic.Good qq13 true false (Tropic.Op.sub qq13 qq18 qq27)) => @Iff.mp (qq27 < 1) _ (Tropic.Op.ltNot qq13 qq27 qq18) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub qq13 qq18 qq27)
     (@Tropic.Step.sign_cover qq13 _ qq192))
   have qq195 := Tropic.Lin.ofGood _ _ _ qq27 _ _ _ (@Tropic.spot_intro qq13 qq38 21 _ 37 rfl rfl) (Classical.byContradiction qq194)
   have qq196 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 43)) qq191 (Tropic.Pack.spot (Nat.pow 37 21)) qq195
   have qq197 := Tropic.spot_intro qq13 qq38 42 (Tropic.Op.sub qq13 qq35 y) 37 rfl rfl
   have qq198 := @Iff.mp _ (Tropic.Good qq13 true true (Tropic.Op.sub qq13 qq35 y)) (Tropic.Op.leSub qq13 qq35 y) (@And.right _ _ hy)
   have qq199 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 42))) (Tropic.Lin.ofGood _ _ _ qq27 _ _ _ qq197 qq198) _ qq196
   have qq201 := fun (qq183 : ¬Tropic.Cmp qq13 qq47 qq27 y) => have qq186 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq13 qq38 29 y 37 rfl rfl) qq183 :); have qq187 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true qq27 _ qq185) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 29))) qq186 :);
     (Tropic.Lin.finish qq13 qq38 true qq27 true (Tropic.Pack.spot (Nat.pow 37 22)) (Tropic.spot_intro qq13 qq38 22 qq27 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 37 42)) (Tropic.Pack.spot (Nat.pow 37 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 38)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 43)) (Tropic.Pack.spot
        (Nat.pow 37 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 38))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 21)) (Tropic.Pack.spot (Nat.pow 37 22))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 37 1))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 29)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 42))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 43))
        (Tropic.Pack.spot (Nat.pow 37 21))))) (Tropic.Lin.plus _ _ _ _ _ qq187 _ qq199) 0 (@Tropic.checked qq13 qq38 _ 37 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot qq13 qq37 qq27) (@HB.ell_pos _)) :)
   have qq204 := fun (qq202 : Tropic.Good qq13 false false qq27) => @Iff.mp (0 < qq27) (¬Tropic.Good qq13 true true qq27) (Tropic.Op.ltNot qq13 qq37 qq27) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero qq13 qq27 true qq202)
   have qq205 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq201) qq204
   have qq206 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark qq13 qq182 _ qq31 (@Tropic.Mag.leftMark qq13 qq182 _ qq35 (@Tropic.Mag.rootMark qq13 qq182)))
   have qq207 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq206)
   have qq208 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 29 y 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) (@And.right _ _ (@And.left _ _ hy)) qq205 qq207
   have qq209 := Tropic.spot_intro qq13 qq38 27 (Slot.t s) 37 rfl rfl
   have qq212 := fun (qq210 : Tropic.Good qq13 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good qq13 true true (Slot.t s)) (Tropic.Op.ltNot qq13 qq37 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero qq13 (Slot.t s) true qq210)
   let qq221 := HB.a (Slot.I s)
   have qq224 := Tropic.spot_intro qq13 qq38 18 (Slot.self s) 37 rfl rfl
   have qq226 := Tropic.spot_intro qq13 qq38 23 (Tropic.Op.sub qq13 (Slot.self s) qq30) 37 rfl rfl
   have qq227 := @Iff.mp _ (Tropic.Good qq13 true true (Tropic.Op.sub qq13 (Slot.self s) qq30)) (Tropic.Op.leSub qq13 (Slot.self s) qq30) (@And.right _ _ (@Slot.self_bounds s))
   have qq228 := Tropic.Lin.ofGood _ _ _ (Slot.self s) _ _ _ qq226 qq227
   have qq233 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq13 qq38 _ _ (@Tropic.spot_intro qq13 qq38 19 _ 37 rfl rfl) qq7 _ (@Tropic.spot_intro qq13 qq38 20 qq7 37 rfl rfl) qq18 _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl)
     (@Tropic.Op.subRow qq13 qq18 qq7)) _ (@Tropic.Lin.rzNeg qq13 qq38 _ (@Tropic.Lin.radd qq13 qq38 _ _ (@Tropic.spot_intro qq13 qq38 21 _ 37 rfl rfl) qq27 _ (Tropic.spot_intro qq13 qq38 22 qq27 37 rfl rfl) qq18 _
     (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) (@Tropic.Op.subRow qq13 qq18 qq27)))
   have qq236 := Tropic.spot_intro qq13 qq38 19 (Tropic.Op.sub qq13 qq18 qq7) 37 rfl rfl
   have qq237 := @Iff.mp (1 ≤ qq7) (Tropic.Good qq13 true true (Tropic.Op.sub qq13 qq18 qq7)) (Tropic.Op.leSub qq13 qq18 qq7) (@And.left _ _ (@Ambient.bound_K0 _))
   have qq238 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 19))) (Tropic.Lin.ofGood _ _ _ qq27 _ _ _ qq236 qq237) (Tropic.Pack.spot (Nat.pow 37 21)) qq195
   have qq240 := fun (qq232 : ¬Tropic.Promo qq13 true qq27 qq7) => have qq234 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 20 qq7 37 rfl rfl) qq232 :); have qq235 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true qq27 _ qq233) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 20))) qq234 :);
     (Tropic.Lin.finish qq13 qq38 true qq27 true (Tropic.Pack.spot (Nat.pow 37 22)) (Tropic.spot_intro qq13 qq38 22 qq27 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 37 19)) (Tropic.Pack.spot (Nat.pow 37 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 21)) (Tropic.Pack.spot (Nat.pow 37 22)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 1)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 20)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 19))) (Tropic.Pack.spot (Nat.pow 37 21))))
        (Tropic.Lin.plus _ _ _ _ _ qq235 _ qq238) 0 (@Tropic.checked qq13 qq38 _ 37 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot qq13 qq37 qq27) (HB.ell_pos (Slot.I s))) :)
   have qq241 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq240)
   have qq243 := Tropic.spot_intro qq13 qq38 15 (qq25 / 2) 37 rfl rfl
   have qq244 := Tropic.Op.flipMul qq13 qq25 (Tropic.Op.inv qq13 2) (qq25 / 2) (Tropic.Op.divRow qq13 qq25 2)
   have qq245 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow qq13 2)
   have qq246 := Tropic.Lin.rscale _ _ _ _ qq243 _ _ (Tropic.spot_intro qq13 qq38 16 qq25 37 rfl rfl) _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ qq244 qq245)
   have qq247 := Tropic.Lin.rzPlus _ _ _ qq246 _ (@Tropic.Lin.rzTimes qq13 qq38 _ (@Tropic.Lin.radd qq13 qq38 _ _ (@Tropic.spot_intro qq13 qq38 17 _ 37 rfl rfl) _ _ qq224 _ _ qq243 (@Tropic.Op.subRow qq13 _ _)) 2)
   have qq250 := Tropic.spot_intro qq13 qq38 17 (Tropic.Op.sub qq13 (qq25 / 2) (Slot.self s)) 37 rfl rfl
   have qq251 := @Iff.mp _ (Tropic.Good qq13 true true (Tropic.Op.sub qq13 (qq25 / 2) (Slot.self s))) (Tropic.Op.leSub qq13 (qq25 / 2) (Slot.self s)) (@And.left _ _ (@Slot.self_bounds s))
   have qq252 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 17))) (Tropic.Lin.ofGood _ _ _ qq25 _ _ _ qq250 qq251) 2
   have qq257 := fun (qq255 : ¬Tropic.Good qq13 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good qq13 true true (Slot.t s)) (Tropic.Op.ltNot qq13 qq37 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.sign_cover _ _ qq255)
   have qq269 := fun (qq267 : ¬Tropic.Good qq13 true false qq7) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction qq240) (Tropic.Step.sign_cover _ _ qq267)
   have qq272 := Tropic.Lin.ofGood _ _ _ (Slot.self s) _ _ _ qq250 qq251
   have qq273 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 17))) qq272 2
   have qq290 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq13 qq38 34 _ 37 rfl rfl) (@Tropic.Mag.rightMark qq13 qq182 _ qq31 (@Tropic.Mag.leftMark qq13 qq182 _ qq35 (@Tropic.Mag.rootMark qq13 qq182)))
   have qq291 := @Iff.mp _ (¬Tropic.Cmp qq13 qq66 qq31 qq18) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap qq2)))
   have qq292 := Tropic.Mag.weak _ _ _ qq47 _ _ (Tropic.spot_intro qq13 qq38 26 qq31 37 rfl rfl) _ _ (@Tropic.spot_intro qq13 qq38 34 _ 37 rfl rfl) (Tropic.Step.cost_lb qq13 qq31) (Tropic.Step.cmp_z _ _ _ _ qq291)
     (Tropic.Mag.twoMark qq13 qq182)
   have qq293 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ qq290 2) _ (Tropic.Mag.times _ _ _ _ qq292 2)
   have qq299 := Tropic.spot_intro qq13 qq38 44 (Tropic.Op.sub qq13 qq32 qq31) 37 rfl rfl
   have qq300 := @Iff.mp _ (Tropic.Good qq13 true true (Tropic.Op.sub qq13 qq32 qq31)) (Tropic.Op.leSub qq13 qq32 qq31) (@And.left _ _ (@And.right _ _ hs))
   have qq305 := fun (qq303 : Tropic.Good qq13 true true qq32) => @Iff.mp (0 < qq221) (¬Tropic.Good qq13 true true qq221) (Tropic.Op.ltNot qq13 qq37 qq221) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
     (@Tropic.Step.inv_good qq13 qq221 qq32 rfl _ _) qq303)
   have qq307 := fun (qq297 : ¬Tropic.Promo qq13 true qq32 qq31) => have qq298 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 26 qq31 37 rfl rfl) qq297 :); have qq301 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 26))) qq298 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 44))) (Tropic.Lin.ofGood _ _ _ qq32 _ _ _ qq299 qq300) :); have qq302 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq13 qq38 _ qq32 _
     (@Tropic.Lin.radd qq13 qq38 _ _ (@Tropic.spot_intro qq13 qq38 44 _ 37 rfl rfl) qq31 _ (Tropic.spot_intro qq13 qq38 26 qq31 37 rfl rfl) qq32 _ (Tropic.spot_intro qq13 qq38 32 qq32 37 rfl rfl)
     (@Tropic.Op.subRow qq13 qq32 qq31))) _ qq301 :); (Tropic.Lin.finish qq13 qq38 true qq32 true (Tropic.Pack.spot (Nat.pow 37 32)) (Tropic.spot_intro qq13 qq38 32 qq32 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                         (Tropic.Pack.spot (Nat.pow 37 44)) (Tropic.Pack.spot (Nat.pow 37 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 32)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 37 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 44))))) qq302 0 (@Tropic.checked qq13 qq38 _ 37 rfl rfl) qq305 :)
   have qq308 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq307)
   have qq311 := fun (qq309 : Tropic.Good qq13 false false qq32) => @Iff.mp (0 < qq221) (¬Tropic.Good qq13 true true qq221) (Tropic.Op.ltNot qq13 qq37 qq221) (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (@Tropic.Step.inv_good qq13 qq221 qq32 rfl _ _)
     (@Tropic.Step.of_zero qq13 qq32 _ qq309))
   have qq312 := Tropic.Mag.weak _ _ _ qq47 _ _ (Tropic.spot_intro qq13 qq38 32 qq32 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 26 qq31 37 rfl rfl) qq308 qq311 (Tropic.Mag.twoMark qq13 qq182)
   have qq315 := Tropic.Op.scaleMul _ _ _ _ _ _ (Tropic.Op.flipMul qq13 (Slot.t s) 2 qq28 rfl) (Tropic.Op.castRow qq13 2)
   have qq316 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro qq13 qq38 28 qq28 37 rfl rfl) _ _ qq209 _ _ qq315
   have qq317 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes qq13 qq38 _ (@Tropic.Lin.radd qq13 qq38 _ _ (@Tropic.spot_intro qq13 qq38 25 _ 37 rfl rfl) qq31 _ (Tropic.spot_intro qq13 qq38 26 qq31 37 rfl rfl) _ _ qq209
     (@Tropic.Op.subRow qq13 _ qq31)) 2) _ (Tropic.Lin.rzNeg _ _ _ qq316)
   have qq320 := Tropic.spot_intro qq13 qq38 25 (Tropic.Op.sub qq13 (Slot.t s) qq31) 37 rfl rfl
   have qq321 := @Iff.mp _ (Tropic.Good qq13 true true (Tropic.Op.sub qq13 (Slot.t s) qq31)) (Tropic.Op.leSub qq13 (Slot.t s) qq31) (@And.right _ _ (@And.right _ _ hs))
   have qq322 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 25))) (Tropic.Lin.ofGood _ _ _ qq28 _ _ _ qq320 qq321) 2
   have qq327 := fun (qq325 : ¬Tropic.Good qq13 true false qq32) => @Iff.mp (0 < qq221) (¬Tropic.Good qq13 true true qq221) (Tropic.Op.ltNot qq13 qq37 qq221) (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (@Tropic.Step.inv_good qq13 qq221 qq32 rfl _ _)
     (@Tropic.Step.sign_cover qq13 qq32 qq325))
   have qq344 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 35 qq33 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) (@And.right _ _ (@Settings.on_r qq3)) (Tropic.Step.cmp_z _ _ _ _ qq67)
     (@Tropic.Mag.rightMark qq13 qq182 _ qq68 qq206)
   have qq345 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 35 qq33 37 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d qq2))) qq69 _ qq344
     (@Tropic.checked qq13 qq38 _ 37 rfl rfl)
   have qq346 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark qq13 qq182 _ qq31 (@Tropic.Mag.leftMark qq13 qq182 _ qq35 (@Tropic.Mag.rootMark qq13 qq182)))
   have qq347 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq13 qq38 37 _ 37 rfl rfl) qq346
   have qq348 := @Iff.mp _ (¬Tropic.Cmp qq13 qq68 qq34 qq18) (@Iff.refl _) (@And.left _ _ (And.right qq74))
   have qq349 := Tropic.Mag.weak _ _ _ qq47 _ _ (Tropic.spot_intro qq13 qq38 36 qq34 37 rfl rfl) _ _ (@Tropic.spot_intro qq13 qq38 37 _ 37 rfl rfl) (Tropic.Step.cost_lb qq13 qq34) (Tropic.Step.cmp_z _ _ _ _ qq348)
     (Tropic.Mag.twoMark qq13 qq182)
   have qq350 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq182 _ qq70) _ (Tropic.Mag.plus _ _ _ _ qq347 _ qq349)
   have qq351 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 36 qq34 37 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (And.right qq74))) qq69 _ qq350
     (@Tropic.checked qq13 qq38 _ 37 rfl rfl)
   have qq353 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq182 _ qq70) _ (@Tropic.Mag.plus qq13 qq38 qq182 _ (@Tropic.Mag.marked qq13 qq38 qq182 qq24 _ (@Tropic.spot_intro qq13 qq38 11 _ 37 rfl rfl)
     (@Tropic.Mag.leftMark qq13 qq182 qq24 qq36 (Tropic.Mag.leftMark _ _ _ _ qq206))) _ (@Tropic.Mag.weak qq13 qq38 qq182 qq47 qq24 _ (Tropic.spot_intro qq13 qq38 12 qq24 37 rfl rfl) _ _ (@Tropic.spot_intro qq13 qq38 11 _ 37 rfl rfl)
     (Tropic.Step.cost_lb qq13 qq24) (Tropic.Step.cmp_z _ _ _ _ qq75) (Tropic.Mag.twoMark qq13 qq182)))
   have qq354 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 12 qq24 37 rfl rfl) qq75 qq69 _ qq353 qq83
   have qq355 := @Iff.mp _ (¬Tropic.Cmp qq13 qq31 qq35 qq18) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap qq2)))
   have qq356 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq13 qq38 39 _ 37 rfl rfl) (@Tropic.Mag.rightMark qq13 qq182 _ qq35 (@Tropic.Mag.rootMark qq13 qq182))
   have qq357 := @Iff.mp _ (¬Tropic.Cmp qq13 qq66 qq35 qq18) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide qq2)))
   have qq358 := Tropic.Mag.weak _ _ _ qq47 _ _ (Tropic.spot_intro qq13 qq38 38 qq35 37 rfl rfl) _ _ (@Tropic.spot_intro qq13 qq38 39 _ 37 rfl rfl) (Tropic.Step.cost_lb qq13 qq35) (Tropic.Step.cmp_z _ _ _ _ qq357)
     (Tropic.Mag.twoMark qq13 qq182)
   have qq359 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq182 _ qq70) _ (Tropic.Mag.plus _ _ _ _ qq356 _ qq358)
   have qq360 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 38 qq35 37 rfl rfl) qq355 qq69 _ qq359 (@Tropic.checked qq13 qq38 _ 37 rfl rfl)
   have qq362 := @Iff.mp _ (¬Tropic.Cmp qq13 qq35 qq36 qq18) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide qq2)))
   have qq363 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq182 _ qq70) _ (@Tropic.Mag.plus qq13 qq38 qq182 _ (@Tropic.Mag.marked qq13 qq38 qq182 qq36 _ (@Tropic.spot_intro qq13 qq38 41 _ 37 rfl rfl) qq207) _
     (@Tropic.Mag.weak qq13 qq38 qq182 qq47 qq36 _ (Tropic.spot_intro qq13 qq38 40 qq36 37 rfl rfl) _ _ (@Tropic.spot_intro qq13 qq38 41 _ 37 rfl rfl) (@Tropic.Step.cost_lb qq13 qq36) (@Tropic.Step.cmp_z qq13 qq35 qq36 qq18 qq362)
     (Tropic.Mag.twoMark qq13 qq182)))
   have qq364 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 40 qq36 37 rfl rfl) qq362 qq69 _ qq363 (@Tropic.checked qq13 qq38 _ 37 rfl rfl)
   let qq372 := Tropic.Mag.join qq13 (Tropic.Mag.join qq13 (Tropic.Mag.join qq13 (Tropic.Mag.join qq13 (Tropic.Mag.join qq13 qq24 qq31) qq35) qq36) qq68) qq34
   have qq373 := Tropic.Mag.weak _ _ _ qq47 _ _ (Tropic.spot_intro qq13 qq38 20 qq7 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) (@And.right _ _ (@Ambient.bound_K0 _)) (Tropic.Step.cmp_link _ qq47 _ _ qq241 qq204)
     (Tropic.Mag.twoMark qq13 qq372)
   have qq395 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark qq13 qq372 _ qq68 (@Tropic.Mag.leftMark qq13 qq372 _ qq34 (@Tropic.Mag.rootMark qq13 qq372)))
   have qq396 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq395)
   have qq397 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq13 qq38 34 _ 37 rfl rfl) qq396
   have qq398 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ qq397 3) _ (@Tropic.Mag.times qq13 qq38 qq372 _ (@Tropic.Mag.weak qq13 qq38 qq372 qq47 qq31 _ (Tropic.spot_intro qq13 qq38 26 qq31 37 rfl rfl) _ _
     (@Tropic.spot_intro qq13 qq38 34 _ 37 rfl rfl) (Tropic.Step.cost_lb qq13 qq31) (Tropic.Step.cmp_z _ _ _ _ qq291) (Tropic.Mag.twoMark qq13 qq372)) 3)
   have qq401 := Tropic.Mag.weak _ _ _ qq47 _ _ (Tropic.spot_intro qq13 qq38 32 qq32 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 26 qq31 37 rfl rfl) qq308 qq311 (Tropic.Mag.twoMark qq13 qq372)
   have qq407 := fun (qq402 : ¬Tropic.Cmp qq13 qq47 (Slot.t s) qq31) => have qq403 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq13 qq38 26 qq31 37 rfl rfl) qq402 :); have qq404 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 26))) qq403 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 25))) (@Tropic.Lin.ofGood qq13 qq38 _ _ _ _ _ qq320 qq321) :); have qq405 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero qq13 qq38 _ _ _ (@Tropic.Lin.radd qq13 qq38 _ _ qq320 qq31 _ (Tropic.spot_intro qq13 qq38 26 qq31 37 rfl rfl) _ _ qq209 (@Tropic.Op.subRow qq13 _ qq31))) _ qq404 :);
     (Tropic.Lin.finish qq13 qq38 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 37 27)) qq209 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 25)) (Tropic.Pack.spot (Nat.pow 37 26))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 37 27)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 25))))) qq405 0 (@Tropic.checked qq13 qq38 _ 37 rfl rfl) (@Iff.mp _ _
     (Tropic.Op.ltNot qq13 qq37 (Slot.t s)) (Slot.t_pos s)) :)
   have qq408 := Tropic.Mag.weak _ _ _ _ _ _ qq209 _ _ (Tropic.spot_intro qq13 qq38 26 qq31 37 rfl rfl) (Classical.byContradiction qq407) qq212 (Tropic.Mag.twoMark qq13 qq372)
   have qq431 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq372 _ qq70) _ (@Tropic.Mag.plus qq13 qq38 qq372 _ (@Tropic.Mag.marked qq13 qq38 qq372 qq35 _ (@Tropic.spot_intro qq13 qq38 39 _ 37 rfl rfl)
     (@Tropic.Mag.rightMark qq13 qq372 _ qq35 qq395)) _ (@Tropic.Mag.weak qq13 qq38 qq372 qq47 qq35 _ (Tropic.spot_intro qq13 qq38 38 qq35 37 rfl rfl) _ _ (@Tropic.spot_intro qq13 qq38 39 _ 37 rfl rfl) (Tropic.Step.cost_lb qq13 qq35)
     (Tropic.Step.cmp_z _ _ _ _ qq357) (Tropic.Mag.twoMark qq13 qq372)))
   have qq432 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 38 qq35 37 rfl rfl) qq355 qq69 _ qq431 (@Tropic.checked qq13 qq38 _ 37 rfl rfl)
   have qq433 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark qq13 qq372 _ qq68 (@Tropic.Mag.leftMark qq13 qq372 _ qq34 (@Tropic.Mag.rootMark qq13 qq372)))
   have qq434 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq13 qq38 41 _ 37 rfl rfl) qq433
   have qq435 := Tropic.Mag.plus _ _ _ _ qq434 _ (@Tropic.Mag.weak qq13 qq38 qq372 qq47 qq36 _ (Tropic.spot_intro qq13 qq38 40 qq36 37 rfl rfl) _ _ (@Tropic.spot_intro qq13 qq38 41 _ 37 rfl rfl) (@Tropic.Step.cost_lb qq13 qq36)
     (@Tropic.Step.cmp_z qq13 qq35 qq36 qq18 qq362) (Tropic.Mag.twoMark qq13 qq372))
   have qq436 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq372 _ qq70) _ qq435
   have qq437 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 40 qq36 37 rfl rfl) qq362 qq69 _ qq436 (@Tropic.checked qq13 qq38 _ 37 rfl rfl)
   have qq439 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 35 qq33 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) (@And.right _ _ (@Settings.on_r qq3)) (Tropic.Step.cmp_z _ _ _ _ qq67)
     (@Tropic.Mag.rightMark qq13 qq372 _ qq68 (@Tropic.Mag.leftMark qq13 qq372 _ qq34 (@Tropic.Mag.rootMark qq13 qq372)))
   have qq440 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 35 qq33 37 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d qq2))) qq69 _ qq439
     (@Tropic.checked qq13 qq38 _ 37 rfl rfl)
   have qq441 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq13 qq38 37 _ 37 rfl rfl) (@Tropic.Mag.rightMark qq13 qq372 _ qq34 (@Tropic.Mag.rootMark qq13 qq372))
   have qq442 := Tropic.Mag.plus _ _ _ _ qq441 _ (@Tropic.Mag.weak qq13 qq38 qq372 qq47 qq34 _ (Tropic.spot_intro qq13 qq38 36 qq34 37 rfl rfl) _ _ (@Tropic.spot_intro qq13 qq38 37 _ 37 rfl rfl) (Tropic.Step.cost_lb qq13 qq34)
     (Tropic.Step.cmp_z _ _ _ _ qq348) (Tropic.Mag.twoMark qq13 qq372))
   have qq443 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq372 _ qq70) _ qq442
   have qq444 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 36 qq34 37 rfl rfl) qq348 qq69 _ qq443 (@Tropic.checked qq13 qq38 _ 37 rfl rfl)
   have qq446 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq372 _ qq70) _ (@Tropic.Mag.plus qq13 qq38 qq372 _ (@Tropic.Mag.marked qq13 qq38 qq372 qq24 _ (@Tropic.spot_intro qq13 qq38 11 _ 37 rfl rfl)
     (@Tropic.Mag.leftMark qq13 qq372 qq24 qq31 (Tropic.Mag.leftMark _ _ _ _ qq395))) _ (@Tropic.Mag.weak qq13 qq38 qq372 qq47 qq24 _ (Tropic.spot_intro qq13 qq38 12 qq24 37 rfl rfl) _ _ (@Tropic.spot_intro qq13 qq38 11 _ 37 rfl rfl)
     (Tropic.Step.cost_lb qq13 qq24) (Tropic.Step.cmp_z _ _ _ _ qq75) (Tropic.Mag.twoMark qq13 qq372)))
   have qq447 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 12 qq24 37 rfl rfl) qq75 qq69 _ qq446 qq83
   have qq678 := @Iff.mp _ (¬Tropic.Cmp qq13 qq24 qq18 qq17) (@Iff.refl _) same
   have qq681 := Tropic.checked qq13 qq38 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 3))))))) 37 rfl rfl
   have qq683 := fun (qq1 : ¬qq5 ≤ qq10) => have qq56 := (fun (qq54 : Tropic.Good qq13 false false qq20) => have qq55 := (@Iff.mpr _ (Tropic.Good qq13 true true qq20) (Tropic.Op.leSub qq13 qq19 qq14) (Tropic.Step.of_zero _ _ true qq54) :);
     (qq1 (Iff.mpr (@RTrop.le qq4 qq5 qq10) qq55) :) :); have qq62 := (fun (qq59 : qq19 = qq14) => have qq60 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub qq13 qq19 qq14) qq59) :); have qq61 := (@Iff.mpr _
     (Tropic.Good qq13 true true qq20) (Tropic.Op.leSub qq13 qq19 qq14) qq60 :); (qq1 (Iff.mpr (@RTrop.le qq4 qq5 qq10) qq61) :) :); have qq63 := (Tropic.Op.impApp _ _ (@Scale.R.gap qq4 qq5 qq10) (Iff.mpr (@Iff.refl _) qq62) :);
     have qq65 := (fun (qq58 : ¬Tropic.Cmp qq13 qq24 qq18 qq20) => @Iff.mp _ (¬¬Grow qq24 1 (qq19 - qq14)) (@Iff.refl _) qq63 (@Iff.mpr _ _ (@Iff.refl _) qq58) :); have qq103 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 4 qq20 37 rfl rfl) (Classical.byContradiction qq65) qq69 qq102 :); have qq106 := (fun (qq53 : Tropic.Promo qq13 true qq20 qq22) =>
     have qq57 := (Tropic.Step.cmp_link _ qq47 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq53) qq56 :); have qq104 := (Tropic.Mag.weak _ _ _ qq47 _ _ (Tropic.spot_intro qq13 qq38 4 qq20 37 rfl rfl) _ _
     (Tropic.spot_intro qq13 qq38 10 qq22 37 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq53) qq56 (Tropic.Mag.twoMark qq13 (Slack 600000000)) :); have qq105 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro qq13 qq38 10 qq22 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) gap) qq57 _ (Tropic.Mag.plus _ _ _ _ qq103 _ qq104) (@Tropic.checked qq13 qq38 _ 37 rfl rfl) :);
     (Tropic.Mag.finish _ _ qq105 :) :); have qq107 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 10 qq22 37 rfl rfl) qq106 :); have qq108 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq20 _ qq52)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 10))) qq107 :); have qq113 := (fun (qq110 : Tropic.Promo qq13 false qq20 qq17) => have qq111 := (Tropic.Step.cmp_link _ qq47 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq110) qq56 :);
     have qq112 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 0 qq17 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) same) qq111 _ (@Tropic.Mag.plus qq13 qq38 qq24 _
     (@Tropic.Mag.weak qq13 qq38 qq24 qq24 qq18 _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) qq20 _ (Tropic.spot_intro qq13 qq38 4 qq20 37 rfl rfl) (Classical.byContradiction qq65) qq69 (@Tropic.Mag.rootMark qq13 qq24)) _
     (@Tropic.Mag.weak qq13 qq38 qq24 qq47 qq20 _ (Tropic.spot_intro qq13 qq38 4 qq20 37 rfl rfl) qq17 _ (Tropic.spot_intro qq13 qq38 0 qq17 37 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq110) qq56 (@Tropic.Mag.twoMark qq13 qq24)))
     (@Tropic.checked qq13 qq38 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ qq112 :) :); have qq114 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 0 qq17 37 rfl rfl) qq113 :); have qq120 := (fun
     (qq118 : Tropic.Good qq13 true true qq20) => qq1 (@Iff.mpr _ _ (@RTrop.le qq4 qq5 qq10) (@Iff.mpr _ _ (Tropic.Op.leSub qq13 qq19 qq14) qq118)) :); have qq122 := (fun (qq50 : ¬Tropic.Promo qq13 true qq20 qq15) =>
     have qq115 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 3 qq15 37 rfl rfl) qq50 :); have qq116 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 0)) qq114 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 37 3))) qq115 :); have qq117 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 9)) qq109 _ qq116 :); (Tropic.Lin.finish qq13 qq38 true qq20 true (Tropic.Pack.spot (Nat.pow 37 4))
     (Tropic.spot_intro qq13 qq38 4 qq20 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 4)) (Tropic.Pack.spot
     (Nat.pow 37 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.Pack.spot (Nat.pow 37 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6)))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 9)) (Tropic.Pack.spot (Nat.pow 37 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 10))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.spot (Nat.pow 37 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 3))
     (Tropic.Pack.spot (Nat.pow 37 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 9)) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 37 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 3)))))) (Tropic.Lin.plus _ _ _ _ _ qq108 _ qq117) 0 (@Tropic.checked qq13 qq38 _ 37 rfl rfl) qq120 :) :); have qq123 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction qq122) :); have qq125 := (fun (qq49 : ¬Tropic.Cmp qq13 qq24 qq18 qq15) => have qq124 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 3 qq15 37 rfl rfl) _ _
     (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) qq49 (Tropic.Step.cmp_link _ qq47 _ _ qq123 qq56) _ (@Tropic.Mag.plus qq13 qq38 qq24 _ (@Tropic.Mag.weak qq13 qq38 qq24 qq24 qq18 _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) qq20 _
     (Tropic.spot_intro qq13 qq38 4 qq20 37 rfl rfl) (Classical.byContradiction qq65) qq69 (@Tropic.Mag.rootMark qq13 qq24)) _ (@Tropic.Mag.weak qq13 qq38 qq24 qq47 qq20 _ (Tropic.spot_intro qq13 qq38 4 qq20 37 rfl rfl) qq15 _
     (Tropic.spot_intro qq13 qq38 3 qq15 37 rfl rfl) qq123 qq56 (@Tropic.Mag.twoMark qq13 qq24))) (@Tropic.checked qq13 qq38 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ qq124 :) :); have qq127 := (fun (qq48 : Tropic.Cmp qq13 qq24 qq9 qq18) =>
     @Iff.mp _ (¬Tropic.Cmp qq13 qq24 qq18 qq15) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx qq4 qq9) qq48) (Classical.byContradiction qq125) :); have qq467 := (Tropic.Step.promo_sign _ _ _ _
     (Classical.byContradiction qq122) :); have qq473 := (fun (qq129 : Tropic.Promo qq13 true qq20 qq19) => have qq132 := (Tropic.Step.cmp_link _ qq47 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq129) qq56 :);
     have qq133 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 6 qq19 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) (@Scale.R.mod qq4 qq5) qq132 (Tropic.Mag.rootMark qq13 qq24) :);
     have qq134 := (Tropic.Mag.weak _ _ _ qq47 _ _ (Tropic.spot_intro qq13 qq38 4 qq20 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 6 qq19 37 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq129) qq56 (Tropic.Mag.twoMark qq13 qq24) :);
     have qq139 := (fun (qq137 : Tropic.Cmp qq13 qq47 qq9 qq19) => have qq138 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) qq127 qq69 _
     (@Tropic.Mag.plus qq13 qq38 qq24 _ qq133 _ (@Tropic.Mag.weak qq13 qq38 qq24 qq47 qq9 _ (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) qq19 _ (Tropic.spot_intro qq13 qq38 6 qq19 37 rfl rfl) qq137
     (@Tropic.Step.cmp_z qq13 qq24 qq9 qq18 qq127) (Tropic.Mag.twoMark qq13 qq24))) (@Tropic.checked qq13 qq38 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ qq138 :) :); have qq140 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro qq13 qq38 6 qq19 37 rfl rfl) qq139 :); have qq141 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false qq9 _ qq136) (Tropic.Pack.spot (Nat.pow 37 6)) qq140 :); have qq145 := (fun
     (qq142 : Tropic.Cmp qq13 qq47 qq9 qq20) => have qq143 := (Tropic.Mag.plus _ _ _ _ qq133 _ (@Tropic.Mag.plus qq13 qq38 qq24 _ qq134 _ (@Tropic.Mag.weak qq13 qq38 qq24 qq47 qq9 _ (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) qq20 _
     (Tropic.spot_intro qq13 qq38 4 qq20 37 rfl rfl) qq142 (@Tropic.Step.cmp_z qq13 qq24 qq9 qq18 qq127) (Tropic.Mag.twoMark qq13 qq24))) :); have qq144 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) _ _
     (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) qq127 qq69 _ qq143 (@Tropic.checked qq13 qq38 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ qq144 :) :); have qq146 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro qq13 qq38 4 qq20 37 rfl rfl) qq145 :); have qq150 := (fun (qq135 : ¬Tropic.Cmp qq13 qq47 qq9 qq15) => have qq147 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq13 qq38 3 qq15 37 rfl rfl) qq135 :);
     have qq148 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4))) qq146 (Tropic.Pack.spot (Nat.pow 37 3)) qq147 :); (Tropic.Lin.finish qq13 qq38 false qq9 false (Tropic.Pack.spot (Nat.pow 37 2))
     (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 4)) (Tropic.Pack.spot (Nat.pow 37 5))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 3)) (Tropic.Pack.spot (Nat.pow 37 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2)))))) (Tropic.Pack.spot
     (Nat.pow 37 6))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4))) (Tropic.Pack.spot (Nat.pow 37 3)))) (Tropic.Lin.plus _ _ _ _ _ qq141 _ qq148) 0 (@Tropic.checked qq13 qq38 _ 37 rfl rfl)
     (Tropic.Step.cmp_z _ _ _ _ qq127) :) :); have qq151 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 3 qq15 37 rfl rfl) (Classical.byContradiction qq150)
     (Tropic.Step.cmp_z _ _ _ _ qq127) (Tropic.Mag.twoMark qq13 qq24) :); have qq155 := (fun (qq131 : Tropic.Cmp qq13 qq47 qq15 qq20) => have qq152 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 3 qq15 37 rfl rfl) _ _
     (Tropic.spot_intro qq13 qq38 4 qq20 37 rfl rfl) qq131 (Tropic.Step.cmp_link _ qq47 _ _ qq123 qq56) (Tropic.Mag.twoMark qq13 qq24) :); have qq153 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq133 _ qq134) _
     (Tropic.Mag.plus _ _ _ _ qq151 _ qq152) :); have qq154 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) qq127 qq69 _ qq153
     (@Tropic.checked qq13 qq38 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ qq154 :) :); have qq156 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq13 qq38 4 qq20 37 rfl rfl) qq155 :); have qq157 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true qq15 _ qq45) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4))) qq156 :); have qq161 := (fun (qq158 : Tropic.Promo qq13 false qq15 qq22) => have qq159 := (Tropic.Step.cmp_link _ qq47 _ _
     (Tropic.Step.promo_cmp _ _ _ _ qq158) (Tropic.Step.cmp_link _ qq47 _ _ qq123 qq56) :); have qq160 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 10 qq22 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl)
     (@Iff.mp _ _ (@Iff.refl _) gap) qq159 _ (@Tropic.Mag.plus qq13 qq38 _ _ (@Tropic.Mag.strong qq13 qq38 _ qq24 qq18 _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) qq9 _ (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) qq127 qq69) _
     (@Tropic.Mag.plus qq13 qq38 _ _ (@Tropic.Mag.weak qq13 qq38 _ qq47 qq9 _ (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) qq15 _ (Tropic.spot_intro qq13 qq38 3 qq15 37 rfl rfl) (Classical.byContradiction qq150)
     (Tropic.Step.cmp_z _ _ _ _ qq127) (Tropic.Mag.twoMark qq13 (Slack 600000000))) _ (@Tropic.Mag.weak qq13 qq38 _ qq47 qq15 _ (Tropic.spot_intro qq13 qq38 3 qq15 37 rfl rfl) qq22 _ (Tropic.spot_intro qq13 qq38 10 qq22 37 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ qq158) (Tropic.Step.cmp_link _ qq47 _ _ qq123 qq56) (Tropic.Mag.twoMark qq13 (Slack 600000000))))) (@Tropic.checked qq13 qq38 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ qq160 :) :);
     have qq162 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 10 qq22 37 rfl rfl) qq161 :); have qq171 := (fun (qq169 : ¬Tropic.Good qq13 true false qq19) => Tropic.Step.promo_sign _ _ _ _ qq129
     (Tropic.Step.sign_cover _ _ qq169) :); have qq172 := (Tropic.Lin.ofGood _ _ _ qq23 _ _ _ (Tropic.spot_intro qq13 qq38 6 qq19 37 rfl rfl) (Classical.byContradiction qq171) :); have qq173 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 47))) qq168 (Tropic.Pack.spot (Nat.pow 37 6)) qq172 :); have qq174 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq23 _ qq166) _ qq173 :); have qq295 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 3 qq15 37 rfl rfl) (Classical.byContradiction qq150) (Tropic.Step.cmp_z _ _ _ _ qq127) (Tropic.Mag.twoMark qq13 qq182) :);
     have qq400 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 3 qq15 37 rfl rfl) (Classical.byContradiction qq150) (Tropic.Step.cmp_z _ _ _ _ qq127)
     (Tropic.Mag.twoMark qq13 qq372) :); have qq409 := (Tropic.Mag.plus _ _ _ _ qq400 _ (Tropic.Mag.plus _ _ _ _ qq401 _ qq408) :); have qq462 := (fun (qq163 : Tropic.Cmp qq13 qq47 qq15 qq23) =>
     have qq176 := (Tropic.Step.cmp_link _ _ _ _ qq163 (Tropic.Step.cmp_link _ qq47 _ _ qq123 qq56) :); have qq177 := (Tropic.Step.of_zero _ (Tropic.Op.sub qq13 qq22 qq37) true (Tropic.Op.maxComp qq13 qq21 qq37 qq176) :);
     have qq340 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 3 qq15 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 9 qq23 37 rfl rfl) qq163 (Tropic.Step.cmp_link _ qq47 _ _ qq123 qq56) (Tropic.Mag.twoMark qq13 qq182) :);
     have qq366 := (fun (qq178 : Tropic.Promo qq13 true qq23 qq6) => have qq180 := (Tropic.Step.cmp_link _ qq47 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq178) qq176 :); have qq181 := (Tropic.Mag.ofMul _ _ _ _
     (Tropic.spot_intro qq13 qq38 29 y 37 rfl rfl) _ _ qq179 _ _ (Tropic.spot_intro qq13 qq38 31 qq6 37 rfl rfl) rfl qq180 :); have qq216 := (fun (qq213 : Tropic.Good qq13 false false (Slot.nu s)) =>
     have qq214 := (Tropic.Step.prod_right qq13 y (Slot.nu s) qq6 rfl qq213 :); (Tropic.Step.cmp_link _ qq47 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq178) qq176 qq214 :) :); have qq217 := (Tropic.Step.prod_nz qq13 (Slot.t s)
     (Slot.nu s) qq25 rfl qq212 qq216 :); have qq218 := (Tropic.Mag.ofMul _ _ _ _ qq209 _ _ qq179 _ _ (Tropic.spot_intro qq13 qq38 16 qq25 37 rfl rfl) rfl qq217 :); have qq219 := (Tropic.Mag.ofUnit _ _ qq182 _
     (Tropic.Mag.negUnit _ _ _ qq218) :); have qq220 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq182 _ qq181) _ (Tropic.Mag.plus _ _ _ _ qq208 _ qq219) :); have qq260 := (fun (qq258 : ¬Tropic.Good qq13 true false (Slot.nu s)) =>
     have qq259 := (Tropic.Step.prod_sign qq13 y (Slot.nu s) qq6 rfl false true (@And.left _ _ (@And.left _ _ hy)) (Tropic.Step.sign_cover _ _ qq258) :); (Tropic.Step.promo_sign _ _ _ _ qq178 qq259 :) :);
     have qq261 := (Tropic.Step.prod_sign qq13 (Slot.t s) (Slot.nu s) qq25 rfl false false (Classical.byContradiction qq257) (Classical.byContradiction qq260) :); have qq263 := (fun (qq254 : Tropic.Good qq13 true true qq25) =>
     Tropic.Step.prod_nz qq13 (Slot.t s) (Slot.nu s) qq25 rfl qq212 qq216 (Tropic.Step.sign_zero _ _ qq261 qq254) :); have qq265 := (fun (qq242 : ¬Tropic.Cmp qq13 qq47 qq25 (Slot.self s)) =>
     have qq248 := (Tropic.Lin.ofSmall _ _ true _ true _ _ qq224 qq242 :); have qq249 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 18))) qq248 2 :); have qq253 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true qq25 _ qq247) _ (Tropic.Lin.plus _ _ _ _ _ qq249 _ qq252) :); (Tropic.Lin.finish qq13 qq38 true qq25 true (Tropic.Pack.spot (Nat.pow 37 16)) (Tropic.spot_intro qq13 qq38 16 qq25 37 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 15)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 16)) 1))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 37 17)) (Tropic.Pack.spot (Nat.pow 37 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 18))) 2)
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 17))) 2))) qq253 0 (@Tropic.checked qq13 qq38 _ 37 rfl rfl) qq263 :) :); have qq266 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq265) qq217 :);
     have qq271 := (Tropic.Lin.ofGood _ _ _ (Slot.self s) false _ _ (Tropic.spot_intro qq13 qq38 16 qq25 37 rfl rfl) qq261 :); have qq274 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 16)) qq271 _ qq273 :);
     have qq275 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq13 qq38 _ _ _ qq247) _ qq274 :); have qq277 := (fun (qq270 : ¬Tropic.Good qq13 true false (Slot.self s)) => Tropic.Lin.finish qq13 qq38 true (Slot.self s) false
     (Tropic.Pack.spot (Nat.pow 37 18)) qq224 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 15)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 16)) 1)))
     (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 17)) (Tropic.Pack.spot (Nat.pow 37 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15)))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 37 16)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 17))) 2))) qq275 1 (@Tropic.checked qq13 qq38 _ 37 rfl rfl) qq270 :); have qq278 := (Tropic.Step.prod_sign qq13 qq7 (Slot.self s) qq8 rfl false false
     (Classical.byContradiction qq269) (Classical.byContradiction qq277) :); have qq281 := (fun (qq231 : Tropic.Good qq13 true true (Slot.self s)) => have qq279 := (Tropic.Step.prod_sign qq13 qq7 (Slot.self s) qq8 rfl false true
     (Classical.byContradiction qq269) qq231 :); (Tropic.Step.prod_nz qq13 qq7 (Slot.self s) qq8 rfl (Tropic.Step.cmp_link _ qq47 _ _ qq241 qq204) qq266 (Tropic.Step.sign_zero _ _ qq278 qq279) :) :); have qq283 := (fun
     (qq223 : ¬Tropic.Promo qq13 true (Slot.self s) qq30) => have qq225 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 24 qq30 37 rfl rfl) qq223 :); have qq229 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 24))) qq225 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 23))) qq228 :); have qq230 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq13 qq38 _ _ _ (@Tropic.Lin.radd qq13 qq38 _ _
     (@Tropic.spot_intro qq13 qq38 23 _ 37 rfl rfl) qq30 _ (@Tropic.spot_intro qq13 qq38 24 qq30 37 rfl rfl) _ _ qq224 (@Tropic.Op.subRow qq13 _ qq30))) _ qq229 :); (Tropic.Lin.finish qq13 qq38 true (Slot.self s) true (Tropic.Pack.spot
     (Nat.pow 37 18)) qq224 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 23)) (Tropic.Pack.spot (Nat.pow 37 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 18)))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 23))))) qq230 0 (@Tropic.checked qq13 qq38 _ 37 rfl rfl) qq281 :) :); have qq284 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction qq283) :); have qq287 := (fun (qq222 : Tropic.Good qq13 false false qq29) => have qq285 := (Tropic.Step.prod_right qq13 (Slot.t s) qq29 qq30 rfl qq222 :);
     (Tropic.Step.cmp_link _ qq47 _ _ qq284 qq266 qq285 :) :); have qq288 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq13 qq38 28 qq28 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 32 qq32 37 rfl rfl) _ _
     (Tropic.spot_intro qq13 qq38 33 qq29 37 rfl rfl) (Tropic.Op.divRow qq13 qq28 qq221) qq287 :); have qq289 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq182 _ qq288) _ (@Tropic.Mag.ofUnit qq13 qq38 qq182 _
     (@Tropic.Mag.ofMul qq13 qq38 _ _ qq209 qq29 _ (Tropic.spot_intro qq13 qq38 33 qq29 37 rfl rfl) qq30 _ (Tropic.spot_intro qq13 qq38 24 qq30 37 rfl rfl) rfl (@Tropic.Step.cmp_link qq13 qq47 _ qq30 qq284 qq266))) :);
     have qq294 := (Tropic.Mag.plus _ _ _ _ qq220 _ (Tropic.Mag.plus _ _ _ _ qq289 _ qq293) :); have qq296 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 16 qq25 37 rfl rfl) _ _ qq224 (Classical.byContradiction qq265) qq217
     (Tropic.Mag.twoMark qq13 qq182) :); have qq313 := (Tropic.Mag.plus _ _ _ _ qq295 _ (Tropic.Mag.plus _ _ _ _ qq296 _ qq312) :); have qq331 := (fun (qq324 : Tropic.Good qq13 true true qq28) =>
     have qq328 := (Tropic.Step.prod_sign qq13 qq28 qq32 qq29 (Tropic.Op.divRow qq13 qq28 qq221) true false qq324 (Classical.byContradiction qq327) :); have qq329 := (Tropic.Step.prod_sign qq13 (Slot.t s) qq29 qq30 rfl false true
     (Classical.byContradiction qq257) qq328 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction qq283) qq329 :) :); have qq333 := (fun (qq314 : ¬Tropic.Cmp qq13 qq47 qq28 qq31) =>
     have qq318 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq13 qq38 26 qq31 37 rfl rfl) qq314 :); have qq319 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 26))) qq318 2 :);
     have qq323 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq28 _ qq317) _ (Tropic.Lin.plus _ _ _ _ _ qq319 _ qq322) :); (Tropic.Lin.finish qq13 qq38 true qq28 true (Tropic.Pack.spot (Nat.pow 37 28))
     (Tropic.spot_intro qq13 qq38 28 qq28 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 25)) (Tropic.Pack.spot (Nat.pow 37 26))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 27)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 28)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 27)) 2))))) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 26))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 25))) 2))) qq323 0 (@Tropic.checked qq13 qq38 _ 37 rfl rfl) qq331 :) :); have qq338 := (fun
     (qq334 : Tropic.Good qq13 false false qq28) => have qq335 := (Tropic.Step.prod_left qq13 qq28 qq32 qq29 (Tropic.Op.divRow qq13 qq28 qq221) qq334 :); have qq336 := (Tropic.Step.prod_right qq13 (Slot.t s) qq29 qq30 rfl qq335 :);
     (Tropic.Step.cmp_link _ qq47 _ _ qq284 qq266 qq336 :) :); have qq339 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 28 qq28 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 26 qq31 37 rfl rfl)
     (Classical.byContradiction qq333) qq338 (Tropic.Mag.twoMark qq13 qq182) :); have qq341 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq13 qq38 qq182 _ (@Tropic.Mag.weak qq13 qq38 qq182 qq47 _ _ qq224 qq30 _
     (Tropic.spot_intro qq13 qq38 24 qq30 37 rfl rfl) qq284 qq266 (Tropic.Mag.twoMark qq13 qq182)) _ (@Tropic.Mag.weak qq13 qq38 qq182 qq47 qq23 _ (Tropic.spot_intro qq13 qq38 9 qq23 37 rfl rfl) qq6 _
     (Tropic.spot_intro qq13 qq38 31 qq6 37 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq178) qq176 (Tropic.Mag.twoMark qq13 qq182))) _ (Tropic.Mag.plus _ _ _ _ qq339 _ qq340) :); have qq342 := (Tropic.Mag.plus _ _ _ _ qq294 _
     (Tropic.Mag.plus _ _ _ _ qq313 _ qq341) :); have qq343 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) qq127 qq69 _ qq342
     (@Tropic.checked qq13 qq38 _ 37 rfl rfl) :); have qq352 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq343 qq345) qq351 :); have qq361 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq352 qq354) qq360 :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq361 qq364) :) :); have qq367 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 31 qq6 37 rfl rfl) qq366 :); have qq368 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 46))) (Tropic.Lin.ofGood _ _ _ qq23 _ _ _ qq175 qq177) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 31))) qq367 :); have qq427 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro qq13 qq38 3 qq15 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 9 qq23 37 rfl rfl) qq163 (Tropic.Step.cmp_link _ qq47 _ _ qq123 qq56) (Tropic.Mag.twoMark qq13 qq372) :); have qq449 := (fun
     (qq369 : Tropic.Promo qq13 true qq23 qq8) => have qq370 := (Tropic.Step.cmp_link _ qq47 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq369) qq176 :); have qq371 := (Tropic.Mag.ofMul _ _ _ _
     (Tropic.spot_intro qq13 qq38 20 qq7 37 rfl rfl) _ _ qq224 _ _ (Tropic.spot_intro qq13 qq38 45 qq8 37 rfl rfl) rfl qq370 :); have qq381 := (fun (qq379 : Tropic.Good qq13 true true (Slot.self s)) =>
     have qq380 := (Tropic.Step.prod_sign qq13 qq7 (Slot.self s) qq8 rfl false true (Classical.byContradiction qq269) qq379 :); (Tropic.Step.promo_sign _ _ _ _ qq369 qq380 :) :); have qq383 := (fun (qq375 : ¬Tropic.Promo qq13 true
     (Slot.self s) qq30) => have qq376 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 24 qq30 37 rfl rfl) qq375 :); have qq377 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 24))) qq376
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 23))) qq228 :); have qq378 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq13 qq38 _ _ _ (@Tropic.Lin.radd qq13 qq38 _ _ qq226 qq30 _
     (Tropic.spot_intro qq13 qq38 24 qq30 37 rfl rfl) _ _ qq224 (@Tropic.Op.subRow qq13 _ qq30))) _ qq377 :); (Tropic.Lin.finish qq13 qq38 true (Slot.self s) true (Tropic.Pack.spot (Nat.pow 37 18)) qq224 (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 23)) (Tropic.Pack.spot (Nat.pow 37 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 18)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 24))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 23))))) qq378 0 (@Tropic.checked qq13 qq38 _ 37 rfl rfl) qq381 :) :); have qq384 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq383) :); have qq388 := (fun
     (qq385 : Tropic.Good qq13 false false (Slot.self s)) => have qq386 := (Tropic.Step.prod_right qq13 qq7 (Slot.self s) qq8 rfl qq385 :); (Tropic.Step.cmp_link _ qq47 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq369) qq176 qq386 :) :);
     have qq391 := (fun (qq374 : Tropic.Good qq13 false false qq29) => have qq389 := (Tropic.Step.prod_right qq13 (Slot.t s) qq29 qq30 rfl qq374 :); (Tropic.Step.cmp_link _ qq47 _ _ qq384 qq388 qq389 :) :);
     have qq392 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq13 qq38 28 qq28 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 32 qq32 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 33 qq29 37 rfl rfl)
     (Tropic.Op.divRow qq13 qq28 qq221) qq391 :); have qq393 := (Tropic.Mag.plus _ _ _ _ qq373 _ (Tropic.Mag.ofUnit _ _ qq372 _ qq392) :); have qq394 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq372 _ qq371) _ qq393 :);
     have qq399 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq13 qq38 qq372 _ (@Tropic.Mag.ofMul qq13 qq38 _ _ qq209 qq29 _ (Tropic.spot_intro qq13 qq38 33 qq29 37 rfl rfl) qq30 _ (Tropic.spot_intro qq13 qq38 24 qq30 37 rfl rfl) rfl
     (@Tropic.Step.cmp_link qq13 qq47 _ qq30 qq384 qq388))) _ qq398 :); have qq418 := (fun (qq414 : Tropic.Good qq13 true true qq28) => have qq415 := (Tropic.Step.prod_sign qq13 qq28 qq32 qq29
     (Tropic.Op.divRow qq13 qq28 qq221) true false qq414 (Classical.byContradiction qq327) :); have qq416 := (Tropic.Step.prod_sign qq13 (Slot.t s) qq29 qq30 rfl false true (Classical.byContradiction qq257) qq415 :);
     (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction qq383) qq416 :) :); have qq420 := (fun (qq410 : ¬Tropic.Cmp qq13 qq47 qq28 qq31) => have qq411 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro qq13 qq38 26 qq31 37 rfl rfl) qq410 :); have qq412 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 26))) qq411 2 :); have qq413 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true qq28 _ qq317) _ (Tropic.Lin.plus _ _ _ _ _ qq412 _ qq322) :); (Tropic.Lin.finish qq13 qq38 true qq28 true (Tropic.Pack.spot (Nat.pow 37 28)) (Tropic.spot_intro qq13 qq38 28 qq28 37 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 25)) (Tropic.Pack.spot (Nat.pow 37 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 27)))) 2) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 28)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 27)) 2))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 37 26))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 25))) 2))) qq413 0 (@Tropic.checked qq13 qq38 _ 37 rfl rfl) qq418 :) :); have qq425 := (fun (qq421 : Tropic.Good qq13 false false qq28) =>
     have qq422 := (Tropic.Step.prod_left qq13 qq28 qq32 qq29 (Tropic.Op.divRow qq13 qq28 qq221) qq421 :); have qq423 := (Tropic.Step.prod_right qq13 (Slot.t s) qq29 qq30 rfl qq422 :);
     (Tropic.Step.cmp_link _ qq47 _ _ qq384 qq388 qq423 :) :); have qq426 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 28 qq28 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 26 qq31 37 rfl rfl)
     (Classical.byContradiction qq420) qq425 (Tropic.Mag.twoMark qq13 qq372) :); have qq428 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq13 qq38 qq372 _ (@Tropic.Mag.weak qq13 qq38 qq372 qq47 _ _ qq224 qq30 _
     (Tropic.spot_intro qq13 qq38 24 qq30 37 rfl rfl) qq384 qq388 (Tropic.Mag.twoMark qq13 qq372)) _ (@Tropic.Mag.weak qq13 qq38 qq372 qq47 qq23 _ (Tropic.spot_intro qq13 qq38 9 qq23 37 rfl rfl) qq8 _
     (Tropic.spot_intro qq13 qq38 45 qq8 37 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq369) qq176 (Tropic.Mag.twoMark qq13 qq372))) _ (Tropic.Mag.plus _ _ _ _ qq426 _ qq427) :); have qq429 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ qq394 _ qq399) _ (Tropic.Mag.plus _ _ _ _ qq409 _ qq428) :); have qq430 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) _ _
     (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) qq127 qq69 _ qq429 (@Tropic.checked qq13 qq38 _ 37 rfl rfl) :); have qq438 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq430 qq432) qq437 :);
     have qq445 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq438 qq440) qq444 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq445 qq447) :) :); have qq450 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro qq13 qq38 45 qq8 37 rfl rfl) qq449 :); have qq457 := (fun (qq454 : Tropic.Good qq13 true true qq23) => have qq455 := (Tropic.Step.sign_zero _ qq23 (Tropic.Op.maxX qq13 qq21 qq37) qq454 :);
     (Tropic.Step.cmp_link _ _ _ _ qq163 (Tropic.Step.cmp_link _ qq47 _ _ qq123 qq56) qq455 :) :); have qq459 := (fun (qq164 : ¬Tropic.Promo qq13 false qq23 qq17) => have qq451 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro qq13 qq38 0 qq17 37 rfl rfl) qq164 :); have qq452 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 45))) qq450 (Tropic.Pack.spot (Nat.pow 37 0)) qq451 :);
     have qq453 := (Tropic.Lin.plus _ _ _ _ _ qq174 _ (Tropic.Lin.plus _ _ _ _ _ qq368 _ qq452) :); (Tropic.Lin.finish qq13 qq38 true qq23 true (Tropic.Pack.spot (Nat.pow 37 9)) (Tropic.spot_intro qq13 qq38 9 qq23 37 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.Pack.spot (Nat.pow 37 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 9)) (Tropic.Pack.spot (Nat.pow 37 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 10)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 37 46)) (Tropic.Pack.spot (Nat.pow 37 47))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 31)) (Tropic.Pack.spot
     (Nat.pow 37 45))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.spot (Nat.pow 37 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 37 2)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 47))) (Tropic.Pack.spot (Nat.pow 37 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 46)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 31)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 45))) (Tropic.Pack.spot (Nat.pow 37 0))))) qq453 0 (@Tropic.checked qq13 qq38 _ 37 rfl rfl) qq457 :) :);
     have qq460 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq459) :); have qq461 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 0 qq17 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl)
     (@Iff.mp _ _ (@Iff.refl _) same) (Tropic.Step.cmp_link _ qq47 _ _ qq460 qq176) _ (@Tropic.Mag.plus qq13 qq38 qq24 _ (@Tropic.Mag.plus qq13 qq38 qq24 _ (@Tropic.Mag.strong qq13 qq38 qq24 qq24 qq18 _
     (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) qq9 _ (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) qq127 qq69) _ qq151) _ (@Tropic.Mag.plus qq13 qq38 qq24 _ (@Tropic.Mag.weak qq13 qq38 qq24 qq47 qq23 _
     (Tropic.spot_intro qq13 qq38 9 qq23 37 rfl rfl) qq17 _ (Tropic.spot_intro qq13 qq38 0 qq17 37 rfl rfl) qq460 qq176 (Tropic.Mag.twoMark qq13 qq24)) _ (@Tropic.Mag.weak qq13 qq38 qq24 qq47 qq15 _
     (Tropic.spot_intro qq13 qq38 3 qq15 37 rfl rfl) qq23 _ (Tropic.spot_intro qq13 qq38 9 qq23 37 rfl rfl) qq163 (Tropic.Step.cmp_link _ qq47 _ _ qq123 qq56) (Tropic.Mag.twoMark qq13 qq24)))) (@Tropic.checked qq13 qq38 _ 37 rfl rfl) :);
     (Tropic.Mag.finish _ _ qq461 :) :); have qq463 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq13 qq38 9 qq23 37 rfl rfl) qq462 :); have qq469 := (fun (qq130 : ¬Tropic.Promo qq13 true qq15 qq17) =>
     have qq464 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 0 qq17 37 rfl rfl) qq130 :); have qq465 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 9))) qq463 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 0))) qq464 :); have qq466 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 10)) qq162 _ qq465 :); (Tropic.Lin.finish qq13 qq38 true qq15 true (Tropic.Pack.spot (Nat.pow 37 3))
     (Tropic.spot_intro qq13 qq38 3 qq15 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 4)) (Tropic.Pack.spot (Nat.pow 37 5)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.Pack.spot (Nat.pow 37 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 9)) (Tropic.Pack.spot (Nat.pow 37 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.spot (Nat.pow 37 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 3)) (Tropic.Pack.spot
     (Nat.pow 37 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 10)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 37 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0)))))) (Tropic.Lin.plus _ _ _ _ _ qq157 _ qq466) 0 (@Tropic.checked qq13 qq38 _ 37 rfl rfl) qq467 :) :); have qq470 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction qq469) :); have qq471 := (Tropic.Step.cmp_link _ qq47 _ _ qq470 (Tropic.Step.cmp_link _ qq47 _ _ qq123 qq56) :); have qq472 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro qq13 qq38 0 qq17 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) same) qq471 _ (@Tropic.Mag.plus qq13 qq38 qq24 _ (@Tropic.Mag.strong qq13 qq38 qq24 qq24 qq18 _
     (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) qq9 _ (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) qq127 qq69) _ (@Tropic.Mag.plus qq13 qq38 qq24 _ qq151 _ (@Tropic.Mag.weak qq13 qq38 qq24 qq47 qq15 _
     (Tropic.spot_intro qq13 qq38 3 qq15 37 rfl rfl) qq17 _ (Tropic.spot_intro qq13 qq38 0 qq17 37 rfl rfl) qq470 (Tropic.Step.cmp_link _ qq47 _ _ qq123 qq56) (Tropic.Mag.twoMark qq13 qq24)))) (@Tropic.checked qq13 qq38 _ 37 rfl rfl) :);
     (Tropic.Mag.finish _ _ qq472 :) :); have qq474 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 6 qq19 37 rfl rfl) qq473 :); have qq479 := (fun (qq128 : ¬Tropic.Promo qq13 false qq20 qq14) =>
     have qq475 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 5 qq14 37 rfl rfl) qq128 :); have qq476 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6))) qq474 (Tropic.Pack.spot
     (Nat.pow 37 5)) qq475 :); have qq477 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq13 qq38 _ qq20 _ (@Tropic.Lin.rzNeg qq13 qq38 _ qq39)) _ qq476 :); (Tropic.Lin.finish qq13 qq38 true qq20 true (Tropic.Pack.spot (Nat.pow 37 4))
     (Tropic.spot_intro qq13 qq38 4 qq20 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 4)) (Tropic.Pack.spot (Nat.pow 37 5))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 37 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6))) (Tropic.Pack.spot (Nat.pow 37 5)))) qq477 0 (@Tropic.checked qq13 qq38 _ 37 rfl rfl) qq120 :) :); have qq480 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction qq479) :); have qq481 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 5 qq14 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) (@Scale.R.mod qq4 qq10)
     (Tropic.Step.cmp_link _ qq47 _ _ qq480 qq56) (Tropic.Mag.rootMark qq13 qq24) :); have qq485 := (fun (qq483 : Tropic.Cmp qq13 qq47 qq9 qq19) => have qq484 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) qq127 qq69 _ (@Tropic.Mag.plus qq13 qq38 qq24 _ (@Tropic.Mag.weak qq13 qq38 qq24 qq24 qq19 _
     (Tropic.spot_intro qq13 qq38 6 qq19 37 rfl rfl) qq18 _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) (@Scale.R.mod qq4 qq5) (@Tropic.Step.cmp_link qq13 qq47 qq9 qq19 qq483 (Tropic.Step.cmp_z _ _ _ _ qq127))
     (Tropic.Mag.rootMark qq13 qq24)) _ (@Tropic.Mag.weak qq13 qq38 qq24 qq47 qq9 _ (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) qq19 _ (Tropic.spot_intro qq13 qq38 6 qq19 37 rfl rfl) qq483 (Tropic.Step.cmp_z _ _ _ _ qq127)
     (Tropic.Mag.twoMark qq13 qq24))) (@Tropic.checked qq13 qq38 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ qq484 :) :); have qq486 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq13 qq38 6 qq19 37 rfl rfl) qq485 :);
     have qq487 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false qq9 _ qq136) (Tropic.Pack.spot (Nat.pow 37 6)) qq486 :); have qq490 := (fun (qq488 : Tropic.Cmp qq13 qq47 qq9 qq20) => have qq489 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) qq127 qq69 _ (@Tropic.Mag.plus qq13 qq38 qq24 _ qq481 _ (@Tropic.Mag.plus qq13 qq38 qq24 _ (@Tropic.Mag.weak qq13 qq38 qq24 qq47 qq20 _
     (Tropic.spot_intro qq13 qq38 4 qq20 37 rfl rfl) qq14 _ (Tropic.spot_intro qq13 qq38 5 qq14 37 rfl rfl) qq480 qq56 (Tropic.Mag.twoMark qq13 qq24)) _ (@Tropic.Mag.weak qq13 qq38 qq24 qq47 qq9 _
     (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) qq20 _ (Tropic.spot_intro qq13 qq38 4 qq20 37 rfl rfl) qq488 (Tropic.Step.cmp_z _ _ _ _ qq127) (Tropic.Mag.twoMark qq13 qq24)))) (@Tropic.checked qq13 qq38 _ 37 rfl rfl) :);
     (Tropic.Mag.finish _ _ qq489 :) :); have qq491 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro qq13 qq38 4 qq20 37 rfl rfl) qq490 :); have qq495 := (fun (qq482 : ¬Tropic.Cmp qq13 qq47 qq9 qq15) =>
     have qq492 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq13 qq38 3 qq15 37 rfl rfl) qq482 :); have qq493 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4))) qq491 (Tropic.Pack.spot
     (Nat.pow 37 3)) qq492 :); (Tropic.Lin.finish qq13 qq38 false qq9 false (Tropic.Pack.spot (Nat.pow 37 2)) (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 4)) (Tropic.Pack.spot (Nat.pow 37 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 3))
     (Tropic.Pack.spot (Nat.pow 37 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2)))))) (Tropic.Pack.spot (Nat.pow 37 6))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4))) (Tropic.Pack.spot (Nat.pow 37 3))))
     (Tropic.Lin.plus _ _ _ _ _ qq487 _ qq493) 0 (@Tropic.checked qq13 qq38 _ 37 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ qq127) :) :); have qq496 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) _ _
     (Tropic.spot_intro qq13 qq38 3 qq15 37 rfl rfl) (Classical.byContradiction qq495) (Tropic.Step.cmp_z _ _ _ _ qq127) (Tropic.Mag.twoMark qq13 qq24) :); have qq499 := (fun (qq46 : Tropic.Cmp qq13 qq47 qq15 qq20) =>
     have qq497 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq481 _ qq496) _ (@Tropic.Mag.plus qq13 qq38 qq24 _ (@Tropic.Mag.weak qq13 qq38 qq24 qq47 qq20 _ (Tropic.spot_intro qq13 qq38 4 qq20 37 rfl rfl) qq14 _
     (Tropic.spot_intro qq13 qq38 5 qq14 37 rfl rfl) qq480 qq56 (Tropic.Mag.twoMark qq13 qq24)) _ (@Tropic.Mag.weak qq13 qq38 qq24 qq47 qq15 _ (Tropic.spot_intro qq13 qq38 3 qq15 37 rfl rfl) qq20 _
     (Tropic.spot_intro qq13 qq38 4 qq20 37 rfl rfl) qq46 (Tropic.Step.cmp_link _ qq47 _ _ qq123 qq56) (Tropic.Mag.twoMark qq13 qq24))) :); have qq498 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) _ _
     (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) qq127 qq69 _ qq497 (@Tropic.checked qq13 qq38 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ qq498 :) :); have qq500 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro qq13 qq38 4 qq20 37 rfl rfl) qq499 :); have qq501 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq15 _ qq45) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4))) qq500 :); have qq505 := (fun
     (qq502 : Tropic.Promo qq13 false qq15 qq22) => have qq503 := (Tropic.Step.cmp_link _ qq47 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq502) (Tropic.Step.cmp_link _ qq47 _ _ qq123 qq56) :); have qq504 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro qq13 qq38 10 qq22 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) gap) qq503 _ (@Tropic.Mag.plus qq13 qq38 _ _ (@Tropic.Mag.strong qq13 qq38 _ qq24 qq18 _
     (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) qq9 _ (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) qq127 qq69) _ (@Tropic.Mag.plus qq13 qq38 _ _ (@Tropic.Mag.weak qq13 qq38 _ qq47 qq9 _
     (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) qq15 _ (Tropic.spot_intro qq13 qq38 3 qq15 37 rfl rfl) (Classical.byContradiction qq495) (Tropic.Step.cmp_z _ _ _ _ qq127) (Tropic.Mag.twoMark qq13 (Slack 600000000))) _
     (@Tropic.Mag.weak qq13 qq38 _ qq47 qq15 _ (Tropic.spot_intro qq13 qq38 3 qq15 37 rfl rfl) qq22 _ (Tropic.spot_intro qq13 qq38 10 qq22 37 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq502) (Tropic.Step.cmp_link _ qq47 _ _ qq123 qq56)
     (Tropic.Mag.twoMark qq13 (Slack 600000000))))) (@Tropic.checked qq13 qq38 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ qq504 :) :); have qq506 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 10 qq22 37 rfl rfl) qq505 :);
     have qq669 := (fun (qq507 : Tropic.Cmp qq13 qq47 qq15 qq23) => have qq515 := (Tropic.Step.cmp_link _ _ _ _ qq507 (Tropic.Step.cmp_link _ qq47 _ _ qq123 qq56) :); have qq516 := (Tropic.Step.of_zero _ (Tropic.Op.sub qq13 qq22 qq37) true
     (Tropic.Op.maxComp qq13 qq21 qq37 qq515) :); have qq581 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 3 qq15 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 9 qq23 37 rfl rfl) qq507
     (Tropic.Step.cmp_link _ qq47 _ _ qq123 qq56) (Tropic.Mag.twoMark qq13 qq182) :); have qq588 := (fun (qq517 : Tropic.Promo qq13 true qq23 qq6) => have qq518 := (Tropic.Step.cmp_link _ qq47 _ _
     (Tropic.Step.promo_cmp _ _ _ _ qq517) qq515 :); have qq519 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq13 qq38 29 y 37 rfl rfl) _ _ qq179 _ _ (Tropic.spot_intro qq13 qq38 31 qq6 37 rfl rfl) rfl qq518 :); have qq523 := (fun
     (qq520 : Tropic.Good qq13 false false (Slot.nu s)) => have qq521 := (Tropic.Step.prod_right qq13 y (Slot.nu s) qq6 rfl qq520 :); (Tropic.Step.cmp_link _ qq47 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq517) qq515 qq521 :) :);
     have qq524 := (Tropic.Step.prod_nz qq13 (Slot.t s) (Slot.nu s) qq25 rfl qq212 qq523 :); have qq525 := (Tropic.Mag.ofMul _ _ _ _ qq209 _ _ qq179 _ _ (Tropic.spot_intro qq13 qq38 16 qq25 37 rfl rfl) rfl qq524 :);
     have qq526 := (Tropic.Mag.ofUnit _ _ qq182 _ (Tropic.Mag.negUnit _ _ _ qq525) :); have qq527 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq182 _ qq519) _ (Tropic.Mag.plus _ _ _ _ qq208 _ qq526) :); have qq541 := (fun
     (qq539 : ¬Tropic.Good qq13 true false (Slot.nu s)) => have qq540 := (Tropic.Step.prod_sign qq13 y (Slot.nu s) qq6 rfl false true (@And.left _ _ (@And.left _ _ hy)) (Tropic.Step.sign_cover _ _ qq539) :);
     (Tropic.Step.promo_sign _ _ _ _ qq517 qq540 :) :); have qq542 := (Tropic.Step.prod_sign qq13 (Slot.t s) (Slot.nu s) qq25 rfl false false (Classical.byContradiction qq257) (Classical.byContradiction qq541) :); have qq544 := (fun
     (qq538 : Tropic.Good qq13 true true qq25) => Tropic.Step.prod_nz qq13 (Slot.t s) (Slot.nu s) qq25 rfl qq212 qq523 (Tropic.Step.sign_zero _ _ qq542 qq538) :); have qq546 := (fun (qq534 : ¬Tropic.Cmp qq13 qq47 qq25 (Slot.self s)) =>
     have qq535 := (Tropic.Lin.ofSmall _ _ true _ true _ _ qq224 qq534 :); have qq536 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 18))) qq535 2 :); have qq537 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true qq25 _ qq247) _ (Tropic.Lin.plus _ _ _ _ _ qq536 _ qq252) :); (Tropic.Lin.finish qq13 qq38 true qq25 true (Tropic.Pack.spot (Nat.pow 37 16)) (Tropic.spot_intro qq13 qq38 16 qq25 37 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 15)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 16)) 1))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 37 17)) (Tropic.Pack.spot (Nat.pow 37 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 18))) 2)
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 17))) 2))) qq537 0 (@Tropic.checked qq13 qq38 _ 37 rfl rfl) qq544 :) :); have qq547 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq546) qq524 :);
     have qq550 := (fun (qq548 : ¬Tropic.Good qq13 true false (Slot.self s)) => Tropic.Lin.finish qq13 qq38 true (Slot.self s) false (Tropic.Pack.spot (Nat.pow 37 18)) qq224 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 15)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 16)) 1))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 17))
     (Tropic.Pack.spot (Nat.pow 37 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15)))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 16)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 17))) 2)))
     (@Tropic.Lin.plus qq13 qq38 _ _ _ (@Tropic.Lin.ofZero qq13 qq38 _ _ _ qq247) _ (@Tropic.Lin.plus qq13 qq38 _ _ _ (@Tropic.Lin.ofGood qq13 qq38 _ _ _ qq25 _ (Tropic.spot_intro qq13 qq38 16 qq25 37 rfl rfl) qq542) _ qq273)) 1
     (@Tropic.checked qq13 qq38 _ 37 rfl rfl) qq548 :); have qq551 := (Tropic.Step.prod_sign qq13 qq7 (Slot.self s) qq8 rfl false false (Classical.byContradiction qq269) (Classical.byContradiction qq550) :); have qq554 := (fun
     (qq533 : Tropic.Good qq13 true true (Slot.self s)) => have qq552 := (Tropic.Step.prod_sign qq13 qq7 (Slot.self s) qq8 rfl false true (Classical.byContradiction qq269) qq533 :); (Tropic.Step.prod_nz qq13 qq7 (Slot.self s) qq8 rfl
     (Tropic.Step.cmp_link _ qq47 _ _ qq241 qq204) qq547 (Tropic.Step.sign_zero _ _ qq551 qq552) :) :); have qq556 := (fun (qq529 : ¬Tropic.Promo qq13 true (Slot.self s) qq30) => have qq530 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro qq13 qq38 24 qq30 37 rfl rfl) qq529 :); have qq531 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 24))) qq530 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 23))) qq228 :);
     have qq532 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq13 qq38 _ _ _ (@Tropic.Lin.radd qq13 qq38 _ _ qq226 qq30 _ (Tropic.spot_intro qq13 qq38 24 qq30 37 rfl rfl) _ _ qq224 (@Tropic.Op.subRow qq13 _ qq30))) _ qq531 :);
     (Tropic.Lin.finish qq13 qq38 true (Slot.self s) true (Tropic.Pack.spot (Nat.pow 37 18)) qq224 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 23)) (Tropic.Pack.spot (Nat.pow 37 24)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 18)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 23))))) qq532 0
     (@Tropic.checked qq13 qq38 _ 37 rfl rfl) qq554 :) :); have qq557 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq556) :); have qq560 := (fun (qq528 : Tropic.Good qq13 false false qq29) =>
     have qq558 := (Tropic.Step.prod_right qq13 (Slot.t s) qq29 qq30 rfl qq528 :); (Tropic.Step.cmp_link _ qq47 _ _ qq557 qq547 qq558 :) :); have qq561 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq13 qq38 28 qq28 37 rfl rfl) _ _
     (Tropic.spot_intro qq13 qq38 32 qq32 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 33 qq29 37 rfl rfl) (Tropic.Op.divRow qq13 qq28 qq221) qq560 :); have qq562 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq182 _ qq561) _
     (@Tropic.Mag.ofUnit qq13 qq38 qq182 _ (@Tropic.Mag.ofMul qq13 qq38 _ _ qq209 qq29 _ (Tropic.spot_intro qq13 qq38 33 qq29 37 rfl rfl) qq30 _ (Tropic.spot_intro qq13 qq38 24 qq30 37 rfl rfl) rfl
     (@Tropic.Step.cmp_link qq13 qq47 _ qq30 qq557 qq547))) :); have qq563 := (Tropic.Mag.plus _ _ _ _ qq527 _ (Tropic.Mag.plus _ _ _ _ qq562 _ qq293) :); have qq572 := (fun (qq568 : Tropic.Good qq13 true true qq28) =>
     have qq569 := (Tropic.Step.prod_sign qq13 qq28 qq32 qq29 (Tropic.Op.divRow qq13 qq28 qq221) true false qq568 (Classical.byContradiction qq327) :); have qq570 := (Tropic.Step.prod_sign qq13 (Slot.t s) qq29 qq30 rfl false true
     (Classical.byContradiction qq257) qq569 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction qq556) qq570 :) :); have qq574 := (fun (qq564 : ¬Tropic.Cmp qq13 qq47 qq28 qq31) =>
     have qq565 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq13 qq38 26 qq31 37 rfl rfl) qq564 :); have qq566 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 26))) qq565 2 :);
     have qq567 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq28 _ qq317) _ (Tropic.Lin.plus _ _ _ _ _ qq566 _ qq322) :); (Tropic.Lin.finish qq13 qq38 true qq28 true (Tropic.Pack.spot (Nat.pow 37 28))
     (Tropic.spot_intro qq13 qq38 28 qq28 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 25)) (Tropic.Pack.spot (Nat.pow 37 26))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 27)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 28)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 27)) 2))))) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 26))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 25))) 2))) qq567 0 (@Tropic.checked qq13 qq38 _ 37 rfl rfl) qq572 :) :); have qq579 := (fun
     (qq575 : Tropic.Good qq13 false false qq28) => have qq576 := (Tropic.Step.prod_left qq13 qq28 qq32 qq29 (Tropic.Op.divRow qq13 qq28 qq221) qq575 :); have qq577 := (Tropic.Step.prod_right qq13 (Slot.t s) qq29 qq30 rfl qq576 :);
     (Tropic.Step.cmp_link _ qq47 _ _ qq557 qq547 qq577 :) :); have qq580 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 28 qq28 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 26 qq31 37 rfl rfl)
     (Classical.byContradiction qq574) qq579 (Tropic.Mag.twoMark qq13 qq182) :); have qq582 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq13 qq38 qq182 _ (@Tropic.Mag.weak qq13 qq38 qq182 qq47 _ _ qq224 qq30 _
     (Tropic.spot_intro qq13 qq38 24 qq30 37 rfl rfl) qq557 qq547 (Tropic.Mag.twoMark qq13 qq182)) _ (@Tropic.Mag.weak qq13 qq38 qq182 qq47 qq23 _ (Tropic.spot_intro qq13 qq38 9 qq23 37 rfl rfl) qq6 _
     (Tropic.spot_intro qq13 qq38 31 qq6 37 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq517) qq515 (Tropic.Mag.twoMark qq13 qq182))) _ (Tropic.Mag.plus _ _ _ _ qq580 _ qq581) :); have qq583 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus qq13 qq38 qq182 _ (@Tropic.Mag.weak qq13 qq38 qq182 qq47 qq9 _ (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) qq15 _ (Tropic.spot_intro qq13 qq38 3 qq15 37 rfl rfl) (Classical.byContradiction qq495)
     (Tropic.Step.cmp_z _ _ _ _ qq127) (Tropic.Mag.twoMark qq13 qq182)) _ (@Tropic.Mag.plus qq13 qq38 qq182 _ (@Tropic.Mag.weak qq13 qq38 qq182 qq47 qq25 _ (Tropic.spot_intro qq13 qq38 16 qq25 37 rfl rfl) _ _ qq224
     (Classical.byContradiction qq546) qq524 (Tropic.Mag.twoMark qq13 qq182)) _ qq312)) _ qq582 :); have qq584 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) _ _
     (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) qq127 qq69 _ (Tropic.Mag.plus _ _ _ _ qq563 _ qq583) (@Tropic.checked qq13 qq38 _ 37 rfl rfl) :); have qq585 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ qq584 qq345) qq351 :); have qq586 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq585 qq354) qq360 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq586 qq364) :) :);
     have qq589 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 31 qq6 37 rfl rfl) qq588 :); have qq590 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 46)))
     (Tropic.Lin.ofGood _ _ _ qq23 _ _ _ qq175 qq516) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 31))) qq589 :); have qq633 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 3 qq15 37 rfl rfl) _ _
     (Tropic.spot_intro qq13 qq38 9 qq23 37 rfl rfl) qq507 (Tropic.Step.cmp_link _ qq47 _ _ qq123 qq56) (Tropic.Mag.twoMark qq13 qq372) :); have qq641 := (fun (qq591 : Tropic.Promo qq13 true qq23 qq8) =>
     have qq592 := (Tropic.Step.cmp_link _ qq47 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq591) qq515 :); have qq593 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq13 qq38 20 qq7 37 rfl rfl) _ _ qq224 _ _
     (Tropic.spot_intro qq13 qq38 45 qq8 37 rfl rfl) rfl qq592 :); have qq601 := (fun (qq599 : Tropic.Good qq13 true true (Slot.self s)) => have qq600 := (Tropic.Step.prod_sign qq13 qq7 (Slot.self s) qq8 rfl false true
     (Classical.byContradiction qq269) qq599 :); (Tropic.Step.promo_sign _ _ _ _ qq591 qq600 :) :); have qq603 := (fun (qq595 : ¬Tropic.Promo qq13 true (Slot.self s) qq30) => have qq596 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro qq13 qq38 24 qq30 37 rfl rfl) qq595 :); have qq597 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 24))) qq596 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 23))) qq228 :);
     have qq598 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq13 qq38 _ _ _ (@Tropic.Lin.radd qq13 qq38 _ _ qq226 qq30 _ (Tropic.spot_intro qq13 qq38 24 qq30 37 rfl rfl) _ _ qq224 (@Tropic.Op.subRow qq13 _ qq30))) _ qq597 :);
     (Tropic.Lin.finish qq13 qq38 true (Slot.self s) true (Tropic.Pack.spot (Nat.pow 37 18)) qq224 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 23)) (Tropic.Pack.spot (Nat.pow 37 24)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 18)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 23))))) qq598 0
     (@Tropic.checked qq13 qq38 _ 37 rfl rfl) qq601 :) :); have qq604 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq603) :); have qq608 := (fun (qq605 : Tropic.Good qq13 false false (Slot.self s)) =>
     have qq606 := (Tropic.Step.prod_right qq13 qq7 (Slot.self s) qq8 rfl qq605 :); (Tropic.Step.cmp_link _ qq47 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq591) qq515 qq606 :) :); have qq611 := (fun (qq594 : Tropic.Good qq13 false false qq29) =>
     have qq609 := (Tropic.Step.prod_right qq13 (Slot.t s) qq29 qq30 rfl qq594 :); (Tropic.Step.cmp_link _ qq47 _ _ qq604 qq608 qq609 :) :); have qq612 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq13 qq38 28 qq28 37 rfl rfl) _ _
     (Tropic.spot_intro qq13 qq38 32 qq32 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 33 qq29 37 rfl rfl) (Tropic.Op.divRow qq13 qq28 qq221) qq611 :); have qq613 := (Tropic.Mag.plus _ _ _ _ qq373 _ (Tropic.Mag.ofUnit _ _ qq372 _ qq612) :);
     have qq614 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq372 _ qq593) _ qq613 :); have qq615 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq13 qq38 qq372 _ (@Tropic.Mag.ofMul qq13 qq38 _ _ qq209 qq29 _
     (Tropic.spot_intro qq13 qq38 33 qq29 37 rfl rfl) qq30 _ (Tropic.spot_intro qq13 qq38 24 qq30 37 rfl rfl) rfl (@Tropic.Step.cmp_link qq13 qq47 _ qq30 qq604 qq608))) _ qq398 :); have qq624 := (fun
     (qq620 : Tropic.Good qq13 true true qq28) => have qq621 := (Tropic.Step.prod_sign qq13 qq28 qq32 qq29 (Tropic.Op.divRow qq13 qq28 qq221) true false qq620 (Classical.byContradiction qq327) :); have qq622 := (Tropic.Step.prod_sign qq13
     (Slot.t s) qq29 qq30 rfl false true (Classical.byContradiction qq257) qq621 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction qq603) qq622 :) :); have qq626 := (fun (qq616 : ¬Tropic.Cmp qq13 qq47 qq28 qq31) =>
     have qq617 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq13 qq38 26 qq31 37 rfl rfl) qq616 :); have qq618 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 26))) qq617 2 :);
     have qq619 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq28 _ qq317) _ (Tropic.Lin.plus _ _ _ _ _ qq618 _ qq322) :); (Tropic.Lin.finish qq13 qq38 true qq28 true (Tropic.Pack.spot (Nat.pow 37 28))
     (Tropic.spot_intro qq13 qq38 28 qq28 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 25)) (Tropic.Pack.spot (Nat.pow 37 26))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 27)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 28)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 27)) 2))))) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 26))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 25))) 2))) qq619 0 (@Tropic.checked qq13 qq38 _ 37 rfl rfl) qq624 :) :); have qq631 := (fun
     (qq627 : Tropic.Good qq13 false false qq28) => have qq628 := (Tropic.Step.prod_left qq13 qq28 qq32 qq29 (Tropic.Op.divRow qq13 qq28 qq221) qq627 :); have qq629 := (Tropic.Step.prod_right qq13 (Slot.t s) qq29 qq30 rfl qq628 :);
     (Tropic.Step.cmp_link _ qq47 _ _ qq604 qq608 qq629 :) :); have qq632 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 28 qq28 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 26 qq31 37 rfl rfl)
     (Classical.byContradiction qq626) qq631 (Tropic.Mag.twoMark qq13 qq372) :); have qq634 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq13 qq38 qq372 _ (@Tropic.Mag.weak qq13 qq38 qq372 qq47 _ _ qq224 qq30 _
     (Tropic.spot_intro qq13 qq38 24 qq30 37 rfl rfl) qq604 qq608 (Tropic.Mag.twoMark qq13 qq372)) _ (@Tropic.Mag.weak qq13 qq38 qq372 qq47 qq23 _ (Tropic.spot_intro qq13 qq38 9 qq23 37 rfl rfl) qq8 _
     (Tropic.spot_intro qq13 qq38 45 qq8 37 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq591) qq515 (Tropic.Mag.twoMark qq13 qq372))) _ (Tropic.Mag.plus _ _ _ _ qq632 _ qq633) :); have qq635 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus qq13 qq38 qq372 _ (@Tropic.Mag.weak qq13 qq38 qq372 qq47 qq9 _ (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) qq15 _ (Tropic.spot_intro qq13 qq38 3 qq15 37 rfl rfl) (Classical.byContradiction qq495)
     (Tropic.Step.cmp_z _ _ _ _ qq127) (Tropic.Mag.twoMark qq13 qq372)) _ (Tropic.Mag.plus _ _ _ _ qq401 _ qq408)) _ qq634 :); have qq636 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq614 _ qq615) _ qq635 :);
     have qq637 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) qq127 qq69 _ qq636 (@Tropic.checked qq13 qq38 _ 37 rfl rfl) :);
     have qq638 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq637 qq432) qq437 :); have qq639 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq638 qq440) qq444 :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ qq639 qq447) :) :); have qq642 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 45 qq8 37 rfl rfl) qq641 :); have qq649 := (fun (qq646 : Tropic.Good qq13 true true qq23) =>
     have qq647 := (Tropic.Step.sign_zero _ qq23 (Tropic.Op.maxX qq13 qq21 qq37) qq646 :); (Tropic.Step.cmp_link _ _ _ _ qq507 (Tropic.Step.cmp_link _ qq47 _ _ qq123 qq56) qq647 :) :); have qq654 := (fun
     (qq510 : Tropic.Good qq13 false false qq19) => have qq512 := (Tropic.Lin.ofGood _ _ _ qq23 _ _ _ (Tropic.spot_intro qq13 qq38 6 qq19 37 rfl rfl) (Tropic.Step.of_zero qq13 qq19 false qq510) :); have qq513 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 47))) qq168 (Tropic.Pack.spot (Nat.pow 37 6)) qq512 :); have qq514 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq23 _ qq166) _ qq513 :); have qq651 := (fun
     (qq511 : ¬Tropic.Promo qq13 false qq23 qq17) => have qq643 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 0 qq17 37 rfl rfl) qq511 :); have qq644 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 37 45))) qq642 (Tropic.Pack.spot (Nat.pow 37 0)) qq643 :); have qq645 := (Tropic.Lin.plus _ _ _ _ _ qq514 _ (Tropic.Lin.plus _ _ _ _ _ qq590 _ qq644) :); (Tropic.Lin.finish qq13 qq38 true qq23 true (Tropic.Pack.spot
     (Nat.pow 37 9)) (Tropic.spot_intro qq13 qq38 9 qq23 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.Pack.spot
     (Nat.pow 37 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 9)) (Tropic.Pack.spot (Nat.pow 37 7))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 37 10)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 46)) (Tropic.Pack.spot (Nat.pow 37 47))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 10)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 31)) (Tropic.Pack.spot (Nat.pow 37 45))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 37 0)) (Tropic.Pack.spot (Nat.pow 37 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 47))) (Tropic.Pack.spot (Nat.pow 37 6)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 46))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 31)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 45))) (Tropic.Pack.spot
     (Nat.pow 37 0))))) qq645 0 (@Tropic.checked qq13 qq38 _ 37 rfl rfl) qq649 :) :); have qq652 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq651) :); have qq653 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro qq13 qq38 0 qq17 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) same) (Tropic.Step.cmp_link _ qq47 _ _ qq652 qq515) _ (@Tropic.Mag.plus qq13 qq38 qq24 _
     (@Tropic.Mag.plus qq13 qq38 qq24 _ (@Tropic.Mag.strong qq13 qq38 qq24 qq24 qq18 _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) qq9 _ (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) qq127 qq69) _ qq496) _
     (@Tropic.Mag.plus qq13 qq38 qq24 _ (@Tropic.Mag.weak qq13 qq38 qq24 qq47 qq23 _ (Tropic.spot_intro qq13 qq38 9 qq23 37 rfl rfl) qq17 _ (Tropic.spot_intro qq13 qq38 0 qq17 37 rfl rfl) qq652 qq515 (Tropic.Mag.twoMark qq13 qq24)) _
     (@Tropic.Mag.weak qq13 qq38 qq24 qq47 qq15 _ (Tropic.spot_intro qq13 qq38 3 qq15 37 rfl rfl) qq23 _ (Tropic.spot_intro qq13 qq38 9 qq23 37 rfl rfl) qq507 (Tropic.Step.cmp_link _ qq47 _ _ qq123 qq56) (Tropic.Mag.twoMark qq13 qq24))))
     (@Tropic.checked qq13 qq38 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ qq653 :) :); have qq655 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 6 qq19 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl)
     (@Scale.R.mod qq4 qq5) qq654 (Tropic.Mag.rootMark qq13 qq24) :); have qq658 := (fun (qq509 : Tropic.Cmp qq13 qq47 qq23 qq19) => have qq656 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq655 _ qq496) _
     (@Tropic.Mag.plus qq13 qq38 qq24 _ (@Tropic.Mag.weak qq13 qq38 qq24 qq47 qq15 _ (Tropic.spot_intro qq13 qq38 3 qq15 37 rfl rfl) qq23 _ (Tropic.spot_intro qq13 qq38 9 qq23 37 rfl rfl) qq507 (Tropic.Step.cmp_link _ qq47 _ _ qq123 qq56)
     (Tropic.Mag.twoMark qq13 qq24)) _ (@Tropic.Mag.weak qq13 qq38 qq24 qq47 qq23 _ (Tropic.spot_intro qq13 qq38 9 qq23 37 rfl rfl) qq19 _ (Tropic.spot_intro qq13 qq38 6 qq19 37 rfl rfl) qq509 qq515 (Tropic.Mag.twoMark qq13 qq24))) :);
     have qq657 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) qq127 qq69 _ qq656 (@Tropic.checked qq13 qq38 _ 37 rfl rfl) :);
     (Tropic.Mag.finish _ _ qq657 :) :); have qq659 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro qq13 qq38 6 qq19 37 rfl rfl) qq658 :); have qq660 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 37 47))) qq168 (Tropic.Pack.spot (Nat.pow 37 6)) qq659 :); have qq661 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq23 _ qq166) _ qq660 :); have qq666 := (fun (qq508 : ¬Tropic.Promo qq13 false qq23 qq17) =>
     have qq662 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 0 qq17 37 rfl rfl) qq508 :); have qq663 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 45))) qq642 (Tropic.Pack.spot
     (Nat.pow 37 0)) qq662 :); have qq664 := (Tropic.Lin.plus _ _ _ _ _ qq661 _ (Tropic.Lin.plus _ _ _ _ _ qq590 _ qq663) :); (Tropic.Lin.finish qq13 qq38 true qq23 true (Tropic.Pack.spot (Nat.pow 37 9))
     (Tropic.spot_intro qq13 qq38 9 qq23 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.Pack.spot (Nat.pow 37 8)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 9)) (Tropic.Pack.spot (Nat.pow 37 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 10))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 46)) (Tropic.Pack.spot (Nat.pow 37 47))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 37 31)) (Tropic.Pack.spot (Nat.pow 37 45))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.spot
     (Nat.pow 37 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 47))) (Tropic.Pack.spot (Nat.pow 37 6)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 46))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 31)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 45))) (Tropic.Pack.spot (Nat.pow 37 0))))) qq664 0
     (@Tropic.checked qq13 qq38 _ 37 rfl rfl) qq649 :) :); have qq667 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq666) :); have qq668 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 0 qq17 37 rfl rfl) _ _
     (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) same) (Tropic.Step.cmp_link _ qq47 _ _ qq667 qq515) _ (@Tropic.Mag.plus qq13 qq38 qq24 _ (@Tropic.Mag.plus qq13 qq38 qq24 _
     (@Tropic.Mag.strong qq13 qq38 qq24 qq24 qq18 _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) qq9 _ (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) qq127 qq69) _ qq496) _ (@Tropic.Mag.plus qq13 qq38 qq24 _
     (@Tropic.Mag.weak qq13 qq38 qq24 qq47 qq23 _ (Tropic.spot_intro qq13 qq38 9 qq23 37 rfl rfl) qq17 _ (Tropic.spot_intro qq13 qq38 0 qq17 37 rfl rfl) qq667 qq515 (Tropic.Mag.twoMark qq13 qq24)) _
     (@Tropic.Mag.weak qq13 qq38 qq24 qq47 qq15 _ (Tropic.spot_intro qq13 qq38 3 qq15 37 rfl rfl) qq23 _ (Tropic.spot_intro qq13 qq38 9 qq23 37 rfl rfl) qq507 (Tropic.Step.cmp_link _ qq47 _ _ qq123 qq56) (Tropic.Mag.twoMark qq13 qq24))))
     (@Tropic.checked qq13 qq38 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ qq668 :) :); have qq670 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq13 qq38 9 qq23 37 rfl rfl) qq669 :); have qq675 := (fun
     (qq11 : ¬Tropic.Promo qq13 true qq15 qq17) => have qq671 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 0 qq17 37 rfl rfl) qq11 :); have qq672 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 37 9))) qq670 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0))) qq671 :); have qq673 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 10)) qq506 _ qq672 :); (Tropic.Lin.finish qq13 qq38 true qq15 true
     (Tropic.Pack.spot (Nat.pow 37 3)) (@Tropic.spot_intro qq13 _ 3 qq15 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 4))
     (Tropic.Pack.spot (Nat.pow 37 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.Pack.spot (Nat.pow 37 8))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 9)) (Tropic.Pack.spot (Nat.pow 37 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 10)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.spot (Nat.pow 37 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 37 3)) (Tropic.Pack.spot (Nat.pow 37 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 10)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0)))))) (Tropic.Lin.plus _ _ _ _ _ qq501 _ qq673) 0 (@Tropic.checked qq13 qq38 _ 37 rfl rfl) qq467 :) :);
     have qq676 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq675) :); have qq677 := (Tropic.Step.cmp_link _ qq47 _ _ qq676 (Tropic.Step.cmp_link _ qq47 _ _ qq123 qq56) :); have qq679 := (Tropic.Mag.strong _ _ qq24 _ _ _
     (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) qq127 qq69 :); have qq680 := (Tropic.Mag.plus _ _ _ _ qq679 _ (@Tropic.Mag.plus qq13 qq38 qq24 _ qq496 _
     (@Tropic.Mag.weak qq13 qq38 qq24 qq47 qq15 _ (Tropic.spot_intro qq13 qq38 3 qq15 37 rfl rfl) qq17 _ (Tropic.spot_intro qq13 qq38 0 qq17 37 rfl rfl) qq676 (Tropic.Step.cmp_link _ qq47 _ _ qq123 qq56) (Tropic.Mag.twoMark qq13 qq24))) :);
     have qq682 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 0 qq17 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) qq678 qq677 _ qq680 qq681 :); (Tropic.Mag.finish _ _ qq682 :)
   exact Classical.byContradiction qq683)

/-- After coarsening: recover `PricePage` from net prices. -/
theorem upgrade : Upgrade z := by
  intro q n sale
  constructor
  · intro s x hs hx
    rw [← z.ht_MM_zero hs x]
    exact z.worth G sharp r unit n sale hs hx hx (.inl rfl)
  · intro s x y A hs hx hy d a k
    exact z.worth G sharp r unit n sale hs hx hy (.inr ⟨A,rfl,d,a,k⟩)

end Plates

end OAI.NumberTheory.RankCircuits.Square
