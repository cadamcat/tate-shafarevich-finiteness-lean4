-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Geo.Base
public import OAI.NumberTheory.EllipticRank.Geo.Envelope

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq

/-- Input to Geo. -/
def Large (L : ℝˢ) : Prop := 0 < L ∧ 1 ≺ₐ[Ej 4] L ∧ hlog L ≺ (n : ℝˢ)

theorem large_Ej (j : ℕ) (h : 4 < j) : Large (Ej j) := by
  refine ⟨by (set_option backward.isDefEq.respectTransparency false in
              have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
              let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
              let q4 := Q 510000000
              have q5 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (Ej 0) (Ej j)) fun h => Ej j) (Tropic.fork q3 2 (fun h => Ej 0) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3
                (Ej 0) q4) fun h => q4)) }) 0 (Tropic.Op.sub q3 (Ej 0) (Ej j)) 11 rfl rfl
              have q6 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (Ej 0) (Ej j)) fun h => Ej j) (Tropic.fork q3 2 (fun h => Ej 0) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3
                (Ej 0) q4) fun h => q4)) }) 1 (Ej j) 11 rfl rfl
              have q7 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (Ej 0) (Ej j)) fun h => Ej j) (Tropic.fork q3 2 (fun h => Ej 0) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3
                (Ej 0) q4) fun h => q4)) }) 2 (Ej 0) 11 rfl rfl
              have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (Tropic.Op.subRow q3 (Ej 0) (Ej j))
              have q9 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 3 _ 11 rfl rfl) q4 _ (@Tropic.spot_intro q3 _ 4 q4 11 rfl rfl) _ _ q7 (@Tropic.Op.subRow q3 _ q4))
              have q10 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q8 _ q9)
              have q15 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 (Ej 0) (Ej j))) (Tropic.Op.leSub q3 (Ej 0) (Ej j)) (@And.left _ _ (@Ej_trigger j))
              have q16 := @Iff.mp _ (Tropic.Good q3 false false (Tropic.Op.sub q3 (Ej 0) q4)) (Tropic.Op.eqSub q3 (Ej 0) q4) (And.left (And.right (Ej_trigger 0)))
              have q17 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (Ej 0) (Ej j)) fun h => Ej j) (Tropic.fork q3 2 (fun h => Ej 0) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3
                (Ej 0) q4) fun h => q4)) }) 3 (Tropic.Op.sub q3 (Ej 0) q4) 11 rfl rfl
              have q18 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ q17 (Tropic.Step.of_zero _ _ false q16)
              have q19 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q5 q15) (Tropic.Pack.spot (Nat.pow 11 3)) q18
              have q21 := fun (q1 : ¬0 < Ej j) => have q12 := (fun (q11 : ¬Tropic.Good q3 true true (Ej j)) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q3 _ _) q11) :); have q13 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q6
                (Classical.byContradiction q12) :); have q14 := (Tropic.Lin.plus _ _ _ _ _ q10 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q13 :);
                (Tropic.Lin.finish q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (Ej 0) (Ej j)) fun h => Ej j) (Tropic.fork q3 2 (fun h => Ej 0) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3
                   (Ej 0) q4) fun h => q4)) }) true q4 true (Tropic.Pack.spot (Nat.pow 11 4)) (@Tropic.spot_intro _ _ 4 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                   (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3))
                   (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))
                   (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Lin.plus _ _ _ _ _ q14 _ q19) 0 (@Tropic.checked q3 _ _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q3 _ q4) (@And.left _ _ (@Q_large _))) :)
              exact Classical.byContradiction q21), Ej_gap h, ?_⟩
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := hlog (Ej j)
   let q4 : (Hy ℝ) := hnatCast n
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   let q8 := Tropic.Step.two q7
   let q9 : (Hy ℝ) := hnatCast (Ejbits j)
   let q11 := Tropic.Step.one q7
   have q13 := fun (q10 : Tropic.Good q7 false false q11) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q10)
   let q14 := Q 510000000
   let q15 := hlog q14
   let q16 : (Hy ℝ) := hnatCast (Qbits 510000000)
   let q17 := Tropic.Step.cost q7 q16
   let q18 : (Tropic.Basis q7) := { base := 8388613, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => Tropic.Op.sub q7 q3 q9) fun h => q9) (Tropic.fork q7 2 (fun h => q3) (Tropic.fork q7 3 (fun h =>
                                      q17) fun h => q16))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => Tropic.Step.cost q7 q15) fun h => q15) (Tropic.fork q7 7 (fun h => q11) (Tropic.fork q7 8 (fun h => q14) fun h => q4))))
                                      (Tropic.fork q7 14 (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => q4 ^ 1048576) fun h => Q 0) (Tropic.fork q7 12 (fun h => Tropic.Step.cost q7 (Q 0)) (Tropic.fork q7 13 (fun h => 2 * q3) fun h =>
     Tropic.Op.sub q7 q9 (2 * q3)))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => Tropic.Op.sub q7 q16 q9) fun h => Tropic.Op.sub q7 q15 q16) (Tropic.fork q7 17 (fun h => Tropic.Op.sub q7 (q4 ^ 1048576) q14) (Tropic.fork q7 18 (fun h =>
     2 * q15) fun h => Tropic.Op.sub q7 q16 (2 * q15))))) }
   have q19 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q18 7 q11 8388613 rfl rfl)
   have q20 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q7 (Q 0) q15) _ (Tropic.Mag.negUnit _ _ _ q19)
   let q24 := Tropic.Step.zero q7
   have q26 := fun (q23 : Tropic.Good q7 false false q4) => @Iff.mp (0 < q4) (¬Tropic.Good q7 true true q4) (Tropic.Op.ltNot q7 q24 q4) (@And.left _ _ n_trigger) (Tropic.Step.of_zero q7 q4 true q23)
   have q27 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 (Q 0) q15)
   have q32 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzPlus q7 q18 _ (@Tropic.Lin.radd q7 q18 _ _ (@Tropic.spot_intro q7 q18 15 _ 8388613 rfl rfl) q9 _ (Tropic.spot_intro q7 q18 1 q9 8388613 rfl rfl) q16 _
     (@Tropic.spot_intro q7 q18 4 q16 8388613 rfl rfl) (@Tropic.Op.subRow q7 q16 q9)) _ (@Tropic.Lin.radd q7 q18 _ _ (@Tropic.spot_intro q7 q18 16 _ 8388613 rfl rfl) q16 _ (@Tropic.spot_intro q7 q18 4 q16 8388613 rfl rfl) q15 _
     (Tropic.spot_intro q7 q18 6 q15 8388613 rfl rfl) (@Tropic.Op.subRow q7 q15 q16)))
   have q35 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q16 q9)) (Tropic.Op.leSub q7 q16 q9) (@And.left _ _ (@And.right _ _ (@Ejbits_trigger j)))
   have q36 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (@Tropic.spot_intro q7 q18 15 _ 8388613 rfl rfl) q35
   have q37 := Tropic.spot_intro q7 q18 16 (Tropic.Op.sub q7 q15 q16) 8388613 rfl rfl
   have q38 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q15 q16)) (Tropic.Op.leSub q7 q15 q16) (@And.left _ _ (@Qbits_cmp _))
   have q39 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8388613 15))) q36 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8388613 16))) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q37 q38)
   have q41 := fun (q31 : ¬Tropic.Cmp q7 q8 q15 q9) => have q33 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q18 1 q9 8388613 rfl rfl) q31 :); have q34 := (Tropic.Lin.plus _ _ _ _ _ q32 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 8388613 1))) q33 :); (Tropic.Lin.finish q7 q18 true q15 true (Tropic.Pack.spot (Nat.pow 8388613 6)) (Tropic.spot_intro q7 q18 6 q15 8388613 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 8388613 15)) (Tropic.Pack.spot (Nat.pow 8388613 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8388613 4))))
                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 8388613 16)) (Tropic.Pack.spot (Nat.pow 8388613 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8388613 6)))))
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8388613 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8388613 15))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                        (Nat.pow 8388613 16))))) (Tropic.Lin.plus _ _ _ _ _ q34 _ q39) 0 (@Tropic.checked q7 q18 _ 8388613 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q7 q24 q15) (@And.left _ _
     (@logQ_large _))) :)
   have q44 := fun (q42 : Tropic.Good q7 false false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q7 true true q15) (Tropic.Op.ltNot q7 q24 q15) (@And.left _ _ (@logQ_large _)) (Tropic.Step.of_zero q7 q15 true q42)
   have q45 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) q44
   have q47 := Tropic.Mag.ofUnit _ _ (Q 0) _ (Tropic.Mag.negUnit _ _ _ q19)
   have q49 := Tropic.spot_intro q7 q18 10 (q4 ^ 1048576 :) 8388613 rfl rfl
   have q50 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q7 q18 9 q4 8388613 rfl rfl) _ _ q49 _ rfl q26
   have q52 := Tropic.Mag.ofUnit _ _ (Q 0) _ q50
   have q56 := fun (q54 : Tropic.Good q7 false false q17) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q54)
   have q61 := Tropic.Lin.ofZero _ _ true q14 _ (@Tropic.Lin.rzNeg q7 q18 _ (@Tropic.Lin.radd q7 q18 _ _ (@Tropic.spot_intro q7 q18 17 _ 8388613 rfl rfl) q14 _ (Tropic.spot_intro q7 q18 8 q14 8388613 rfl rfl) _ _ q49
     (@Tropic.Op.subRow q7 _ q14)))
   have q62 := Tropic.spot_intro q7 q18 17 (Tropic.Op.sub q7 (q4 ^ 1048576) q14 :) 8388613 rfl rfl
   have q63 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 _ q14) (@And.right _ _ n_trigger))
   have q66 := fun (q60 : (¬Tropic.Cmp q7 q8 q14 (q4 ^ 1048576) :)) => have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8388613 10))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q49 q60) (Tropic.Pack.spot
     (Nat.pow 8388613 17)) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q62 q63) :); (Tropic.Lin.finish q7 q18 true q14 true (Tropic.Pack.spot (Nat.pow 8388613 8)) (Tropic.spot_intro q7 q18 8 q14 8388613 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 8388613 17)) (Tropic.Pack.spot (Nat.pow 8388613 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                              (Nat.pow 8388613 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8388613 10))) (Tropic.Pack.spot (Nat.pow 8388613 17))))
                                                                              (Tropic.Lin.plus _ _ _ _ _ q61 _ q64) 0 (@Tropic.checked q7 q18 _ 8388613 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q7 q24 q14) (@And.left _ _ (@Q_large _))) :)
   have q67 := @Nat.le_of_ble_eq_true (Nat.succ 0) 510000000 rfl
   have q68 := @Iff.mp _ (¬Tropic.Cmp q7 (Q 0) q14 q11) (@Iff.refl _) (Q_gap q67)
   have q69 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q18 8 q14 8388613 rfl rfl) _ _ q49 (Classical.byContradiction q66) (Tropic.Step.cmp_z _ _ _ _ q68) (Tropic.Mag.twoMark q7 (Q 0))
   have q72 := Tropic.spot_intro q7 q18 0 (Tropic.Op.sub q7 q3 q9) 8388613 rfl rfl
   have q73 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q3 q9)) (Tropic.Op.leSub q7 q3 q9) (@And.left _ _ (@log_Ej_trigger j))
   have q77 := Tropic.spot_intro q7 q18 13 (2 * q3) 8388613 rfl rfl
   have q78 := Tropic.Op.scaleMul q7 2 q3 (2 * q3) 1 2 rfl (Tropic.Op.castRow q7 2)
   have q79 := Tropic.Lin.rscale _ _ _ _ q77 _ _ (Tropic.spot_intro q7 q18 2 q3 8388613 rfl rfl) _ _ q78
   have q80 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q79) _ (@Tropic.Lin.radd q7 q18 _ _ (@Tropic.spot_intro q7 q18 14 _ 8388613 rfl rfl) _ _ q77 q9 _ (Tropic.spot_intro q7 q18 1 q9 8388613 rfl rfl) (@Tropic.Op.subRow q7 q9 _))
   have q83 := Tropic.spot_intro q7 q18 14 (Tropic.Op.sub q7 q9 (2 * q3)) 8388613 rfl rfl
   have q84 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q9 (2 * q3))) (Tropic.Op.leSub q7 q9 (2 * q3)) (@And.right _ _ (@log_Ej_trigger j))
   have q90 := fun (q87 : Tropic.Good q7 true true q9) => have q88 := (Tropic.Step.sign_zero q7 q9 (trop_hnatCast (Ejbits j)) q87 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) q44 q88 :)
   have q92 := fun (q76 : ¬Tropic.Promo q7 true q9 q3) => have q81 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q18 2 q3 8388613 rfl rfl) q76 :); have q82 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 8388613 2))) q81 2 :); have q85 := (Tropic.Lin.plus _ _ _ _ _ q82 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8388613 14))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q83 q84) :); have q86 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q9 _ q80) _ q85 :); (Tropic.Lin.finish q7 q18 true q9 true (Tropic.Pack.spot (Nat.pow 8388613 1)) (Tropic.spot_intro q7 q18 1 q9 8388613 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 8388613 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 8388613 2)) 2)))) (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 8388613 14)) (Tropic.Pack.spot (Nat.pow 8388613 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8388613 1))))) (Tropic.Pack.plus
                                                        (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8388613 2))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8388613 14))))) q86 0
                                                        (@Tropic.checked q7 q18 _ 8388613 rfl rfl) q90 :)
   have q93 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q92)
   have q95 := fun (q70 : ¬Tropic.Cmp q7 q8 q3 q9) => have q71 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q18 1 q9 8388613 rfl rfl) q70 :); have q74 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 8388613 1))) q71 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8388613 0))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q72 q73) :); have q75 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q18 _ q3 _ (@Tropic.Lin.radd q7 q18 _ _
     (@Tropic.spot_intro q7 q18 0 _ 8388613 rfl rfl) q9 _ (Tropic.spot_intro q7 q18 1 q9 8388613 rfl rfl) q3 _ (Tropic.spot_intro q7 q18 2 q3 8388613 rfl rfl) (@Tropic.Op.subRow q7 q3 q9))) _ q74 :);
     (Tropic.Lin.finish q7 q18 true q3 true (Tropic.Pack.spot (Nat.pow 8388613 2)) (Tropic.spot_intro q7 q18 2 q3 8388613 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 8388613 0))
        (Tropic.Pack.spot (Nat.pow 8388613 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8388613 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8388613 1))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 8388613 0))))) q75 0 (@Tropic.checked q7 q18 _ 8388613 rfl rfl) q93 :)
   have q100 := Tropic.checked q7 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 8388613 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8388613 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8388613 7))) 1048575) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 8388613 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8388613 9)))) 1048576)
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 8388613 9)) 1048576) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8388613 10)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 8388613 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8388613 1)))) 1048576) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 8388613 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8388613 8))))
     (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 8388613 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8388613 2)))) 1048576))))) 8388613 rfl rfl
   have q106 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q18 _ (@Tropic.Lin.rscale q7 q18 _ _ (@Tropic.spot_intro q7 q18 18 _ 8388613 rfl rfl) q15 _ (Tropic.spot_intro q7 q18 6 q15 8388613 rfl rfl) 1 2
     (@Tropic.Op.scaleMul q7 _ q15 _ 1 2 rfl (Tropic.Op.castRow q7 2)))) _ (@Tropic.Lin.radd q7 q18 _ _ (@Tropic.spot_intro q7 q18 19 _ 8388613 rfl rfl) _ _ (@Tropic.spot_intro q7 q18 18 _ 8388613 rfl rfl) q16 _
     (Tropic.spot_intro q7 q18 4 q16 8388613 rfl rfl) (@Tropic.Op.subRow q7 q16 _))
   have q109 := Tropic.spot_intro q7 q18 19 (Tropic.Op.sub q7 q16 (2 * q15)) 8388613 rfl rfl
   have q110 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q16 (2 * q15))) (@Tropic.Op.leSub q7 q16 _) (@And.right _ _ (@Qbits_cmp _))
   have q126 := Tropic.spot_intro q7 q18 11 (Q 0) 8388613 rfl rfl
   have q127 := @Iff.mp _ (¬Tropic.Cmp q7 q15 (Q 0) q11) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@logQ_large _)))
   have q128 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q18 _ _ _ (@Tropic.spot_intro q7 q18 12 _ 8388613 rfl rfl) (@Tropic.Mag.leftMark q7 _ _ q15 (@Tropic.Mag.rootMark q7 _))) _ (@Tropic.Mag.weak q7 q18 _ q8 _ _ q126 _ _
     (@Tropic.spot_intro q7 q18 12 _ 8388613 rfl rfl) (@Tropic.Step.cost_lb q7 _) (@Tropic.Step.cmp_z q7 q15 _ q11 q127) q27)
   have q129 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q18 _ _ q19) _ q128
   have q130 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q18 7 q11 8388613 rfl rfl) _ _ q126 q127 q13 _ q129 (@Tropic.checked q7 q18 _ 8388613 rfl rfl)
   have q135 := Tropic.Lin.ofZero _ _ true q3 _ (@Tropic.Lin.radd q7 q18 _ _ q72 q9 _ (Tropic.spot_intro q7 q18 1 q9 8388613 rfl rfl) q3 _ (Tropic.spot_intro q7 q18 2 q3 8388613 rfl rfl) (@Tropic.Op.subRow q7 q3 q9))
   have q136 := Tropic.checked q7 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 8388613 0)) (Tropic.Pack.spot (Nat.pow 8388613 1))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 8388613 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8388613 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8388613 0))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 8388613 2))) 1))) 8388613 rfl rfl
   have q138 := fun (q1 : ¬Much 2 q3 q4) => have q22 := (fun (q21 : ¬Tropic.Cmp q7 q8 q4 q3) => q1 (@Iff.mpr _ _ (@Iff.refl _) q21) :); have q28 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q18 9 q4 8388613 rfl rfl) _ _
     (Tropic.spot_intro q7 q18 2 q3 8388613 rfl rfl) (Classical.byContradiction q22) q26 q27 :); have q29 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q28 1048576) _ (@Tropic.Mag.ofUnit q7 q18 _ _ (@Tropic.Mag.ofPow q7 q18 q4 _
     (Tropic.spot_intro q7 q18 9 q4 8388613 rfl rfl) _ _ (@Tropic.spot_intro q7 q18 10 _ 8388613 rfl rfl) 1048576 rfl q26)) :); have q30 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q20 1048575) _ q29 :);
     have q48 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q18 9 q4 8388613 rfl rfl) _ _ (Tropic.spot_intro q7 q18 2 q3 8388613 rfl rfl) (Classical.byContradiction q22) q26 (Tropic.Mag.twoMark q7 (Q 0)) :);
     have q51 := (Tropic.Mag.times _ _ _ _ q48 1048576 :); have q53 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q47 1048575) _ (Tropic.Mag.plus _ _ _ _ q51 _ q52) :); have q96 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q22) q26 :); have q97 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q18 2 q3 8388613 rfl rfl) _ _ (Tropic.spot_intro q7 q18 1 q9 8388613 rfl rfl) (Classical.byContradiction q95) q96
     (Tropic.Mag.twoMark q7 (Q 0)) :); have q98 := (Tropic.Mag.plus _ _ _ _ q69 _ (Tropic.Mag.times _ _ _ _ q97 1048576) :); have q102 := (fun (q46 : Tropic.Cmp q7 q8 q17 q11) => have q57 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q7 q18 3 q17 8388613 rfl rfl) _ _ (Tropic.spot_intro q7 q18 7 q11 8388613 rfl rfl) q46 q56 (Tropic.Mag.twoMark q7 (Q 0)) :); have q58 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q7 q18 3 q17 8388613 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q47 _ q57) (@Tropic.checked q7 q18 _ 8388613 rfl rfl) :); have q59 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q18 1 q9 8388613 rfl rfl) _ _
     (Tropic.spot_intro q7 q18 7 q11 8388613 rfl rfl) (@And.right _ _ (@And.right _ _ (@Ejbits_trigger j))) q45 q58 :); have q99 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q59 1048576) _ q98 :);
     have q101 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q18 7 q11 8388613 rfl rfl) _ _ (Tropic.spot_intro q7 q18 8 q14 8388613 rfl rfl) q68 q13 _ (Tropic.Mag.plus _ _ _ _ q53 _ q99) q100 :);
     (Tropic.Mag.finish _ _ q101 :) :); have q103 := (Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q7 q18 3 q17 8388613 rfl rfl) _ _ (Tropic.spot_intro q7 q18 4 q16 8388613 rfl rfl) (Tropic.Step.cost_ub _ _ q102) q56 q27 :);
     have q104 := (Tropic.Mag.plus _ _ _ _ q103 _ (@Tropic.Mag.marked q7 q18 _ q15 _ (@Tropic.spot_intro q7 q18 5 _ 8388613 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ q15 (@Tropic.Mag.rootMark q7 _))) :); have q116 := (fun
     (q113 : Tropic.Good q7 true true q16) => have q114 := (Tropic.Step.sign_zero q7 q16 (trop_hnatCast (Qbits 510000000)) q113 :); (Tropic.Step.cmp_link _ q8 _ _ (Tropic.Step.cost_ub _ _ q102) q56 q114 :) :); have q118 := (fun
     (q105 : ¬Tropic.Cmp q7 q8 q16 q15) => have q107 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q18 6 q15 8388613 rfl rfl) q105 :); have q108 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 8388613 6))) q107 2 :); have q111 := (Tropic.Lin.plus _ _ _ _ _ q108 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8388613 19))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q109 q110) :); have q112 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q16 _ q106) _ q111 :); (Tropic.Lin.finish q7 q18 true q16 true (Tropic.Pack.spot (Nat.pow 8388613 4)) (Tropic.spot_intro q7 q18 4 q16 8388613 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 8388613 18)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 8388613 6)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 8388613 19)) (Tropic.Pack.spot (Nat.pow 8388613 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8388613 4))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8388613 6))) 2)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8388613 19))))) q112 0 (@Tropic.checked q7 q18 _ 8388613 rfl rfl) q116 :) :); have q119 := (Tropic.Step.cmp_link _ q8 _ _ (Tropic.Step.cost_ub _ _ q102) q56 :);
     have q120 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q18 4 q16 8388613 rfl rfl) _ _ (Tropic.spot_intro q7 q18 6 q15 8388613 rfl rfl) (Classical.byContradiction q118) q119 q27 :); have q121 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.weak q7 q18 _ q8 q15 _ (Tropic.spot_intro q7 q18 6 q15 8388613 rfl rfl) _ _ (@Tropic.spot_intro q7 q18 5 _ 8388613 rfl rfl) (@Tropic.Step.cost_lb q7 q15) q44 q27) _ q120 :); have q122 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q7 q18 3 q17 8388613 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q104 _ q121) (@Tropic.checked q7 q18 _ 8388613 rfl rfl) :); have q123 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q18 1 q9 8388613 rfl rfl) _ _
     (Tropic.spot_intro q7 q18 7 q11 8388613 rfl rfl) (@And.right _ _ (@And.right _ _ (@Ejbits_trigger j))) q45 q122 :); have q132 := (fun (q5 : Tropic.Cmp q7 q8 q3 q9) => have q124 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.times _ _ _ _ q123 1048576) _ (@Tropic.Mag.plus q7 q18 _ _ (@Tropic.Mag.weak q7 q18 _ q8 q14 _ (Tropic.spot_intro q7 q18 8 q14 8388613 rfl rfl) _ _ q49 (Classical.byContradiction q66) (Tropic.Step.cmp_z _ _ _ _ q68) q27) _
     (@Tropic.Mag.times q7 q18 _ _ (@Tropic.Mag.weak q7 q18 _ q8 q3 _ (Tropic.spot_intro q7 q18 2 q3 8388613 rfl rfl) q9 _ (Tropic.spot_intro q7 q18 1 q9 8388613 rfl rfl) q5 q96 q27) 1048576)) :);
     have q125 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q18 7 q11 8388613 rfl rfl) _ _ (Tropic.spot_intro q7 q18 8 q14 8388613 rfl rfl) q68 q13 _ (Tropic.Mag.plus _ _ _ _ q30 _ q124) q100 :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q125 q130) :) :); have q133 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q18 1 q9 8388613 rfl rfl) q132 :); have q134 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 8388613 1))) q133 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8388613 0))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q72 q73) :);
     (Tropic.Lin.finish q7 q18 true q3 true (Tropic.Pack.spot (Nat.pow 8388613 2)) (Tropic.spot_intro q7 q18 2 q3 8388613 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 8388613 0))
        (Tropic.Pack.spot (Nat.pow 8388613 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8388613 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8388613 1))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 8388613 0))))) (Tropic.Lin.plus _ _ _ _ _ q135 _ q134) 0 q136 q93 :)
   exact Classical.byContradiction q138)

def env (L : ℝˢ) : (fixed Housing.Env) := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℕ) × ℝ) (fun ρ => Housing.Env) (fun ρ => envelope (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (fixed ℝ)
  (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty N0) L) (fixed Housing.Env) (by
                                              (set_option backward.isDefEq.respectTransparency false in
                                               have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 N0 q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N0 _ q2
                                                 (@Transfer.Prog.models_empty q1) q3 :); have q9 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 L q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ L _ q4 q6 q5 :);
                                                 have q8 := (Transfer.Prog.fits _ (fun ρ => Housing.Env) (fun ρ => envelope ρ.1.2 ρ.2) _ (fixed Housing.Env) _ q7 (@Transfer.tr_std q1 Type Housing.Env) :); (Transfer.doneBase q1 _ q8 :) :);
                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q11 :)
                                               exact Transfer.doneClose _ _ q13))

theorem env_ballast (L : ℝˢ) : (Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℕ) × ℝ) (fun ρ => ℕ) (fun ρ => (envelope (delta% (delta% ρ.1).2) (delta% ρ.2)).d) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (fixed ℝ)
  (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty N0) L) (fixed ℕ) (by
                                   (set_option backward.isDefEq.respectTransparency false in
                                    have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 N0 q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N0 _ q2
                                      (@Transfer.Prog.models_empty q1) q3 :); have q9 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 L q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ L _ q4 q6 q5 :);
                                      have q8 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => (envelope ρ.1.2 ρ.2).d) _ (fixed ℕ) _ q7 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                      (@Transfer.tr_std q1 Type ℝ) q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q11 :)
                                    exact Transfer.doneClose _ _ q13))) = ballast := by unfold ballast; (suffices q0 : ∀ (capture : ℕ) (L : ℝ), (envelope capture L).d = capture ^ 200 from (by
                                                                                                            set_option backward.isDefEq.respectTransparency false in
                                                                                                            have q18 := fun (q6 : ShelfModel.Stage) => have q16 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q6 N0 q7) =>
                                                                                                              have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N0 _ q7 (@Transfer.Prog.models_empty q6) q8 :); have q14 := (fun
                                                                                                              (q9 : ShelfModel.Sample → ℝ) (q10 : Rep q6 L q9) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                                                                                              (fixed ℝ) _ L _ q9 q11 q10 :); have q13 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => (envelope ρ.1.2 ρ.2).d) _ (fixed ℕ) _ q12
                                                                                                              (@Transfer.tr_std q6 Type ℕ) :); (Transfer.doneBase q6 _ q13 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                                                              (@Transfer.tr_std q6 Type ℝ) q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 Type ℕ) q16 :)
                                                                                                            have q22 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow 200 N0
                                                                                                            have q31 := fun (q1 : ShelfModel.Stage) => have q29 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 N0 q2) =>
                                                                                                              have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N0 _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q27 := (fun
                                                                                                              (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 L q4) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                                                                                              (fixed ℝ) _ L _ q4 q19 q5 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q18) _ q20 :);
                                                                                                              have q23 := (Transfer.tr_eq _ _ _ _ _ _ q21 (Transfer.Prog.rep_read _ _ _ _ _ q22 _ q19) :); have q25 := (fun
                                                                                                              (q24 : ShelfModel.Sample) => q0 (q2 q24) (q4 q24) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q23 q25) :) :);
                                                                                                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q27 :) :);
                                                                                                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q29 :)
                                                                                                            exact Transfer.doneClose _ _ q31); clear L; intro capture L); rfl
theorem env_s (L : ℝˢ) : (Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℕ) × ℝ) (fun ρ => ℝ) (fun ρ => (envelope (delta% (delta% ρ.1).2) (delta% ρ.2)).s) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (fixed ℝ)
  (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty N0) L) (fixed ℝ) (by
                             (set_option backward.isDefEq.respectTransparency false in
                              have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 N0 q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N0 _ q2
                                (@Transfer.Prog.models_empty q1) q3 :); have q9 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 L q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ L _ q4 q6 q5 :);
                                have q8 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => (envelope ρ.1.2 ρ.2).s) _ (fixed ℝ) _ q7 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                (@Transfer.tr_std q1 Type ℝ) q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q11 :)
                              exact Transfer.doneClose _ _ q13))) = hexp (- (N0 : ℝˢ)^40) := by (suffices q0 : ∀ (capture : ℕ) (L : ℝ), (envelope capture L).s = Real.exp (-Nat.cast capture ^ 40) from (by
                                                                                                    set_option backward.isDefEq.respectTransparency false in
                                                                                                    have q18 := fun (q6 : ShelfModel.Stage) => have q16 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q6 N0 q7) =>
                                                                                                      have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N0 _ q7 (@Transfer.Prog.models_empty q6) q8 :); have q14 := (fun
                                                                                                      (q9 : ShelfModel.Sample → ℝ) (q10 : Rep q6 L q9) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ L _ q9 q11 q10 :);
                                                                                                      have q13 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => (envelope ρ.1.2 ρ.2).s) _ (fixed ℝ) _ q12 (@Transfer.tr_std q6 Type ℝ) :);
                                                                                                      (Transfer.doneBase q6 _ q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 Type ℝ) q14 :) :);
                                                                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 Type ℕ) q16 :)
                                                                                                    let q22 : (Obj.El (fixed ℝ)) := hnatCast N0 ^ 40
                                                                                                    let q23 := -q22
                                                                                                    have q24 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 40 (hnatCast N0)
                                                                                                    have q40 := fun (q1 : ShelfModel.Stage) => have q27 := (@Transfer.Prog.models_empty q1 :); have q38 := (fun (q2 : ShelfModel.Sample → ℕ)
                                                                                                      (q3 : Rep q1 N0 q2) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N0 _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                                                                                      have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast N0) _ q19 :);
                                                                                                      have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast N0) _ (fun i => Nat.cast (q2 i))
                                                                                                      (@Transfer.Prog.models_empty q1) q25 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ q24 _ q26 :);
                                                                                                      have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q22 _ ((fun i => Nat.cast
                                                                                                      (q2 i) ^ 40 : (ShelfModel.Sample → ℝ)) :) q27 q28 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                                      (@instNegHy._proof_1 ℝ Real.instNeg q22) _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q23 _ ((fun i =>
                                                                                                      -Nat.cast (q2 i) ^ 40 : (ShelfModel.Sample → ℝ)) :) (@Transfer.Prog.models_empty q1) q30 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                                      (hexp._proof_1 q23) _ q31 :); have q36 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 L q4) => have q20 := (Transfer.Prog.models_push _
                                                                                                      (fun ρ => ℝ) (fixed ℝ) _ L _ q4 q19 q5 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q18) _ q20 :);
                                                                                                      have q34 := (fun (q33 : ShelfModel.Sample) => q0 (q2 q33) (q4 q33) :); have q35 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _
                                                                                                      (hexp q23) _ _ q21 q32) q34 :); (Transfer.doneBase q1 _ q35 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                                                      (@Transfer.tr_std q1 Type ℝ) q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q38 :)
                                                                                                    exact Transfer.doneClose _ _ q40); clear L; intro capture L); rfl
theorem env_zmin (L : ℝˢ) : (Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℕ) × ℝ) (fun ρ => ℝ) (fun ρ => (envelope (delta% (delta% ρ.1).2) (delta% ρ.2)).zmin) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (fixed ℝ)
  (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty N0) L) (fixed ℝ) (by
                                (set_option backward.isDefEq.respectTransparency false in
                                 have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 N0 q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N0 _ q2
                                   (@Transfer.Prog.models_empty q1) q3 :); have q9 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 L q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ L _ q4 q6 q5 :);
                                   have q8 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => (envelope ρ.1.2 ρ.2).zmin) _ (fixed ℝ) _ q7 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                   (@Transfer.tr_std q1 Type ℝ) q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q11 :)
                                 exact Transfer.doneClose _ _ q13))) = hexp L := by (suffices q0 : ∀ (capture : ℕ) (L : ℝ), (envelope capture L).zmin = Real.exp L from (by
                                                                                        set_option backward.isDefEq.respectTransparency false in
                                                                                        have q18 := fun (q6 : ShelfModel.Stage) => have q16 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q6 N0 q7) => have q11 := (Transfer.Prog.models_push _
                                                                                          (fun ρ => ℕ) (fixed ℕ) _ N0 _ q7 (@Transfer.Prog.models_empty q6) q8 :); have q14 := (fun (q9 : ShelfModel.Sample → ℝ) (q10 : Rep q6 L q9) =>
                                                                                          have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ L _ q9 q11 q10 :); have q13 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ =>
                                                                                          (envelope ρ.1.2 ρ.2).zmin) _ (fixed ℝ) _ q12 (@Transfer.tr_std q6 Type ℝ) :); (Transfer.doneBase q6 _ q13 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                                          (@Transfer.tr_std q6 Type ℝ) q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 Type ℕ) q16 :)
                                                                                        have q31 := fun (q1 : ShelfModel.Stage) => have q29 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 N0 q2) => have q19 := (Transfer.Prog.models_push _
                                                                                          (fun ρ => ℕ) (fixed ℕ) _ N0 _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q27 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 L q4) =>
                                                                                          have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ L _ q4 q19 q5 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                          (Transfer.doneClose _ _ q18) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ L _ q4
                                                                                          (@Transfer.Prog.models_empty q1) q5 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 L) _ q22 :); have q25 := (fun
                                                                                          (q24 : ShelfModel.Sample) => q0 (q2 q24) (q4 q24) :); have q26 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ (hexp L) _ _ q21 q23) q25 :);
                                                                                          (Transfer.doneBase q1 _ q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q27 :) :);
                                                                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q29 :)
                                                                                        exact Transfer.doneClose _ _ q31); clear L; intro capture L); rfl
theorem env_M (L : ℝˢ) : (Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℕ) × ℝ) (fun ρ => ℝ) (fun ρ => (envelope (delta% (delta% ρ.1).2) (delta% ρ.2)).M) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (fixed ℝ)
  (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty N0) L) (fixed ℝ) (by
                             (set_option backward.isDefEq.respectTransparency false in
                              have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 N0 q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N0 _ q2
                                (@Transfer.Prog.models_empty q1) q3 :); have q9 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 L q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ L _ q4 q6 q5 :);
                                have q8 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => (envelope ρ.1.2 ρ.2).M) _ (fixed ℝ) _ q7 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                (@Transfer.tr_std q1 Type ℝ) q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q11 :)
                              exact Transfer.doneClose _ _ q13))) = hexp (L^20) := by (suffices q0 : ∀ (capture : ℕ) (L : ℝ), (envelope capture L).M = Real.exp (L ^ 20) from (by
                                                                                          set_option backward.isDefEq.respectTransparency false in
                                                                                          have q18 := fun (q6 : ShelfModel.Stage) => have q16 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q6 N0 q7) =>
                                                                                            have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N0 _ q7 (@Transfer.Prog.models_empty q6) q8 :); have q14 := (fun
                                                                                            (q9 : ShelfModel.Sample → ℝ) (q10 : Rep q6 L q9) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ L _ q9 q11 q10 :);
                                                                                            have q13 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => (envelope ρ.1.2 ρ.2).M) _ (fixed ℝ) _ q12 (@Transfer.tr_std q6 Type ℝ) :);
                                                                                            (Transfer.doneBase q6 _ q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 Type ℝ) q14 :) :);
                                                                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 Type ℕ) q16 :)
                                                                                          have q22 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 20 L
                                                                                          have q36 := fun (q1 : ShelfModel.Stage) => have q24 := (@Transfer.Prog.models_empty q1 :); have q34 := (fun (q2 : ShelfModel.Sample → ℕ)
                                                                                            (q3 : Rep q1 N0 q2) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N0 _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                                                                            have q32 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 L q4) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                                                                            (fixed ℝ) _ L _ q4 q19 q5 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q18) _ q20 :);
                                                                                            have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ L _ q4 (@Transfer.Prog.models_empty q1) q5 :);
                                                                                            have q25 := (Transfer.Prog.rep_read _ _ _ _ _ q22 _ q23 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (L ^ 20 :) _ (fun i =>
                                                                                            q4 i ^ 20 :) q24 q25 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 (L ^ 20 :)) _ q26 :); have q28 := (Transfer.tr_eq _ _ _ (hexp
                                                                                            (L ^ 20) :) _ _ q21 q27 :); have q30 := (fun (q29 : ShelfModel.Sample) => q0 (q2 q29) (q4 q29) :); (Transfer.doneBase q1 _
                                                                                            (Transfer.finish _ _ q28 q30) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q32 :) :);
                                                                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q34 :)
                                                                                          exact Transfer.doneClose _ _ q36); clear L; intro capture L); rfl
theorem env_eps (L : ℝˢ) : (Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℕ) × ℝ) (fun ρ => ℝ) (fun ρ => (envelope (delta% (delta% ρ.1).2) (delta% ρ.2)).eps) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (fixed ℝ)
  (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty N0) L) (fixed ℝ) (by
                               (set_option backward.isDefEq.respectTransparency false in
                                have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 N0 q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N0 _ q2
                                  (@Transfer.Prog.models_empty q1) q3 :); have q9 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 L q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ L _ q4 q6 q5 :);
                                  have q8 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => (envelope ρ.1.2 ρ.2).eps) _ (fixed ℝ) _ q7 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                  (@Transfer.tr_std q1 Type ℝ) q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q11 :)
                                exact Transfer.doneClose _ _ q13))) = hexp (-L^30) := by (suffices q0 : ∀ (capture : ℕ) (L : ℝ), (envelope capture L).eps = Real.exp (-L ^ 30) from (by
                                                                                             set_option backward.isDefEq.respectTransparency false in
                                                                                             have q18 := fun (q6 : ShelfModel.Stage) => have q16 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q6 N0 q7) =>
                                                                                               have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N0 _ q7 (@Transfer.Prog.models_empty q6) q8 :); have q14 := (fun
                                                                                               (q9 : ShelfModel.Sample → ℝ) (q10 : Rep q6 L q9) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ L _ q9 q11 q10 :);
                                                                                               have q13 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => (envelope ρ.1.2 ρ.2).eps) _ (fixed ℝ) _ q12 (@Transfer.tr_std q6 Type ℝ) :);
                                                                                               (Transfer.doneBase q6 _ q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 Type ℝ) q14 :) :);
                                                                                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 Type ℕ) q16 :)
                                                                                             let q22 := L ^ 30
                                                                                             have q23 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 30 L
                                                                                             have q38 := fun (q1 : ShelfModel.Stage) => have q25 := (@Transfer.Prog.models_empty q1 :); have q36 := (fun (q2 : ShelfModel.Sample → ℕ)
                                                                                               (q3 : Rep q1 N0 q2) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N0 _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                                                                               have q34 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 L q4) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                                                                               (fixed ℝ) _ L _ q4 q19 q5 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q18) _ q20 :);
                                                                                               have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ L _ q4 (@Transfer.Prog.models_empty q1) q5 :);
                                                                                               have q26 := (Transfer.Prog.rep_read _ _ _ _ _ q23 _ q24 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q22 _ (fun i =>
                                                                                               q4 i ^ 30 :) q25 q26 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@instNegHy._proof_1 ℝ Real.instNeg q22) _ q27 :);
                                                                                               have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (-q22) _ (fun i => -q4 i ^ 30 :) (@Transfer.Prog.models_empty q1) q28 :);
                                                                                               have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 (-q22)) _ q29 :); have q32 := (fun (q31 : ShelfModel.Sample) => q0 (q2 q31)
                                                                                               (q4 q31) :); have q33 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ (hexp (-q22)) _ _ q21 q30) q32 :); (Transfer.doneBase q1 _ q33 :) :);
                                                                                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q36 :)
                                                                                             exact Transfer.doneClose _ _ q38); clear L; intro capture L); rfl

end OAI.NumberTheory.EllipticRank.Geo
