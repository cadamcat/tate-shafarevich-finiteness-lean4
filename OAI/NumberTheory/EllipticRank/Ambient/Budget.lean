-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.ScaleEj
public import OAI.NumberTheory.EllipticRank.Scale
public import OAI.NumberTheory.RankCircuits.Square.Station

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square NSA Growth ScaleSeq

/-- Raw views. -/
inductive View
| mid
| high
deriving DecidableEq

abbrev View.level : View → Scale
  | .mid => EjS 17
  | .high => EjS 50

theorem View.range (v) : EjS 17 ≤ View.level v ∧ View.level v ≤ EjS 50 := by
  cases v <;> (first
               | (set_option backward.isDefEq.respectTransparency false in
                  have q2 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 17) 50 rfl)
                  have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                  let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                  let q5 := Tropic.Step.one q4
                  have q6 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 17) (Ej 50) q5) (@Iff.refl _) q2
                  have q7 := Tropic.Step.cmp_link q4 (Scale.v (EjS 50)) (Ej 50) q5 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q6)
                  let q8 := Scale.v (level mid)
                  let q9 := Scale.v (EjS 17)
                  let q10 := Tropic.Step.cost q4 q9
                  have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                  let q12 := Q 510000000
                  let q13 : (Tropic.Basis q4) := { base := 11, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => Ej 50) fun h => q8)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => q9)
                                                     fun h => q10) (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 q8) fun h => 2))) (Tropic.fork q4 9 (Tropic.fork q4 7 (fun h => Tropic.Op.sub q4 2 q8) (Tropic.fork q4 8 (fun h => q12)
                    fun h => Ej 17)) (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h => Tropic.Op.sub q4 (Ej 0) (Ej 17)) fun h => Ej 0) (Tropic.fork q4 12 (fun h => Tropic.Op.sub q4 (Ej 0) q12) fun h => Tropic.Op.sub q4 q8 q9))) }
                  have q14 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Ej 17) (Scale.v (EjS 50)))
                  have q15 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 1 (Ej 50) 11 rfl rfl) _ _ (Tropic.spot_intro q4 q13 0 q5 11 rfl rfl) (And.right (EjS_cmp 50)) (Tropic.Step.cmp_z _ _ _ _ q6)
                    (Tropic.Mag.rightMark _ _ _ _ q14)
                  have q16 := Tropic.checked q4 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) 11 rfl rfl
                  have q17 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q13 0 q5 11 rfl rfl) _ _ (Tropic.spot_intro q4 q13 1 (Ej 50) 11 rfl rfl) q6 q7 _ q15 q16
                  have q20 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q13 0 q5 11 rfl rfl)
                  have q21 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q13 5 _ 11 rfl rfl) (Tropic.Mag.rootMark q4 q8)
                  have q23 := Tropic.Lin.ofZero _ _ true q5 _ (@Tropic.Lin.rzPlus q4 q13 _ (@Tropic.Lin.rscale q4 q13 _ _ (@Tropic.spot_intro q4 q13 6 _ 11 rfl rfl) q5 _ (Tropic.spot_intro q4 q13 0 q5 11 rfl rfl) 1 2
                    (@Tropic.Op.castRow q4 2)) _ (@Tropic.Lin.radd q4 q13 _ _ (@Tropic.spot_intro q4 q13 7 _ 11 rfl rfl) q8 _ (Tropic.spot_intro q4 q13 2 q8 11 rfl rfl) _ _ (@Tropic.spot_intro q4 q13 6 _ 11 rfl rfl)
                    (@Tropic.Op.subRow q4 _ q8)))
                  have q25 := Tropic.spot_intro q4 q13 7 (Tropic.Op.sub q4 2 q8) 11 rfl rfl
                  have q26 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 q8)) (Tropic.Op.leSub q4 2 q8) (Scale.two_le (level mid))
                  have q29 := fun (q22 : ¬Tropic.Promo q4 true q5 q8) => have q24 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q13 2 q8 11 rfl rfl) q22 :); have q27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 11 2))) q24 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q25 q26) :);
                    (Tropic.Lin.finish q4 q13 true q5 true (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.spot_intro q4 q13 0 q5 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                       (Nat.pow 11 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap
                       (Tropic.Pack.spot (Nat.pow 11 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))))) (Tropic.Lin.plus _ _ _ _ _ q23 _ q27) 1
                       (@Tropic.checked q4 q13 _ 11 rfl rfl) (Tropic.Step.pos_one q4) :)
                  have q30 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q29)
                  let q31 := Tropic.Step.two q4
                  have q32 := Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q4 q13 2 q8 11 rfl rfl) _ _ (@Tropic.spot_intro q4 q13 5 _ 11 rfl rfl) (Tropic.Step.cost_lb q4 q8) (Tropic.Step.cmp_link _ q31 _ _ q30 q7)
                    (Tropic.Mag.twoMark q4 q8)
                  have q34 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 17 rfl)
                  have q35 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 0) (Ej 17) q5) (@Iff.refl _) q34
                  have q36 := Tropic.Mag.ofUnit _ _ q31 _ (Tropic.Mag.negUnit _ _ _ q20)
                  have q39 := fun (q37 : Tropic.Good q4 false false q10) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q37)
                  have q44 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q13 _ _ (@Tropic.spot_intro q4 q13 10 _ 11 rfl rfl) _ _ (Tropic.spot_intro q4 q13 9 (Ej 17) 11 rfl rfl) _ _ (@Tropic.spot_intro q4 q13 11 _ 11 rfl rfl)
                    (@Tropic.Op.subRow q4 _ _)) _ (@Tropic.Lin.rzNeg q4 q13 _ (@Tropic.Lin.radd q4 q13 _ _ (@Tropic.spot_intro q4 q13 12 _ 11 rfl rfl) q12 _ (Tropic.spot_intro q4 q13 8 q12 11 rfl rfl) _ _
                    (@Tropic.spot_intro q4 q13 11 _ 11 rfl rfl) (@Tropic.Op.subRow q4 _ q12)))
                  have q47 := Tropic.spot_intro q4 q13 10 (Tropic.Op.sub q4 (Ej 0) (Ej 17)) 11 rfl rfl
                  have q48 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (Ej 0) (Ej 17))) (Tropic.Op.leSub q4 (Ej 0) (Ej 17)) (@And.left _ _ (@Ej_trigger _))
                  have q49 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 (Ej 0) q12)) (Tropic.Op.eqSub q4 (Ej 0) q12) (And.left (And.right (Ej_trigger 0)))
                  have q50 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (@Tropic.spot_intro q4 q13 12 _ 11 rfl rfl) (Tropic.Step.of_zero _ _ false q49)
                  have q51 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q47 q48) (Tropic.Pack.spot (Nat.pow 11 12)) q50
                  have q53 := fun (q43 : ¬Tropic.Promo q4 true q12 (Ej 17)) => have q45 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q13 9 (Ej 17) 11 rfl rfl) q43 :); have q46 := (Tropic.Lin.plus _ _ _ _ _
                    (Tropic.Lin.ofZero _ _ true q12 _ q44) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))) q45 :);
                    (Tropic.Lin.finish q4 q13 true q12 true (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.spot_intro q4 q13 8 q12 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                       (Tropic.Pack.spot (Nat.pow 11 10)) (Tropic.Pack.spot (Nat.pow 11 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 11)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 12))
                       (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 11)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10)))
                       (Tropic.Pack.spot (Nat.pow 11 12)))) (Tropic.Lin.plus _ _ _ _ _ q46 _ q51) 0 (@Tropic.checked q4 q13 _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ q12) (@And.left _ _ (@Q_large _))) :)
                  have q54 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q53)
                  have q57 := fun (q55 : Tropic.Good q4 false false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q4 true true q12) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q12) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q4 q12 true q55)
                  have q58 := Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q4 q13 8 q12 11 rfl rfl) _ _ (Tropic.spot_intro q4 q13 9 (Ej 17) 11 rfl rfl) q54 q57 (Tropic.Mag.rootMark q4 q31)
                  have q59 := @Iff.mp _ (¬Tropic.Cmp q4 q31 q12 q5) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                  have q60 := Tropic.checked q4 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                    (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8)))))) 11 rfl rfl
                  have q62 := fun (q33 : Tropic.Cmp q4 q31 q10 q5) => have q40 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 4 q10 11 rfl rfl) _ _ (Tropic.spot_intro q4 q13 0 q5 11 rfl rfl) q33 q39
                    (Tropic.Mag.rootMark q4 q31) :); have q41 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q13 4 q10 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q36 _ q40) (@Tropic.checked q4 q13 _ 11 rfl rfl) :);
                    have q42 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 9 (Ej 17) 11 rfl rfl) _ _ (Tropic.spot_intro q4 q13 0 q5 11 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q35) q41 :);
                    have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q13 0 q5 11 rfl rfl) _ _ (Tropic.spot_intro q4 q13 8 q12 11 rfl rfl) q59 q7 _ (Tropic.Mag.plus _ _ _ _ q42 _ q58) q60 :); (Tropic.Mag.finish _ _ q61 :)
                  have q63 := Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q4 q13 4 q10 11 rfl rfl) _ _ (Tropic.spot_intro q4 q13 3 q9 11 rfl rfl) (Tropic.Step.cost_ub _ _ q62) q39 (Tropic.Mag.twoMark q4 q8)
                  have q65 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzNeg q4 q13 _ (@Tropic.Lin.radd q4 q13 _ _ (@Tropic.spot_intro q4 q13 13 _ 11 rfl rfl) q9 _ (Tropic.spot_intro q4 q13 3 q9 11 rfl rfl) q8 _
                    (Tropic.spot_intro q4 q13 2 q8 11 rfl rfl) (@Tropic.Op.subRow q4 q8 q9)))
                  have q67 := Tropic.spot_intro q4 q13 13 (Tropic.Op.sub q4 q8 q9) 11 rfl rfl
                  have q68 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q8 q9) rfl)
                  have q72 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q8 q9) rfl)
                  have q75 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q29)
                  have q77 := fun (q70 : ¬Tropic.Promo q4 true q8 q9) => have q71 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q13 3 q9 11 rfl rfl) q70 :); have q73 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 11 3))) q71 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 13))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q67 q72) :); have q74 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q13 _ q8 _
                    (@Tropic.Lin.radd q4 q13 _ _ q67 q9 _ (Tropic.spot_intro q4 q13 3 q9 11 rfl rfl) q8 _ (Tropic.spot_intro q4 q13 2 q8 11 rfl rfl) (@Tropic.Op.subRow q4 q8 q9))) _ q73 :);
                    (Tropic.Lin.finish q4 q13 true q8 true (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q4 q13 2 q8 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 13))
                       (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 11 13))))) q74 0 (@Tropic.checked q4 q13 _ 11 rfl rfl) q75 :)
                  have q78 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q77)
                  have q80 := fun (q64 : ¬Tropic.Cmp q4 q31 q9 q8) => have q66 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q13 2 q8 11 rfl rfl) q64 :); have q69 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 11 2))) q66 (Tropic.Pack.spot (Nat.pow 11 13)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q67 q68) :);
                    (Tropic.Lin.finish q4 q13 true q9 true (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.spot_intro q4 q13 3 q9 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                       (Nat.pow 11 13)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.spot (Nat.pow 11 13))))
                       (Tropic.Lin.plus _ _ _ _ _ q65 _ q69) 0 (@Tropic.checked q4 q13 _ 11 rfl rfl) q78 :)
                  have q81 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q77)
                  have q82 := Tropic.Step.cmp_link _ q31 _ _ q81 (Tropic.Step.cmp_link _ q31 _ _ q30 q7)
                  have q83 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 3 q9 11 rfl rfl) _ _ (Tropic.spot_intro q4 q13 2 q8 11 rfl rfl) (Classical.byContradiction q80) q82 (Tropic.Mag.twoMark q4 q8)
                  have q84 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q21 _ q32) _ (Tropic.Mag.plus _ _ _ _ q63 _ q83)
                  have q85 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q13 4 q10 11 rfl rfl) _ q84 (@Tropic.checked q4 q13 _ 11 rfl rfl)
                  have q86 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q4 q13 4 q10 11 rfl rfl) q85
                  have q87 := Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q4 q13 3 q9 11 rfl rfl) _ _ (Tropic.spot_intro q4 q13 4 q10 11 rfl rfl) (Tropic.Step.cost_lb q4 q9) q82 (Tropic.Mag.twoMark q4 q8)
                  have q88 := Tropic.Mag.ofUnit _ _ q8 _ q20
                  have q89 := Tropic.Mag.plus _ _ _ _ q86 _ q87
                  have q91 := fun (q19 : ¬Tropic.Cmp q4 q8 q9 q5) => have q90 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q13 0 q5 11 rfl rfl) _ _ (Tropic.spot_intro q4 q13 3 q9 11 rfl rfl) q19 q7 _
                    (Tropic.Mag.plus _ _ _ _ q88 _ q89) (@Tropic.checked q4 q13 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q90 :)
                  have q94 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 q13 _ _ q9 _ (Tropic.spot_intro q4 q13 3 q9 11 rfl rfl) q5 _ (Tropic.spot_intro q4 q13 0 q5 11 rfl rfl) (@And.left _ _ (@EjS_cmp _)) q82
                    (@Tropic.Mag.leftMark q4 _ _ _ q14)) _ (@Tropic.Mag.weak q4 q13 _ q31 q8 _ (Tropic.spot_intro q4 q13 2 q8 11 rfl rfl) q9 _ (Tropic.spot_intro q4 q13 3 q9 11 rfl rfl) q81 (Tropic.Step.cmp_link _ q31 _ _ q30 q7)
                    (@Tropic.Mag.twoMark q4 _))
                  have q97 := fun (q1 : ¬(EjS 17 ≤ level mid ∧ level mid ≤ EjS 50)) => have q93 := (fun (q18 : Tropic.Cmp q4 (Scale.v (EjS 50)) q8 q5) => have q92 := (@And.intro (EjS 17 ≤ level mid) (level mid ≤ EjS 50)
                    (Classical.byContradiction q91) q18 :); (q1 q92 :) :); have q95 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q13 0 q5 11 rfl rfl) _ _ (Tropic.spot_intro q4 q13 2 q8 11 rfl rfl) q93 q7 _ q94
                    (@Tropic.checked q4 q13 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q17 q95) :)
                  exact Classical.byContradiction q97)
               | (set_option backward.isDefEq.respectTransparency false in
                  have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                  let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                  let q5 := Scale.v (EjS 50)
                  let q6 := Scale.v (level high)
                  let q7 := Tropic.Step.one q4
                  have q9 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 17) 50 rfl)
                  have q10 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 17) (Ej 50) q7) (@Iff.refl _) q9
                  have q11 := Tropic.Step.cmp_link q4 q5 (Ej 50) q7 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10)
                  let q13 := Tropic.Step.cost q4 q6
                  let q14 := Tropic.Step.cost q4 q5
                  have q15 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                  let q16 := Tropic.Op.sub q4 2 q6
                  let q17 := Q 510000000
                  let q18 : (Tropic.Basis q4) := { base := 15, env := Tropic.fork q4 7 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q13) fun h => q6) (Tropic.fork q4 2 (fun h => q14) fun h => q5)) (Tropic.fork q4 5
                                                     (Tropic.fork q4 4 (fun h => q16) fun h => q7) (Tropic.fork q4 6 (fun h => 2) fun h => Tropic.Op.sub q4 q6 q5))) (Tropic.fork q4 11 (Tropic.fork q4 9 (Tropic.fork q4 8 (fun h =>
                    Tropic.Op.sub q4 2 q5) fun h => q17) (Tropic.fork q4 10 (fun h => Ej 50) fun h => Tropic.Op.sub q4 (Ej 0) (Ej 50))) (Tropic.fork q4 13 (Tropic.fork q4 12 (fun h => Ej 0) fun h => Tropic.Op.sub q4 (Ej 0) q17)
                    (Tropic.fork q4 14 (fun h => Scale.v (EjS 17)) fun h => Tropic.Op.sub q4 2 (Scale.v (EjS 17))))) }
                  have q19 := Tropic.spot_intro q4 q18 7 (Tropic.Op.sub q4 q6 q5) 15 rfl rfl
                  have q20 := Tropic.Lin.radd _ _ _ _ q19 _ _ (Tropic.spot_intro q4 q18 3 q5 15 rfl rfl) _ _ (Tropic.spot_intro q4 q18 1 q6 15 rfl rfl) (Tropic.Op.subRow q4 q6 q5)
                  have q21 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q4 q18 8 _ 15 rfl rfl) _ _ (Tropic.spot_intro q4 q18 3 q5 15 rfl rfl) _ _ (Tropic.spot_intro q4 q18 6 2 15 rfl rfl) (Tropic.Op.subRow q4 2 q5)
                  have q22 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q20) _ q21
                  have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale q4 _ _ _ (@Tropic.spot_intro q4 _ 6 _ 15 rfl rfl) q7 _ (@Tropic.spot_intro q4 _ 5 q7 15 rfl rfl) 1 2 (@Tropic.Op.castRow q4 2)) _ q22
                  have q26 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q6 q5) rfl)
                  have q27 := Tropic.spot_intro q4 q18 8 (Tropic.Op.sub q4 2 q5) 15 rfl rfl
                  have q28 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 q5)) (Tropic.Op.leSub q4 2 q5) (Scale.two_le (EjS 50))
                  have q29 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q19 q26) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q27 q28)
                  have q31 := fun (q12 : ¬Tropic.Promo q4 true q7 q6) => have q24 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q18 1 q6 15 rfl rfl) q12 :); have q25 := (Tropic.Lin.plus _ _ _ _ _
                    (Tropic.Lin.ofZero _ _ true q7 _ q23) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) q24 :);
                    (Tropic.Lin.finish q4 q18 true q7 true (Tropic.Pack.spot (Nat.pow 15 5)) (@Tropic.spot_intro q4 _ 5 q7 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                       (Tropic.Pack.spot (Nat.pow 15 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 5)) 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                       (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.spot (Nat.pow 15 3)))
                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))))
                       (Tropic.Lin.plus _ _ _ _ _ q25 _ q29) 1 (@Tropic.checked q4 q18 _ 15 rfl rfl) (Tropic.Step.pos_one q4) :)
                  have q32 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q31)
                  let q33 := Tropic.Step.two q4
                  have q34 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Ej 17) q6)
                  have q35 := Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q4 q18 1 q6 15 rfl rfl) _ _ (Tropic.spot_intro q4 q18 0 q13 15 rfl rfl) (Tropic.Step.cost_lb q4 q6) (Tropic.Step.cmp_link _ q33 _ _ q32 q11) q34
                  have q36 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ q6 _ (@Tropic.spot_intro q4 _ 0 _ 15 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ q6 (@Tropic.Mag.rootMark q4 _))) _ q35
                  have q38 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q18 5 q7 15 rfl rfl)
                  have q39 := Tropic.Mag.ofUnit _ _ q33 _ (Tropic.Mag.negUnit _ _ _ q38)
                  have q42 := fun (q40 : Tropic.Good q4 false false q14) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q40)
                  have q47 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q18 _ _ (@Tropic.spot_intro q4 q18 11 _ 15 rfl rfl) _ _ (Tropic.spot_intro q4 q18 10 (Ej 50) 15 rfl rfl) _ _ (@Tropic.spot_intro q4 q18 12 _ 15 rfl rfl)
                    (@Tropic.Op.subRow q4 _ _)) _ (@Tropic.Lin.rzNeg q4 q18 _ (@Tropic.Lin.radd q4 q18 _ _ (@Tropic.spot_intro q4 q18 13 _ 15 rfl rfl) q17 _ (Tropic.spot_intro q4 q18 9 q17 15 rfl rfl) _ _
                    (@Tropic.spot_intro q4 q18 12 _ 15 rfl rfl) (@Tropic.Op.subRow q4 _ q17)))
                  have q50 := Tropic.spot_intro q4 q18 11 (Tropic.Op.sub q4 (Ej 0) (Ej 50)) 15 rfl rfl
                  have q51 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (Ej 0) (Ej 50))) (Tropic.Op.leSub q4 (Ej 0) (Ej 50)) (@And.left _ _ (@Ej_trigger _))
                  have q52 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 (Ej 0) q17)) (Tropic.Op.eqSub q4 (Ej 0) q17) (And.left (And.right (Ej_trigger 0)))
                  have q53 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (@Tropic.spot_intro q4 q18 13 _ 15 rfl rfl) (Tropic.Step.of_zero _ _ false q52)
                  have q54 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11))) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q50 q51) (Tropic.Pack.spot (Nat.pow 15 13)) q53
                  have q56 := fun (q46 : ¬Tropic.Promo q4 true q17 (Ej 50)) => have q48 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q18 10 (Ej 50) 15 rfl rfl) q46 :); have q49 := (Tropic.Lin.plus _ _ _ _ _
                    (Tropic.Lin.ofZero _ _ true q17 _ q47) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))) q48 :);
                    (Tropic.Lin.finish q4 q18 true q17 true (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.spot_intro q4 q18 9 q17 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                       (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13))
                       (Tropic.Pack.spot (Nat.pow 15 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 15 11))) (Tropic.Pack.spot (Nat.pow 15 13)))) (Tropic.Lin.plus _ _ _ _ _ q49 _ q54) 0 (@Tropic.checked q4 q18 _ 15 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ q17) (@And.left _ _ (@Q_large _))) :)
                  have q57 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q56)
                  have q60 := fun (q58 : Tropic.Good q4 false false q17) => @Iff.mp (0 < q17) (¬Tropic.Good q4 true true q17) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q17) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q4 q17 true q58)
                  have q61 := Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q4 q18 9 q17 15 rfl rfl) _ _ (Tropic.spot_intro q4 q18 10 (Ej 50) 15 rfl rfl) q57 q60 (Tropic.Mag.rootMark q4 q33)
                  have q62 := @Iff.mp _ (¬Tropic.Cmp q4 q33 q17 q7) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                  have q63 := Tropic.checked q4 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                    (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9)))))) 15 rfl rfl
                  have q65 := fun (q37 : Tropic.Cmp q4 q33 q14 q7) => have q43 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q18 2 q14 15 rfl rfl) _ _ (Tropic.spot_intro q4 q18 5 q7 15 rfl rfl) q37 q42
                    (Tropic.Mag.rootMark q4 q33) :); have q44 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q18 2 q14 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q39 _ q43) (@Tropic.checked q4 q18 _ 15 rfl rfl) :);
                    have q45 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q18 10 (Ej 50) 15 rfl rfl) _ _ (Tropic.spot_intro q4 q18 5 q7 15 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10) q44 :);
                    have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q18 5 q7 15 rfl rfl) _ _ (Tropic.spot_intro q4 q18 9 q17 15 rfl rfl) q62 q11 _ (Tropic.Mag.plus _ _ _ _ q45 _ q61) q63 :); (Tropic.Mag.finish _ _ q64 :)
                  have q66 := Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q4 q18 2 q14 15 rfl rfl) _ _ (Tropic.spot_intro q4 q18 3 q5 15 rfl rfl) (Tropic.Step.cost_ub _ _ q65) q42 q34
                  have q69 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzPlus q4 q18 _ (@Tropic.Lin.rscale q4 q18 _ _ (Tropic.spot_intro q4 q18 6 2 15 rfl rfl) q7 _ (Tropic.spot_intro q4 q18 5 q7 15 rfl rfl) 1 2
                    (@Tropic.Op.castRow q4 2)) _ q21)
                  have q73 := fun (q68 : ¬Tropic.Promo q4 true q7 q5) => have q70 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q18 3 q5 15 rfl rfl) q68 :); have q71 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 15 3))) q70 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q27 q28) :);
                    (Tropic.Lin.finish q4 q18 true q7 true (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.spot_intro q4 q18 5 q7 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                       (Nat.pow 15 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 5)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap
                       (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))))) (Tropic.Lin.plus _ _ _ _ _ q69 _ q71) 1
                       (@Tropic.checked q4 q18 _ 15 rfl rfl) (Tropic.Step.pos_one q4) :)
                  have q74 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q73)
                  have q78 := Tropic.checked q4 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 15 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.spot (Nat.pow 15 7)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                    (Nat.pow 15 3))) 1))) 15 rfl rfl
                  have q80 := fun (q67 : ¬Tropic.Cmp q4 q33 q5 q6) => have q75 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q18 1 q6 15 rfl rfl) q67 :); have q76 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 15 1))) q75 (Tropic.Pack.spot (Nat.pow 15 7)) (@Tropic.Lin.ofGood q4 q18 _ q5 _ _ _ q19 q26) :); have q77 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q18 _ q5 _
                    (Tropic.Lin.rzNeg _ _ _ q20)) _ q76 :); (Tropic.Lin.finish q4 q18 true q5 true (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.spot_intro q4 q18 3 q5 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.spot (Nat.pow 15 7)))) q77 0 q78 q74 :)
                  have q81 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q73)
                  have q82 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q18 3 q5 15 rfl rfl) _ _ (Tropic.spot_intro q4 q18 1 q6 15 rfl rfl) (Classical.byContradiction q80) (Tropic.Step.cmp_link _ q33 _ _ q81 q11) q34
                  have q83 := Tropic.Mag.plus _ _ _ _ q36 _ (Tropic.Mag.plus _ _ _ _ q66 _ q82)
                  have q84 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 2 _ 15 rfl rfl) _ q83 (@Tropic.checked q4 q18 _ 15 rfl rfl)
                  have q85 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q18 10 (Ej 50) 15 rfl rfl) _ _ (Tropic.spot_intro q4 q18 5 q7 15 rfl rfl) (And.right (EjS_cmp 50)) (Tropic.Step.cmp_z _ _ _ _ q10) q84
                  have q86 := Tropic.checked q4 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5))
                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))))) 15 rfl rfl
                  have q87 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q18 5 q7 15 rfl rfl) _ _ (Tropic.spot_intro q4 q18 10 (Ej 50) 15 rfl rfl) q10 q11 _ q85 q86
                  have q88 := Tropic.spot_intro q4 q18 14 (Scale.v (EjS 17)) 15 rfl rfl
                  have q90 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzPlus q4 q18 _ (@Tropic.Lin.rscale q4 q18 _ _ (Tropic.spot_intro q4 q18 6 2 15 rfl rfl) q7 _ (Tropic.spot_intro q4 q18 5 q7 15 rfl rfl) 1 2
                    (@Tropic.Op.castRow q4 2)) _ (@Tropic.Lin.radd q4 q18 _ _ (@Tropic.spot_intro q4 q18 15 _ 15 rfl rfl) _ _ q88 _ _ (Tropic.spot_intro q4 q18 6 2 15 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
                  have q91 := Tropic.spot_intro q4 q18 15 (Tropic.Op.sub q4 2 (Scale.v (EjS 17))) 15 rfl rfl
                  have q92 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 (Scale.v (EjS 17)))) (Tropic.Op.leSub q4 2 (Scale.v (EjS 17))) (Scale.two_le (EjS 17))
                  have q95 := fun (q89 : ¬Tropic.Promo q4 true q7 (Scale.v (EjS 17))) => have q93 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 14))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q88 q89)
                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 15))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q91 q92) :);
                    (Tropic.Lin.finish q4 q18 true q7 true (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.spot_intro q4 q18 5 q7 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                       (Nat.pow 15 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 5)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 15)) (Tropic.Pack.spot (Nat.pow 15 14)))
                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 15)))))
                       (Tropic.Lin.plus _ _ _ _ _ q90 _ q93) 1 (@Tropic.checked q4 q18 _ 15 rfl rfl) (Tropic.Step.pos_one q4) :)
                  have q96 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q95)
                  have q97 := Tropic.Mag.weak _ _ _ _ _ _ q88 _ _ (Tropic.spot_intro q4 q18 5 q7 15 rfl rfl) (@And.left _ _ (@EjS_cmp _)) (Tropic.Step.cmp_link _ q33 _ _ q96 q11) (@Tropic.Mag.leftMark q4 _ _ q6 (@Tropic.Mag.rootMark q4 _))
                  have q100 := fun (q8 : ¬Tropic.Cmp q4 q6 (Scale.v (EjS 17)) q7) => have q98 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q18 5 q7 15 rfl rfl) _ _ q88 q8 q11 _ q97 (@Tropic.checked q4 q18 _ 15 rfl rfl) :);
                    (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q87 q98) :)
                  have q106 := fun (q104 : Tropic.Good q4 false false q13) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q104)
                  have q110 := Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q4 q18 1 q6 15 rfl rfl) _ _ (Tropic.spot_intro q4 q18 0 q13 15 rfl rfl) (Tropic.Step.cost_lb q4 q6) (Tropic.Step.cmp_link _ q33 _ _ q32 q11)
                    (Tropic.Mag.rootMark q4 q33)
                  have q116 := fun (q103 : Tropic.Cmp q4 q33 q13 q7) => have q107 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q18 0 q13 15 rfl rfl) _ _ (Tropic.spot_intro q4 q18 5 q7 15 rfl rfl) q103 q106
                    (Tropic.Mag.rootMark q4 q33) :); have q108 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q18 0 q13 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q39 _ q107) (@Tropic.checked q4 q18 _ 15 rfl rfl) :);
                    have q109 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q4 q18 0 q13 15 rfl rfl) q108 :); have q111 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q109 _ q110) _ (@Tropic.Mag.plus q4 q18 q33 _
                    (@Tropic.Mag.weak q4 q18 q33 q33 q14 _ (Tropic.spot_intro q4 q18 2 q14 15 rfl rfl) q5 _ (Tropic.spot_intro q4 q18 3 q5 15 rfl rfl) (Tropic.Step.cost_ub _ _ q65) q42 (Tropic.Mag.rootMark q4 q33)) _
                    (@Tropic.Mag.weak q4 q18 q33 q33 q5 _ (Tropic.spot_intro q4 q18 3 q5 15 rfl rfl) q6 _ (Tropic.spot_intro q4 q18 1 q6 15 rfl rfl) (Classical.byContradiction q80) (Tropic.Step.cmp_link _ q33 _ _ q81 q11)
                    (Tropic.Mag.rootMark q4 q33))) :); have q112 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q18 2 q14 15 rfl rfl) _ q111 (@Tropic.checked q4 q18 _ 15 rfl rfl) :); have q113 := (Tropic.Mag.marked _ _ _ _ _
                    (Tropic.spot_intro q4 q18 2 q14 15 rfl rfl) q112 :); have q114 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q33 _ q38) _ q113 :); have q115 := (Tropic.Mag.forceOut _ _ _ _ _ _
                    (Tropic.spot_intro q4 q18 5 q7 15 rfl rfl) _ _ (Tropic.spot_intro q4 q18 2 q14 15 rfl rfl) q65 q11 _ q114 (@Tropic.checked q4 q18 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q115 :)
                  have q117 := Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q4 q18 0 q13 15 rfl rfl) _ _ (Tropic.spot_intro q4 q18 1 q6 15 rfl rfl) (Tropic.Step.cost_ub _ _ q116) q106 (Tropic.Mag.twoMark q4 q5)
                  have q118 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q4 q18 2 q14 15 rfl rfl) (Tropic.Mag.rootMark q4 q5)
                  have q119 := Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q4 q18 3 q5 15 rfl rfl) _ _ (Tropic.spot_intro q4 q18 2 q14 15 rfl rfl) (Tropic.Step.cost_lb q4 q5) (Tropic.Step.cmp_link _ q33 _ _ q81 q11)
                    (Tropic.Mag.twoMark q4 q5)
                  have q121 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q18 _ (@Tropic.Lin.rscale q4 q18 _ _ (Tropic.spot_intro q4 q18 6 2 15 rfl rfl) q7 _ (Tropic.spot_intro q4 q18 5 q7 15 rfl rfl) 1 2 (@Tropic.Op.castRow q4 2))) _
                    (@Tropic.Lin.rzNeg q4 q18 _ (@Tropic.Lin.radd q4 q18 q16 _ (Tropic.spot_intro q4 q18 4 q16 15 rfl rfl) q6 _ (Tropic.spot_intro q4 q18 1 q6 15 rfl rfl) _ _ (Tropic.spot_intro q4 q18 6 2 15 rfl rfl)
                    (@Tropic.Op.subRow q4 _ q6)))
                  have q123 := Tropic.Mag.ofUnit _ _ (Ej 17) _ (Tropic.Mag.negUnit _ _ _ q38)
                  have q124 := Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q4 q18 2 q14 15 rfl rfl) _ _ (Tropic.spot_intro q4 q18 3 q5 15 rfl rfl) (Tropic.Step.cost_ub _ _ q65) q42 (Tropic.Mag.twoMark q4 (Ej 17))
                  have q125 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q18 3 q5 15 rfl rfl) _ _ (Tropic.spot_intro q4 q18 1 q6 15 rfl rfl) (Classical.byContradiction q80) (Tropic.Step.cmp_link _ q33 _ _ q81 q11)
                    (Tropic.Mag.twoMark q4 (Ej 17))
                  have q131 := fun (q122 : Tropic.Cmp q4 q33 q6 q7) => have q126 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q18 1 q6 15 rfl rfl) _ _ (Tropic.spot_intro q4 q18 5 q7 15 rfl rfl) q122
                    (Tropic.Step.cmp_link _ q33 _ _ q32 q11) (Tropic.Mag.twoMark q4 (Ej 17)) :); have q127 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q123 _ q124) _ (Tropic.Mag.plus _ _ _ _ q125 _ q126) :);
                    have q128 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q18 2 q14 15 rfl rfl) _ q127 (@Tropic.checked q4 q18 _ 15 rfl rfl) :); have q129 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q18 10
                    (Ej 50) 15 rfl rfl) _ _ (Tropic.spot_intro q4 q18 5 q7 15 rfl rfl) (And.right (EjS_cmp 50)) (Tropic.Step.cmp_z _ _ _ _ q10) q128 :); have q130 := (Tropic.Mag.forceOut _ _ _ _ _ _
                    (Tropic.spot_intro q4 q18 5 q7 15 rfl rfl) _ _ (Tropic.spot_intro q4 q18 10 (Ej 50) 15 rfl rfl) q10 q11 _ q129 q86 :); (Tropic.Mag.finish _ _ q130 :)
                  have q132 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q18 5 q7 15 rfl rfl) q131
                  have q133 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) q132 2
                  have q137 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q31)
                  have q139 := fun (q120 : ¬Tropic.Cmp q4 q33 q6 q16) => have q134 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q4 q18 4 q16 15 rfl rfl) q120 :); have q135 := (Tropic.Lin.plus _ _ _ _ _ q133
                    (Tropic.Pack.spot (Nat.pow 15 4)) q134 :); have q136 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q121) _ q135 :);
                    (Tropic.Lin.finish q4 q18 true q6 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q4 q18 1 q6 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                       (Tropic.Pack.spot (Nat.pow 15 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 5)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4))
                       (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) 2) (Tropic.Pack.spot
                       (Nat.pow 15 4)))) q136 0 (@Tropic.checked q4 q18 _ 15 rfl rfl) q137 :)
                  have q140 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q18 1 q6 15 rfl rfl) _ _ (Tropic.spot_intro q4 q18 4 q16 15 rfl rfl) (Classical.byContradiction q139) (Tropic.Step.cmp_link _ q33 _ _ q32 q11)
                    (Tropic.Mag.twoMark q4 q5)
                  have q142 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q4 q18 6 2 15 rfl rfl) _ _ (Tropic.spot_intro q4 q18 5 q7 15 rfl rfl) _ _ (Tropic.Op.castRow q4 2)
                  have q143 := Tropic.Lin.rzPlus _ _ _ q142 _ (@Tropic.Lin.rzPlus q4 q18 _ (@Tropic.Lin.radd q4 q18 q16 _ (Tropic.spot_intro q4 q18 4 q16 15 rfl rfl) q6 _ (Tropic.spot_intro q4 q18 1 q6 15 rfl rfl) _ _
                    (Tropic.spot_intro q4 q18 6 2 15 rfl rfl) (@Tropic.Op.subRow q4 _ q6)) _ q20)
                  have q146 := fun (q144 : ¬Tropic.Good q4 true false q7) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q144)
                  have q147 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q4 q18 5 q7 15 rfl rfl) (Classical.byContradiction q146)
                  have q148 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 5)) q147 2
                  have q149 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q143) _ q148
                  have q151 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q6 q5) rfl)
                  have q156 := fun (q153 : Tropic.Good q4 true false q16) => have q154 := (Tropic.Step.sign_zero _ _ q153 (@Iff.mp _ _ (@Tropic.Op.leSub q4 _ q6) (@Scale.two_le _)) :);
                    (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q139) (Tropic.Step.cmp_link _ q33 _ _ q32 q11) q154 :)
                  have q158 := fun (q141 : ¬Tropic.Cmp q4 q33 q16 q5) => have q150 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q18 3 q5 15 rfl rfl) q141 :); have q152 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 15 3))) q150 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q19 q151) :);
                    (Tropic.Lin.finish q4 q18 true q16 false (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.spot_intro q4 q18 4 q16 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                       (Tropic.Pack.spot (Nat.pow 15 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 5)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4))
                       (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap
                       (Tropic.Pack.spot (Nat.pow 15 1)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 5)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 15 7))))) (Tropic.Lin.plus _ _ _ _ _ q149 _ q152) 0 (@Tropic.checked q4 q18 _ 15 rfl rfl) q156 :)
                  have q159 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q139) (Tropic.Step.cmp_link _ q33 _ _ q32 q11)
                  have q160 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q18 4 q16 15 rfl rfl) _ _ (Tropic.spot_intro q4 q18 3 q5 15 rfl rfl) (Classical.byContradiction q158) q159 (Tropic.Mag.twoMark q4 q5)
                  have q161 := Tropic.Mag.plus _ _ _ _ q119 _ (Tropic.Mag.plus _ _ _ _ q140 _ q160)
                  have q162 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q117 _ q118) _ q161
                  have q163 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q18 0 q13 15 rfl rfl) _ q162 (@Tropic.checked q4 q18 _ 15 rfl rfl)
                  have q164 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q4 q18 0 q13 15 rfl rfl) q163
                  have q165 := Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q4 q18 1 q6 15 rfl rfl) _ _ (Tropic.spot_intro q4 q18 0 q13 15 rfl rfl) (Tropic.Step.cost_lb q4 q6) (Tropic.Step.cmp_link _ q33 _ _ q32 q11)
                    (Tropic.Mag.twoMark q4 q5)
                  have q166 := Tropic.Mag.ofUnit _ _ q5 _ q38
                  have q167 := Tropic.Mag.plus _ _ _ _ q164 _ q165
                  have q169 := fun (q1 : ¬(EjS 17 ≤ level high ∧ level high ≤ EjS 50)) => have q102 := (fun (q2 : Tropic.Cmp q4 q5 q6 q7) => have q101 := (@And.intro (EjS 17 ≤ level high) (level high ≤ EjS 50)
                    (Classical.byContradiction q100) q2 :); (q1 q101 :) :); have q168 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 5 _ 15 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 15 rfl rfl) q102 q11 _
                    (Tropic.Mag.plus _ _ _ _ q166 _ q167) (@Tropic.checked q4 q18 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q168 :)
                  exact Classical.byContradiction q169))

namespace StageSize

abbrev U := QS 200000000
abbrev R := QS 300000000
abbrev H := QS 400000000
abbrev floorG := SlackS 600000000
abbrev ceilG := EjS 54

/-- Number of nominal unit-width rolls of tape (see `Pitch.offset` for actual width). -/
abbrev rolls := QN 500000000

end StageSize

open StageSize

/-- Underlying arithmetic data (also extractable from a hyper-Scenery). -/
structure StageData where
  k : NF
  kit : k.kits
  K0 : ℝˢ
  n : ℕˢ
  bar : ℝˢ
  L : Obj.{0}
  primes : HFinset hPrimes
  q : HPrime
  [fin : HFinite L]
  [nonempty : Nonempty L]

attribute [instance] StageData.fin StageData.nonempty

structure StageLimits (z : StageData) : Prop where
  complex : (Transfer.Prog.readProp ((_ : PUnit.{1}) × StationField) (fun ρ => NumberField.IsTotallyComplex (delta% ρ.2).K) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty (delta% z.1)))
  bound_K0 : 10^12 ≤ z.K0 ∧ z.K0 ≼ 1
  bar : z.bar = R.v
  n : z.n = QN 1000000000
  lanes : (hcard z.L : ℝˢ) ≤ Cloud 640000000
  q_mem : z.q ∈ z.primes
  small : U.Light z.primes
  num (p : HPrime) : p ∈ z.primes → p.num ≤ Q 100000000
  log_dg : U.Mod (hlog z.k.dg)
  rd : U.Mod z.k.rd
  kit : U.Mod (z.k.kitCost z.kit)
  ram (p : HPrime) : z.k.Ram p → p ∈ z.primes

/-- Shared arithmetic parameters. -/
structure Soundstage extends StageData where
  size : StageLimits toStageData

namespace Soundstage
variable (z : Soundstage)

abbrev ambient : Ambient where
  k := z.k
  kit := z.kit
  complex := z.size.complex
  K0 := z.K0
  bound_K0 := ⟨le_trans (by norm_num) z.size.bound_K0.1, z.size.bound_K0.2⟩

/-- Precision range. -/
abbrev params (G sharp : Scale) (roomy : Bool)
    (hG : floorG ≤ G) (h : G ≤ sharp) (h' : sharp ≤ ceilG) : Params where
  toAmbient := z.ambient
  G := G
  sharp := sharp
  sharp_ge := h
  h := H
  r := R
  bar := z.bar
  u := U
  gaps := by (set_option backward.isDefEq.respectTransparency false in
              let q2 := Scale.v U
              let q3 := z.bar
              have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
              let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
              let q7 := Tropic.Step.two q6
              let q8 := Tropic.Step.cost q6 (Scale.v ⊥)
              let q9 := Tropic.Step.one q6
              let q11 := Tropic.Step.cost q6 q2
              have q12 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 54 rfl)
              have q13 := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 0) (Ej 54) q9) (@Iff.refl _) q12
              have q14 := Tropic.Step.cmp_link q6 (Scale.v ceilG) (Ej 54) q9 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q13)
              let q16 := Q 200000000
              let q17 := Tropic.Step.zero q6
              have q19 := fun (q15 : Tropic.Good q6 false false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q6 true true q16) (Tropic.Op.ltNot q6 q17 q16) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q6 q16 true q15)
              let q20 := Scale.v R
              let q21 := Tropic.Step.cost q6 q20
              have q22 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
              let q23 := Tropic.Op.sub q6 2 q20
              let q24 := Scale.v H
              let q25 := Tropic.Step.cost q6 q24
              let q26 := Tropic.Step.cost q6 (Scale.v G)
              let q27 := Tropic.Step.cost q6 (Scale.v floorG)
              let q28 := Slack 600000000
              let q29 := Q 509999999
              let q30 : (Tropic.Basis q6) := { base := 15, env := Tropic.fork q6 13 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => q9) fun h => Scale.v ⊥)) (Tropic.fork q6 4 (Tropic.fork q6 3
                                                 (fun h => q11) fun h => q2) (Tropic.fork q6 5 (fun h => q21) fun h => q3))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => q20) (Tropic.fork q6 8 (fun h => Q 300000000) fun h => q16))
                                                 (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => 2) fun h => Tropic.Op.sub q6 2 q2) (Tropic.fork q6 12 (fun h => Tropic.Op.sub q6 q3 q20) fun h => q23)))) (Tropic.fork q6 20 (Tropic.fork q6 16
                (Tropic.fork q6 14 (fun h => q25) (Tropic.fork q6 15 (fun h => q24) fun h => Q 400000000)) (Tropic.fork q6 18 (Tropic.fork q6 17 (fun h => Tropic.Op.sub q6 2 q24) fun h => q26) (Tropic.fork q6 19 (fun h => Scale.v G)
                fun h => q27))) (Tropic.fork q6 23 (Tropic.fork q6 21 (fun h => Scale.v floorG) (Tropic.fork q6 22 (fun h => q28) fun h => q29)) (Tropic.fork q6 25 (Tropic.fork q6 24 (fun h => Tropic.Step.cost q6 q29) fun h =>
                Tropic.Op.sub q6 2 (Scale.v G)) (Tropic.fork q6 26 (fun h => Tropic.Op.sub q6 2 (Scale.v floorG)) fun h => Tropic.Op.sub q6 (Scale.v ⊥) 2)))) }
              have q31 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q30 1 q9 15 rfl rfl)
              have q32 := Tropic.Mag.ofUnit _ _ q7 _ (Tropic.Mag.negUnit _ _ _ q31)
              have q35 := fun (q33 : Tropic.Good q6 false false q11) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q33)
              have q39 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q16 q9) (@Iff.refl _) (@And.right _ _ (@Q_large _))
              have q40 := Tropic.checked q6 q30 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1))
                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))))) 15 rfl rfl
              have q42 := fun (q10 : Tropic.Cmp q6 q7 q11 q9) => have q36 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q30 3 q11 15 rfl rfl) _ _ (Tropic.spot_intro q6 q30 1 q9 15 rfl rfl) q10 q35 (Tropic.Mag.rootMark q6 q7) :);
                have q37 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 3 q11 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q32 _ q36) (@Tropic.checked q6 q30 _ 15 rfl rfl) :); have q38 := (Tropic.Mag.weak _ _ _ _ _ _
                (Tropic.spot_intro q6 q30 9 q16 15 rfl rfl) _ _ (Tropic.spot_intro q6 q30 1 q9 15 rfl rfl) (And.right (QS_cmp 200000000)) q19 q37 :); have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _
                (Tropic.spot_intro q6 q30 1 q9 15 rfl rfl) _ _ (Tropic.spot_intro q6 q30 9 q16 15 rfl rfl) q39 q14 _ q38 q40 :); (Tropic.Mag.finish _ _ q41 :)
              have q45 := Tropic.spot_intro q6 q30 8 (Q 300000000) 15 rfl rfl
              have q46 := @Nat.le_of_ble_eq_true (Nat.succ 200000000) 300000000 rfl
              have q47 := @Iff.mp _ (¬Tropic.Cmp q6 q16 (Q 300000000) q9) (@Iff.refl _) (Q_gap q46)
              have q48 := Tropic.Mag.ofUnit _ _ q16 _ (Tropic.Mag.negUnit _ _ _ q31)
              have q50 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q30 _ (@Tropic.Lin.radd q6 q30 _ _ (@Tropic.spot_intro q6 q30 12 _ 15 rfl rfl) q20 _ (@Tropic.spot_intro q6 q30 7 q20 15 rfl rfl) q3 _
                (Tropic.spot_intro q6 q30 6 q3 15 rfl rfl) (@Tropic.Op.subRow q6 q3 q20))) _ (@Tropic.Lin.rzPlus q6 q30 _ (@Tropic.Lin.rscale q6 q30 _ _ (@Tropic.spot_intro q6 q30 10 _ 15 rfl rfl) q9 _
                (Tropic.spot_intro q6 q30 1 q9 15 rfl rfl) 1 2 (@Tropic.Op.castRow q6 2)) _ (@Tropic.Lin.radd q6 q30 q23 _ (@Tropic.spot_intro q6 q30 13 q23 15 rfl rfl) q20 _ (@Tropic.spot_intro q6 q30 7 q20 15 rfl rfl) _ _
                (@Tropic.spot_intro q6 q30 10 _ 15 rfl rfl) (@Tropic.Op.subRow q6 _ q20)))
              have q53 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q3 q20) (@StageLimits.bar _ (@size z)))
              have q54 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (@Tropic.spot_intro q6 q30 12 _ 15 rfl rfl) q53
              have q55 := @Iff.mp _ (Tropic.Good q6 true true q23) (Tropic.Op.leSub q6 2 q20) (Scale.two_le (QS 300000000))
              have q56 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q6 q30 13 q23 15 rfl rfl) q55
              have q57 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 12)) q54 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))) q56
              have q59 := fun (q49 : ¬Tropic.Promo q6 true q9 q3) => have q51 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q30 6 q3 15 rfl rfl) q49 :); have q52 := (Tropic.Lin.plus _ _ _ _ _
                (Tropic.Lin.ofZero _ _ true q9 _ q50) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) q51 :);
                (Tropic.Lin.finish q6 q30 true q9 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q6 q30 1 q9 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                   (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 10)) 1)
                   (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                   (Nat.pow 15 10)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13)))))
                   (Tropic.Lin.plus _ _ _ _ _ q52 _ q57) 1 (@Tropic.checked q6 q30 _ 15 rfl rfl) (Tropic.Step.pos_one q6) :)
              have q60 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q59)
              have q61 := Tropic.Mag.weak _ _ _ q7 _ _ (Tropic.spot_intro q6 q30 3 q11 15 rfl rfl) _ _ (Tropic.spot_intro q6 q30 4 q2 15 rfl rfl) (Tropic.Step.cost_ub _ _ q42) q35 (Tropic.Mag.twoMark q6 q16)
              have q63 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzPlus q6 q30 _ (@Tropic.Lin.rscale q6 q30 _ _ (@Tropic.spot_intro q6 q30 10 _ 15 rfl rfl) q9 _ (Tropic.spot_intro q6 q30 1 q9 15 rfl rfl) 1 2
                (@Tropic.Op.castRow q6 2)) _ (@Tropic.Lin.radd q6 q30 _ _ (@Tropic.spot_intro q6 q30 11 _ 15 rfl rfl) q2 _ (Tropic.spot_intro q6 q30 4 q2 15 rfl rfl) _ _ (@Tropic.spot_intro q6 q30 10 _ 15 rfl rfl)
                (@Tropic.Op.subRow q6 _ q2)))
              have q65 := Tropic.spot_intro q6 q30 11 (Tropic.Op.sub q6 2 q2) 15 rfl rfl
              have q66 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 2 q2)) (Tropic.Op.leSub q6 2 q2) (Scale.two_le (QS 200000000))
              have q69 := fun (q62 : ¬Tropic.Promo q6 true q9 q2) => have q64 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q30 4 q2 15 rfl rfl) q62 :); have q67 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                (Nat.pow 15 4))) q64 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q65 q66) :);
                (Tropic.Lin.finish q6 q30 true q9 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q6 q30 1 q9 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                   (Nat.pow 15 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap
                   (Tropic.Pack.spot (Nat.pow 15 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11))))) (Tropic.Lin.plus _ _ _ _ _ q63 _ q67) 1
                   (@Tropic.checked q6 q30 _ 15 rfl rfl) (Tropic.Step.pos_one q6) :)
              have q70 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q69)
              have q71 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q30 4 q2 15 rfl rfl) _ _ (Tropic.spot_intro q6 q30 1 q9 15 rfl rfl) (@And.left _ _ (QS_cmp 200000000)) (Tropic.Step.cmp_link _ q7 _ _ q70 q14)
                (Tropic.Mag.rootMark q6 q16)
              have q72 := Tropic.Mag.plus _ _ _ _ q48 _ (Tropic.Mag.plus _ _ _ _ q61 _ q71)
              have q73 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q30 3 q11 15 rfl rfl) _ q72 (@Tropic.checked q6 q30 _ 15 rfl rfl)
              have q78 := fun (q76 : Tropic.Good q6 false false q21) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q76)
              have q83 := fun (q75 : Tropic.Cmp q6 q7 q21 q9) => have q79 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q30 5 q21 15 rfl rfl) _ _ (Tropic.spot_intro q6 q30 1 q9 15 rfl rfl) q75 q78 (Tropic.Mag.twoMark q6 q16) :);
                have q80 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q30 5 q21 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q48 _ q79) (@Tropic.checked q6 q30 _ 15 rfl rfl) :); have q81 := (Tropic.Mag.weak _ _ _ _ _ _ q45 _ _
                (Tropic.spot_intro q6 q30 1 q9 15 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q47) q80 :); have q82 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q30 1 q9 15 rfl rfl) _ _ q45 q47 q14 _ q81
                (@Tropic.checked q6 q30 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q82 :)
              have q84 := Tropic.Mag.weak _ _ _ q7 _ _ (Tropic.spot_intro q6 q30 5 q21 15 rfl rfl) _ _ (Tropic.spot_intro q6 q30 7 q20 15 rfl rfl) (Tropic.Step.cost_ub _ _ q83) q78 (Tropic.Mag.twoMark q6 q16)
              have q86 := Tropic.Lin.ofZero _ _ true q20 _ (@Tropic.Lin.rzNeg q6 q30 _ (@Tropic.Lin.radd q6 q30 _ _ (@Tropic.spot_intro q6 q30 12 _ 15 rfl rfl) q20 _ (Tropic.spot_intro q6 q30 7 q20 15 rfl rfl) q3 _
                (Tropic.spot_intro q6 q30 6 q3 15 rfl rfl) (@Tropic.Op.subRow q6 q3 q20)))
              have q90 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzPlus q6 q30 _ (@Tropic.Lin.rscale q6 q30 _ _ (@Tropic.spot_intro q6 q30 10 _ 15 rfl rfl) q9 _ (Tropic.spot_intro q6 q30 1 q9 15 rfl rfl) 1 2
                (@Tropic.Op.castRow q6 2)) _ (@Tropic.Lin.radd q6 q30 q23 _ (Tropic.spot_intro q6 q30 13 q23 15 rfl rfl) q20 _ (Tropic.spot_intro q6 q30 7 q20 15 rfl rfl) _ _ (@Tropic.spot_intro q6 q30 10 _ 15 rfl rfl)
                (@Tropic.Op.subRow q6 _ q20)))
              have q94 := fun (q89 : ¬Tropic.Promo q6 true q9 q20) => have q91 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q30 7 q20 15 rfl rfl) q89 :); have q92 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                (Tropic.Pack.spot (Nat.pow 15 7))) q91 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))) q56 :);
                (Tropic.Lin.finish q6 q30 true q9 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q6 q30 1 q9 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                   (Nat.pow 15 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap
                   (Tropic.Pack.spot (Nat.pow 15 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))))) (Tropic.Lin.plus _ _ _ _ _ q90 _ q92) 1
                   (@Tropic.checked q6 q30 _ 15 rfl rfl) (Tropic.Step.pos_one q6) :)
              have q95 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q94)
              have q97 := fun (q85 : ¬Tropic.Cmp q6 q7 q20 q3) => have q87 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q30 6 q3 15 rfl rfl) q85 :); have q88 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                (Tropic.Pack.spot (Nat.pow 15 6))) q87 (Tropic.Pack.spot (Nat.pow 15 12)) (@Tropic.Lin.ofGood q6 q30 _ q20 _ _ _ (@Tropic.spot_intro q6 q30 12 _ 15 rfl rfl) q53) :);
                (Tropic.Lin.finish q6 q30 true q20 true (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.spot_intro q6 q30 7 q20 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 12))
                   (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.spot (Nat.pow 15 12))))
                   (Tropic.Lin.plus _ _ _ _ _ q86 _ q88) 0 (@Tropic.checked q6 q30 _ 15 rfl rfl) q95 :)
              have q98 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q94)
              have q99 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q30 7 q20 15 rfl rfl) _ _ (Tropic.spot_intro q6 q30 6 q3 15 rfl rfl) (Classical.byContradiction q97) (Tropic.Step.cmp_link _ q7 _ _ q98 q14)
                (Tropic.Mag.twoMark q6 q16)
              have q103 := Tropic.checked q6 q30 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1))
                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))))) 15 rfl rfl
              have q105 := fun (q44 : Tropic.Cmp q6 q2 q3 q9) => have q74 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q30 6 q3 15 rfl rfl) _ _ (Tropic.spot_intro q6 q30 1 q9 15 rfl rfl) q44
                (Tropic.Step.cmp_link _ q7 _ _ q60 q14) q73 :); have q100 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q48 _ q74) _ (Tropic.Mag.plus _ _ _ _ q84 _ q99) :); have q101 := (Tropic.Mag.forceMark _ _ _ _ _
                (Tropic.spot_intro q6 q30 5 q21 15 rfl rfl) _ q100 (@Tropic.checked q6 q30 _ 15 rfl rfl) :); have q102 := (Tropic.Mag.weak _ _ _ _ _ _ q45 _ _ (Tropic.spot_intro q6 q30 1 q9 15 rfl rfl) (@And.right _ _ (@QS_cmp _))
                (Tropic.Step.cmp_z _ _ _ _ q47) q101 :); have q104 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q30 1 q9 15 rfl rfl) _ _ q45 q47 q14 _ q102 q103 :); (Tropic.Mag.finish _ _ q104 :)
              have q106 := @Iff.mpr _ (¬Tropic.Cmp q6 q2 q3 q9) (Iff.refl (¬Grow q2 q3 1)) q105
              have q108 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q6 q30 5 q21 15 rfl rfl) (Tropic.Mag.rootMark q6 q20)
              have q109 := Tropic.Mag.ofUnit _ _ q20 _ q31
              have q110 := Tropic.Mag.weak _ _ _ q7 _ _ (Tropic.spot_intro q6 q30 7 q20 15 rfl rfl) _ _ (Tropic.spot_intro q6 q30 5 q21 15 rfl rfl) (Tropic.Step.cost_lb q6 q20) (Tropic.Step.cmp_link _ q7 _ _ q98 q14)
                (Tropic.Mag.twoMark q6 q20)
              have q112 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q30 _ (@Tropic.Lin.rscale q6 q30 _ _ (@Tropic.spot_intro q6 q30 10 _ 15 rfl rfl) q9 _ (Tropic.spot_intro q6 q30 1 q9 15 rfl rfl) 1 2 (@Tropic.Op.castRow q6 2))) _
                (@Tropic.Lin.rzNeg q6 q30 _ (@Tropic.Lin.radd q6 q30 q23 _ (Tropic.spot_intro q6 q30 13 q23 15 rfl rfl) q20 _ (Tropic.spot_intro q6 q30 7 q20 15 rfl rfl) _ _ (@Tropic.spot_intro q6 q30 10 _ 15 rfl rfl)
                (@Tropic.Op.subRow q6 _ q20)))
              have q113 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q30 _ _ (@Tropic.spot_intro q6 q30 12 _ 15 rfl rfl) q20 _ (Tropic.spot_intro q6 q30 7 q20 15 rfl rfl) q3 _ (Tropic.spot_intro q6 q30 6 q3 15 rfl rfl)
                (@Tropic.Op.subRow q6 q3 q20)) _ q112
              have q118 := fun (q114 : Tropic.Cmp q6 q7 q3 q9) => have q115 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q30 5 q21 15 rfl rfl) _ (@Tropic.Mag.plus q6 q30 q16 _ (@Tropic.Mag.plus q6 q30 q16 _ q48 _ q84) _
                (@Tropic.Mag.plus q6 q30 q16 _ q99 _ (@Tropic.Mag.weak q6 q30 q16 q7 q3 _ (Tropic.spot_intro q6 q30 6 q3 15 rfl rfl) q9 _ (Tropic.spot_intro q6 q30 1 q9 15 rfl rfl) q114 (Tropic.Step.cmp_link _ q7 _ _ q60 q14)
                (Tropic.Mag.twoMark q6 q16)))) (@Tropic.checked q6 q30 _ 15 rfl rfl) :); have q116 := (Tropic.Mag.weak _ _ _ _ _ _ q45 _ _ (Tropic.spot_intro q6 q30 1 q9 15 rfl rfl) (@And.right _ _ (@QS_cmp _))
                (Tropic.Step.cmp_z _ _ _ _ q47) q115 :); have q117 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q30 1 q9 15 rfl rfl) _ _ q45 q47 q14 _ q116 q103 :); (Tropic.Mag.finish _ _ q117 :)
              have q119 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q30 1 q9 15 rfl rfl) q118
              have q120 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) q119 2
              have q121 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q3 _ q113) _ q120
              have q122 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q3 q20) (@StageLimits.bar _ (@size z)))
              have q123 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ (@Tropic.spot_intro q6 q30 12 _ 15 rfl rfl) q122
              have q126 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q59)
              have q128 := fun (q111 : ¬Tropic.Cmp q6 q7 q3 q23) => have q124 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q6 q30 13 q23 15 rfl rfl) q111 :); have q125 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                (Tropic.Pack.spot (Nat.pow 15 12))) q123 (Tropic.Pack.spot (Nat.pow 15 13)) q124 :); (Tropic.Lin.finish q6 q30 true q3 true (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.spot_intro q6 q30 6 q3 15 rfl rfl) (Tropic.Pack.plus
                                                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.Pack.spot
                                                                                                        (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))))
                                                                                                        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.spot (Nat.pow 15 7)))
                                                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) 2))
                                                                                                        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.spot (Nat.pow 15 13))))
                                                                                                        (Tropic.Lin.plus _ _ _ _ _ q121 _ q125) 0 (@Tropic.checked q6 q30 _ 15 rfl rfl) q126 :)
              have q129 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q30 6 q3 15 rfl rfl) _ _ (Tropic.spot_intro q6 q30 13 q23 15 rfl rfl) (Classical.byContradiction q128) (Tropic.Step.cmp_link _ q7 _ _ q60 q14)
                (Tropic.Mag.twoMark q6 q20)
              have q131 := Tropic.Lin.ofZero _ _ true q23 _ (@Tropic.Lin.rzPlus q6 q30 _ (@Tropic.Lin.rscale q6 q30 _ _ (@Tropic.spot_intro q6 q30 10 _ 15 rfl rfl) q9 _ (Tropic.spot_intro q6 q30 1 q9 15 rfl rfl) 1 2
                (@Tropic.Op.castRow q6 2)) _ (@Tropic.Lin.radd q6 q30 q23 _ (Tropic.spot_intro q6 q30 13 q23 15 rfl rfl) q20 _ (Tropic.spot_intro q6 q30 7 q20 15 rfl rfl) _ _ (@Tropic.spot_intro q6 q30 10 _ 15 rfl rfl)
                (@Tropic.Op.subRow q6 _ q20)))
              have q134 := fun (q132 : ¬Tropic.Good q6 true false q9) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q132)
              have q135 := Tropic.Lin.ofGood _ _ _ q23 _ _ _ (Tropic.spot_intro q6 q30 1 q9 15 rfl rfl) (Classical.byContradiction q134)
              have q136 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 1)) q135 2
              have q141 := fun (q139 : Tropic.Good q6 true false q23) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q128) (Tropic.Step.cmp_link _ q7 _ _ q60 q14) (Tropic.Step.sign_zero _ _ q139 q55)
              have q143 := fun (q130 : ¬Tropic.Cmp q6 q7 q23 q20) => have q137 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q30 7 q20 15 rfl rfl) q130 :); have q138 := (Tropic.Lin.plus _ _ _ _ _ q136 (Tropic.Pack.swap
                (Tropic.Pack.spot (Nat.pow 15 7))) q137 :); (Tropic.Lin.finish q6 q30 true q23 false (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.spot_intro q6 q30 13 q23 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))))) (Tropic.Pack.plus (Tropic.Pack.times
                                                               (Tropic.Pack.spot (Nat.pow 15 1)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))))) (Tropic.Lin.plus _ _ _ _ _ q131 _ q138) 0
                                                               (@Tropic.checked q6 q30 _ 15 rfl rfl) q141 :)
              have q144 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q128) (Tropic.Step.cmp_link _ q7 _ _ q60 q14)
              have q145 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q30 13 q23 15 rfl rfl) _ _ (Tropic.spot_intro q6 q30 7 q20 15 rfl rfl) (Classical.byContradiction q143) q144 (Tropic.Mag.twoMark q6 q20)
              have q146 := Tropic.Mag.plus _ _ _ _ q110 _ (Tropic.Mag.plus _ _ _ _ q129 _ q145)
              have q147 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q109 _ q108) _ q146
              have q149 := fun (q107 : ¬Tropic.Cmp q6 q20 q3 q9) => have q148 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q30 1 q9 15 rfl rfl) _ _ (Tropic.spot_intro q6 q30 6 q3 15 rfl rfl) q107 q14 _ q147
                (@Tropic.checked q6 q30 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q148 :)
              have q151 := Tropic.spot_intro q6 q30 16 (Q 400000000) 15 rfl rfl
              have q152 := @Nat.le_of_ble_eq_true (Nat.succ 300000000) 400000000 rfl
              have q153 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 300000000) (Q 400000000) q9) (@Iff.refl _) (Q_gap q152)
              have q154 := Tropic.Mag.ofUnit _ _ (Q 300000000) _ (Tropic.Mag.negUnit _ _ _ q31)
              have q156 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzPlus q6 q30 _ (@Tropic.Lin.rscale q6 q30 _ _ (@Tropic.spot_intro q6 q30 10 _ 15 rfl rfl) q9 _ (Tropic.spot_intro q6 q30 1 q9 15 rfl rfl) 1 2
                (@Tropic.Op.castRow q6 2)) _ (@Tropic.Lin.radd q6 q30 _ _ (@Tropic.spot_intro q6 q30 17 _ 15 rfl rfl) q24 _ (Tropic.spot_intro q6 q30 15 q24 15 rfl rfl) _ _ (@Tropic.spot_intro q6 q30 10 _ 15 rfl rfl)
                (@Tropic.Op.subRow q6 _ q24)))
              have q158 := Tropic.spot_intro q6 q30 17 (Tropic.Op.sub q6 2 q24) 15 rfl rfl
              have q159 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 2 q24)) (Tropic.Op.leSub q6 2 q24) (Scale.two_le (QS 400000000))
              have q162 := fun (q155 : ¬Tropic.Promo q6 true q9 q24) => have q157 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q30 15 q24 15 rfl rfl) q155 :); have q160 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                (Tropic.Pack.spot (Nat.pow 15 15))) q157 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 17))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q158 q159) :);
                (Tropic.Lin.finish q6 q30 true q9 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q6 q30 1 q9 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                   (Nat.pow 15 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 17)) (Tropic.Pack.spot (Nat.pow 15 15))) (Tropic.Pack.swap
                   (Tropic.Pack.spot (Nat.pow 15 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 17))))) (Tropic.Lin.plus _ _ _ _ _ q156 _ q160) 1
                   (@Tropic.checked q6 q30 _ 15 rfl rfl) (Tropic.Step.pos_one q6) :)
              have q163 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q162)
              have q164 := Tropic.Mag.weak _ _ _ q7 _ _ (Tropic.spot_intro q6 q30 5 q21 15 rfl rfl) _ _ (Tropic.spot_intro q6 q30 7 q20 15 rfl rfl) (Tropic.Step.cost_ub _ _ q83) q78 (Tropic.Mag.twoMark q6 (Q 300000000))
              have q165 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q30 7 q20 15 rfl rfl) _ _ (Tropic.spot_intro q6 q30 1 q9 15 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q7 _ _ q98 q14) (Tropic.Mag.rootMark q6
                (Q 300000000))
              have q166 := Tropic.Mag.plus _ _ _ _ q154 _ (Tropic.Mag.plus _ _ _ _ q164 _ q165)
              have q167 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q30 5 q21 15 rfl rfl) _ q166 (@Tropic.checked q6 q30 _ 15 rfl rfl)
              have q172 := fun (q170 : Tropic.Good q6 false false q25) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q170)
              have q177 := fun (q169 : Tropic.Cmp q6 q7 q25 q9) => have q173 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q30 14 q25 15 rfl rfl) _ _ (Tropic.spot_intro q6 q30 1 q9 15 rfl rfl) q169 q172 (Tropic.Mag.twoMark q6
                (Q 300000000)) :); have q174 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q30 14 q25 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q154 _ q173) (@Tropic.checked q6 q30 _ 15 rfl rfl) :);
                have q175 := (Tropic.Mag.weak _ _ _ _ _ _ q151 _ _ (Tropic.spot_intro q6 q30 1 q9 15 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q153) q174 :); have q176 := (Tropic.Mag.forceOut _ _ _ _ _ _
                (Tropic.spot_intro q6 q30 1 q9 15 rfl rfl) _ _ q151 q153 q14 _ q175 (@Tropic.checked q6 q30 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q176 :)
              have q178 := Tropic.Mag.weak _ _ _ q7 _ _ (Tropic.spot_intro q6 q30 14 q25 15 rfl rfl) _ _ (Tropic.spot_intro q6 q30 15 q24 15 rfl rfl) (Tropic.Step.cost_ub _ _ q177) q172 (Tropic.Mag.twoMark q6 (Q 300000000))
              have q182 := Tropic.checked q6 q30 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1))
                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 16))))) 15 rfl rfl
              have q184 := fun (q150 : Tropic.Cmp q6 q20 q24 q9) => have q168 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q30 15 q24 15 rfl rfl) _ _ (Tropic.spot_intro q6 q30 1 q9 15 rfl rfl) q150
                (Tropic.Step.cmp_link _ q7 _ _ q163 q14) q167 :); have q179 := (Tropic.Mag.plus _ _ _ _ q154 _ (Tropic.Mag.plus _ _ _ _ q168 _ q178) :); have q180 := (Tropic.Mag.forceMark _ _ _ _ _
                (Tropic.spot_intro q6 q30 14 q25 15 rfl rfl) _ q179 (@Tropic.checked q6 q30 _ 15 rfl rfl) :); have q181 := (Tropic.Mag.weak _ _ _ _ _ _ q151 _ _ (Tropic.spot_intro q6 q30 1 q9 15 rfl rfl) (@And.right _ _ (@QS_cmp _))
                (Tropic.Step.cmp_z _ _ _ _ q153) q180 :); have q183 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q30 1 q9 15 rfl rfl) _ _ q151 q153 q14 _ q181 q182 :); (Tropic.Mag.finish _ _ q183 :)
              have q185 := @Iff.mpr _ (¬Tropic.Cmp q6 q20 q24 q9) (Iff.refl (¬Grow q20 q24 1)) q184
              have q187 := @Iff.mp _ (¬Tropic.Cmp q6 q29 q28 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
              have q190 := fun (q188 : Tropic.Good q6 false false q28) => @Iff.mp (0 < q28) (¬Tropic.Good q6 true true q28) (Tropic.Op.ltNot q6 q17 q28) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q6 q28 true q188)
              have q191 := Tropic.spot_intro q6 q30 21 (Scale.v floorG) 15 rfl rfl
              have q193 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzPlus q6 q30 _ (@Tropic.Lin.rscale q6 q30 _ _ (@Tropic.spot_intro q6 q30 10 _ 15 rfl rfl) q9 _ (Tropic.spot_intro q6 q30 1 q9 15 rfl rfl) 1 2
                (@Tropic.Op.castRow q6 2)) _ (@Tropic.Lin.radd q6 q30 _ _ (@Tropic.spot_intro q6 q30 26 _ 15 rfl rfl) _ _ q191 _ _ (@Tropic.spot_intro q6 q30 10 _ 15 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
              have q194 := Tropic.spot_intro q6 q30 26 (Tropic.Op.sub q6 2 (Scale.v floorG)) 15 rfl rfl
              have q195 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 2 (Scale.v floorG))) (Tropic.Op.leSub q6 2 (Scale.v floorG)) (Scale.two_le (SlackS 600000000))
              have q198 := fun (q192 : ¬Tropic.Promo q6 true q9 (Scale.v floorG)) => have q196 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 21))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q191 q192) (Tropic.Pack.swap
                (Tropic.Pack.spot (Nat.pow 15 26))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q194 q195) :); (Tropic.Lin.finish q6 q30 true q9 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q6 q30 1 q9 15 rfl rfl) (Tropic.Pack.plus
                                                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                        (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 26)) (Tropic.Pack.spot
                                                                                                        (Nat.pow 15 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                        (Nat.pow 15 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 26))))) (Tropic.Lin.plus _ _ _ _ _ q193 _ q196) 1
                                                                                                        (@Tropic.checked q6 q30 _ 15 rfl rfl) (Tropic.Step.pos_one q6) :)
              have q199 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q198)
              have q200 := Tropic.spot_intro q6 q30 19 (Scale.v G) 15 rfl rfl
              have q202 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzPlus q6 q30 _ (@Tropic.Lin.rscale q6 q30 _ _ (@Tropic.spot_intro q6 q30 10 _ 15 rfl rfl) q9 _ (Tropic.spot_intro q6 q30 1 q9 15 rfl rfl) 1 2
                (@Tropic.Op.castRow q6 2)) _ (@Tropic.Lin.radd q6 q30 _ _ (@Tropic.spot_intro q6 q30 25 _ 15 rfl rfl) _ _ q200 _ _ (@Tropic.spot_intro q6 q30 10 _ 15 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
              have q203 := Tropic.spot_intro q6 q30 25 (Tropic.Op.sub q6 2 (Scale.v G)) 15 rfl rfl
              have q204 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 2 (Scale.v G))) (Tropic.Op.leSub q6 2 (Scale.v G)) (Scale.two_le G)
              have q207 := fun (q201 : ¬Tropic.Promo q6 true q9 (Scale.v G)) => have q205 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 19))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q200 q201) (Tropic.Pack.swap
                (Tropic.Pack.spot (Nat.pow 15 25))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q203 q204) :); (Tropic.Lin.finish q6 q30 true q9 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q6 q30 1 q9 15 rfl rfl) (Tropic.Pack.plus
                                                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                        (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 25)) (Tropic.Pack.spot
                                                                                                        (Nat.pow 15 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                        (Nat.pow 15 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 25))))) (Tropic.Lin.plus _ _ _ _ _ q202 _ q205) 1
                                                                                                        (@Tropic.checked q6 q30 _ 15 rfl rfl) (Tropic.Step.pos_one q6) :)
              have q208 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q207)
              have q209 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 q30 _ q7 q25 _ (Tropic.spot_intro q6 q30 14 q25 15 rfl rfl) q24 _ (Tropic.spot_intro q6 q30 15 q24 15 rfl rfl) (Tropic.Step.cost_ub _ _ q177) q172
                (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q30 _ _ q24 _ (Tropic.spot_intro q6 q30 15 q24 15 rfl rfl) q9 _ (Tropic.spot_intro q6 q30 1 q9 15 rfl rfl) (@And.left _ _ (@QS_cmp _))
                (Tropic.Step.cmp_link _ q7 _ _ q163 q14) (@Tropic.Mag.rightMark q6 _ q29 _ (@Tropic.Mag.rootMark q6 _)))
              have q210 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q30 _ _ (Tropic.Mag.negUnit _ _ _ q31)) _ q209
              have q211 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q30 14 q25 15 rfl rfl) _ q210 (@Tropic.checked q6 q30 _ 15 rfl rfl)
              have q214 := Tropic.Mag.ofUnit _ _ q29 _ (Tropic.Mag.negUnit _ _ _ q31)
              have q217 := fun (q215 : Tropic.Good q6 false false q26) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q215)
              have q224 := fun (q222 : Tropic.Good q6 false false q27) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q222)
              have q229 := fun (q221 : Tropic.Cmp q6 q7 q27 q9) => have q225 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q30 20 q27 15 rfl rfl) _ _ (Tropic.spot_intro q6 q30 1 q9 15 rfl rfl) q221 q224
                (Tropic.Mag.twoMark q6 q29) :); have q226 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q30 20 q27 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q214 _ q225) (@Tropic.checked q6 q30 _ 15 rfl rfl) :);
                have q227 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q30 22 q28 15 rfl rfl) _ _ (Tropic.spot_intro q6 q30 1 q9 15 rfl rfl) (@And.right _ _ (@SlackS_cmp _)) q190 q226 :);
                have q228 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q30 1 q9 15 rfl rfl) _ _ (Tropic.spot_intro q6 q30 22 q28 15 rfl rfl) q187 q14 _ q227 (@Tropic.checked q6 q30 _ 15 rfl rfl) :);
                (Tropic.Mag.finish _ _ q228 :)
              have q230 := Tropic.Mag.weak _ _ _ q7 _ _ (Tropic.spot_intro q6 q30 20 q27 15 rfl rfl) _ _ q191 (Tropic.Step.cost_ub _ _ q229) q224 (Tropic.Mag.twoMark q6 q29)
              have q235 := fun (q213 : Tropic.Cmp q6 q7 q26 q9) => have q218 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q30 18 q26 15 rfl rfl) _ _ (Tropic.spot_intro q6 q30 1 q9 15 rfl rfl) q213 q217
                (Tropic.Mag.twoMark q6 q29) :); have q219 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q30 18 q26 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q214 _ q218) (@Tropic.checked q6 q30 _ 15 rfl rfl) :);
                have q220 := (Tropic.Mag.weak _ _ _ _ _ _ q191 _ _ (Tropic.spot_intro q6 q30 1 q9 15 rfl rfl) hG (Tropic.Step.cmp_link _ q7 _ _ q199 q14) q219 :); have q231 := (Tropic.Mag.plus _ _ _ _ q214 _
                (Tropic.Mag.plus _ _ _ _ q220 _ q230) :); have q232 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q30 20 q27 15 rfl rfl) _ q231 (@Tropic.checked q6 q30 _ 15 rfl rfl) :); have q233 := (Tropic.Mag.weak _ _ _ _ _ _
                (Tropic.spot_intro q6 q30 22 q28 15 rfl rfl) _ _ (Tropic.spot_intro q6 q30 1 q9 15 rfl rfl) (@And.right _ _ (@SlackS_cmp _)) q190 q232 :); have q234 := (Tropic.Mag.forceOut _ _ _ _ _ _
                (Tropic.spot_intro q6 q30 1 q9 15 rfl rfl) _ _ (Tropic.spot_intro q6 q30 22 q28 15 rfl rfl) q187 q14 _ q233 (@Tropic.checked q6 q30 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q234 :)
              have q236 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 q29 (Q 400000000))
              have q237 := Tropic.Mag.weak _ _ _ q7 _ _ (Tropic.spot_intro q6 q30 18 q26 15 rfl rfl) _ _ q200 (Tropic.Step.cost_ub _ _ q235) q217 q236
              have q246 := @Nat.le_of_ble_eq_true (Nat.succ 400000000) 509999999 rfl
              have q247 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 400000000) q29 q9) (@Iff.refl _) (Q_gap q246)
              have q248 := Tropic.Mag.weak _ _ _ q7 _ _ (Tropic.spot_intro q6 q30 23 q29 15 rfl rfl) _ _ (@Tropic.spot_intro q6 q30 24 _ 15 rfl rfl) (Tropic.Step.cost_lb q6 q29) (Tropic.Step.cmp_z _ _ _ _ q247) q236
              have q249 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q30 _ q29 _ (@Tropic.spot_intro q6 q30 24 _ 15 rfl rfl) (@Tropic.Mag.leftMark q6 _ q29 _ (@Tropic.Mag.rootMark q6 _))) _ q248
              have q250 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q30 _ _ q31) _ q249
              have q251 := Tropic.checked q6 q30 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 23)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1))
                (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 24))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 24)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 23))))))) 15 rfl rfl
              have q252 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q30 1 q9 15 rfl rfl) _ _ (Tropic.spot_intro q6 q30 23 q29 15 rfl rfl) q247 q14 _ q250 q251
              have q254 := fun (q186 : Tropic.Cmp q6 q24 (Scale.v G) q9) => have q212 := (Tropic.Mag.weak _ _ _ _ _ _ q200 _ _ (Tropic.spot_intro q6 q30 1 q9 15 rfl rfl) q186 (Tropic.Step.cmp_link _ q7 _ _ q208 q14) q211 :);
                have q238 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q30 _ _ (Tropic.Mag.negUnit _ _ _ q31)) _ (Tropic.Mag.plus _ _ _ _ q212 _ q237) :); have q239 := (Tropic.Mag.forceMark _ _ _ _ _
                (Tropic.spot_intro q6 q30 18 q26 15 rfl rfl) _ q238 (@Tropic.checked q6 q30 _ 15 rfl rfl) :); have q240 := (Tropic.Mag.weak _ _ _ _ _ _ q191 _ _ (Tropic.spot_intro q6 q30 1 q9 15 rfl rfl) hG
                (Tropic.Step.cmp_link _ q7 _ _ q199 q14) q239 :); have q241 := (Tropic.Mag.plus _ _ _ _ q240 _ (@Tropic.Mag.weak q6 q30 _ q7 q27 _ (Tropic.spot_intro q6 q30 20 q27 15 rfl rfl) _ _ q191
                (Tropic.Step.cost_ub _ _ q229) q224 q236) :); have q242 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q30 _ _ (Tropic.Mag.negUnit _ _ _ q31)) _ q241 :); have q243 := (Tropic.Mag.forceMark _ _ _ _ _
                (Tropic.spot_intro q6 q30 20 q27 15 rfl rfl) _ q242 (@Tropic.checked q6 q30 _ 15 rfl rfl) :); have q244 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q30 22 q28 15 rfl rfl) _ _
                (Tropic.spot_intro q6 q30 1 q9 15 rfl rfl) (@And.right _ _ (@SlackS_cmp _)) q190 q243 :); have q245 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q30 1 q9 15 rfl rfl) _ _
                (Tropic.spot_intro q6 q30 22 q28 15 rfl rfl) q187 q14 _ q244 (@Tropic.checked q6 q30 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q245 q252) :)
              have q255 := @Iff.mpr _ (¬Tropic.Cmp q6 q24 (Scale.v G) q9) (Iff.refl (¬Grow q24 (Scale.v G) 1)) q254
              have q256 := @And.intro (Scale.Mod R q3) _ (Classical.byContradiction q149) (@And.intro (R < H) (H < G) q185 q255)
              have q257 := @Iff.mpr (0 < q3) (¬Tropic.Good q6 true true q3) (Tropic.Op.ltNot q6 q17 q3) q126
              have q258 := @And.intro (Much q2 1 q3) _ q106 (And.intro q257 q256)
              have q263 := fun (q261 : Tropic.Good q6 false false q8) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q261)
              have q267 := Tropic.Mag.weak _ _ _ q7 _ _ (Tropic.spot_intro q6 q30 3 q11 15 rfl rfl) _ _ (Tropic.spot_intro q6 q30 4 q2 15 rfl rfl) (Tropic.Step.cost_ub _ _ q42) q35 (Tropic.Mag.rootMark q6 q7)
              have q274 := Tropic.spot_intro q6 q30 2 (Scale.v ⊥) 15 rfl rfl
              have q277 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q30 _ (@Tropic.Lin.rscale q6 q30 _ _ (@Tropic.spot_intro q6 q30 10 _ 15 rfl rfl) q9 _ (Tropic.spot_intro q6 q30 1 q9 15 rfl rfl) 1 2 (@Tropic.Op.castRow q6 2))) _
                (@Tropic.Lin.radd q6 q30 _ _ (@Tropic.spot_intro q6 q30 27 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q6 q30 10 _ 15 rfl rfl) _ _ q274 (@Tropic.Op.subRow q6 _ _))
              have q280 := Tropic.spot_intro q6 q30 27 (Tropic.Op.sub q6 (Scale.v ⊥) 2) 15 rfl rfl
              have q281 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ _) Scale.v_bot)
              have q282 := Tropic.Lin.ofGood _ _ _ (Scale.v ⊥) _ _ _ q280 q281
              have q286 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q30 10 2 15 rfl rfl) _ _ (Tropic.spot_intro q6 q30 1 q9 15 rfl rfl) _ _ (Tropic.Op.castRow q6 2)
              have q287 := Tropic.Lin.rzPlus _ _ _ q286 _ (@Tropic.Lin.rzNeg q6 q30 _ (@Tropic.Lin.radd q6 q30 _ _ q280 _ _ (Tropic.spot_intro q6 q30 10 2 15 rfl rfl) _ _ q274 (@Tropic.Op.subRow q6 _ _)))
              have q288 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ _) Scale.v_bot)
              have q292 := fun (q285 : ¬Tropic.Promo q6 true q9 (Scale.v ⊥)) => have q289 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q274 q285) (Tropic.Pack.spot
                (Nat.pow 15 27)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q280 q288) :); have q290 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q287) _ q289 :);
                (Tropic.Lin.finish q6 q30 true q9 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q6 q30 1 q9 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                   (Nat.pow 15 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 27)) (Tropic.Pack.spot (Nat.pow 15 10)))
                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.spot (Nat.pow 15 27)))) q290 1 (@Tropic.checked q6 q30 _ 15 rfl rfl)
                   (Tropic.Step.pos_one q6) :)
              have q293 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q292)
              have q295 := fun (q276 : ¬Tropic.Cmp q6 q7 (Scale.v ⊥) q9) => have q278 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q30 1 q9 15 rfl rfl) q276 :); have q279 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                (Tropic.Pack.spot (Nat.pow 15 1))) q278 2 :); have q283 := (Tropic.Lin.plus _ _ _ _ _ q279 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 27))) q282 :); have q284 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true
                (Scale.v ⊥) _ q277) _ q283 :); (Tropic.Lin.finish q6 q30 true (Scale.v ⊥) true (Tropic.Pack.spot (Nat.pow 15 2)) q274 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                                  (Tropic.Pack.spot (Nat.pow 15 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 27))
                                                  (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) 2)
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 27))))) q284 0 (@Tropic.checked q6 q30 _ 15 rfl rfl) q293 :)
              have q296 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q292)
              have q297 := Tropic.Mag.weak _ _ _ _ _ _ q274 _ _ (Tropic.spot_intro q6 q30 1 q9 15 rfl rfl) (Classical.byContradiction q295) (Tropic.Step.cmp_link _ q7 _ _ q296 q14) (Tropic.Mag.rootMark q6 q7)
              have q303 := fun (q1 : ¬(⊥ < U ∧ Much q2 1 q3 ∧ 0 < q3 ∧ Scale.Mod R q3 ∧ R < H ∧ H < G)) => have q260 := (fun (q43 : ¬Tropic.Cmp q6 (Scale.v ⊥) q2 q9) => have q259 := (@And.intro (⊥ < U) _ (@Iff.mpr _ _
                (@Iff.refl _) q43) q258 :); (q1 q259 :) :); have q273 := (fun (q4 : Tropic.Cmp q6 q7 q8 q9) => have q264 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q30 0 q8 15 rfl rfl) _ _
                (Tropic.spot_intro q6 q30 1 q9 15 rfl rfl) q4 q263 (Tropic.Mag.rootMark q6 q7) :); have q265 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q30 0 q8 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q32 _ q264)
                (@Tropic.checked q6 q30 _ 15 rfl rfl) :); have q266 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q30 4 q2 15 rfl rfl) _ _ (Tropic.spot_intro q6 q30 1 q9 15 rfl rfl) (Classical.byContradiction q260)
                (Tropic.Step.cmp_link _ q7 _ _ q70 q14) q265 :); have q268 := (Tropic.Mag.plus _ _ _ _ q32 _ (Tropic.Mag.plus _ _ _ _ q266 _ q267) :); have q269 := (Tropic.Mag.forceMark _ _ _ _ _
                (Tropic.spot_intro q6 q30 3 q11 15 rfl rfl) _ q268 (@Tropic.checked q6 q30 _ 15 rfl rfl) :); have q270 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q6 q30 3 q11 15 rfl rfl) q269 :);
                have q271 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q7 _ q31) _ q270 :); have q272 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 1 q9 15 rfl rfl) _ _
                (@Tropic.spot_intro q6 _ 3 _ 15 rfl rfl) q42 q14 _ q271 (@Tropic.checked q6 q30 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q272 :) :); have q275 := (Tropic.Mag.weak _ _ _ q7 _ _
                (Tropic.spot_intro q6 q30 0 q8 15 rfl rfl) _ _ q274 (Tropic.Step.cost_ub _ _ q273) q263 (Tropic.Mag.rootMark q6 q7) :); have q298 := (Tropic.Mag.plus _ _ _ _ q32 _ (Tropic.Mag.plus _ _ _ _ q275 _ q297) :);
                have q299 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q30 0 q8 15 rfl rfl) _ q298 (@Tropic.checked q6 q30 _ 15 rfl rfl) :); have q300 := (Tropic.Mag.marked _ _ _ _ _
                (Tropic.spot_intro q6 q30 0 q8 15 rfl rfl) q299 :); have q301 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q7 _ q31) _ q300 :); have q302 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 1 _ 15 rfl rfl) _ _
                (@Tropic.spot_intro _ _ 0 _ 15 rfl rfl) q273 q14 _ q301 (@Tropic.checked q6 q30 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q302 :)
              exact Classical.byContradiction q303)
  n := z.n
  T := QN 700000000
  bounds := by rw [z.size.n]; (set_option backward.isDefEq.respectTransparency false in
                               let q2 : (Hy ℝ) := hnatCast (QN 700000000)
                               let q3 := q2 ^ 4
                               let q4 : (Hy ℝ) := hnatCast (QN 1000000000)
                               have q5 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 54 rfl)
                               have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                               let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                               let q8 := Tropic.Step.one q7
                               have q9 := @Iff.mp _ (¬Tropic.Cmp q7 (Ej 0) (Ej 54) q8) (@Iff.refl _) q5
                               have q10 := Tropic.Step.cmp_link q7 (Scale.v ceilG) (Ej 54) q8 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9)
                               let q12 := Tropic.Step.two q7
                               let q13 := Q 700000000
                               let q14 := Q 1000000000
                               let q15 := Tropic.Step.cost q7 (Scale.v ceilG)
                               let q16 := Tropic.Step.cost q7 (Scale.v sharp)
                               have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                               let q18 := Tropic.Step.cost q7 (Scale.v G)
                               let q19 := Tropic.Step.cost q7 (Scale.v floorG)
                               let q20 := Slack 600000000
                               let q21 : (Tropic.Basis q7) := { base := 33, env := Tropic.fork q7 12 (Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q8) (Tropic.fork q7 1 (fun h => q14) fun h => q2)) (Tropic.fork q7 3
                                                                  (fun h => q3) (Tropic.fork q7 4 (fun h => q4) fun h => Tropic.Step.cost q7 q13))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => q13) (Tropic.fork q7 7 (fun h =>
                                                                  Tropic.Op.sub q7 q2 q13) fun h => q15)) (Tropic.fork q7 10 (Tropic.fork q7 9 (fun h => Scale.v ceilG) fun h => q16) (Tropic.fork q7 11 (fun h => Scale.v sharp) fun h =>
                                                                  Q 510000001)))) (Tropic.fork q7 19 (Tropic.fork q7 15 (Tropic.fork q7 13 (fun h => Tropic.Step.cost q7 (Q 510000001)) (Tropic.fork q7 14 (fun h => Ej 54) fun h => 2))
                                 (Tropic.fork q7 17 (Tropic.fork q7 16 (fun h => Tropic.Op.sub q7 2 (Scale.v ceilG)) fun h => q18) (Tropic.fork q7 18 (fun h => Scale.v G) fun h => q19))) (Tropic.fork q7 22 (Tropic.fork q7 20 (fun h =>
                                 Scale.v floorG) (Tropic.fork q7 21 (fun h => Tropic.Op.sub q7 2 (Scale.v floorG)) fun h => Tropic.Step.cost q7 q20)) (Tropic.fork q7 24 (Tropic.fork q7 23 (fun h => q20) fun h => Tropic.Op.sub q7 2
                                 (Scale.v G)) (Tropic.fork q7 25 (fun h => Tropic.Op.sub q7 2 (Scale.v sharp)) fun h => Tropic.Op.sub q7 q4 q14)))) }
                               have q22 := Tropic.spot_intro q7 q21 7 (Tropic.Op.sub q7 q2 q13) 33 rfl rfl
                               have q23 := Tropic.Lin.radd _ _ _ _ q22 _ _ (Tropic.spot_intro q7 q21 6 q13 33 rfl rfl) _ _ (Tropic.spot_intro q7 q21 2 q2 33 rfl rfl) (Tropic.Op.subRow q7 q2 q13)
                               have q24 := Tropic.Lin.ofZero _ _ true q13 _ (Tropic.Lin.rzNeg _ _ _ q23)
                               have q26 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q2 q13) (@QN_cast _))
                               have q29 := fun (q11 : ¬Tropic.Cmp q7 q12 q13 q2) => have q25 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q21 2 q2 33 rfl rfl) q11 :); have q27 := (Tropic.Lin.plus _ _ _ _
                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))) q25 (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q22 q26) :);
                                 (Tropic.Lin.finish q7 q21 true q13 true (Tropic.Pack.spot (Nat.pow 33 6)) (@Tropic.spot_intro q7 _ 6 q13 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                    (Nat.pow 33 7)) (Tropic.Pack.spot (Nat.pow 33 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))) (Tropic.Pack.spot
                                    (Nat.pow 33 7)))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q27) 0 (@Tropic.checked q7 q21 _ 33 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q7 _ q13) (@And.left _ _ (@Q_large _))) :)
                               have q30 := @Nat.le_of_ble_eq_true (Nat.succ 510000001) 700000000 rfl
                               have q31 := @Iff.mp _ (¬Tropic.Cmp q7 (Q 510000001) q13 q8) (@Iff.refl _) (Q_gap q30)
                               have q32 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) (Tropic.Step.cmp_z _ _ _ _ q31)
                               have q33 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q7 q21 2 q2 33 rfl rfl) _ _ (Tropic.spot_intro q7 q21 3 q3 33 rfl rfl) _ (@Eq.refl (Obj.El (fixed ℝ)) q3) q32
                               have q34 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q7 q13 (Scale.v sharp)) _ q33
                               have q37 := Tropic.spot_intro q7 q21 11 (Scale.v sharp) 33 rfl rfl
                               have q42 := @Iff.mp _ (¬Tropic.Cmp q7 (Q 509999999) q20 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                               have q43 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q21 0 q8 33 rfl rfl)
                               have q44 := Tropic.Mag.ofUnit _ _ (Q 509999999) _ (Tropic.Mag.negUnit _ _ _ q43)
                               have q47 := fun (q45 : Tropic.Good q7 false false q20) => @Iff.mp (0 < q20) (¬Tropic.Good q7 true true q20) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q20) (@And.left _ _ (@Slack_growth _))
                                 (Tropic.Step.of_zero q7 q20 true q45)
                               have q48 := Tropic.Step.cmp_link _ q12 _ _ (Tropic.Step.cost_lb q7 q20) q47
                               have q53 := Tropic.Mag.ofUnit _ _ (Q 509999999) _ q43
                               have q55 := fun (q41 : Tropic.Cmp q7 q12 (Tropic.Step.cost q7 q20) q8) => have q49 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q7 q21 22 _ 33 rfl rfl) _ _
                                 (Tropic.spot_intro q7 q21 0 q8 33 rfl rfl) q41 q48 (Tropic.Mag.twoMark q7 (Q 509999999)) :); have q50 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q7 q21 22 _ 33 rfl rfl) _
                                 (Tropic.Mag.plus _ _ _ _ q44 _ q49) (@Tropic.checked q7 q21 _ 33 rfl rfl) :); have q51 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q21 22 _ 33 rfl rfl) q50 :);
                                 have q52 := (Tropic.Mag.plus _ _ _ _ q51 _ (@Tropic.Mag.weak q7 q21 _ q12 q20 _ (Tropic.spot_intro q7 q21 23 q20 33 rfl rfl) _ _ (@Tropic.spot_intro q7 q21 22 _ 33 rfl rfl) (Tropic.Step.cost_lb q7 q20) q47
                                 (Tropic.Mag.twoMark q7 (Q 509999999))) :); have q54 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q21 0 q8 33 rfl rfl) _ _ (Tropic.spot_intro q7 q21 23 q20 33 rfl rfl) q42 q10 _
                                 (Tropic.Mag.plus _ _ _ _ q53 _ q52) (@Tropic.checked q7 q21 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q54 :)
                               have q56 := Tropic.Mag.ofUnit _ _ q12 _ (Tropic.Mag.negUnit _ _ _ q43)
                               have q59 := fun (q57 : Tropic.Good q7 false false q19) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q57)
                               have q68 := fun (q40 : Tropic.Cmp q7 q12 q19 q8) => have q60 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q21 19 q19 33 rfl rfl) _ _ (Tropic.spot_intro q7 q21 0 q8 33 rfl rfl) q40 q59
                                 (Tropic.Mag.rootMark q7 q12) :); have q61 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q21 19 q19 33 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q56 _ q60) (@Tropic.checked q7 q21 _ 33 rfl rfl) :);
                                 have q62 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q21 23 q20 33 rfl rfl) _ _ (Tropic.spot_intro q7 q21 0 q8 33 rfl rfl) (@And.right _ _ (@SlackS_cmp _)) q47 q61 :);
                                 have q63 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 q21 q12 q12 _ _ (@Tropic.spot_intro q7 q21 22 _ 33 rfl rfl) q20 _ (Tropic.spot_intro q7 q21 23 q20 33 rfl rfl) (@Tropic.Step.cost_ub q7 q20 q55) q48
                                 (@Tropic.Mag.rootMark q7 q12)) _ q62 :); have q64 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q7 q21 22 _ 33 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q56 _ q63)
                                 (@Tropic.checked q7 q21 _ 33 rfl rfl) :); have q65 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q21 22 _ 33 rfl rfl) q64 :); have q66 := (Tropic.Mag.plus _ _ _ _
                                 (Tropic.Mag.ofUnit _ _ q12 _ q43) _ q65 :); have q67 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q21 0 q8 33 rfl rfl) _ _ (@Tropic.spot_intro q7 q21 22 _ 33 rfl rfl) q55 q10 _ q66
                                 (@Tropic.checked q7 q21 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q67 :)
                               have q69 := Tropic.spot_intro q7 q21 20 (Scale.v floorG) 33 rfl rfl
                               have q71 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzPlus q7 q21 _ (@Tropic.Lin.rscale q7 q21 _ _ (@Tropic.spot_intro q7 q21 15 _ 33 rfl rfl) q8 _ (Tropic.spot_intro q7 q21 0 q8 33 rfl rfl) 1 2
                                 (@Tropic.Op.castRow q7 2)) _ (@Tropic.Lin.radd q7 q21 _ _ (@Tropic.spot_intro q7 q21 21 _ 33 rfl rfl) _ _ q69 _ _ (@Tropic.spot_intro q7 q21 15 _ 33 rfl rfl) (@Tropic.Op.subRow q7 _ _)))
                               have q72 := Tropic.spot_intro q7 q21 21 (Tropic.Op.sub q7 2 (Scale.v floorG)) 33 rfl rfl
                               have q73 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 2 (Scale.v floorG))) (Tropic.Op.leSub q7 2 (Scale.v floorG)) (Scale.two_le (SlackS 600000000))
                               have q76 := fun (q70 : ¬Tropic.Promo q7 true q8 (Scale.v floorG)) => have q74 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 20))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q69 q70)
                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 21))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q72 q73) :);
                                 (Tropic.Lin.finish q7 q21 true q8 true (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.spot_intro q7 q21 0 q8 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                    (Nat.pow 33 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 21)) (Tropic.Pack.spot (Nat.pow 33 20)))
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 21)))))
                                    (Tropic.Lin.plus _ _ _ _ _ q71 _ q74) 1 (@Tropic.checked q7 q21 _ 33 rfl rfl) (Tropic.Step.pos_one q7) :)
                               have q77 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q76)
                               have q80 := fun (q78 : Tropic.Good q7 false false q18) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q78)
                               have q84 := Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q7 q21 19 q19 33 rfl rfl) _ _ q69 (Tropic.Step.cost_ub _ _ q68) q59 (Tropic.Mag.rootMark q7 q12)
                               have q90 := fun (q39 : Tropic.Cmp q7 q12 q18 q8) => have q81 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q21 17 q18 33 rfl rfl) _ _ (Tropic.spot_intro q7 q21 0 q8 33 rfl rfl) q39 q80
                                 (Tropic.Mag.rootMark q7 q12) :); have q82 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q21 17 q18 33 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q56 _ q81) (@Tropic.checked q7 q21 _ 33 rfl rfl) :);
                                 have q83 := (Tropic.Mag.weak _ _ _ _ _ _ q69 _ _ (Tropic.spot_intro q7 q21 0 q8 33 rfl rfl) hG (Tropic.Step.cmp_link _ q12 _ _ q77 q10) q82 :); have q85 := (Tropic.Mag.plus _ _ _ _ q56 _
                                 (Tropic.Mag.plus _ _ _ _ q83 _ q84) :); have q86 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q21 19 q19 33 rfl rfl) _ q85 (@Tropic.checked q7 q21 _ 33 rfl rfl) :);
                                 have q87 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q7 q21 19 q19 33 rfl rfl) q86 :); have q88 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q12 _ q43) _ q87 :);
                                 have q89 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q21 0 q8 33 rfl rfl) _ _ (Tropic.spot_intro q7 q21 19 q19 33 rfl rfl) q68 q10 _ q88 (@Tropic.checked q7 q21 _ 33 rfl rfl) :);
                                 (Tropic.Mag.finish _ _ q89 :)
                               have q91 := Tropic.spot_intro q7 q21 18 (Scale.v G) 33 rfl rfl
                               have q92 := Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q7 q21 17 q18 33 rfl rfl) _ _ q91 (Tropic.Step.cost_ub _ _ q90) q80 (Tropic.Mag.rootMark q7 q12)
                               have q94 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzPlus q7 q21 _ (@Tropic.Lin.rscale q7 q21 _ _ (@Tropic.spot_intro q7 q21 15 _ 33 rfl rfl) q8 _ (Tropic.spot_intro q7 q21 0 q8 33 rfl rfl) 1 2
                                 (@Tropic.Op.castRow q7 2)) _ (@Tropic.Lin.radd q7 q21 _ _ (@Tropic.spot_intro q7 q21 24 _ 33 rfl rfl) _ _ q91 _ _ (@Tropic.spot_intro q7 q21 15 _ 33 rfl rfl) (@Tropic.Op.subRow q7 _ _)))
                               have q95 := Tropic.spot_intro q7 q21 24 (Tropic.Op.sub q7 2 (Scale.v G)) 33 rfl rfl
                               have q96 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 2 (Scale.v G))) (Tropic.Op.leSub q7 2 (Scale.v G)) (Scale.two_le G)
                               have q99 := fun (q93 : ¬Tropic.Promo q7 true q8 (Scale.v G)) => have q97 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 18))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q91 q93)
                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 24))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q95 q96) :);
                                 (Tropic.Lin.finish q7 q21 true q8 true (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.spot_intro q7 q21 0 q8 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                    (Nat.pow 33 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 24)) (Tropic.Pack.spot (Nat.pow 33 18)))
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 24)))))
                                    (Tropic.Lin.plus _ _ _ _ _ q94 _ q97) 1 (@Tropic.checked q7 q21 _ 33 rfl rfl) (Tropic.Step.pos_one q7) :)
                               have q100 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q99)
                               have q103 := fun (q101 : Tropic.Good q7 false false q16) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q101)
                               have q112 := fun (q38 : Tropic.Cmp q7 q12 q16 q8) => have q104 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q21 10 q16 33 rfl rfl) _ _ (Tropic.spot_intro q7 q21 0 q8 33 rfl rfl) q38 q103
                                 (Tropic.Mag.rootMark q7 q12) :); have q105 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q21 10 q16 33 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q56 _ q104) (@Tropic.checked q7 q21 _ 33 rfl rfl) :);
                                 have q106 := (Tropic.Mag.weak _ _ _ _ _ _ q91 _ _ (Tropic.spot_intro q7 q21 0 q8 33 rfl rfl) h (Tropic.Step.cmp_link _ q12 _ _ q100 q10) q105 :); have q107 := (Tropic.Mag.plus _ _ _ _ q56 _
                                 (Tropic.Mag.plus _ _ _ _ q92 _ q106) :); have q108 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q21 17 q18 33 rfl rfl) _ q107 (@Tropic.checked q7 q21 _ 33 rfl rfl) :);
                                 have q109 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q7 q21 17 q18 33 rfl rfl) q108 :); have q110 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q12 _ q43) _ q109 :);
                                 have q111 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q21 0 q8 33 rfl rfl) _ _ (Tropic.spot_intro q7 q21 17 q18 33 rfl rfl) q90 q10 _ q110 (@Tropic.checked q7 q21 _ 33 rfl rfl) :);
                                 (Tropic.Mag.finish _ _ q111 :)
                               have q113 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 (Q 510000001) (Ej 54))
                               have q114 := Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q7 q21 10 q16 33 rfl rfl) _ _ q37 (Tropic.Step.cost_ub _ _ q112) q103 q113
                               have q116 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzPlus q7 q21 _ (@Tropic.Lin.rscale q7 q21 _ _ (@Tropic.spot_intro q7 q21 15 _ 33 rfl rfl) q8 _ (Tropic.spot_intro q7 q21 0 q8 33 rfl rfl) 1 2
                                 (@Tropic.Op.castRow q7 2)) _ (@Tropic.Lin.radd q7 q21 _ _ (@Tropic.spot_intro q7 q21 25 _ 33 rfl rfl) _ _ q37 _ _ (@Tropic.spot_intro q7 q21 15 _ 33 rfl rfl) (@Tropic.Op.subRow q7 _ _)))
                               have q117 := Tropic.spot_intro q7 q21 25 (Tropic.Op.sub q7 2 (Scale.v sharp)) 33 rfl rfl
                               have q118 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 2 (Scale.v sharp))) (Tropic.Op.leSub q7 2 (Scale.v sharp)) (Scale.two_le sharp)
                               have q121 := fun (q115 : ¬Tropic.Promo q7 true q8 (Scale.v sharp)) => have q119 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 11))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q37 q115)
                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 25))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q117 q118) :);
                                 (Tropic.Lin.finish q7 q21 true q8 true (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.spot_intro q7 q21 0 q8 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                    (Nat.pow 33 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 25)) (Tropic.Pack.spot (Nat.pow 33 11)))
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 25)))))
                                    (Tropic.Lin.plus _ _ _ _ _ q116 _ q119) 1 (@Tropic.checked q7 q21 _ 33 rfl rfl) (Tropic.Step.pos_one q7) :)
                               have q122 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q121)
                               have q123 := Tropic.spot_intro q7 q21 9 (Scale.v ceilG) 33 rfl rfl
                               have q125 := Tropic.Mag.ofUnit _ _ (Ej 0) _ (Tropic.Mag.negUnit _ _ _ q43)
                               have q128 := fun (q126 : Tropic.Good q7 false false q15) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q126)
                               have q133 := fun (q124 : Tropic.Cmp q7 q12 q15 q8) => have q129 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q21 8 q15 33 rfl rfl) _ _ (Tropic.spot_intro q7 q21 0 q8 33 rfl rfl) q124 q128
                                 (Tropic.Mag.twoMark q7 (Ej 0)) :); have q130 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q21 8 q15 33 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q125 _ q129) (@Tropic.checked q7 q21 _ 33 rfl rfl) :);
                                 have q131 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q21 14 (Ej 54) 33 rfl rfl) _ _ (Tropic.spot_intro q7 q21 0 q8 33 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9) q130 :);
                                 have q132 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q21 0 q8 33 rfl rfl) _ _ (Tropic.spot_intro q7 q21 14 (Ej 54) 33 rfl rfl) q9 q10 _ q131 (@Tropic.checked q7 q21 _ 33 rfl rfl) :);
                                 (Tropic.Mag.finish _ _ q132 :)
                               have q134 := Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q7 q21 8 q15 33 rfl rfl) _ _ q123 (Tropic.Step.cost_ub _ _ q133) q128 q113
                               have q136 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzPlus q7 q21 _ (@Tropic.Lin.rscale q7 q21 _ _ (@Tropic.spot_intro q7 q21 15 _ 33 rfl rfl) q8 _ (Tropic.spot_intro q7 q21 0 q8 33 rfl rfl) 1 2
                                 (@Tropic.Op.castRow q7 2)) _ (@Tropic.Lin.radd q7 q21 _ _ (@Tropic.spot_intro q7 q21 16 _ 33 rfl rfl) _ _ q123 _ _ (@Tropic.spot_intro q7 q21 15 _ 33 rfl rfl) (@Tropic.Op.subRow q7 _ _)))
                               have q137 := Tropic.spot_intro q7 q21 16 (Tropic.Op.sub q7 2 (Scale.v ceilG)) 33 rfl rfl
                               have q138 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 2 (Scale.v ceilG))) (Tropic.Op.leSub q7 2 (Scale.v ceilG)) (Scale.two_le (EjS 54))
                               have q141 := fun (q135 : ¬Tropic.Promo q7 true q8 (Scale.v ceilG)) => have q139 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q123 q135)
                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 16))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q137 q138) :);
                                 (Tropic.Lin.finish q7 q21 true q8 true (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.spot_intro q7 q21 0 q8 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                    (Nat.pow 33 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 16)) (Tropic.Pack.spot (Nat.pow 33 9)))
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 16)))))
                                    (Tropic.Lin.plus _ _ _ _ _ q136 _ q139) 1 (@Tropic.checked q7 q21 _ 33 rfl rfl) (Tropic.Step.pos_one q7) :)
                               have q142 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q141)
                               have q143 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Q 510000001) (Ej 54))
                               have q144 := Tropic.Mag.weak _ _ _ _ _ _ q123 _ _ (Tropic.spot_intro q7 q21 0 q8 33 rfl rfl) (And.left (EjS_cmp 54)) (Tropic.Step.cmp_link _ q12 _ _ q142 q10) (Tropic.Mag.rightMark _ _ _ _ q143)
                               have q145 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q21 _ _ (Tropic.Mag.negUnit _ _ _ q43)) _ (Tropic.Mag.plus _ _ _ _ q134 _ q144)
                               have q146 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q21 8 q15 33 rfl rfl) _ q145 (@Tropic.checked q7 q21 _ 33 rfl rfl)
                               have q147 := Tropic.Mag.weak _ _ _ _ _ _ q37 _ _ (Tropic.spot_intro q7 q21 0 q8 33 rfl rfl) h' (Tropic.Step.cmp_link _ q12 _ _ q122 q10) q146
                               have q148 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q21 _ _ (@Tropic.Mag.negUnit q7 q21 _ (@Tropic.Mag.ofOne q7 q21 _ (Tropic.spot_intro q7 q21 0 q8 33 rfl rfl)))) _
                                 (Tropic.Mag.plus _ _ _ _ q114 _ q147)
                               have q149 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q21 10 q16 33 rfl rfl) _ q148 (@Tropic.checked q7 q21 _ 33 rfl rfl)
                               have q153 := Tropic.spot_intro q7 q21 12 (Q 510000001) 33 rfl rfl
                               have q154 := @Iff.mp _ (¬Tropic.Cmp q7 (Ej 54) (Q 510000001) q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Ej_trigger _)))
                               have q155 := @Nat.le_of_ble_eq_true (Nat.succ 510000000) 510000001 rfl
                               have q156 := @Iff.mp _ (¬Tropic.Cmp q7 (Q 510000000) (Q 510000001) q8) (@Iff.refl _) (Q_gap q155)
                               have q157 := Tropic.Mag.weak _ _ _ q12 _ _ q153 _ _ (@Tropic.spot_intro q7 q21 13 _ 33 rfl rfl) (Tropic.Step.cost_lb q7 (Q 510000001)) (Tropic.Step.cmp_z _ _ _ _ q156) q113
                               have q158 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q21 _ _ _ (@Tropic.spot_intro q7 q21 13 _ 33 rfl rfl) (@Tropic.Mag.leftMark q7 _ _ _ q143)) _ q157
                               have q159 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q21 _ _ q43) _ q158
                               have q160 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q21 0 q8 33 rfl rfl) _ _ q153 q154 q10 _ q159 (@Tropic.checked q7 q21 _ 33 rfl rfl)
                               have q162 := fun (q36 : Tropic.Cmp q7 (Scale.v sharp) q2 q8) => have q150 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q21 2 q2 33 rfl rfl) _ _
                                 (Tropic.spot_intro q7 q21 0 q8 33 rfl rfl) q36 q32 q149 :); have q151 := (Tropic.Mag.plus _ _ _ _ q150 _ (@Tropic.Mag.weak q7 q21 _ q12 q13 _ (Tropic.spot_intro q7 q21 6 q13 33 rfl rfl) q2 _
                                 (Tropic.spot_intro q7 q21 2 q2 33 rfl rfl) (Classical.byContradiction q29) (Tropic.Step.cmp_z _ _ _ _ q31) q113) :); have q152 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                 (Tropic.spot_intro q7 q21 0 q8 33 rfl rfl) _ _ (Tropic.spot_intro q7 q21 6 q13 33 rfl rfl) q31 q10 _ q151 (@Tropic.checked q7 q21 _ 33 rfl rfl) :);
                                 (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q152 q160) :)
                               have q163 := @Iff.mpr _ (¬Tropic.Cmp q7 (Scale.v sharp) q2 q8) (Iff.refl (¬Grow (Scale.v sharp) q2 1)) q162
                               have q167 := Tropic.Lin.ofZero _ _ true q14 _ (@Tropic.Lin.rzNeg q7 q21 _ (@Tropic.Lin.radd q7 q21 _ _ (@Tropic.spot_intro q7 q21 26 _ 33 rfl rfl) q14 _ (Tropic.spot_intro q7 q21 1 q14 33 rfl rfl) q4 _
                                 (Tropic.spot_intro q7 q21 4 q4 33 rfl rfl) (@Tropic.Op.subRow q7 q4 q14)))
                               have q169 := Tropic.spot_intro q7 q21 26 (Tropic.Op.sub q7 q4 q14) 33 rfl rfl
                               have q170 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q4 q14) (@QN_cast _))
                               have q173 := fun (q166 : ¬Tropic.Cmp q7 q12 q14 q4) => have q168 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q21 4 q4 33 rfl rfl) q166 :); have q171 := (Tropic.Lin.plus _ _ _ _
                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))) q168 (Tropic.Pack.spot (Nat.pow 33 26)) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q169 q170) :);
                                 (Tropic.Lin.finish q7 q21 true q14 true (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.spot_intro q7 q21 1 q14 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                    (Nat.pow 33 26)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.spot
                                    (Nat.pow 33 26)))) (Tropic.Lin.plus _ _ _ _ _ q167 _ q171) 0 (@Tropic.checked q7 q21 _ 33 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q7 _ q14) (@And.left _ _ (@Q_large _))) :)
                               have q174 := @Nat.le_of_ble_eq_true (Nat.succ 700000000) 1000000000 rfl
                               have q175 := @Iff.mp _ (¬Tropic.Cmp q7 q13 q14 q8) (@Iff.refl _) (Q_gap q174)
                               have q176 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q173) (Tropic.Step.cmp_z _ _ _ _ q175)
                               have q179 := Tropic.spot_intro q7 q21 5 (Tropic.Step.cost q7 q13) 33 rfl rfl
                               have q180 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 q13 (Scale.v sharp))
                               have q181 := Tropic.Mag.marked _ _ _ _ _ q179 (Tropic.Mag.leftMark _ _ _ _ q180)
                               have q182 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q181 4) _ (@Tropic.Mag.times q7 q21 _ _ (@Tropic.Mag.weak q7 q21 _ q12 q13 _ (Tropic.spot_intro q7 q21 6 q13 33 rfl rfl) _ _ q179
                                 (@Tropic.Step.cost_lb q7 q13) (Tropic.Step.cmp_z _ _ _ _ q31) (@Tropic.Mag.twoMark q7 _)) 4)
                               have q185 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q2 q13) (@QN_cast _))
                               have q191 := fun (q188 : Tropic.Good q7 true true q2) => have q189 := (Tropic.Step.sign_zero q7 q2 (trop_hnatCast (QN 700000000)) q188 :);
                                 (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) (Tropic.Step.cmp_z _ _ _ _ q31) q189 :)
                               have q193 := fun (q183 : ¬Tropic.Cmp q7 q12 q2 q13) => have q184 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q21 6 q13 33 rfl rfl) q183 :); have q186 := (Tropic.Lin.plus _ _ _ _
                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6))) q184 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q22 q185) :); have q187 := (Tropic.Lin.plus _ _ _ _ _
                                 (@Tropic.Lin.ofZero q7 q21 _ q2 _ q23) _ q186 :); (Tropic.Lin.finish q7 q21 true q2 true (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.spot_intro q7 q21 2 q2 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Pack.spot (Nat.pow 33 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))
                                                                                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7))))) q187 0
                                                                                      (@Tropic.checked q7 q21 _ 33 rfl rfl) q191 :)
                               have q194 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 q13 (Scale.v sharp))
                               have q195 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q21 2 q2 33 rfl rfl) _ _ (Tropic.spot_intro q7 q21 6 q13 33 rfl rfl) (Classical.byContradiction q193) q32 q194
                               have q196 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 q21 _ q12 q14 _ (Tropic.spot_intro q7 q21 1 q14 33 rfl rfl) q4 _ (Tropic.spot_intro q7 q21 4 q4 33 rfl rfl) (Classical.byContradiction q173)
                                 (Tropic.Step.cmp_z _ _ _ _ q175) (@Tropic.Mag.twoMark q7 _)) _ (Tropic.Mag.times _ _ _ _ q195 4)
                               have q198 := Tropic.checked q7 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                 (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 2)) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3)))) (Tropic.Pack.plus
                                 (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))) 4)
                                 (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6)))) 4)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 4))
                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))) 4))))) 33 rfl rfl
                               have q200 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q21 _ _ (@Tropic.Mag.ofUnit q7 q21 _ _ q43) _ q181) _ (@Tropic.Mag.plus q7 q21 _ _ (@Tropic.Mag.weak q7 q21 _ q12 q13 _
                                 (Tropic.spot_intro q7 q21 6 q13 33 rfl rfl) _ _ q179 (@Tropic.Step.cost_lb q7 q13) (Tropic.Step.cmp_z _ _ _ _ q31) q194) _ q195)
                               have q201 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q21 0 q8 33 rfl rfl) _ _ (Tropic.spot_intro q7 q21 2 q2 33 rfl rfl) q162 q10 _ q200 (@Tropic.checked q7 q21 _ 33 rfl rfl)
                               have q203 := fun (q1 : ¬(Much (Scale.v sharp) 1 q2 ∧ Much (Scale.v sharp) q3 q4)) => have q165 := (fun (q35 : ¬Tropic.Cmp q7 (Scale.v sharp) q4 q3) => have q164 := (@And.intro (Much (Scale.v sharp) 1 q2) (Much
                                 (Scale.v sharp) q3 q4) q163 (@Iff.mpr _ _ (@Iff.refl _) q35) :); (q1 q164 :) :); have q177 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q21 4 q4 33 rfl rfl) _ _
                                 (Tropic.spot_intro q7 q21 3 q3 33 rfl rfl) (Classical.byContradiction q165) q176 (@Tropic.Mag.rightMark q7 _ q13 _ (@Tropic.Mag.rootMark q7 _)) :); have q178 := (Tropic.Mag.plus _ _ _ _
                                 (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ (@Tropic.spot_intro q7 _ 0 q8 33 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q34 _ q177) :); have q197 := (Tropic.Mag.plus _ _ _ _ q178 _
                                 (Tropic.Mag.plus _ _ _ _ q182 _ q196) :); have q199 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q21 0 q8 33 rfl rfl) _ _ (Tropic.spot_intro q7 q21 1 q14 33 rfl rfl) q175 q10 _ q197 q198 :);
                                 (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q199 q201) :)
                               exact Classical.byContradiction q203)
  L := z.L
  primes := z.primes
  small := z.size.small
  q := z.q
  q_mem := z.size.q_mem
  log_mod p hp := by (set_option backward.isDefEq.respectTransparency false in
                      let q2 := HPrime.log p
                      have q3 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 54 rfl)
                      have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                      let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                      let q6 := Tropic.Step.one q5
                      have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 0) (Ej 54) q6) (@Iff.refl _) q3
                      have q8 := Tropic.Step.cmp_link q5 (Scale.v ceilG) (Ej 54) q6 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q7)
                      let q9 := Q 100000000
                      have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                      let q11 := Tropic.Op.sub q5 2 (HPrime.num p)
                      let q12 := Tropic.Op.inv q5 2
                      let q13 := Tropic.Op.sub q5 q2 (HPrime.num p)
                      let q14 : (Tropic.Basis q5) := { base := 35, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q9)) (Tropic.fork q5 3 (fun h => q9)
                                                         (Tropic.fork q5 4 (fun h => q11) fun h => Q 200000000))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => 2) (Tropic.fork q5 7 (fun h => q12) fun h => q13)) (Tropic.fork q5 10
                        (Tropic.fork q5 9 (fun h => HPrime.num p) fun h => Tropic.Op.sub q5 (HPrime.num p) q9) (Tropic.fork q5 11 (fun h => 1 / 2) fun h => Tropic.Op.sub q5 (1 / 2) q2))) }
                      have q15 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q14 0 q6 35 rfl rfl)
                      have q16 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q5 (Scale.v U) q9) _ q15
                      have q17 := Tropic.spot_intro q5 q14 2 (Tropic.Step.cost q5 q9) 35 rfl rfl
                      have q18 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Scale.v U) q9)
                      have q19 := Tropic.Mag.marked _ _ _ _ _ q17 (Tropic.Mag.rightMark _ _ _ _ q18)
                      have q22 := fun (q20 : Tropic.Good q5 false false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q5 true true q9) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q9) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q9 true q20)
                      let q23 := Tropic.Step.two q5
                      have q24 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Scale.v U) q9)
                      have q25 := Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q5 q14 3 q9 35 rfl rfl) _ _ q17 (Tropic.Step.cost_lb q5 q9) q22 q24
                      have q27 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q5 2)
                      have q28 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q14 7 q12 35 rfl rfl) _ _ (Tropic.spot_intro q5 q14 0 q6 35 rfl rfl) _ _ q27
                      have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q14 _ (@Tropic.Lin.rscale q5 q14 _ _ (@Tropic.spot_intro q5 q14 6 _ 35 rfl rfl) q6 _ (Tropic.spot_intro q5 q14 0 q6 35 rfl rfl) 1 2
                        (@Tropic.Op.castRow q5 2))) _ (Tropic.Lin.rzTimes _ _ _ q28 2)
                      have q30 := Tropic.spot_intro q5 q14 9 (HPrime.num p) 35 rfl rfl
                      have q31 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q14 8 q13 35 rfl rfl) _ _ q30 _ _ (Tropic.spot_intro q5 q14 1 q2 35 rfl rfl) (Tropic.Op.subRow q5 q2 (HPrime.num p))
                      have q32 := Tropic.Lin.rzPlus _ _ _ q31 _ (@Tropic.Lin.rzNeg q5 q14 _ (@Tropic.Lin.radd q5 q14 q11 _ (Tropic.spot_intro q5 q14 4 q11 35 rfl rfl) _ _ q30 _ _ (@Tropic.spot_intro q5 q14 6 _ 35 rfl rfl)
                        (@Tropic.Op.subRow q5 _ _)))
                      have q33 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzPlus _ _ _ q29 _ q32)
                      have q39 := Tropic.checked q5 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 7)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                        (Nat.pow 35 0)) 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))) 2))) 35 rfl rfl
                      have q41 := fun (q36 : ¬Tropic.Cmp q5 q23 q12 q6) => have q37 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q14 0 q6 35 rfl rfl) q36 :); have q38 := (Tropic.Lin.plus _ _ _ _ _
                        (@Tropic.Lin.ofZero q5 q14 _ q12 _ (@Tropic.Lin.rzNeg q5 q14 _ q28)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))) q37 :);
                        (Tropic.Lin.finish q5 q14 true q12 true (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.spot_intro q5 q14 7 q12 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                           (Nat.pow 35 7)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 0)) 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0)))) q38 1 q39 (Tropic.Op.scalePos _ _ _ _ q27) :)
                      have q44 := fun (q42 : Tropic.Good q5 false false q12) => Tropic.Op.scalePos _ _ _ _ q27 (Tropic.Step.of_zero _ _ true q42)
                      have q45 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 7 q12 35 rfl rfl) _ _ (Tropic.spot_intro q5 q14 0 q6 35 rfl rfl) (Classical.byContradiction q41) q44 (Tropic.Mag.twoMark q5 (Scale.v U))
                      have q51 := Tropic.spot_intro q5 q14 5 (Q 200000000) 35 rfl rfl
                      have q52 := @Nat.le_of_ble_eq_true (Nat.succ 100000000) 200000000 rfl
                      have q53 := @Iff.mp _ (¬Tropic.Cmp q5 q9 (Q 200000000) q6) (@Iff.refl _) (Q_gap q52)
                      have q54 := Tropic.Mag.weak _ _ _ _ _ _ q51 _ _ (Tropic.spot_intro q5 q14 0 q6 35 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q53) (@Tropic.Mag.rightMark q5 _ q9 _ (@Tropic.Mag.rootMark q5 _))
                      have q55 := Tropic.checked q5 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0))
                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5))))) 35 rfl rfl
                      have q56 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 0 q6 35 rfl rfl) _ _ q51 q53 q8 _ q54 q55
                      have q57 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q5 q9 (Scale.v U)) _ q15
                      have q58 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 q9 (Scale.v U))
                      have q59 := Tropic.Mag.marked _ _ _ _ _ q17 (Tropic.Mag.leftMark _ _ _ _ q58)
                      have q61 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q5 q14 _ (@Tropic.Lin.radd q5 q14 _ _ (@Tropic.spot_intro q5 q14 10 _ 35 rfl rfl) q9 _ (Tropic.spot_intro q5 q14 3 q9 35 rfl rfl) _ _ q30
                        (@Tropic.Op.subRow q5 _ q9)) 2) _ q28
                      have q62 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q5 q6 2) (Tropic.Op.oneRow q5)
                      have q63 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q14 11 (1 / 2) 35 rfl rfl) _ _ (Tropic.spot_intro q5 q14 7 q12 35 rfl rfl) _ _ q62
                      have q64 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q5 q14 _ (@Tropic.Lin.radd q5 q14 _ _ (@Tropic.spot_intro q5 q14 12 _ 35 rfl rfl) q2 _ (Tropic.spot_intro q5 q14 1 q2 35 rfl rfl) _ _
                        (Tropic.spot_intro q5 q14 11 (1 / 2) 35 rfl rfl) (@Tropic.Op.subRow q5 _ q2)) 2) _ (@Tropic.Lin.rzTimes q5 q14 _ q31 2)
                      have q65 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q63 2) _ q64
                      have q66 := Tropic.Lin.ofZero _ _ true q13 _ (Tropic.Lin.rzPlus _ _ _ q61 _ q65)
                      have q69 := fun (q67 : ¬Tropic.Good q5 true false q6) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q67)
                      have q70 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q5 q14 0 q6 35 rfl rfl) (Classical.byContradiction q69)
                      have q71 := Tropic.Lin.plus _ _ _ _ _ q66 (Tropic.Pack.spot (Nat.pow 35 0)) q70
                      have q74 := Tropic.spot_intro q5 q14 10 (Tropic.Op.sub q5 (HPrime.num p) q9) 35 rfl rfl
                      have q75 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (HPrime.num p) q9)) (Tropic.Op.leSub q5 (HPrime.num p) q9) (StageLimits.num (size z) _ hp)
                      have q76 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q74 q75) 2
                      have q77 := Tropic.spot_intro q5 q14 12 (Tropic.Op.sub q5 (1 / 2) q2) 35 rfl rfl
                      have q78 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (1 / 2) q2)) (Tropic.Op.leSub q5 (1 / 2) q2) (And.left (HPrime.log_bounds p))
                      have q79 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q77 q78) 2
                      have q88 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 q9 (Scale.v U))
                      have q104 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q5 q14 _ (@Tropic.Lin.radd q5 q14 _ _ q74 q9 _ (Tropic.spot_intro q5 q14 3 q9 35 rfl rfl) _ _ q30 (@Tropic.Op.subRow q5 _ q9)) _ (@Tropic.Lin.rscale q5 q14 _ _
                        (@Tropic.spot_intro q5 q14 6 _ 35 rfl rfl) q6 _ (Tropic.spot_intro q5 q14 0 q6 35 rfl rfl) 1 2 (Tropic.Op.castRow q5 2))) _ (@Tropic.Lin.rzPlus q5 q14 _ (@Tropic.Lin.rzTimes q5 q14 _
                        (@Tropic.Lin.rzNeg q5 q14 _ q28) 2) _ (@Tropic.Lin.radd q5 q14 q11 _ (Tropic.spot_intro q5 q14 4 q11 35 rfl rfl) _ _ q30 _ _ (@Tropic.spot_intro q5 q14 6 _ 35 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
                      have q109 := fun (q107 : ¬Tropic.Good q5 true false q12) => Tropic.Op.scalePos _ _ _ _ q27 (Tropic.Step.sign_cover _ _ q107)
                      have q110 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q5 q14 7 q12 35 rfl rfl) (Classical.byContradiction q109)
                      have q111 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 7)) q110 4
                      have q112 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10))) (@Tropic.Lin.ofGood q5 q14 _ q11 _ _ _ q74 q75) _ q111
                      have q123 := Tropic.checked q5 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                        (Nat.pow 35 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3)))) (Tropic.Pack.plus
                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                        (Nat.pow 35 4)))))))) 35 rfl rfl
                      have q125 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 0 q6 35 rfl rfl) _ _ q51 q53 q8 _ (@Tropic.Mag.weak q5 q14 _ _ _ _ q51 q6 _ (Tropic.spot_intro q5 q14 0 q6 35 rfl rfl) (@And.right _ _ (@QS_cmp _))
                        (Tropic.Step.cmp_z _ _ _ _ q53) (@Tropic.Mag.leftMark q5 _ _ q9 q18)) q55
                      have q127 := fun (q1 : ¬Scale.Mod U q2) => have q47 := (fun (q34 : Tropic.Cmp q5 q23 q2 q12) => have q35 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 1 q2 35 rfl rfl) _ _
                        (Tropic.spot_intro q5 q14 7 q12 35 rfl rfl) q34 (Tropic.Step.cmp_z q5 (Scale.v U) q2 q6 q1) (Tropic.Mag.twoMark q5 (Scale.v U)) :); have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _
                        (Tropic.spot_intro q5 q14 0 q6 35 rfl rfl) _ _ (Tropic.spot_intro q5 q14 1 q2 35 rfl rfl) q1 q8 _ (Tropic.Mag.plus _ _ _ _ q35 _ q45) (@Tropic.checked q5 q14 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q46 :) :);
                        have q48 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q14 7 q12 35 rfl rfl) q47 :); have q49 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))) q48 4 :);
                        have q95 := (fun (q50 : Tropic.Cmp q5 q23 q2 q13) => have q84 := (fun (q81 : Tropic.Good q5 true false q13) => have q82 := (Tropic.Step.sign_zero _ _ q81 (@Iff.mp _ _ (@Tropic.Op.leSub q5 q2 _) (@And.right _ _
                        (HPrime.log_bounds p))) :); (Tropic.Step.cmp_link _ _ _ _ q50 (Tropic.Step.cmp_z q5 (Scale.v U) q2 q6 q1) q82 :) :); have q86 := (fun (q60 : ¬Tropic.Cmp q5 q23 q13 q9) =>
                        have q72 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q14 3 q9 35 rfl rfl) q60 :); have q73 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))) q72 2 :);
                        have q80 := (Tropic.Lin.plus _ _ _ _ _ q73 _ (Tropic.Lin.plus _ _ _ _ _ q76 _ q79) :); (Tropic.Lin.finish q5 q14 true q13 false (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.spot_intro q5 q14 8 q13 35 rfl rfl)
                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 10)) (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Pack.swap
                        (Tropic.Pack.spot (Nat.pow 35 9)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 7)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 0)) 1)))) (Tropic.Pack.plus
                        (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 7)) 1))) 2) (Tropic.Pack.plus (Tropic.Pack.times
                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11)))) 2) (Tropic.Pack.times (Tropic.Pack.plus
                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.Pack.spot (Nat.pow 35 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1)))) 2)))) (Tropic.Pack.spot (Nat.pow 35 0))) (Tropic.Pack.plus
                        (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10))) 2) (Tropic.Pack.times (Tropic.Pack.swap
                        (Tropic.Pack.spot (Nat.pow 35 12))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q71 _ q80) 1 (@Tropic.checked q5 q14 _ 35 rfl rfl) q84 :) :); have q87 := (Tropic.Step.cmp_link _ _ _ _ q50 (Tropic.Step.cmp_z q5
                        (Scale.v U) q2 q6 q1) :); have q89 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 8 q13 35 rfl rfl) _ _ (Tropic.spot_intro q5 q14 3 q9 35 rfl rfl) (Classical.byContradiction q86) q87 q88 :);
                        have q90 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q14 _ q23 q2 _ (Tropic.spot_intro q5 q14 1 q2 35 rfl rfl) q13 _ (Tropic.spot_intro q5 q14 8 q13 35 rfl rfl) q50 (Tropic.Step.cmp_z q5 (Scale.v U) q2 q6 q1)
                        (@Tropic.Mag.twoMark q5 _)) _ q89 :); have q91 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q14 _ q23 q9 _ (Tropic.spot_intro q5 q14 3 q9 35 rfl rfl) _ _ q17 (Tropic.Step.cost_lb q5 q9) q22
                        (@Tropic.Mag.twoMark q5 _)) _ q90 :); have q92 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q57 _ q59) _ q91 :); have q93 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 0 q6 35 rfl rfl) _ _
                        (Tropic.spot_intro q5 q14 1 q2 35 rfl rfl) q1 q8 _ q92 (@Tropic.checked q5 q14 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q56 q93) :) :); have q96 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                        (Tropic.spot_intro q5 q14 8 q13 35 rfl rfl) q95 :); have q101 := (fun (q26 : ¬Tropic.Cmp q5 q23 q2 q11) => have q97 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q14 4 q11 35 rfl rfl) q26 :);
                        have q98 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))) q96 (Tropic.Pack.spot (Nat.pow 35 4)) q97 :); have q99 := (Tropic.Lin.plus _ _ _ _ _
                        (Tropic.Lin.plus _ _ _ _ _ q33 _ q49) _ q98 :); (Tropic.Lin.finish q5 q14 false q2 true (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.spot_intro q5 q14 1 q2 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 0)) 2))))
                        (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 7)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 0)) 1))) 2)) (Tropic.Pack.plus (Tropic.Pack.plus
                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.Pack.spot (Nat.pow 35 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                        (Nat.pow 35 4)) (Tropic.Pack.spot (Nat.pow 35 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))) 4)) (Tropic.Pack.plus
                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.spot (Nat.pow 35 4)))) q99 0 (@Tropic.checked q5 q14 _ 35 rfl rfl) (Tropic.Step.cmp_z q5 (Scale.v U) q2 q6 q1) :) :);
                        have q102 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 1 q2 35 rfl rfl) _ _ (Tropic.spot_intro q5 q14 4 q11 35 rfl rfl) (Classical.byContradiction q101) (Tropic.Step.cmp_z q5
                        (Scale.v U) q2 q6 q1) q24 :); have q116 := (fun (q113 : Tropic.Good q5 true false q11) => have q114 := (Tropic.Step.sign_zero _ _ q113 (@Iff.mp _ _ (@Tropic.Op.leSub q5 _ _) (@HPrime.num_two_le p)) :);
                        (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q101) (Tropic.Step.cmp_z q5 (Scale.v U) q2 q6 q1) q114 :) :); have q118 := (fun (q103 : ¬Tropic.Cmp q5 q23 q11 q9) =>
                        have q105 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q14 3 q9 35 rfl rfl) q103 :); have q106 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q104) (Tropic.Pack.swap
                        (Tropic.Pack.spot (Nat.pow 35 3))) q105 :); (Tropic.Lin.finish q5 q14 true q11 false (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.spot_intro q5 q14 4 q11 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 10)) (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9)))) (Tropic.Pack.plus (Tropic.Pack.times
                        (Tropic.Pack.spot (Nat.pow 35 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 0)) 2)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                        (Tropic.Pack.spot (Nat.pow 35 7)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 0)) 1)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.spot
                        (Nat.pow 35 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10)))
                        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 7)) 4))) (Tropic.Lin.plus _ _ _ _ _ q106 _ q112) 0 (@Tropic.checked q5 q14 _ 35 rfl rfl) q116 :) :); have q119 := (Tropic.Step.cmp_link _ _ _ _
                        (Classical.byContradiction q101) (Tropic.Step.cmp_z q5 (Scale.v U) q2 q6 q1) :); have q120 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 4 q11 35 rfl rfl) _ _ (Tropic.spot_intro q5 q14 3 q9 35 rfl rfl)
                        (Classical.byContradiction q118) q119 q24 :); have q121 := (Tropic.Mag.plus _ _ _ _ q25 _ (Tropic.Mag.plus _ _ _ _ q102 _ q120) :); have q122 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q16 _ q19) _ q121 :);
                        have q124 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 0 q6 35 rfl rfl) _ _ (Tropic.spot_intro q5 q14 1 q2 35 rfl rfl) q1 q8 _ q122 q123 :);
                        (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q124 q125) :)
                      exact Classical.byContradiction q127)
  roomy := roomy
  fits := ⟨z.size.log_dg, z.size.rd, z.size.kit, z.size.ram⟩

/-- For a raw station. -/
abbrev raw (v : View) : Params :=
  z.params v.level v.level true (by (set_option backward.isDefEq.respectTransparency false in
                                     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                     let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                     let q5 := Slack 600000000
                                     have q7 := fun (q2 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _ (@Slack_growth _))
                                       (Tropic.Step.of_zero q4 q5 true q2)
                                     let q8 := Tropic.Step.one q4
                                     have q9 := Tropic.Step.cmp_link q4 (Scale.v floorG) q5 q8 (@And.right _ _ (@SlackS_cmp _)) q7
                                     let q10 := Tropic.Step.cost q4 (Scale.v (EjS 17))
                                     let q11 := Slack 0
                                     let q12 := Ej 0
                                     have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                     let q14 := Q 510000000
                                     let q15 : (Tropic.Basis q4) := { base := 11, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q10) (Tropic.fork q4 1 (fun h => q8) fun h => Scale.v (EjS 17))) (Tropic.fork q4 3
                                                                        (fun h => q11) (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 q12) fun h => q12))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => Ej 17) (Tropic.fork q4 7 (fun h =>
                                       Scale.v floorG) fun h => 2)) (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => Tropic.Op.sub q4 2 (Scale.v (EjS 17))) fun h => Tropic.Op.sub q4 q11 q14) (Tropic.fork q4 11 (fun h => q14) fun h =>
                                       Tropic.Op.sub q4 q12 q14))) }
                                     have q16 := Tropic.spot_intro q4 q15 4 (Tropic.Step.cost q4 q12) 11 rfl rfl
                                     have q17 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 q5 q12) (Scale.v (View.level v)))
                                     have q18 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q17)
                                     have q19 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 1 q8 11 rfl rfl))) _ (Tropic.Mag.marked _ _ _ _ _ q16 q18)
                                     have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q15 _ _ (@Tropic.spot_intro q4 q15 10 _ 11 rfl rfl) q14 _ (@Tropic.spot_intro q4 q15 11 q14 11 rfl rfl) q11 _
                                       (Tropic.spot_intro q4 q15 3 q11 11 rfl rfl) (@Tropic.Op.subRow q4 q11 q14)) _ (@Tropic.Lin.rzNeg q4 q15 _ (@Tropic.Lin.radd q4 q15 _ _ (@Tropic.spot_intro q4 q15 12 _ 11 rfl rfl) q14 _
                                       (@Tropic.spot_intro q4 q15 11 q14 11 rfl rfl) q12 _ (Tropic.spot_intro q4 q15 5 q12 11 rfl rfl) (@Tropic.Op.subRow q4 q12 q14)))
                                     have q22 := And.right (And.right (And.right (Slack_growth 0)))
                                     have q23 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 q11 q14)) (Tropic.Op.eqSub q4 q11 q14) q22
                                     have q24 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (@Tropic.spot_intro q4 q15 10 _ 11 rfl rfl) (Tropic.Step.of_zero _ _ true q23)
                                     have q25 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q21) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))) q24
                                     have q27 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 q12 q14)) (Tropic.Op.eqSub q4 q12 q14) (And.left (And.right (Ej_trigger 0)))
                                     have q28 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (@Tropic.spot_intro q4 q15 12 _ 11 rfl rfl) (Tropic.Step.of_zero _ _ false q27)
                                     have q31 := fun (q20 : ¬Tropic.Promo q4 true q11 q12) => have q26 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q15 5 q12 11 rfl rfl) q20 :); have q29 := (Tropic.Lin.plus _ _ _ _
                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) q26 (Tropic.Pack.spot (Nat.pow 11 12)) q28 :);
                                       (Tropic.Lin.finish q4 q15 true q11 true (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.spot_intro q4 q15 3 q11 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 10)) (Tropic.Pack.spot (Nat.pow 11 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                          (Tropic.Pack.spot (Nat.pow 11 12)) (Tropic.Pack.spot (Nat.pow 11 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))))
                                          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.spot (Nat.pow 11 12)))) (Tropic.Lin.plus _ _ _ _ _ q25 _ q29) 0 (@Tropic.checked q4 q15 _ 11 rfl rfl) (@Iff.mp _ _
                                       (@Tropic.Op.ltNot q4 _ q11) (@And.left _ _ (Slack_growth 0))) :)
                                     have q32 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q31)
                                     have q33 := @Nat.le_of_ble_eq_true (Nat.succ 0) 600000000 rfl
                                     have q34 := @Iff.mp _ (¬Tropic.Cmp q4 q5 q11 q8) (@Iff.refl _) (Slack_gap q33)
                                     let q35 := Tropic.Step.two q4
                                     have q36 := Tropic.Step.cmp_link _ q35 _ _ q32 (Tropic.Step.cmp_z _ _ _ _ q34)
                                     have q37 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 q5 q12) (Scale.v (View.level v)))
                                     have q38 := Tropic.Mag.weak _ _ _ q35 _ _ (Tropic.spot_intro q4 q15 5 q12 11 rfl rfl) _ _ q16 (Tropic.Step.cost_lb q4 q12) q36 q37
                                     have q39 := Tropic.Mag.plus _ _ _ _ q38 _ (@Tropic.Mag.weak q4 q15 _ q35 q11 _ (Tropic.spot_intro q4 q15 3 q11 11 rfl rfl) q12 _ (Tropic.spot_intro q4 q15 5 q12 11 rfl rfl) q32
                                       (Tropic.Step.cmp_z _ _ _ _ q34) q37)
                                     have q40 := Tropic.checked q4 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                       (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 11 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))))) 11 rfl rfl
                                     have q41 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 1 q8 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 3 q11 11 rfl rfl) q34 q9 _ (Tropic.Mag.plus _ _ _ _ q19 _ q39) q40
                                     have q42 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 17 rfl)
                                     have q43 := @Iff.mp _ (¬Tropic.Cmp q4 q12 (Ej 17) q8) (@Iff.refl _) q42
                                     have q44 := Tropic.spot_intro q4 q15 2 (Scale.v (EjS 17)) 11 rfl rfl
                                     have q46 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzPlus q4 q15 _ (@Tropic.Lin.rscale q4 q15 _ _ (@Tropic.spot_intro q4 q15 8 _ 11 rfl rfl) q8 _ (Tropic.spot_intro q4 q15 1 q8 11 rfl rfl) 1 2
                                       (@Tropic.Op.castRow q4 2)) _ (@Tropic.Lin.radd q4 q15 _ _ (@Tropic.spot_intro q4 q15 9 _ 11 rfl rfl) _ _ q44 _ _ (@Tropic.spot_intro q4 q15 8 _ 11 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
                                     have q47 := Tropic.spot_intro q4 q15 9 (Tropic.Op.sub q4 2 (Scale.v (EjS 17))) 11 rfl rfl
                                     have q48 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 (Scale.v (EjS 17)))) (Tropic.Op.leSub q4 2 (Scale.v (EjS 17))) (Scale.two_le (EjS 17))
                                     have q51 := fun (q45 : ¬Tropic.Promo q4 true q8 (Scale.v (EjS 17))) => have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
                                       (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q44 q45) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q47 q48) :);
                                       (Tropic.Lin.finish q4 q15 true q8 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q4 q15 1 q8 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                          (Tropic.Pack.spot (Nat.pow 11 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 9))
                                          (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                          (Nat.pow 11 9))))) (Tropic.Lin.plus _ _ _ _ _ q46 _ q49) 1 (@Tropic.checked q4 q15 _ 11 rfl rfl) (Tropic.Step.pos_one q4) :)
                                     have q52 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q51)
                                     have q53 := Tropic.Mag.weak _ _ _ _ _ _ q44 _ _ (Tropic.spot_intro q4 q15 1 q8 11 rfl rfl) (And.left (View.range v)) (Tropic.Step.cmp_link _ q35 _ _ q52 q9) (@Tropic.Mag.rightMark q4 _ _ _ q17)
                                     have q55 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q15 1 q8 11 rfl rfl)
                                     have q56 := Tropic.Mag.ofUnit _ _ q12 _ (Tropic.Mag.negUnit _ _ _ q55)
                                     have q59 := fun (q57 : Tropic.Good q4 false false q10) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q57)
                                     have q64 := fun (q54 : Tropic.Cmp q4 q35 q10 q8) => have q60 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q10 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q8 11 rfl rfl) q54 q59
                                       (Tropic.Mag.twoMark q4 q12) :); have q61 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q10 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q56 _ q60) (@Tropic.checked q4 q15 _ 11 rfl rfl) :);
                                       have q62 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 6 (Ej 17) 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q8 11 rfl rfl) (@And.right _ _ (@EjS_cmp _))
                                       (Tropic.Step.cmp_z _ _ _ _ q43) q61 :); have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 1 q8 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 6 (Ej 17) 11 rfl rfl) q43 q9 _ q62
                                       (@Tropic.checked q4 q15 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q63 :)
                                     have q65 := Tropic.Mag.weak _ _ _ q35 _ _ (Tropic.spot_intro q4 q15 0 q10 11 rfl rfl) _ _ q44 (Tropic.Step.cost_ub _ _ q64) q59 q37
                                     have q66 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q15 _ _ (@Tropic.Mag.negUnit q4 q15 _ (@Tropic.Mag.ofOne q4 q15 _ (Tropic.spot_intro q4 q15 1 q8 11 rfl rfl)))) _
                                       (Tropic.Mag.plus _ _ _ _ q53 _ q65)
                                     have q67 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q10 11 rfl rfl) _ q66 (@Tropic.checked q4 q15 _ 11 rfl rfl)
                                     have q68 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 6 (Ej 17) 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q8 11 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q43) q67
                                     have q69 := Tropic.checked q4 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                       (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))) 11 rfl rfl
                                     have q70 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 1 q8 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 6 (Ej 17) 11 rfl rfl) q43 q9 _ q68 q69
                                     have q71 := Tropic.spot_intro q4 q15 7 (Scale.v floorG) 11 rfl rfl
                                     have q74 := fun (q1 : ¬floorG ≤ View.level v) => have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 1 q8 11 rfl rfl) _ _ q71 q1 q9 _ (@Tropic.Mag.weak q4 q15 _ q5 _ _ q71 q8 _
                                       (Tropic.spot_intro q4 q15 1 q8 11 rfl rfl) (@And.left _ _ (@SlackS_cmp _)) (@Tropic.Step.cmp_z q4 _ _ q8 q1) (@Tropic.Mag.leftMark q4 _ q5 q12 (Tropic.Mag.leftMark _ _ _ _ q17)))
                                       (@Tropic.checked q4 q15 _ 11 rfl rfl) :); have q73 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q41 q70) q72 :); (Tropic.Mag.finish _ _ q73 :)
                                     exact Classical.byContradiction q74)) le_rfl (by (set_option backward.isDefEq.respectTransparency false in
                                                                                       have q2 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 50) 54 rfl)
                                                                                       have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                       let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                                       let q5 := Tropic.Step.one q4
                                                                                       have q6 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 50) (Ej 54) q5) (@Iff.refl _) q2
                                                                                       let q7 := Scale.v ceilG
                                                                                       have q8 := Tropic.Step.cmp_link q4 q7 (Ej 54) q5 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q6)
                                                                                       let q9 := Tropic.Step.cost q4 (Scale.v (EjS 50))
                                                                                       let q10 := Tropic.Step.cost q4 (Scale.v (View.level v))
                                                                                       have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                       have q12 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q9) fun h => q5) (Tropic.fork q4 2
                                                                                                                             (fun h => Scale.v (EjS 50)) fun h => q10)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Scale.v (View.level v))
                                                                                         fun h => Ej 54) (Tropic.fork q4 6 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v (EjS 50)))) }) 1 q5 11 rfl rfl
                                                                                       have q13 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q9) fun h => q5) (Tropic.fork q4 2
                                                                                                                             (fun h => Scale.v (EjS 50)) fun h => q10)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Scale.v (View.level v))
                                                                                         fun h => Ej 54) (Tropic.fork q4 6 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v (EjS 50)))) }) 5 (Ej 54) 11 rfl rfl
                                                                                       have q14 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Ej 50) q7)
                                                                                       have q15 := Tropic.Mag.weak _ _ _ _ _ _ q13 _ _ q12 (And.right (EjS_cmp 54)) (Tropic.Step.cmp_z _ _ _ _ q6) (Tropic.Mag.rightMark _ _ _ _ q14)
                                                                                       have q16 := Tropic.checked q4 ({ base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q9) fun h => q5) (Tropic.fork q4 2
                                                                                                                          (fun h => Scale.v (EjS 50)) fun h => q10)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Scale.v (View.level v))
                                                                                         fun h => Ej 54) (Tropic.fork q4 6 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v (EjS 50)))) }) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                         (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1))
                                                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) 11 rfl rfl
                                                                                       have q17 := Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ q13 q6 q8 _ q15 q16
                                                                                       let q19 := Tropic.Step.two q4
                                                                                       have q22 := fun (q20 : Tropic.Good q4 false false q10) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q20)
                                                                                       have q26 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q9) fun h => q5) (Tropic.fork q4 2
                                                                                                                             (fun h => Scale.v (EjS 50)) fun h => q10)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Scale.v (View.level v))
                                                                                         fun h => Ej 54) (Tropic.fork q4 6 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v (EjS 50)))) }) 3 q10 11 rfl rfl
                                                                                       have q31 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q9) fun h => q5) (Tropic.fork q4 2
                                                                                                                             (fun h => Scale.v (EjS 50)) fun h => q10)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Scale.v (View.level v))
                                                                                         fun h => Ej 54) (Tropic.fork q4 6 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v (EjS 50)))) }) 4 (Scale.v (View.level v)) 11 rfl rfl
                                                                                       have q32 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Ej 50) q7)
                                                                                       have q38 := fun (q36 : Tropic.Good q4 false false q9) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q36)
                                                                                       have q50 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q9) fun h => q5) (Tropic.fork q4 2
                                                                                                                             (fun h => Scale.v (EjS 50)) fun h => q10)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Scale.v (View.level v))
                                                                                         fun h => Ej 54) (Tropic.fork q4 6 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v (EjS 50)))) }) 0 q9 11 rfl rfl
                                                                                       have q51 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q9) fun h => q5) (Tropic.fork q4 2
                                                                                                                             (fun h => Scale.v (EjS 50)) fun h => q10)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Scale.v (View.level v))
                                                                                         fun h => Ej 54) (Tropic.fork q4 6 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v (EjS 50)))) }) 2 (Scale.v (EjS 50)) 11 rfl rfl
                                                                                       have q54 := Tropic.Lin.ofZero _ _ true q5 _ (@Tropic.Lin.rzPlus q4 _ _ (@Tropic.Lin.rscale q4 _ _ _ (@Tropic.spot_intro q4 _ 6 _ 11 rfl rfl) q5 _ q12 1 2
                                                                                         (@Tropic.Op.castRow q4 2)) _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 7 _ 11 rfl rfl) _ _ q51 _ _ (@Tropic.spot_intro q4 _ 6 _ 11 rfl rfl)
                                                                                         (@Tropic.Op.subRow q4 _ _)))
                                                                                       have q55 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q9) fun h => q5) (Tropic.fork q4 2
                                                                                                                             (fun h => Scale.v (EjS 50)) fun h => q10)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Scale.v (View.level v))
                                                                                         fun h => Ej 54) (Tropic.fork q4 6 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v (EjS 50)))) }) 7 (Tropic.Op.sub q4 2 (Scale.v (EjS 50))) 11 rfl rfl
                                                                                       have q56 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 (Scale.v (EjS 50)))) (Tropic.Op.leSub q4 2 (Scale.v (EjS 50))) (Scale.two_le
                                                                                         (EjS 50))
                                                                                       have q59 := fun (q53 : ¬Tropic.Promo q4 true q5 (Scale.v (EjS 50))) => have q57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                         (Nat.pow 11 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q51 q53) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7)))
                                                                                         (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q55 q56) :);
                                                                                         (Tropic.Lin.finish q4 ({ base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q9) fun h => q5) (Tropic.fork q4 2 (fun h =>
                                                                                                                    Scale.v (EjS 50)) fun h => q10)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Scale.v (View.level v)) fun h => Ej 54)
                                                                                            (Tropic.fork q4 6 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v (EjS 50)))) }) true q5 true (Tropic.Pack.spot (Nat.pow 11 1)) q12
                                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                            (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.spot (Nat.pow 11 2)))
                                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap
                                                                                            (Tropic.Pack.spot (Nat.pow 11 7))))) (Tropic.Lin.plus _ _ _ _ _ q54 _ q57) 1 (@Tropic.checked q4 _ _ 11 rfl rfl) (Tropic.Step.pos_one q4) :)
                                                                                       have q60 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q59)
                                                                                       have q61 := Tropic.Mag.weak _ _ _ _ _ _ q51 _ _ q12 (@And.left _ _ (@EjS_cmp _)) (Tropic.Step.cmp_link _ q19 _ _ q60 q8)
                                                                                         (@Tropic.Mag.leftMark q4 _ _ q7 q14)
                                                                                       have q71 := fun (q1 : ¬View.level v ≤ ceilG) => have q30 := (fun (q18 : Tropic.Cmp q4 q19 q10 q5) => have q23 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                         (@Tropic.spot_intro q4 _ 3 q10 11 rfl rfl) _ _ q12 q18 q22 (Tropic.Mag.twoMark q4 q7) :); have q24 := (Tropic.Mag.plus _ _ _ _
                                                                                         (@Tropic.Mag.ofUnit q4 _ q7 _ (@Tropic.Mag.negUnit q4 _ _ (@Tropic.Mag.ofOne q4 _ _ q12))) _ q23 :); have q25 := (Tropic.Mag.forceMark _ _ _ _ _
                                                                                         (@Tropic.spot_intro q4 _ 3 q10 11 rfl rfl) _ q24 (@Tropic.checked q4 _ _ 11 rfl rfl) :); have q27 := (Tropic.Mag.plus _ _ _ _
                                                                                         (Tropic.Mag.marked _ _ _ _ _ q26 q25) _ (@Tropic.Mag.weak q4 _ q7 q19 _ _ (@Tropic.spot_intro q4 _ 4 _ 11 rfl rfl) q10 _ q26
                                                                                         (@Tropic.Step.cost_lb q4 _) (@Tropic.Step.cmp_z q4 q7 _ q5 q1) (Tropic.Mag.twoMark q4 q7)) :); have q28 := (Tropic.Mag.plus _ _ _ _
                                                                                         (@Tropic.Mag.ofUnit q4 _ q7 _ (@Tropic.Mag.ofOne q4 _ _ q12)) _ q27 :); have q29 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _
                                                                                         (@Tropic.spot_intro q4 _ 4 _ 11 rfl rfl) q1 q8 _ q28 (@Tropic.checked q4 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q29 :) :);
                                                                                         have q33 := (Tropic.Mag.weak _ _ _ q19 _ _ q26 _ _ q31 (Tropic.Step.cost_ub _ _ q30) q22 q32 :); have q34 := (Tropic.Step.cmp_z q4 q7 (Scale.v
                                                                                         (View.level v)) q5 q1 :); have q49 := (fun (q35 : Tropic.Cmp q4 q19 q9 q5) => have q39 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                         (@Tropic.spot_intro q4 _ 0 q9 11 rfl rfl) _ _ q12 q35 q38 (Tropic.Mag.twoMark q4 q7) :); have q40 := (Tropic.Mag.plus _ _ _ _
                                                                                         (@Tropic.Mag.ofUnit q4 _ q7 _ (@Tropic.Mag.negUnit q4 _ _ (@Tropic.Mag.ofOne q4 _ _ q12))) _ q39 :); have q41 := (Tropic.Mag.forceMark _ _ _ _ _
                                                                                         (@Tropic.spot_intro q4 _ 0 q9 11 rfl rfl) _ q40 (@Tropic.checked q4 _ _ 11 rfl rfl) :); have q42 := (Tropic.Mag.weak _ _ _ _ _ _ q31 _ _ q12 (And.right
                                                                                         (View.range v)) q34 q41 :); have q43 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 _ q7 q19 q10 _ q26 _ _ q31 (Tropic.Step.cost_ub _ _ q30) q22
                                                                                         (Tropic.Mag.twoMark q4 q7)) _ q42 :); have q44 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ q7 _ (@Tropic.Mag.negUnit q4 _ _
                                                                                         (@Tropic.Mag.ofOne q4 _ _ q12))) _ q43 :); have q45 := (Tropic.Mag.forceMark _ _ _ _ _ q26 _ q44 (@Tropic.checked q4 _ _ 11 rfl rfl) :);
                                                                                         have q46 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q26 q45) _ (@Tropic.Mag.weak q4 _ q7 q19 _ _ q31 q10 _ q26
                                                                                         (@Tropic.Step.cost_lb q4 _) q34 (Tropic.Mag.twoMark q4 q7)) :); have q47 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ q7 _
                                                                                         (@Tropic.Mag.ofOne q4 _ _ q12)) _ q46 :); have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ q31 q1 q8 _ q47 (@Tropic.checked q4 _ _ 11 rfl rfl) :);
                                                                                         (Tropic.Mag.finish _ _ q48 :) :); have q52 := (Tropic.Mag.weak _ _ _ q19 _ _ q50 _ _ q51 (Tropic.Step.cost_ub _ _ q49) q38 q32 :);
                                                                                         have q62 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.negUnit q4 _ _ (@Tropic.Mag.ofOne q4 _ _ q12))) _
                                                                                         (Tropic.Mag.plus _ _ _ _ q52 _ q61) :); have q63 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q9 11 rfl rfl) _ q62
                                                                                         (@Tropic.checked q4 _ _ 11 rfl rfl) :); have q64 := (Tropic.Mag.weak _ _ _ _ _ _ q31 _ _ q12 (And.right (View.range v)) q34 q63 :);
                                                                                         have q65 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.negUnit q4 _ _ (@Tropic.Mag.ofOne q4 _ _ q12))) _
                                                                                         (Tropic.Mag.plus _ _ _ _ q33 _ q64) :); have q66 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 3 q10 11 rfl rfl) _ q65
                                                                                         (@Tropic.checked q4 _ _ 11 rfl rfl) :); have q67 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q26 q66) _
                                                                                         (@Tropic.Mag.weak q4 _ _ q19 _ _ q31 q10 _ q26 (@Tropic.Step.cost_lb q4 _) q34 q32) :); have q68 := (Tropic.Mag.plus _ _ _ _
                                                                                         (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q12)) _ q67 :); have q69 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _
                                                                                         (@Tropic.spot_intro q4 _ 4 _ 11 rfl rfl) q1 q8 _ q68 (@Tropic.checked q4 _ _ 11 rfl rfl) :);
                                                                                         (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q17 q69) :)
                                                                                       exact Classical.byContradiction q71))

/-- For a final station. -/
abbrev finish : Params :=
  z.params floorG ceilG false le_rfl (by (set_option backward.isDefEq.respectTransparency false in
                                          have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                          let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                          let q5 := Slack 600000000
                                          have q7 := fun (q2 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _ (@Slack_growth _))
                                            (Tropic.Step.of_zero q4 q5 true q2)
                                          have q8 := Tropic.Step.cmp_link q4 (Scale.v floorG) q5 (Tropic.Step.one q4) (@And.right _ _ (@SlackS_cmp _)) q7
                                          let q9 := Slack 0
                                          let q10 := Q 510000000
                                          have q11 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v floorG) (Tropic.fork q4 2 (fun h => q9)
                                                                                fun h => Ej 54)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (Ej 0) (Ej 54)) fun h => Ej 0) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4
                                            (Ej 0) q10) (Tropic.fork q4 7 (fun h => q10) fun h => Tropic.Op.sub q4 q9 q10))) }) 0 (Tropic.Step.one q4) 15 rfl rfl
                                          have q12 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v floorG) (Tropic.fork q4 2 (fun h => q9)
                                                                                fun h => Ej 54)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (Ej 0) (Ej 54)) fun h => Ej 0) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4
                                            (Ej 0) q10) (Tropic.fork q4 7 (fun h => q10) fun h => Tropic.Op.sub q4 q9 q10))) }) 1 (Scale.v floorG) 15 rfl rfl
                                          have q14 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Scale.v ceilG) q5)
                                          have q16 := Tropic.checked q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v floorG) (Tropic.fork q4 2 (fun h => q9)
                                                                             fun h => Ej 54)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (Ej 0) (Ej 54)) fun h => Ej 0) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4
                                            (Ej 0) q10) (Tropic.fork q4 7 (fun h => q10) fun h => Tropic.Op.sub q4 q9 q10))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) 15 rfl rfl
                                          have q18 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 54 rfl)
                                          have q19 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 0) (Ej 54) (Tropic.Step.one q4)) (@Iff.refl _) q18
                                          have q20 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 3 _ 15 rfl rfl) _ _ q11 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q19) (@Tropic.Mag.leftMark q4 _ _ q5 q14)
                                          have q22 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v floorG) (Tropic.fork q4 2 (fun h => q9)
                                                                                fun h => Ej 54)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (Ej 0) (Ej 54)) fun h => Ej 0) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4
                                            (Ej 0) q10) (Tropic.fork q4 7 (fun h => q10) fun h => Tropic.Op.sub q4 q9 q10))) }) 6 (Tropic.Op.sub q4 (Ej 0) q10) 15 rfl rfl
                                          have q23 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v floorG) (Tropic.fork q4 2 (fun h => q9)
                                                                                fun h => Ej 54)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (Ej 0) (Ej 54)) fun h => Ej 0) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4
                                            (Ej 0) q10) (Tropic.fork q4 7 (fun h => q10) fun h => Tropic.Op.sub q4 q9 q10))) }) 7 q10 15 rfl rfl
                                          have q24 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v floorG) (Tropic.fork q4 2 (fun h => q9)
                                                                                fun h => Ej 54)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (Ej 0) (Ej 54)) fun h => Ej 0) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4
                                            (Ej 0) q10) (Tropic.fork q4 7 (fun h => q10) fun h => Tropic.Op.sub q4 q9 q10))) }) 5 (Ej 0) 15 rfl rfl
                                          have q25 := Tropic.Lin.radd _ _ _ _ q22 _ _ q23 _ _ q24 (Tropic.Op.subRow q4 (Ej 0) q10)
                                          have q26 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q4 _ 8 _ 15 rfl rfl) _ _ q23 _ _ (@Tropic.spot_intro q4 _ 2 q9 15 rfl rfl) (Tropic.Op.subRow q4 q9 q10)
                                          have q27 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q25) _ q26
                                          have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 4 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 3 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 5 _ 15 rfl rfl)
                                            (@Tropic.Op.subRow q4 _ _)) _ q27
                                          have q29 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v floorG) (Tropic.fork q4 2 (fun h => q9)
                                                                                fun h => Ej 54)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (Ej 0) (Ej 54)) fun h => Ej 0) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4
                                            (Ej 0) q10) (Tropic.fork q4 7 (fun h => q10) fun h => Tropic.Op.sub q4 q9 q10))) }) 3 (Ej 54) 15 rfl rfl
                                          have q31 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v floorG) (Tropic.fork q4 2 (fun h => q9)
                                                                                fun h => Ej 54)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (Ej 0) (Ej 54)) fun h => Ej 0) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4
                                            (Ej 0) q10) (Tropic.fork q4 7 (fun h => q10) fun h => Tropic.Op.sub q4 q9 q10))) }) 4 (Tropic.Op.sub q4 (Ej 0) (Ej 54)) 15 rfl rfl
                                          have q32 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (Ej 0) (Ej 54))) (Tropic.Op.leSub q4 (Ej 0) (Ej 54)) (@And.left _ _ (@Ej_trigger _))
                                          have q33 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 (Ej 0) q10)) (Tropic.Op.eqSub q4 (Ej 0) q10) (And.left (And.right (Ej_trigger 0)))
                                          have q34 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ q22 (Tropic.Step.of_zero _ _ false q33)
                                          have q35 := And.right (And.right (And.right (Slack_growth 0)))
                                          have q36 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 q9 q10)) (Tropic.Op.eqSub q4 q9 q10) q35
                                          have q37 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v floorG) (Tropic.fork q4 2 (fun h => q9)
                                                                                fun h => Ej 54)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (Ej 0) (Ej 54)) fun h => Ej 0) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4
                                            (Ej 0) q10) (Tropic.fork q4 7 (fun h => q10) fun h => Tropic.Op.sub q4 q9 q10))) }) 8 (Tropic.Op.sub q4 q9 q10) 15 rfl rfl
                                          have q38 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ q37 (Tropic.Step.of_zero _ _ true q36)
                                          have q39 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 6)) q34 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) q38
                                          have q40 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q31 q32) _ q39
                                          have q42 := fun (q21 : ¬Tropic.Promo q4 true q9 (Ej 54)) => have q30 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q28) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))
                                            (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q29 q21) :); (Tropic.Lin.finish q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h =>
                                                                                                                       Scale.v floorG) (Tropic.fork q4 2 (fun h => q9) fun h => Ej 54)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h =>
                                                                                               Tropic.Op.sub q4 (Ej 0) (Ej 54)) fun h => Ej 0) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 (Ej 0) q10) (Tropic.fork q4 7 (fun h => q10)
                                                                                               fun h => Tropic.Op.sub q4 q9 q10))) }) true q9 true (Tropic.Pack.spot (Nat.pow 15 2)) (@Tropic.spot_intro q4 _ 2 q9 15 rfl rfl) (Tropic.Pack.plus
                                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 3)))
                                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                               (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                               (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))))) (Tropic.Pack.swap
                                                                                               (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                               (Nat.pow 15 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))))) (Tropic.Lin.plus _ _ _ _ _ q30 _ q40) 0
                                                                                               (@Tropic.checked q4 _ _ 15 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ q9) (@And.left _ _ (Slack_growth 0))) :)
                                          have q43 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q42)
                                          have q44 := @Nat.le_of_ble_eq_true (Nat.succ 0) 600000000 rfl
                                          have q45 := @Iff.mp _ (¬Tropic.Cmp q4 q5 q9 (Tropic.Step.one q4)) (@Iff.refl _) (Slack_gap q44)
                                          have q46 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v floorG) (Tropic.fork q4 2 (fun h => q9)
                                                                                fun h => Ej 54)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (Ej 0) (Ej 54)) fun h => Ej 0) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4
                                            (Ej 0) q10) (Tropic.fork q4 7 (fun h => q10) fun h => Tropic.Op.sub q4 q9 q10))) }) 2 q9 15 rfl rfl
                                          have q47 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Scale.v ceilG) q5)
                                          have q48 := Tropic.Mag.weak _ _ _ (Tropic.Step.two q4) _ _ q46 _ _ q29 q43 (Tropic.Step.cmp_z _ _ _ _ q45) q47
                                          have q49 := Tropic.checked q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v floorG) (Tropic.fork q4 2 (fun h => q9)
                                                                             fun h => Ej 54)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (Ej 0) (Ej 54)) fun h => Ej 0) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4
                                            (Ej 0) q10) (Tropic.fork q4 7 (fun h => q10) fun h => Tropic.Op.sub q4 q9 q10))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3))
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))))) 15 rfl rfl
                                          have q50 := Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ q46 q45 q8 _ (Tropic.Mag.plus _ _ _ _ q20 _ q48) q49
                                          have q52 := fun (q1 : ¬floorG ≤ ceilG) => have q13 := (Tropic.Step.cmp_z q4 (Scale.v ceilG) (Scale.v floorG) (Tropic.Step.one q4) q1 :); have q15 := (Tropic.Mag.weak _ _ _ _ _ _ q12 _ _ q11
                                            (And.left (SlackS_cmp 600000000)) q13 (Tropic.Mag.rightMark _ _ _ _ q14) :); have q17 := (Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ q12 q1 q8 _ q15 q16 :);
                                            (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q17 q50) :)
                                          exact Classical.byContradiction q52)) le_rfl

theorem facts :
    (z.bar = R.v) ∧ ((z.n : ℝˢ) = Q 1000000000) ∧
    (hcard z.L : ℝˢ) ≤ Cloud 640000000 ∧ 10^12 ≤ z.K0 :=
  ⟨z.size.bar, by rw [z.size.n]; rfl, z.size.lanes, z.size.bound_K0.1⟩

instance test_L : Testable z.L := by
  rw [testable_iff_card]; (set_option backward.isDefEq.respectTransparency false in
                           let q2 : (Hy ℝ) := hnatCast (hcard z.L)
                           have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                           let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                           let q6 := Q 300000000
                           let q7 := Tropic.Step.zero q5
                           have q9 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 q7 q6) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q6 true q3)
                           let q10 := Tropic.Step.one q5
                           have q11 := Tropic.Step.cmp_link q5 (Scale.v R) q6 q10 (@And.right _ _ (@QS_cmp _)) q9
                           let q12 := Cloud 640000000
                           have q13 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q12) fun h => q12))
                                                                 (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Cloud 1) fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) (Tropic.fork q5 7 (fun h =>
                             Tropic.Step.cost q5 horizonH) fun h => Tropic.Op.sub q5 q2 q12))) }) 2 (Tropic.Step.cost q5 q12) 9 rfl rfl
                           have q14 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 horizonH q12) (Cloud 1))
                           have q15 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q14)
                           have q16 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q10 9 rfl rfl))) _ (Tropic.Mag.marked _ _ _ _ _ q13 q15)
                           have q19 := fun (q17 : Tropic.Good q5 false false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q5 true true q12) (Tropic.Op.ltNot q5 q7 q12) (@And.left _ _ (@Cloud_growth _)) (Tropic.Step.of_zero q5 q12 true q17)
                           let q20 := Tropic.Step.two q5
                           have q21 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q12) fun h => q12))
                                                                 (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Cloud 1) fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) (Tropic.fork q5 7 (fun h =>
                             Tropic.Step.cost q5 horizonH) fun h => Tropic.Op.sub q5 q2 q12))) }) 3 q12 9 rfl rfl
                           have q22 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 horizonH q12) (Cloud 1))
                           have q23 := Tropic.Mag.weak _ _ _ q20 _ _ q21 _ _ q13 (Tropic.Step.cost_lb q5 q12) q19 q22
                           have q25 := And.left (@And.right _ _ (@And.right _ _ (@facts z)))
                           have q26 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 q12)) (Tropic.Op.leSub q5 q2 q12) q25
                           have q27 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q12) fun h => q12))
                                                                 (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Cloud 1) fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) (Tropic.fork q5 7 (fun h =>
                             Tropic.Step.cost q5 horizonH) fun h => Tropic.Op.sub q5 q2 q12))) }) 8 (Tropic.Op.sub q5 q2 q12) 9 rfl rfl
                           have q37 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q12) fun h => q12))
                                                                 (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Cloud 1) fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) (Tropic.fork q5 7 (fun h =>
                             Tropic.Step.cost q5 horizonH) fun h => Tropic.Op.sub q5 q2 q12))) }) 0 q10 9 rfl rfl
                           have q38 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q12) fun h => q12))
                                                                 (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Cloud 1) fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) (Tropic.fork q5 7 (fun h =>
                             Tropic.Step.cost q5 horizonH) fun h => Tropic.Op.sub q5 q2 q12))) }) 1 q2 9 rfl rfl
                           have q39 := Tropic.checked q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q12) fun h => q12))
                                                              (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Cloud 1) fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) (Tropic.fork q5 7 (fun h =>
                             Tropic.Step.cost q5 horizonH) fun h => Tropic.Op.sub q5 q2 q12))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus
                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                           have q41 := @Nat.le_of_ble_eq_true (Nat.succ 1) 640000000 rfl
                           have q42 := @Iff.mp _ (¬Tropic.Cmp q5 q12 (Cloud 1) q10) (@Iff.refl _) (Cloud_gap q41)
                           have q43 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q12) fun h => q12))
                                                                 (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Cloud 1) fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) (Tropic.fork q5 7 (fun h =>
                             Tropic.Step.cost q5 horizonH) fun h => Tropic.Op.sub q5 q2 q12))) }) 4 (Cloud 1) 9 rfl rfl
                           have q44 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q12) fun h => q12))
                                                                 (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Cloud 1) fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) (Tropic.fork q5 7 (fun h =>
                             Tropic.Step.cost q5 horizonH) fun h => Tropic.Op.sub q5 q2 q12))) }) 5 (Tropic.Step.cost q5 (Cloud 1)) 9 rfl rfl
                           have q45 := Tropic.Mag.weak _ _ _ q20 _ _ q43 _ _ q44 (Tropic.Step.cost_lb q5 (Cloud 1)) (Tropic.Step.cmp_z _ _ _ _ q42) q22
                           have q46 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 5 _ 9 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ q14)) _ q45
                           have q47 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q37)) _ q46
                           have q48 := Tropic.checked q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q12) fun h => q12))
                                                              (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Cloud 1) fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) (Tropic.fork q5 7 (fun h =>
                             Tropic.Step.cost q5 horizonH) fun h => Tropic.Op.sub q5 q2 q12))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus
                             (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 9 4))))))) 9 rfl rfl
                           have q49 := Tropic.Mag.forceOut _ _ _ _ _ _ q37 _ _ q43 q42 q11 _ q47 q48
                           have q50 := @Iff.mp _ (¬Tropic.Cmp q5 (Cloud 1) horizonH q10) (Iff.refl (¬Grow (Cloud 1) horizonH 1)) (And.right (And.right (Cloud_growth 1)))
                           have q51 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q37)) _ (@Tropic.Mag.plus q5 _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 7 _ 9 rfl rfl)
                             (@Tropic.Mag.leftMark q5 _ _ q12 (Tropic.Mag.leftMark _ _ _ _ q14))) _ (@Tropic.Mag.weak q5 _ _ q20 _ _ (@Tropic.spot_intro q5 _ 6 _ 9 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 7 _ 9 rfl rfl)
                             (@Tropic.Step.cost_lb q5 _) (@Tropic.Step.cmp_z q5 _ _ q10 q50) q22))
                           have q52 := Tropic.Mag.forceOut _ _ _ _ _ _ q37 _ _ (@Tropic.spot_intro q5 _ 6 _ 9 rfl rfl) q50 q11 _ q51 (@Tropic.checked q5 _ _ 9 rfl rfl)
                           have q54 := fun (q1 : ¬Grow horizonH q2 1) => have q32 := (fun (q30 : Tropic.Good q5 true true q2) => have q31 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (hcard z.L)) q30 :);
                             (Tropic.Step.cmp_z q5 horizonH q2 q10 q1 q31 :) :); have q34 := (fun (q24 : ¬Tropic.Cmp q5 q20 q2 q12) => have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))
                             (Tropic.Lin.ofSmall _ _ true _ true _ _ q21 q24) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 8))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q27 q26) :); have q29 := (Tropic.Lin.plus _ _ _ _ _
                             (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 8 _ 9 rfl rfl) q12 _ q21 q2 _ (@Tropic.spot_intro q5 _ 1 q2 9 rfl rfl) (@Tropic.Op.subRow q5 q2 q12))) _ q28 :);
                             (Tropic.Lin.finish q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q12) fun h => q12)) (Tropic.fork q5 5
                             (Tropic.fork q5 4 (fun h => Cloud 1) fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 horizonH) fun h =>
                             Tropic.Op.sub q5 q2 q12))) }) true q2 true (Tropic.Pack.spot (Nat.pow 9 1)) (@Tropic.spot_intro q5 _ 1 q2 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 8))
                             (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 9 8))))) q29 0 (@Tropic.checked q5 _ _ 9 rfl rfl) q32 :) :); have q35 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 1 q2 9 rfl rfl) _ _ q21 (Classical.byContradiction q34)
                             (Tropic.Step.cmp_z q5 horizonH q2 q10 q1) q22 :); have q36 := (Tropic.Mag.plus _ _ _ _ q16 _ (Tropic.Mag.plus _ _ _ _ q23 _ q35) :); have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _ q37 _ _ q38 q1 q11 _ q36 q39 :);
                             have q53 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q40 q49) q52 :); (Tropic.Mag.finish _ _ q53 :)
                           exact Classical.byContradiction q54)

example (v : View) : ((z.raw v).n : ℝˢ) ≥ Q 900000000 ∧
    (z.raw v).bar ≤ Q 350000000 ∧ EjS 15 < (z.raw v).G := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := (raw z v).toSettings
   let q3 : (Hy ℝ) := hnatCast q2.n
   let q4 := Q 900000000
   let q5 := q2.bar
   let q6 := Q 350000000
   let q7 := q2.G
   have q8 := @Nat.le_of_ble_eq_true (Nat.succ 350000000) 400000000 rfl
   have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q10 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q9 }
   let q11 := Tropic.Step.one q10
   have q12 := @Iff.mp _ (¬Tropic.Cmp q10 q6 (Q 400000000) q11) (@Iff.refl _) (Q_gap q8)
   have q13 := Tropic.Step.cmp_link q10 (Scale.v q2.h) (Q 400000000) q11 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q12)
   have q14 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 15) 17 rfl)
   have q15 := @Iff.mp _ (¬Tropic.Cmp q10 (Ej 15) (Ej 17) q11) (@Iff.refl _) q14
   let q16 := Tropic.Step.cost q10 (Scale.v (EjS 15))
   let q17 := Tropic.Step.cost q10 (Scale.v (EjS 17))
   let q18 := Tropic.Op.sub q10 q5 q6
   let q19 := Tropic.Op.sub q10 q4 q3
   let q20 := Q 1000000000
   have q21 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q22 : (Tropic.Basis q10) := { base := 11, env := Tropic.fork q10 10 (Tropic.fork q10 4 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q16) fun h => q11) (Tropic.fork q10 2 (fun h => Scale.v (EjS 15)) (Tropic.fork q10 3 (fun h =>
                                       Tropic.Step.cost q10 (Scale.v q7)) fun h => Scale.v q7))) (Tropic.fork q10 7 (Tropic.fork q10 5 (fun h => q17) (Tropic.fork q10 6 (fun h => Scale.v (EjS 17)) fun h => Ej 17)) (Tropic.fork q10 8
                                       (fun h => q18) (Tropic.fork q10 9 (fun h => q6) fun h => q5)))) (Tropic.fork q10 15 (Tropic.fork q10 12 (Tropic.fork q10 11 (fun h => Scale.v R) fun h => Tropic.Op.sub q10 q5 (Scale.v R))
     (Tropic.fork q10 13 (fun h => q19) (Tropic.fork q10 14 (fun h => q3) fun h => q4))) (Tropic.fork q10 18 (Tropic.fork q10 16 (fun h => Tropic.Op.sub q10 q3 q20) (Tropic.fork q10 17 (fun h => q20) fun h => Tropic.Step.cost q10 q4))
     (Tropic.fork q10 19 (fun h => 2) (Tropic.fork q10 20 (fun h => Tropic.Op.sub q10 2 (Scale.v (EjS 15))) fun h => Tropic.Op.sub q10 2 (Scale.v (EjS 17)))))) }
   have q23 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q10 q22 1 q11 11 rfl rfl)
   have q24 := Tropic.Mag.ofUnit _ _ (Ej 15) _ (Tropic.Mag.negUnit _ _ _ q23)
   have q25 := Tropic.spot_intro q10 q22 6 (Scale.v (EjS 17)) 11 rfl rfl
   have q27 := Tropic.Lin.ofZero _ _ true q11 _ (@Tropic.Lin.rzPlus q10 q22 _ (@Tropic.Lin.rscale q10 q22 _ _ (@Tropic.spot_intro q10 q22 19 _ 11 rfl rfl) q11 _ (Tropic.spot_intro q10 q22 1 q11 11 rfl rfl) 1 2 (@Tropic.Op.castRow q10 2)) _
     (@Tropic.Lin.radd q10 q22 _ _ (@Tropic.spot_intro q10 q22 21 _ 11 rfl rfl) _ _ q25 _ _ (@Tropic.spot_intro q10 q22 19 _ 11 rfl rfl) (@Tropic.Op.subRow q10 _ _)))
   have q28 := Tropic.spot_intro q10 q22 21 (Tropic.Op.sub q10 2 (Scale.v (EjS 17))) 11 rfl rfl
   have q29 := @Iff.mp _ (Tropic.Good q10 true true (Tropic.Op.sub q10 2 (Scale.v (EjS 17)))) (Tropic.Op.leSub q10 2 (Scale.v (EjS 17))) (Scale.two_le (EjS 17))
   have q32 := fun (q26 : ¬Tropic.Promo q10 true q11 (Scale.v (EjS 17))) => have q30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q25 q26) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 21))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q28 q29) :); (Tropic.Lin.finish q10 q22 true q11 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q10 q22 1 q11 11 rfl rfl) (Tropic.Pack.plus
                                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 19)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                            (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 21)) (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.swap
                                                                                            (Tropic.Pack.spot (Nat.pow 11 19))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                            (Nat.pow 11 21))))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q30) 1 (@Tropic.checked q10 q22 _ 11 rfl rfl) (Tropic.Step.pos_one q10) :)
   have q33 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q32)
   let q34 := Tropic.Step.two q10
   have q35 := Tropic.spot_intro q10 q22 4 (Scale.v q7) 11 rfl rfl
   have q38 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q22 _ (@Tropic.Lin.radd q10 q22 q19 _ (@Tropic.spot_intro q10 q22 13 q19 11 rfl rfl) q3 _ (@Tropic.spot_intro q10 q22 14 q3 11 rfl rfl) q4 _
     (@Tropic.spot_intro q10 q22 15 q4 11 rfl rfl) (@Tropic.Op.subRow q10 q4 q3))) _ (@Tropic.Lin.rzNeg q10 q22 _ (@Tropic.Lin.radd q10 q22 _ _ (@Tropic.spot_intro q10 q22 16 _ 11 rfl rfl) q20 _
     (Tropic.spot_intro q10 q22 17 q20 11 rfl rfl) q3 _ (@Tropic.spot_intro q10 q22 14 q3 11 rfl rfl) (@Tropic.Op.subRow q10 q3 q20)))
   have q40 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q10 q22 18 _ 11 rfl rfl) (Tropic.Mag.rootMark q10 q4)
   have q41 := Tropic.Mag.ofUnit _ _ q4 _ q23
   have q42 := @Nat.le_of_ble_eq_true (Nat.succ 700000000) 900000000 rfl
   have q43 := @Iff.mp _ (¬Tropic.Cmp q10 (Q 700000000) q4 q11) (@Iff.refl _) (Q_gap q42)
   have q44 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q10 q22 15 q4 11 rfl rfl) _ _ (@Tropic.spot_intro q10 q22 18 _ 11 rfl rfl) (Tropic.Step.cost_lb q10 q4) (Tropic.Step.cmp_z _ _ _ _ q43) (Tropic.Mag.twoMark q10 q4)
   have q45 := @Nat.le_of_ble_eq_true (Nat.succ 900000000) 1000000000 rfl
   have q46 := @Iff.mp _ (¬Tropic.Cmp q10 q4 q20 q11) (@Iff.refl _) (Q_gap q45)
   have q49 := Tropic.checked q10 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 18)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 18)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 15)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 15))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 17))))))) 11 rfl rfl
   have q51 := fun (q39 : Tropic.Cmp q10 q34 q20 q4) => have q47 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q22 17 q20 11 rfl rfl) _ _ (Tropic.spot_intro q10 q22 15 q4 11 rfl rfl) q39 (Tropic.Step.cmp_z _ _ _ _ q46)
     (Tropic.Mag.twoMark q10 q4) :); have q48 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q41 _ q40) _ (Tropic.Mag.plus _ _ _ _ q44 _ q47) :); have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q10 q22 1 q11 11 rfl rfl) _ _ (Tropic.spot_intro q10 q22 17 q20 11 rfl rfl) q46 q13 _ q48 q49 :); (Tropic.Mag.finish _ _ q50 :)
   have q52 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q22 15 q4 11 rfl rfl) q51
   have q53 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q20 _ q38) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 15))) q52
   have q55 := @Iff.mp _ (Tropic.Good q10 false false (Tropic.Op.sub q10 q3 q20)) (Tropic.Op.eqSub q10 q3 q20) (@And.left _ _ (@And.right _ _ (@facts z)))
   have q56 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (@Tropic.spot_intro q10 q22 16 _ 11 rfl rfl) (Tropic.Step.of_zero _ _ false q55)
   have q59 := fun (q37 : ¬Tropic.Promo q10 false q20 q19) => have q54 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q22 13 q19 11 rfl rfl) q37 :); have q57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 13)) q54
     (Tropic.Pack.spot (Nat.pow 11 16)) q56 :); (Tropic.Lin.finish q10 q22 true q20 true (Tropic.Pack.spot (Nat.pow 11 17)) (Tropic.spot_intro q10 q22 17 q20 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 13)) (Tropic.Pack.spot (Nat.pow 11 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 15)))))
                                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 16)) (Tropic.Pack.spot (Nat.pow 11 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 14))))))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 15)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 13)) (Tropic.Pack.spot (Nat.pow 11 16)))) (Tropic.Lin.plus _ _ _ _ _ q53 _ q57) 0
                                                   (@Tropic.checked q10 q22 _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q10 _ q20) (@And.left _ _ (@Q_large _))) :)
   have q60 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q59)
   have q61 := @Iff.mpr _ (Tropic.Good q10 true true q19) (Tropic.Op.leSub q10 q4 q3) (Tropic.Step.sign_cover _ _ q60)
   have q63 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzNeg q10 q22 _ (@Tropic.Lin.radd q10 q22 q18 _ (@Tropic.spot_intro q10 q22 8 q18 11 rfl rfl) q6 _ (Tropic.spot_intro q10 q22 9 q6 11 rfl rfl) q5 _
     (@Tropic.spot_intro q10 q22 10 q5 11 rfl rfl) (@Tropic.Op.subRow q10 q5 q6)))
   have q65 := Tropic.spot_intro q10 q22 11 (Scale.v R) 11 rfl rfl
   have q67 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q10 q5 _) (@And.left _ _ (@facts z)))
   have q68 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (@Tropic.spot_intro q10 q22 12 _ 11 rfl rfl) q67
   have q71 := And.left (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
   have q72 := @Iff.mp (0 < q5) (¬Tropic.Good q10 true true q5) (Tropic.Op.ltNot q10 (Tropic.Step.zero q10) q5) q71
   have q74 := fun (q66 : ¬Tropic.Promo q10 true q5 (Scale.v R)) => have q69 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 11))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q65 q66) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 12))) q68 :); have q70 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q22 _ q5 _ (@Tropic.Lin.radd q10 q22 _ _ (@Tropic.spot_intro q10 q22 12 _ 11 rfl rfl) _ _ q65 q5 _ (Tropic.spot_intro q10 q22 10 q5 11 rfl rfl)
     (@Tropic.Op.subRow q10 q5 _))) _ q69 :); (Tropic.Lin.finish q10 q22 true q5 true (Tropic.Pack.spot (Nat.pow 11 10)) (Tropic.spot_intro q10 q22 10 q5 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                 (Nat.pow 11 12)) (Tropic.Pack.spot (Nat.pow 11 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 11)))
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 12))))) q70 0 (@Tropic.checked q10 q22 _ 11 rfl rfl) q72 :)
   have q75 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q74)
   have q76 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v q2.u) q5 q11) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
   have q77 := Tropic.Step.cmp_link _ q34 _ _ q75 (Tropic.Step.cmp_z _ _ _ _ q76)
   have q78 := Tropic.Mag.weak _ _ _ _ _ _ q65 _ _ (Tropic.spot_intro q10 q22 1 q11 11 rfl rfl) (@And.left _ _ (@QS_cmp _)) q77 (Tropic.Mag.rootMark q10 (Q 300000000))
   have q79 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q10 q22 10 q5 11 rfl rfl) _ _ q65 q75 (Tropic.Step.cmp_z _ _ _ _ q76) (Tropic.Mag.twoMark q10 (Q 300000000))
   have q80 := @Nat.le_of_ble_eq_true (Nat.succ 300000000) 350000000 rfl
   have q81 := @Iff.mp _ (¬Tropic.Cmp q10 (Q 300000000) q6 q11) (@Iff.refl _) (Q_gap q80)
   have q84 := Tropic.checked q10 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 10))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))))))) 11 rfl rfl
   have q86 := fun (q64 : Tropic.Cmp q10 q34 q6 q5) => have q82 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q22 9 q6 11 rfl rfl) _ _ (Tropic.spot_intro q10 q22 10 q5 11 rfl rfl) q64 (Tropic.Step.cmp_z _ _ _ _ q81)
     (Tropic.Mag.twoMark q10 (Q 300000000)) :); have q83 := (Tropic.Mag.plus _ _ _ _ q78 _ (Tropic.Mag.plus _ _ _ _ q79 _ q82) :); have q85 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q22 1 q11 11 rfl rfl) _ _
     (Tropic.spot_intro q10 q22 9 q6 11 rfl rfl) q81 q13 _ q83 q84 :); (Tropic.Mag.finish _ _ q85 :)
   have q87 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q22 10 q5 11 rfl rfl) q86
   have q91 := fun (q62 : ¬Tropic.Promo q10 false q6 q18) => have q88 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q22 8 q18 11 rfl rfl) q62 :); have q89 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 10))) q87 (Tropic.Pack.spot (Nat.pow 11 8)) q88 :); (Tropic.Lin.finish q10 q22 true q6 true (Tropic.Pack.spot (Nat.pow 11 9)) (Tropic.spot_intro q10 q22 9 q6 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.spot (Nat.pow 11 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))))) (Tropic.Pack.plus
                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))) (Tropic.Pack.spot (Nat.pow 11 8)))) (Tropic.Lin.plus _ _ _ _ _ q63 _ q89) 0 (@Tropic.checked q10 q22 _ 11 rfl rfl)
                                                                        (@Iff.mp _ _ (@Tropic.Op.ltNot q10 _ q6) (@And.left _ _ (@Q_large _))) :)
   have q92 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q91)
   have q93 := @Iff.mpr _ (Tropic.Good q10 true true q18) (Tropic.Op.leSub q10 q5 q6) (Tropic.Step.sign_cover _ _ q92)
   have q96 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v q2.h) (Scale.v q7) q11) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))
   have q97 := Tropic.spot_intro q10 q22 2 (Scale.v (EjS 15)) 11 rfl rfl
   have q99 := Tropic.Mag.ofUnit _ _ q34 _ (Tropic.Mag.negUnit _ _ _ q23)
   have q102 := fun (q100 : Tropic.Good q10 false false q16) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q100)
   have q106 := @Iff.mp _ (¬Tropic.Cmp q10 q34 (Scale.v q7) q11) (@Iff.refl _) (@And.left _ _ (@Settings.on_sharp q2))
   have q107 := Tropic.checked q10 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 4))))) 11 rfl rfl
   have q112 := Tropic.Lin.ofZero _ _ true q11 _ (@Tropic.Lin.rzPlus q10 q22 _ (@Tropic.Lin.rscale q10 q22 _ _ (@Tropic.spot_intro q10 q22 19 _ 11 rfl rfl) q11 _ (Tropic.spot_intro q10 q22 1 q11 11 rfl rfl) 1 2 (@Tropic.Op.castRow q10 2)) _
     (@Tropic.Lin.radd q10 q22 _ _ (@Tropic.spot_intro q10 q22 20 _ 11 rfl rfl) _ _ q97 _ _ (@Tropic.spot_intro q10 q22 19 _ 11 rfl rfl) (@Tropic.Op.subRow q10 _ _)))
   have q113 := Tropic.spot_intro q10 q22 20 (Tropic.Op.sub q10 2 (Scale.v (EjS 15))) 11 rfl rfl
   have q114 := @Iff.mp _ (Tropic.Good q10 true true (Tropic.Op.sub q10 2 (Scale.v (EjS 15)))) (Tropic.Op.leSub q10 2 (Scale.v (EjS 15))) (Scale.two_le (EjS 15))
   have q117 := fun (q111 : ¬Tropic.Promo q10 true q11 (Scale.v (EjS 15))) => have q115 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q97 q111) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 20))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q113 q114) :); (Tropic.Lin.finish q10 q22 true q11 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q10 q22 1 q11 11 rfl rfl) (Tropic.Pack.plus
                                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 19)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                              (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 20)) (Tropic.Pack.spot (Nat.pow 11 2)))
                                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 19))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap
                                                                                              (Tropic.Pack.spot (Nat.pow 11 20))))) (Tropic.Lin.plus _ _ _ _ _ q112 _ q115) 1 (@Tropic.checked q10 q22 _ 11 rfl rfl)
                                                                                              (Tropic.Step.pos_one q10) :)
   have q118 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q117)
   have q119 := Tropic.Mag.weak _ _ _ _ _ _ q97 _ _ (Tropic.spot_intro q10 q22 1 q11 11 rfl rfl) (@And.left _ _ (@EjS_cmp _)) (Tropic.Step.cmp_link _ q34 _ _ q118 q13) (Tropic.Mag.rootMark q10 (Ej 15))
   have q124 := Tropic.Mag.ofUnit _ _ (Scale.v q2.h) _ (Tropic.Mag.negUnit _ _ _ q23)
   have q129 := Tropic.Mag.ofUnit _ _ (Scale.v q2.h) _ q23
   have q131 := fun (q123 : Tropic.Cmp q10 q34 (Tropic.Step.cost q10 (Scale.v q7)) q11) => have q125 := (Tropic.Mag.plus _ _ _ _ q124 _ (@Tropic.Mag.weak q10 q22 _ q34 _ _ (@Tropic.spot_intro q10 q22 3 _ 11 rfl rfl) q11 _
     (Tropic.spot_intro q10 q22 1 q11 11 rfl rfl) q123 (@Tropic.Step.cmp_link q10 q34 _ _ (@Tropic.Step.cost_lb q10 _) (Tropic.Step.cmp_z _ _ _ _ q96)) (@Tropic.Mag.twoMark q10 _)) :); have q126 := (Tropic.Mag.forceMark _ _ _ _ _
     (@Tropic.spot_intro q10 q22 3 _ 11 rfl rfl) _ q125 (@Tropic.checked q10 q22 _ 11 rfl rfl) :); have q127 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q10 q22 3 _ 11 rfl rfl) q126 :); have q128 := (Tropic.Mag.plus _ _ _ _ q127 _
     (@Tropic.Mag.weak q10 q22 _ q34 _ _ q35 _ _ (@Tropic.spot_intro q10 q22 3 _ 11 rfl rfl) (@Tropic.Step.cost_lb q10 _) (Tropic.Step.cmp_z _ _ _ _ q96) (@Tropic.Mag.twoMark q10 _)) :); have q130 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q10 q22 1 q11 11 rfl rfl) _ _ q35 q96 q13 _ (Tropic.Mag.plus _ _ _ _ q129 _ q128) (@Tropic.checked q10 q22 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q130 :)
   have q132 := Tropic.Mag.weak _ _ _ q34 _ _ (@Tropic.spot_intro q10 q22 3 _ 11 rfl rfl) _ _ q35 (Tropic.Step.cost_ub _ _ q131) (@Tropic.Step.cmp_link q10 q34 _ _ (@Tropic.Step.cost_lb q10 _) (Tropic.Step.cmp_z _ _ _ _ q96))
     (Tropic.Mag.twoMark q10 (Ej 15))
   have q139 := fun (q137 : Tropic.Good q10 false false q17) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q137)
   have q144 := fun (q136 : Tropic.Cmp q10 q34 q17 q11) => have q140 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q22 5 q17 11 rfl rfl) _ _ (Tropic.spot_intro q10 q22 1 q11 11 rfl rfl) q136 q139 (Tropic.Mag.twoMark q10
     (Ej 15)) :); have q141 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q10 q22 5 q17 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q24 _ q140) (@Tropic.checked q10 q22 _ 11 rfl rfl) :); have q142 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q10 q22 7 (Ej 17) 11 rfl rfl) _ _ (Tropic.spot_intro q10 q22 1 q11 11 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q15) q141 :); have q143 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q10 q22 1 q11 11 rfl rfl) _ _ (Tropic.spot_intro q10 q22 7 (Ej 17) 11 rfl rfl) q15 q13 _ q142 (@Tropic.checked q10 q22 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q143 :)
   have q145 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q10 q22 5 q17 11 rfl rfl) _ _ q25 (Tropic.Step.cost_ub _ _ q144) q139 (Tropic.Mag.twoMark q10 (Ej 15))
   have q149 := Tropic.checked q10 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 7))))) 11 rfl rfl
   have q151 := fun (q1 : ¬(q3 ≥ q4 ∧ q5 ≤ q6 ∧ EjS 15 < q7)) => have q95 := (fun (q36 : ¬Tropic.Cmp q10 (Scale.v (EjS 15)) (Scale.v q7) q11) => have q94 := (@And.intro _ (EjS 15 < q7) q93 (@Iff.mpr _ _ (@Iff.refl _) q36) :); (q1
     (And.intro q61 q94) :) :); have q109 := (fun (q98 : Tropic.Cmp q10 q34 q16 q11) => have q103 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q22 0 q16 11 rfl rfl) _ _ (Tropic.spot_intro q10 q22 1 q11 11 rfl rfl) q98 q102
     (Tropic.Mag.rootMark q10 q34) :); have q104 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q10 q22 0 q16 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q99 _ q103) (@Tropic.checked q10 q22 _ 11 rfl rfl) :);
     have q105 := (Tropic.Mag.weak _ _ _ _ _ _ q35 _ _ (Tropic.spot_intro q10 q22 1 q11 11 rfl rfl) (Classical.byContradiction q95) (Tropic.Step.cmp_z _ _ _ _ q96) q104 :); have q108 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q10 q22 1 q11 11 rfl rfl) _ _ q35 q106 q13 _ q105 q107 :); (Tropic.Mag.finish _ _ q108 :) :); have q110 := (Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q10 q22 0 q16 11 rfl rfl) _ _ q97
     (Tropic.Step.cost_ub _ _ q109) q102 (Tropic.Mag.twoMark q10 (Ej 15)) :); have q120 := (Tropic.Mag.plus _ _ _ _ q24 _ (Tropic.Mag.plus _ _ _ _ q110 _ q119) :); have q121 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q10 q22 0 q16 11 rfl rfl) _ q120 (@Tropic.checked q10 q22 _ 11 rfl rfl) :); have q122 := (Tropic.Mag.weak _ _ _ _ _ _ q35 _ _ (Tropic.spot_intro q10 q22 1 q11 11 rfl rfl) (Classical.byContradiction q95)
     (Tropic.Step.cmp_z _ _ _ _ q96) q121 :); have q133 := (Tropic.Mag.plus _ _ _ _ q24 _ (Tropic.Mag.plus _ _ _ _ q122 _ q132) :); have q134 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q10 q22 3 _ 11 rfl rfl) _ q133
     (@Tropic.checked q10 q22 _ 11 rfl rfl) :); have q135 := (Tropic.Mag.weak _ _ _ _ _ _ q25 _ _ (Tropic.spot_intro q10 q22 1 q11 11 rfl rfl) (And.left (View.range v)) (Tropic.Step.cmp_link _ q34 _ _ q33 q13) q134 :);
     have q146 := (Tropic.Mag.plus _ _ _ _ q24 _ (Tropic.Mag.plus _ _ _ _ q135 _ q145) :); have q147 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q10 _ 5 _ 11 rfl rfl) _ q146 (@Tropic.checked q10 q22 _ 11 rfl rfl) :);
     have q148 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q22 7 (Ej 17) 11 rfl rfl) _ _ (Tropic.spot_intro q10 q22 1 q11 11 rfl rfl) (And.right (EjS_cmp 17)) (Tropic.Step.cmp_z _ _ _ _ q15) q147 :);
     have q150 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q22 1 q11 11 rfl rfl) _ _ (Tropic.spot_intro q10 q22 7 (Ej 17) 11 rfl rfl) q15 q13 _ q148 q149 :); (Tropic.Mag.finish _ _ q150 :)
   exact Classical.byContradiction q151)

example : Testable z.finish.L := inferInstance

-- Aid TC when reducing settings projections.
instance light_u : U.Light z.primes := z.size.small
instance light_r : R.Light z.primes := z.finish.r_small
instance light_finish : floorG.Light z.primes := z.finish.g_small
instance light_raw (v : View) : v.level.Light z.primes := (z.raw v).g_small
instance light_high : (EjS 50).Light z.primes := z.light_raw .high
instance light_mid : (EjS 17).Light z.primes := z.light_raw .mid

end Soundstage
end OAI.NumberTheory.EllipticRank.Casting
