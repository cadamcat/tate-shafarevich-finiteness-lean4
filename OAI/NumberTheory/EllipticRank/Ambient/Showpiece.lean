-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.EllipticRank.Ambient.Rack
public import OAI.NumberTheory.EllipticRank.Rebase.Contract

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open scoped OAI.NumberTheory.EllipticRank.FQ
open OAI.NumberTheory.RankCircuits Square

open NSA HX Growth ScaleSeq

set_option synthInstance.maxSize 4096

instance (v : View) : v.level.Small Quota :=
  Scale.small_hFin (by (set_option backward.isDefEq.respectTransparency false in
                        let q2 : (Hy ℝ) := hnatCast (EjN 14)
                        have q3 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 17) 50 rfl)
                        have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                        let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                        let q6 := Tropic.Step.one q5
                        have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 17) (Ej 50) q6) (@Iff.refl _) q3
                        have q8 := Tropic.Step.cmp_link q5 (Scale.v (EjS 50)) (Ej 50) q6 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q7)
                        have q9 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 14) 17 rfl)
                        have q10 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 14) (Ej 17) q6) (@Iff.refl _) q9
                        let q11 := Tropic.Step.cost q5 (Scale.v (EjS 17))
                        have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                        let q13 := Q 510000000
                        let q14 : (Tropic.Basis q5) := { base := 15, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q11) (Tropic.fork q5 1 (fun h => q6) fun h => Scale.v (EjS 17))) (Tropic.fork q5 4 (Tropic.fork q5 3
                                                           (fun h => Ej 17) fun h => q2) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 (Ej 14)) fun h => Ej 14))) (Tropic.fork q5 10 (Tropic.fork q5 8 (Tropic.fork q5 7 (fun h => 2) fun h =>
                          Tropic.Op.sub q5 2 (Scale.v (EjS 17))) (Tropic.fork q5 9 (fun h => Tropic.Step.cost q5 (Ej 17)) fun h => q13)) (Tropic.fork q5 12 (Tropic.fork q5 11 (fun h => Tropic.Op.sub q5 q2 (Ej 14)) fun h => Tropic.Op.sub q5
                          (Ej 0) (Ej 14)) (Tropic.fork q5 13 (fun h => Ej 0) fun h => Tropic.Op.sub q5 (Ej 0) q13))) }
                        have q15 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q14 1 q6 15 rfl rfl)
                        have q16 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q5 (Ej 14) (Scale.v (View.level v))) _ (Tropic.Mag.negUnit _ _ _ q15)
                        have q17 := Tropic.spot_intro q5 q14 2 (Scale.v (EjS 17)) 15 rfl rfl
                        have q19 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzPlus q5 q14 _ (@Tropic.Lin.rscale q5 q14 _ _ (@Tropic.spot_intro q5 q14 7 _ 15 rfl rfl) q6 _ (Tropic.spot_intro q5 q14 1 q6 15 rfl rfl) 1 2
                          (@Tropic.Op.castRow q5 2)) _ (@Tropic.Lin.radd q5 q14 _ _ (@Tropic.spot_intro q5 q14 8 _ 15 rfl rfl) _ _ q17 _ _ (@Tropic.spot_intro q5 q14 7 _ 15 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
                        have q20 := Tropic.spot_intro q5 q14 8 (Tropic.Op.sub q5 2 (Scale.v (EjS 17))) 15 rfl rfl
                        have q21 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 2 (Scale.v (EjS 17)))) (Tropic.Op.leSub q5 2 (Scale.v (EjS 17))) (Scale.two_le (EjS 17))
                        have q24 := fun (q18 : ¬Tropic.Promo q5 true q6 (Scale.v (EjS 17))) => have q22 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q17 q18)
                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q20 q21) :);
                          (Tropic.Lin.finish q5 q14 true q6 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q5 q14 1 q6 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                             (Nat.pow 15 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.spot (Nat.pow 15 2)))
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))))
                             (Tropic.Lin.plus _ _ _ _ _ q19 _ q22) 1 (@Tropic.checked q5 q14 _ 15 rfl rfl) (Tropic.Step.pos_one q5) :)
                        have q25 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q24)
                        let q26 := Tropic.Step.two q5
                        have q27 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Ej 14) (Scale.v (View.level v)))
                        have q28 := Tropic.Mag.weak _ _ _ _ _ _ q17 _ _ (Tropic.spot_intro q5 q14 1 q6 15 rfl rfl) (And.left (View.range v)) (Tropic.Step.cmp_link _ q26 _ _ q25 q8) (Tropic.Mag.rightMark _ _ _ _ q27)
                        have q31 := Tropic.Mag.ofUnit _ _ q26 _ (Tropic.Mag.negUnit _ _ _ q15)
                        have q37 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q14 5 _ 15 rfl rfl) (Tropic.Mag.rootMark q5 (Ej 14))
                        have q38 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 14 rfl)
                        have q39 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 0) (Ej 14) q6) (@Iff.refl _) q38
                        have q40 := Tropic.Mag.weak _ _ _ q26 _ _ (Tropic.spot_intro q5 q14 6 (Ej 14) 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q14 5 _ 15 rfl rfl) (Tropic.Step.cost_lb q5 (Ej 14)) (Tropic.Step.cmp_z _ _ _ _ q39)
                          (Tropic.Mag.twoMark q5 (Ej 14))
                        have q41 := Tropic.Mag.ofUnit _ _ (Ej 14) _ q15
                        have q42 := Tropic.Mag.plus _ _ _ _ q37 _ q40
                        have q45 := Tropic.spot_intro q5 q14 11 (Tropic.Op.sub q5 q2 (Ej 14)) 15 rfl rfl
                        have q46 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 _) (@EjN_cast _))
                        have q59 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q14 _ _ (@Tropic.spot_intro q5 q14 12 _ 15 rfl rfl) _ _ (Tropic.spot_intro q5 q14 6 (Ej 14) 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q14 13 _ 15 rfl rfl)
                          (@Tropic.Op.subRow q5 _ _)) _ (@Tropic.Lin.rzNeg q5 q14 _ (@Tropic.Lin.radd q5 q14 _ _ (@Tropic.spot_intro q5 q14 14 _ 15 rfl rfl) q13 _ (Tropic.spot_intro q5 q14 10 q13 15 rfl rfl) _ _
                          (@Tropic.spot_intro q5 q14 13 _ 15 rfl rfl) (@Tropic.Op.subRow q5 _ q13)))
                        have q60 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q14 _ (@Tropic.Lin.radd q5 q14 _ _ q45 _ _ (Tropic.spot_intro q5 q14 6 (Ej 14) 15 rfl rfl) q2 _ (Tropic.spot_intro q5 q14 4 q2 15 rfl rfl)
                          (@Tropic.Op.subRow q5 q2 _))) _ q59
                        have q63 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 _) (@EjN_cast _))
                        have q64 := Tropic.spot_intro q5 q14 12 (Tropic.Op.sub q5 (Ej 0) (Ej 14)) 15 rfl rfl
                        have q65 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (Ej 0) (Ej 14))) (Tropic.Op.leSub q5 (Ej 0) (Ej 14)) (@And.left _ _ (@Ej_trigger _))
                        have q66 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 (Ej 0) q13)) (Tropic.Op.eqSub q5 (Ej 0) q13) (And.left (And.right (Ej_trigger 0)))
                        have q67 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (@Tropic.spot_intro q5 q14 14 _ 15 rfl rfl) (Tropic.Step.of_zero _ _ false q66)
                        have q68 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q64 q65) (Tropic.Pack.spot (Nat.pow 15 14)) q67
                        have q69 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q45 q63) _ q68
                        have q71 := fun (q58 : ¬Tropic.Cmp q5 q26 q13 q2) => have q61 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q14 4 q2 15 rfl rfl) q58 :); have q62 := (Tropic.Lin.plus _ _ _ _ _
                          (Tropic.Lin.ofZero _ _ true q13 _ q60) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) q61 :);
                          (Tropic.Lin.finish q5 q14 true q13 true (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.spot_intro q5 q14 10 q13 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                             (Nat.pow 15 14)) (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.spot
                             (Nat.pow 15 11)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.spot (Nat.pow 15 14))))) (Tropic.Lin.plus _ _ _ _ _ q62 _ q69) 0 (@Tropic.checked q5 q14 _ 15 rfl rfl)
                             (@Iff.mp _ _ (@Tropic.Op.ltNot q5 _ q13) (@And.left _ _ (@Q_large _))) :)
                        have q74 := fun (q72 : Tropic.Good q5 false false q13) => @Iff.mp (0 < q13) (¬Tropic.Good q5 true true q13) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q13) (@And.left _ _ (@Q_large _))
                          (Tropic.Step.of_zero q5 q13 true q72)
                        have q75 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 10 q13 15 rfl rfl) _ _ (Tropic.spot_intro q5 q14 4 q2 15 rfl rfl) (Classical.byContradiction q71) q74 (Tropic.Mag.twoMark q5 (Ej 14))
                        have q83 := @Iff.mp _ (¬Tropic.Cmp q5 q26 q13 q6) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                        have q84 := Tropic.checked q5 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                          (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus
                          (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))))))) 15 rfl rfl
                        have q89 := fun (q87 : Tropic.Good q5 false false q11) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q87)
                        have q99 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Ej 14) (Scale.v (View.level v)))
                        have q104 := Tropic.checked q5 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1))
                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) 15 rfl rfl
                        have q109 := fun (q1 : ¬Scale.Mod (View.level v) q2) => have q52 := (fun (q49 : Tropic.Good q5 true true q2) => have q50 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (EjN 14)) q49 :); (Tropic.Step.cmp_z q5 (Scale.v
                          (View.level v)) q2 q6 q1 q50 :) :); have q54 := (fun (q43 : ¬Tropic.Promo q5 true q2 (Ej 14)) => have q44 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q14 6 (Ej 14) 15 rfl rfl) q43 :);
                          have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) q44 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q45 q46) :);
                          have q48 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q14 _ q2 _ (@Tropic.Lin.radd q5 q14 _ _ (@Tropic.spot_intro q5 q14 11 _ 15 rfl rfl) _ _ (Tropic.spot_intro q5 q14 6 (Ej 14) 15 rfl rfl) q2 _
                          (Tropic.spot_intro q5 q14 4 q2 15 rfl rfl) (@Tropic.Op.subRow q5 q2 _))) _ q47 :); (Tropic.Lin.finish q5 q14 true q2 true (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.spot_intro q5 q14 4 q2 15 rfl rfl)
                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.swap
                          (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11))))) q48 0 (@Tropic.checked q5 q14 _ 15 rfl rfl) q52 :) :); have q55 := (Tropic.Step.promo_cmp _ _ _ _
                          (Classical.byContradiction q54) :); have q56 := (Tropic.Step.cmp_z q5 (Scale.v (View.level v)) q2 q6 q1 :); have q57 := (Tropic.Mag.weak _ _ _ q26 _ _ (Tropic.spot_intro q5 q14 4 q2 15 rfl rfl) _ _
                          (Tropic.spot_intro q5 q14 6 (Ej 14) 15 rfl rfl) q55 q56 (Tropic.Mag.twoMark q5 (Ej 14)) :); have q80 := (fun (q36 : Tropic.Cmp q5 q26 (Ej 17) q13) => have q76 := (Tropic.Mag.weak _ _ _ _ _ _
                          (Tropic.spot_intro q5 q14 3 (Ej 17) 15 rfl rfl) _ _ (Tropic.spot_intro q5 q14 10 q13 15 rfl rfl) q36 (Tropic.Step.cmp_z _ _ _ _ q10) (Tropic.Mag.twoMark q5 (Ej 14)) :); have q77 := (Tropic.Mag.plus _ _ _ _ q57 _
                          (Tropic.Mag.plus _ _ _ _ q75 _ q76) :); have q78 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q41 _ q42) _ q77 :); have q79 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 1 q6 15 rfl rfl) _ _
                          (Tropic.spot_intro q5 q14 3 (Ej 17) 15 rfl rfl) q10 q8 _ q78 (@Tropic.checked q5 q14 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q79 :) :); have q81 := (Tropic.Mag.strong _ _ q26 _ _ _
                          (Tropic.spot_intro q5 q14 10 q13 15 rfl rfl) _ _ (Tropic.spot_intro q5 q14 3 (Ej 17) 15 rfl rfl) q80 q74 :); have q82 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q14 q26 q26 _ _
                          (@Tropic.spot_intro q5 q14 3 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q14 9 _ 15 rfl rfl) (@Tropic.Step.cost_lb q5 _) (Tropic.Step.cmp_z _ _ _ _ q10) (@Tropic.Mag.rootMark q5 q26)) _ q81 :); have q86 := (fun
                          (q30 : Tropic.Cmp q5 q26 (Tropic.Step.cost q5 (Ej 17)) q6) => have q32 := (Tropic.Mag.plus _ _ _ _ q31 _ (@Tropic.Mag.weak q5 q14 q26 q26 _ _ (@Tropic.spot_intro q5 q14 9 _ 15 rfl rfl) q6 _
                          (Tropic.spot_intro q5 q14 1 q6 15 rfl rfl) q30 (@Tropic.Step.cmp_link q5 q26 _ _ (@Tropic.Step.cost_lb q5 _) (Tropic.Step.cmp_z _ _ _ _ q10)) (@Tropic.Mag.rootMark q5 q26)) :);
                          have q33 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 q14 9 _ 15 rfl rfl) _ q32 (@Tropic.checked q5 q14 _ 15 rfl rfl) :); have q34 := (Tropic.Mag.marked _ _ _ _ _
                          (@Tropic.spot_intro q5 q14 9 _ 15 rfl rfl) q33 :); have q35 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q26 _ q15) _ q34 :); have q85 := (Tropic.Mag.forceOut _ _ _ _ _ _
                          (Tropic.spot_intro q5 q14 1 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q14 10 q13 15 rfl rfl) q83 q8 _ (Tropic.Mag.plus _ _ _ _ q35 _ q82) q84 :); (Tropic.Mag.finish _ _ q85 :) :); have q98 := (fun
                          (q29 : Tropic.Cmp q5 q26 q11 q6) => have q90 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 0 q11 15 rfl rfl) _ _ (Tropic.spot_intro q5 q14 1 q6 15 rfl rfl) q29 q89 (Tropic.Mag.rootMark q5 q26) :);
                          have q91 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q14 0 q11 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q31 _ q90) (@Tropic.checked q5 q14 _ 15 rfl rfl) :); have q92 := (Tropic.Mag.weak _ _ _ _ _ _
                          (Tropic.spot_intro q5 q14 3 (Ej 17) 15 rfl rfl) _ _ (Tropic.spot_intro q5 q14 1 q6 15 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10) q91 :); have q93 := (Tropic.Mag.plus _ _ _ _
                          (@Tropic.Mag.weak q5 q14 q26 q26 _ _ (@Tropic.spot_intro q5 q14 9 _ 15 rfl rfl) _ _ (Tropic.spot_intro q5 q14 3 (Ej 17) 15 rfl rfl) (@Tropic.Step.cost_ub q5 _ q86) (@Tropic.Step.cmp_link q5 q26 _ _
                          (@Tropic.Step.cost_lb q5 _) (Tropic.Step.cmp_z _ _ _ _ q10)) (@Tropic.Mag.rootMark q5 q26)) _ q92 :); have q94 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 q14 9 _ 15 rfl rfl) _
                          (Tropic.Mag.plus _ _ _ _ q31 _ q93) (@Tropic.checked q5 q14 _ 15 rfl rfl) :); have q95 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q14 9 _ 15 rfl rfl) q94 :); have q96 := (Tropic.Mag.plus _ _ _ _
                          (Tropic.Mag.ofUnit _ _ q26 _ q15) _ q95 :); have q97 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 1 q6 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q14 9 _ 15 rfl rfl) q86 q8 _ q96
                          (@Tropic.checked q5 q14 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q97 :) :); have q100 := (Tropic.Mag.weak _ _ _ q26 _ _ (Tropic.spot_intro q5 q14 0 q11 15 rfl rfl) _ _ q17 (Tropic.Step.cost_ub _ _ q98) q89 q99 :);
                          have q101 := (Tropic.Mag.plus _ _ _ _ q16 _ (Tropic.Mag.plus _ _ _ _ q28 _ q100) :); have q102 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 _ 15 rfl rfl) _ q101
                          (@Tropic.checked q5 q14 _ 15 rfl rfl) :); have q103 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 3 (Ej 17) 15 rfl rfl) _ _ (Tropic.spot_intro q5 q14 1 q6 15 rfl rfl) (And.right (EjS_cmp 17))
                          (Tropic.Step.cmp_z _ _ _ _ q10) q102 :); have q105 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 1 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q14 3 (Ej 17) 15 rfl rfl) q10 q8 _ q103 q104 :);
                          have q106 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q14 _ _ (@Tropic.Mag.ofUnit q5 q14 _ _ q15) _ (@Tropic.Mag.marked q5 q14 _ _ _ (@Tropic.spot_intro q5 q14 5 _ 15 rfl rfl)
                          (@Tropic.Mag.leftMark q5 _ _ _ q27))) _ (@Tropic.Mag.plus q5 q14 _ _ (@Tropic.Mag.weak q5 q14 _ q26 _ _ (Tropic.spot_intro q5 q14 6 (Ej 14) 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q14 5 _ 15 rfl rfl)
                          (Tropic.Step.cost_lb q5 (Ej 14)) (Tropic.Step.cmp_z _ _ _ _ q39) q99) _ (@Tropic.Mag.weak q5 q14 _ q26 q2 _ (Tropic.spot_intro q5 q14 4 q2 15 rfl rfl) _ _ (Tropic.spot_intro q5 q14 6
                          (Ej 14) 15 rfl rfl) q55 q56 q99)) :); have q107 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 1 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q14 4 q2 15 rfl rfl) q1 q8 _ q106
                          (@Tropic.checked q5 q14 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q105 q107) :)
                        exact Classical.byContradiction q109))
instance : View.high.level.Small Quota :=
  Scale.small_hFin (by (set_option backward.isDefEq.respectTransparency false in
                        let q2 : (Hy ℝ) := hnatCast (EjN 14)
                        have q3 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 14) 50 rfl)
                        have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                        let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                        let q6 := Tropic.Step.one q5
                        have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 14) (Ej 50) q6) (@Iff.refl _) q3
                        let q8 := Scale.v (EjS 50)
                        have q9 := Tropic.Step.cmp_link q5 q8 (Ej 50) q6 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q7)
                        let q10 := Scale.v (View.level View.high)
                        let q12 := Tropic.Step.cost q5 q8
                        have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                        let q14 := Tropic.Op.sub q5 2 q10
                        let q15 : (Tropic.Basis q5) := { base := 15, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q12) (Tropic.fork q5 1 (fun h => Tropic.Step.cost q5 q10) fun h => q10)) (Tropic.fork q5 4
                                                           (Tropic.fork q5 3 (fun h => q8) fun h => q14) (Tropic.fork q5 5 (fun h => q6) fun h => Ej 50))) (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h => q2) (Tropic.fork q5 8 (fun h =>
                          Tropic.Step.cost q5 (Ej 14)) fun h => Ej 14)) (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => 2) fun h => Tropic.Op.sub q5 q10 q8) (Tropic.fork q5 12 (fun h => Tropic.Op.sub q5 2 q8) fun h => Tropic.Op.sub q5 q2
                          (Ej 14)))) }
                        have q16 := Tropic.spot_intro q5 q15 11 (Tropic.Op.sub q5 q10 q8) 15 rfl rfl
                        have q17 := Tropic.Lin.radd _ _ _ _ q16 _ _ (Tropic.spot_intro q5 q15 3 q8 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 2 q10 15 rfl rfl) (Tropic.Op.subRow q5 q10 q8)
                        have q18 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q5 q15 12 _ 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 3 q8 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 10 2 15 rfl rfl) (Tropic.Op.subRow q5 2 q8)
                        have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q17) _ q18
                        have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale q5 _ _ _ (@Tropic.spot_intro q5 _ 10 _ 15 rfl rfl) q6 _ (@Tropic.spot_intro q5 _ 5 q6 15 rfl rfl) 1 2 (@Tropic.Op.castRow q5 2)) _ q19
                        have q23 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q10 q8) rfl)
                        have q24 := Tropic.spot_intro q5 q15 12 (Tropic.Op.sub q5 2 q8) 15 rfl rfl
                        have q25 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 2 q8)) (Tropic.Op.leSub q5 2 q8) (Scale.two_le (EjS 50))
                        have q26 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q16 q23) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q24 q25)
                        have q28 := fun (q11 : ¬Tropic.Promo q5 true q6 q10) => have q21 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q15 2 q10 15 rfl rfl) q11 :); have q22 := (Tropic.Lin.plus _ _ _ _ _
                          (Tropic.Lin.ofZero _ _ true q6 _ q20) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) q21 :);
                          (Tropic.Lin.finish q5 q15 true q6 true (Tropic.Pack.spot (Nat.pow 15 5)) (@Tropic.spot_intro q5 _ 5 q6 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                             (Tropic.Pack.spot (Nat.pow 15 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 5)) 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                             (Nat.pow 15 11)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.Pack.spot
                             (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 15 12))))) (Tropic.Lin.plus _ _ _ _ _ q22 _ q26) 1 (@Tropic.checked q5 q15 _ 15 rfl rfl) (Tropic.Step.pos_one q5) :)
                        have q29 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q28)
                        let q30 := Tropic.Step.two q5
                        have q31 := Tropic.spot_intro q5 q15 1 (Tropic.Step.cost q5 q10) 15 rfl rfl
                        have q32 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Ej 14) q10)
                        have q33 := Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q5 q15 2 q10 15 rfl rfl) _ _ q31 (Tropic.Step.cost_lb q5 q10) (Tropic.Step.cmp_link _ q30 _ _ q29 q9) q32
                        have q34 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 1 _ 15 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ (@Tropic.Mag.rootMark q5 _))) _ q33
                        have q36 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q15 5 q6 15 rfl rfl)
                        have q37 := Tropic.Mag.ofUnit _ _ (Ej 14) _ (Tropic.Mag.negUnit _ _ _ q36)
                        have q40 := fun (q38 : Tropic.Good q5 false false q12) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q38)
                        have q45 := fun (q35 : Tropic.Cmp q5 q30 q12 q6) => have q41 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 0 q12 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 5 q6 15 rfl rfl) q35 q40 (Tropic.Mag.twoMark q5
                          (Ej 14)) :); have q42 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q15 0 q12 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q37 _ q41) (@Tropic.checked q5 q15 _ 15 rfl rfl) :);
                          have q43 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 6 (Ej 50) 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 5 q6 15 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q7) q42 :);
                          have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 5 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 6 (Ej 50) 15 rfl rfl) q7 q9 _ q43 (@Tropic.checked q5 q15 _ 15 rfl rfl) :);
                          (Tropic.Mag.finish _ _ q44 :)
                        have q46 := Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q5 q15 0 q12 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 3 q8 15 rfl rfl) (Tropic.Step.cost_ub _ _ q45) q40 q32
                        have q48 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q15 _ (@Tropic.Lin.radd q5 q15 q14 _ (Tropic.spot_intro q5 q15 4 q14 15 rfl rfl) q10 _ (Tropic.spot_intro q5 q15 2 q10 15 rfl rfl) _ _
                          (Tropic.spot_intro q5 q15 10 2 15 rfl rfl) (@Tropic.Op.subRow q5 _ q10))) _ (Tropic.Lin.rzNeg _ _ _ q17)
                        have q49 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q15 _ (@Tropic.Lin.rscale q5 q15 _ _ (Tropic.spot_intro q5 q15 10 2 15 rfl rfl) q6 _ (Tropic.spot_intro q5 q15 5 q6 15 rfl rfl) 1 2
                          (@Tropic.Op.castRow q5 2))) _ q48
                        have q51 := Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q5 q15 0 q12 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 3 q8 15 rfl rfl) (Tropic.Step.cost_ub _ _ q45) q40 (Tropic.Mag.twoMark q5 (Ej 14))
                        have q53 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzPlus q5 q15 _ (@Tropic.Lin.rscale q5 q15 _ _ (Tropic.spot_intro q5 q15 10 2 15 rfl rfl) q6 _ (Tropic.spot_intro q5 q15 5 q6 15 rfl rfl) 1 2
                          (@Tropic.Op.castRow q5 2)) _ q18)
                        have q57 := fun (q52 : ¬Tropic.Promo q5 true q6 q8) => have q54 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q15 3 q8 15 rfl rfl) q52 :); have q55 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                          (Tropic.Pack.spot (Nat.pow 15 3))) q54 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q24 q25) :);
                          (Tropic.Lin.finish q5 q15 true q6 true (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.spot_intro q5 q15 5 q6 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                             (Nat.pow 15 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 5)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.Pack.spot (Nat.pow 15 3)))
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12)))))
                             (Tropic.Lin.plus _ _ _ _ _ q53 _ q55) 1 (@Tropic.checked q5 q15 _ 15 rfl rfl) (Tropic.Step.pos_one q5) :)
                        have q58 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q57)
                        have q64 := fun (q50 : Tropic.Cmp q5 q30 q8 q6) => have q59 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 3 q8 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 5 q6 15 rfl rfl) q50
                          (Tropic.Step.cmp_link _ q30 _ _ q58 q9) (Tropic.Mag.twoMark q5 (Ej 14)) :); have q60 := (Tropic.Mag.plus _ _ _ _ q37 _ (Tropic.Mag.plus _ _ _ _ q51 _ q59) :); have q61 := (Tropic.Mag.forceMark _ _ _ _ _
                          (Tropic.spot_intro q5 q15 0 q12 15 rfl rfl) _ q60 (@Tropic.checked q5 q15 _ 15 rfl rfl) :); have q62 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 6 (Ej 50) 15 rfl rfl) _ _
                          (Tropic.spot_intro q5 q15 5 q6 15 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q7) q61 :); have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 5 q6 15 rfl rfl) _ _
                          (Tropic.spot_intro q5 q15 6 (Ej 50) 15 rfl rfl) q7 q9 _ q62 (@Tropic.checked q5 q15 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q63 :)
                        have q65 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q15 5 q6 15 rfl rfl) q64
                        have q66 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) q65 2
                        have q67 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q49) _ q66
                        have q70 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q57)
                        have q72 := fun (q47 : ¬Tropic.Cmp q5 q30 q8 q14) => have q68 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q5 q15 4 q14 15 rfl rfl) q47 :); have q69 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                          (Nat.pow 15 4)) q68 (Tropic.Pack.spot (Nat.pow 15 11)) (@Tropic.Lin.ofGood q5 q15 _ q8 _ _ _ q16 q23) :);
                          (Tropic.Lin.finish q5 q15 true q8 true (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.spot_intro q5 q15 3 q8 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                             (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 5)) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                             (Nat.pow 15 11)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) 2)) (Tropic.Pack.plus
                             (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 11)))) (Tropic.Lin.plus _ _ _ _ _ q67 _ q69) 0 (@Tropic.checked q5 q15 _ 15 rfl rfl) q70 :)
                        have q73 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 3 q8 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 4 q14 15 rfl rfl) (Classical.byContradiction q72) (Tropic.Step.cmp_link _ q30 _ _ q58 q9) q32
                        have q75 := Tropic.Lin.ofZero _ _ true q14 _ (@Tropic.Lin.rzPlus q5 q15 _ (@Tropic.Lin.rscale q5 q15 _ _ (Tropic.spot_intro q5 q15 10 2 15 rfl rfl) q6 _ (Tropic.spot_intro q5 q15 5 q6 15 rfl rfl) 1 2
                          (@Tropic.Op.castRow q5 2)) _ (@Tropic.Lin.radd q5 q15 q14 _ (Tropic.spot_intro q5 q15 4 q14 15 rfl rfl) q10 _ (Tropic.spot_intro q5 q15 2 q10 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 10 2 15 rfl rfl)
                          (@Tropic.Op.subRow q5 _ q10)))
                        have q78 := fun (q76 : ¬Tropic.Good q5 true false q6) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q76)
                        have q79 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q5 q15 5 q6 15 rfl rfl) (Classical.byContradiction q78)
                        have q80 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 5)) q79 2
                        have q86 := fun (q83 : Tropic.Good q5 true false q14) => have q84 := (Tropic.Step.sign_zero _ _ q83 (@Iff.mp _ _ (@Tropic.Op.leSub q5 _ q10) (@Scale.two_le _)) :);
                          (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q72) (Tropic.Step.cmp_link _ q30 _ _ q58 q9) q84 :)
                        have q88 := fun (q74 : ¬Tropic.Cmp q5 q30 q14 q10) => have q81 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q15 2 q10 15 rfl rfl) q74 :); have q82 := (Tropic.Lin.plus _ _ _ _ _ q80
                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) q81 :); (Tropic.Lin.finish q5 q15 true q14 false (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.spot_intro q5 q15 4 q14 15 rfl rfl) (Tropic.Pack.plus
                                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                          (Nat.pow 15 5)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap
                                                                                          (Tropic.Pack.spot (Nat.pow 15 10))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 5)) 2) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                          (Nat.pow 15 2))))) (Tropic.Lin.plus _ _ _ _ _ q75 _ q82) 0 (@Tropic.checked q5 q15 _ 15 rfl rfl) q86 :)
                        have q89 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q72) (Tropic.Step.cmp_link _ q30 _ _ q58 q9)
                        have q90 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 4 q14 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 2 q10 15 rfl rfl) (Classical.byContradiction q88) q89 q32
                        have q91 := Tropic.Mag.plus _ _ _ _ q46 _ (Tropic.Mag.plus _ _ _ _ q73 _ q90)
                        have q92 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 _ 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q34 _ q91) (@Tropic.checked q5 q15 _ 15 rfl rfl)
                        have q93 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 6 (Ej 50) 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 5 q6 15 rfl rfl) (And.right (EjS_cmp 50)) (Tropic.Step.cmp_z _ _ _ _ q7) q92
                        have q94 := Tropic.checked q5 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5))
                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) 15 rfl rfl
                        have q95 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 5 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 6 (Ej 50) 15 rfl rfl) q7 q9 _ q93 q94
                        have q96 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q15 _ _ q36) _ (@Tropic.Mag.marked q5 q15 _ _ _ (@Tropic.spot_intro q5 q15 8 _ 15 rfl rfl) (@Tropic.Mag.leftMark q5 _ _ q10 (@Tropic.Mag.rootMark q5 _)))
                        have q97 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 14 rfl)
                        have q98 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 0) (Ej 14) q6) (@Iff.refl _) q97
                        have q99 := Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q5 q15 9 (Ej 14) 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q15 8 _ 15 rfl rfl) (Tropic.Step.cost_lb q5 (Ej 14)) (Tropic.Step.cmp_z _ _ _ _ q98) q32
                        have q102 := Tropic.spot_intro q5 q15 13 (Tropic.Op.sub q5 q2 (Ej 14)) 15 rfl rfl
                        have q103 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 _) (@EjN_cast _))
                        have q116 := fun (q1 : ¬Scale.Mod (View.level View.high) q2) => have q108 := (fun (q106 : Tropic.Good q5 true true q2) => have q107 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (EjN 14)) q106 :);
                          (Tropic.Step.cmp_z q5 q10 q2 q6 q1 q107 :) :); have q110 := (fun (q100 : ¬Tropic.Promo q5 true q2 (Ej 14)) => have q101 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q15 9 (Ej 14) 15 rfl rfl) q100 :);
                          have q104 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))) q101 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q102 q103) :);
                          have q105 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q15 _ q2 _ (@Tropic.Lin.radd q5 q15 _ _ (@Tropic.spot_intro q5 q15 13 _ 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 9 (Ej 14) 15 rfl rfl) q2 _
                          (Tropic.spot_intro q5 q15 7 q2 15 rfl rfl) (@Tropic.Op.subRow q5 q2 _))) _ q104 :); (Tropic.Lin.finish q5 q15 true q2 true (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.spot_intro q5 q15 7 q2 15 rfl rfl)
                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.spot (Nat.pow 15 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))) (Tropic.Pack.plus (Tropic.Pack.swap
                          (Tropic.Pack.spot (Nat.pow 15 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))))) q105 0 (@Tropic.checked q5 q15 _ 15 rfl rfl) q108 :) :); have q111 := (Tropic.Step.promo_cmp _ _ _ _
                          (Classical.byContradiction q110) :); have q112 := (Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q5 q15 7 q2 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 9 (Ej 14) 15 rfl rfl) q111
                          (Tropic.Step.cmp_z q5 q10 q2 q6 q1) q32 :); have q113 := (Tropic.Mag.plus _ _ _ _ q96 _ (Tropic.Mag.plus _ _ _ _ q99 _ q112) :); have q114 := (Tropic.Mag.forceOut _ _ _ _ _ _
                          (Tropic.spot_intro q5 q15 5 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 7 q2 15 rfl rfl) q1 q9 _ q113 (@Tropic.checked q5 q15 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q95 q114) :)
                        exact Classical.byContradiction q116))
instance : View.mid.level.Small Quota :=
  Scale.small_hFin (by (set_option backward.isDefEq.respectTransparency false in
                        let q2 : (Hy ℝ) := hnatCast (EjN 14)
                        have q3 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 14) 17 rfl)
                        have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                        let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                        let q6 := Tropic.Step.one q5
                        have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 14) (Ej 17) q6) (@Iff.refl _) q3
                        let q8 := Scale.v (EjS 17)
                        have q9 := Tropic.Step.cmp_link q5 q8 (Ej 17) q6 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q7)
                        let q10 := Scale.v (View.level View.mid)
                        let q12 := Tropic.Step.cost q5 q8
                        have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                        let q14 := Tropic.Op.sub q5 2 q10
                        let q15 : (Tropic.Basis q5) := { base := 15, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q12) (Tropic.fork q5 1 (fun h => Tropic.Step.cost q5 q10) fun h => q10)) (Tropic.fork q5 4
                                                           (Tropic.fork q5 3 (fun h => q8) fun h => q14) (Tropic.fork q5 5 (fun h => q6) fun h => Ej 17))) (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h => q2) (Tropic.fork q5 8 (fun h =>
                          Tropic.Step.cost q5 (Ej 14)) fun h => Ej 14)) (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => 2) fun h => Tropic.Op.sub q5 q10 q8) (Tropic.fork q5 12 (fun h => Tropic.Op.sub q5 2 q8) fun h => Tropic.Op.sub q5 q2
                          (Ej 14)))) }
                        have q16 := Tropic.spot_intro q5 q15 11 (Tropic.Op.sub q5 q10 q8) 15 rfl rfl
                        have q17 := Tropic.Lin.radd _ _ _ _ q16 _ _ (Tropic.spot_intro q5 q15 3 q8 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 2 q10 15 rfl rfl) (Tropic.Op.subRow q5 q10 q8)
                        have q18 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q5 q15 12 _ 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 3 q8 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 10 2 15 rfl rfl) (Tropic.Op.subRow q5 2 q8)
                        have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q17) _ q18
                        have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale q5 _ _ _ (@Tropic.spot_intro q5 _ 10 _ 15 rfl rfl) q6 _ (@Tropic.spot_intro q5 _ 5 q6 15 rfl rfl) 1 2 (@Tropic.Op.castRow q5 2)) _ q19
                        have q23 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q10 q8) rfl)
                        have q24 := Tropic.spot_intro q5 q15 12 (Tropic.Op.sub q5 2 q8) 15 rfl rfl
                        have q25 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 2 q8)) (Tropic.Op.leSub q5 2 q8) (Scale.two_le (EjS 17))
                        have q26 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q16 q23) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q24 q25)
                        have q28 := fun (q11 : ¬Tropic.Promo q5 true q6 q10) => have q21 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q15 2 q10 15 rfl rfl) q11 :); have q22 := (Tropic.Lin.plus _ _ _ _ _
                          (Tropic.Lin.ofZero _ _ true q6 _ q20) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) q21 :);
                          (Tropic.Lin.finish q5 q15 true q6 true (Tropic.Pack.spot (Nat.pow 15 5)) (@Tropic.spot_intro q5 _ 5 q6 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                             (Tropic.Pack.spot (Nat.pow 15 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 5)) 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                             (Nat.pow 15 11)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.Pack.spot
                             (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 15 12))))) (Tropic.Lin.plus _ _ _ _ _ q22 _ q26) 1 (@Tropic.checked q5 q15 _ 15 rfl rfl) (Tropic.Step.pos_one q5) :)
                        have q29 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q28)
                        let q30 := Tropic.Step.two q5
                        have q31 := Tropic.spot_intro q5 q15 1 (Tropic.Step.cost q5 q10) 15 rfl rfl
                        have q32 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Ej 14) q10)
                        have q33 := Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q5 q15 2 q10 15 rfl rfl) _ _ q31 (Tropic.Step.cost_lb q5 q10) (Tropic.Step.cmp_link _ q30 _ _ q29 q9) q32
                        have q34 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 1 _ 15 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ (@Tropic.Mag.rootMark q5 _))) _ q33
                        have q36 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q15 5 q6 15 rfl rfl)
                        have q37 := Tropic.Mag.ofUnit _ _ (Ej 14) _ (Tropic.Mag.negUnit _ _ _ q36)
                        have q40 := fun (q38 : Tropic.Good q5 false false q12) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q38)
                        have q45 := fun (q35 : Tropic.Cmp q5 q30 q12 q6) => have q41 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 0 q12 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 5 q6 15 rfl rfl) q35 q40 (Tropic.Mag.twoMark q5
                          (Ej 14)) :); have q42 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q15 0 q12 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q37 _ q41) (@Tropic.checked q5 q15 _ 15 rfl rfl) :);
                          have q43 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 6 (Ej 17) 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 5 q6 15 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q7) q42 :);
                          have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 5 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 6 (Ej 17) 15 rfl rfl) q7 q9 _ q43 (@Tropic.checked q5 q15 _ 15 rfl rfl) :);
                          (Tropic.Mag.finish _ _ q44 :)
                        have q46 := Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q5 q15 0 q12 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 3 q8 15 rfl rfl) (Tropic.Step.cost_ub _ _ q45) q40 q32
                        have q48 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q15 _ (@Tropic.Lin.radd q5 q15 q14 _ (Tropic.spot_intro q5 q15 4 q14 15 rfl rfl) q10 _ (Tropic.spot_intro q5 q15 2 q10 15 rfl rfl) _ _
                          (Tropic.spot_intro q5 q15 10 2 15 rfl rfl) (@Tropic.Op.subRow q5 _ q10))) _ (Tropic.Lin.rzNeg _ _ _ q17)
                        have q49 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q15 _ (@Tropic.Lin.rscale q5 q15 _ _ (Tropic.spot_intro q5 q15 10 2 15 rfl rfl) q6 _ (Tropic.spot_intro q5 q15 5 q6 15 rfl rfl) 1 2
                          (@Tropic.Op.castRow q5 2))) _ q48
                        have q51 := Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q5 q15 0 q12 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 3 q8 15 rfl rfl) (Tropic.Step.cost_ub _ _ q45) q40 (Tropic.Mag.twoMark q5 (Ej 14))
                        have q53 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzPlus q5 q15 _ (@Tropic.Lin.rscale q5 q15 _ _ (Tropic.spot_intro q5 q15 10 2 15 rfl rfl) q6 _ (Tropic.spot_intro q5 q15 5 q6 15 rfl rfl) 1 2
                          (@Tropic.Op.castRow q5 2)) _ q18)
                        have q57 := fun (q52 : ¬Tropic.Promo q5 true q6 q8) => have q54 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q15 3 q8 15 rfl rfl) q52 :); have q55 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                          (Tropic.Pack.spot (Nat.pow 15 3))) q54 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q24 q25) :);
                          (Tropic.Lin.finish q5 q15 true q6 true (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.spot_intro q5 q15 5 q6 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                             (Nat.pow 15 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 5)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.Pack.spot (Nat.pow 15 3)))
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12)))))
                             (Tropic.Lin.plus _ _ _ _ _ q53 _ q55) 1 (@Tropic.checked q5 q15 _ 15 rfl rfl) (Tropic.Step.pos_one q5) :)
                        have q58 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q57)
                        have q64 := fun (q50 : Tropic.Cmp q5 q30 q8 q6) => have q59 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 3 q8 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 5 q6 15 rfl rfl) q50
                          (Tropic.Step.cmp_link _ q30 _ _ q58 q9) (Tropic.Mag.twoMark q5 (Ej 14)) :); have q60 := (Tropic.Mag.plus _ _ _ _ q37 _ (Tropic.Mag.plus _ _ _ _ q51 _ q59) :); have q61 := (Tropic.Mag.forceMark _ _ _ _ _
                          (Tropic.spot_intro q5 q15 0 q12 15 rfl rfl) _ q60 (@Tropic.checked q5 q15 _ 15 rfl rfl) :); have q62 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 6 (Ej 17) 15 rfl rfl) _ _
                          (Tropic.spot_intro q5 q15 5 q6 15 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q7) q61 :); have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 5 q6 15 rfl rfl) _ _
                          (Tropic.spot_intro q5 q15 6 (Ej 17) 15 rfl rfl) q7 q9 _ q62 (@Tropic.checked q5 q15 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q63 :)
                        have q65 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q15 5 q6 15 rfl rfl) q64
                        have q66 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) q65 2
                        have q67 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q49) _ q66
                        have q70 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q57)
                        have q72 := fun (q47 : ¬Tropic.Cmp q5 q30 q8 q14) => have q68 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q5 q15 4 q14 15 rfl rfl) q47 :); have q69 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                          (Nat.pow 15 4)) q68 (Tropic.Pack.spot (Nat.pow 15 11)) (@Tropic.Lin.ofGood q5 q15 _ q8 _ _ _ q16 q23) :);
                          (Tropic.Lin.finish q5 q15 true q8 true (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.spot_intro q5 q15 3 q8 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                             (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 5)) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                             (Nat.pow 15 11)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) 2)) (Tropic.Pack.plus
                             (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 11)))) (Tropic.Lin.plus _ _ _ _ _ q67 _ q69) 0 (@Tropic.checked q5 q15 _ 15 rfl rfl) q70 :)
                        have q73 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 3 q8 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 4 q14 15 rfl rfl) (Classical.byContradiction q72) (Tropic.Step.cmp_link _ q30 _ _ q58 q9) q32
                        have q75 := Tropic.Lin.ofZero _ _ true q14 _ (@Tropic.Lin.rzPlus q5 q15 _ (@Tropic.Lin.rscale q5 q15 _ _ (Tropic.spot_intro q5 q15 10 2 15 rfl rfl) q6 _ (Tropic.spot_intro q5 q15 5 q6 15 rfl rfl) 1 2
                          (@Tropic.Op.castRow q5 2)) _ (@Tropic.Lin.radd q5 q15 q14 _ (Tropic.spot_intro q5 q15 4 q14 15 rfl rfl) q10 _ (Tropic.spot_intro q5 q15 2 q10 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 10 2 15 rfl rfl)
                          (@Tropic.Op.subRow q5 _ q10)))
                        have q78 := fun (q76 : ¬Tropic.Good q5 true false q6) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q76)
                        have q79 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q5 q15 5 q6 15 rfl rfl) (Classical.byContradiction q78)
                        have q80 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 5)) q79 2
                        have q86 := fun (q83 : Tropic.Good q5 true false q14) => have q84 := (Tropic.Step.sign_zero _ _ q83 (@Iff.mp _ _ (@Tropic.Op.leSub q5 _ q10) (@Scale.two_le _)) :);
                          (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q72) (Tropic.Step.cmp_link _ q30 _ _ q58 q9) q84 :)
                        have q88 := fun (q74 : ¬Tropic.Cmp q5 q30 q14 q10) => have q81 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q15 2 q10 15 rfl rfl) q74 :); have q82 := (Tropic.Lin.plus _ _ _ _ _ q80
                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) q81 :); (Tropic.Lin.finish q5 q15 true q14 false (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.spot_intro q5 q15 4 q14 15 rfl rfl) (Tropic.Pack.plus
                                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                          (Nat.pow 15 5)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap
                                                                                          (Tropic.Pack.spot (Nat.pow 15 10))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 5)) 2) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                          (Nat.pow 15 2))))) (Tropic.Lin.plus _ _ _ _ _ q75 _ q82) 0 (@Tropic.checked q5 q15 _ 15 rfl rfl) q86 :)
                        have q89 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q72) (Tropic.Step.cmp_link _ q30 _ _ q58 q9)
                        have q90 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 4 q14 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 2 q10 15 rfl rfl) (Classical.byContradiction q88) q89 q32
                        have q91 := Tropic.Mag.plus _ _ _ _ q46 _ (Tropic.Mag.plus _ _ _ _ q73 _ q90)
                        have q92 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 _ 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q34 _ q91) (@Tropic.checked q5 q15 _ 15 rfl rfl)
                        have q93 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 6 (Ej 17) 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 5 q6 15 rfl rfl) (And.right (EjS_cmp 17)) (Tropic.Step.cmp_z _ _ _ _ q7) q92
                        have q94 := Tropic.checked q5 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5))
                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) 15 rfl rfl
                        have q95 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 5 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 6 (Ej 17) 15 rfl rfl) q7 q9 _ q93 q94
                        have q96 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q15 _ _ q36) _ (@Tropic.Mag.marked q5 q15 _ _ _ (@Tropic.spot_intro q5 q15 8 _ 15 rfl rfl) (@Tropic.Mag.leftMark q5 _ _ q10 (@Tropic.Mag.rootMark q5 _)))
                        have q97 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 14 rfl)
                        have q98 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 0) (Ej 14) q6) (@Iff.refl _) q97
                        have q99 := Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q5 q15 9 (Ej 14) 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q15 8 _ 15 rfl rfl) (Tropic.Step.cost_lb q5 (Ej 14)) (Tropic.Step.cmp_z _ _ _ _ q98) q32
                        have q102 := Tropic.spot_intro q5 q15 13 (Tropic.Op.sub q5 q2 (Ej 14)) 15 rfl rfl
                        have q103 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 _) (@EjN_cast _))
                        have q116 := fun (q1 : ¬Scale.Mod (View.level View.mid) q2) => have q108 := (fun (q106 : Tropic.Good q5 true true q2) => have q107 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (EjN 14)) q106 :);
                          (Tropic.Step.cmp_z q5 q10 q2 q6 q1 q107 :) :); have q110 := (fun (q100 : ¬Tropic.Promo q5 true q2 (Ej 14)) => have q101 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q15 9 (Ej 14) 15 rfl rfl) q100 :);
                          have q104 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))) q101 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q102 q103) :);
                          have q105 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q15 _ q2 _ (@Tropic.Lin.radd q5 q15 _ _ (@Tropic.spot_intro q5 q15 13 _ 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 9 (Ej 14) 15 rfl rfl) q2 _
                          (Tropic.spot_intro q5 q15 7 q2 15 rfl rfl) (@Tropic.Op.subRow q5 q2 _))) _ q104 :); (Tropic.Lin.finish q5 q15 true q2 true (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.spot_intro q5 q15 7 q2 15 rfl rfl)
                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.spot (Nat.pow 15 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))) (Tropic.Pack.plus (Tropic.Pack.swap
                          (Tropic.Pack.spot (Nat.pow 15 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))))) q105 0 (@Tropic.checked q5 q15 _ 15 rfl rfl) q108 :) :); have q111 := (Tropic.Step.promo_cmp _ _ _ _
                          (Classical.byContradiction q110) :); have q112 := (Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q5 q15 7 q2 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 9 (Ej 14) 15 rfl rfl) q111
                          (Tropic.Step.cmp_z q5 q10 q2 q6 q1) q32 :); have q113 := (Tropic.Mag.plus _ _ _ _ q96 _ (Tropic.Mag.plus _ _ _ _ q99 _ q112) :); have q114 := (Tropic.Mag.forceOut _ _ _ _ _ _
                          (Tropic.spot_intro q5 q15 5 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 7 q2 15 rfl rfl) q1 q9 _ q113 (@Tropic.checked q5 q15 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q95 q114) :)
                        exact Classical.byContradiction q116))

/-- Grid action estimate. -/
structure ScopeLaw {t : Sheets true} (g : GridMotor t.toChassis) : Prop where
  image_strut {M x y u} :
    t.Scoped u (t.gloss M) → t.Width x → t.Width y → x + u/t.n ≤ₐ[t.sharp.v] y →
    (t.v x).image (g.strut M) ≤ t.v y

abbrev ScopeLaw.action {t : Sheets true} {g : GridMotor t.toChassis} (a : ScopeLaw (t := t) g) :
    GridAction t where
  toGridMotor := g
  den_img _ := by
    change (⊥ : t.C.Zone t.w).image _ ≤ ⊥
    simp
  image_strut := a.image_strut

/-- Raw result, core data for Plates and grid action in both views,
both racks. -/
structure Showpiece (z : Playhouse) where
  liner v r : Liner true (z.chassis v r)
  printing v r : Printing ⟨z.chassis v r, liner v r⟩
  scope v r : ScopeLaw (t := ⟨z.chassis v r, liner v r⟩) (z.gridMotor v r)
  pages' v r : Pages ⟨⟨z.chassis v r, liner v r⟩, printing v r⟩
  plus' v r : PlusPage ⟨⟨z.chassis v r, liner v r⟩, printing v r⟩

namespace Showpiece

variable {z : Playhouse} (b : Showpiece z) (v : View) (r : Rack)

abbrev plates : Plates true :=
  ⟨⟨z.chassis v r, b.liner v r⟩, b.printing v r⟩

-- Prevent discrimination tree from indexing settings projections.
instance pages : Pages ⟨no_index ((b.plates v r).toSheets), b.printing v r⟩ := b.pages' v r

instance plus : PlusPage ⟨no_index ((b.plates v r).toSheets), b.printing v r⟩ := b.plus' v r

abbrev grid : GridAction (b.plates v r).toSheets :=
  (b.scope v r).action

structure Ready : Prop where
  canopy v r : Canopy (b.grid v r) StageSize.rolls
  sale v r : (b.plates v r).Sale
  watered : Watered (b.plates .mid .big)

example : Legal (b.plates v r).v := by exact fun I => Sheets.legal_v (plates b v r).toSheets I
example : Legal (b.plates .mid .big).v := by exact fun I => Sheets.legal_v (plates b View.mid Rack.big).toSheets I
example : Pages (b.plates v r) := inferInstance
example : Pages (b.plates .high .solo) := inferInstance
example : Legal (@Plates.bill _ (b.plates .high .big) Quota inferInstance) := by exact fun I => Plot.app (α := fun i => Scale.Small (plates b View.high Rack.big).G Quota) (β := fun i x => (s : Slot) → NSA.Obj.El (fixed ℝ) → NSA.Obj.El
                                                                                   (fixed ℝ) → (NSA.Obj.El Quota → NSA.Obj.El (Params.branch (plates b View.high Rack.big).toParams)) → Obj.Sub (Sheets.X
                                                                                   (plates b View.high Rack.big).toSheets s) → Scale.R (plates b View.high Rack.big).G) (Plot.app (α := fun i => Obj) (β := fun i x => [Scale.Small
                                                                                   (plates b View.high Rack.big).G x] → (s : Slot) → NSA.Obj.El (fixed ℝ) → NSA.Obj.El (fixed ℝ) → (NSA.Obj.El x → NSA.Obj.El (Params.branch
                                                                                   (plates b View.high Rack.big).toParams)) → Obj.Sub (Sheets.X (plates b View.high Rack.big).toSheets s) → Scale.R (plates b View.high Rack.big).G)
                                                                                   (Plates.legal_bill (plates b View.high Rack.big) I) (legal_auto Quota I)) (x := fun i => inferInstance) (plot_proof (p := fun i => Scale.Small
  (plates b View.high Rack.big).G Quota) fun i => inferInstance)

end Showpiece
end OAI.NumberTheory.EllipticRank.Casting
