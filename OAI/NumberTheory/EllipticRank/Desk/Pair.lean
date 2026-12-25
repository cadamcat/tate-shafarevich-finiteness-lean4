-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Desk.Connection
public import OAI.NumberTheory.EllipticRank.Dense.Sleeve

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Desk
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq HX Casting Square
set_option synthInstance.maxSize 4096

attribute [local implicit_reducible] Knobs.prod Knobs.pi

namespace Roost
open FQ
variable (z : Roost) {x y : ℝˢ} {s : Slot}

/-- Index set for tube outputs (and digit packing in guards). -/
@[implicit_reducible] def K := z.M.Ports
instance midK : View.mid.level.Small z.K :=
  Scale.small_hFin (by (set_option backward.isDefEq.respectTransparency false in
                        have q2 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 14) 17 rfl)
                        have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                        let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                        let q5 := Tropic.Step.one q4
                        have q6 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 14) (Ej 17) q5) (@Iff.refl _) q2
                        let q7 := Scale.v (EjS 17)
                        have q8 := Tropic.Step.cmp_link q4 q7 (Ej 17) q5 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q6)
                        let q9 := Scale.v (View.level View.mid)
                        let q11 := Scale.v (EjS 14)
                        let q12 := Tropic.Step.cost q4 q11
                        let q13 := Tropic.Step.cost q4 q7
                        have q14 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                        let q15 := Tropic.Op.sub q4 2 q9
                        let q16 := Tropic.Op.sub q4 2 q11
                        let q17 := Tropic.Op.sub q4 2 q7
                        let q18 : (Tropic.Basis q4) := { base := 15, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q12) (Tropic.fork q4 1 (fun h => q5) fun h => q11)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h =>
                                                           q13) fun h => Tropic.Step.cost q4 q9) (Tropic.fork q4 5 (fun h => q9) fun h => q7))) (Tropic.fork q4 9 (Tropic.fork q4 7 (fun h => q15) (Tropic.fork q4 8 (fun h => Ej 17) fun h =>
                          hnatCast (Params.ports (M z).toParams))) (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h => 2) fun h => q16) (Tropic.fork q4 12 (fun h => Tropic.Op.sub q4 q9 q7) fun h => q17))) }
                        have q19 := Tropic.spot_intro q4 q18 12 (Tropic.Op.sub q4 q9 q7) 15 rfl rfl
                        have q20 := Tropic.Lin.radd _ _ _ _ q19 _ _ (Tropic.spot_intro q4 q18 6 q7 15 rfl rfl) _ _ (Tropic.spot_intro q4 q18 5 q9 15 rfl rfl) (Tropic.Op.subRow q4 q9 q7)
                        have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q18 13 q17 15 rfl rfl) _ _ (Tropic.spot_intro q4 q18 6 q7 15 rfl rfl) _ _ (Tropic.spot_intro q4 q18 10 2 15 rfl rfl) (Tropic.Op.subRow q4 2 q7)
                        have q22 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q20) _ q21
                        have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale q4 _ _ _ (@Tropic.spot_intro q4 _ 10 _ 15 rfl rfl) q5 _ (@Tropic.spot_intro q4 _ 1 q5 15 rfl rfl) 1 2 (@Tropic.Op.castRow q4 2)) _ q22
                        have q26 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q9 q7) rfl)
                        have q27 := @Iff.mp _ (Tropic.Good q4 true true q17) (Tropic.Op.leSub q4 2 q7) (Scale.two_le (EjS 17))
                        have q28 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (Tropic.spot_intro q4 q18 13 q17 15 rfl rfl) q27
                        have q29 := Tropic.Lin.plus q4 q18 true q5 (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q19 q26) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))) q28
                        have q31 := fun (q10 : ¬Tropic.Promo q4 true q5 q9) => have q24 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q18 5 q9 15 rfl rfl) q10 :); have q25 := (Tropic.Lin.plus _ _ _ _ _
                          (Tropic.Lin.ofZero _ _ true q5 _ q23) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) q24 :);
                          (Tropic.Lin.finish q4 q18 true q5 true (Tropic.Pack.spot (Nat.pow 15 1)) (@Tropic.spot_intro q4 _ 1 q5 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                             (Tropic.Pack.spot (Nat.pow 15 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                             (Nat.pow 15 12)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.spot
                             (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 15 13))))) (Tropic.Lin.plus _ _ _ _ _ q25 _ q29) 1 (@Tropic.checked q4 q18 _ 15 rfl rfl) (Tropic.Step.pos_one q4) :)
                        have q32 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q31)
                        let q33 := Tropic.Step.two q4
                        have q34 := Tropic.spot_intro q4 q18 4 (Tropic.Step.cost q4 q9) 15 rfl rfl
                        have q35 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Ej 14) q9)
                        have q36 := Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q4 q18 5 q9 15 rfl rfl) _ _ q34 (Tropic.Step.cost_lb q4 q9) (Tropic.Step.cmp_link _ q33 _ _ q32 q8) q35
                        have q37 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 4 _ 15 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ _ (@Tropic.Mag.rootMark q4 _))) _ q36
                        have q39 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q18 1 q5 15 rfl rfl)
                        have q40 := Tropic.Mag.ofUnit _ _ (Ej 14) _ (Tropic.Mag.negUnit _ _ _ q39)
                        have q43 := fun (q41 : Tropic.Good q4 false false q13) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q41)
                        have q48 := fun (q38 : Tropic.Cmp q4 q33 q13 q5) => have q44 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q18 3 q13 15 rfl rfl) _ _ (Tropic.spot_intro q4 q18 1 q5 15 rfl rfl) q38 q43 (Tropic.Mag.twoMark q4
                          (Ej 14)) :); have q45 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q18 3 q13 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q40 _ q44) (@Tropic.checked q4 q18 _ 15 rfl rfl) :);
                          have q46 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q18 8 (Ej 17) 15 rfl rfl) _ _ (Tropic.spot_intro q4 q18 1 q5 15 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q6) q45 :);
                          have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q18 1 q5 15 rfl rfl) _ _ (Tropic.spot_intro q4 q18 8 (Ej 17) 15 rfl rfl) q6 q8 _ q46 (@Tropic.checked q4 q18 _ 15 rfl rfl) :);
                          (Tropic.Mag.finish _ _ q47 :)
                        have q49 := Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q4 q18 3 q13 15 rfl rfl) _ _ (Tropic.spot_intro q4 q18 6 q7 15 rfl rfl) (Tropic.Step.cost_ub _ _ q48) q43 q35
                        have q51 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q18 _ (@Tropic.Lin.radd q4 q18 q15 _ (Tropic.spot_intro q4 q18 7 q15 15 rfl rfl) q9 _ (Tropic.spot_intro q4 q18 5 q9 15 rfl rfl) _ _
                          (Tropic.spot_intro q4 q18 10 2 15 rfl rfl) (@Tropic.Op.subRow q4 _ q9))) _ (Tropic.Lin.rzNeg _ _ _ q20)
                        have q52 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q18 _ (@Tropic.Lin.rscale q4 q18 _ _ (Tropic.spot_intro q4 q18 10 2 15 rfl rfl) q5 _ (Tropic.spot_intro q4 q18 1 q5 15 rfl rfl) 1 2
                          (@Tropic.Op.castRow q4 2))) _ q51
                        have q54 := Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q4 q18 3 q13 15 rfl rfl) _ _ (Tropic.spot_intro q4 q18 6 q7 15 rfl rfl) (Tropic.Step.cost_ub _ _ q48) q43 (Tropic.Mag.twoMark q4 (Ej 14))
                        have q56 := Tropic.Lin.ofZero _ _ true q5 _ (@Tropic.Lin.rzPlus q4 q18 _ (@Tropic.Lin.rscale q4 q18 _ _ (Tropic.spot_intro q4 q18 10 2 15 rfl rfl) q5 _ (Tropic.spot_intro q4 q18 1 q5 15 rfl rfl) 1 2
                          (@Tropic.Op.castRow q4 2)) _ q21)
                        have q60 := fun (q55 : ¬Tropic.Promo q4 true q5 q7) => have q57 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q18 6 q7 15 rfl rfl) q55 :); have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                          (Tropic.Pack.spot (Nat.pow 15 6))) q57 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))) q28 :);
                          (Tropic.Lin.finish q4 q18 true q5 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q4 q18 1 q5 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                             (Nat.pow 15 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.spot (Nat.pow 15 6)))
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13)))))
                             (Tropic.Lin.plus _ _ _ _ _ q56 _ q58) 1 (@Tropic.checked q4 q18 _ 15 rfl rfl) (Tropic.Step.pos_one q4) :)
                        have q61 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q60)
                        have q67 := fun (q53 : Tropic.Cmp q4 q33 q7 q5) => have q62 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q18 6 q7 15 rfl rfl) _ _ (Tropic.spot_intro q4 q18 1 q5 15 rfl rfl) q53
                          (Tropic.Step.cmp_link _ q33 _ _ q61 q8) (Tropic.Mag.twoMark q4 (Ej 14)) :); have q63 := (Tropic.Mag.plus _ _ _ _ q40 _ (Tropic.Mag.plus _ _ _ _ q54 _ q62) :); have q64 := (Tropic.Mag.forceMark _ _ _ _ _
                          (Tropic.spot_intro q4 q18 3 q13 15 rfl rfl) _ q63 (@Tropic.checked q4 q18 _ 15 rfl rfl) :); have q65 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q18 8 (Ej 17) 15 rfl rfl) _ _
                          (Tropic.spot_intro q4 q18 1 q5 15 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q6) q64 :); have q66 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q18 1 q5 15 rfl rfl) _ _
                          (Tropic.spot_intro q4 q18 8 (Ej 17) 15 rfl rfl) q6 q8 _ q65 (@Tropic.checked q4 q18 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q66 :)
                        have q68 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q18 1 q5 15 rfl rfl) q67
                        have q69 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) q68 2
                        have q70 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q52) _ q69
                        have q73 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q60)
                        have q75 := fun (q50 : ¬Tropic.Cmp q4 q33 q7 q15) => have q71 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q4 q18 7 q15 15 rfl rfl) q50 :); have q72 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                          (Nat.pow 15 7)) q71 (Tropic.Pack.spot (Nat.pow 15 12)) (@Tropic.Lin.ofGood q4 q18 _ q7 _ _ _ q19 q26) :);
                          (Tropic.Lin.finish q4 q18 true q7 true (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.spot_intro q4 q18 6 q7 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                             (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                             (Nat.pow 15 12)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) 2)) (Tropic.Pack.plus
                             (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 12)))) (Tropic.Lin.plus _ _ _ _ _ q70 _ q72) 0 (@Tropic.checked q4 q18 _ 15 rfl rfl) q73 :)
                        have q76 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q18 6 q7 15 rfl rfl) _ _ (Tropic.spot_intro q4 q18 7 q15 15 rfl rfl) (Classical.byContradiction q75) (Tropic.Step.cmp_link _ q33 _ _ q61 q8) q35
                        have q78 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzPlus q4 q18 _ (@Tropic.Lin.rscale q4 q18 _ _ (Tropic.spot_intro q4 q18 10 2 15 rfl rfl) q5 _ (Tropic.spot_intro q4 q18 1 q5 15 rfl rfl) 1 2
                          (@Tropic.Op.castRow q4 2)) _ (@Tropic.Lin.radd q4 q18 q15 _ (Tropic.spot_intro q4 q18 7 q15 15 rfl rfl) q9 _ (Tropic.spot_intro q4 q18 5 q9 15 rfl rfl) _ _ (Tropic.spot_intro q4 q18 10 2 15 rfl rfl)
                          (@Tropic.Op.subRow q4 _ q9)))
                        have q81 := fun (q79 : ¬Tropic.Good q4 true false q5) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q79)
                        have q82 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q4 q18 1 q5 15 rfl rfl) (Classical.byContradiction q81)
                        have q83 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 1)) q82 2
                        have q89 := fun (q86 : Tropic.Good q4 true false q15) => have q87 := (Tropic.Step.sign_zero _ _ q86 (@Iff.mp _ _ (@Tropic.Op.leSub q4 _ q9) (@Scale.two_le _)) :);
                          (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q75) (Tropic.Step.cmp_link _ q33 _ _ q61 q8) q87 :)
                        have q91 := fun (q77 : ¬Tropic.Cmp q4 q33 q15 q9) => have q84 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q18 5 q9 15 rfl rfl) q77 :); have q85 := (Tropic.Lin.plus _ _ _ _ _ q83 (Tropic.Pack.swap
                          (Tropic.Pack.spot (Nat.pow 15 5))) q84 :); (Tropic.Lin.finish q4 q18 true q15 false (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.spot_intro q4 q18 7 q15 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus
                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))))) (Tropic.Pack.plus
                                                                        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Lin.plus _ _ _ _ _ q78 _ q85) 0
                                                                        (@Tropic.checked q4 q18 _ 15 rfl rfl) q89 :)
                        have q92 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q75) (Tropic.Step.cmp_link _ q33 _ _ q61 q8)
                        have q93 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q18 7 q15 15 rfl rfl) _ _ (Tropic.spot_intro q4 q18 5 q9 15 rfl rfl) (Classical.byContradiction q91) q92 q35
                        have q94 := Tropic.Mag.plus _ _ _ _ q49 _ (Tropic.Mag.plus _ _ _ _ q76 _ q93)
                        have q95 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 3 _ 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q37 _ q94) (@Tropic.checked q4 q18 _ 15 rfl rfl)
                        have q96 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q18 8 (Ej 17) 15 rfl rfl) _ _ (Tropic.spot_intro q4 q18 1 q5 15 rfl rfl) (And.right (EjS_cmp 17)) (Tropic.Step.cmp_z _ _ _ _ q6) q95
                        have q97 := Tropic.checked q4 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1))
                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))))) 15 rfl rfl
                        have q98 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q18 1 q5 15 rfl rfl) _ _ (Tropic.spot_intro q4 q18 8 (Ej 17) 15 rfl rfl) q6 q8 _ q96 q97
                        have q100 := Tropic.Mag.ofUnit _ _ q9 _ (Tropic.Mag.negUnit _ _ _ q39)
                        have q103 := fun (q101 : Tropic.Good q4 false false q12) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q101)
                        have q111 := Tropic.Lin.ofZero _ _ true q5 _ (@Tropic.Lin.rzPlus q4 q18 _ (@Tropic.Lin.rscale q4 q18 _ _ (Tropic.spot_intro q4 q18 10 2 15 rfl rfl) q5 _ (Tropic.spot_intro q4 q18 1 q5 15 rfl rfl) 1 2
                          (@Tropic.Op.castRow q4 2)) _ (@Tropic.Lin.radd q4 q18 q16 _ (@Tropic.spot_intro q4 q18 11 q16 15 rfl rfl) q11 _ (Tropic.spot_intro q4 q18 2 q11 15 rfl rfl) _ _ (Tropic.spot_intro q4 q18 10 2 15 rfl rfl)
                          (@Tropic.Op.subRow q4 _ q11)))
                        have q113 := @Iff.mp _ (Tropic.Good q4 true true q16) (Tropic.Op.leSub q4 2 q11) (Scale.two_le (EjS 14))
                        have q114 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (Tropic.spot_intro q4 q18 11 q16 15 rfl rfl) q113
                        have q117 := fun (q110 : ¬Tropic.Promo q4 true q5 q11) => have q112 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q18 2 q11 15 rfl rfl) q110 :); have q115 := (Tropic.Lin.plus q4 q18 true q5
                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) q112 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11))) q114 :);
                          (Tropic.Lin.finish q4 q18 true q5 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q4 q18 1 q5 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                             (Nat.pow 15 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.Pack.spot (Nat.pow 15 2)))
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11)))))
                             (Tropic.Lin.plus _ _ _ _ _ q111 _ q115) 1 (@Tropic.checked q4 q18 _ 15 rfl rfl) (Tropic.Step.pos_one q4) :)
                        have q118 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q117)
                        have q119 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q18 2 q11 15 rfl rfl) _ _ (Tropic.spot_intro q4 q18 1 q5 15 rfl rfl) (@And.left _ _ (@EjS_cmp _)) (Tropic.Step.cmp_link _ q33 _ _ q118 q8)
                          (@Tropic.Mag.leftMark q4 _ _ q9 (@Tropic.Mag.rootMark q4 _))
                        have q125 := fun (q1 : ¬Scale.Mod (View.level View.mid) (hnatCast (Params.ports (M z).toParams))) => have q108 := (fun (q99 : Tropic.Cmp q4 q33 q12 q5) => have q104 := (Tropic.Mag.weak _ _ _ _ _ _
                          (Tropic.spot_intro q4 q18 0 q12 15 rfl rfl) _ _ (Tropic.spot_intro q4 q18 1 q5 15 rfl rfl) q99 q103 (Tropic.Mag.twoMark q4 q9) :); have q105 := (Tropic.Mag.forceMark _ _ _ _ _
                          (Tropic.spot_intro q4 q18 0 q12 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q100 _ q104) (@Tropic.checked q4 q18 _ 15 rfl rfl) :); have q106 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 q18 9 _ 15 rfl rfl) _ _
                          (Tropic.spot_intro q4 q18 1 q5 15 rfl rfl) (ports_mod z) (@Tropic.Step.cmp_z q4 q9 _ q5 q1) q105 :); have q107 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q18 1 q5 15 rfl rfl) _ _
                          (@Tropic.spot_intro q4 q18 9 _ 15 rfl rfl) q1 q8 _ q106 (@Tropic.checked q4 q18 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q107 :) :); have q109 := (Tropic.Mag.weak _ _ _ q33 _ _
                          (Tropic.spot_intro q4 q18 0 q12 15 rfl rfl) _ _ (Tropic.spot_intro q4 q18 2 q11 15 rfl rfl) (Tropic.Step.cost_ub _ _ q108) q103 q35 :); have q120 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q18 _ _
                          (Tropic.Mag.negUnit _ _ _ q39)) _ (Tropic.Mag.plus _ _ _ _ q109 _ q119) :); have q121 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q18 0 q12 15 rfl rfl) _ q120 (@Tropic.checked q4 q18 _ 15 rfl rfl) :);
                          have q122 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 q18 9 _ 15 rfl rfl) _ _ (Tropic.spot_intro q4 q18 1 q5 15 rfl rfl) (ports_mod z) (@Tropic.Step.cmp_z q4 q9 _ q5 q1) q121 :);
                          have q123 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q18 1 q5 15 rfl rfl) _ _ (@Tropic.spot_intro q4 q18 9 _ 15 rfl rfl) q1 q8 _ q122 (@Tropic.checked q4 q18 _ 15 rfl rfl) :);
                          (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q98 q123) :)
                        exact Classical.byContradiction q125))
instance highK : View.high.level.Small z.K := midK z |>.mono (by (set_option backward.isDefEq.respectTransparency false in
                                                                  have q2 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 17 rfl)
                                                                  have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                  let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                  let q5 := Ej 17
                                                                  let q6 := Tropic.Step.one q4
                                                                  have q7 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 0) q5 q6) (@Iff.refl _) q2
                                                                  have q8 := Tropic.Step.cmp_link q4 (Scale.v (EjS 17)) q5 q6 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q7)
                                                                  have q9 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 17) 50 rfl)
                                                                  have q10 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Ej 50) q6) (@Iff.refl _) q9
                                                                  let q11 := Scale.v (View.level View.high)
                                                                  let q13 := Scale.v (EjS 50)
                                                                  let q14 := Tropic.Step.cost q4 q13
                                                                  have q15 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                  let q16 := Tropic.Op.sub q4 2 q11
                                                                  let q17 := Scale.v (View.level View.mid)
                                                                  let q18 : (Tropic.Basis q4) := { base := 15, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q14) (Tropic.fork q4 1 (fun h => Tropic.Step.cost q4 q11)
                                                                                                     fun h => q11)) (Tropic.fork q4 3 (fun h => q13) (Tropic.fork q4 4 (fun h => q16) fun h => q6))) (Tropic.fork q4 8 (Tropic.fork q4 6
                                                                    (fun h => Ej 50) (Tropic.fork q4 7 (fun h => q17) fun h => Scale.v (EjS 17))) (Tropic.fork q4 9 (fun h => 2) (Tropic.fork q4 10 (fun h => Tropic.Op.sub q4 q11 q13) fun h =>
                                                                    Tropic.Op.sub q4 q17 (Scale.v (EjS 17))))) }
                                                                  have q19 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q4 q18 9 2 15 rfl rfl) _ _ (Tropic.spot_intro q4 q18 5 q6 15 rfl rfl) _ _ (Tropic.Op.castRow q4 2)
                                                                  have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q18 4 q16 15 rfl rfl) _ _ (Tropic.spot_intro q4 q18 2 q11 15 rfl rfl) _ _ (Tropic.spot_intro q4 q18 9 2 15 rfl rfl)
                                                                    (Tropic.Op.subRow q4 2 q11)
                                                                  have q21 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q19 _ q20)
                                                                  have q23 := @Iff.mp _ (Tropic.Good q4 true true q16) (Tropic.Op.leSub q4 2 q11) (Scale.two_le (View.level View.high))
                                                                  have q24 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q4 q18 4 q16 15 rfl rfl) q23
                                                                  have q27 := fun (q12 : ¬Tropic.Promo q4 true q6 q11) => have q22 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q18 2 q11 15 rfl rfl) q12 :);
                                                                    have q25 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) q22 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) q24 :);
                                                                    (Tropic.Lin.finish q4 q18 true q6 true (Tropic.Pack.spot (Nat.pow 15 5)) (@Tropic.spot_intro q4 _ 5 q6 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 5)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                       (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q25) 1 (@Tropic.checked q4 q18 _ 15 rfl rfl)
                                                                       (Tropic.Step.pos_one q4) :)
                                                                  have q28 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q27)
                                                                  let q29 := Tropic.Step.two q4
                                                                  have q30 := Tropic.spot_intro q4 q18 1 (Tropic.Step.cost q4 q11) 15 rfl rfl
                                                                  have q31 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 q5 q11)
                                                                  have q32 := Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q4 q18 2 q11 15 rfl rfl) _ _ q30 (Tropic.Step.cost_lb q4 q11) (Tropic.Step.cmp_link _ q29 _ _ q28 q8) q31
                                                                  have q33 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 1 _ 15 rfl rfl) (@Tropic.Mag.rightMark q4 _ q5 _
                                                                    (@Tropic.Mag.rootMark q4 _))) _ q32
                                                                  have q35 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q18 5 q6 15 rfl rfl)
                                                                  have q36 := Tropic.Mag.ofUnit _ _ q5 _ (Tropic.Mag.negUnit _ _ _ q35)
                                                                  have q39 := fun (q37 : Tropic.Good q4 false false q14) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q37)
                                                                  have q44 := fun (q34 : Tropic.Cmp q4 q29 q14 q6) => have q40 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q18 0 q14 15 rfl rfl) _ _
                                                                    (Tropic.spot_intro q4 q18 5 q6 15 rfl rfl) q34 q39 (Tropic.Mag.twoMark q4 q5) :); have q41 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q18 0 q14 15 rfl rfl) _
                                                                    (Tropic.Mag.plus _ _ _ _ q36 _ q40) (@Tropic.checked q4 q18 _ 15 rfl rfl) :); have q42 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q18 6 (Ej 50) 15 rfl rfl) _ _
                                                                    (Tropic.spot_intro q4 q18 5 q6 15 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10) q41 :); have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                    (Tropic.spot_intro q4 q18 5 q6 15 rfl rfl) _ _ (Tropic.spot_intro q4 q18 6 (Ej 50) 15 rfl rfl) q10 q8 _ q42 (@Tropic.checked q4 q18 _ 15 rfl rfl) :);
                                                                    (Tropic.Mag.finish _ _ q43 :)
                                                                  have q45 := Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q4 q18 0 q14 15 rfl rfl) _ _ (Tropic.spot_intro q4 q18 3 q13 15 rfl rfl) (Tropic.Step.cost_ub _ _ q44) q39 q31
                                                                  have q47 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q18 _ q20) _ (@Tropic.Lin.rzNeg q4 q18 _ (@Tropic.Lin.radd q4 q18 _ _
                                                                    (@Tropic.spot_intro q4 q18 10 _ 15 rfl rfl) q13 _ (Tropic.spot_intro q4 q18 3 q13 15 rfl rfl) q11 _ (Tropic.spot_intro q4 q18 2 q11 15 rfl rfl)
                                                                    (@Tropic.Op.subRow q4 q11 q13)))
                                                                  have q48 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q18 _ q19) _ q47
                                                                  have q50 := Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q4 q18 0 q14 15 rfl rfl) _ _ (Tropic.spot_intro q4 q18 3 q13 15 rfl rfl) (Tropic.Step.cost_ub _ _ q44) q39
                                                                    (Tropic.Mag.twoMark q4 q5)
                                                                  have q52 := Tropic.Lin.rzPlus _ _ _ q19 _ (@Tropic.Lin.rzPlus q4 q18 _ q20 _ (@Tropic.Lin.radd q4 q18 _ _ (@Tropic.spot_intro q4 q18 10 _ 15 rfl rfl) q13 _
                                                                    (Tropic.spot_intro q4 q18 3 q13 15 rfl rfl) q11 _ (Tropic.spot_intro q4 q18 2 q11 15 rfl rfl) (@Tropic.Op.subRow q4 q11 q13)))
                                                                  have q53 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q52) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) q24
                                                                  have q55 := Tropic.spot_intro q4 q18 10 (Tropic.Op.sub q4 q11 q13) 15 rfl rfl
                                                                  have q56 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q11 q13) rfl)
                                                                  have q59 := fun (q51 : ¬Tropic.Promo q4 true q6 q13) => have q54 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q18 3 q13 15 rfl rfl) q51 :);
                                                                    have q57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) q54 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10)))
                                                                    (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q55 q56) :); (Tropic.Lin.finish q4 q18 true q6 true (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.spot_intro q4 q18 5 q6 15 rfl rfl)
                                                                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                                      (Nat.pow 15 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 5)) 2))) (Tropic.Pack.plus
                                                                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap
                                                                                                                      (Tropic.Pack.spot (Nat.pow 15 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 10))
                                                                                                                      (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))))) (Tropic.Pack.swap
                                                                                                                      (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))
                                                                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))))) (Tropic.Lin.plus _ _ _ _ _ q53 _ q57) 1
                                                                                                                      (@Tropic.checked q4 q18 _ 15 rfl rfl) (Tropic.Step.pos_one q4) :)
                                                                  have q60 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q59)
                                                                  have q66 := fun (q49 : Tropic.Cmp q4 q29 q13 q6) => have q61 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q18 3 q13 15 rfl rfl) _ _
                                                                    (Tropic.spot_intro q4 q18 5 q6 15 rfl rfl) q49 (Tropic.Step.cmp_link _ q29 _ _ q60 q8) (Tropic.Mag.twoMark q4 q5) :); have q62 := (Tropic.Mag.plus _ _ _ _ q36 _
                                                                    (Tropic.Mag.plus _ _ _ _ q50 _ q61) :); have q63 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q18 0 q14 15 rfl rfl) _ q62
                                                                    (@Tropic.checked q4 q18 _ 15 rfl rfl) :); have q64 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q18 6 (Ej 50) 15 rfl rfl) _ _
                                                                    (Tropic.spot_intro q4 q18 5 q6 15 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10) q63 :); have q65 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                    (Tropic.spot_intro q4 q18 5 q6 15 rfl rfl) _ _ (Tropic.spot_intro q4 q18 6 (Ej 50) 15 rfl rfl) q10 q8 _ q64 (@Tropic.checked q4 q18 _ 15 rfl rfl) :);
                                                                    (Tropic.Mag.finish _ _ q65 :)
                                                                  have q67 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q18 5 q6 15 rfl rfl) q66
                                                                  have q68 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) q67 2
                                                                  have q69 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q48) _ q68
                                                                  have q71 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q11 q13) rfl)
                                                                  have q73 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q59)
                                                                  have q75 := fun (q46 : ¬Tropic.Cmp q4 q29 q13 q16) => have q70 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q4 q18 4 q16 15 rfl rfl) q46 :);
                                                                    have q72 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 4)) q70 (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q55 q71) :);
                                                                    (Tropic.Lin.finish q4 q18 true q13 true (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.spot_intro q4 q18 3 q13 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 5)) 2))))
                                                                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 15 9))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.Pack.spot (Nat.pow 15 3)))
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                       (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 10)))) (Tropic.Lin.plus _ _ _ _ _ q69 _ q72) 0 (@Tropic.checked q4 q18 _ 15 rfl rfl) q73 :)
                                                                  have q76 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q18 3 q13 15 rfl rfl) _ _ (Tropic.spot_intro q4 q18 4 q16 15 rfl rfl) (Classical.byContradiction q75)
                                                                    (Tropic.Step.cmp_link _ q29 _ _ q60 q8) q31
                                                                  have q80 := fun (q78 : ¬Tropic.Good q4 true false q6) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q78)
                                                                  have q81 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q4 q18 5 q6 15 rfl rfl) (Classical.byContradiction q80)
                                                                  have q82 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 5)) q81 2
                                                                  have q88 := fun (q86 : Tropic.Good q4 true false q16) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q75) (Tropic.Step.cmp_link _ q29 _ _ q60 q8)
                                                                    (Tropic.Step.sign_zero _ _ q86 q23)
                                                                  have q90 := fun (q77 : ¬Tropic.Cmp q4 q29 q16 q11) => have q83 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q18 2 q11 15 rfl rfl) q77 :);
                                                                    have q84 := (Tropic.Lin.plus _ _ _ _ _ q82 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) q83 :); have q85 := (Tropic.Lin.plus _ _ _ _ _
                                                                    (@Tropic.Lin.ofZero q4 q18 _ q16 _ (Tropic.Lin.rzPlus _ _ _ q19 _ q20)) _ q84 :);
                                                                    (Tropic.Lin.finish q4 q18 true q16 false (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.spot_intro q4 q18 4 q16 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 5)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                       (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))))) (Tropic.Pack.plus (Tropic.Pack.times
                                                                       (Tropic.Pack.spot (Nat.pow 15 5)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) q85 0 (@Tropic.checked q4 q18 _ 15 rfl rfl) q88 :)
                                                                  have q91 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q75) (Tropic.Step.cmp_link _ q29 _ _ q60 q8)
                                                                  have q92 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q18 4 q16 15 rfl rfl) _ _ (Tropic.spot_intro q4 q18 2 q11 15 rfl rfl) (Classical.byContradiction q90) q91 q31
                                                                  have q93 := Tropic.Mag.plus _ _ _ _ q45 _ (Tropic.Mag.plus _ _ _ _ q76 _ q92)
                                                                  have q94 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 _ 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q33 _ q93) (@Tropic.checked q4 q18 _ 15 rfl rfl)
                                                                  have q95 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q18 6 (Ej 50) 15 rfl rfl) _ _ (Tropic.spot_intro q4 q18 5 q6 15 rfl rfl) (And.right (EjS_cmp 50))
                                                                    (Tropic.Step.cmp_z _ _ _ _ q10) q94
                                                                  have q96 := Tropic.checked q4 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))
                                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) 15 rfl rfl
                                                                  have q97 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q18 5 q6 15 rfl rfl) _ _ (Tropic.spot_intro q4 q18 6 (Ej 50) 15 rfl rfl) q10 q8 _ q95 q96
                                                                  have q98 := Tropic.spot_intro q4 q18 8 (Scale.v (EjS 17)) 15 rfl rfl
                                                                  have q100 := Tropic.Lin.ofGood _ _ false q17 true _ _ (@Tropic.spot_intro q4 q18 11 _ 15 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q17 _) rfl)
                                                                  have q110 := fun (q1 : ¬View.level View.mid ≤ View.level View.high) => have q104 := (fun (q99 : ¬Tropic.Cmp q4 q29 q17 (Scale.v (EjS 17))) =>
                                                                    have q101 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q98 q99) (Tropic.Pack.swap
                                                                    (Tropic.Pack.spot (Nat.pow 15 11))) q100 :); have q102 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q18 _ q17 _ (@Tropic.Lin.radd q4 q18 _ _
                                                                    (@Tropic.spot_intro q4 q18 11 _ 15 rfl rfl) _ _ q98 q17 _ (Tropic.spot_intro q4 q18 7 q17 15 rfl rfl) (@Tropic.Op.subRow q4 q17 _))) _ q101 :);
                                                                    (Tropic.Lin.finish q4 q18 false q17 true (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.spot_intro q4 q18 7 q17 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                    (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                    (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11))))) q102 0 (@Tropic.checked q4 q18 _ 15 rfl rfl)
                                                                    (Tropic.Step.cmp_z q4 q11 q17 q6 q1) :) :); have q105 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q104) (Tropic.Step.cmp_z q4 q11 q17 q6 q1) :);
                                                                    have q106 := (Tropic.Mag.weak _ _ _ _ _ _ q98 _ _ (Tropic.spot_intro q4 q18 5 q6 15 rfl rfl) (@And.left _ _ (@EjS_cmp _)) q105 (@Tropic.Mag.leftMark q4 _ q5 q11
                                                                    (@Tropic.Mag.rootMark q4 _)) :); have q107 := (Tropic.Mag.plus _ _ _ _ q106 _ (@Tropic.Mag.weak q4 q18 _ q29 q17 _ (Tropic.spot_intro q4 q18 7 q17 15 rfl rfl) _ _ q98
                                                                    (Classical.byContradiction q104) (Tropic.Step.cmp_z q4 q11 q17 q6 q1) q31) :); have q108 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q18 5 q6 15 rfl rfl) _ _
                                                                    (Tropic.spot_intro q4 q18 7 q17 15 rfl rfl) q1 q8 _ q107 (@Tropic.checked q4 q18 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q97 q108) :)
                                                                  exact Classical.byContradiction q110))
abbrev sockets := z.line.pow z.K

theorem runs_jingle (i : z.K) :
    z.line.Runs z.box (z.H.jingle i) (z.M.jingle i) :=
  z.link_vx (z.H.parcel_pass z.upper.stage i)

attribute [local implicit_reducible] Params.ports Params.loft Plates.jingle Params.basic Params.bigger
theorem runs_parcel :
    z.sockets.Runs z.box (z.H.parcel z.H.ports) (z.M.parcel z.M.ports) := by
  unfold Plates.parcel
  exact Relay.Runs.copi (ha := by exact fun I => plot_fun fun J r x a => Plot.app (Plates.legal_jingle (H z) J) ‹Plot x›) (hb := by exact fun I => plot_fun fun J r x a => Plot.app (Plates.legal_jingle (M z) J) ‹Plot x›) (I := z.K)
    (p := z.line) (q := z.box)
    (a := fun i => z.H.jingle i) (b := fun i => z.M.jingle i) z.runs_jingle

theorem runs_unsay : z.box.Runs z.sockets z.upper.unsay z.lit.unsay :=
  z.runs_parcel.inverse (Hom.ext fun _ => by simp [Marquee.unsay]) (Hom.ext fun _ => by simp [Marquee.unsay])

theorem runs_choice (hs : z.M.Extra s) (tag : Hy (Fin 4)) (j : ℕˢ) :
    z.box.Runs (z.link (z.lit.matinee hs))
      (Marquee.branchChoice (z := z.H) z.ribbon s tag j)
      (Marquee.branchChoice (z := z.M) z.ribbon s tag j) := by
  unfold Marquee.branchChoice
  have h := z.link_ev hs z.lit.stage
  by_cases e : tag = std 3 ∧ z.M.Live s
  · rw [if_pos (show tag = std 3 ∧ z.H.Live s from e), if_pos e]
    exact (z.link_br e.2 (z.ribbon.gate_cheap j)).comp h
  · rw [if_neg (show ¬(tag = std 3 ∧ z.H.Live s) from e), if_neg e]
    exact h

theorem runs_pick (tag : Hy (Fin 4)) (pad : z.M.paddles) (j : ℕˢ) (s : Slot) (i : z.K) :
    z.line.Runs z.box (z.upper.pick z.ribbon tag pad j s i) (z.lit.pick z.ribbon tag pad j s i) := by
  unfold Marquee.pick
  by_cases h0 : tag = std 0
  · rw [if_pos h0, if_pos h0]
    exact z.link_ad pad
  rw [if_neg h0,if_neg h0]
  by_cases h : tag ≠ std 1 ∧ z.M.Extra s
  · rw [if_pos (show tag ≠ std 1 ∧ z.H.Extra s from h), if_pos h]
    exact (z.link_vx (z.upper.session h.2)).comp ((z.runs_choice h.2 tag j).comp (z.runs_jingle i))
  · rw [if_neg (show ¬(tag ≠ std 1 ∧ z.H.Extra s) from h), if_neg h]
    exact z.link_vx (z.H.notch_pass z.upper.stage (by (set_option backward.isDefEq.respectTransparency false in
                                                       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                       let q3 : (Hy ℝ) := hnatCast (Params.ports (Showpiece.plates z.piece View.high Rack.solo).toParams)
                                                       have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                       let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                       let q6 := Tropic.Op.sub q5 2 q3
                                                       have q7 := Tropic.spot_intro q5 (({ base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q3) fun h => 2)) (Tropic.fork q5 3 (fun h =>
                                                         Params.loft (H z).toParams ^ 2) (Tropic.fork q5 4 (fun h => Params.loft (H z).toParams ^ 2 + 2) fun h => Tropic.Op.sub q5 (Params.loft
                                                         (H z).toParams ^ 2 + 2) q3)) } : (Tropic.Basis q5)) :) 3 (Params.loft (H z).toParams ^ 2 :) 13 rfl rfl
                                                       have q8 := Tropic.spot_intro q5 (({ base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q3) fun h => 2)) (Tropic.fork q5 3 (fun h =>
                                                         Params.loft (H z).toParams ^ 2) (Tropic.fork q5 4 (fun h => Params.loft (H z).toParams ^ 2 + 2) fun h => Tropic.Op.sub q5 (Params.loft
                                                         (H z).toParams ^ 2 + 2) q3)) } : (Tropic.Basis q5)) :) 2 2 13 rfl rfl
                                                       have q9 := Tropic.spot_intro q5 (({ base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q3) fun h => 2)) (Tropic.fork q5 3 (fun h =>
                                                         Params.loft (H z).toParams ^ 2) (Tropic.fork q5 4 (fun h => Params.loft (H z).toParams ^ 2 + 2) fun h => Tropic.Op.sub q5 (Params.loft
                                                         (H z).toParams ^ 2 + 2) q3)) } : (Tropic.Basis q5)) :) 4 (Params.loft (H z).toParams ^ 2 + 2 :) 13 rfl rfl
                                                       have q10 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Params.loft (H z).toParams ^ 2 + 2 :)
                                                       have q11 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q7 _ _ q8 _ _ q9 q10)
                                                       have q12 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q5 _ 5 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 1 q3 13 rfl rfl) _ _ q9 (@Tropic.Op.subRow q5 _ q3)
                                                       have q13 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q5 _ q6 _ (@Tropic.spot_intro q5 _ 0 q6 13 rfl rfl) q3 _ (@Tropic.spot_intro q5 _ 1 q3 13 rfl rfl) _ _ q8
                                                         (@Tropic.Op.subRow q5 _ q3))
                                                       have q14 := Tropic.Lin.rzPlus _ _ _ q13 _ (Tropic.Lin.rzPlus _ _ _ q11 _ q12)
                                                       have q15 := Tropic.spot_intro q5 (({ base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q3) fun h => 2)) (Tropic.fork q5 3 (fun h =>
                                                         Params.loft (H z).toParams ^ 2) (Tropic.fork q5 4 (fun h => Params.loft (H z).toParams ^ 2 + 2) fun h => Tropic.Op.sub q5 (Params.loft
                                                         (H z).toParams ^ 2 + 2) q3)) } : (Tropic.Basis q5)) :) 5 (Tropic.Op.sub q5 (Params.loft (H z).toParams ^ 2 + 2) q3 :) 13 rfl rfl
                                                       have q16 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (Params.loft (H z).toParams ^ 2 + 2) q3) :) (@Tropic.Op.leSub q5 _ q3) (@And.left _ _ (@Params.ports_bounds _))
                                                       have q17 := Tropic.Lin.ofGood _ _ true q6 false _ _ q7 (@Tropic.Step.pow_even q5 _ _ 1 rfl)
                                                       have q18 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 3)) q17 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q15 q16)
                                                       have q19 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q14) _ q18
                                                       have q23 := fun (q1 : ¬2 ≤ q3) => have q21 := (fun (q20 : Tropic.Good q5 true true q6) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 _ q3) q20) :);
                                                         (Tropic.Lin.finish q5 (({ base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q3) fun h => 2)) (Tropic.fork q5 3 (fun h => Params.loft
                                                            (H z).toParams ^ 2) (Tropic.fork q5 4 (fun h => Params.loft (H z).toParams ^ 2 + 2) fun h => Tropic.Op.sub q5 (Params.loft
                                                            (H z).toParams ^ 2 + 2) q3)) } : (Tropic.Basis q5)) :) true q6 true (Tropic.Pack.spot (Nat.pow 13 0)) (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))
                                                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 13 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))))
                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) q19 0 (@Tropic.checked q5 _ _ 13 rfl rfl) q21 :)
                                                       exact Classical.byContradiction q23)) j)

theorem runs_select (a : z.M.Selector notches rowCount) :
    z.line.Runs z.box
      (z.upper.select z.ribbon notches rowCount a)
      (z.lit.select z.ribbon notches rowCount a) :=
  z.runs_pick (ifst a) (ifst (isnd a)) (hval (ifst (isnd (isnd a))))
    (Bench.chair (ifst (isnd (isnd (isnd a))))) (isnd (isnd (isnd (isnd a))))

/-- Powered high guards transfer to middle guards. -/
theorem runs_guard (a : z.Guards) : z.line.Runs z.line (z.guard a) (z.shadow a) :=
  (Relay.Runs.eval z.line (I := z.K) (isnd a)).comp (z.runs_unsay.comp (z.runs_select (ifst a)))

attribute [local implicit_reducible] Params.cuff

variable {c : Quote} (h : z.M.Client c)

theorem upstairs : z.M.Client c → z.H.Client c := id

abbrev columnRel :=
  ((z.link (h.wide rfl).1.width).pow Quota).prod (z.link (h.wide rfl).2.width)
abbrev center := z.link h.live.mu
abbrev extra := z.link (z.lit.cuff_width h)
/-- Relay for the source of a tube. -/
abbrev loadRel : Relay z.chute Chorus (z.H.Load c) (z.M.Load c) :=
  (z.columnRel h).prod (z.extra h)

theorem runs_close : ((z.center h).prod (z.extra h)).Runs z.box (z.H.closeUp c) (z.M.closeUp c) :=
  (z.link_vx ((z.upstairs h).live.mu.pass z.upper.stage
    (by (set_option backward.isDefEq.respectTransparency false in
         let q2 := (H z).toSettings
         let q3 := Scale.v q2.sharp
         let q4 : (Hy ℝ) := hnatCast (Params.ports (Showpiece.plates z.piece View.high Rack.solo).toParams)
         have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
         let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
         let q7 := Slot.mu (Quote.s c) - q4
         let q8 := max q7 0
         let q9 := Tropic.Op.sub q6 q8 q7
         let q10 := Tropic.Step.zero q6
         let q11 := Tropic.Step.one q6
         let q12 := HB.ell (Slot.I (Quote.s c))
         let q13 : (Tropic.Basis q6) := { base := 25, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q4) fun h => Slot.t (Quote.s c) * Slot.ell (Quote.s c))) (Tropic.fork q6 3 (fun h =>
                                            q9) (Tropic.fork q6 4 (fun h => q8) fun h => Tropic.Op.sub q6 q8 q10))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q10) (Tropic.fork q6 7 (fun h => q11) fun h => Slot.mu (Quote.s c) + 1))
           (Tropic.fork q6 9 (fun h => Tropic.Op.sub q6 (Slot.mu (Quote.s c) + 1) q4) (Tropic.fork q6 10 (fun h => Tropic.Op.sub q6 q11 q12) fun h => q12))) }
         have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q13 3 q9 25 rfl rfl) _ _ (Tropic.spot_intro q6 q13 0 q7 25 rfl rfl) _ _ (Tropic.spot_intro q6 q13 4 q8 25 rfl rfl) (Tropic.Op.subRow q6 q8 q7)
         have q15 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q6 q13 _ _ (@Tropic.spot_intro q6 q13 5 _ 25 rfl rfl) q10 _ (@Tropic.spot_intro q6 q13 6 q10 25 rfl rfl) q8 _ (Tropic.spot_intro q6 q13 4 q8 25 rfl rfl)
           (@Tropic.Op.subRow q6 q8 q10))
         have q16 := Tropic.spot_intro q6 q13 2 (Slot.t (Quote.s c) * Slot.ell (Quote.s c)) 25 rfl rfl
         have q17 := Tropic.Op.subRow q6 (Slot.t (Quote.s c) * Slot.ell (Quote.s c)) q4
         have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q13 0 q7 25 rfl rfl) _ _ (Tropic.spot_intro q6 q13 1 q4 25 rfl rfl) _ _ q16 q17
         have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q18) _ (Tropic.Lin.rzPlus _ _ _ q14 _ q15)
         have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q13 _ _ (@Tropic.spot_intro q6 q13 9 _ 25 rfl rfl) q4 _ (Tropic.spot_intro q6 q13 1 q4 25 rfl rfl) _ _ (@Tropic.spot_intro q6 q13 8 _ 25 rfl rfl)
           (@Tropic.Op.subRow q6 _ q4)) _ (@Tropic.Lin.rzNeg q6 q13 _ (@Tropic.Lin.radd q6 q13 _ _ (@Tropic.spot_intro q6 q13 10 _ 25 rfl rfl) q12 _ (@Tropic.spot_intro q6 q13 11 q12 25 rfl rfl) q11 _
           (@Tropic.spot_intro q6 q13 7 q11 25 rfl rfl) (@Tropic.Op.subRow q6 q11 q12)))
         have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q13 _ (@Tropic.Lin.radd q6 q13 _ _ q16 q11 _ (@Tropic.spot_intro q6 q13 7 q11 25 rfl rfl) _ _ (@Tropic.spot_intro q6 q13 8 _ 25 rfl rfl) rfl)) _ q20
         have q22 := Tropic.Lin.ofZero _ _ true q12 _ (Tropic.Lin.rzPlus _ _ _ q19 _ q21)
         have q23 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q10)
         have q24 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q6 q13 6 q10 25 rfl rfl) q23
         have q28 := fun (q26 : Tropic.Good q6 false false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q6 true true q12) (Tropic.Op.ltNot q6 q10 q12) (HB.ell_pos (Slot.I (Quote.s c))) (Tropic.Step.of_zero q6 q12 true q26)
         have q30 := Tropic.Lin.ofGood _ _ false q8 true _ _ (Tropic.spot_intro q6 q13 6 q10 25 rfl rfl) rfl
         have q36 := @Nat.le_of_ble_eq_true (Nat.succ 300000000) 400000000 rfl
         have q37 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 300000000) (Q 400000000) q11) (@Iff.refl _) (Q_gap q36)
         have q38 := Tropic.Step.cmp_link q6 (Scale.v q2.h) (Q 400000000) q11 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q37)
         have q46 := Params.Extra.ports (@Params.Live.offstage _ _ (@Params.Client.live _ c (@upstairs z c h)))
         have q47 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Slot.mu (Quote.s c) + 1) q4)) (Tropic.Op.leSub q6 (Slot.mu (Quote.s c) + 1) q4) q46
         have q48 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (@Tropic.spot_intro q6 q13 9 _ 25 rfl rfl) q47
         have q51 := fun (q49 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q11 q12)) => @Iff.mp (q12 < 1) _ (Tropic.Op.ltNot q6 q12 q11) (Slot.ell_lt (Quote.s c)) (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q11 q12)
           (@Tropic.Step.sign_cover q6 _ q49))
         have q52 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (@Tropic.spot_intro q6 q13 10 _ 25 rfl rfl) (Classical.byContradiction q51)
         have q53 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))) q48 (Tropic.Pack.spot (Nat.pow 25 10)) q52
         have q54 := Tropic.Lin.ofGood _ _ true q12 false _ _ (@Tropic.spot_intro q6 q13 5 _ 25 rfl rfl) (Tropic.Op.maxY q6 q7 q10)
         have q55 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 5)) q54 _ q53
         have q58 := fun (q1 : ¬AlmostLE q3 (Slot.mu (Quote.s c)) q4) => have q35 := (fun (q34 : ¬Tropic.Cmp q6 q3 q11 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q34) :); have q39 := (Tropic.Step.cmp_link _ _ _ _
           (Classical.byContradiction q35) q38 :); have q41 := (fun (q29 : ¬Tropic.Good q6 false false q9) => have q31 := (Tropic.Lin.ofGood _ _ false q8 true _ _ (@Tropic.spot_intro q6 q13 5 _ 25 rfl rfl)
           (Tropic.Op.maxComp q6 q7 q10 q29) :); have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))) q30 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))) q31 :);
           have q33 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q13 _ q8 _ (@Tropic.Lin.radd q6 q13 _ _ (@Tropic.spot_intro q6 q13 5 _ 25 rfl rfl) q10 _ (Tropic.spot_intro q6 q13 6 q10 25 rfl rfl) q8 _
           (Tropic.spot_intro q6 q13 4 q8 25 rfl rfl) (@Tropic.Op.subRow q6 q8 q10))) _ q32 :); (Tropic.Lin.finish q6 q13 false q8 true (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.spot_intro q6 q13 4 q8 25 rfl rfl) (Tropic.Pack.plus
           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))
           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))))) q33 0 (@Tropic.checked q6 q13 _ 25 rfl rfl) q39 :) :); have q43 := (fun (q25 : Tropic.Cmp q6 (Tropic.Step.two q6) q12 q9) => Tropic.Step.cmp_link _ _ _ _ q25 q28
           (Classical.byContradiction q41) :); have q44 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q13 3 q9 25 rfl rfl) q43 :); have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 6)) q24
           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))) q44 :); have q56 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q22 _ q45) _ q55 :);
           (Tropic.Lin.finish q6 q13 true q12 true (Tropic.Pack.spot (Nat.pow 25 11)) (@Tropic.spot_intro _ _ 11 _ 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
              (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot
              (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 7)))
              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot
              (Nat.pow 25 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7)))))))) (Tropic.Pack.plus
              (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9)))
              (Tropic.Pack.spot (Nat.pow 25 10))))) q56 0 (@Tropic.checked q6 q13 _ 25 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q10 q12) (HB.ell_pos (Slot.I (Quote.s c)))) :)
         exact Classical.byContradiction q58)))).copair
    (z.link_vx (z.H.pass_cursor (by (set_option backward.isDefEq.respectTransparency false in
                                     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                     let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                     let q5 := Slot.t (Quote.s c)
                                     let q6 := Tropic.Step.zero q4
                                     have q8 := fun (q2 : ¬Tropic.Good q4 true false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 q6 q5) (Slot.t_pos (Quote.s c)) (Tropic.Step.sign_cover _ _ q2)
                                     let q10 := HB.ell (Slot.I (Quote.s c))
                                     have q12 := fun (q9 : ¬Tropic.Good q4 true false q10) => @Iff.mp (0 < q10) (¬Tropic.Good q4 true true q10) (Tropic.Op.ltNot q4 q6 q10) (HB.ell_pos (Slot.I (Quote.s c))) (Tropic.Step.sign_cover _ _ q9)
                                     have q13 := Tropic.Step.prod_sign q4 q5 q10 (q5 * Slot.ell (Quote.s c)) rfl false false (Classical.byContradiction q8) (Classical.byContradiction q12)
                                     exact Classical.byContradiction (fun (q1 : ¬0 ≤ Slot.mu (Quote.s c)) => q1 q13))) (z.upper.cuff_width (z.upstairs h)) z.upper.stage
      (show c.s.mu + z.H.cuff c ≤ₐ[_] _ from by unfold Params.cuff; (set_option backward.isDefEq.respectTransparency false in
                                                                     let q2 := (H z).toSettings
                                                                     let q3 := Scale.v q2.sharp
                                                                     let q4 : (Hy ℝ) := hnatCast (Params.ports (H z).toParams)
                                                                     let q5 := q4 - Slot.mu (Quote.s c)
                                                                     let q6 := Slot.mu (Quote.s c) + q5
                                                                     let q7 : (Hy ℝ) := hnatCast (Params.ports (Showpiece.plates z.piece View.high Rack.solo).toParams)
                                                                     have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                     let q9 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                                                                     have q10 := Tropic.Op.subRow q9 q4 (Slot.t (Quote.s c) * Slot.ell (Quote.s c))
                                                                     let q11 := q6 - q7
                                                                     let q12 := max q11 0
                                                                     let q13 := Tropic.Op.sub q9 q12 q11
                                                                     let q14 := Tropic.Step.zero q9
                                                                     let q15 := Tropic.Op.sub q9 q12 q14
                                                                     let q16 : (Tropic.Basis q9) := { base := 19, env := Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q5) fun h => Slot.t (Quote.s c) * Slot.ell (Quote.s c))
                                                                                                        (Tropic.fork q9 2 (fun h => q4) fun h => q6)) (Tropic.fork q9 5 (Tropic.fork q9 4 (fun h => q11) fun h => q13) (Tropic.fork q9 6
                                                                       (fun h => q12) (Tropic.fork q9 7 (fun h => q15) fun h => q14))) }
                                                                     have q17 := Tropic.spot_intro q9 q16 1 (Slot.t (Quote.s c) * Slot.ell (Quote.s c)) 19 rfl rfl
                                                                     have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q16 0 q5 19 rfl rfl) _ _ q17 _ _ (Tropic.spot_intro q9 q16 2 q4 19 rfl rfl) q10
                                                                     have q19 := Tropic.Lin.radd _ _ _ _ q17 _ _ (Tropic.spot_intro q9 q16 0 q5 19 rfl rfl) _ _ (Tropic.spot_intro q9 q16 3 q6 19 rfl rfl) rfl
                                                                     have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q18) _ q19
                                                                     have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q16 5 q13 19 rfl rfl) _ _ (Tropic.spot_intro q9 q16 4 q11 19 rfl rfl) _ _
                                                                       (Tropic.spot_intro q9 q16 6 q12 19 rfl rfl) (Tropic.Op.subRow q9 q12 q11)
                                                                     have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q16 _ (@Tropic.Lin.radd q9 q16 q11 _ (@Tropic.spot_intro q9 q16 4 q11 19 rfl rfl) q4 _
                                                                       (Tropic.spot_intro q9 q16 2 q4 19 rfl rfl) q6 _ (Tropic.spot_intro q9 q16 3 q6 19 rfl rfl) (@Tropic.Op.subRow q9 q6 q4))) _ q21
                                                                     have q23 := Tropic.Lin.ofZero _ _ false q12 _ (Tropic.Lin.rzPlus _ _ _ q20 _ q22)
                                                                     let q26 := Tropic.Step.one q9
                                                                     have q28 := @Nat.le_of_ble_eq_true (Nat.succ 300000000) 400000000 rfl
                                                                     have q29 := @Iff.mp _ (¬Tropic.Cmp q9 (Q 300000000) (Q 400000000) q26) (@Iff.refl _) (Q_gap q28)
                                                                     have q30 := Tropic.Step.cmp_link q9 (Scale.v q2.h) (Q 400000000) q26 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q29)
                                                                     have q33 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q16 4 q11 19 rfl rfl) _ _ (Tropic.spot_intro q9 q16 2 q4 19 rfl rfl) _ _
                                                                       (Tropic.spot_intro q9 q16 3 q6 19 rfl rfl) (Tropic.Op.subRow q9 q6 q4)
                                                                     have q34 := Tropic.Lin.rzPlus _ _ _ q33 _ (@Tropic.Lin.rzPlus q9 q16 _ (@Tropic.Lin.rzNeg q9 q16 _ q21) _ (@Tropic.Lin.radd q9 q16 q15 _
                                                                       (@Tropic.spot_intro q9 q16 7 q15 19 rfl rfl) q14 _ (@Tropic.spot_intro q9 q16 8 q14 19 rfl rfl) q12 _ (Tropic.spot_intro q9 q16 6 q12 19 rfl rfl)
                                                                       (@Tropic.Op.subRow q9 q12 q14)))
                                                                     have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q9 q16 _ q18 _ (@Tropic.Lin.rzNeg q9 q16 _ q19)) _ q34
                                                                     have q36 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q14)
                                                                     have q37 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q9 q16 8 q14 19 rfl rfl) q36
                                                                     have q46 := fun (q32 : ¬Tropic.Good q9 false false q13) => have q38 := (Tropic.Step.of_zero _ q15 true (Tropic.Op.maxComp q9 q11 q14 q32) :);
                                                                       have q39 := (Tropic.Lin.ofGood q9 q16 true q13 true q15 (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.spot_intro q9 q16 7 q15 19 rfl rfl) q38 :);
                                                                       have q40 := (Tropic.Lin.plus q9 q16 true q13 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) q37 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) q39 :);
                                                                       have q41 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q35) _ q40 :); have q44 := (fun (q42 : Tropic.Good q9 true true q13) =>
                                                                       have q43 := (Tropic.Step.sign_zero _ q13 (Tropic.Op.maxX q9 q11 q14) q42 :); (q32 q43 :) :);
                                                                       (Tropic.Lin.finish q9 q16 true q13 true (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.spot_intro q9 q16 5 q13 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                          (Nat.pow 19 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap
                                                                          (Tropic.Pack.spot (Nat.pow 19 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 2)))
                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5))
                                                                          (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7))
                                                                          (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))
                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))) q41 0 (@Tropic.checked q9 q16 _ 19 rfl rfl) q44 :)
                                                                     have q52 := fun (q1 : ¬AlmostLE q3 q6 q7) => have q27 := (fun (q25 : ¬Tropic.Cmp q9 q3 q26 q12) => q1 (@Iff.mpr _ _ (@Iff.refl _) q25) :);
                                                                       have q31 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q27) q30 :); have q48 := (fun (q24 : Tropic.Cmp q9 (Tropic.Step.two q9) q12 q13) =>
                                                                       Tropic.Step.cmp_link _ _ _ _ q24 q31 (Classical.byContradiction q46) :); have q49 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                                       (Tropic.spot_intro q9 q16 5 q13 19 rfl rfl) q48 :); have q50 := (Tropic.Lin.plus _ _ _ _ _ q23 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) q49 :);
                                                                       (Tropic.Lin.finish q9 q16 false q12 true (Tropic.Pack.spot (Nat.pow 19 6)) (@Tropic.spot_intro _ _ 6 _ 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                          (Nat.pow 19 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                          (Nat.pow 19 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 2)))
                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 4)))
                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) q50 0 (@Tropic.checked q9 q16 _ 19 rfl rfl) q31 :)
                                                                     exact Classical.byContradiction q52))))

theorem runs_issue {f : z.M.Cart} (hf : z.M.Filled c f) :
    (z.columnRel h).Runs (z.center h) (z.H.issueCols c f) (z.M.issueCols c f) := by
  have nx := z.link_ev h.live.offstage (h.wide rfl).1.width
  have ny := z.link_ev h.live.offstage (h.wide rfl).2.width
  unfold Plates.issueCols Plates.emitCols
  refine (Relay.Runs.neg (Relay.Runs.copi (fun i => ?_) (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp J) (legal_auto (Sheets.V (H z).toSheets (Quote.x c)) J)) (legal_auto
                                                              (Sheets.X (H z).toSheets (Quote.s c)) J)) (legal_auto (Sheets.X (H z).toSheets (Quote.s c)) J)) (Plot.app (Plot.app (Plates.legal_br (H z) J) (legal_auto (Quote.s c) J))
                                                              (Plot.app (legal_ieval_const f J) ‹Plot x›))) (legal_auto (Plates.ev (H z) (Quote.s c) (Quote.x c)) J))
    (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp J) (legal_auto (Sheets.V (M z).toSheets (Quote.x c)) J)) (legal_auto (Sheets.X (M z).toSheets (Quote.s c)) J)) (legal_auto
          (Sheets.X (M z).toSheets (Quote.s c)) J)) (Plot.app (Plot.app (Plates.legal_br (M z) J) (legal_auto (Quote.s c) J)) (Plot.app (legal_ieval_const f J) ‹Plot x›))) (legal_auto (Plates.ev (M z) (Quote.s c)
    (Quote.x c)) J)))).copair ny
  exact (z.link_br h.live ((hf i).cheap h (h.wide rfl).2)).comp nx

/-- Powered high tubes transfer to middle tubes. -/
theorem runs_tube {f : z.M.Cart} (hf : z.M.Filled c f) :
    (z.loadRel h).Runs z.sockets (z.upper.tube c f) (z.lit.tube c f) := by
  unfold Marquee.tube
  exact z.runs_unsay.comp ((z.runs_close h).comp ((z.runs_issue h hf).prod
    (Relay.Runs.id (z.extra h))))

end Roost
end OAI.NumberTheory.EllipticRank.Desk
