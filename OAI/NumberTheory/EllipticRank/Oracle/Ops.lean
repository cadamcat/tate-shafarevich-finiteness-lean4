-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Oracle.Base

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Growth

/-!
## Reward arithmetic
-/

variable {G : Scale}

namespace Oracle
variable {S : Site}

variable {r s : Read} {m n : Menu} {x y : G.R}

set_option maxHeartbeats 4000000 in
theorem Safe.add (hr : Safe S G r) (hs : Safe S G s) : Safe S G (r+s) where
  guard l ω hw := by rw [Observer.eval_add]; (set_option backward.isDefEq.respectTransparency false in
                                              let q2 := ω.eval r
                                              let q3 := ω.eval s
                                              let q4 := q2 + q3
                                              have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                              let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                              let q8 := Tropic.Step.one q7
                                              have q10 := fun (q5 : Tropic.Good q7 false false q8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q5)
                                              let q12 := max q4 0
                                              have q14 := @Iff.mp _ (¬Tropic.Cmp q7 q3 ceiling q8) (@Iff.refl _) (@And.left _ _ (@guard S G s hs l ω hw))
                                              let q16 := Tropic.Step.two q7
                                              let q17 := Tropic.Step.cost q7 q4
                                              let q18 := Tropic.Step.cost q7 q12
                                              let q19 := max q3 0
                                              let q20 := Tropic.Step.zero q7
                                              let q21 := Tropic.Op.sub q7 q12 q20
                                              let q22 := Tropic.Op.sub q7 q19 q20
                                              let q23 := Tropic.Op.sub q7 q12 q4
                                              let q24 := Tropic.Op.sub q7 q19 q3
                                              let q25 := max q2 0
                                              let q26 : (Tropic.Basis q7) := { base := 21, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q18) fun h => q12) (Tropic.fork q7 2 (fun h =>
                                                                                 Tropic.Step.cost q7 q19) (Tropic.fork q7 3 (fun h => q19) fun h => q21))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => q22) fun h => q8) (Tropic.fork q7 7
                                                                                 (fun h => precision) (Tropic.fork q7 8 (fun h => q17) fun h => q4)))) (Tropic.fork q7 14 (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h =>
                                                Tropic.Step.cost q7 q3) fun h => q3) (Tropic.fork q7 12 (fun h => ceiling) (Tropic.fork q7 13 (fun h => q20) fun h => q23))) (Tropic.fork q7 17 (Tropic.fork q7 15 (fun h => q24)
                                                (Tropic.fork q7 16 (fun h => q2) fun h => Tropic.Step.cost q7 q2)) (Tropic.fork q7 18 (fun h => Tropic.Step.cost q7 q25) (Tropic.fork q7 19 (fun h => q25) fun h =>
                                                Tropic.Op.sub q7 q25 q2)))) }
                                              have q27 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q26 14 q23 21 rfl rfl) _ _ (Tropic.spot_intro q7 q26 9 q4 21 rfl rfl) _ _ (Tropic.spot_intro q7 q26 1 q12 21 rfl rfl)
                                                (Tropic.Op.subRow q7 q12 q4)
                                              have q28 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q26 4 q21 21 rfl rfl) _ _ (Tropic.spot_intro q7 q26 13 q20 21 rfl rfl) _ _ (Tropic.spot_intro q7 q26 1 q12 21 rfl rfl)
                                                (Tropic.Op.subRow q7 q12 q20)
                                              have q29 := Tropic.Lin.rzPlus _ _ _ q27 _ (Tropic.Lin.rzNeg _ _ _ q28)
                                              have q30 := Tropic.Step.of_zero _ _ false (@Eq.refl (Obj.El (fixed ℝ)) q20)
                                              have q31 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (Tropic.spot_intro q7 q26 13 q20 21 rfl rfl) q30
                                              have q32 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q21 _ q29) (Tropic.Pack.spot (Nat.pow 21 13)) q31
                                              have q37 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q26 6 q8 21 rfl rfl)
                                              have q38 := Tropic.Mag.ofUnit _ _ q2 _ (Tropic.Mag.negUnit _ _ _ q37)
                                              have q41 := fun (q39 : Tropic.Good q7 false false q17) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q39)
                                              have q50 := @Iff.mp _ (¬Tropic.Cmp q7 q19 precision q8) (@Iff.refl _) (@And.right _ _ (@guard S G s hs l ω hw))
                                              have q51 := Tropic.Mag.ofUnit _ _ q25 _ (Tropic.Mag.negUnit _ _ _ q37)
                                              have q54 := fun (q52 : Tropic.Good q7 false false q18) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q52)
                                              have q64 := Tropic.Lin.ofGood _ _ false q12 false _ _ (Tropic.spot_intro q7 q26 13 q20 21 rfl rfl) rfl
                                              have q68 := Tropic.checked q7 q26 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.spot (Nat.pow 21 13)))
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 13)) (Tropic.Pack.spot (Nat.pow 21 4)))) (Tropic.Pack.swap (Tropic.Pack.times
                                                (Tropic.Pack.spot (Nat.pow 21 1)) 1))) 21 rfl rfl
                                              have q94 := Tropic.spot_intro q7 q26 10 (Tropic.Step.cost q7 q3) 21 rfl rfl
                                              have q95 := Tropic.Mag.marked _ _ _ _ _ q94 (Tropic.Mag.rootMark q7 q3)
                                              have q97 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q26 15 q24 21 rfl rfl) _ _ (Tropic.spot_intro q7 q26 11 q3 21 rfl rfl) _ _ (Tropic.spot_intro q7 q26 3 q19 21 rfl rfl)
                                                (Tropic.Op.subRow q7 q19 q3)
                                              have q98 := Tropic.Lin.rzPlus _ _ _ q97 _ (@Tropic.Lin.rzNeg q7 q26 _ (@Tropic.Lin.radd q7 q26 q22 _ (Tropic.spot_intro q7 q26 5 q22 21 rfl rfl) q20 _
                                                (Tropic.spot_intro q7 q26 13 q20 21 rfl rfl) q19 _ (Tropic.spot_intro q7 q26 3 q19 21 rfl rfl) (@Tropic.Op.subRow q7 q19 q20)))
                                              have q99 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (Tropic.spot_intro q7 q26 13 q20 21 rfl rfl) q30
                                              have q100 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q22 _ q98) (Tropic.Pack.spot (Nat.pow 21 13)) q99
                                              have q104 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q28) _ (@Tropic.Lin.rzPlus q7 q26 _ (@Tropic.Lin.rzNeg q7 q26 _ q97) _ (@Tropic.Lin.radd q7 q26 q22 _
                                                (Tropic.spot_intro q7 q26 5 q22 21 rfl rfl) q20 _ (Tropic.spot_intro q7 q26 13 q20 21 rfl rfl) q19 _ (Tropic.spot_intro q7 q26 3 q19 21 rfl rfl) (@Tropic.Op.subRow q7 q19 q20)))
                                              have q105 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q7 q26 _ (@Tropic.Lin.radd q7 q26 q2 _ (@Tropic.spot_intro q7 q26 16 q2 21 rfl rfl) q3 _ (Tropic.spot_intro q7 q26 11 q3 21 rfl rfl) q4 _
                                                (Tropic.spot_intro q7 q26 9 q4 21 rfl rfl) rfl) _ q27) _ q104
                                              have q107 := Tropic.Lin.ofZero _ _ true q2 _ (@Tropic.Lin.rzNeg q7 q26 _ (@Tropic.Lin.radd q7 q26 _ _ (@Tropic.spot_intro q7 q26 20 _ 21 rfl rfl) q2 _
                                                (Tropic.spot_intro q7 q26 16 q2 21 rfl rfl) q25 _ (@Tropic.spot_intro q7 q26 19 q25 21 rfl rfl) (@Tropic.Op.subRow q7 q25 q2)))
                                              have q112 := Tropic.spot_intro q7 q26 17 (Tropic.Step.cost q7 q2) 21 rfl rfl
                                              have q114 := Tropic.Lin.ofGood _ _ false q4 true _ _ (Tropic.spot_intro q7 q26 13 q20 21 rfl rfl) rfl
                                              have q115 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q26 _ q4 _ (@Tropic.Lin.rzPlus q7 q26 _ (@Tropic.Lin.rzNeg q7 q26 _ q27) _ q28)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 21 13))) q114
                                              have q141 := Tropic.Lin.ofZero _ _ true q24 _ (@Tropic.Lin.rzPlus q7 q26 _ (@Tropic.Lin.rzNeg q7 q26 _ q97) _ (@Tropic.Lin.radd q7 q26 q22 _ (Tropic.spot_intro q7 q26 5 q22 21 rfl rfl) q20 _
                                                (Tropic.spot_intro q7 q26 13 q20 21 rfl rfl) q19 _ (Tropic.spot_intro q7 q26 3 q19 21 rfl rfl) (@Tropic.Op.subRow q7 q19 q20)))
                                              have q142 := Tropic.Step.of_zero _ _ true (@Eq.refl (Obj.El (fixed ℝ)) q20)
                                              have q143 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (Tropic.spot_intro q7 q26 13 q20 21 rfl rfl) q142
                                              have q144 := Tropic.Lin.plus _ _ _ _ _ q141 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13))) q143
                                              have q147 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q7 q26 _ (@Tropic.Lin.rzNeg q7 q26 _ (@Tropic.Lin.radd q7 q26 q2 _ (Tropic.spot_intro q7 q26 16 q2 21 rfl rfl) q3 _
                                                (Tropic.spot_intro q7 q26 11 q3 21 rfl rfl) q4 _ (Tropic.spot_intro q7 q26 9 q4 21 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q7 q26 _ q27)) _ (@Tropic.Lin.rzPlus q7 q26 _ q28 _ q98)
                                              have q161 := Tropic.Lin.ofGood _ _ true q23 false _ _ (Tropic.spot_intro q7 q26 5 q22 21 rfl rfl) (Tropic.Op.maxY q7 q3 q20)
                                              have q209 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q26 18 _ 21 rfl rfl) (Tropic.Mag.rootMark q7 q25)
                                              have q236 := Tropic.Lin.ofGood _ _ true q2 false _ _ (@Tropic.spot_intro q7 q26 20 _ 21 rfl rfl) (Tropic.Op.maxX q7 q2 q20)
                                              have q247 := Tropic.Lin.ofGood _ _ true q21 false _ _ (Tropic.spot_intro q7 q26 15 q24 21 rfl rfl) (Tropic.Op.maxX q7 q3 q20)
                                              have q271 := Tropic.checked q7 q26 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))) (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 12))))) 21 rfl rfl
                                              have q282 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q26 2 _ 21 rfl rfl) (Tropic.Mag.rootMark q7 q19)
                                              have q284 := Tropic.Lin.ofZero _ _ true q22 _ (@Tropic.Lin.rzNeg q7 q26 _ (@Tropic.Lin.radd q7 q26 q22 _ (Tropic.spot_intro q7 q26 5 q22 21 rfl rfl) q20 _
                                                (Tropic.spot_intro q7 q26 13 q20 21 rfl rfl) q19 _ (Tropic.spot_intro q7 q26 3 q19 21 rfl rfl) (@Tropic.Op.subRow q7 q19 q20)))
                                              have q295 := Tropic.checked q7 q26 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                (Nat.pow 21 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))))) 21 rfl rfl
                                              have q297 := fun (q1 : ¬Guarded q4) => have q92 := (fun (q15 : Tropic.Cmp q7 q16 q17 q8) => have q42 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q26 8 q17 21 rfl rfl) _ _
                                                (Tropic.spot_intro q7 q26 6 q8 21 rfl rfl) q15 q41 (Tropic.Mag.twoMark q7 q2) :); have q43 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q26 8 q17 21 rfl rfl) _
                                                (Tropic.Mag.plus _ _ _ _ q38 _ q42) (@Tropic.checked q7 q26 _ 21 rfl rfl) :); have q46 := (fun (q36 : Tropic.Cmp q7 q4 ceiling q8) => have q44 := (Tropic.Mag.weak _ _ _ _ _ _
                                                (Tropic.spot_intro q7 q26 12 ceiling 21 rfl rfl) _ _ (Tropic.spot_intro q7 q26 6 q8 21 rfl rfl) q36 (Tropic.Step.cmp_z _ _ _ _ q14) q43 :); have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                (Tropic.spot_intro q7 q26 6 q8 21 rfl rfl) _ _ (Tropic.spot_intro q7 q26 12 ceiling 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@guard S G r hr l ω hw))) q10 _ q44
                                                (@Tropic.checked q7 q26 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q45 :) :); have q47 := (@Iff.mpr _ (¬Tropic.Cmp q7 q4 ceiling q8) (Iff.refl (¬Grow q4 ceiling 1)) q46 :); have q49 := (fun
                                                (q35 : ¬Tropic.Cmp q7 q12 precision q8) => have q48 := (@And.intro (Thin q4) (Much q12 1 precision) q47 (@Iff.mpr _ _ (@Iff.refl _) q35) :); (q1 q48 :) :); have q59 := (fun
                                                (q34 : Tropic.Cmp q7 q16 q18 q8) => have q55 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q26 0 q18 21 rfl rfl) _ _ (Tropic.spot_intro q7 q26 6 q8 21 rfl rfl) q34 q54
                                                (Tropic.Mag.twoMark q7 q25) :); have q56 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q26 0 q18 21 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q51 _ q55)
                                                (@Tropic.checked q7 q26 _ 21 rfl rfl) :); have q57 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q26 7 precision 21 rfl rfl) _ _ (Tropic.spot_intro q7 q26 6 q8 21 rfl rfl)
                                                (Classical.byContradiction q49) (Tropic.Step.cmp_z _ _ _ _ q50) q56 :); have q58 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q26 6 q8 21 rfl rfl) _ _
                                                (Tropic.spot_intro q7 q26 7 precision 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@guard S G r hr l ω hw))) q10 _ q57 (@Tropic.checked q7 q26 _ 21 rfl rfl) :);
                                                (Tropic.Mag.finish _ _ q58 :) :); have q60 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q26 8 q17 21 rfl rfl) _ (@Tropic.Mag.plus q7 q26 q16 _ (@Tropic.Mag.ofUnit q7 q26 q16 _
                                                (Tropic.Mag.negUnit _ _ _ q37)) _ (@Tropic.Mag.weak q7 q26 q16 q16 q17 _ (Tropic.spot_intro q7 q26 8 q17 21 rfl rfl) q8 _ (Tropic.spot_intro q7 q26 6 q8 21 rfl rfl) q15 q41
                                                (@Tropic.Mag.rootMark q7 q16))) (@Tropic.checked q7 q26 _ 21 rfl rfl) :); have q61 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q7 q26 8 q17 21 rfl rfl) q60 :);
                                                have q63 := (Tropic.Step.cmp_link _ q16 _ _ (Tropic.Step.cost_ub _ _ q59) q54 :); have q70 := (fun (q62 : ¬Tropic.Cmp q7 q16 q12 q21) => have q65 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                (Tropic.spot_intro q7 q26 4 q21 21 rfl rfl) q62 :); have q66 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 13)) q64 (Tropic.Pack.spot (Nat.pow 21 4)) q65 :);
                                                have q67 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q26 _ q12 _ (Tropic.Lin.rzNeg _ _ _ q28)) _ q66 :); (Tropic.Lin.finish q7 q26 false q12 false (Tropic.Pack.spot (Nat.pow 21 1))
                                                (Tropic.spot_intro q7 q26 1 q12 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.spot (Nat.pow 21 13)))
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 13)) (Tropic.Pack.spot (Nat.pow 21 4)))) q67 0 q68 q63 :) :);
                                                have q71 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q70) q63 :); have q79 := (fun (q33 : Tropic.Promo q7 true q21 q4) => have q72 := (Tropic.Step.cmp_link _ q16 _ _
                                                (Tropic.Step.promo_cmp _ _ _ _ q33) q71 :); have q73 := (Tropic.Mag.weak _ _ _ q16 _ _ (Tropic.spot_intro q7 q26 9 q4 21 rfl rfl) _ _ (Tropic.spot_intro q7 q26 8 q17 21 rfl rfl)
                                                (Tropic.Step.cost_lb q7 q4) q72 (Tropic.Mag.rootMark q7 q16) :); have q74 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q61 _ q73) _ (@Tropic.Mag.plus q7 q26 q16 _
                                                (@Tropic.Mag.weak q7 q26 q16 q16 q18 _ (Tropic.spot_intro q7 q26 0 q18 21 rfl rfl) q12 _ (Tropic.spot_intro q7 q26 1 q12 21 rfl rfl) (Tropic.Step.cost_ub _ _ q59) q54
                                                (Tropic.Mag.rootMark q7 q16)) _ (@Tropic.Mag.plus q7 q26 q16 _ (@Tropic.Mag.weak q7 q26 q16 q16 q12 _ (Tropic.spot_intro q7 q26 1 q12 21 rfl rfl) q21 _
                                                (Tropic.spot_intro q7 q26 4 q21 21 rfl rfl) (Classical.byContradiction q70) q63 (Tropic.Mag.rootMark q7 q16)) _ (@Tropic.Mag.weak q7 q26 q16 q16 q21 _
                                                (Tropic.spot_intro q7 q26 4 q21 21 rfl rfl) q4 _ (Tropic.spot_intro q7 q26 9 q4 21 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q33) q71 (Tropic.Mag.rootMark q7 q16)))) :);
                                                have q75 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q26 0 q18 21 rfl rfl) _ q74 (@Tropic.checked q7 q26 _ 21 rfl rfl) :); have q76 := (Tropic.Mag.marked _ _ _ _ _
                                                (Tropic.spot_intro q7 q26 0 q18 21 rfl rfl) q75 :); have q77 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q16 _ q37) _ q76 :); have q78 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                (Tropic.spot_intro q7 q26 6 q8 21 rfl rfl) _ _ (Tropic.spot_intro q7 q26 0 q18 21 rfl rfl) q59 q10 _ q77 (@Tropic.checked q7 q26 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q78 :) :);
                                                have q80 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q26 9 q4 21 rfl rfl) q79 :); have q83 := (fun (q81 : ¬Tropic.Good q7 false false q23) => Tropic.Step.cmp_link _ _ _ _
                                                (Classical.byContradiction q70) q63 (Tropic.Op.maxComp q7 q4 q20 q81) :); have q84 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q83) :);
                                                have q85 := (Tropic.Lin.ofGood _ _ _ q21 _ _ _ (Tropic.spot_intro q7 q26 14 q23 21 rfl rfl) q84 :); have q86 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 21 9))) q80 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 14))) q85 :); have q90 := (fun (q87 : Tropic.Good q7 true true q21) => have q88 := (Tropic.Step.sign_zero _ q21
                                                (Tropic.Op.maxY q7 q4 q20) q87 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q70) q63 q88 :) :); (Tropic.Lin.finish q7 q26 true q21 true (Tropic.Pack.spot (Nat.pow 21 4))
                                                (@Tropic.spot_intro q7 _ 4 _ 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 14)) (Tropic.Pack.spot
                                                (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.spot
                                                (Nat.pow 21 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))))) (Tropic.Pack.spot (Nat.pow 21 13))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9)))
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 14))))) (Tropic.Lin.plus _ _ _ _ _ q32 _ q86) 0 (@Tropic.checked q7 q26 _ 21 rfl rfl) q90 :) :); have q93 := (Tropic.Mag.weak _ _ _ q16 _ _
                                                (Tropic.spot_intro q7 q26 8 q17 21 rfl rfl) _ _ (Tropic.spot_intro q7 q26 9 q4 21 rfl rfl) (Tropic.Step.cost_ub _ _ q92) q41 (Tropic.Mag.twoMark q7 q3) :);
                                                have q122 := (Tropic.Step.cmp_link _ q16 _ _ (Tropic.Step.cost_ub _ _ q92) q41 :); have q186 := (fun (q116 : Tropic.Cmp q7 q16 q4 q23) => have q123 := (Tropic.Op.maxComp q7 q4 q20
                                                (Tropic.Step.cmp_link _ _ _ _ q116 q122) :); have q129 := (fun (q120 : ¬Tropic.Good q7 false false q12) => have q124 := (fun (q121 : Tropic.Cmp q7 q16 q12 q21) =>
                                                Tropic.Step.cmp_link _ _ _ _ q121 q120 q123 :); have q125 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q26 4 q21 21 rfl rfl) q124 :);
                                                have q126 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 13)) q64 (Tropic.Pack.spot (Nat.pow 21 4)) q125 :); have q127 := (Tropic.Lin.plus _ _ _ _ _
                                                (@Tropic.Lin.ofZero q7 q26 _ q12 _ (Tropic.Lin.rzNeg _ _ _ q28)) _ q126 :); (Tropic.Lin.finish q7 q26 false q12 false (Tropic.Pack.spot (Nat.pow 21 1))
                                                (Tropic.spot_intro q7 q26 1 q12 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.spot (Nat.pow 21 13)))
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 13)) (Tropic.Pack.spot (Nat.pow 21 4)))) q127 0 q68 q120 :) :); have q131 := (fun
                                                (q119 : ¬Tropic.Cmp q7 q16 q18 q8) => Tropic.Step.cmp_link _ q16 _ _ (Tropic.Step.cost_ub _ _ q119) q54 (Classical.byContradiction q129) :); have q132 := (Tropic.Mag.weak _ _ _ _ _ _
                                                (Tropic.spot_intro q7 q26 0 q18 21 rfl rfl) _ _ (Tropic.spot_intro q7 q26 6 q8 21 rfl rfl) (Classical.byContradiction q131) q54 (Tropic.Mag.twoMark q7 q25) :);
                                                have q133 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q26 0 q18 21 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q51 _ q132) (@Tropic.checked q7 q26 _ 21 rfl rfl) :); have q136 := (fun
                                                (q118 : Tropic.Cmp q7 q12 precision q8) => have q134 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q26 7 precision 21 rfl rfl) _ _ (Tropic.spot_intro q7 q26 6 q8 21 rfl rfl) q118
                                                (Tropic.Step.cmp_z _ _ _ _ q50) q133 :); have q135 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q26 6 q8 21 rfl rfl) _ _ (Tropic.spot_intro q7 q26 7 precision 21 rfl rfl)
                                                (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@guard S G r hr l ω hw))) q10 _ q134 (@Tropic.checked q7 q26 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q135 :) :); have q137 := (@Iff.mpr _
                                                (¬Tropic.Cmp q7 q12 precision q8) (Iff.refl (¬Grow q12 precision 1)) q136 :); have q139 := (fun (q117 : ¬Tropic.Cmp q7 q4 ceiling q8) => have q138 := (@And.intro (Thin q4)
                                                (Much q12 1 precision) (@Iff.mpr _ _ (Iff.refl (¬Grow q4 ceiling 1)) q117) q137 :); (q1 q138 :) :); have q156 := (fun (q148 : Tropic.Promo q7 false q23 q2) =>
                                                have q149 := (Tropic.Step.cmp_link _ q16 _ _ (Tropic.Step.promo_cmp _ _ _ _ q148) (Tropic.Step.cmp_link _ _ _ _ q116 q122) :); have q150 := (Tropic.Mag.weak _ _ _ q16 _ _
                                                (Tropic.spot_intro q7 q26 16 q2 21 rfl rfl) _ _ q112 (Tropic.Step.cost_lb q7 q2) q149 (Tropic.Mag.twoMark q7 q2) :); have q151 := (Tropic.Mag.plus _ _ _ _ q150 _ (@Tropic.Mag.plus q7 q26 q2 _
                                                (@Tropic.Mag.weak q7 q26 q2 q16 q4 _ (Tropic.spot_intro q7 q26 9 q4 21 rfl rfl) q23 _ (Tropic.spot_intro q7 q26 14 q23 21 rfl rfl) q116 q122 (Tropic.Mag.twoMark q7 q2)) _
                                                (@Tropic.Mag.weak q7 q26 q2 q16 q23 _ (Tropic.spot_intro q7 q26 14 q23 21 rfl rfl) q2 _ (Tropic.spot_intro q7 q26 16 q2 21 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q148)
                                                (Tropic.Step.cmp_link _ _ _ _ q116 q122) (Tropic.Mag.twoMark q7 q2))) :); have q152 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q26 q2 _ (@Tropic.Mag.weak q7 q26 q2 q16 q17 _
                                                (Tropic.spot_intro q7 q26 8 q17 21 rfl rfl) q4 _ (Tropic.spot_intro q7 q26 9 q4 21 rfl rfl) (Tropic.Step.cost_ub _ _ q92) q41 (Tropic.Mag.twoMark q7 q2)) _
                                                (@Tropic.Mag.marked q7 q26 q2 q2 _ q112 (@Tropic.Mag.rootMark q7 q2))) _ q151 :); have q153 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q26 8 q17 21 rfl rfl) _ q152
                                                (@Tropic.checked q7 q26 _ 21 rfl rfl) :); have q154 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q26 12 ceiling 21 rfl rfl) _ _ (Tropic.spot_intro q7 q26 6 q8 21 rfl rfl)
                                                (Classical.byContradiction q139) (Tropic.Step.cmp_z _ _ _ _ q14) q153 :); have q155 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q26 6 q8 21 rfl rfl) _ _
                                                (Tropic.spot_intro q7 q26 12 ceiling 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@guard S G r hr l ω hw))) q10 _ q154 (@Tropic.checked q7 q26 _ 21 rfl rfl) :);
                                                (Tropic.Mag.finish _ _ q155 :) :); have q157 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q26 16 q2 21 rfl rfl) q156 :); have q158 := (Tropic.Lin.plus _ _ _ _ _
                                                (Tropic.Lin.ofZero _ _ true q23 _ q147) (Tropic.Pack.spot (Nat.pow 21 16)) q157 :); have q159 := (Tropic.Lin.ofGood _ _ _ q23 _ _ _ (Tropic.spot_intro q7 q26 4 q21 21 rfl rfl)
                                                (Tropic.Step.of_zero _ q21 true q123) :); have q166 := (fun (q164 : Tropic.Good q7 true true q23) => have q165 := (Tropic.Step.sign_zero _ q23 (Tropic.Op.maxX q7 q4 q20) q164 :);
                                                (Tropic.Step.cmp_link _ _ _ _ q116 q122 q165 :) :); have q168 := (fun (q146 : ¬Tropic.Cmp q7 q16 q23 q24) => have q160 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                (Tropic.spot_intro q7 q26 15 q24 21 rfl rfl) q146 :); have q162 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 15))) q160 (Tropic.Pack.spot
                                                (Nat.pow 21 5)) q161 :); have q163 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))) q159 _ q162 :); (Tropic.Lin.finish q7 q26 true q23 true (Tropic.Pack.spot
                                                (Nat.pow 21 14)) (Tropic.spot_intro q7 q26 14 q23 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 21 16)) (Tropic.Pack.spot (Nat.pow 21 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 21 14)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.spot (Nat.pow 21 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 21 15)) (Tropic.Pack.spot (Nat.pow 21 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3)))))))) (Tropic.Pack.spot (Nat.pow 21 16))) (Tropic.Pack.plus
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 15))) (Tropic.Pack.spot (Nat.pow 21 5)))))
                                                (Tropic.Lin.plus _ _ _ _ _ q158 _ q163) 0 (@Tropic.checked q7 q26 _ 21 rfl rfl) q166 :) :); have q169 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q168)
                                                (Tropic.Step.cmp_link _ _ _ _ q116 q122) :); have q170 := (Tropic.Step.of_zero _ q22 true (Tropic.Op.maxComp q7 q3 q20 q169) :); have q171 := (Tropic.Lin.ofGood _ _ _ q24 _ _ _
                                                (Tropic.spot_intro q7 q26 5 q22 21 rfl rfl) q170 :); have q176 := (fun (q173 : Tropic.Good q7 true true q24) => have q174 := (Tropic.Step.sign_zero _ q24 (Tropic.Op.maxX q7 q3 q20) q173 :);
                                                (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q168) (Tropic.Step.cmp_link _ _ _ _ q116 q122) q174 :) :); have q178 := (fun (q140 : ¬Tropic.Promo q7 false q24 q3) =>
                                                have q145 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q26 11 q3 21 rfl rfl) q140 :); have q172 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 11)) q145
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))) q171 :); (Tropic.Lin.finish q7 q26 true q24 true (Tropic.Pack.spot (Nat.pow 21 15)) (Tropic.spot_intro q7 q26 15 q24 21 rfl rfl)
                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 15)) (Tropic.Pack.spot (Nat.pow 21 11)))
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 13))) (Tropic.Pack.swap
                                                (Tropic.Pack.spot (Nat.pow 21 3))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 11)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 21 5))))) (Tropic.Lin.plus _ _ _ _ _ q144 _ q172) 0 (@Tropic.checked q7 q26 _ 21 rfl rfl) q176 :) :); have q179 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q178) :);
                                                have q180 := (Tropic.Mag.weak _ _ _ q16 _ _ (Tropic.spot_intro q7 q26 11 q3 21 rfl rfl) _ _ q94 (Tropic.Step.cost_lb q7 q3) (Tropic.Step.cmp_link _ q16 _ _ q179 q169)
                                                (Tropic.Mag.twoMark q7 q3) :); have q181 := (Tropic.Mag.plus _ _ _ _ q93 _ (Tropic.Mag.plus _ _ _ _ q95 _ q180) :); have q182 := (Tropic.Mag.plus _ _ _ _ q181 _ (@Tropic.Mag.plus q7 q26 q3 _
                                                (@Tropic.Mag.weak q7 q26 q3 q16 q4 _ (Tropic.spot_intro q7 q26 9 q4 21 rfl rfl) q23 _ (Tropic.spot_intro q7 q26 14 q23 21 rfl rfl) q116 q122 (Tropic.Mag.twoMark q7 q3)) _
                                                (@Tropic.Mag.plus q7 q26 q3 _ (@Tropic.Mag.weak q7 q26 q3 q16 q23 _ (Tropic.spot_intro q7 q26 14 q23 21 rfl rfl) q24 _ (Tropic.spot_intro q7 q26 15 q24 21 rfl rfl)
                                                (Classical.byContradiction q168) (Tropic.Step.cmp_link _ _ _ _ q116 q122) (Tropic.Mag.twoMark q7 q3)) _ (@Tropic.Mag.weak q7 q26 q3 q16 q24 _ (Tropic.spot_intro q7 q26 15 q24 21 rfl rfl) q3 _
                                                (Tropic.spot_intro q7 q26 11 q3 21 rfl rfl) q179 q169 (Tropic.Mag.twoMark q7 q3)))) :); have q183 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q26 8 q17 21 rfl rfl) _ q182
                                                (@Tropic.checked q7 q26 _ 21 rfl rfl) :); have q184 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q26 12 ceiling 21 rfl rfl) _ _ (Tropic.spot_intro q7 q26 6 q8 21 rfl rfl)
                                                (Classical.byContradiction q139) (Tropic.Step.cmp_z _ _ _ _ q14) q183 :); have q185 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q26 6 q8 21 rfl rfl) _ _
                                                (Tropic.spot_intro q7 q26 12 ceiling 21 rfl rfl) q14 q10 _ q184 (@Tropic.checked q7 q26 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q185 :) :);
                                                have q187 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q26 14 q23 21 rfl rfl) q186 :); have q191 := (fun (q113 : ¬Tropic.Cmp q7 q16 q4 q21) =>
                                                have q188 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q26 4 q21 21 rfl rfl) q113 :); have q189 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 14)) q187
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))) q188 :); (Tropic.Lin.finish q7 q26 false q4 true (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.spot_intro q7 q26 9 q4 21 rfl rfl)
                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 14)) (Tropic.Pack.spot (Nat.pow 21 9)))
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.spot (Nat.pow 21 13))) (Tropic.Pack.swap
                                                (Tropic.Pack.spot (Nat.pow 21 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 14)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 21 4))))) (Tropic.Lin.plus _ _ _ _ _ q115 _ q189) 0 (@Tropic.checked q7 q26 _ 21 rfl rfl) q122 :) :); have q192 := (Tropic.Step.cmp_link _ _ _ _
                                                (Classical.byContradiction q191) q122 :); have q215 := (fun (q212 : Tropic.Good q7 true true q21) => have q213 := (Tropic.Step.sign_zero _ q21 (Tropic.Op.maxY q7 q4 q20) q212 :);
                                                (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q191) q122 q213 :) :); have q217 := (fun (q211 : ¬Tropic.Promo q7 true q21 q12) => Tropic.Lin.finish q7 q26 true q21 true
                                                (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.spot_intro q7 q26 4 q21 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4))
                                                (Tropic.Pack.spot (Nat.pow 21 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 13)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 21 1))))) (@Tropic.Lin.plus q7 q26 _ q21 _ (@Tropic.Lin.ofZero q7 q26 _ q21 _ (Tropic.Lin.rzNeg _ _ _ q28)) _ (@Tropic.Lin.plus q7 q26 _ q21 _ q31 _
                                                (@Tropic.Lin.ofNotPromo q7 q26 q21 _ q12 _ (Tropic.spot_intro q7 q26 1 q12 21 rfl rfl) q211))) 0 (@Tropic.checked q7 q26 _ 21 rfl rfl) q215 :); have q218 := (Tropic.Step.promo_cmp _ _ _ _
                                                (Classical.byContradiction q217) :); have q223 := (fun (q210 : ¬Tropic.Cmp q7 q16 q12 q21) => have q219 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                (Tropic.spot_intro q7 q26 4 q21 21 rfl rfl) q210 :); have q220 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 13)) q64 (Tropic.Pack.spot (Nat.pow 21 4)) q219 :);
                                                have q221 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q26 _ q12 _ (Tropic.Lin.rzNeg _ _ _ q28)) _ q220 :); (Tropic.Lin.finish q7 q26 false q12 false (Tropic.Pack.spot (Nat.pow 21 1))
                                                (Tropic.spot_intro q7 q26 1 q12 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.spot (Nat.pow 21 13)))
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 13)) (Tropic.Pack.spot (Nat.pow 21 4)))) q221 0 q68
                                                (Tropic.Step.cmp_link _ q16 _ _ q218 q192) :) :); have q224 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q26 1 q12 21 rfl rfl) _ _ (Tropic.spot_intro q7 q26 4 q21 21 rfl rfl)
                                                (Classical.byContradiction q223) (Tropic.Step.cmp_link _ q16 _ _ q218 q192) (Tropic.Mag.twoMark q7 q25) :); have q239 := (fun (q106 : Tropic.Promo q7 true q21 q2) =>
                                                have q193 := (Tropic.Step.cmp_link _ q16 _ _ (Tropic.Step.promo_cmp _ _ _ _ q106) q192 :); have q194 := (Tropic.Mag.weak _ _ _ q16 _ _ (Tropic.spot_intro q7 q26 16 q2 21 rfl rfl) _ _ q112
                                                (Tropic.Step.cost_lb q7 q2) q193 (Tropic.Mag.twoMark q7 q2) :); have q195 := (Tropic.Mag.plus _ _ _ _ q194 _ (@Tropic.Mag.plus q7 q26 q2 _ (@Tropic.Mag.weak q7 q26 q2 q16 q21 _
                                                (Tropic.spot_intro q7 q26 4 q21 21 rfl rfl) q2 _ (Tropic.spot_intro q7 q26 16 q2 21 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q106) q192 (Tropic.Mag.twoMark q7 q2)) _
                                                (@Tropic.Mag.weak q7 q26 q2 q16 q4 _ (Tropic.spot_intro q7 q26 9 q4 21 rfl rfl) q21 _ (Tropic.spot_intro q7 q26 4 q21 21 rfl rfl) (Classical.byContradiction q191) q122
                                                (Tropic.Mag.twoMark q7 q2))) :); have q196 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q26 q2 _ (@Tropic.Mag.weak q7 q26 q2 q16 q17 _ (Tropic.spot_intro q7 q26 8 q17 21 rfl rfl) q4 _
                                                (Tropic.spot_intro q7 q26 9 q4 21 rfl rfl) (Tropic.Step.cost_ub _ _ q92) q41 (Tropic.Mag.twoMark q7 q2)) _ (@Tropic.Mag.marked q7 q26 q2 q2 _ (@Tropic.spot_intro q7 q26 17 _ 21 rfl rfl)
                                                (@Tropic.Mag.rootMark q7 q2))) _ q195 :); have q197 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q26 8 q17 21 rfl rfl) _ q196 (@Tropic.checked q7 q26 _ 21 rfl rfl) :);
                                                have q200 := (fun (q111 : Tropic.Cmp q7 q4 ceiling q8) => have q198 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q26 12 ceiling 21 rfl rfl) _ _
                                                (Tropic.spot_intro q7 q26 6 q8 21 rfl rfl) q111 (Tropic.Step.cmp_z _ _ _ _ q14) q197 :); have q199 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q26 6 q8 21 rfl rfl) _ _
                                                (Tropic.spot_intro q7 q26 12 ceiling 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@guard S G r hr l ω hw))) q10 _ q198 (@Tropic.checked q7 q26 _ 21 rfl rfl) :);
                                                (Tropic.Mag.finish _ _ q199 :) :); have q201 := (@Iff.mpr _ (¬Tropic.Cmp q7 q4 ceiling q8) (Iff.refl (¬Grow q4 ceiling 1)) q200 :); have q203 := (fun
                                                (q110 : ¬Tropic.Cmp q7 q12 precision q8) => have q202 := (@And.intro (Thin q4) (Much q12 1 precision) q201 (@Iff.mpr _ _ (Iff.refl (¬Grow q12 precision 1)) q110) :); (q1 q202 :) :);
                                                have q207 := (fun (q204 : Tropic.Cmp q7 q16 q18 q8) => have q205 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q26 7 precision 21 rfl rfl) _ _
                                                (Tropic.spot_intro q7 q26 6 q8 21 rfl rfl) (Classical.byContradiction q203) (Tropic.Step.cmp_z _ _ _ _ q50) (@Tropic.Mag.forceMark q7 q26 q25 q12 _
                                                (Tropic.spot_intro q7 q26 0 q18 21 rfl rfl) _ (@Tropic.Mag.plus q7 q26 q25 _ q51 _ (@Tropic.Mag.weak q7 q26 q25 q16 q18 _ (Tropic.spot_intro q7 q26 0 q18 21 rfl rfl) q8 _
                                                (Tropic.spot_intro q7 q26 6 q8 21 rfl rfl) q204 q54 (Tropic.Mag.twoMark q7 q25))) (@Tropic.checked q7 q26 _ 21 rfl rfl)) :); have q206 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                (Tropic.spot_intro q7 q26 6 q8 21 rfl rfl) _ _ (Tropic.spot_intro q7 q26 7 precision 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@guard S G r hr l ω hw))) q10 _ q205
                                                (@Tropic.checked q7 q26 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q206 :) :); have q208 := (Tropic.Mag.weak _ _ _ q16 _ _ (Tropic.spot_intro q7 q26 0 q18 21 rfl rfl) _ _
                                                (Tropic.spot_intro q7 q26 1 q12 21 rfl rfl) (Tropic.Step.cost_ub _ _ q207) q54 (Tropic.Mag.twoMark q7 q25) :); have q231 := (fun (q109 : Tropic.Cmp q7 q16 q21 q25) =>
                                                have q225 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q26 4 q21 21 rfl rfl) _ _ (Tropic.spot_intro q7 q26 19 q25 21 rfl rfl) q109 q192 (Tropic.Mag.twoMark q7 q25) :);
                                                have q226 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 q26 q25 q16 q25 _ (Tropic.spot_intro q7 q26 19 q25 21 rfl rfl) _ _ (@Tropic.spot_intro q7 q26 18 _ 21 rfl rfl)
                                                (@Tropic.Step.cost_lb q7 q25) (@Tropic.Step.cmp_link q7 q16 q21 q25 q109 q192) (Tropic.Mag.twoMark q7 q25)) _ (Tropic.Mag.plus _ _ _ _ q224 _ q225) :); have q227 := (Tropic.Mag.plus _ _ _ _
                                                (Tropic.Mag.plus _ _ _ _ q208 _ q209) _ q226 :); have q228 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q26 0 q18 21 rfl rfl) _ q227 (@Tropic.checked q7 q26 _ 21 rfl rfl) :);
                                                have q229 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q26 7 precision 21 rfl rfl) _ _ (Tropic.spot_intro q7 q26 6 q8 21 rfl rfl) (Classical.byContradiction q203)
                                                (Tropic.Step.cmp_z _ _ _ _ q50) q228 :); have q230 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q26 6 q8 21 rfl rfl) _ _ (Tropic.spot_intro q7 q26 7 precision 21 rfl rfl)
                                                (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@guard S G r hr l ω hw))) q10 _ q229 (@Tropic.checked q7 q26 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q230 :) :); have q234 := (fun
                                                (q108 : Tropic.Promo q7 true q2 q25) => have q232 := (Tropic.Step.cmp_link _ q16 _ _ (Tropic.Step.promo_cmp _ _ _ _ q108) q193 :); have q233 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                (Tropic.spot_intro q7 q26 19 q25 21 rfl rfl) _ _ (Tropic.spot_intro q7 q26 4 q21 21 rfl rfl) q231 q232 _ (@Tropic.Mag.plus q7 q26 q16 _ (@Tropic.Mag.weak q7 q26 q16 q16 q21 _
                                                (Tropic.spot_intro q7 q26 4 q21 21 rfl rfl) q2 _ (Tropic.spot_intro q7 q26 16 q2 21 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q106) q192 (Tropic.Mag.rootMark q7 q16)) _
                                                (@Tropic.Mag.weak q7 q26 q16 q16 q2 _ (Tropic.spot_intro q7 q26 16 q2 21 rfl rfl) q25 _ (Tropic.spot_intro q7 q26 19 q25 21 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q108) q193
                                                (Tropic.Mag.rootMark q7 q16))) (@Tropic.checked q7 q26 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q233 :) :); have q235 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                (Tropic.spot_intro q7 q26 19 q25 21 rfl rfl) q234 :); have q237 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 19))) q235 (Tropic.Pack.spot
                                                (Nat.pow 21 20)) q236 :); (Tropic.Lin.finish q7 q26 true q2 true (Tropic.Pack.spot (Nat.pow 21 16)) (Tropic.spot_intro q7 q26 16 q2 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 20)) (Tropic.Pack.spot (Nat.pow 21 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 19))))) (Tropic.Pack.plus
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 19))) (Tropic.Pack.spot (Nat.pow 21 20)))) (Tropic.Lin.plus _ _ _ _ _ q107 _ q237) 0 (@Tropic.checked q7 q26 _ 21 rfl rfl)
                                                (Tropic.Step.promo_sign _ _ _ _ q106) :) :); have q240 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q26 16 q2 21 rfl rfl) q239 :); have q241 := (Tropic.Lin.plus _ _ _ _ _
                                                (Tropic.Lin.ofZero _ _ true q21 _ q105) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 16))) q240 :); have q244 := (fun (q242 : ¬Tropic.Good q7 false false q23) =>
                                                Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q191) q122 (Tropic.Op.maxComp q7 q4 q20 q242) :); have q245 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q244) :);
                                                have q246 := (Tropic.Lin.ofGood _ _ _ q21 _ _ _ (Tropic.spot_intro q7 q26 14 q23 21 rfl rfl) q245 :); have q252 := (fun (q103 : ¬Tropic.Cmp q7 q16 q21 q22) =>
                                                have q248 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q26 5 q22 21 rfl rfl) q103 :); have q249 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 15)) q247
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))) q248 :); have q250 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 14))) q246 _ q249 :);
                                                (Tropic.Lin.finish q7 q26 true q21 true (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.spot_intro q7 q26 4 q21 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 16)) (Tropic.Pack.spot (Nat.pow 21 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9)))) (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 14)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.spot (Nat.pow 21 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1))))) (Tropic.Pack.plus
                                                (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 15)) (Tropic.Pack.spot (Nat.pow 21 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3)))))
                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))))))) (Tropic.Pack.swap
                                                (Tropic.Pack.spot (Nat.pow 21 16)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 14))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 15)) (Tropic.Pack.swap
                                                (Tropic.Pack.spot (Nat.pow 21 5)))))) (Tropic.Lin.plus _ _ _ _ _ q241 _ q250) 0 (@Tropic.checked q7 q26 _ 21 rfl rfl) q215 :) :); have q254 := (fun (q102 : ¬Tropic.Good q7 false false q24) =>
                                                Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q252) q192 (Tropic.Op.maxComp q7 q3 q20 q102) :); have q255 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q254) :);
                                                have q256 := (Tropic.Lin.ofGood _ _ _ q22 _ _ _ (Tropic.spot_intro q7 q26 15 q24 21 rfl rfl) q255 :); have q261 := (fun (q258 : Tropic.Good q7 true true q22) =>
                                                have q259 := (Tropic.Step.sign_zero _ q22 (Tropic.Op.maxY q7 q3 q20) q258 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q252) q192 q259 :) :); have q263 := (fun
                                                (q96 : ¬Tropic.Promo q7 true q22 q3) => have q101 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q26 11 q3 21 rfl rfl) q96 :); have q257 := (Tropic.Lin.plus _ _ _ _
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11))) q101 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 15))) q256 :); (Tropic.Lin.finish q7 q26 true q22 true (Tropic.Pack.spot
                                                (Nat.pow 21 5)) (Tropic.spot_intro q7 q26 5 q22 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 15))
                                                (Tropic.Pack.spot (Nat.pow 21 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5))
                                                (Tropic.Pack.spot (Nat.pow 21 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3)))))) (Tropic.Pack.spot (Nat.pow 21 13))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 21 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 15))))) (Tropic.Lin.plus _ _ _ _ _ q100 _ q257) 0 (@Tropic.checked q7 q26 _ 21 rfl rfl) q261 :) :);
                                                have q264 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q263) :); have q265 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q252) q192 :);
                                                have q266 := (Tropic.Mag.weak _ _ _ q16 _ _ (Tropic.spot_intro q7 q26 11 q3 21 rfl rfl) _ _ q94 (Tropic.Step.cost_lb q7 q3) (Tropic.Step.cmp_link _ q16 _ _ q264 q265)
                                                (Tropic.Mag.twoMark q7 q3) :); have q267 := (Tropic.Mag.plus _ _ _ _ q93 _ (Tropic.Mag.plus _ _ _ _ q95 _ q266) :); have q268 := (Tropic.Mag.plus _ _ _ _ q267 _ (@Tropic.Mag.plus q7 q26 q3 _
                                                (@Tropic.Mag.weak q7 q26 q3 q16 q21 _ (Tropic.spot_intro q7 q26 4 q21 21 rfl rfl) q22 _ (Tropic.spot_intro q7 q26 5 q22 21 rfl rfl) (Classical.byContradiction q252) q192
                                                (Tropic.Mag.twoMark q7 q3)) _ (@Tropic.Mag.plus q7 q26 q3 _ (@Tropic.Mag.weak q7 q26 q3 q16 q4 _ (Tropic.spot_intro q7 q26 9 q4 21 rfl rfl) q21 _ (Tropic.spot_intro q7 q26 4 q21 21 rfl rfl)
                                                (Classical.byContradiction q191) q122 (Tropic.Mag.twoMark q7 q3)) _ (@Tropic.Mag.weak q7 q26 q3 q16 q22 _ (Tropic.spot_intro q7 q26 5 q22 21 rfl rfl) q3 _
                                                (Tropic.spot_intro q7 q26 11 q3 21 rfl rfl) q264 q265 (Tropic.Mag.twoMark q7 q3)))) :); have q269 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q7 _ 8 _ 21 rfl rfl) _ q268
                                                (@Tropic.checked q7 q26 _ 21 rfl rfl) :); have q273 := (fun (q13 : Tropic.Cmp q7 q4 ceiling q8) => have q270 := (Tropic.Mag.weak _ _ _ _ _ _
                                                (Tropic.spot_intro q7 q26 12 ceiling 21 rfl rfl) _ _ (Tropic.spot_intro q7 q26 6 q8 21 rfl rfl) q13 (Tropic.Step.cmp_z _ _ _ _ q14) q269 :); have q272 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                (Tropic.spot_intro q7 q26 6 q8 21 rfl rfl) _ _ (Tropic.spot_intro q7 q26 12 ceiling 21 rfl rfl) q14 q10 _ q270 q271 :); (Tropic.Mag.finish _ _ q272 :) :); have q274 := (@Iff.mpr _
                                                (¬Tropic.Cmp q7 q4 ceiling q8) (Iff.refl (¬Grow q4 ceiling 1)) q273 :); have q276 := (fun (q11 : ¬Tropic.Cmp q7 q12 precision q8) => have q275 := (@And.intro (Thin q4)
                                                (Much q12 1 precision) q274 (@Iff.mpr _ _ (Iff.refl (¬Grow q12 precision 1)) q11) :); (q1 q275 :) :); have q280 := (fun (q277 : Tropic.Cmp q7 q16 q18 q8) =>
                                                have q278 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q26 7 precision 21 rfl rfl) _ _ (Tropic.spot_intro q7 q26 6 q8 21 rfl rfl) (Classical.byContradiction q276)
                                                (Tropic.Step.cmp_z _ _ _ _ q50) (@Tropic.Mag.forceMark q7 q26 q25 q12 _ (Tropic.spot_intro q7 q26 0 q18 21 rfl rfl) _ (@Tropic.Mag.plus q7 q26 q25 _ q51 _
                                                (@Tropic.Mag.weak q7 q26 q25 q16 q18 _ (Tropic.spot_intro q7 q26 0 q18 21 rfl rfl) q8 _ (Tropic.spot_intro q7 q26 6 q8 21 rfl rfl) q277 q54 (Tropic.Mag.twoMark q7 q25)))
                                                (@Tropic.checked q7 q26 _ 21 rfl rfl)) :); have q279 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q26 6 q8 21 rfl rfl) _ _ (Tropic.spot_intro q7 q26 7 precision 21 rfl rfl)
                                                (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@guard S G r hr l ω hw))) q10 _ q278 (@Tropic.checked q7 q26 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q279 :) :);
                                                have q281 := (Tropic.Mag.weak _ _ _ q16 _ _ (Tropic.spot_intro q7 q26 0 q18 21 rfl rfl) _ _ (Tropic.spot_intro q7 q26 1 q12 21 rfl rfl) (Tropic.Step.cost_ub _ _ q280) q54
                                                (Tropic.Mag.twoMark q7 q19) :); have q288 := (fun (q283 : ¬Tropic.Promo q7 true q22 q19) => have q285 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q26 3 q19 21 rfl rfl) q283 :);
                                                have q286 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 13)) q99 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))) q285 :); (Tropic.Lin.finish q7 q26 true q22 true
                                                (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.spot_intro q7 q26 5 q22 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5))
                                                (Tropic.Pack.spot (Nat.pow 21 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 13)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 21 3))))) (Tropic.Lin.plus _ _ _ _ _ q284 _ q286) 0 (@Tropic.checked q7 q26 _ 21 rfl rfl) q261 :) :); have q289 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q288) :);
                                                have q290 := (Tropic.Mag.weak _ _ _ q16 _ _ (Tropic.spot_intro q7 q26 3 q19 21 rfl rfl) _ _ (@Tropic.spot_intro q7 q26 2 _ 21 rfl rfl) (Tropic.Step.cost_lb q7 q19)
                                                (Tropic.Step.cmp_link _ q16 _ _ q289 q265) (Tropic.Mag.twoMark q7 q19) :); have q291 := (Tropic.Mag.plus _ _ _ _ q281 _ (Tropic.Mag.plus _ _ _ _ q282 _ q290) :);
                                                have q292 := (Tropic.Mag.plus _ _ _ _ q291 _ (@Tropic.Mag.plus q7 q26 q19 _ (@Tropic.Mag.weak q7 q26 q19 q16 q12 _ (Tropic.spot_intro q7 q26 1 q12 21 rfl rfl) q21 _
                                                (Tropic.spot_intro q7 q26 4 q21 21 rfl rfl) (Classical.byContradiction q223) (Tropic.Step.cmp_link _ q16 _ _ q218 q192) (Tropic.Mag.twoMark q7 q19)) _ (@Tropic.Mag.plus q7 q26 q19 _
                                                (@Tropic.Mag.weak q7 q26 q19 q16 q21 _ (Tropic.spot_intro q7 q26 4 q21 21 rfl rfl) q22 _ (Tropic.spot_intro q7 q26 5 q22 21 rfl rfl) (Classical.byContradiction q252) q192
                                                (Tropic.Mag.twoMark q7 q19)) _ (@Tropic.Mag.weak q7 q26 q19 q16 q22 _ (Tropic.spot_intro q7 q26 5 q22 21 rfl rfl) q19 _ (Tropic.spot_intro q7 q26 3 q19 21 rfl rfl) q289 q265
                                                (Tropic.Mag.twoMark q7 q19)))) :); have q293 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q26 0 q18 21 rfl rfl) _ q292 (@Tropic.checked q7 q26 _ 21 rfl rfl) :);
                                                have q294 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q26 7 precision 21 rfl rfl) _ _ (Tropic.spot_intro q7 q26 6 q8 21 rfl rfl) (Classical.byContradiction q276)
                                                (Tropic.Step.cmp_z _ _ _ _ q50) q293 :); have q296 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q26 6 q8 21 rfl rfl) _ _
                                                (Tropic.spot_intro q7 q26 7 precision 21 rfl rfl) q50 q10 _ q294 q295 :); (Tropic.Mag.finish _ _ q296 :)
                                              exact Classical.byContradiction q297)
  const h w := by rw [Observer.eval_add,hr.const h w,hs.const h w,Arr.add_apply]

theorem Safe.smul (hr : Safe S G r) {a : ℝˢ} (nn : 0 ≤ a) (ha : Low G → Guarded a) :
    Safe S G (a • r) where
  guard l ω hw := by rw [Observer.eval_smul]; (set_option backward.isDefEq.respectTransparency false in
                                               let q2 := ω.eval r
                                               let q3 := a * q2
                                               have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                               let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                               let q6 := max q2 0
                                               let q7 := Tropic.Step.cost q5 q3
                                               let q8 := Tropic.Step.one q5
                                               let q9 := max q3 0
                                               let q10 := Tropic.Step.cost q5 q9
                                               let q11 := Tropic.Step.zero q5
                                               let q12 := Tropic.Op.sub q5 q9 q11
                                               let q13 := Tropic.Op.sub q5 q9 q3
                                               let q14 : (Tropic.Basis q5) := { base := 21, env := Tropic.fork q5 9 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q6 q2) fun h => q2) (Tropic.fork q5 2
                                                                                  (fun h => q6) (Tropic.fork q5 3 (fun h => q7) fun h => q8))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => ceiling) fun h => q10) (Tropic.fork q5 7 (fun h =>
                                                                                  precision) (Tropic.fork q5 8 (fun h => q12) fun h => q11)))) (Tropic.fork q5 14 (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => q9) fun h => q13)
                                                 (Tropic.fork q5 12 (fun h => q3) (Tropic.fork q5 13 (fun h => a) fun h => Tropic.Step.cost q5 q6))) (Tropic.fork q5 16 (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 (max a 0)) fun h =>
                                                 max a 0) (Tropic.fork q5 17 (fun h => Tropic.Step.cost q5 q2) (Tropic.fork q5 18 (fun h => Tropic.Step.cost q5 a) fun h => Tropic.Op.sub q5 (max a 0) a)))) }
                                               have q15 := Tropic.spot_intro q5 q14 0 (Tropic.Op.sub q5 q6 q2) 21 rfl rfl
                                               have q16 := Tropic.Lin.radd _ _ _ _ q15 _ _ (Tropic.spot_intro q5 q14 1 q2 21 rfl rfl) _ _ (Tropic.spot_intro q5 q14 2 q6 21 rfl rfl) (Tropic.Op.subRow q5 q6 q2)
                                               have q17 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzNeg _ _ _ q16)
                                               have q19 := @Iff.mp _ (¬Tropic.Cmp q5 (max a 0) precision q8) (@Iff.refl _) (And.right (ha l))
                                               have q22 := fun (q20 : Tropic.Good q5 false false q8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q20)
                                               have q25 := @Iff.mp _ (¬Tropic.Cmp q5 a ceiling q8) (Iff.refl (¬Grow a ceiling 1)) (@And.left _ _ (ha l))
                                               let q27 := Tropic.Step.two q5
                                               have q31 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q14 4 q8 21 rfl rfl)
                                               have q32 := Tropic.Mag.ofUnit _ _ q2 _ (Tropic.Mag.negUnit _ _ _ q31)
                                               have q35 := fun (q33 : Tropic.Good q5 false false q7) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q33)
                                               have q44 := Tropic.Mag.ofUnit _ _ q6 _ (Tropic.Mag.negUnit _ _ _ q31)
                                               have q47 := fun (q45 : Tropic.Good q5 false false q10) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q45)
                                               have q56 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q14 11 q13 21 rfl rfl) _ _ (Tropic.spot_intro q5 q14 12 q3 21 rfl rfl) _ _ (Tropic.spot_intro q5 q14 10 q9 21 rfl rfl)
                                                 (Tropic.Op.subRow q5 q9 q3)
                                               have q57 := Tropic.Lin.rzPlus _ _ _ q56 _ (@Tropic.Lin.rzNeg q5 q14 _ (@Tropic.Lin.radd q5 q14 q12 _ (Tropic.spot_intro q5 q14 8 q12 21 rfl rfl) q11 _
                                                 (@Tropic.spot_intro q5 q14 9 q11 21 rfl rfl) q9 _ (Tropic.spot_intro q5 q14 10 q9 21 rfl rfl) (@Tropic.Op.subRow q5 q9 q11)))
                                               have q58 := Tropic.Step.of_zero _ _ false (@Eq.refl (Obj.El (fixed ℝ)) q11)
                                               have q59 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q5 q14 9 q11 21 rfl rfl) q58
                                               have q60 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q57) (Tropic.Pack.spot (Nat.pow 21 9)) q59
                                               have q64 := Tropic.Lin.ofZero _ _ false q9 _ (@Tropic.Lin.rzNeg q5 q14 _ (@Tropic.Lin.radd q5 q14 q12 _ (Tropic.spot_intro q5 q14 8 q12 21 rfl rfl) q11 _
                                                 (Tropic.spot_intro q5 q14 9 q11 21 rfl rfl) q9 _ (Tropic.spot_intro q5 q14 10 q9 21 rfl rfl) (@Tropic.Op.subRow q5 q9 q11)))
                                               have q65 := Tropic.Lin.ofGood _ _ false q9 false _ _ (Tropic.spot_intro q5 q14 9 q11 21 rfl rfl) rfl
                                               have q95 := Tropic.spot_intro q5 q14 17 (Tropic.Step.cost q5 q2) 21 rfl rfl
                                               have q100 := Tropic.spot_intro q5 q14 18 (Tropic.Step.cost q5 a) 21 rfl rfl
                                               have q120 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (max a 0) q6)
                                               have q126 := Tropic.Lin.ofZero _ _ true a _ (@Tropic.Lin.rzNeg q5 q14 _ (@Tropic.Lin.radd q5 q14 _ _ (@Tropic.spot_intro q5 q14 19 _ 21 rfl rfl) a _
                                                 (Tropic.spot_intro q5 q14 13 a 21 rfl rfl) _ _ (Tropic.spot_intro q5 q14 16 (max a 0) 21 rfl rfl) (@Tropic.Op.subRow q5 _ a)))
                                               have q128 := Tropic.Lin.ofGood _ _ true a false _ _ (@Tropic.spot_intro q5 q14 19 _ 21 rfl rfl) (Tropic.Op.maxX q5 a q11)
                                               have q142 := Tropic.checked q5 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 9)))
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 8)))) (Tropic.Pack.swap (Tropic.Pack.times
                                                 (Tropic.Pack.spot (Nat.pow 21 10)) 1))) 21 rfl rfl
                                               have q173 := Tropic.Lin.ofGood _ _ true q2 false _ _ q15 (Tropic.Op.maxX q5 q2 q11)
                                               have q179 := Tropic.checked q5 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1)))
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))) (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.swap
                                                 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1))) 1))) 21 rfl rfl
                                               have q181 := fun (q1 : ¬Guarded q3) => have q90 := (fun (q26 : Tropic.Cmp q5 q27 q7 q8) => have q36 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 3 q7 21 rfl rfl) _ _
                                                 (Tropic.spot_intro q5 q14 4 q8 21 rfl rfl) q26 q35 (Tropic.Mag.twoMark q5 q2) :); have q37 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q14 3 q7 21 rfl rfl) _
                                                 (Tropic.Mag.plus _ _ _ _ q32 _ q36) (@Tropic.checked q5 q14 _ 21 rfl rfl) :); have q40 := (fun (q30 : Tropic.Cmp q5 q3 ceiling q8) => have q38 := (Tropic.Mag.weak _ _ _ _ _ _
                                                 (Tropic.spot_intro q5 q14 5 ceiling 21 rfl rfl) _ _ (Tropic.spot_intro q5 q14 4 q8 21 rfl rfl) q30 (Tropic.Step.cmp_z _ _ _ _ q25) q37 :); have q39 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                 (Tropic.spot_intro q5 q14 4 q8 21 rfl rfl) _ _ (Tropic.spot_intro q5 q14 5 ceiling 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@guard S G r hr l ω hw))) q22 _ q38
                                                 (@Tropic.checked q5 q14 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q39 :) :); have q41 := (@Iff.mpr _ (¬Tropic.Cmp q5 q3 ceiling q8) (Iff.refl (¬Grow q3 ceiling 1)) q40 :); have q43 := (fun
                                                 (q29 : ¬Tropic.Cmp q5 q9 precision q8) => have q42 := (@And.intro (Thin q3) (Much q9 1 precision) q41 (@Iff.mpr _ _ (@Iff.refl _) q29) :); (q1 q42 :) :); have q52 := (fun
                                                 (q28 : Tropic.Cmp q5 q27 q10 q8) => have q48 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 6 q10 21 rfl rfl) _ _ (Tropic.spot_intro q5 q14 4 q8 21 rfl rfl) q28 q47
                                                 (Tropic.Mag.twoMark q5 q6) :); have q49 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q14 6 q10 21 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q44 _ q48)
                                                 (@Tropic.checked q5 q14 _ 21 rfl rfl) :); have q50 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 7 precision 21 rfl rfl) _ _ (Tropic.spot_intro q5 q14 4 q8 21 rfl rfl)
                                                 (Classical.byContradiction q43) (Tropic.Step.cmp_z _ _ _ _ q19) q49 :); have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 4 q8 21 rfl rfl) _ _
                                                 (Tropic.spot_intro q5 q14 7 precision 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@guard S G r hr l ω hw))) q22 _ q50 (@Tropic.checked q5 q14 _ 21 rfl rfl) :);
                                                 (Tropic.Mag.finish _ _ q51 :) :); have q53 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q14 3 q7 21 rfl rfl) _ (@Tropic.Mag.plus q5 q14 q27 _ (@Tropic.Mag.ofUnit q5 q14 q27 _
                                                 (Tropic.Mag.negUnit _ _ _ q31)) _ (@Tropic.Mag.weak q5 q14 q27 q27 q7 _ (Tropic.spot_intro q5 q14 3 q7 21 rfl rfl) q8 _ (Tropic.spot_intro q5 q14 4 q8 21 rfl rfl) q26 q35
                                                 (@Tropic.Mag.rootMark q5 q27))) (@Tropic.checked q5 q14 _ 21 rfl rfl) :); have q54 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q5 q14 3 q7 21 rfl rfl) q53 :);
                                                 have q68 := (Tropic.Step.cmp_link _ q27 _ _ (Tropic.Step.cost_ub _ _ q52) q47 :); have q70 := (fun (q63 : ¬Tropic.Cmp q5 q27 q9 q12) => have q66 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                 (Tropic.spot_intro q5 q14 8 q12 21 rfl rfl) q63 :); have q67 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 9)) q65 (Tropic.Pack.spot (Nat.pow 21 8)) q66 :);
                                                 (Tropic.Lin.finish q5 q14 false q9 false (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.spot_intro q5 q14 10 q9 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9))
                                                 (Tropic.Pack.spot (Nat.pow 21 8)))) (Tropic.Lin.plus _ _ _ _ _ q64 _ q67) 0 (@Tropic.checked q5 q14 _ 21 rfl rfl) q68 :) :); have q72 := (fun (q62 : ¬Tropic.Good q5 false false q13) =>
                                                 Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q70) q68 (Tropic.Op.maxComp q5 q3 q11 q62) :); have q73 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q72) :);
                                                 have q74 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q5 q14 11 q13 21 rfl rfl) q73 :); have q79 := (fun (q76 : Tropic.Good q5 true true q12) =>
                                                 have q77 := (Tropic.Step.sign_zero _ q12 (Tropic.Op.maxY q5 q3 q11) q76 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q70) q68 q77 :) :); have q81 := (fun
                                                 (q55 : ¬Tropic.Promo q5 true q12 q3) => have q61 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q14 12 q3 21 rfl rfl) q55 :); have q75 := (Tropic.Lin.plus _ _ _ _
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 12))) q61 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11))) q74 :); (Tropic.Lin.finish q5 q14 true q12 true (Tropic.Pack.spot
                                                 (Nat.pow 21 8)) (Tropic.spot_intro q5 q14 8 q12 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 11))
                                                 (Tropic.Pack.spot (Nat.pow 21 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8))
                                                 (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10)))))) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 21 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11))))) (Tropic.Lin.plus _ _ _ _ _ q60 _ q75) 0 (@Tropic.checked q5 q14 _ 21 rfl rfl) q79 :) :);
                                                 have q82 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q81) :); have q83 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q70) q68 :);
                                                 have q84 := (Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q5 q14 12 q3 21 rfl rfl) _ _ (Tropic.spot_intro q5 q14 3 q7 21 rfl rfl) (Tropic.Step.cost_lb q5 q3)
                                                 (Tropic.Step.cmp_link _ q27 _ _ q82 q83) (Tropic.Mag.rootMark q5 q27) :); have q85 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q54 _ q84) _ (@Tropic.Mag.plus q5 q14 q27 _
                                                 (@Tropic.Mag.weak q5 q14 q27 q27 q10 _ (Tropic.spot_intro q5 q14 6 q10 21 rfl rfl) q9 _ (Tropic.spot_intro q5 q14 10 q9 21 rfl rfl) (Tropic.Step.cost_ub _ _ q52) q47
                                                 (Tropic.Mag.rootMark q5 q27)) _ (@Tropic.Mag.plus q5 q14 q27 _ (@Tropic.Mag.weak q5 q14 q27 q27 q9 _ (Tropic.spot_intro q5 q14 10 q9 21 rfl rfl) q12 _
                                                 (Tropic.spot_intro q5 q14 8 q12 21 rfl rfl) (Classical.byContradiction q70) q68 (Tropic.Mag.rootMark q5 q27)) _ (@Tropic.Mag.weak q5 q14 q27 q27 q12 _
                                                 (Tropic.spot_intro q5 q14 8 q12 21 rfl rfl) q3 _ (Tropic.spot_intro q5 q14 12 q3 21 rfl rfl) q82 q83 (Tropic.Mag.rootMark q5 q27)))) :); have q86 := (Tropic.Mag.forceMark _ _ _ _ _
                                                 (Tropic.spot_intro q5 q14 6 q10 21 rfl rfl) _ q85 (@Tropic.checked q5 q14 _ 21 rfl rfl) :); have q87 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q5 q14 6 q10 21 rfl rfl) q86 :);
                                                 have q88 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q27 _ q31) _ q87 :); have q89 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 4 q8 21 rfl rfl) _ _
                                                 (Tropic.spot_intro q5 q14 6 q10 21 rfl rfl) q52 q22 _ q88 (@Tropic.checked q5 q14 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q89 :) :); have q91 := (Tropic.Step.cmp_link _ q27 _ _
                                                 (Tropic.Step.cost_ub _ _ q90) q35 :); have q92 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q5 q14 13 a 21 rfl rfl) _ _ (Tropic.spot_intro q5 q14 1 q2 21 rfl rfl) _ _
                                                 (Tropic.spot_intro q5 q14 12 q3 21 rfl rfl) rfl q91 :); have q93 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q5 a q2) _ q92 :); have q94 := (Tropic.Mag.plus _ _ _ _
                                                 (@Tropic.Mag.weak q5 q14 _ q27 q7 _ (Tropic.spot_intro q5 q14 3 q7 21 rfl rfl) q3 _ (Tropic.spot_intro q5 q14 12 q3 21 rfl rfl) (Tropic.Step.cost_ub _ _ q90) q35 (@Tropic.Mag.twoMark q5 _)) _
                                                 (@Tropic.Mag.marked q5 q14 _ q2 _ (@Tropic.spot_intro q5 q14 17 _ 21 rfl rfl) (@Tropic.Mag.rightMark q5 _ a q2 (@Tropic.Mag.rootMark q5 _))) :); have q98 := (fun
                                                 (q96 : Tropic.Good q5 false false q2) => Tropic.Step.cmp_link _ q27 _ _ (Tropic.Step.cost_ub _ _ q90) q35 (Tropic.Step.prod_right q5 a q2 q3 rfl q96) :);
                                                 have q99 := (Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q5 q14 1 q2 21 rfl rfl) _ _ q95 (Tropic.Step.cost_lb q5 q2) q98 (Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 a q2)) :);
                                                 have q103 := (fun (q101 : Tropic.Good q5 false false a) => Tropic.Step.cmp_link _ q27 _ _ (Tropic.Step.cost_ub _ _ q90) q35 (Tropic.Step.prod_left q5 a q2 q3 rfl q101) :);
                                                 have q104 := (Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q5 q14 13 a 21 rfl rfl) _ _ q100 (Tropic.Step.cost_lb q5 a) q103 (Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 a q2)) :);
                                                 have q105 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q14 _ a _ (@Tropic.spot_intro q5 q14 18 _ 21 rfl rfl) (@Tropic.Mag.leftMark q5 _ a q2 (@Tropic.Mag.rootMark q5 _))) _ q104 :);
                                                 have q106 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q93 _ q94) _ (Tropic.Mag.plus _ _ _ _ q99 _ q105) :); have q107 := (Tropic.Mag.forceMark _ _ _ _ _
                                                 (Tropic.spot_intro q5 q14 3 q7 21 rfl rfl) _ q106 (@Tropic.checked q5 q14 _ 21 rfl rfl) :); have q112 := (fun (q24 : Tropic.Cmp q5 q3 ceiling q8) => have q108 := (Tropic.Mag.weak _ _ _ _ _ _
                                                 (Tropic.spot_intro q5 q14 5 ceiling 21 rfl rfl) _ _ (Tropic.spot_intro q5 q14 4 q8 21 rfl rfl) q24 (Tropic.Step.cmp_z _ _ _ _ q25) q107 :); have q109 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                 (Tropic.spot_intro q5 q14 4 q8 21 rfl rfl) _ _ (Tropic.spot_intro q5 q14 5 ceiling 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (ha l))) q22 _ q108
                                                 (@Tropic.checked q5 q14 _ 21 rfl rfl) :); have q110 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 4 q8 21 rfl rfl) _ _ (Tropic.spot_intro q5 q14 5 ceiling 21 rfl rfl)
                                                 (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@guard S G r hr l ω hw))) q22 _ q108 (@Tropic.checked q5 q14 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q109 q110) :) :);
                                                 have q113 := (@Iff.mpr _ (¬Tropic.Cmp q5 q3 ceiling q8) (Iff.refl (¬Grow q3 ceiling 1)) q112 :); have q115 := (fun (q23 : ¬Tropic.Cmp q5 q9 precision q8) => have q114 := (@And.intro (Thin q3)
                                                 (Much q9 1 precision) q113 (@Iff.mpr _ _ (@Iff.refl _) q23) :); (q1 q114 :) :); have q119 := (fun (q116 : Tropic.Cmp q5 q27 q10 q8) => have q117 := (Tropic.Mag.weak _ _ _ _ _ _
                                                 (Tropic.spot_intro q5 q14 7 precision 21 rfl rfl) _ _ (Tropic.spot_intro q5 q14 4 q8 21 rfl rfl) (Classical.byContradiction q115) (Tropic.Step.cmp_z _ _ _ _ q19)
                                                 (@Tropic.Mag.forceMark q5 q14 q6 q9 _ (Tropic.spot_intro q5 q14 6 q10 21 rfl rfl) _ (@Tropic.Mag.plus q5 q14 q6 _ q44 _ (@Tropic.Mag.weak q5 q14 q6 q27 q10 _
                                                 (Tropic.spot_intro q5 q14 6 q10 21 rfl rfl) q8 _ (Tropic.spot_intro q5 q14 4 q8 21 rfl rfl) q116 q47 (Tropic.Mag.twoMark q5 q6))) (@Tropic.checked q5 q14 _ 21 rfl rfl)) :);
                                                 have q118 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 4 q8 21 rfl rfl) _ _ (Tropic.spot_intro q5 q14 7 precision 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                 (@guard S G r hr l ω hw))) q22 _ q117 (@Tropic.checked q5 q14 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q118 :) :); have q121 := (Tropic.Mag.weak _ _ _ q27 _ _
                                                 (Tropic.spot_intro q5 q14 6 q10 21 rfl rfl) _ _ (Tropic.spot_intro q5 q14 10 q9 21 rfl rfl) (Tropic.Step.cost_ub _ _ q119) q47 q120 :); have q122 := (Tropic.Mag.plus _ _ _ _
                                                 (@Tropic.Mag.ofUnit q5 q14 _ _ q92) _ q121 :); have q133 := (fun (q130 : Tropic.Good q5 true true a) => have q131 := (Tropic.Step.prod_left q5 a q2 q3 rfl
                                                 (Tropic.Step.sign_zero q5 a nn q130) :); (Tropic.Step.cmp_link _ q27 _ _ (Tropic.Step.cost_ub _ _ q90) q35 q131 :) :); have q135 := (fun (q125 : ¬Tropic.Promo q5 true a (max a 0)) =>
                                                 have q127 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q14 16 (max a 0) 21 rfl rfl) q125 :); have q129 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 21 16))) q127 (Tropic.Pack.spot (Nat.pow 21 19)) q128 :); (Tropic.Lin.finish q5 q14 true a true (Tropic.Pack.spot (Nat.pow 21 13)) (Tropic.spot_intro q5 q14 13 a 21 rfl rfl)
                                                 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 19)) (Tropic.Pack.spot (Nat.pow 21 13))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 21 16))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 16))) (Tropic.Pack.spot (Nat.pow 21 19)))) (Tropic.Lin.plus _ _ _ _ _ q126 _ q129) 0
                                                 (@Tropic.checked q5 q14 _ 21 rfl rfl) q133 :) :); have q136 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q135) :); have q137 := (Tropic.Mag.weak _ _ _ q27 _ _
                                                 (Tropic.spot_intro q5 q14 16 (max a 0) 21 rfl rfl) _ _ (@Tropic.spot_intro q5 q14 15 _ 21 rfl rfl) (Tropic.Step.cost_lb q5 (max a 0)) (Tropic.Step.cmp_link _ q27 _ _ q136 q103) q120 :);
                                                 have q139 := (Tropic.Step.cmp_link _ q27 _ _ (Tropic.Step.cost_ub _ _ q119) q47 :); have q144 := (fun (q138 : ¬Tropic.Cmp q5 q27 q9 q12) =>
                                                 have q140 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q14 8 q12 21 rfl rfl) q138 :); have q141 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 9)) q65
                                                 (Tropic.Pack.spot (Nat.pow 21 8)) q140 :); (Tropic.Lin.finish q5 q14 false q9 false (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.spot_intro q5 q14 10 q9 21 rfl rfl) (Tropic.Pack.plus
                                                 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10)))))
                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 8)))) (Tropic.Lin.plus _ _ _ _ _ q64 _ q141) 0 q142 q139 :) :); have q145 := (Tropic.Mag.weak _ _ _ _ _ _
                                                 (Tropic.spot_intro q5 q14 10 q9 21 rfl rfl) _ _ (Tropic.spot_intro q5 q14 8 q12 21 rfl rfl) (Classical.byContradiction q144) q139 q120 :); have q150 := (fun
                                                 (q148 : ¬Tropic.Good q5 false false q13) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q144) q139 (Tropic.Op.maxComp q5 q3 q11 q148) :);
                                                 have q151 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q150) :); have q152 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q5 q14 11 q13 21 rfl rfl) q151 :);
                                                 have q157 := (fun (q154 : Tropic.Good q5 true true q12) => have q155 := (Tropic.Step.sign_zero _ q12 (Tropic.Op.maxY q5 q3 q11) q154 :); (Tropic.Step.cmp_link _ _ _ _
                                                 (Classical.byContradiction q144) q139 q155 :) :); have q159 := (fun (q146 : ¬Tropic.Promo q5 true q12 q3) => have q147 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                 (Tropic.spot_intro q5 q14 12 q3 21 rfl rfl) q146 :); have q153 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 12))) q147 (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 21 11))) q152 :); (Tropic.Lin.finish q5 q14 true q12 true (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.spot_intro q5 q14 8 q12 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 11)) (Tropic.Pack.spot (Nat.pow 21 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))))
                                                 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))))))
                                                 (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11)))))
                                                 (Tropic.Lin.plus _ _ _ _ _ q60 _ q153) 0 (@Tropic.checked q5 q14 _ 21 rfl rfl) q157 :) :); have q160 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q159) :);
                                                 have q161 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q144) q139 :); have q162 := (Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q5 q14 8 q12 21 rfl rfl) _ _
                                                 (Tropic.spot_intro q5 q14 12 q3 21 rfl rfl) q160 q161 q120 :); have q171 := (fun (q18 : Tropic.Promo q5 true q2 q6) => have q123 := (Tropic.Mag.plus _ _ _ _
                                                 (@Tropic.Mag.weak q5 q14 _ q27 q6 _ (Tropic.spot_intro q5 q14 2 q6 21 rfl rfl) _ _ (@Tropic.spot_intro q5 q14 14 _ 21 rfl rfl) (@Tropic.Step.cost_lb q5 q6) (@Tropic.Step.cmp_link q5 q27 q2 q6
                                                 (@Tropic.Step.promo_cmp q5 q2 q6 _ q18) q98) q120) _ (@Tropic.Mag.marked q5 q14 _ _ _ (@Tropic.spot_intro q5 q14 15 _ 21 rfl rfl) (@Tropic.Mag.leftMark q5 _ _ q6
                                                 (@Tropic.Mag.rootMark q5 _))) :); have q124 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q14 _ q6 _ (@Tropic.spot_intro q5 q14 14 _ 21 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ q6
                                                 (@Tropic.Mag.rootMark q5 _))) _ q123 :); have q163 := (Tropic.Mag.plus _ _ _ _ q162 _ (@Tropic.Mag.plus q5 q14 _ _ (@Tropic.Mag.weak q5 q14 _ q27 a _
                                                 (Tropic.spot_intro q5 q14 13 a 21 rfl rfl) _ _ (Tropic.spot_intro q5 q14 16 (max a 0) 21 rfl rfl) q136 q103 q120) _ (@Tropic.Mag.weak q5 q14 _ q27 q2 _
                                                 (Tropic.spot_intro q5 q14 1 q2 21 rfl rfl) q6 _ (Tropic.spot_intro q5 q14 2 q6 21 rfl rfl) (@Tropic.Step.promo_cmp q5 q2 q6 _ q18) q98 q120)) :); have q164 := (Tropic.Mag.plus _ _ _ _
                                                 (Tropic.Mag.plus _ _ _ _ q137 _ q145) _ q163 :); have q165 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q122 _ q124) _ q164 :); have q166 := (Tropic.Mag.forceMark _ _ _ _ _
                                                 (Tropic.spot_intro q5 q14 6 q10 21 rfl rfl) _ q165 (@Tropic.checked q5 q14 _ 21 rfl rfl) :); have q167 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 7 precision 21 rfl rfl) _ _
                                                 (Tropic.spot_intro q5 q14 4 q8 21 rfl rfl) (Classical.byContradiction q115) (Tropic.Step.cmp_z _ _ _ _ q19) q166 :); have q168 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                 (Tropic.spot_intro q5 q14 4 q8 21 rfl rfl) _ _ (Tropic.spot_intro q5 q14 7 precision 21 rfl rfl) q19 q22 _ q167 (@Tropic.checked q5 q14 _ 21 rfl rfl) :);
                                                 have q169 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 4 q8 21 rfl rfl) _ _ (Tropic.spot_intro q5 q14 7 precision 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                 (@guard S G r hr l ω hw))) q22 _ q167 (@Tropic.checked q5 q14 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q168 q169) :) :);
                                                 have q172 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q14 2 q6 21 rfl rfl) q171 :); have q174 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 21 2))) q172 (Tropic.Pack.spot (Nat.pow 21 0)) q173 :); have q178 := (fun (q175 : Tropic.Good q5 true true q2) =>
                                                 have q176 := (Tropic.Step.prod_sign q5 a q2 q3 rfl false true nn q175 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q159) q176 :) :);
                                                 (Tropic.Lin.finish q5 q14 true q2 true (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.spot_intro q5 q14 1 q2 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 21 2))) (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Lin.plus _ _ _ _ _ q17 _ q174) 0 q179 q178 :)
                                               exact Classical.byContradiction q181)
  const h w := by rw [Observer.eval_smul,hr.const h w,Arr.smul_apply]

def plus (m n : Menu) : Menu :=
  Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ((World → ℝ) → Prop)) × ((World → ℝ) → Prop)) (fun ρ => (World → ℝ) → Prop) (fun ρ f => ∃ r s, (delta% (delta% ρ.1).2) r ∧ (delta% ρ.2) s ∧ r + s = f) (Transfer.Prog.push
    ((_ : PUnit.{1}) × ((World → ℝ) → Prop)) (fun ρ => (World → ℝ) → Prop) Menu (Transfer.Prog.push PUnit.{1} (fun ρ => (World → ℝ) → Prop) Menu Transfer.Prog.empty m) n) Menu (by
      (set_option backward.isDefEq.respectTransparency false in
       have q17 := fun (q1 : ShelfModel.Stage) => have q2 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type World) :);
         have q3 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q2 (@Transfer.tr_std q1 Type ℝ) :); have q4 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q3 :);
         have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty q1) q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q5 (@Transfer.tr_std q1 Type Prop) :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :); have q16 := (fun
         (q8 : ShelfModel.Sample → (World → ℝ) → Prop) (q9 : Rep q1 m q8) => have q12 := (Transfer.Prog.models_push _ (fun ρ => (World → ℝ) → Prop) Menu _ m _ q8 (@Transfer.Prog.models_empty q1) q9 :); have q15 := (fun
         (q10 : ShelfModel.Sample → (World → ℝ) → Prop) (q11 : Rep q1 n q10) => have q13 := (Transfer.Prog.models_push _ (fun ρ => (World → ℝ) → Prop) Menu _ n _ q10 q12 q11 :); have q14 := (Transfer.Prog.fits _ (fun ρ =>
         (World → ℝ) → Prop) (fun ρ f => ∃ r s, ρ.1.2 r ∧ ρ.2 s ∧ r + s = f) _ Menu _ q13 q7 :); (Transfer.doneBase q1 _ q14 :) :); (Transfer.dischargeFixed _ _ Menu _ _ q7 q15 :) :); (Transfer.dischargeFixed _ _ Menu _ _ q7 q16 :)
       exact Transfer.doneClose _ _ q17))

theorem mem_plus : r ∈ plus m n ↔ ∃ a b, a ∈ m ∧ b ∈ n ∧ a+b = r := by
  (suffices q0 : ∀ {m n : (World → ℝ) → Prop} {r : World → ℝ}, (fun f => ∃ r s, m r ∧ n s ∧ r + s = f) r ↔ ∃ a b, m a ∧ n b ∧ a + b = r from (by
      set_option backward.isDefEq.respectTransparency false in
      let q2 := GermKit.U.standard Type
      let q7 := fixed Prop
      have q32 := fun (q16 : ShelfModel.Stage) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q16) (@Transfer.tr_std q16 Type World) :);
        have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ (fixed ℝ) _ (fun i => ℝ) q17 (@Transfer.tr_std q16 Type ℝ) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q18 :);
        have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty q16) q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ q7 _ (fun i => Prop) q20
        (@Transfer.tr_std q16 Type Prop) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q21 :); have q31 := (fun (q23 : ShelfModel.Sample → (World → ℝ) → Prop) (q24 : Rep q16 m q23) =>
        have q27 := (Transfer.Prog.models_push _ (fun ρ => (World → ℝ) → Prop) Menu _ m _ q23 (@Transfer.Prog.models_empty q16) q24 :); have q30 := (fun (q25 : ShelfModel.Sample → (World → ℝ) → Prop) (q26 : Rep q16 n q25) =>
        have q28 := (Transfer.Prog.models_push _ (fun ρ => (World → ℝ) → Prop) Menu _ n _ q25 q27 q26 :); have q29 := (Transfer.Prog.fits _ (fun ρ => (World → ℝ) → Prop) (fun ρ f => ∃ r s, ρ.1.2 r ∧ ρ.2 s ∧ r + s = f) _ Menu _ q28 q22 :);
        (Transfer.doneBase q16 _ q29 :) :); (Transfer.dischargeFixed _ _ Menu _ _ q22 q30 :) :); (Transfer.dischargeFixed _ _ Menu _ _ q22 q31 :)
      have q79 := fun (q1 : ShelfModel.Stage) => have q3 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type World) :);
        have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ (fixed ℝ) _ (fun i => ℝ) q3 (@Transfer.tr_std q1 Type ℝ) :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q4 :);
        have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty q1) q5 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ q7 _ (fun i => Prop) q6
        (@Transfer.tr_std q1 Type Prop) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q78 := (fun (q10 : ShelfModel.Sample → (World → ℝ) → Prop) (q11 : Rep q1 m q10) => have q77 := (fun
        (q12 : ShelfModel.Sample → (World → ℝ) → Prop) (q13 : Rep q1 n q12) => have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q32) _ (@Transfer.Prog.models_push q1 _ _ _ _ n _ q12 (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ m _ q10 (@Transfer.Prog.models_empty q1) q11) q13) :); have q34 := (@Transfer.Prog.models_push q1 ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Read q7) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q2 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q2 Transfer.Prog.empty Read) q7) (plus m n) (fun i => ⟨⟨PUnit.unit, World → ℝ⟩, Prop⟩) (fun i f =>
        ∃ r s, q10 i r ∧ q12 i s ∧ r + s = f) q8 q33 :); have q76 := (fun (q14 : ShelfModel.Sample → World → ℝ) (q15 : Rep q1 r q14) => have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Read _ r _ q14 q34 q15 :);
        have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Read q7 (plus m n) r) _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Prop) q7 _ (ieval (plus m n) r) _ (fun i => ∃ r s, q10 i r ∧ q12 i s ∧ r + s = q14 i)
        (@Transfer.Prog.models_empty q1) q36 :); have q38 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q37 :); have q71 := (fun (q39 : Obj.El Read) (q40 : Reidx q1) (q41 : ShelfModel.Sample → World → ℝ)
        (q42 : Rep q40.stage q39 q41) => have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q40.stage) (@Transfer.tr_std q40.stage Type World) :);
        have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ (fixed ℝ) _ (fun i => ℝ) q43 (@Transfer.tr_std q40.stage Type ℝ) :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q44 :); have q69 := (fun
        (q46 : Obj.El Read) (q47 : Reidx q40.stage) (q48 : ShelfModel.Sample → World → ℝ) (q49 : Rep q47.stage q46 q48) => have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ Worlds _ (fun i => World)
        (@Transfer.Prog.models_empty q47.stage) (@Transfer.tr_std q47.stage Type World) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ (fixed ℝ) _ (fun i => ℝ) q50 (@Transfer.tr_std q47.stage Type ℝ) :);
        have q52 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty q47.stage) q52 :);
        have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ q7 _ (fun i => Prop) q53 (@Transfer.tr_std q47.stage Type Prop) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr Read q7) _ m _ (fun i => q10
        (q40.run (q47.run i))) q54 (Rep.reidx (Rep.reidx q11 q40) q47) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Read _ q39 _ (fun i => q41 (q47.run i)) q55 (Rep.reidx q42 q47) :);
        have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Read q7 m q39) _ q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Prop) q7 _ (ieval m q39) _ (fun i => q10 (q40.run (q47.run i)) (q41 (q47.run i)))
        (@Transfer.Prog.models_empty q47.stage) q57 :); have q59 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr Read q7) _ n _ (fun i => q12 (q40.run
        (q47.run i))) q54 (Rep.reidx (Rep.reidx q13 q40) q47) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Read _ q46 _ q48 q60 q49 :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 Read q7 n q46) _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Prop) q7 _ (ieval n q46) _ (fun i => q12 (q40.run (q47.run i)) (q48 i)) (@Transfer.Prog.models_empty q47.stage) q62 :);
        have q64 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q63 :); have q65 := (@instAddElArrFixed._proof_1 Worlds ℝ Real.instAdd q39 q46 :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _ q65 _
        (@Transfer.Prog.models_push _ _ _ _ _ q46 _ q48 (@Transfer.Prog.models_push _ _ _ _ _ q39 _ _ q50 (Rep.reidx q42 q47)) q49) :); have q67 := (Transfer.tr_eq _ _ _ _ _ _ q66 (Rep.reidx (Rep.reidx q15 q40) q47) :); (Transfer.tr_and
        (q39 ∈ m) _ _ _ q59 (Transfer.tr_and (q46 ∈ n) _ _ _ q64 q67) :) :); (Transfer.tr_ex Read _ (fun b => q39 ∈ m ∧ b ∈ n ∧ q39 + b = r) (fun i b => q10 (q40.run i) (q41 i) ∧ q12 (q40.run i) b ∧ q41 i + b = q14
        (q40.run i)) q45 q69 :) :); have q72 := (Transfer.tr_ex Read _ (fun a => ∃ b, a ∈ m ∧ b ∈ n ∧ a + b = r) (fun i a => ∃ b, q10 i a ∧ q12 i b ∧ a + b = q14 i) q5 q71 :); have q74 := (fun (q73 : ShelfModel.Sample) => @q0 (q10 q73)
        (q12 q73) (q14 q73) :); have q75 := (Transfer.finish _ _ (Transfer.tr_iff (r ∈ plus m n) _ _ _ q38 q72) q74 :); (Transfer.doneBase q1 _ q75 :) :); (Transfer.dischargeFixed _ _ Read _ _ q5 q76 :) :);
        (Transfer.dischargeFixed _ _ Menu _ _ q9 q77 :) :); (Transfer.dischargeFixed _ _ Menu _ _ q9 q78 :)
      exact Transfer.doneClose _ _ q79); clear r m n mem_plus; intro m n r); rfl

theorem Offers.plus (om : Offers S m x) (on : Offers S n y) :
    Offers S (plus m n) (x+y) where
  safe _ h :=
    let ⟨a,b,ha,hb,e⟩ := mem_plus.mp h
    e ▸ (om.safe a ha).add (on.safe b hb)
  le _ h := by
    obtain ⟨a,b,ha,hb,rfl⟩ := mem_plus.mp h
    rw [Observer.eval_add]
    exact (om.le a ha).add (on.le b hb)
  attain := by
    obtain ⟨a,ha,ea⟩ := om.attain
    obtain ⟨b,hb,eb⟩ := on.attain
    exact ⟨a+b, mem_plus.mpr ⟨_,_,ha,hb,rfl⟩, by rw [Observer.eval_add]; exact ea.add eb⟩

def times (a : ℝˢ) (m : Menu) : Menu :=
  Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ((World → ℝ) → Prop)) × ℝ) (fun ρ => (World → ℝ) → Prop) (fun ρ f => ∃ r, (delta% (delta% ρ.1).2) r ∧ (delta% ρ.2) • r = f) (Transfer.Prog.push ((_ : PUnit.{1}) × ((World → ℝ) → Prop)) (fun ρ =>
    ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => (World → ℝ) → Prop) Menu Transfer.Prog.empty m) a) Menu (by
      (set_option backward.isDefEq.respectTransparency false in
       have q18 := fun (q1 : ShelfModel.Stage) => have q2 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type World) :);
         have q3 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q2 (@Transfer.tr_std q1 Type ℝ) :); have q4 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q3 :);
         have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty q1) q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q5 (@Transfer.tr_std q1 Type Prop) :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :); have q17 := (fun
         (q8 : ShelfModel.Sample → (World → ℝ) → Prop) (q9 : Rep q1 m q8) => have q12 := (Transfer.Prog.models_push _ (fun ρ => (World → ℝ) → Prop) Menu _ m _ q8 (@Transfer.Prog.models_empty q1) q9 :); have q15 := (fun
         (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q1 a q10) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ a _ q10 q12 q11 :); have q14 := (Transfer.Prog.fits _ (fun ρ => (World → ℝ) → Prop) (fun ρ f =>
         ∃ r, ρ.1.2 r ∧ ρ.2 • r = f) _ Menu _ q13 q7 :); (Transfer.doneBase q1 _ q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q15 :) :); (Transfer.dischargeFixed _ _ Menu _ _ q7 q17 :)
       exact Transfer.doneClose _ _ q18))

theorem mem_times {a : ℝˢ} : r ∈ times a m ↔ ∃ s ∈ m, a • s = r := by
  (suffices q0 : ∀ {m : (World → ℝ) → Prop} {a : ℝ} {r : World → ℝ}, (fun f => ∃ r, m r ∧ a • r = f) r ↔ ∃ s, m s ∧ a • s = r from (by
      set_option backward.isDefEq.respectTransparency false in
      let q2 := GermKit.U.standard Type
      let q7 := fixed Prop
      have q33 := fun (q16 : ShelfModel.Stage) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q16) (@Transfer.tr_std q16 Type World) :);
        have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ (fixed ℝ) _ (fun i => ℝ) q17 (@Transfer.tr_std q16 Type ℝ) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q18 :);
        have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty q16) q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ q7 _ (fun i => Prop) q20
        (@Transfer.tr_std q16 Type Prop) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q21 :); have q32 := (fun (q23 : ShelfModel.Sample → (World → ℝ) → Prop) (q24 : Rep q16 m q23) =>
        have q27 := (Transfer.Prog.models_push _ (fun ρ => (World → ℝ) → Prop) Menu _ m _ q23 (@Transfer.Prog.models_empty q16) q24 :); have q30 := (fun (q25 : ShelfModel.Sample → ℝ) (q26 : Rep q16 a q25) =>
        have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ a _ q25 q27 q26 :); have q29 := (Transfer.Prog.fits _ (fun ρ => (World → ℝ) → Prop) (fun ρ f => ∃ r, ρ.1.2 r ∧ ρ.2 • r = f) _ Menu _ q28 q22 :);
        (Transfer.doneBase q16 _ q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 Type ℝ) q30 :) :); (Transfer.dischargeFixed _ _ Menu _ _ q22 q32 :)
      have q66 := fun (q1 : ShelfModel.Stage) => have q3 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type World) :);
        have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ (fixed ℝ) _ (fun i => ℝ) q3 (@Transfer.tr_std q1 Type ℝ) :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q4 :);
        have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty q1) q5 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ q7 _ (fun i => Prop) q6
        (@Transfer.tr_std q1 Type Prop) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q65 := (fun (q10 : ShelfModel.Sample → (World → ℝ) → Prop) (q11 : Rep q1 m q10) => have q63 := (fun
        (q12 : ShelfModel.Sample → ℝ) (q13 : Rep q1 a q12) => have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q33) _ (@Transfer.Prog.models_push q1 _ _ _ _ a _ q12 (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ m _ q10 (@Transfer.Prog.models_empty q1) q11) q13) :); have q35 := (@Transfer.Prog.models_push q1 ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Read q7) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q2 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q2 Transfer.Prog.empty Read) q7) (times a m) (fun i => ⟨⟨PUnit.unit, World → ℝ⟩, Prop⟩) (fun i f => ∃ r, q10 i r ∧ q12 i • r = f) q8 q34 :);
        have q62 := (fun (q14 : ShelfModel.Sample → World → ℝ) (q15 : Rep q1 r q14) => have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Read _ r _ q14 q35 q15 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 Read q7 (times a m) r) _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Prop) q7 _ (ieval (times a m) r) _ (fun i => ∃ r, q10 i r ∧ q12 i • r = q14 i) (@Transfer.Prog.models_empty q1) q37 :);
        have q39 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q38 :); have q57 := (fun (q40 : Obj.El Read) (q41 : Reidx q1) (q42 : ShelfModel.Sample → World → ℝ) (q43 : Rep q41.stage q40 q42) =>
        have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q41.stage) (@Transfer.tr_std q41.stage Type World) :); have q45 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q2 _ (fixed ℝ) _ (fun i => ℝ) q44 (@Transfer.tr_std q41.stage Type ℝ) :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ Read _
        (fun i => World → ℝ) (@Transfer.Prog.models_empty q41.stage) q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ q7 _ (fun i => Prop) q47 (@Transfer.tr_std q41.stage Type Prop) :);
        have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr Read q7) _ m _ (fun i => q10 (q41.run i)) q48 (Rep.reidx q11 q41) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Read _ q40 _ q42 q49 q43 :);
        have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Read q7 m q40) _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Prop) q7 _ (ieval m q40) _ (fun i => q10 (q41.run i) (q42 i))
        (@Transfer.Prog.models_empty q41.stage) q51 :); have q53 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q52 :); have q54 := (@instSMulHyElArrFixed._proof_1 Worlds ℝ ℝ instSMulOfMul a q40 :);
        have q55 := (Transfer.Prog.rep_read _ _ _ _ _ q54 _ (@Transfer.Prog.models_push _ _ _ _ _ q40 _ q42 (@Transfer.Prog.models_push _ _ _ _ _ a _ _ q44 (@Rep.reidx q1 _ _ a q12 q13 q41)) q43) :);
        have q56 := (Transfer.tr_eq _ _ _ _ _ _ q55 (Rep.reidx q15 q41) :); (Transfer.tr_and (q40 ∈ m) _ _ _ q53 q56 :) :); have q58 := (Transfer.tr_ex Read _ (fun s => s ∈ m ∧ a • s = r) (fun i s => q10 i s ∧ q12 i • s = q14 i) q5 q57 :);
        have q60 := (fun (q59 : ShelfModel.Sample) => @q0 (q10 q59) (q12 q59) (q14 q59) :); have q61 := (Transfer.finish _ _ (Transfer.tr_iff (r ∈ times a m) _ _ _ q39 q58) q60 :); (Transfer.doneBase q1 _ q61 :) :);
        (Transfer.dischargeFixed _ _ Read _ _ q5 q62 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q63 :) :); (Transfer.dischargeFixed _ _ Menu _ _ q9 q65 :)
      exact Transfer.doneClose _ _ q66); clear r m mem_times a; intro m a r); rfl

theorem Offers.times (om : Offers S m x) {a : ℝˢ} (ha : 0 ≤ a)
    (e : a =ₐ[G.v] y.val) :
    Offers S (times a m) (y*x) where
  safe _ h :=
    let ⟨s,hs,es⟩ := mem_times.mp h
    es ▸ (om.safe s hs).smul ha (fun l => l.guarded (by (set_option backward.isDefEq.respectTransparency false in
                                                         have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                         let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                         let q4 := Tropic.Step.one q3
                                                         have q5 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v G) q4 (a - Scale.R.val y)) (@Iff.refl _) e
                                                         let q8 := Tropic.Step.two q3
                                                         let q10 : (Tropic.Basis q3) := { base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => a) (Tropic.fork q3 2 (fun h => a - Scale.R.val y) fun h =>
                                                           Scale.R.val y) }
                                                         have q11 := Tropic.spot_intro q3 q10 3 (Scale.R.val y) 7 rfl rfl
                                                         have q16 := Tropic.spot_intro q3 q10 2 (a - Scale.R.val y) 7 rfl rfl
                                                         have q29 := Tropic.checked q3 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap
                                                           (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                                         have q31 := fun (q1 : ¬Scale.Mod G a) => have q15 := (fun (q7 : Tropic.Promo q3 true a (Scale.R.val y)) => have q9 := (Tropic.Step.cmp_link _ q8 _ _ (Tropic.Step.promo_cmp _ _ _ _ q7)
                                                           (Tropic.Step.cmp_z q3 (Scale.v G) a q4 q1) :); have q12 := (Tropic.Mag.weak _ _ _ _ _ _ q11 _ _ (Tropic.spot_intro q3 q10 0 q4 7 rfl rfl) (@Scale.R.mod G y) q9
                                                           (Tropic.Mag.rootMark q3 (Scale.v G)) :); have q13 := (Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q3 q10 1 a 7 rfl rfl) _ _ q11 (Tropic.Step.promo_cmp _ _ _ _ q7)
                                                           (Tropic.Step.cmp_z q3 (Scale.v G) a q4 q1) (Tropic.Mag.twoMark q3 (Scale.v G)) :); have q14 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 q4 7 rfl rfl) _ _
                                                           (@Tropic.spot_intro q3 _ 1 a 7 rfl rfl) q1 (Tropic.Step.cmp_z _ _ _ _ q5) _ (Tropic.Mag.plus _ _ _ _ q12 _ q13) (@Tropic.checked q3 q10 _ 7 rfl rfl) :);
                                                           (Tropic.Mag.finish _ _ q14 :) :); have q22 := (fun (q20 : Tropic.Good q3 true true a) => Tropic.Step.cmp_z q3 (Scale.v G) a q4 q1 (Tropic.Step.sign_zero q3 a ha q20) :);
                                                           have q24 := (fun (q6 : ¬Tropic.Promo q3 true a (a - Scale.R.val y)) => have q17 := (Tropic.Lin.ofNotPromo q3 q10 a true (a - Scale.R.val y) (Tropic.Pack.spot
                                                           (Nat.pow 7 2)) q16 q6 :); have q18 := (Tropic.Lin.plus q3 q10 true a (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q11 q15)
                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q17 :); have q19 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q3 _ _ a _ (@Tropic.Lin.radd q3 _ _ _
                                                           (@Tropic.spot_intro q3 _ 2 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 3 _ 7 rfl rfl) a _ (@Tropic.spot_intro q3 _ 1 a 7 rfl rfl) (@Tropic.Op.subRow q3 a _))) _ q18 :);
                                                           (Tropic.Lin.finish q3 q10 true a true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q3 _ 1 a 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                           (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 7 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) q19 0 (@Tropic.checked q3 q10 _ 7 rfl rfl) q22 :) :); have q25 := (Tropic.Step.promo_cmp _ _ _ _
                                                           (Classical.byContradiction q24) :); have q26 := (Tropic.Step.cmp_link _ q8 _ _ q25 (Tropic.Step.cmp_z q3 (Scale.v G) a q4 q1) :); have q27 := (Tropic.Mag.strong _ _
                                                           (Scale.v G) _ _ _ q16 _ _ (Tropic.spot_intro q3 q10 0 q4 7 rfl rfl) q5 q26 :); have q28 := (Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q3 q10 1 a 7 rfl rfl) _ _ q16 q25
                                                           (Tropic.Step.cmp_z q3 (Scale.v G) a q4 q1) (Tropic.Mag.twoMark q3 (Scale.v G)) :); have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q10 0 q4 7 rfl rfl) _ _
                                                           (Tropic.spot_intro q3 q10 1 a 7 rfl rfl) q1 (Tropic.Step.cmp_z _ _ _ _ q5) _ (Tropic.Mag.plus _ _ _ _ q27 _ q28) q29 :); (Tropic.Mag.finish _ _ q30 :)
                                                         exact Classical.byContradiction q31)))
  le _ h := by
    obtain ⟨s,hs,rfl⟩ := mem_times.mp h
    rw [Observer.eval_smul]
    exact ((om.le s hs).mul_left_nonneg ha (by (set_option backward.isDefEq.respectTransparency false in
                                                have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                let q4 := Tropic.Step.one q3
                                                have q5 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v G) q4 (a - Scale.R.val y)) (@Iff.refl _) e
                                                let q8 := Tropic.Step.two q3
                                                let q10 : (Tropic.Basis q3) := { base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => a) (Tropic.fork q3 2 (fun h => a - Scale.R.val y) fun h => Scale.R.val y) }
                                                have q11 := Tropic.spot_intro q3 q10 3 (Scale.R.val y) 7 rfl rfl
                                                have q16 := Tropic.spot_intro q3 q10 2 (a - Scale.R.val y) 7 rfl rfl
                                                have q29 := Tropic.checked q3 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                  (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 7 1)))))) 7 rfl rfl
                                                have q31 := fun (q1 : ¬Grow (Scale.v G) a 1) => have q15 := (fun (q7 : Tropic.Promo q3 true a (Scale.R.val y)) => have q9 := (Tropic.Step.cmp_link _ q8 _ _ (Tropic.Step.promo_cmp _ _ _ _ q7)
                                                  (Tropic.Step.cmp_z q3 (Scale.v G) a q4 q1) :); have q12 := (Tropic.Mag.weak _ _ _ _ _ _ q11 _ _ (Tropic.spot_intro q3 q10 0 q4 7 rfl rfl) (@Scale.R.mod G y) q9 (Tropic.Mag.rootMark q3
                                                  (Scale.v G)) :); have q13 := (Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q3 q10 1 a 7 rfl rfl) _ _ q11 (Tropic.Step.promo_cmp _ _ _ _ q7) (Tropic.Step.cmp_z q3 (Scale.v G) a q4 q1)
                                                  (Tropic.Mag.twoMark q3 (Scale.v G)) :); have q14 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 q4 7 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 1 a 7 rfl rfl) q1
                                                  (Tropic.Step.cmp_z _ _ _ _ q5) _ (Tropic.Mag.plus _ _ _ _ q12 _ q13) (@Tropic.checked q3 q10 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q14 :) :); have q22 := (fun
                                                  (q20 : Tropic.Good q3 true true a) => Tropic.Step.cmp_z q3 (Scale.v G) a q4 q1 (Tropic.Step.sign_zero q3 a ha q20) :); have q24 := (fun (q6 : ¬Tropic.Promo q3 true a (a - Scale.R.val y)) =>
                                                  have q17 := (Tropic.Lin.ofNotPromo q3 q10 a true (a - Scale.R.val y) (Tropic.Pack.spot (Nat.pow 7 2)) q16 q6 :); have q18 := (Tropic.Lin.plus q3 q10 true a (Tropic.Pack.swap
                                                  (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q11 q15) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q17 :); have q19 := (Tropic.Lin.plus _ _ _ _ _
                                                  (@Tropic.Lin.ofZero q3 _ _ a _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 2 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 3 _ 7 rfl rfl) a _ (@Tropic.spot_intro q3 _ 1 a 7 rfl rfl)
                                                  (@Tropic.Op.subRow q3 a _))) _ q18 :); (Tropic.Lin.finish q3 q10 true a true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q3 _ 1 a 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                  (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) q19 0 (@Tropic.checked q3 q10 _ 7 rfl rfl) q22 :) :); have q25 := (Tropic.Step.promo_cmp _ _ _ _
                                                  (Classical.byContradiction q24) :); have q26 := (Tropic.Step.cmp_link _ q8 _ _ q25 (Tropic.Step.cmp_z q3 (Scale.v G) a q4 q1) :); have q27 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ q16 _ _
                                                  (Tropic.spot_intro q3 q10 0 q4 7 rfl rfl) q5 q26 :); have q28 := (Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q3 q10 1 a 7 rfl rfl) _ _ q16 q25 (Tropic.Step.cmp_z q3 (Scale.v G) a q4 q1)
                                                  (Tropic.Mag.twoMark q3 (Scale.v G)) :); have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q10 0 q4 7 rfl rfl) _ _ (Tropic.spot_intro q3 q10 1 a 7 rfl rfl) q1
                                                  (Tropic.Step.cmp_z _ _ _ _ q5) _ (Tropic.Mag.plus _ _ _ _ q27 _ q28) q29 :); (Tropic.Mag.finish _ _ q30 :)
                                                exact Classical.byContradiction q31))).trans (e.mul_right x.mod).le
  attain := by
    obtain ⟨s,hs,es⟩ := om.attain
    refine ⟨a • s, mem_times.mpr ⟨_,hs,rfl⟩, ?_⟩
    rw [Observer.eval_smul]
    exact e.mul es (by (set_option backward.isDefEq.respectTransparency false in
                        have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                        let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                        let q4 := Tropic.Step.one q3
                        have q5 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v G) q4 (master.eval s - Scale.R.val x)) (@Iff.refl _) es
                        let q8 := Tropic.Step.two q3
                        let q10 : (Tropic.Basis q3) := { base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => a) (Tropic.fork q3 2 (fun h => a - Scale.R.val y) fun h => Scale.R.val y) }
                        have q11 := Tropic.spot_intro q3 q10 3 (Scale.R.val y) 7 rfl rfl
                        have q16 := Tropic.spot_intro q3 q10 2 (a - Scale.R.val y) 7 rfl rfl
                        have q27 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v G) q4 (a - Scale.R.val y)) (@Iff.refl _) e
                        have q30 := Tropic.checked q3 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                          (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                        have q32 := fun (q1 : ¬Grow (Scale.v G) a 1) => have q15 := (fun (q7 : Tropic.Promo q3 true a (Scale.R.val y)) => have q9 := (Tropic.Step.cmp_link _ q8 _ _ (Tropic.Step.promo_cmp _ _ _ _ q7) (Tropic.Step.cmp_z q3
                          (Scale.v G) a q4 q1) :); have q12 := (Tropic.Mag.weak _ _ _ _ _ _ q11 _ _ (Tropic.spot_intro q3 q10 0 q4 7 rfl rfl) (@Scale.R.mod G y) q9 (Tropic.Mag.rootMark q3 (Scale.v G)) :);
                          have q13 := (Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q3 q10 1 a 7 rfl rfl) _ _ q11 (Tropic.Step.promo_cmp _ _ _ _ q7) (Tropic.Step.cmp_z q3 (Scale.v G) a q4 q1) (Tropic.Mag.twoMark q3 (Scale.v G)) :);
                          have q14 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 q4 7 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 1 a 7 rfl rfl) q1 (Tropic.Step.cmp_z _ _ _ _ q5) _ (Tropic.Mag.plus _ _ _ _ q12 _ q13)
                          (@Tropic.checked q3 q10 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q14 :) :); have q22 := (fun (q20 : Tropic.Good q3 true true a) => Tropic.Step.cmp_z q3 (Scale.v G) a q4 q1 (Tropic.Step.sign_zero q3 a ha q20) :);
                          have q24 := (fun (q6 : ¬Tropic.Promo q3 true a (a - Scale.R.val y)) => have q17 := (Tropic.Lin.ofNotPromo q3 q10 a true (a - Scale.R.val y) (Tropic.Pack.spot (Nat.pow 7 2)) q16 q6 :);
                          have q18 := (Tropic.Lin.plus q3 q10 true a (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q11 q15) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q17 :);
                          have q19 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q3 _ _ a _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 2 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 3 _ 7 rfl rfl) a _
                          (@Tropic.spot_intro q3 _ 1 a 7 rfl rfl) (@Tropic.Op.subRow q3 a _))) _ q18 :); (Tropic.Lin.finish q3 q10 true a true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q3 _ 1 a 7 rfl rfl) (Tropic.Pack.plus
                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                          (Nat.pow 7 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) q19 0 (@Tropic.checked q3 q10 _ 7 rfl rfl) q22 :) :); have q25 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q24) :);
                          have q26 := (Tropic.Step.cmp_link _ q8 _ _ q25 (Tropic.Step.cmp_z q3 (Scale.v G) a q4 q1) :); have q28 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ q16 _ _ (Tropic.spot_intro q3 q10 0 q4 7 rfl rfl) q27 q26 :);
                          have q29 := (Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q3 q10 1 a 7 rfl rfl) _ _ q16 q25 (Tropic.Step.cmp_z q3 (Scale.v G) a q4 q1) (Tropic.Mag.twoMark q3 (Scale.v G)) :);
                          have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q10 0 q4 7 rfl rfl) _ _ (Tropic.spot_intro q3 q10 1 a 7 rfl rfl) q1 (Tropic.Step.cmp_z _ _ _ _ q5) _ (Tropic.Mag.plus _ _ _ _ q28 _ q29) q30 :);
                          (Tropic.Mag.finish _ _ q31 :)
                        exact Classical.byContradiction q32)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                   let q2 := master.eval s
                                                                   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                   let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                   have q5 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) (Tropic.Step.one q4) (q2 - Scale.R.val x)) (@Iff.refl _) es
                                                                   let q7 := Tropic.Step.two q4
                                                                   have q8 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => q2) (Tropic.fork q4 2 (fun h =>
                                                                     q2 - Scale.R.val x) fun h => Scale.R.val x) }) 2 (q2 - Scale.R.val x) 7 rfl rfl
                                                                   have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => q2) (Tropic.fork q4 2 (fun h =>
                                                                     q2 - Scale.R.val x) fun h => Scale.R.val x) }) 3 (Scale.R.val x) 7 rfl rfl
                                                                   have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => q2) (Tropic.fork q4 2 (fun h =>
                                                                     q2 - Scale.R.val x) fun h => Scale.R.val x) }) 1 q2 7 rfl rfl
                                                                   have q11 := Tropic.Lin.radd _ _ _ _ q8 _ _ q9 _ _ q10 (Tropic.Op.subRow q4 q2 (Scale.R.val x))
                                                                   have q12 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzNeg _ _ _ q11)
                                                                   have q22 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => q2) (Tropic.fork q4 2 (fun h =>
                                                                     q2 - Scale.R.val x) fun h => Scale.R.val x) }) 0 (Tropic.Step.one q4) 7 rfl rfl
                                                                   have q25 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => q2) (Tropic.fork q4 2 (fun h =>
                                                                     q2 - Scale.R.val x) fun h => Scale.R.val x) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                     (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                                                   have q27 := fun (q1 : ¬Grow (Scale.v G) q2 1) => have q16 := (fun (q13 : Tropic.Cmp q4 q7 q2 (Scale.R.val x)) => have q14 := (Tropic.Mag.plus _ _ _ _
                                                                     (@Tropic.Mag.weak q4 _ _ _ _ _ q9 _ _ (@Tropic.spot_intro q4 _ 0 _ 7 rfl rfl) (@Scale.R.mod G x) (@Tropic.Step.cmp_link q4 q7 q2 _ q13 (@Tropic.Step.cmp_z q4 _ q2 _ q1))
                                                                     (@Tropic.Mag.rootMark q4 _)) _ (@Tropic.Mag.weak q4 _ _ q7 q2 _ q10 _ _ q9 q13 (@Tropic.Step.cmp_z q4 _ q2 _ q1) (@Tropic.Mag.twoMark q4 _)) :);
                                                                     have q15 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 _ 7 rfl rfl) _ _ q10 q1 (Tropic.Step.cmp_z _ _ _ _ q5) _ q14 (@Tropic.checked q4 _ _ 7 rfl rfl) :);
                                                                     (Tropic.Mag.finish _ _ q15 :) :); have q18 := (Tropic.Step.cmp_z q4 (Scale.v G) q2 (Tropic.Step.one q4) q1 :); have q20 := (fun (q6 : ¬Tropic.Cmp q4 q7 q2
                                                                     (q2 - Scale.R.val x)) => have q17 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q9 q16) (Tropic.Pack.spot
                                                                     (Nat.pow 7 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q8 q6) :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q4 _ 1 q2 7 rfl rfl) _
                                                                     (Tropic.Lin.plus _ _ _ _ _ q12 _ q17) 0 (@Tropic.checked q4 _ _ 7 rfl rfl) q18 :) :); have q21 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q20) q18 :);
                                                                     have q23 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ q8 _ _ q22 q5 q21 :); have q24 := (Tropic.Mag.plus _ _ _ _ q23 _ (@Tropic.Mag.weak q4 _ _ q7 q2 _ q10 _ _ q8
                                                                     (Classical.byContradiction q20) q18 (@Tropic.Mag.twoMark q4 _)) :); have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ q10 q1
                                                                     (Tropic.Step.cmp_z _ _ _ _ q5) _ q24 q25 :); (Tropic.Mag.finish _ _ q26 :)
                                                                   exact Classical.byContradiction q27))

def either (m n : Menu) : Menu := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ((World → ℝ) → Prop)) × ((World → ℝ) → Prop)) (fun ρ => (World → ℝ) → Prop) (fun ρ r => (delta% (delta% ρ.1).2) r ∨ (delta% ρ.2) r) (Transfer.Prog.push
  ((_ : PUnit.{1}) × ((World → ℝ) → Prop)) (fun ρ => (World → ℝ) → Prop) Menu (Transfer.Prog.push PUnit.{1} (fun ρ => (World → ℝ) → Prop) Menu Transfer.Prog.empty m) n) Menu (by
                                      (set_option backward.isDefEq.respectTransparency false in
                                       have q17 := fun (q1 : ShelfModel.Stage) => have q2 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q1)
                                         (@Transfer.tr_std q1 Type World) :); have q3 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q2 (@Transfer.tr_std q1 Type ℝ) :);
                                         have q4 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Read _ (fun i => World → ℝ)
                                         (@Transfer.Prog.models_empty q1) q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q5 (@Transfer.tr_std q1 Type Prop) :);
                                         have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :); have q16 := (fun (q8 : ShelfModel.Sample → (World → ℝ) → Prop) (q9 : Rep q1 m q8) =>
                                         have q12 := (Transfer.Prog.models_push _ (fun ρ => (World → ℝ) → Prop) Menu _ m _ q8 (@Transfer.Prog.models_empty q1) q9 :); have q15 := (fun (q10 : ShelfModel.Sample → (World → ℝ) → Prop)
                                         (q11 : Rep q1 n q10) => have q13 := (Transfer.Prog.models_push _ (fun ρ => (World → ℝ) → Prop) Menu _ n _ q10 q12 q11 :); have q14 := (Transfer.Prog.fits _ (fun ρ => (World → ℝ) → Prop) (fun ρ r =>
                                         ρ.1.2 r ∨ ρ.2 r) _ Menu _ q13 q7 :); (Transfer.doneBase q1 _ q14 :) :); (Transfer.dischargeFixed _ _ Menu _ _ q7 q15 :) :); (Transfer.dischargeFixed _ _ Menu _ _ q7 q16 :)
                                       exact Transfer.doneClose _ _ q17))

theorem mem_either : r ∈ either m n ↔ r ∈ m ∨ r ∈ n := by (suffices q0 : ∀ {m n : (World → ℝ) → Prop} {r : World → ℝ}, (fun r => m r ∨ n r) r ↔ m r ∨ n r from (by
                                                              set_option backward.isDefEq.respectTransparency false in
                                                              let q2 := GermKit.U.standard Type
                                                              let q7 := fixed Prop
                                                              have q32 := fun (q16 : ShelfModel.Stage) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q16)
                                                                (@Transfer.tr_std q16 Type World) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ (fixed ℝ) _ (fun i => ℝ) q17 (@Transfer.tr_std q16 Type ℝ) :);
                                                                have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ Read _ (fun i => World → ℝ)
                                                                (@Transfer.Prog.models_empty q16) q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ q7 _ (fun i => Prop) q20 (@Transfer.tr_std q16 Type Prop) :);
                                                                have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q21 :); have q31 := (fun (q23 : ShelfModel.Sample → (World → ℝ) → Prop) (q24 : Rep q16 m q23) =>
                                                                have q27 := (Transfer.Prog.models_push _ (fun ρ => (World → ℝ) → Prop) Menu _ m _ q23 (@Transfer.Prog.models_empty q16) q24 :); have q30 := (fun
                                                                (q25 : ShelfModel.Sample → (World → ℝ) → Prop) (q26 : Rep q16 n q25) => have q28 := (Transfer.Prog.models_push _ (fun ρ => (World → ℝ) → Prop) Menu _ n _ q25 q27 q26 :);
                                                                have q29 := (Transfer.Prog.fits _ (fun ρ => (World → ℝ) → Prop) (fun ρ r => ρ.1.2 r ∨ ρ.2 r) _ Menu _ q28 q22 :); (Transfer.doneBase q16 _ q29 :) :);
                                                                (Transfer.dischargeFixed _ _ Menu _ _ q22 q30 :) :); (Transfer.dischargeFixed _ _ Menu _ _ q22 q31 :)
                                                              have q52 := fun (q1 : ShelfModel.Stage) => have q3 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q1)
                                                                (@Transfer.tr_std q1 Type World) :); have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ (fixed ℝ) _ (fun i => ℝ) q3 (@Transfer.tr_std q1 Type ℝ) :);
                                                                have q5 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ Read _ (fun i => World → ℝ)
                                                                (@Transfer.Prog.models_empty q1) q5 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ q7 _ (fun i => Prop) q6 (@Transfer.tr_std q1 Type Prop) :);
                                                                have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q51 := (fun (q10 : ShelfModel.Sample → (World → ℝ) → Prop) (q11 : Rep q1 m q10) =>
                                                                have q50 := (fun (q12 : ShelfModel.Sample → (World → ℝ) → Prop) (q13 : Rep q1 n q12) => have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q32) _
                                                                (@Transfer.Prog.models_push q1 _ _ _ _ n _ q12 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ m _ q10 (@Transfer.Prog.models_empty q1) q11) q13) :);
                                                                have q34 := (@Transfer.Prog.models_push q1 ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Read q7) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
                                                                Type) q2 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q2 Transfer.Prog.empty Read) q7) (either m n) (fun i => ⟨⟨PUnit.unit, World → ℝ⟩, Prop⟩) (fun i r =>
                                                                q10 i r ∨ q12 i r) q8 q33 :); have q49 := (fun (q14 : ShelfModel.Sample → World → ℝ) (q15 : Rep q1 r q14) => have q35 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                ρ.1.1.2) Read _ r _ q14 q34 q15 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Read q7 (either m n) r) _ q35 :); have q37 := (Transfer.Prog.models_push _
                                                                (fun ρ => Prop) q7 _ (ieval (either m n) r) _ (fun i => q10 i (q14 i) ∨ q12 i (q14 i)) (@Transfer.Prog.models_empty q1) q36 :); have q38 := (Transfer.Prog.tr_readProp _
                                                                (fun ρ => ρ.2) _ _ q37 :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Read q7 m r) _ (@Transfer.Prog.models_push q1 _ _ _ _ r _ q14
                                                                (@Transfer.Prog.models_push q1 _ _ _ _ m _ q10 q8 q11) q15) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Prop) q7 _ (ieval m r) _ (fun i => q10 i (q14 i))
                                                                (@Transfer.Prog.models_empty q1) q39 :); have q41 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q40 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                (@ieval._proof_1 Read q7 n r) _ (@Transfer.Prog.models_push q1 _ _ _ _ r _ q14 (@Transfer.Prog.models_push q1 _ _ _ _ n _ q12 q8 q13) q15) :);
                                                                have q43 := (Transfer.Prog.models_push _ (fun ρ => Prop) q7 _ (ieval n r) _ (fun i => q12 i (q14 i)) (@Transfer.Prog.models_empty q1) q42 :);
                                                                have q44 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q43 :); have q45 := (Transfer.tr_iff (r ∈ either m n) _ _ _ q38 (Transfer.tr_or (r ∈ m) (r ∈ n) _ _ q41 q44) :);
                                                                have q47 := (fun (q46 : ShelfModel.Sample) => @q0 (q10 q46) (q12 q46) (q14 q46) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q45 q47) :) :);
                                                                (Transfer.dischargeFixed _ _ Read _ _ q5 q49 :) :); (Transfer.dischargeFixed _ _ Menu _ _ q9 q50 :) :); (Transfer.dischargeFixed _ _ Menu _ _ q9 q51 :)
                                                              exact Transfer.doneClose _ _ q52); clear r m n mem_either; intro m n r); rfl

theorem Offers.either (om : Offers S m x) (on : Offers S n y) :
    Offers S (either m n) (max x y) where
  safe r h := (mem_either.mp h).elim (om.safe r) (on.safe r)
  le r h := by
    rw [Scale.R.val_max]
    rcases mem_either.mp h with h|h
    · exact (om.le r h).trans (.of_le (le_max_left ..))
    · exact (on.le r h).trans (.of_le (le_max_right ..))
  attain := by
    rcases le_total x y with h|h
    · rw [max_eq_right h]
      obtain ⟨r,hr,e⟩ := on.attain
      exact ⟨r, mem_either.mpr (.inr hr), e⟩
    · rw [max_eq_left h]
      obtain ⟨r,hr,e⟩ := om.attain
      exact ⟨r, mem_either.mpr (.inl hr), e⟩

end Oracle

namespace Reward
open Oracle

variable {I : Obj} {f g : I → G.R}

theorem add (hf : Reward f) (hg : Reward g) : Reward (fun i => f i + g i) :=
  let ⟨S,m,om⟩ := hf
  let ⟨T,n,on⟩ := hg
  of_menus (hm := by (set_option backward.isDefEq.respectTransparency false in
           let q5 := GermKit.U.standard Type
           let q17 := Arr I Menu
           have q98 := fun (q1 : ShelfModel.Stage) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type World) :);
             have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (fixed ℝ) _ (fun i => ℝ) q6 (@Transfer.tr_std q1 Type ℝ) :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :);
             have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (fixed Prop) _ (fun i => Prop) q9
             (@Transfer.tr_std q1 Type Prop) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :); have q96 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _
             (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Menu _ (fun i => (World → ℝ) → Prop) q4 q11 :);
             have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q12 :); have q95 := (fun (q14 : Reidx q1) (q15 : (i : ShelfModel.Sample) → q2 (q14.run i) → (World → ℝ) → Prop) (q16 : Rep q14.stage m q15) =>
             have q18 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q14.run i)) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q3 q14) :);
             have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q14.stage) (@Transfer.tr_std q14.stage Type World) :); have q20 := (Transfer.Prog.models_push _ (fun ρ =>
             Type) q5 _ (fixed ℝ) _ (fun i => ℝ) q19 (@Transfer.tr_std q14.stage Type ℝ) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Read _
             (fun i => World → ℝ) (@Transfer.Prog.models_empty q14.stage) q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (fixed Prop) _ (fun i => Prop) q22 (@Transfer.tr_std q14.stage Type Prop) :);
             have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Menu _ (fun i => (World → ℝ) → Prop) q18 q24 :);
             have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q25 :); have q94 := (fun (q27 : Reidx q14.stage) (q28 : (i : ShelfModel.Sample) → q2 (q14.run (q27.run i)) → (World → ℝ) → Prop)
             (q29 : Rep q27.stage n q28) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q14.run (q27.run i))) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx
             (Rep.reidx q3 q14) q27) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q27.stage) (@Transfer.tr_std q27.stage Type World) :);
             have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (fixed ℝ) _ (fun i => ℝ) q31 (@Transfer.tr_std q27.stage Type ℝ) :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q32 :);
             have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty q27.stage) q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (fixed Prop) _ (fun i =>
             Prop) q34 (@Transfer.tr_std q27.stage Type Prop) :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Menu _ (fun i =>
             (World → ℝ) → Prop) q30 q36 :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q37 :); have q88 := (fun (q39 : Obj.El q17) (q40 : Reidx q27.stage) (q41 : (i : ShelfModel.Sample) → q2 (q14.run (q27.run
             (q40.run i))) → (World → ℝ) → Prop) (q42 : Rep q40.stage q39 q41) => have q86 := (fun (q43 : Obj.El I) (q44 : Reidx q40.stage) (q45 : (i : ShelfModel.Sample) → q2 (q14.run (q27.run (q40.run (q44.run i)))))
             (q46 : Rep q44.stage q43 q45) => have q63 := (fun (q47 : ShelfModel.Stage) => have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q47)
             (@Transfer.tr_std q47 Type World) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (fixed ℝ) _ (fun i => ℝ) q48 (@Transfer.tr_std q47 Type ℝ) :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ =>
             ρ.1.2 → ρ.2) _ _ q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty q47) q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _
             (fixed Prop) _ (fun i => Prop) q51 (@Transfer.tr_std q47 Type Prop) :); have q53 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q52 :); have q62 := (fun (q54 : ShelfModel.Sample → (World → ℝ) → Prop) (q55 : Rep q47
             (ieval m q43) q54) => have q58 := (Transfer.Prog.models_push _ (fun ρ => (World → ℝ) → Prop) Menu _ (ieval m q43) _ q54 (@Transfer.Prog.models_empty q47) q55 :); have q61 := (fun (q56 : ShelfModel.Sample → (World → ℝ) → Prop)
             (q57 : Rep q47 (ieval n q43) q56) => have q59 := (Transfer.Prog.models_push _ (fun ρ => (World → ℝ) → Prop) Menu _ (ieval n q43) _ q56 q58 q57 :); have q60 := (Transfer.Prog.fits _ (fun ρ => (World → ℝ) → Prop) (fun ρ f =>
             ∃ r s, ρ.1.2 r ∧ ρ.2 s ∧ r + s = f) _ Menu _ q59 q53 :); (Transfer.doneBase q47 _ q60 :) :); (Transfer.dischargeFixed _ _ Menu _ _ q53 q61 :) :); (Transfer.dischargeFixed _ _ Menu _ _ q53 q62 :) :);
             have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q44.stage) (@Transfer.tr_std q44.stage Type World) :); have q65 := (Transfer.Prog.models_push _ (fun ρ =>
             Type) q5 _ (fixed ℝ) _ (fun i => ℝ) q64 (@Transfer.tr_std q44.stage Type ℝ) :); have q66 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Read _
             (fun i => World → ℝ) (@Transfer.Prog.models_empty q44.stage) q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (fixed Prop) _ (fun i => Prop) q67 (@Transfer.tr_std q44.stage Type Prop) :);
             have q69 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q68 :); have q70 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q14) q27) q40) q44 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
             (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q14.run (q27.run (q40.run (q44.run i))))) (@Transfer.Prog.models_empty q44.stage) q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Menu _ (fun i =>
             (World → ℝ) → Prop) q71 q69 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q17 _ m _ (fun i => q15 (q27.run (q40.run (q44.run i)))) q72 (@Rep.reidx _ q17 _ m _ (@Rep.reidx _ q17 _ m _
             (@Rep.reidx _ q17 _ m q15 q16 q27) q40) q44) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q43 _ q45 q73 q46 :); have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I Menu m q43) _ q74 :);
             have q76 := (Transfer.Prog.models_push _ (fun ρ => (World → ℝ) → Prop) Menu _ (ieval m q43) _ (fun i => q15 (q27.run (q40.run (q44.run i))) (q45 i)) (@Transfer.Prog.models_empty q44.stage) q75 :);
             have q77 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q17 _ n _ (fun i => q28 (q40.run (q44.run i))) q72 (@Rep.reidx _ q17 _ n _ (@Rep.reidx _ q17 _ n q28 q29 q40) q44) :); have q78 := (Transfer.Prog.models_push _
             (fun ρ => ρ.1.1.2) I _ q43 _ q45 q77 q46 :); have q79 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I Menu n q43) _ q78 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => (World → ℝ) → Prop) Menu _ (ieval n q43) _
             (fun i => q28 (q40.run (q44.run i)) (q45 i)) q76 q79 :); have q81 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q63) _ q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q17 _ q39 _ (fun i =>
             q41 (q44.run i)) q72 (@Rep.reidx _ q17 _ q39 q41 q42 q44) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q43 _ q45 q82 q46 :); have q84 := (Transfer.Prog.rep_read _ _ _ _ _
             (@ieval._proof_1 I Menu q39 q43) _ q83 :); (Transfer.tr_eq _ _ (plus (ieval m q43) (ieval n q43)) (ieval q39 q43) _ _ q81 q84 :) :); (Transfer.tr_all _ _ (fun i => plus (ieval m i) (ieval n i) = ieval q39 i) (fun i i_1 =>
             (fun f => ∃ r s, q15 (q27.run (q40.run i)) i_1 r ∧ q28 (q40.run i) i_1 s ∧ r + s = f) = q41 i i_1) (Rep.reidx (Rep.reidx (Rep.reidx q3 q14) q27) q40) q86 :) :); have q89 := (@Transfer.tr_ex q27.stage q17 (fun i => q2 (q14.run
             (q27.run i)) → (World → ℝ) → Prop) (fun g => ∀ (i : Obj.El I), plus (ieval m i) (ieval n i) = ieval g i) (fun i g => ∀ (i_1 : q2 (q14.run (q27.run i))), (fun f => ∃ r s, q15
             (q27.run i) i_1 r ∧ q28 i i_1 s ∧ r + s = f) = g i_1) q38 q88 :); have q92 := (fun (q90 : ShelfModel.Sample) => @AutoInt.solve (q2 (q14.run (q27.run q90))) ((World → ℝ) → Prop) (fun i f => ∃ r s, q15
             (q27.run q90) i r ∧ q28 q90 i s ∧ r + s = f) :); (Transfer.doneBase q27.stage _ (Transfer.finish _ _ q89 q92) :) :); (Transfer.discharge _ _ q17 _ _ q26 q94 :) :); (Transfer.discharge _ _ q17 _ _ q13 q95 :) :);
             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q96 :)
           exact AutoInt.of_spec (Transfer.doneClose _ _ q98))) (S.inter T) (fun i => plus (m i) (n i))
    (fun i => ((om i).left T).plus ((on i).right S))

theorem sub (hf : Reward f) (hg : Global g) : Reward (fun i => f i - g i) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg.reward

theorem mul_left (hf : Reward f) (hg : Global g) (nn : ∀ i, 0 ≤ g i) :
    Reward (fun i => g i * f i) :=
  let ⟨S,m,om⟩ := hf
  let ⟨r,hr,e⟩ := hg.lift_nonneg nn
  of_menus (hm := by (set_option backward.isDefEq.respectTransparency false in
           let q5 := GermKit.U.standard Type
           have q94 := fun (q1 : ShelfModel.Stage) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type World) :);
             have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (fixed ℝ) _ (fun i => ℝ) q6 (@Transfer.tr_std q1 Type ℝ) :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :);
             have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (fixed Prop) _ (fun i => Prop) q9
             (@Transfer.tr_std q1 Type Prop) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :); have q92 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _
             (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Menu _ (fun i => (World → ℝ) → Prop) q4 q11 :);
             have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q12 :); have q91 := (fun (q14 : Reidx q1) (q15 : (i : ShelfModel.Sample) → q2 (q14.run i) → (World → ℝ) → Prop) (q16 : Rep q14.stage m q15) =>
             have q17 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q14.run i)) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q3 q14) :);
             have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (fixed ℝ) _ (fun i => ℝ) q17 (@Transfer.tr_std q14.stage Type ℝ) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q18 :); have q89 := (fun
             (q20 : Reidx q14.stage) (q21 : (i : ShelfModel.Sample) → q2 (q14.run (q20.run i)) → ℝ) (q22 : Rep q20.stage r q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i =>
             q2 (q14.run (q20.run i))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx q3 q14) q20) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Worlds _ (fun i => World)
             (@Transfer.Prog.models_empty q20.stage) (@Transfer.tr_std q20.stage Type World) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (fixed ℝ) _ (fun i => ℝ) q24 (@Transfer.tr_std q20.stage Type ℝ) :);
             have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty q20.stage) q26 :);
             have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (fixed Prop) _ (fun i => Prop) q27 (@Transfer.tr_std q20.stage Type Prop) :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q28 :);
             have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Menu _ (fun i => (World → ℝ) → Prop) q23 q29 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q30 :); have q83 := (fun (q32 : Obj.El
             (Arr I Menu)) (q33 : Reidx q20.stage) (q34 : (i : ShelfModel.Sample) → q2 (q14.run (q20.run (q33.run i))) → (World → ℝ) → Prop) (q35 : Rep q33.stage q32 q34) => have q81 := (fun (q36 : Obj.El I) (q37 : Reidx q33.stage)
             (q38 : (i : ShelfModel.Sample) → q2 (q14.run (q20.run (q33.run (q37.run i))))) (q39 : Rep q37.stage q36 q38) => have q57 := (fun (q40 : ShelfModel.Stage) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Worlds _
             (fun i => World) (@Transfer.Prog.models_empty q40) (@Transfer.tr_std q40 Type World) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (fixed ℝ) _ (fun i => ℝ) q41 (@Transfer.tr_std q40 Type ℝ) :);
             have q43 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty q40) q43 :);
             have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (fixed Prop) _ (fun i => Prop) q44 (@Transfer.tr_std q40 Type Prop) :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q45 :); have q56 := (fun
             (q47 : ShelfModel.Sample → (World → ℝ) → Prop) (q48 : Rep q40 (ieval m q36) q47) => have q51 := (Transfer.Prog.models_push _ (fun ρ => (World → ℝ) → Prop) Menu _ (ieval m q36) _ q47 (@Transfer.Prog.models_empty q40) q48 :);
             have q54 := (fun (q49 : ShelfModel.Sample → ℝ) (q50 : Rep q40 (ieval r q36) q49) => have q52 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (ieval r q36) _ q49 q51 q50 :); have q53 := (Transfer.Prog.fits _ (fun ρ =>
             (World → ℝ) → Prop) (fun ρ f => ∃ r, ρ.1.2 r ∧ ρ.2 • r = f) _ Menu _ q52 q46 :); (Transfer.doneBase q40 _ q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q40 Type ℝ) q54 :) :);
             (Transfer.dischargeFixed _ _ Menu _ _ q46 q56 :) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q37.stage) (@Transfer.tr_std q37.stage Type World) :);
             have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (fixed ℝ) _ (fun i => ℝ) q58 (@Transfer.tr_std q37.stage Type ℝ) :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q59 :);
             have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty q37.stage) q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (fixed Prop) _ (fun i =>
             Prop) q61 (@Transfer.tr_std q37.stage Type Prop) :); have q63 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q62 :); have q64 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q14) q20) q33) q37 :);
             have q65 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q14.run (q20.run (q33.run (q37.run i))))) (@Transfer.Prog.models_empty q37.stage) q64 :);
             have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Menu _ (fun i => (World → ℝ) → Prop) q65 q63 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I Menu) _ m _ (fun i => q15 (q20.run (q33.run
             (q37.run i)))) q66 (@Rep.reidx _ _ _ m _ (@Rep.reidx _ _ _ m _ (@Rep.reidx _ _ _ m q15 q16 q20) q33) q37) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q36 _ q38 q67 q39 :);
             have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I Menu m q36) _ q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => (World → ℝ) → Prop) Menu _ (ieval m q36) _ (fun i => q15 (q20.run (q33.run (q37.run i)))
             (q38 i)) (@Transfer.Prog.models_empty q37.stage) q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (fixed ℝ) _ (fun i => ℝ) q65 (@Transfer.tr_std q37.stage Type ℝ) :);
             have q72 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed ℝ)) _ r _ (fun i => q21 (q33.run (q37.run i))) q71 (Rep.reidx (Rep.reidx q22 q33) q37) :); have q73 := (Transfer.Prog.models_push _ (fun ρ =>
             ρ.1.1.2) I _ q36 _ q38 q72 q39 :); have q74 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed ℝ) r q36) _ q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (ieval r q36) _ (fun i => q21
             (q33.run (q37.run i)) (q38 i)) q70 q74 :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q57) _ q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I Menu) _ q32 _ (fun i => q34
             (q37.run i)) q66 (@Rep.reidx _ _ _ q32 q34 q35 q37) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q36 _ q38 q77 q39 :); have q79 := (Transfer.Prog.rep_read _ _ _ _ _
             (@ieval._proof_1 I Menu q32 q36) _ q78 :); (Transfer.tr_eq _ _ (times (ieval r q36) (ieval m q36)) (ieval q32 q36) _ _ q76 q79 :) :); (Transfer.tr_all _ _ (fun i => times (ieval r i) (ieval m i) = ieval q32 i) (fun i i_1 =>
             (fun f => ∃ r, q15 (q20.run (q33.run i)) i_1 r ∧ q21 (q33.run i) i_1 • r = f) = q34 i i_1) (Rep.reidx (Rep.reidx (Rep.reidx q3 q14) q20) q33) q81 :) :); have q84 := (@Transfer.tr_ex q20.stage (Arr I Menu) (fun i => q2 (q14.run
             (q20.run i)) → (World → ℝ) → Prop) (fun g => ∀ (i : Obj.El I), times (ieval r i) (ieval m i) = ieval g i) (fun i g => ∀ (i_1 : q2 (q14.run (q20.run i))), (fun f => ∃ r, q15
             (q20.run i) i_1 r ∧ q21 i i_1 • r = f) = g i_1) q31 q83 :); have q87 := (fun (q85 : ShelfModel.Sample) => @AutoInt.solve (q2 (q14.run (q20.run q85))) ((World → ℝ) → Prop) (fun i f => ∃ r, q15
             (q20.run q85) i r ∧ q21 q85 i • r = f) :); (Transfer.doneBase q20.stage _ (Transfer.finish _ _ q84 q87) :) :); (Transfer.discharge _ _ (Arr I (fixed ℝ)) _ _ q19 q89 :) :); (Transfer.discharge _ _ (Arr I Menu) _ _ q13 q91 :) :);
             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q92 :)
           exact AutoInt.of_spec (Transfer.doneClose _ _ q94))) S (fun i => times (r i) (m i))
    (fun i => (om i).times (hr i) (e i))

theorem mul_right (hf : Reward f) (hg : Global g) (nn : ∀ i, 0 ≤ g i) :
    Reward (fun i => f i * g i) :=
  (hf.mul_left hg nn).congr fun _ => mul_comm ..

theorem const_mul (hf : Reward f) {x : G.R} (hx : 0 ≤ x) :
    Reward (fun i => x * f i) :=
  hf.mul_left (.const _) fun _ => hx

theorem mul_const (hf : Reward f) {x : G.R} (hx : 0 ≤ x) :
    Reward (fun i => f i * x) :=
  hf.mul_right (.const _) fun _ => hx

theorem max (hf : Reward f) (hg : Reward g) : Reward (fun i => max (f i) (g i)) :=
  let ⟨S,m,om⟩ := hf
  let ⟨T,n,on⟩ := hg
  of_menus (hm := by (set_option backward.isDefEq.respectTransparency false in
           let q5 := GermKit.U.standard Type
           let q17 := Arr I Menu
           have q98 := fun (q1 : ShelfModel.Stage) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type World) :);
             have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (fixed ℝ) _ (fun i => ℝ) q6 (@Transfer.tr_std q1 Type ℝ) :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :);
             have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (fixed Prop) _ (fun i => Prop) q9
             (@Transfer.tr_std q1 Type Prop) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :); have q96 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _
             (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Menu _ (fun i => (World → ℝ) → Prop) q4 q11 :);
             have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q12 :); have q95 := (fun (q14 : Reidx q1) (q15 : (i : ShelfModel.Sample) → q2 (q14.run i) → (World → ℝ) → Prop) (q16 : Rep q14.stage m q15) =>
             have q18 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q14.run i)) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q3 q14) :);
             have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q14.stage) (@Transfer.tr_std q14.stage Type World) :); have q20 := (Transfer.Prog.models_push _ (fun ρ =>
             Type) q5 _ (fixed ℝ) _ (fun i => ℝ) q19 (@Transfer.tr_std q14.stage Type ℝ) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Read _
             (fun i => World → ℝ) (@Transfer.Prog.models_empty q14.stage) q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (fixed Prop) _ (fun i => Prop) q22 (@Transfer.tr_std q14.stage Type Prop) :);
             have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Menu _ (fun i => (World → ℝ) → Prop) q18 q24 :);
             have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q25 :); have q94 := (fun (q27 : Reidx q14.stage) (q28 : (i : ShelfModel.Sample) → q2 (q14.run (q27.run i)) → (World → ℝ) → Prop)
             (q29 : Rep q27.stage n q28) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q14.run (q27.run i))) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx
             (Rep.reidx q3 q14) q27) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q27.stage) (@Transfer.tr_std q27.stage Type World) :);
             have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (fixed ℝ) _ (fun i => ℝ) q31 (@Transfer.tr_std q27.stage Type ℝ) :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q32 :);
             have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty q27.stage) q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (fixed Prop) _ (fun i =>
             Prop) q34 (@Transfer.tr_std q27.stage Type Prop) :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Menu _ (fun i =>
             (World → ℝ) → Prop) q30 q36 :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q37 :); have q88 := (fun (q39 : Obj.El q17) (q40 : Reidx q27.stage) (q41 : (i : ShelfModel.Sample) → q2 (q14.run (q27.run
             (q40.run i))) → (World → ℝ) → Prop) (q42 : Rep q40.stage q39 q41) => have q86 := (fun (q43 : Obj.El I) (q44 : Reidx q40.stage) (q45 : (i : ShelfModel.Sample) → q2 (q14.run (q27.run (q40.run (q44.run i)))))
             (q46 : Rep q44.stage q43 q45) => have q63 := (fun (q47 : ShelfModel.Stage) => have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q47)
             (@Transfer.tr_std q47 Type World) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (fixed ℝ) _ (fun i => ℝ) q48 (@Transfer.tr_std q47 Type ℝ) :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ =>
             ρ.1.2 → ρ.2) _ _ q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty q47) q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _
             (fixed Prop) _ (fun i => Prop) q51 (@Transfer.tr_std q47 Type Prop) :); have q53 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q52 :); have q62 := (fun (q54 : ShelfModel.Sample → (World → ℝ) → Prop) (q55 : Rep q47
             (ieval m q43) q54) => have q58 := (Transfer.Prog.models_push _ (fun ρ => (World → ℝ) → Prop) Menu _ (ieval m q43) _ q54 (@Transfer.Prog.models_empty q47) q55 :); have q61 := (fun (q56 : ShelfModel.Sample → (World → ℝ) → Prop)
             (q57 : Rep q47 (ieval n q43) q56) => have q59 := (Transfer.Prog.models_push _ (fun ρ => (World → ℝ) → Prop) Menu _ (ieval n q43) _ q56 q58 q57 :); have q60 := (Transfer.Prog.fits _ (fun ρ => (World → ℝ) → Prop) (fun ρ r =>
             ρ.1.2 r ∨ ρ.2 r) _ Menu _ q59 q53 :); (Transfer.doneBase q47 _ q60 :) :); (Transfer.dischargeFixed _ _ Menu _ _ q53 q61 :) :); (Transfer.dischargeFixed _ _ Menu _ _ q53 q62 :) :); have q64 := (Transfer.Prog.models_push _
             (fun ρ => Type) q5 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q44.stage) (@Transfer.tr_std q44.stage Type World) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (fixed ℝ) _ (fun i => ℝ) q64
             (@Transfer.tr_std q44.stage Type ℝ) :); have q66 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Read _ (fun i => World → ℝ)
             (@Transfer.Prog.models_empty q44.stage) q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (fixed Prop) _ (fun i => Prop) q67 (@Transfer.tr_std q44.stage Type Prop) :);
             have q69 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q68 :); have q70 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q14) q27) q40) q44 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
             (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q14.run (q27.run (q40.run (q44.run i))))) (@Transfer.Prog.models_empty q44.stage) q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Menu _ (fun i =>
             (World → ℝ) → Prop) q71 q69 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q17 _ m _ (fun i => q15 (q27.run (q40.run (q44.run i)))) q72 (@Rep.reidx _ q17 _ m _ (@Rep.reidx _ q17 _ m _
             (@Rep.reidx _ q17 _ m q15 q16 q27) q40) q44) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q43 _ q45 q73 q46 :); have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I Menu m q43) _ q74 :);
             have q76 := (Transfer.Prog.models_push _ (fun ρ => (World → ℝ) → Prop) Menu _ (ieval m q43) _ (fun i => q15 (q27.run (q40.run (q44.run i))) (q45 i)) (@Transfer.Prog.models_empty q44.stage) q75 :);
             have q77 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q17 _ n _ (fun i => q28 (q40.run (q44.run i))) q72 (@Rep.reidx _ q17 _ n _ (@Rep.reidx _ q17 _ n q28 q29 q40) q44) :); have q78 := (Transfer.Prog.models_push _
             (fun ρ => ρ.1.1.2) I _ q43 _ q45 q77 q46 :); have q79 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I Menu n q43) _ q78 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => (World → ℝ) → Prop) Menu _ (ieval n q43) _
             (fun i => q28 (q40.run (q44.run i)) (q45 i)) q76 q79 :); have q81 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q63) _ q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q17 _ q39 _ (fun i =>
             q41 (q44.run i)) q72 (@Rep.reidx _ q17 _ q39 q41 q42 q44) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q43 _ q45 q82 q46 :); have q84 := (Transfer.Prog.rep_read _ _ _ _ _
             (@ieval._proof_1 I Menu q39 q43) _ q83 :); (Transfer.tr_eq _ _ (either (ieval m q43) (ieval n q43)) (ieval q39 q43) _ _ q81 q84 :) :); (Transfer.tr_all _ _ (fun i => either (ieval m i) (ieval n i) = ieval q39 i) (fun i i_1 =>
             (fun r => q15 (q27.run (q40.run i)) i_1 r ∨ q28 (q40.run i) i_1 r) = q41 i i_1) (Rep.reidx (Rep.reidx (Rep.reidx q3 q14) q27) q40) q86 :) :); have q89 := (@Transfer.tr_ex q27.stage q17 (fun i => q2 (q14.run
             (q27.run i)) → (World → ℝ) → Prop) (fun g => ∀ (i : Obj.El I), either (ieval m i) (ieval n i) = ieval g i) (fun i g => ∀ (i_1 : q2 (q14.run (q27.run i))), (fun r => q15 (q27.run i) i_1 r ∨ q28 i i_1 r) = g i_1) q38 q88 :);
             have q92 := (fun (q90 : ShelfModel.Sample) => @AutoInt.solve (q2 (q14.run (q27.run q90))) ((World → ℝ) → Prop) (fun i r => q15 (q27.run q90) i r ∨ q28 q90 i r) :); (Transfer.doneBase q27.stage _
             (Transfer.finish _ _ q89 q92) :) :); (Transfer.discharge _ _ q17 _ _ q26 q94 :) :); (Transfer.discharge _ _ q17 _ _ q13 q95 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q96 :)
           exact AutoInt.of_spec (Transfer.doneClose _ _ q98))) (S.inter T) (fun i => either (m i) (n i))
    (fun i => ((om i).left T).either ((on i).right S))

end Reward

/-! ### Coarsening -/

open Oracle
variable {H : Scale} {I : Obj} {f : I → H.R} {g : I → G.R}

theorem Global.coarsen (hf : Global f) (le : G ≤ H)
    (h : ∀ i, (f i).val =ₐ[G.v] (g i).val) :
    Global g :=
  let ⟨r,hr⟩ := hf
  ⟨r,fun i => by (set_option backward.isDefEq.respectTransparency false in
                  have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                  let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                  let q4 := Tropic.Step.one q3
                  have q5 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v H) q4 (ieval r i - Scale.R.val (f i))) (@Iff.refl _) (hr i)
                  let q7 := Tropic.Step.two q3
                  let q8 := ieval r i - Scale.R.val (g i)
                  have q9 := Tropic.Op.subRow q3 (Scale.R.val (f i)) (Scale.R.val (g i))
                  let q10 := Tropic.Step.cost q3 (Scale.v G)
                  have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                  let q12 : (Tropic.Basis q3) := { base := 13, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q10) fun h => q4) (Tropic.fork q3 2 (fun h => Scale.v G) (Tropic.fork q3 3 (fun h =>
                                                     ieval r i - Scale.R.val (f i)) fun h => q8))) (Tropic.fork q3 7 (Tropic.fork q3 5 (fun h => Scale.R.val (g i)) (Tropic.fork q3 6 (fun h => ieval r i) fun h => Scale.R.val
                    (f i) - Scale.R.val (g i))) (Tropic.fork q3 8 (fun h => Scale.R.val (f i)) (Tropic.fork q3 9 (fun h => 2) fun h => Tropic.Op.sub q3 2 (Scale.v G)))) }
                  have q13 := Tropic.spot_intro q3 q12 7 (Scale.R.val (f i) - Scale.R.val (g i)) 13 rfl rfl
                  have q14 := Tropic.spot_intro q3 q12 5 (Scale.R.val (g i)) 13 rfl rfl
                  have q15 := Tropic.spot_intro q3 q12 8 (Scale.R.val (f i)) 13 rfl rfl
                  have q16 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ q15 q9)
                  have q17 := Tropic.spot_intro q3 q12 3 (ieval r i - Scale.R.val (f i)) 13 rfl rfl
                  have q18 := Tropic.spot_intro q3 q12 6 (ieval r i) 13 rfl rfl
                  have q19 := Tropic.Op.subRow q3 (ieval r i) (Scale.R.val (f i))
                  have q20 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q17 _ _ q15 _ _ q18 q19)
                  have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q3 _ q8 _ (@Tropic.spot_intro q3 _ 4 q8 13 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 5 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 6 _ 13 rfl rfl)
                    (@Tropic.Op.subRow q3 _ _)) _ (Tropic.Lin.rzPlus _ _ _ q16 _ q20)
                  have q23 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v G) q4 (Scale.R.val (f i) - Scale.R.val (g i))) (@Iff.refl _) (h i)
                  have q34 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q3 q12 1 q4 13 rfl rfl)
                  have q35 := Tropic.Mag.ofUnit _ _ (Scale.v H) _ (Tropic.Mag.negUnit _ _ _ q34)
                  have q36 := Tropic.spot_intro q3 q12 2 (Scale.v G) 13 rfl rfl
                  have q40 := fun (q38 : Tropic.Good q3 false false q10) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q38)
                  have q49 := Tropic.Lin.ofZero _ _ true q4 _ (@Tropic.Lin.rzPlus q3 q12 _ (@Tropic.Lin.rscale q3 q12 _ _ (@Tropic.spot_intro q3 q12 9 _ 13 rfl rfl) q4 _ (Tropic.spot_intro q3 q12 1 q4 13 rfl rfl) 1 2
                    (@Tropic.Op.castRow q3 2)) _ (@Tropic.Lin.radd q3 q12 _ _ (@Tropic.spot_intro q3 q12 10 _ 13 rfl rfl) _ _ q36 _ _ (@Tropic.spot_intro q3 q12 9 _ 13 rfl rfl) (@Tropic.Op.subRow q3 _ _)))
                  have q50 := Tropic.spot_intro q3 q12 10 (Tropic.Op.sub q3 2 (Scale.v G)) 13 rfl rfl
                  have q51 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 2 (Scale.v G))) (Tropic.Op.leSub q3 2 (Scale.v G)) (Scale.two_le G)
                  have q54 := fun (q48 : ¬Tropic.Promo q3 true q4 (Scale.v G)) => have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q36 q48) (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 13 10))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q50 q51) :); (Tropic.Lin.finish q3 q12 true q4 true (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.spot_intro q3 q12 1 q4 13 rfl rfl) (Tropic.Pack.plus
                                                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                          (Tropic.Pack.spot (Nat.pow 13 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 10)) (Tropic.Pack.spot
                                                                                                          (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                          (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 10))))) (Tropic.Lin.plus _ _ _ _ _ q49 _ q52) 1
                                                                                                          (@Tropic.checked q3 q12 _ 13 rfl rfl) (Tropic.Step.pos_one q3) :)
                  have q55 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q54)
                  have q56 := Tropic.Step.cmp_link _ q7 _ _ q55 (Tropic.Step.cmp_z _ _ _ _ q5)
                  have q57 := Tropic.Mag.weak _ _ _ _ _ _ q36 _ _ (Tropic.spot_intro q3 q12 1 q4 13 rfl rfl) le q56 (Tropic.Mag.rootMark q3 (Scale.v H))
                  have q62 := fun (q1 : ¬AlmostEq (Scale.v G) (ieval r i) (Scale.R.val (g i))) => have q25 := (fun (q24 : ¬Tropic.Cmp q3 (Scale.v G) q4 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q24) :); have q26 := (Tropic.Step.cmp_link _ _ _ _
                    (Classical.byContradiction q25) (Tropic.Step.cmp_z _ _ _ _ q5) :); have q28 := (fun (q22 : Tropic.Cmp q3 q7 q8 (Scale.R.val (f i) - Scale.R.val (g i))) => have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _
                    (Tropic.spot_intro q3 q12 1 q4 13 rfl rfl) q23 (Tropic.Step.cmp_link _ _ _ _ q22 q26) _ (@Tropic.Mag.plus q3 q12 _ _ (@Tropic.Mag.weak q3 q12 _ _ q4 _ (Tropic.spot_intro q3 q12 1 q4 13 rfl rfl) q8 _
                    (@Tropic.spot_intro q3 q12 4 q8 13 rfl rfl) (Classical.byContradiction q25) (Tropic.Step.cmp_z _ _ _ _ q5) (@Tropic.Mag.rootMark q3 _)) _ (@Tropic.Mag.weak q3 q12 _ q7 q8 _
                    (@Tropic.spot_intro q3 q12 4 q8 13 rfl rfl) _ _ q13 q22 q26 (@Tropic.Mag.twoMark q3 _))) (@Tropic.checked q3 q12 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q27 :) :); have q32 := (fun (q6 : ¬Tropic.Cmp q3 q7 q8
                    (ieval r i - Scale.R.val (f i))) => have q29 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q13 q28) (Tropic.Pack.spot (Nat.pow 13 3))
                    (Tropic.Lin.ofSmall _ _ false _ false _ _ q17 q6) :); have q30 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q8 _ q21) _ q29 :); (Tropic.Lin.finish q3 q12 false q8 false (Tropic.Pack.spot (Nat.pow 13 4))
                    (@Tropic.spot_intro q3 _ 4 q8 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                    (Nat.pow 13 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8)))))
                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))))) (Tropic.Pack.plus (Tropic.Pack.spot
                    (Nat.pow 13 7)) (Tropic.Pack.spot (Nat.pow 13 3)))) q30 0 (@Tropic.checked q3 q12 _ 13 rfl rfl) q26 :) :); have q33 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q32) q26 :);
                    have q44 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q12 4 q8 13 rfl rfl) _ _ q17 (Classical.byContradiction q32) q26 (Tropic.Mag.twoMark q3 (Scale.v H)) :); have q46 := (fun (q37 : Tropic.Cmp q3 q7 q10 q4) =>
                    have q41 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q12 0 q10 13 rfl rfl) _ _ (Tropic.spot_intro q3 q12 1 q4 13 rfl rfl) q37 q40 (Tropic.Mag.twoMark q3 (Scale.v H)) :);
                    have q42 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q3 q12 0 q10 13 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q35 _ q41) (@Tropic.checked q3 q12 _ 13 rfl rfl) :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _
                    (Tropic.spot_intro q3 q12 1 q4 13 rfl rfl) _ _ (Tropic.spot_intro q3 q12 4 q8 13 rfl rfl) (Classical.byContradiction q25) (Tropic.Step.cmp_z _ _ _ _ q5) q42 :); have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _ q17 _ _
                    (Tropic.spot_intro q3 q12 1 q4 13 rfl rfl) q5 q33 _ (Tropic.Mag.plus _ _ _ _ q43 _ q44) (@Tropic.checked q3 q12 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q45 :) :); have q47 := (Tropic.Mag.weak _ _ _ q7 _ _
                    (Tropic.spot_intro q3 q12 0 q10 13 rfl rfl) _ _ q36 (Tropic.Step.cost_ub _ _ q46) q40 (Tropic.Mag.twoMark q3 (Scale.v H)) :); have q58 := (Tropic.Mag.plus _ _ _ _ q35 _ (Tropic.Mag.plus _ _ _ _ q47 _ q57) :);
                    have q59 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q3 q12 0 q10 13 rfl rfl) _ q58 (@Tropic.checked q3 q12 _ 13 rfl rfl) :); have q60 := (Tropic.Mag.weak _ _ _ _ _ _
                    (Tropic.spot_intro q3 q12 1 q4 13 rfl rfl) _ _ (Tropic.spot_intro q3 q12 4 q8 13 rfl rfl) (Classical.byContradiction q25) (Tropic.Step.cmp_z _ _ _ _ q5) q59 :); have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _
                    (@Tropic.spot_intro _ _ 3 _ 13 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl) q5 q33 _ (Tropic.Mag.plus _ _ _ _ q60 _ q44) (@Tropic.checked q3 q12 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q61 :)
                  exact Classical.byContradiction q62)⟩

theorem Reward.coarsen (hf : Reward f) (le : G ≤ H)
    (h : ∀ i, (f i).val =ₐ[G.v] (g i).val) :
    Reward g := by
  by_cases l : Low H
  swap
  · exact ((hf.global_of_high l).coarsen le h).reward
  have l' : Low G := by (set_option backward.isDefEq.respectTransparency false in
                         have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                         let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                         let q5 := Tropic.Step.one q4
                         have q7 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v H) precision q5) (Iff.refl (¬Grow (Scale.v H) precision 1)) l
                         let q9 := Tropic.Step.cost q4 (Scale.v G)
                         have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                         let q11 := Tropic.Op.sub q4 2 (Scale.v G)
                         let q12 : (Tropic.Basis q4) := { base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q9) (Tropic.fork q4 1 (fun h => q5) fun h => Scale.v G)) (Tropic.fork q4 3 (fun h => precision) (Tropic.fork q4 4
                           (fun h => 2) fun h => q11)) }
                         have q13 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q12 1 q5 11 rfl rfl)
                         have q14 := Tropic.Mag.ofUnit _ _ (Scale.v H) _ (Tropic.Mag.negUnit _ _ _ q13)
                         have q15 := Tropic.spot_intro q4 q12 2 (Scale.v G) 11 rfl rfl
                         let q17 := Tropic.Step.two q4
                         have q20 := fun (q18 : Tropic.Good q4 false false q9) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q18)
                         have q28 := Tropic.Lin.ofZero _ _ true q5 _ (@Tropic.Lin.rzPlus q4 q12 _ (@Tropic.Lin.rscale q4 q12 _ _ (@Tropic.spot_intro q4 q12 4 _ 11 rfl rfl) q5 _ (Tropic.spot_intro q4 q12 1 q5 11 rfl rfl) 1 2
                           (@Tropic.Op.castRow q4 2)) _ (@Tropic.Lin.radd q4 q12 q11 _ (@Tropic.spot_intro q4 q12 5 q11 11 rfl rfl) _ _ q15 _ _ (@Tropic.spot_intro q4 q12 4 _ 11 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
                         have q29 := @Iff.mp _ (Tropic.Good q4 true true q11) (Tropic.Op.leSub q4 2 (Scale.v G)) (Scale.two_le G)
                         have q30 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (Tropic.spot_intro q4 q12 5 q11 11 rfl rfl) q29
                         have q33 := fun (q27 : ¬Tropic.Promo q4 true q5 (Scale.v G)) => have q31 := (Tropic.Lin.plus q4 q12 true q5 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q15 q27)
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) q30 :); (Tropic.Lin.finish q4 q12 true q5 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q4 q12 1 q5 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                           (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2)))
                                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                           (Nat.pow 11 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))))
                                                                                           (Tropic.Lin.plus _ _ _ _ _ q28 _ q31) 1 (@Tropic.checked q4 q12 _ 11 rfl rfl) (Tropic.Step.pos_one q4) :)
                         have q34 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q33)
                         have q39 := Tropic.checked q4 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1))
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) 11 rfl rfl
                         have q41 := fun (q1 : ¬Low G) => have q6 := (fun (q2 : ¬Tropic.Cmp q4 (Scale.v G) precision q5) => q1 (@Iff.mpr _ _ (@Iff.refl _) q2) :); have q8 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q6)
                           (Tropic.Step.cmp_z _ _ _ _ q7) :); have q25 := (fun (q16 : Tropic.Cmp q4 q17 q9 q5) => have q21 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q12 0 q9 11 rfl rfl) _ _
                           (Tropic.spot_intro q4 q12 1 q5 11 rfl rfl) q16 q20 (Tropic.Mag.twoMark q4 (Scale.v H)) :); have q22 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q12 0 q9 11 rfl rfl) _
                           (Tropic.Mag.plus _ _ _ _ q14 _ q21) (@Tropic.checked q4 q12 _ 11 rfl rfl) :); have q23 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q12 3 precision 11 rfl rfl) _ _
                           (Tropic.spot_intro q4 q12 1 q5 11 rfl rfl) (Classical.byContradiction q6) (Tropic.Step.cmp_z _ _ _ _ q7) q22 :); have q24 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q12 1 q5 11 rfl rfl) _ _
                           (Tropic.spot_intro q4 q12 3 precision 11 rfl rfl) q7 q8 _ q23 (@Tropic.checked q4 q12 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q24 :) :); have q26 := (Tropic.Mag.weak q4 q12 (Scale.v H) q17 q9 (Tropic.Pack.spot
                           (Nat.pow 11 0)) (Tropic.spot_intro q4 q12 0 q9 11 rfl rfl) (Scale.v G) (Tropic.Pack.spot (Nat.pow 11 2)) q15 (Tropic.Step.cost_ub _ _ q25) q20 (Tropic.Mag.twoMark q4 (Scale.v H)) :);
                           have q35 := (Tropic.Mag.weak _ _ _ _ _ _ q15 _ _ (Tropic.spot_intro q4 q12 1 q5 11 rfl rfl) le (Tropic.Step.cmp_link _ q17 _ _ q34 q8) (Tropic.Mag.rootMark q4 (Scale.v H)) :);
                           have q36 := (Tropic.Mag.plus _ _ _ _ q14 _ (Tropic.Mag.plus _ _ _ _ q26 _ q35) :); have q37 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 _ 11 rfl rfl) _ q36
                           (@Tropic.checked q4 q12 _ 11 rfl rfl) :); have q38 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q12 3 precision 11 rfl rfl) _ _ (Tropic.spot_intro q4 q12 1 q5 11 rfl rfl) (Classical.byContradiction q6)
                           (Tropic.Step.cmp_z _ _ _ _ q7) q37 :); have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q12 1 q5 11 rfl rfl) _ _ (Tropic.spot_intro q4 q12 3 precision 11 rfl rfl) q7 q8 _ q38 q39 :);
                           (Tropic.Mag.finish _ _ q40 :)
                         exact Classical.byContradiction q41)
  obtain ⟨S,m,o⟩ := hf
  refine ⟨S,m,fun i => ⟨fun r hr => ?_,fun r hr => ?_,?_⟩⟩
  · exact ⟨fun _ => ((o i).safe r hr).guard l, fun n => (n l').elim⟩
  · (set_option backward.isDefEq.respectTransparency false in
     let q2 := master.eval r
     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
     let q5 := Tropic.Step.one q4
     let q6 := q2 - Scale.R.val (f i)
     let q7 := Max.max q6 0
     have q8 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v H) q5 q7) (@Iff.refl _) (Offers.le (o i) _ hr)
     let q10 := q2 - Scale.R.val (g i)
     let q11 := Max.max q10 0
     let q12 := Tropic.Step.zero q4
     let q13 := Tropic.Op.sub q4 q11 q12
     let q14 := Tropic.Step.cost q4 (Scale.v G)
     let q15 := Tropic.Op.sub q4 q11 q10
     let q16 := Scale.R.val (f i) - Scale.R.val (g i)
     have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q18 := Tropic.Op.sub q4 2 (Scale.v G)
     let q19 : (Tropic.Basis q4) := { base := 25, env := Tropic.fork q4 7 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q14) fun h => q5) (Tropic.fork q4 2 (fun h => Scale.v G) fun h => q7)) (Tropic.fork q4 5
                                        (Tropic.fork q4 4 (fun h => q11) fun h => q13) (Tropic.fork q4 6 (fun h => q10) fun h => Scale.R.val (g i)))) (Tropic.fork q4 11 (Tropic.fork q4 9 (Tropic.fork q4 8 (fun h => q2) fun h => q15)
       (Tropic.fork q4 10 (fun h => q12) fun h => q16)) (Tropic.fork q4 13 (Tropic.fork q4 12 (fun h => Scale.R.val (f i)) fun h => q6) (Tropic.fork q4 14 (fun h => Tropic.Op.sub q4 q7 q6) (Tropic.fork q4 15 (fun h => 2) fun h => q18)))) }
     have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q19 9 q15 25 rfl rfl) _ _ (Tropic.spot_intro q4 q19 6 q10 25 rfl rfl) _ _ (Tropic.spot_intro q4 q19 4 q11 25 rfl rfl) (Tropic.Op.subRow q4 q11 q10)
     have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q19 5 q13 25 rfl rfl) _ _ (Tropic.spot_intro q4 q19 10 q12 25 rfl rfl) _ _ (Tropic.spot_intro q4 q19 4 q11 25 rfl rfl) (Tropic.Op.subRow q4 q11 q12)
     have q22 := Tropic.Lin.rzPlus _ _ _ q20 _ (Tropic.Lin.rzNeg _ _ _ q21)
     have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ q10 _ (@Tropic.spot_intro q4 _ 6 q10 25 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 7 _ 25 rfl rfl) q2 _ (@Tropic.spot_intro q4 _ 8 q2 25 rfl rfl)
       (@Tropic.Op.subRow q4 q2 _))) _ q22
     have q24 := Tropic.spot_intro q4 q19 7 (Scale.R.val (g i)) 25 rfl rfl
     have q25 := Tropic.spot_intro q4 q19 12 (Scale.R.val (f i)) 25 rfl rfl
     have q26 := Tropic.Op.subRow q4 (Scale.R.val (f i)) (Scale.R.val (g i))
     have q27 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q19 11 q16 25 rfl rfl) _ _ q24 _ _ q25 q26
     have q28 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q19 13 q6 25 rfl rfl) _ _ q25 _ _ (Tropic.spot_intro q4 q19 8 q2 25 rfl rfl) (Tropic.Op.subRow q4 q2 (Scale.R.val (f i)))
     have q29 := Tropic.Lin.rzPlus _ _ _ q28 _ (@Tropic.Lin.rzNeg q4 q19 _ (@Tropic.Lin.radd q4 q19 _ _ (@Tropic.spot_intro q4 q19 14 _ 25 rfl rfl) q6 _ (Tropic.spot_intro q4 q19 13 q6 25 rfl rfl) q7 _
       (@Tropic.spot_intro q4 q19 3 q7 25 rfl rfl) (@Tropic.Op.subRow q4 q7 q6)))
     have q30 := Tropic.Lin.rzPlus _ _ _ q23 _ (Tropic.Lin.rzPlus _ _ _ q27 _ q29)
     have q31 := Tropic.Step.of_zero _ _ false (@Eq.refl (Obj.El (fixed ℝ)) q12)
     have q32 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q4 q19 10 q12 25 rfl rfl) q31
     let q35 := Tropic.Step.two q4
     have q39 := Tropic.Lin.ofGood _ _ false q11 false _ _ (Tropic.spot_intro q4 q19 10 q12 25 rfl rfl) rfl
     have q43 := Tropic.checked q4 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 25 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 5)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 4)) 1))) 25 rfl rfl
     have q53 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q5 q16) (@Iff.refl _) (h i)
     have q62 := Tropic.Lin.ofGood _ _ true q13 false _ _ (@Tropic.spot_intro q4 q19 14 _ 25 rfl rfl) (Tropic.Op.maxX q4 q6 q12)
     have q72 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q19 1 q5 25 rfl rfl)
     have q73 := Tropic.Mag.ofUnit _ _ (Scale.v H) _ (Tropic.Mag.negUnit _ _ _ q72)
     have q74 := Tropic.spot_intro q4 q19 2 (Scale.v G) 25 rfl rfl
     have q78 := fun (q76 : Tropic.Good q4 false false q14) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q76)
     have q87 := Tropic.Lin.ofZero _ _ true q5 _ (@Tropic.Lin.rzPlus q4 q19 _ (@Tropic.Lin.rscale q4 q19 _ _ (@Tropic.spot_intro q4 q19 15 _ 25 rfl rfl) q5 _ (Tropic.spot_intro q4 q19 1 q5 25 rfl rfl) 1 2 (@Tropic.Op.castRow q4 2)) _
       (@Tropic.Lin.radd q4 q19 q18 _ (@Tropic.spot_intro q4 q19 16 q18 25 rfl rfl) _ _ q74 _ _ (@Tropic.spot_intro q4 q19 15 _ 25 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
     have q88 := @Iff.mp _ (Tropic.Good q4 true true q18) (Tropic.Op.leSub q4 2 (Scale.v G)) (Scale.two_le G)
     have q89 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (Tropic.spot_intro q4 q19 16 q18 25 rfl rfl) q88
     have q92 := fun (q86 : ¬Tropic.Promo q4 true q5 (Scale.v G)) => have q90 := (Tropic.Lin.plus q4 q19 true q5 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q74 q86) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 25 16))) q89 :); (Tropic.Lin.finish q4 q19 true q5 true (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.spot_intro q4 q19 1 q5 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                      (Tropic.Pack.spot (Nat.pow 25 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 16))
                                                      (Tropic.Pack.spot (Nat.pow 25 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))) (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 25 16))))) (Tropic.Lin.plus _ _ _ _ _ q87 _ q90) 1 (@Tropic.checked q4 q19 _ 25 rfl rfl) (Tropic.Step.pos_one q4) :)
     have q93 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q92)
     have q94 := Tropic.Step.cmp_link _ q35 _ _ q93 (Tropic.Step.cmp_z _ _ _ _ q8)
     have q95 := Tropic.Mag.weak _ _ _ _ _ _ q74 _ _ (Tropic.spot_intro q4 q19 1 q5 25 rfl rfl) le q94 (Tropic.Mag.rootMark q4 (Scale.v H))
     have q100 := Tropic.checked q4 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))))))) 25 rfl rfl
     have q102 := fun (q1 : ¬AlmostLE (Scale.v G) q2 (Scale.R.val (g i))) => have q37 := (fun (q36 : ¬Tropic.Cmp q4 (Scale.v G) q5 q11) => q1 (@Iff.mpr _ _ (@Iff.refl _) q36) :); have q38 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q37) (Tropic.Step.cmp_z _ _ _ _ q8) :); have q45 := (fun (q34 : ¬Tropic.Cmp q4 q35 q11 q13) => have q40 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q19 5 q13 25 rfl rfl) q34 :);
       have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 10)) q39 (Tropic.Pack.spot (Nat.pow 25 5)) q40 :); have q42 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q19 _ q11 _ (Tropic.Lin.rzNeg _ _ _ q21)) _ q41 :);
       (Tropic.Lin.finish q4 q19 false q11 false (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.spot_intro q4 q19 4 q11 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5))
       (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 5)))) q42 0 q43 q38 :) :); have q47 := (fun
       (q33 : ¬Tropic.Good q4 false false q15) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q45) q38 (Tropic.Op.maxComp q4 q10 q12 q33) :); have q48 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q47) :);
       have q49 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q4 q19 9 q15 25 rfl rfl) q48 :); have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 10)) q32 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 25 9))) q49 :); have q51 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q30) _ q50 :); have q54 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q45) q38 :);
       have q56 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q19 1 q5 25 rfl rfl) _ _ (Tropic.spot_intro q4 q19 4 q11 25 rfl rfl) (Classical.byContradiction q37) (Tropic.Step.cmp_z _ _ _ _ q8) (Tropic.Mag.rootMark q4
       (Scale.v G)) :); have q59 := (fun (q52 : Tropic.Promo q4 true q13 q16) => have q55 := (Tropic.Step.cmp_link _ q35 _ _ (Tropic.Step.promo_cmp _ _ _ _ q52) q54 :); have q57 := (Tropic.Mag.plus _ _ _ _ q56 _ (@Tropic.Mag.plus q4 q19 _ _
       (@Tropic.Mag.weak q4 q19 _ q35 q11 _ (Tropic.spot_intro q4 q19 4 q11 25 rfl rfl) q13 _ (Tropic.spot_intro q4 q19 5 q13 25 rfl rfl) (Classical.byContradiction q45) q38 (@Tropic.Mag.twoMark q4 _)) _ (@Tropic.Mag.weak q4 q19 _ q35 q13 _
       (Tropic.spot_intro q4 q19 5 q13 25 rfl rfl) q16 _ (Tropic.spot_intro q4 q19 11 q16 25 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q52) q54 (@Tropic.Mag.twoMark q4 _))) :); have q58 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q4 q19 11 q16 25 rfl rfl) _ _ (Tropic.spot_intro q4 q19 1 q5 25 rfl rfl) q53 q55 _ q57 (@Tropic.checked q4 q19 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q58 :) :); have q60 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
       (Tropic.spot_intro q4 q19 11 q16 25 rfl rfl) q59 :); have q68 := (fun (q65 : Tropic.Good q4 true true q13) => have q66 := (Tropic.Step.sign_zero _ q13 (Tropic.Op.maxY q4 q10 q12) q65 :); (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q45) q38 q66 :) :); have q70 := (fun (q9 : ¬Tropic.Promo q4 true q13 q7) => have q61 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q19 3 q7 25 rfl rfl) q9 :);
       have q63 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))) q61 (Tropic.Pack.spot (Nat.pow 25 14)) q62 :); have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 25 11))) q60 _ q63 :); (Tropic.Lin.finish q4 q19 true q13 true (Tropic.Pack.spot (Nat.pow 25 5)) (@Tropic.spot_intro q4 _ 5 q13 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot
       (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 25 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 13)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8)))) (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 14)) (Tropic.Pack.spot (Nat.pow 25 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.spot
       (Nat.pow 25 14))))) (Tropic.Lin.plus _ _ _ _ _ q51 _ q64) 0 (@Tropic.checked q4 q19 _ 25 rfl rfl) q68 :) :); have q71 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q70) :); have q84 := (fun
       (q75 : Tropic.Cmp q4 q35 q14 q5) => have q79 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q19 0 q14 25 rfl rfl) _ _ (Tropic.spot_intro q4 q19 1 q5 25 rfl rfl) q75 q78 (Tropic.Mag.twoMark q4 (Scale.v H)) :);
       have q80 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q19 0 q14 25 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q73 _ q79) (@Tropic.checked q4 q19 _ 25 rfl rfl) :); have q81 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q4 q19 1 q5 25 rfl rfl) _ _ (Tropic.spot_intro q4 q19 4 q11 25 rfl rfl) (Classical.byContradiction q37) (Tropic.Step.cmp_z _ _ _ _ q8) q80 :); have q82 := (Tropic.Mag.plus _ _ _ _ q81 _ (@Tropic.Mag.plus q4 q19 _ _
       (@Tropic.Mag.weak q4 q19 _ q35 q11 _ (Tropic.spot_intro q4 q19 4 q11 25 rfl rfl) q13 _ (Tropic.spot_intro q4 q19 5 q13 25 rfl rfl) (Classical.byContradiction q45) q38 (Tropic.Mag.twoMark q4 (Scale.v H))) _
       (@Tropic.Mag.weak q4 q19 _ q35 q13 _ (Tropic.spot_intro q4 q19 5 q13 25 rfl rfl) q7 _ (Tropic.spot_intro q4 q19 3 q7 25 rfl rfl) q71 q54 (Tropic.Mag.twoMark q4 (Scale.v H)))) :); have q83 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q4 q19 3 q7 25 rfl rfl) _ _ (Tropic.spot_intro q4 q19 1 q5 25 rfl rfl) q8 (Tropic.Step.cmp_link _ q35 _ _ q71 q54) _ q82 (@Tropic.checked q4 q19 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q83 :) :);
       have q85 := (Tropic.Mag.weak _ _ _ q35 _ _ (Tropic.spot_intro q4 q19 0 q14 25 rfl rfl) _ _ q74 (Tropic.Step.cost_ub _ _ q84) q78 (Tropic.Mag.twoMark q4 (Scale.v H)) :); have q96 := (Tropic.Mag.plus _ _ _ _ q73 _
       (Tropic.Mag.plus _ _ _ _ q85 _ q95) :); have q97 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q19 0 q14 25 rfl rfl) _ q96 (@Tropic.checked q4 q19 _ 25 rfl rfl) :); have q98 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q4 q19 1 q5 25 rfl rfl) _ _ (Tropic.spot_intro q4 q19 4 q11 25 rfl rfl) (Classical.byContradiction q37) (Tropic.Step.cmp_z _ _ _ _ q8) q97 :); have q99 := (Tropic.Mag.plus _ _ _ _ q98 _ (@Tropic.Mag.plus q4 q19 _ _
       (@Tropic.Mag.weak q4 q19 _ q35 q11 _ (Tropic.spot_intro q4 q19 4 q11 25 rfl rfl) q13 _ (Tropic.spot_intro q4 q19 5 q13 25 rfl rfl) (Classical.byContradiction q45) q38 (Tropic.Mag.twoMark q4 (Scale.v H))) _
       (@Tropic.Mag.weak q4 q19 _ q35 q13 _ (Tropic.spot_intro q4 q19 5 q13 25 rfl rfl) q7 _ (Tropic.spot_intro q4 q19 3 q7 25 rfl rfl) q71 q54 (Tropic.Mag.twoMark q4 (Scale.v H)))) :); have q101 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q4 q19 3 q7 25 rfl rfl) _ _ (Tropic.spot_intro q4 q19 1 q5 25 rfl rfl) q8 (Tropic.Step.cmp_link _ q35 _ _ q71 q54) _ q99 q100 :); (Tropic.Mag.finish _ _ q101 :)
     exact Classical.byContradiction q102)
  · obtain ⟨r,hr,e⟩ := (o i).attain
    exact ⟨r,hr,by (set_option backward.isDefEq.respectTransparency false in
                    have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                    let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                    let q5 := Tropic.Step.two q4
                    let q6 := master.eval r - Scale.R.val (g i)
                    have q7 := Tropic.Op.subRow q4 (Scale.R.val (f i)) (Scale.R.val (g i))
                    let q8 := Tropic.Step.cost q4 (Scale.v G)
                    let q9 := Tropic.Step.one q4
                    have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                    let q11 : (Tropic.Basis q4) := { base := 13, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q8) fun h => q9) (Tropic.fork q4 2 (fun h => Scale.v G) (Tropic.fork q4 3 (fun h =>
                                                       master.eval r - Scale.R.val (f i)) fun h => q6))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Scale.R.val (g i)) (Tropic.fork q4 6 (fun h => master.eval r) fun h => Scale.R.val
                      (f i) - Scale.R.val (g i))) (Tropic.fork q4 8 (fun h => Scale.R.val (f i)) (Tropic.fork q4 9 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v G)))) }
                    have q12 := Tropic.spot_intro q4 q11 7 (Scale.R.val (f i) - Scale.R.val (g i)) 13 rfl rfl
                    have q13 := Tropic.spot_intro q4 q11 5 (Scale.R.val (g i)) 13 rfl rfl
                    have q14 := Tropic.spot_intro q4 q11 8 (Scale.R.val (f i)) 13 rfl rfl
                    have q15 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q12 _ _ q13 _ _ q14 q7)
                    have q16 := Tropic.spot_intro q4 q11 3 (master.eval r - Scale.R.val (f i)) 13 rfl rfl
                    have q17 := Tropic.spot_intro q4 q11 6 (master.eval r) 13 rfl rfl
                    have q18 := Tropic.Op.subRow q4 (master.eval r) (Scale.R.val (f i))
                    have q19 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q16 _ _ q14 _ _ q17 q18)
                    have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 _ q6 _ (@Tropic.spot_intro q4 _ 4 q6 13 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 5 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 6 _ 13 rfl rfl)
                      (@Tropic.Op.subRow q4 _ _)) _ (Tropic.Lin.rzPlus _ _ _ q15 _ q19)
                    have q22 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q9 (Scale.R.val (f i) - Scale.R.val (g i))) (@Iff.refl _) (h i)
                    have q25 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v H) q9 (master.eval r - Scale.R.val (f i))) (@Iff.refl _) e
                    have q34 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q11 1 q9 13 rfl rfl)
                    have q35 := Tropic.Mag.ofUnit _ _ (Scale.v H) _ (Tropic.Mag.negUnit _ _ _ q34)
                    have q36 := Tropic.spot_intro q4 q11 2 (Scale.v G) 13 rfl rfl
                    have q40 := fun (q38 : Tropic.Good q4 false false q8) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q38)
                    have q49 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzPlus q4 q11 _ (@Tropic.Lin.rscale q4 q11 _ _ (@Tropic.spot_intro q4 q11 9 _ 13 rfl rfl) q9 _ (Tropic.spot_intro q4 q11 1 q9 13 rfl rfl) 1 2
                      (@Tropic.Op.castRow q4 2)) _ (@Tropic.Lin.radd q4 q11 _ _ (@Tropic.spot_intro q4 q11 10 _ 13 rfl rfl) _ _ q36 _ _ (@Tropic.spot_intro q4 q11 9 _ 13 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
                    have q50 := Tropic.spot_intro q4 q11 10 (Tropic.Op.sub q4 2 (Scale.v G)) 13 rfl rfl
                    have q51 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 (Scale.v G))) (Tropic.Op.leSub q4 2 (Scale.v G)) (Scale.two_le G)
                    have q54 := fun (q48 : ¬Tropic.Promo q4 true q9 (Scale.v G)) => have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q36 q48) (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 13 10))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q50 q51) :); (Tropic.Lin.finish q4 q11 true q9 true (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.spot_intro q4 q11 1 q9 13 rfl rfl) (Tropic.Pack.plus
                                                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                            (Tropic.Pack.spot (Nat.pow 13 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 10)) (Tropic.Pack.spot
                                                                                                            (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                            (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 10))))) (Tropic.Lin.plus _ _ _ _ _ q49 _ q52) 1
                                                                                                            (@Tropic.checked q4 q11 _ 13 rfl rfl) (Tropic.Step.pos_one q4) :)
                    have q55 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q54)
                    have q56 := Tropic.Step.cmp_link _ q5 _ _ q55 (Tropic.Step.cmp_z _ _ _ _ q25)
                    have q57 := Tropic.Mag.weak _ _ _ _ _ _ q36 _ _ (Tropic.spot_intro q4 q11 1 q9 13 rfl rfl) le q56 (Tropic.Mag.rootMark q4 (Scale.v H))
                    have q61 := Tropic.checked q4 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                      (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))))) 13 rfl rfl
                    have q63 := fun (q1 : ¬AlmostEq (Scale.v G) (master.eval r) (Scale.R.val (g i))) => have q24 := (fun (q23 : ¬Tropic.Cmp q4 (Scale.v G) q9 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q23) :);
                      have q26 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24) (Tropic.Step.cmp_z _ _ _ _ q25) :); have q28 := (fun (q21 : Tropic.Cmp q4 q5 q6 (Scale.R.val (f i) - Scale.R.val (g i))) =>
                      have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ (Tropic.spot_intro q4 q11 1 q9 13 rfl rfl) q22 (Tropic.Step.cmp_link _ _ _ _ q21 q26) _ (@Tropic.Mag.plus q4 q11 _ _ (@Tropic.Mag.weak q4 q11 _ _ q9 _
                      (Tropic.spot_intro q4 q11 1 q9 13 rfl rfl) q6 _ (@Tropic.spot_intro q4 q11 4 q6 13 rfl rfl) (Classical.byContradiction q24) (Tropic.Step.cmp_z _ _ _ _ q25) (@Tropic.Mag.rootMark q4 _)) _
                      (@Tropic.Mag.weak q4 q11 _ q5 q6 _ (@Tropic.spot_intro q4 q11 4 q6 13 rfl rfl) _ _ q12 q21 q26 (@Tropic.Mag.twoMark q4 _))) (@Tropic.checked q4 q11 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q27 :) :); have q32 := (fun
                      (q2 : ¬Tropic.Cmp q4 q5 q6 (master.eval r - Scale.R.val (f i))) => have q29 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q12 q28) (Tropic.Pack.spot
                      (Nat.pow 13 3)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q16 q2) :); have q30 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q6 _ q20) _ q29 :); (Tropic.Lin.finish q4 q11 false q6 false (Tropic.Pack.spot
                      (Nat.pow 13 4)) (@Tropic.spot_intro q4 _ 4 q6 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 13 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                      (Nat.pow 13 8))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))))) (Tropic.Pack.plus
                      (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.Pack.spot (Nat.pow 13 3)))) q30 0 (@Tropic.checked q4 q11 _ 13 rfl rfl) q26 :) :); have q33 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q32) q26 :);
                      have q44 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 4 q6 13 rfl rfl) _ _ q16 (Classical.byContradiction q32) q26 (Tropic.Mag.twoMark q4 (Scale.v H)) :); have q46 := (fun (q37 : Tropic.Cmp q4 q5 q8 q9) =>
                      have q41 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 0 q8 13 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 q9 13 rfl rfl) q37 q40 (Tropic.Mag.twoMark q4 (Scale.v H)) :);
                      have q42 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q11 0 q8 13 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q35 _ q41) (@Tropic.checked q4 q11 _ 13 rfl rfl) :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _
                      (Tropic.spot_intro q4 q11 1 q9 13 rfl rfl) _ _ (Tropic.spot_intro q4 q11 4 q6 13 rfl rfl) (Classical.byContradiction q24) (Tropic.Step.cmp_z _ _ _ _ q25) q42 :); have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _
                      (Tropic.spot_intro q4 q11 1 q9 13 rfl rfl) q25 q33 _ (Tropic.Mag.plus _ _ _ _ q43 _ q44) (@Tropic.checked q4 q11 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q45 :) :); have q47 := (Tropic.Mag.weak _ _ _ q5 _ _
                      (Tropic.spot_intro q4 q11 0 q8 13 rfl rfl) _ _ q36 (Tropic.Step.cost_ub _ _ q46) q40 (Tropic.Mag.twoMark q4 (Scale.v H)) :); have q58 := (Tropic.Mag.plus _ _ _ _ q35 _ (Tropic.Mag.plus _ _ _ _ q47 _ q57) :);
                      have q59 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q11 0 q8 13 rfl rfl) _ q58 (@Tropic.checked q4 q11 _ 13 rfl rfl) :); have q60 := (Tropic.Mag.weak _ _ _ _ _ _
                      (Tropic.spot_intro q4 q11 1 q9 13 rfl rfl) _ _ (Tropic.spot_intro q4 q11 4 q6 13 rfl rfl) (Classical.byContradiction q24) (Tropic.Step.cmp_z _ _ _ _ q25) q59 :); have q62 := (Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _
                      (Tropic.spot_intro q4 q11 1 q9 13 rfl rfl) q25 q33 _ (Tropic.Mag.plus _ _ _ _ q60 _ q44) q61 :); (Tropic.Mag.finish _ _ q62 :)
                    exact Classical.byContradiction q63)⟩

end OAI.NumberTheory.RankCircuits.NSA
