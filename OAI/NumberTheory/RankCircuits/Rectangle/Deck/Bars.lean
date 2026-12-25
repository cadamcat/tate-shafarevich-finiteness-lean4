-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Engine.MarksRoll
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Gust

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open HX DeskTheory

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}

lemma plays_film (p) : z.Plays (p := p) (z.rhythm 2) (z.B/2) := by
  rw [show z.B/2 = z.G.res (z.bar/2) by (set_option backward.isDefEq.respectTransparency false in
                                         rename_i qi1 _
                                         let q2 := z.toSettings
                                         let q3 := q2.G
                                         let q4 := Params.B z.toParams
                                         have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                         let q6 := q4 / 2
                                         let q7 := q2.bar
                                         let q8 := q7 / 2
                                         let q9 := Scale.res q3 q8
                                         have q11 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                         let q12 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q11 }
                                         let q13 := Scale.v q3
                                         let q14 := Tropic.Step.one q12
                                         have q15 := @Iff.mp _ (¬Tropic.Cmp q12 (Scale.v q2.u) q7 q14) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
                                         have q16 := Tropic.Step.cmp_link q12 (Scale.v q2.r) q7 q14 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q15)
                                         let q17 := q7 - Scale.R.val (Scale.res q3 q7)
                                         let q18 := Scale.R.val q4
                                         let q19 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q18 (@Scale.R.val q3 2)
                                         let q20 := Scale.R.val q9
                                         let q21 := Tropic.Op.sub q12 q19 q20
                                         let q22 := q8 - q20
                                         let q23 : (Tropic.Basis q12) := { base := 27, env := Tropic.fork q12 5 (Tropic.fork q12 2 (Tropic.fork q12 0 (fun h => q17) (Tropic.fork q12 1 (fun h => q14) fun h => q7)) (Tropic.fork q12 3
                                                                             (fun h => Scale.v q2.h) (Tropic.fork q12 4 (fun h => Tropic.Step.cost q12 (Scale.v q2.h)) fun h => q13))) (Tropic.fork q12 8 (Tropic.fork q12 6 (fun h =>
                                           Tropic.Step.cost q12 q13) (Tropic.fork q12 7 (fun h => q18) fun h => q19)) (Tropic.fork q12 10 (Tropic.fork q12 9 (fun h => q8) fun h => q21) (Tropic.fork q12 11 (fun h => q20) fun h => q22))) }
                                         have q24 := Tropic.spot_intro q12 q23 4 (Tropic.Step.cost q12 (Scale.v q2.h)) 27 rfl rfl
                                         have q25 := Tropic.Mag.rootMark q12 (Tropic.Mag.join q12 (Tropic.Mag.join q12 (Scale.v q2.r) (Scale.v q2.h)) q13)
                                         have q26 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q25)
                                         have q27 := @Iff.mp _ (¬Tropic.Cmp q12 (Scale.v q2.r) (Scale.v q2.h) q14) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))
                                         let q28 := Tropic.Step.two q12
                                         have q29 := Tropic.spot_intro q12 q23 3 (Scale.v q2.h) 27 rfl rfl
                                         have q30 := Tropic.Mag.twoMark q12 (Tropic.Mag.join q12 (Tropic.Mag.join q12 (Scale.v q2.r) (Scale.v q2.h)) q13)
                                         have q31 := Tropic.Mag.weak _ _ _ q28 _ _ q29 _ _ q24 (Tropic.Step.cost_lb q12 (Scale.v q2.h)) (Tropic.Step.cmp_z _ _ _ _ q27) q30
                                         have q32 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q24 q26) _ q31
                                         have q33 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 _ _ _ (@Tropic.Mag.ofOne q12 _ _ (@Tropic.spot_intro q12 _ 1 q14 27 rfl rfl))) _ q32
                                         have q34 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q12 _ 1 q14 27 rfl rfl) _ _ (@Tropic.spot_intro q12 _ 3 _ 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                           (@Settings.on_h q2))) q16 _ q33 (@Tropic.checked q12 q23 _ 27 rfl rfl)
                                         have q35 := @Iff.mp _ (¬Tropic.Cmp q12 (Scale.v q2.h) q13 q14) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))
                                         have q36 := Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q12 q23 5 q13 27 rfl rfl) _ _ (@Tropic.spot_intro q12 q23 6 _ 27 rfl rfl) (Tropic.Step.cost_lb q12 q13)
                                           (Tropic.Step.cmp_z _ _ _ _ q35) q30
                                         have q37 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q12 q23 _ q13 _ (@Tropic.spot_intro q12 q23 6 _ 27 rfl rfl) (@Tropic.Mag.rightMark q12 _ _ q13 q25)) _ q36
                                         have q38 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q23 _ _ (@Tropic.Mag.ofOne q12 q23 _ (Tropic.spot_intro q12 q23 1 q14 27 rfl rfl))) _ q37
                                         have q39 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q23 1 q14 27 rfl rfl) _ _ (Tropic.spot_intro q12 q23 5 q13 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                           (@Settings.on_h q2))) q16 _ q38 (@Tropic.checked q12 q23 _ 27 rfl rfl)
                                         have q42 := fun (q10 : ¬Tropic.Cmp q12 q13 q7 q14) => have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q23 1 q14 27 rfl rfl) _ _
                                           (Tropic.spot_intro q12 q23 2 q7 27 rfl rfl) q10 q16 _ (@Tropic.Mag.weak q12 q23 _ _ q7 _ (Tropic.spot_intro q12 q23 2 q7 27 rfl rfl) q14 _ (Tropic.spot_intro q12 q23 1 q14 27 rfl rfl)
                                           (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q15) (@Tropic.Mag.leftMark q12 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q25))) (@Tropic.checked q12 q23 _ 27 rfl rfl) :);
                                           have q41 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q34 q39) q40 :); (Tropic.Mag.finish _ _ q41 :)
                                         have q43 := Tropic.Op.impApp _ _ (@Scale.res_approx q3 q7) (Classical.byContradiction q42)
                                         have q44 := @Iff.mp _ (¬Tropic.Cmp q12 q13 q14 q17) (@Iff.refl _) q43
                                         have q57 := Tropic.Op.flipMul q12 q18 (Tropic.Op.inv q12 2) q19 (Tropic.Op.divRow q12 q18 2)
                                         have q58 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q12 2)
                                         have q59 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q12 q23 8 q19 27 rfl rfl) _ _ (Tropic.spot_intro q12 q23 7 q18 27 rfl rfl) _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q57 q58)
                                         have q60 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q23 0 q17 27 rfl rfl) _ _ (Tropic.spot_intro q12 q23 7 q18 27 rfl rfl) _ _ (Tropic.spot_intro q12 q23 2 q7 27 rfl rfl)
                                           (Tropic.Op.subRow q12 q7 q18)
                                         have q61 := Tropic.Op.flipMul q12 q7 (Tropic.Op.inv q12 2) q8 (Tropic.Op.divRow q12 q7 2)
                                         have q62 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q12 q23 9 q8 27 rfl rfl) _ _ (Tropic.spot_intro q12 q23 2 q7 27 rfl rfl) _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q61 q58)
                                         have q63 := Tropic.Lin.rzPlus _ _ _ q60 _ (Tropic.Lin.rzNeg _ _ _ q62)
                                         have q64 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q59 _ q63)
                                         have q72 := Tropic.Lin.ofZero _ _ true q19 _ (@Tropic.Lin.rzPlus q12 q23 _ (@Tropic.Lin.rzNeg q12 q23 _ q59) _ (@Tropic.Lin.rzPlus q12 q23 _ (@Tropic.Lin.rzNeg q12 q23 _ q60) _ q62))
                                         have q84 := And.left (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                         have q85 := @Iff.mp (0 < q7) (¬Tropic.Good q12 true true q7) (Tropic.Op.ltNot q12 (Tropic.Step.zero q12) q7) q84
                                         have q122 := Tropic.Lin.rzPlus _ _ _ q59 _ (@Tropic.Lin.rzTimes q12 q23 _ (@Tropic.Lin.radd q12 q23 q21 _ (Tropic.spot_intro q12 q23 10 q21 27 rfl rfl) q20 _
                                           (@Tropic.spot_intro q12 q23 11 q20 27 rfl rfl) q19 _ (Tropic.spot_intro q12 q23 8 q19 27 rfl rfl) (@Tropic.Op.subRow q12 q19 q20)) 2)
                                         have q123 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q12 q23 _ (@Tropic.Lin.radd q12 q23 q22 _ (Tropic.spot_intro q12 q23 12 q22 27 rfl rfl) q20 _
                                           (@Tropic.spot_intro q12 q23 11 q20 27 rfl rfl) q8 _ (Tropic.spot_intro q12 q23 9 q8 27 rfl rfl) (@Tropic.Op.subRow q12 q8 q20))) 2
                                         have q124 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q62) _ q123
                                         have q125 := Tropic.Lin.rzPlus _ _ _ q122 _ (Tropic.Lin.rzPlus _ _ _ q60 _ q124)
                                         let q132 := Scale.R.val q6
                                         have q160 := fun (q1 : ¬q6 = q9) => have q129 := (fun (q127 : Tropic.Good q12 false false q21) => q1 (@Iff.mpr _ _ (@RTrop.eq q3 q6 q9) (@Iff.mpr _ _ (@Tropic.Op.eqSub q12 q19 q20) q127)) :);
                                           have q133 := (fun (q131 : q132 = q20) => q1 (@Iff.mpr _ _ (@RTrop.eq q3 q6 q9) q131) :); have q134 := (Tropic.Op.impApp _ _ (@Scale.R.gap q3 q6 q9) (Iff.mpr (@Iff.refl _) q133) :);
                                           have q136 := (fun (q130 : ¬Tropic.Cmp q12 q13 q14 q21) => @Iff.mp _ (¬¬Grow q13 1 (q132 - q20)) (@Iff.refl _) q134 (@Iff.mpr _ _ (@Iff.refl _) q130) :); have q137 := (Tropic.Mag.weak _ _ _ _ _ _
                                           (Tropic.spot_intro q12 q23 1 q14 27 rfl rfl) _ _ (Tropic.spot_intro q12 q23 10 q21 27 rfl rfl) (Classical.byContradiction q136) q16 (Tropic.Mag.rootMark q12 q13) :); have q150 := (fun
                                           (q46 : Tropic.Promo q12 true q7 q18) => have q49 := (Tropic.Step.cmp_link _ q28 _ _ (Tropic.Step.promo_cmp _ _ _ _ q46) (Tropic.Step.cmp_z _ _ _ _ q15) :); have q50 := (Tropic.Mag.weak _ _ _ _ _ _
                                           (Tropic.spot_intro q12 q23 7 q18 27 rfl rfl) _ _ (Tropic.spot_intro q12 q23 1 q14 27 rfl rfl) (@Scale.R.mod q3 _) q49 (Tropic.Mag.rootMark q12 q13) :); have q51 := (Tropic.Mag.weak _ _ _ q28 _ _
                                           (Tropic.spot_intro q12 q23 2 q7 27 rfl rfl) _ _ (Tropic.spot_intro q12 q23 7 q18 27 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q46) (Tropic.Step.cmp_z _ _ _ _ q15) (Tropic.Mag.twoMark q12 q13) :);
                                           have q53 := (fun (q48 : ¬Tropic.Cmp q12 q13 q7 q14) => have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q23 1 q14 27 rfl rfl) _ _
                                           (Tropic.spot_intro q12 q23 2 q7 27 rfl rfl) q48 q16 _ (Tropic.Mag.plus _ _ _ _ q50 _ q51) (@Tropic.checked q12 q23 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q52 :) :);
                                           have q54 := (Tropic.Op.impApp _ _ (@Scale.res_approx q3 q7) (Classical.byContradiction q53) :); have q55 := (@Iff.mp _ (¬Tropic.Cmp q12 q13 q14 q17) (@Iff.refl _) q54 :); have q68 := (fun
                                           (q66 : ¬Tropic.Promo q12 true q18 q19) => Tropic.Lin.finish q12 q23 true q18 true (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.spot_intro q12 q23 7 q18 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 8)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 7)) 1))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 27 8))) 2)) (@Tropic.Lin.plus q12 q23 _ q18 _ (@Tropic.Lin.ofZero q12 q23 _ q18 _ q59) _ (@Tropic.Lin.times q12 q23 _ q18 _ (@Tropic.Lin.ofNotPromo q12 q23 q18 _ q19 _
                                           (Tropic.spot_intro q12 q23 8 q19 27 rfl rfl) q66) 2)) 0 (@Tropic.checked q12 q23 _ 27 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q46) :); have q69 := (Tropic.Step.promo_cmp _ _ _ _
                                           (Classical.byContradiction q68) :); have q70 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q23 8 q19 27 rfl rfl) _ _ (Tropic.spot_intro q12 q23 1 q14 27 rfl rfl) (@Scale.R.mod q3 q6)
                                           (Tropic.Step.cmp_link _ q28 _ _ q69 q49) (Tropic.Mag.rootMark q12 q13) :); have q96 := (fun (q73 : Tropic.Promo q12 false q19 q17) => have q79 := (Tropic.Step.sign_cover _ _
                                           (Tropic.Step.promo_sign _ _ _ _ q73) :); have q80 := (fun (q78 : Tropic.Promo q12 true q7 q17) => Tropic.Step.promo_sign _ _ _ _ q78 q79 :); have q81 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                           (Tropic.spot_intro q12 q23 0 q17 27 rfl rfl) q80 :); have q87 := (fun (q75 : ¬Tropic.Promo q12 true q7 q19) => have q76 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                           (Tropic.spot_intro q12 q23 8 q19 27 rfl rfl) q75 :); have q77 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))) q76 2 :); have q82 := (Tropic.Lin.plus _ _ _ _ _ q77
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) q81 :); have q83 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q23 _ q7 _ (@Tropic.Lin.rzPlus q12 q23 _ q59 _ q60)) _ q82 :);
                                           (Tropic.Lin.finish q12 q23 true q7 true (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.spot_intro q12 q23 2 q7 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                           (Tropic.Pack.spot (Nat.pow 27 8)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 7)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0))
                                           (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))) 2)
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))))) q83 0 (@Tropic.checked q12 q23 _ 27 rfl rfl) q85 :) :); have q88 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q87) :);
                                           have q89 := (Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q12 q23 2 q7 27 rfl rfl) _ _ (Tropic.spot_intro q12 q23 8 q19 27 rfl rfl) q88 (Tropic.Step.cmp_z _ _ _ _ q15)
                                           (Tropic.Mag.twoMark q12 q13) :); have q91 := (fun (q74 : ¬Tropic.Cmp q12 q13 q7 q14) => have q90 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q23 1 q14 27 rfl rfl) _ _
                                           (Tropic.spot_intro q12 q23 2 q7 27 rfl rfl) q74 q16 _ (Tropic.Mag.plus _ _ _ _ q70 _ q89) (@Tropic.checked q12 q23 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q90 :) :);
                                           have q92 := (Tropic.Op.impApp _ _ (@Scale.res_approx q3 q7) (Classical.byContradiction q91) :); have q93 := (@Iff.mp _ (¬Tropic.Cmp q12 q13 q14 q17) (@Iff.refl _) q92 :);
                                           have q94 := (Tropic.Step.cmp_link _ q28 _ _ (Tropic.Step.promo_cmp _ _ _ _ q73) (Tropic.Step.cmp_link _ q28 _ _ q69 q49) :); have q95 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                           (Tropic.spot_intro q12 q23 0 q17 27 rfl rfl) _ _ (Tropic.spot_intro q12 q23 1 q14 27 rfl rfl) q93 q94 _ (@Tropic.Mag.plus q12 q23 q13 _ (@Tropic.Mag.strong q12 q23 q13 _ q14 _
                                           (Tropic.spot_intro q12 q23 1 q14 27 rfl rfl) q7 _ (Tropic.spot_intro q12 q23 2 q7 27 rfl rfl) q15 q16) _ (@Tropic.Mag.plus q12 q23 q13 _ q89 _ (@Tropic.Mag.weak q12 q23 q13 q28 q19 _
                                           (Tropic.spot_intro q12 q23 8 q19 27 rfl rfl) q17 _ (Tropic.spot_intro q12 q23 0 q17 27 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q73) (Tropic.Step.cmp_link _ q28 _ _ q69 q49)
                                           (Tropic.Mag.twoMark q12 q13)))) (@Tropic.checked q12 q23 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q95 :) :); have q97 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                           (Tropic.spot_intro q12 q23 0 q17 27 rfl rfl) q96 :); have q101 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q68) :); have q103 := (fun (q71 : ¬Tropic.Promo q12 true q19 q8) =>
                                           have q98 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q23 9 q8 27 rfl rfl) q71 :); have q99 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 27 9))) q98 2 :); have q100 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 0)) q97 _ q99 :); (Tropic.Lin.finish q12 q23 true q19 true (Tropic.Pack.spot (Nat.pow 27 8))
                                           (Tropic.spot_intro q12 q23 8 q19 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 8)) 2) (Tropic.Pack.swap
                                           (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 7)) 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot
                                           (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 9)) 2) (Tropic.Pack.swap (Tropic.Pack.times
                                           (Tropic.Pack.spot (Nat.pow 27 2)) 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) 2)))
                                           (Tropic.Lin.plus _ _ _ _ _ q72 _ q100) 1 (@Tropic.checked q12 q23 _ 27 rfl rfl) q101 :) :); have q104 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q103) :);
                                           have q105 := (Tropic.Step.cmp_link _ q28 _ _ q104 (Tropic.Step.cmp_link _ q28 _ _ q69 q49) :); have q113 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q103) :); have q118 := (fun
                                           (q47 : ¬Tropic.Cmp q12 q13 q8 q14) => have q108 := (fun (q65 : Tropic.Cmp q12 q28 q8 q19) => have q106 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q23 9 q8 27 rfl rfl) _ _
                                           (Tropic.spot_intro q12 q23 8 q19 27 rfl rfl) q65 q105 (Tropic.Mag.twoMark q12 q13) :); have q107 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q23 1 q14 27 rfl rfl) _ _
                                           (Tropic.spot_intro q12 q23 9 q8 27 rfl rfl) q47 q16 _ (Tropic.Mag.plus _ _ _ _ q70 _ q106) (@Tropic.checked q12 q23 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q107 :) :);
                                           have q109 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q23 8 q19 27 rfl rfl) q108 :); have q110 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 27 8))) q109 2 :); have q115 := (fun (q56 : ¬Tropic.Promo q12 true q8 q17) => have q111 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q23 0 q17 27 rfl rfl) q56 :);
                                           have q112 := (Tropic.Lin.plus _ _ _ _ _ q110 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) q111 :); (Tropic.Lin.finish q12 q23 true q8 true (Tropic.Pack.spot (Nat.pow 27 9))
                                           (Tropic.spot_intro q12 q23 9 q8 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 8)) 2) (Tropic.Pack.swap (Tropic.Pack.times
                                           (Tropic.Pack.spot (Nat.pow 27 7)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 27 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 9)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 2)) 1))))))
                                           (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))))) (Tropic.Lin.plus _ _ _ _ _ q64 _ q112) 1
                                           (@Tropic.checked q12 q23 _ 27 rfl rfl) q113 :) :); have q116 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q115) :); have q117 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                           (Tropic.spot_intro q12 q23 0 q17 27 rfl rfl) _ _ (Tropic.spot_intro q12 q23 1 q14 27 rfl rfl) q55 (Tropic.Step.cmp_link _ q28 _ _ q116 q105) _ (@Tropic.Mag.plus q12 q23 q13 _
                                           (@Tropic.Mag.strong q12 q23 q13 q13 q14 _ (Tropic.spot_intro q12 q23 1 q14 27 rfl rfl) q8 _ (Tropic.spot_intro q12 q23 9 q8 27 rfl rfl) q47 q16) _ (@Tropic.Mag.weak q12 q23 q13 q28 q8 _
                                           (Tropic.spot_intro q12 q23 9 q8 27 rfl rfl) q17 _ (Tropic.spot_intro q12 q23 0 q17 27 rfl rfl) q116 q105 (Tropic.Mag.twoMark q12 q13))) (@Tropic.checked q12 q23 _ 27 rfl rfl) :);
                                           (Tropic.Mag.finish _ _ q117 :) :); have q119 := (Tropic.Op.impApp _ _ (@Scale.res_approx q3 q8) (Classical.byContradiction q118) :); have q120 := (@Iff.mp _ (¬Tropic.Cmp q12 q13 q14 q22)
                                           (@Iff.refl _) q119 :); have q140 := (fun (q126 : Tropic.Cmp q12 q28 q21 q17) => have q138 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q23 10 q21 27 rfl rfl) _ _
                                           (Tropic.spot_intro q12 q23 0 q17 27 rfl rfl) q126 q129 (Tropic.Mag.twoMark q12 q13) :); have q139 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q23 0 q17 27 rfl rfl) _ _
                                           (Tropic.spot_intro q12 q23 1 q14 27 rfl rfl) q55 (Tropic.Step.cmp_link _ _ _ _ q126 q129) _ (Tropic.Mag.plus _ _ _ _ q137 _ q138) (@Tropic.checked q12 q23 _ 27 rfl rfl) :);
                                           (Tropic.Mag.finish _ _ q139 :) :); have q141 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q12 q23 0 q17 27 rfl rfl) q140 :); have q147 := (fun
                                           (q121 : ¬Tropic.Cmp q12 q28 q21 q22) => have q142 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q12 q23 12 q22 27 rfl rfl) q121 :); have q143 := (Tropic.Lin.times _ _ _ _
                                           (Tropic.Pack.spot (Nat.pow 27 12)) q142 2 :); have q144 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) q141 _ q143 :); have q145 := (Tropic.Lin.plus _ _ _ _ _
                                           (Tropic.Lin.ofZero _ _ false q21 _ q125) _ q144 :); (Tropic.Lin.finish q12 q23 false q21 false (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.spot_intro q12 q23 10 q21 27 rfl rfl) (Tropic.Pack.plus
                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 8)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 7)) 1)))
                                           (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))) 2))
                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus
                                           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 9)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 2)) 1)))) (Tropic.Pack.times
                                           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))))) 2))))
                                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 12)) 2))) q145 1 (@Tropic.checked q12 q23 _ 27 rfl rfl) q129 :) :);
                                           have q148 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q147) q129 :); have q149 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q23 12 q22 27 rfl rfl) _ _
                                           (Tropic.spot_intro q12 q23 1 q14 27 rfl rfl) q120 q148 _ (@Tropic.Mag.plus q12 q23 q13 _ q137 _ (@Tropic.Mag.weak q12 q23 q13 q28 q21 _ (Tropic.spot_intro q12 q23 10 q21 27 rfl rfl) q22 _
                                           (Tropic.spot_intro q12 q23 12 q22 27 rfl rfl) (Classical.byContradiction q147) q129 (Tropic.Mag.twoMark q12 q13))) (@Tropic.checked q12 q23 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q149 :) :);
                                           have q151 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q23 7 q18 27 rfl rfl) q150 :); have q156 := (fun (q45 : ¬Tropic.Promo q12 true q7 q17) =>
                                           have q152 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q23 0 q17 27 rfl rfl) q45 :); have q153 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) q151
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) q152 :); have q154 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q23 _ q7 _ (@Tropic.Lin.radd q12 q23 q17 _
                                           (@Tropic.spot_intro q12 q23 0 q17 27 rfl rfl) q18 _ (@Tropic.spot_intro q12 q23 7 q18 27 rfl rfl) q7 _ (Tropic.spot_intro q12 q23 2 q7 27 rfl rfl) (@Tropic.Op.subRow q12 q7 q18))) _ q153 :);
                                           (Tropic.Lin.finish q12 q23 true q7 true (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.spot_intro q12 q23 2 q7 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                           (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap
                                           (Tropic.Pack.spot (Nat.pow 27 0))))) q154 0 (@Tropic.checked q12 q23 _ 27 rfl rfl) q85 :) :); have q157 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q156) :);
                                           have q158 := (Tropic.Step.cmp_link _ q28 _ _ q157 (Tropic.Step.cmp_z _ _ _ _ q15) :); have q159 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 27 rfl rfl) _ _
                                           (@Tropic.spot_intro _ _ 1 _ 27 rfl rfl) q44 q158 _ (@Tropic.Mag.plus q12 q23 q13 _ (@Tropic.Mag.strong q12 q23 q13 _ q14 _ (Tropic.spot_intro q12 q23 1 q14 27 rfl rfl) q7 _
                                           (Tropic.spot_intro q12 q23 2 q7 27 rfl rfl) q15 q16) _ (@Tropic.Mag.weak q12 q23 q13 q28 q7 _ (Tropic.spot_intro q12 q23 2 q7 27 rfl rfl) q17 _ (Tropic.spot_intro q12 q23 0 q17 27 rfl rfl) q157
                                           (Tropic.Step.cmp_z _ _ _ _ q15) (Tropic.Mag.twoMark q12 q13))) (@Tropic.checked q12 q23 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q159 :)
                                         exact Classical.byContradiction q160)]
  exact z.plays_of_beats (z.beats_film p) (by (set_option backward.isDefEq.respectTransparency false in
                                               rename_i qi1 _
                                               let q2 := z.toSettings
                                               let q3 := q2.bar
                                               have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                               let q5 := q3 / 2
                                               have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                               let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                               have q8 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.u) q3 (Tropic.Step.one q7)) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
                                               have q9 := Tropic.Step.cmp_link q7 (Scale.v q2.r) q3 (Tropic.Step.one q7) (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q8)
                                               have q10 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) (Tropic.fork q7 1 (fun h => q5) fun h => q3)) (Tropic.fork q7 4
                                                 (Tropic.fork q7 3 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q7 (Scale.v q2.h)) (Tropic.fork q7 5 (fun h => Scale.v q2.G) fun h => Tropic.Step.cost q7
                                                 (Scale.v q2.G))) }) 2 q3 7 rfl rfl
                                               have q11 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) (Tropic.fork q7 1 (fun h => q5) fun h => q3)) (Tropic.fork q7 4
                                                 (Tropic.fork q7 3 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q7 (Scale.v q2.h)) (Tropic.fork q7 5 (fun h => Scale.v q2.G) fun h => Tropic.Step.cost q7 (Scale.v q2.G))) }) 0
                                                 (Tropic.Step.one q7) 7 rfl rfl
                                               have q12 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Scale.v q2.G) (Scale.v q2.r)) (Scale.v q2.h))
                                               have q13 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q12)
                                               have q14 := Tropic.Mag.weak _ _ _ _ _ _ q10 _ _ q11 (And.right (Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q8) q13
                                               let q16 := Tropic.Step.two q7
                                               have q17 := Tropic.Op.flipMul q7 q3 (Tropic.Op.inv q7 2) q5 (Tropic.Op.divRow q7 q3 2)
                                               have q18 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q7 2)
                                               have q19 := Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro q7 _ 1 q5 7 rfl rfl) _ _ q10 _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q17 q18)
                                               have q20 := Tropic.Lin.ofZero _ _ false q5 _ (Tropic.Lin.rzNeg _ _ _ q19)
                                               have q24 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) (Tropic.fork q7 1 (fun h => q5) fun h => q3)) (Tropic.fork q7 4
                                                 (Tropic.fork q7 3 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q7 (Scale.v q2.h)) (Tropic.fork q7 5 (fun h => Scale.v q2.G) fun h => Tropic.Step.cost q7
                                                 (Scale.v q2.G))) }) 1 q5 7 rfl rfl
                                               have q26 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Scale.v q2.G) (Scale.v q2.r)) (Scale.v q2.h))
                                               have q28 := Tropic.checked q7 ({ base := 7, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) (Tropic.fork q7 1 (fun h => q5) fun h => q3)) (Tropic.fork q7 4
                                                 (Tropic.fork q7 3 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q7 (Scale.v q2.h)) (Tropic.fork q7 5 (fun h => Scale.v q2.G) fun h => Tropic.Step.cost q7 (Scale.v q2.G))) })
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                               have q30 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.r) (Scale.v q2.h) (Tropic.Step.one q7)) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))
                                               have q31 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) (Tropic.fork q7 1 (fun h => q5) fun h => q3)) (Tropic.fork q7 4
                                                 (Tropic.fork q7 3 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q7 (Scale.v q2.h)) (Tropic.fork q7 5 (fun h => Scale.v q2.G) fun h => Tropic.Step.cost q7 (Scale.v q2.G))) }) 3
                                                 (Scale.v q2.h) 7 rfl rfl
                                               have q32 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) (Tropic.fork q7 1 (fun h => q5) fun h => q3)) (Tropic.fork q7 4
                                                 (Tropic.fork q7 3 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q7 (Scale.v q2.h)) (Tropic.fork q7 5 (fun h => Scale.v q2.G) fun h => Tropic.Step.cost q7 (Scale.v q2.G))) }) 4
                                                 (Tropic.Step.cost q7 (Scale.v q2.h)) 7 rfl rfl
                                               have q33 := Tropic.Mag.weak _ _ _ q16 _ _ q31 _ _ q32 (Tropic.Step.cost_lb q7 (Scale.v q2.h)) (Tropic.Step.cmp_z _ _ _ _ q30) q26
                                               have q34 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 _ _ _ _ (@Tropic.spot_intro q7 _ 4 _ 7 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ _ q12)) _ q33
                                               have q35 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q11)) _ q34
                                               have q36 := Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ (@Tropic.spot_intro q7 _ 3 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))) q9 _ q35
                                                 (@Tropic.checked q7 _ _ 7 rfl rfl)
                                               have q37 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.h) (Scale.v q2.G) (Tropic.Step.one q7)) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))
                                               have q38 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) (Tropic.fork q7 1 (fun h => q5) fun h => q3)) (Tropic.fork q7 4
                                                 (Tropic.fork q7 3 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q7 (Scale.v q2.h)) (Tropic.fork q7 5 (fun h => Scale.v q2.G) fun h => Tropic.Step.cost q7 (Scale.v q2.G))) }) 5
                                                 (Scale.v q2.G) 7 rfl rfl
                                               have q39 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) (Tropic.fork q7 1 (fun h => q5) fun h => q3)) (Tropic.fork q7 4
                                                 (Tropic.fork q7 3 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q7 (Scale.v q2.h)) (Tropic.fork q7 5 (fun h => Scale.v q2.G) fun h => Tropic.Step.cost q7 (Scale.v q2.G))) }) 6
                                                 (Tropic.Step.cost q7 (Scale.v q2.G)) 7 rfl rfl
                                               have q40 := Tropic.Mag.weak _ _ _ q16 _ _ q38 _ _ q39 (Tropic.Step.cost_lb q7 (Scale.v q2.G)) (Tropic.Step.cmp_z _ _ _ _ q37) q26
                                               have q41 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 _ _ _ _ (@Tropic.spot_intro q7 _ 6 _ 7 rfl rfl) (@Tropic.Mag.leftMark q7 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q12))) _ q40
                                               have q42 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q11)) _ q41
                                               have q43 := Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ (@Tropic.spot_intro q7 _ 5 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))) q9 _ q42
                                                 (@Tropic.checked q7 _ _ 7 rfl rfl)
                                               have q45 := fun (q1 : ¬Scale.Mod q2.G q5) => have q23 := (fun (q15 : ¬Tropic.Cmp q7 q16 q5 q3) => have q21 := (Tropic.Lin.plus _ _ _ _ _ q20 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))
                                                 (Tropic.Lin.ofSmall _ _ false _ true _ _ q10 q15) :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q7 _ 1 q5 7 rfl rfl) _ q21 1 (@Tropic.checked q7 _ _ 7 rfl rfl)
                                                 (@Tropic.Step.cmp_z q7 _ q5 _ q1) :) :); have q25 := (Tropic.Step.cmp_z q7 (Scale.v q2.G) q5 (Tropic.Step.one q7) q1 :); have q27 := (Tropic.Mag.weak _ _ _ _ _ _ q24 _ _ q10
                                                 (Classical.byContradiction q23) q25 q26 :); have q29 := (Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ q24 q1 q9 _ (Tropic.Mag.plus _ _ _ _ q14 _ q27) q28 :);
                                                 have q44 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q29 q36) q43 :); (Tropic.Mag.finish _ _ q44 :)
                                               exact Classical.byContradiction q45))

lemma plays_bar (p) : z.Plays (p := p) (z.rhythm 4) z.B :=
  z.plays_of_beats (z.beats_bar p) (by (set_option backward.isDefEq.respectTransparency false in
                                        rename_i qi1 _
                                        let q2 := z.toSettings
                                        let q3 := q2.bar
                                        have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                        let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                        have q6 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.u) q3 (Tropic.Step.one q5)) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
                                        have q7 := Tropic.Step.cmp_link q5 (Scale.v q2.r) q3 (Tropic.Step.one q5) (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q6)
                                        have q8 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q5
                                                                             (Scale.v q2.h))) (Tropic.fork q5 3 (fun h => Scale.v q2.G) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v q2.G)) fun h => q3)) }) 2 (Tropic.Step.cost q5
                                          (Scale.v q2.h)) 7 rfl rfl
                                        have q9 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v q2.r) (Scale.v q2.h)) (Scale.v q2.G))
                                        have q10 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q9)
                                        have q11 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.r) (Scale.v q2.h) (Tropic.Step.one q5)) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))
                                        let q12 := Tropic.Step.two q5
                                        have q13 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q5
                                                                              (Scale.v q2.h))) (Tropic.fork q5 3 (fun h => Scale.v q2.G) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v q2.G)) fun h => q3)) }) 1
                                          (Scale.v q2.h) 7 rfl rfl
                                        have q14 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v q2.r) (Scale.v q2.h)) (Scale.v q2.G))
                                        have q15 := Tropic.Mag.weak _ _ _ q12 _ _ q13 _ _ q8 (Tropic.Step.cost_lb q5 (Scale.v q2.h)) (Tropic.Step.cmp_z _ _ _ _ q11) q14
                                        have q16 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q8 q10) _ q15
                                        have q17 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 _ 7 rfl rfl))) _ q16
                                        have q18 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))) q7 _ q17
                                          (@Tropic.checked q5 _ _ 7 rfl rfl)
                                        have q19 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.h) (Scale.v q2.G) (Tropic.Step.one q5)) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))
                                        have q20 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q5
                                                                              (Scale.v q2.h))) (Tropic.fork q5 3 (fun h => Scale.v q2.G) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v q2.G)) fun h => q3)) }) 3
                                          (Scale.v q2.G) 7 rfl rfl
                                        have q21 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q5
                                                                              (Scale.v q2.h))) (Tropic.fork q5 3 (fun h => Scale.v q2.G) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v q2.G)) fun h => q3)) }) 4 (Tropic.Step.cost q5
                                          (Scale.v q2.G)) 7 rfl rfl
                                        have q22 := Tropic.Mag.weak _ _ _ q12 _ _ q20 _ _ q21 (Tropic.Step.cost_lb q5 (Scale.v q2.G)) (Tropic.Step.cmp_z _ _ _ _ q19) q14
                                        have q23 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 4 _ 7 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ q9)) _ q22
                                        have q24 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 _ 7 rfl rfl))) _ q23
                                        have q25 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q5
                                                                              (Scale.v q2.h))) (Tropic.fork q5 3 (fun h => Scale.v q2.G) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v q2.G)) fun h => q3)) }) 0
                                          (Tropic.Step.one q5) 7 rfl rfl
                                        have q26 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q5
                                                                           (Scale.v q2.h))) (Tropic.fork q5 3 (fun h => Scale.v q2.G) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v q2.G)) fun h => q3)) }) (Tropic.Pack.plus
                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.plus (Tropic.Pack.swap
                                          (Tropic.Pack.spot (Nat.pow 7 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))))) 7 rfl rfl
                                        have q27 := Tropic.Mag.forceOut _ _ _ _ _ _ q25 _ _ q20 q19 q7 _ q24 q26
                                        have q30 := fun (q1 : ¬Scale.Mod q2.G q3) => have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ q25 _ _ (@Tropic.spot_intro q5 _ 5 q3 7 rfl rfl) q1 q7 _ (@Tropic.Mag.weak q5 _ _ _ q3 _
                                          (@Tropic.spot_intro q5 _ 5 q3 7 rfl rfl) _ _ q25 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q6) (@Tropic.Mag.leftMark q5 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q9)))
                                          (@Tropic.checked q5 _ _ 7 rfl rfl) :); have q29 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q18 q27) q28 :); (Tropic.Mag.finish _ _ q29 :)
                                        exact Classical.byContradiction q30))

lemma plays_full (p) : z.Plays (p := p) (z.rhythm 8) (2*z.B) := by
  rw [show 2*z.B = z.G.res (2*z.bar) by (set_option backward.isDefEq.respectTransparency false in
                                         rename_i qi1 _
                                         let q2 := z.toSettings
                                         let q3 := q2.G
                                         have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                         let q5 := Params.B z.toParams
                                         let q6 := 2 * q5
                                         let q7 := q2.bar
                                         let q8 := 2 * q7
                                         let q9 := Scale.res q3 q8
                                         have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                         let q11 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q10 }
                                         let q12 := Tropic.Step.one q11
                                         have q13 := @Iff.mp _ (¬Tropic.Cmp q11 (Scale.v q2.u) q7 q12) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
                                         have q14 := Tropic.Step.cmp_link q11 (Scale.v q2.r) q7 q12 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q13)
                                         let q15 := Scale.v q3
                                         let q16 := q7 - Scale.R.val (Scale.res q3 q7)
                                         let q17 := @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val q3 2) (Scale.R.val q5)
                                         let q18 := Scale.R.val q9
                                         let q19 := Tropic.Op.sub q11 q17 q18
                                         let q20 := q8 - q18
                                         let q21 : (Tropic.Basis q11) := { base := 23, env := Tropic.fork q11 5 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q12) (Tropic.fork q11 1 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q11
                                                                             (Scale.v q2.h))) (Tropic.fork q11 3 (fun h => q15) (Tropic.fork q11 4 (fun h => Tropic.Step.cost q11 q15) fun h => q7))) (Tropic.fork q11 8 (Tropic.fork q11 6
                                           (fun h => q16) (Tropic.fork q11 7 (fun h => q17) fun h => Scale.R.val q5)) (Tropic.fork q11 10 (Tropic.fork q11 9 (fun h => q19) fun h => q18) (Tropic.fork q11 11 (fun h => q8) fun h => q20))) }
                                         have q22 := Tropic.spot_intro q11 q21 2 (Tropic.Step.cost q11 (Scale.v q2.h)) 23 rfl rfl
                                         have q23 := Tropic.Mag.rootMark q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 (Scale.v q2.r) (Scale.v q2.h)) q15)
                                         have q24 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q23)
                                         have q25 := @Iff.mp _ (¬Tropic.Cmp q11 (Scale.v q2.r) (Scale.v q2.h) q12) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))
                                         let q26 := Tropic.Step.two q11
                                         have q27 := Tropic.spot_intro q11 q21 1 (Scale.v q2.h) 23 rfl rfl
                                         have q28 := Tropic.Mag.twoMark q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 (Scale.v q2.r) (Scale.v q2.h)) q15)
                                         have q29 := Tropic.Mag.weak _ _ _ q26 _ _ q27 _ _ q22 (Tropic.Step.cost_lb q11 (Scale.v q2.h)) (Tropic.Step.cmp_z _ _ _ _ q25) q28
                                         have q30 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q22 q24) _ q29
                                         have q31 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 _ _ _ (@Tropic.Mag.ofOne q11 _ _ (@Tropic.spot_intro q11 _ 0 q12 23 rfl rfl))) _ q30
                                         have q32 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 23 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                           (@Settings.on_h q2))) q14 _ q31 (@Tropic.checked q11 q21 _ 23 rfl rfl)
                                         have q33 := @Iff.mp _ (¬Tropic.Cmp q11 (Scale.v q2.h) q15 q12) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))
                                         have q34 := Tropic.Mag.weak _ _ _ q26 _ _ (Tropic.spot_intro q11 q21 3 q15 23 rfl rfl) _ _ (@Tropic.spot_intro q11 q21 4 _ 23 rfl rfl) (Tropic.Step.cost_lb q11 q15)
                                           (Tropic.Step.cmp_z _ _ _ _ q33) q28
                                         have q35 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q11 q21 _ q15 _ (@Tropic.spot_intro q11 q21 4 _ 23 rfl rfl) (@Tropic.Mag.rightMark q11 _ _ q15 q23)) _ q34
                                         have q36 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q21 _ _ (@Tropic.Mag.ofOne q11 q21 _ (Tropic.spot_intro q11 q21 0 q12 23 rfl rfl))) _ q35
                                         have q37 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q21 0 q12 23 rfl rfl) _ _ (Tropic.spot_intro q11 q21 3 q15 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                           (@Settings.on_h q2))) q14 _ q36 (@Tropic.checked q11 q21 _ 23 rfl rfl)
                                         have q41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale q11 q21 q17 _ (@Tropic.spot_intro q11 q21 7 q17 23 rfl rfl) _ _ (@Tropic.spot_intro q11 q21 8 _ 23 rfl rfl) 1 2
                                           (@Tropic.Op.scaleMul q11 _ _ q17 1 2 rfl (@Tropic.Op.castRow q11 2))) _ (@Tropic.Lin.rzTimes q11 q21 _ (@Tropic.Lin.radd q11 q21 q16 _ (Tropic.spot_intro q11 q21 6 q16 23 rfl rfl) _ _
                                           (@Tropic.spot_intro q11 q21 8 _ 23 rfl rfl) q7 _ (Tropic.spot_intro q11 q21 5 q7 23 rfl rfl) (@Tropic.Op.subRow q11 q7 _)) 2)
                                         have q48 := Tropic.Op.scaleMul q11 2 q7 q8 1 2 rfl (Tropic.Op.castRow q11 2)
                                         have q49 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q11 q21 11 q8 23 rfl rfl) _ _ (Tropic.spot_intro q11 q21 5 q7 23 rfl rfl) _ _ q48
                                         have q50 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzNeg _ _ _ q49)
                                         have q54 := And.left (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                         have q55 := @Iff.mp (0 < q7) (¬Tropic.Good q11 true true q7) (Tropic.Op.ltNot q11 (Tropic.Step.zero q11) q7) q54
                                         have q57 := fun (q53 : ¬Tropic.Promo q11 true q7 q8) => Tropic.Lin.finish q11 q21 true q7 true (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.spot_intro q11 q21 5 q7 23 rfl rfl) (Tropic.Pack.plus
                                           (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 5)) 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 23 11)))) (@Tropic.Lin.plus q11 q21 _ q7 _ (@Tropic.Lin.ofZero q11 q21 _ q7 _ q49) _ (@Tropic.Lin.ofNotPromo q11 q21 q7 _ q8 _ (Tropic.spot_intro q11 q21 11 q8 23 rfl rfl) q53)) 1
                                           (@Tropic.checked q11 q21 _ 23 rfl rfl) q55
                                         have q58 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q57)
                                         have q60 := fun (q47 : ¬Tropic.Cmp q11 q26 q8 q7) => have q51 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q21 5 q7 23 rfl rfl) q47 :); have q52 := (Tropic.Lin.times _ _ _ _
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) q51 2 :); (Tropic.Lin.finish q11 q21 true q8 true (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.spot_intro q11 q21 11 q8 23 rfl rfl)
                                                                                                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 11)) 1) (Tropic.Pack.swap
                                                                                                             (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 5)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                             (Nat.pow 23 5))) 2)) (Tropic.Lin.plus _ _ _ _ _ q50 _ q52) 0 (@Tropic.checked q11 q21 _ 23 rfl rfl) q58 :)
                                         have q61 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q57)
                                         have q62 := Tropic.Step.cmp_link _ q26 _ _ q61 (Tropic.Step.cmp_z _ _ _ _ q13)
                                         have q63 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q21 11 q8 23 rfl rfl) _ _ (Tropic.spot_intro q11 q21 5 q7 23 rfl rfl) (Classical.byContradiction q60) q62 (Tropic.Mag.twoMark q11 q15)
                                         have q70 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q49) _ (@Tropic.Lin.rzNeg q11 q21 _ (@Tropic.Lin.radd q11 q21 q20 _ (Tropic.spot_intro q11 q21 12 q20 23 rfl rfl) q18 _
                                           (@Tropic.spot_intro q11 q21 10 q18 23 rfl rfl) q8 _ (Tropic.spot_intro q11 q21 11 q8 23 rfl rfl) (@Tropic.Op.subRow q11 q8 q18)))
                                         have q71 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q11 q21 _ (@Tropic.Lin.radd q11 q21 q16 _ (Tropic.spot_intro q11 q21 6 q16 23 rfl rfl) _ _ (@Tropic.spot_intro q11 q21 8 _ 23 rfl rfl) q7 _
                                           (Tropic.spot_intro q11 q21 5 q7 23 rfl rfl) (@Tropic.Op.subRow q11 q7 _)) 2) _ q70
                                         have q72 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q11 q21 _ (@Tropic.Lin.rscale q11 q21 q17 _ (Tropic.spot_intro q11 q21 7 q17 23 rfl rfl) _ _ (@Tropic.spot_intro q11 q21 8 _ 23 rfl rfl) 1 2
                                           (@Tropic.Op.scaleMul q11 _ _ q17 1 2 rfl (Tropic.Op.castRow q11 2))) _ (@Tropic.Lin.radd q11 q21 q19 _ (Tropic.spot_intro q11 q21 9 q19 23 rfl rfl) q18 _
                                           (@Tropic.spot_intro q11 q21 10 q18 23 rfl rfl) q17 _ (Tropic.spot_intro q11 q21 7 q17 23 rfl rfl) (@Tropic.Op.subRow q11 q17 q18))) _ q71
                                         let q84 := Scale.R.val q6
                                         have q118 := fun (q1 : ¬q6 = q9) => have q81 := (fun (q79 : Tropic.Good q11 false false q19) => q1 (@Iff.mpr _ _ (@RTrop.eq q3 q6 q9) (@Iff.mpr _ _ (@Tropic.Op.eqSub q11 q17 q18) q79)) :);
                                           have q85 := (fun (q83 : q84 = q18) => q1 (@Iff.mpr _ _ (@RTrop.eq q3 q6 q9) q83) :); have q86 := (Tropic.Op.impApp _ _ (@Scale.R.gap q3 q6 q9) (Iff.mpr (@Iff.refl _) q85) :); have q88 := (fun
                                           (q82 : ¬Tropic.Cmp q11 q15 q12 q19) => @Iff.mp _ (¬¬Grow q15 1 (q84 - q18)) (@Iff.refl _) q86 (@Iff.mpr _ _ (@Iff.refl _) q82) :); have q89 := (Tropic.Mag.weak _ _ _ _ _ _
                                           (Tropic.spot_intro q11 q21 0 q12 23 rfl rfl) _ _ (Tropic.spot_intro q11 q21 9 q19 23 rfl rfl) (Classical.byContradiction q88) q14 (Tropic.Mag.rootMark q11 q15) :); have q102 := (fun
                                           (q42 : Tropic.Promo q11 true q7 q17) => have q44 := (Tropic.Step.cmp_link _ q26 _ _ (Tropic.Step.promo_cmp _ _ _ _ q42) (Tropic.Step.cmp_z _ _ _ _ q13) :); have q45 := (Tropic.Mag.weak _ _ _ _ _ _
                                           (Tropic.spot_intro q11 q21 7 q17 23 rfl rfl) _ _ (Tropic.spot_intro q11 q21 0 q12 23 rfl rfl) (@Scale.R.mod q3 q6) q44 (Tropic.Mag.rootMark q11 q15) :); have q46 := (Tropic.Mag.weak _ _ _ q26 _ _
                                           (Tropic.spot_intro q11 q21 5 q7 23 rfl rfl) _ _ (Tropic.spot_intro q11 q21 7 q17 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q42) (Tropic.Step.cmp_z _ _ _ _ q13) (Tropic.Mag.twoMark q11 q15) :);
                                           have q64 := (Tropic.Mag.plus _ _ _ _ q45 _ (Tropic.Mag.plus _ _ _ _ q46 _ q63) :); have q66 := (fun (q43 : ¬Tropic.Cmp q11 q15 q8 q12) => have q65 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                           (Tropic.spot_intro q11 q21 0 q12 23 rfl rfl) _ _ (Tropic.spot_intro q11 q21 11 q8 23 rfl rfl) q43 q14 _ q64 (@Tropic.checked q11 q21 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q65 :) :);
                                           have q67 := (Tropic.Op.impApp _ _ (@Scale.res_approx q3 q8) (Classical.byContradiction q66) :); have q68 := (@Iff.mp _ (¬Tropic.Cmp q11 q15 q12 q20) (@Iff.refl _) q67 :); have q76 := (fun
                                           (q74 : ¬Tropic.Cmp q11 q15 q7 q12) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q11 q21 q15 q15 q12 _ (Tropic.spot_intro q11 q21 0 q12 23 rfl rfl) q7 _
                                           (Tropic.spot_intro q11 q21 5 q7 23 rfl rfl) q74 q14 _ (@Tropic.Mag.plus q11 q21 q15 _ q45 _ q46) (@Tropic.checked q11 q21 _ 23 rfl rfl)) :); have q77 := (Tropic.Op.impApp _ _
                                           (@Scale.res_approx q3 q7) (Classical.byContradiction q76) :); have q78 := (@Iff.mp _ (¬Tropic.Cmp q11 q15 q12 q16) (@Iff.refl _) q77 :); have q92 := (fun (q73 : Tropic.Cmp q11 q26 q19 q16) =>
                                           have q90 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q21 9 q19 23 rfl rfl) _ _ (Tropic.spot_intro q11 q21 6 q16 23 rfl rfl) q73 q81 (Tropic.Mag.twoMark q11 q15) :);
                                           have q91 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q21 6 q16 23 rfl rfl) _ _ (Tropic.spot_intro q11 q21 0 q12 23 rfl rfl) q78 (Tropic.Step.cmp_link _ _ _ _ q73 q81) _
                                           (Tropic.Mag.plus _ _ _ _ q89 _ q90) (@Tropic.checked q11 q21 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q91 :) :); have q93 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                           (Tropic.spot_intro q11 q21 6 q16 23 rfl rfl) q92 :); have q94 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) q93 2 :); have q99 := (fun
                                           (q69 : ¬Tropic.Cmp q11 q26 q19 q20) => have q95 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q11 q21 12 q20 23 rfl rfl) q69 :); have q96 := (Tropic.Lin.plus _ _ _ _ _ q94
                                           (Tropic.Pack.spot (Nat.pow 23 12)) q95 :); have q97 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q19 _ q72) _ q96 :); (Tropic.Lin.finish q11 q21 false q19 false (Tropic.Pack.spot
                                           (Nat.pow 23 9)) (Tropic.spot_intro q11 q21 9 q19 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 7)) 1)
                                           (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 8)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 10)))
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 8)))
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 11)) 1) (Tropic.Pack.swap
                                           (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 5)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 10)))
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11)))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) 2) (Tropic.Pack.spot (Nat.pow 23 12)))) q97 0
                                           (@Tropic.checked q11 q21 _ 23 rfl rfl) q81 :) :); have q100 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q99) q81 :); have q101 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                           (Tropic.spot_intro q11 q21 12 q20 23 rfl rfl) _ _ (Tropic.spot_intro q11 q21 0 q12 23 rfl rfl) q68 q100 _ (@Tropic.Mag.plus q11 q21 q15 _ q89 _ (@Tropic.Mag.weak q11 q21 q15 q26 q19 _
                                           (Tropic.spot_intro q11 q21 9 q19 23 rfl rfl) q20 _ (Tropic.spot_intro q11 q21 12 q20 23 rfl rfl) (Classical.byContradiction q99) q81 (Tropic.Mag.twoMark q11 q15)))
                                           (@Tropic.checked q11 q21 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q101 :) :); have q103 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q21 7 q17 23 rfl rfl) q102 :); have q109 := (fun
                                           (q40 : ¬Tropic.Promo q11 true q7 q16) => have q104 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q21 6 q16 23 rfl rfl) q40 :); have q105 := (Tropic.Lin.times _ _ _ _
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) q104 2 :); have q106 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) q103 _ q105 :);
                                           have q107 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q41) _ q106 :); (Tropic.Lin.finish q11 q21 true q7 true (Tropic.Pack.spot (Nat.pow 23 5))
                                           (Tropic.spot_intro q11 q21 5 q7 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                           (Tropic.Pack.spot (Nat.pow 23 8)) 2))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap
                                           (Tropic.Pack.spot (Nat.pow 23 5)))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) 2))) q107 1
                                           (@Tropic.checked q11 q21 _ 23 rfl rfl) q55 :) :); have q110 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q109) :); have q111 := (Tropic.Step.cmp_link _ q26 _ _ q110
                                           (Tropic.Step.cmp_z _ _ _ _ q13) :); have q113 := (fun (q39 : ¬Tropic.Cmp q11 q15 q12 q16) => have q112 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q21 6 q16 23 rfl rfl) _ _
                                           (Tropic.spot_intro q11 q21 0 q12 23 rfl rfl) q39 q111 _ (@Tropic.Mag.plus q11 q21 q15 _ (@Tropic.Mag.strong q11 q21 q15 _ q12 _ (Tropic.spot_intro q11 q21 0 q12 23 rfl rfl) q7 _
                                           (Tropic.spot_intro q11 q21 5 q7 23 rfl rfl) q13 q14) _ (@Tropic.Mag.weak q11 q21 q15 q26 q7 _ (Tropic.spot_intro q11 q21 5 q7 23 rfl rfl) q16 _ (Tropic.spot_intro q11 q21 6 q16 23 rfl rfl) q110
                                           (Tropic.Step.cmp_z _ _ _ _ q13) (Tropic.Mag.twoMark q11 q15))) (@Tropic.checked q11 q21 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q112 :) :); have q115 := (fun (q38 : Tropic.Cmp q11 q15 q7 q12) =>
                                           @Iff.mp _ (¬Tropic.Cmp q11 q15 q12 q16) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx q3 q7) q38) (Classical.byContradiction q113) :); have q116 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                           (Tropic.spot_intro q11 q21 0 q12 23 rfl rfl) _ _ (Tropic.spot_intro q11 q21 5 q7 23 rfl rfl) q115 q14 _ (@Tropic.Mag.weak q11 q21 _ _ q7 _ (Tropic.spot_intro q11 q21 5 q7 23 rfl rfl) q12 _
                                           (Tropic.spot_intro q11 q21 0 q12 23 rfl rfl) (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q13) (@Tropic.Mag.leftMark q11 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q23)))
                                           (@Tropic.checked q11 q21 _ 23 rfl rfl) :); have q117 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q32 q37) q116 :); (Tropic.Mag.finish _ _ q117 :)
                                         exact Classical.byContradiction q118)]
  exact z.plays_of_beats (z.beats_full p) (by (set_option backward.isDefEq.respectTransparency false in
                                               rename_i qi1 _
                                               let q2 := z.toSettings
                                               have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                               let q4 := q2.bar
                                               let q5 := 2 * q4
                                               have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                               let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                               have q8 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.u) q4 (Tropic.Step.one q7)) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
                                               have q9 := Tropic.Step.cmp_link q7 (Scale.v q2.r) q4 (Tropic.Step.one q7) (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q8)
                                               have q10 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) (Tropic.fork q7 1 (fun h => q5) fun h => q4)) (Tropic.fork q7 4
                                                 (Tropic.fork q7 3 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q7 (Scale.v q2.h)) (Tropic.fork q7 5 (fun h => Scale.v q2.G) fun h => Tropic.Step.cost q7
                                                 (Scale.v q2.G))) }) 2 q4 7 rfl rfl
                                               have q11 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) (Tropic.fork q7 1 (fun h => q5) fun h => q4)) (Tropic.fork q7 4
                                                 (Tropic.fork q7 3 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q7 (Scale.v q2.h)) (Tropic.fork q7 5 (fun h => Scale.v q2.G) fun h => Tropic.Step.cost q7 (Scale.v q2.G))) }) 0
                                                 (Tropic.Step.one q7) 7 rfl rfl
                                               have q12 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Scale.v q2.G) (Scale.v q2.r)) (Scale.v q2.h))
                                               have q13 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q12)
                                               have q14 := Tropic.Mag.weak _ _ _ _ _ _ q10 _ _ q11 (And.right (Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q8) q13
                                               let q16 := Tropic.Step.two q7
                                               have q17 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q7 _ q5 _ (@Tropic.spot_intro q7 _ 1 q5 7 rfl rfl) q4 _ q10 1 2 (@Tropic.Op.scaleMul q7 _ q4 q5 1 2 rfl (@Tropic.Op.castRow q7 2)))
                                               have q22 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) (Tropic.fork q7 1 (fun h => q5) fun h => q4)) (Tropic.fork q7 4
                                                 (Tropic.fork q7 3 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q7 (Scale.v q2.h)) (Tropic.fork q7 5 (fun h => Scale.v q2.G) fun h => Tropic.Step.cost q7
                                                 (Scale.v q2.G))) }) 1 q5 7 rfl rfl
                                               have q24 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Scale.v q2.G) (Scale.v q2.r)) (Scale.v q2.h))
                                               have q26 := Tropic.checked q7 ({ base := 7, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) (Tropic.fork q7 1 (fun h => q5) fun h => q4)) (Tropic.fork q7 4
                                                 (Tropic.fork q7 3 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q7 (Scale.v q2.h)) (Tropic.fork q7 5 (fun h => Scale.v q2.G) fun h => Tropic.Step.cost q7 (Scale.v q2.G))) })
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                               have q28 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.r) (Scale.v q2.h) (Tropic.Step.one q7)) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))
                                               have q29 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) (Tropic.fork q7 1 (fun h => q5) fun h => q4)) (Tropic.fork q7 4
                                                 (Tropic.fork q7 3 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q7 (Scale.v q2.h)) (Tropic.fork q7 5 (fun h => Scale.v q2.G) fun h => Tropic.Step.cost q7 (Scale.v q2.G))) }) 3
                                                 (Scale.v q2.h) 7 rfl rfl
                                               have q30 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) (Tropic.fork q7 1 (fun h => q5) fun h => q4)) (Tropic.fork q7 4
                                                 (Tropic.fork q7 3 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q7 (Scale.v q2.h)) (Tropic.fork q7 5 (fun h => Scale.v q2.G) fun h => Tropic.Step.cost q7 (Scale.v q2.G))) }) 4
                                                 (Tropic.Step.cost q7 (Scale.v q2.h)) 7 rfl rfl
                                               have q31 := Tropic.Mag.weak _ _ _ q16 _ _ q29 _ _ q30 (Tropic.Step.cost_lb q7 (Scale.v q2.h)) (Tropic.Step.cmp_z _ _ _ _ q28) q24
                                               have q32 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 _ _ _ _ (@Tropic.spot_intro q7 _ 4 _ 7 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ _ q12)) _ q31
                                               have q33 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q11)) _ q32
                                               have q34 := Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ (@Tropic.spot_intro q7 _ 3 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))) q9 _ q33
                                                 (@Tropic.checked q7 _ _ 7 rfl rfl)
                                               have q35 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.h) (Scale.v q2.G) (Tropic.Step.one q7)) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))
                                               have q36 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) (Tropic.fork q7 1 (fun h => q5) fun h => q4)) (Tropic.fork q7 4
                                                 (Tropic.fork q7 3 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q7 (Scale.v q2.h)) (Tropic.fork q7 5 (fun h => Scale.v q2.G) fun h => Tropic.Step.cost q7 (Scale.v q2.G))) }) 5
                                                 (Scale.v q2.G) 7 rfl rfl
                                               have q37 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) (Tropic.fork q7 1 (fun h => q5) fun h => q4)) (Tropic.fork q7 4
                                                 (Tropic.fork q7 3 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q7 (Scale.v q2.h)) (Tropic.fork q7 5 (fun h => Scale.v q2.G) fun h => Tropic.Step.cost q7 (Scale.v q2.G))) }) 6
                                                 (Tropic.Step.cost q7 (Scale.v q2.G)) 7 rfl rfl
                                               have q38 := Tropic.Mag.weak _ _ _ q16 _ _ q36 _ _ q37 (Tropic.Step.cost_lb q7 (Scale.v q2.G)) (Tropic.Step.cmp_z _ _ _ _ q35) q24
                                               have q39 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 _ _ _ _ (@Tropic.spot_intro q7 _ 6 _ 7 rfl rfl) (@Tropic.Mag.leftMark q7 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q12))) _ q38
                                               have q40 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q11)) _ q39
                                               have q41 := Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ (@Tropic.spot_intro q7 _ 5 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))) q9 _ q40
                                                 (@Tropic.checked q7 _ _ 7 rfl rfl)
                                               have q43 := fun (q1 : ¬Scale.Mod q2.G q5) => have q21 := (fun (q15 : ¬Tropic.Cmp q7 q16 q5 q4) => have q18 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))
                                                 (Tropic.Lin.ofSmall _ _ false _ true _ _ q10 q15) 2 :); have q19 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q5 _ q17) _ q18 :); (Tropic.Lin.finish _ _ _ _ true _
                                                 (@Tropic.spot_intro q7 _ 1 q5 7 rfl rfl) _ q19 0 (@Tropic.checked q7 _ _ 7 rfl rfl) (@Tropic.Step.cmp_z q7 _ q5 _ q1) :) :); have q23 := (Tropic.Step.cmp_z q7 (Scale.v q2.G) q5
                                                 (Tropic.Step.one q7) q1 :); have q25 := (Tropic.Mag.weak _ _ _ _ _ _ q22 _ _ q10 (Classical.byContradiction q21) q23 q24 :); have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ q22 q1 q9 _
                                                 (Tropic.Mag.plus _ _ _ _ q14 _ q25) q26 :); have q42 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q27 q34) q41 :); (Tropic.Mag.finish _ _ q42 :)
                                               exact Classical.byContradiction q43))

variable {z} {K L : z.soil p} {X : z.Stage} {t : z.G.R} {d : z.Pulse p}

lemma Model.wind (h : Model X K L) (hd : z.Plays d t) :
    Marks X (X.obj.rollIm t) (K ⊔ z.gust d ◃ L) := by
  rw [Wind.blow,gust_pen]; exact h.rollIm hd

end Boat
end OAI.NumberTheory.RankCircuits.Square
