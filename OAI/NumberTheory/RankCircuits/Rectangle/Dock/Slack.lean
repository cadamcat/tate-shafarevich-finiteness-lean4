-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: geometric layer -/
module
public import OAI.NumberTheory.EllipticRank.Ambient.Basin.Basin
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Exchange

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}

lemma no_later (p) {h x : ℝˢ} (mh : z.G.Mod h) (pos : 0 < z.G.res h)
    (l : h ≤ₐ[z.G.v] x) :
    ∃ d : z.Pulse p, z.Plays d (z.G.res h) ∧ ∀ c : z.Cell p, c.height (d c) ≤ x := by
  let b := min h (x-1/z.n)
  have e : b =ₐ[z.G.v] h := by unfold b; (set_option backward.isDefEq.respectTransparency false in
                                          let q2 := z.toSettings
                                          let q3 := Scale.v q2.G
                                          let q4 := x - 1 / hnatCast q2.n
                                          let q5 := min h q4
                                          have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                          let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                          let q8 := q5 - h
                                          let q9 := Tropic.Step.one q7
                                          let q10 := Tropic.Op.sub q7 h q5
                                          let q11 : (Tropic.Basis q7) := { base := 27, env := Tropic.fork q7 8 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => 1 / hnatCast q2.n) fun h => Tropic.Op.inv q7 (hnatCast q2.n))
                                                                             (Tropic.fork q7 2 (fun h => q4) fun h => x)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Op.sub q7 q4 q5) fun h => q5) (Tropic.fork q7 6 (fun h => q8)
                                                                             (Tropic.fork q7 7 (fun h_1 => h) fun h_1 => h - x)))) (Tropic.fork q7 12 (Tropic.fork q7 10 (Tropic.fork q7 9 (fun h_1 => Tropic.Op.sub q7 (max (h - x) 0) (h - x))
                                            fun h_1 => max (h - x) 0) (Tropic.fork q7 11 (fun h => Tropic.Step.cost q7 q3) fun h => q9)) (Tropic.fork q7 14 (Tropic.fork q7 13 (fun h => q3) fun h => hnatCast q2.T ^ 4) (Tropic.fork q7 15
                                            (fun h => hnatCast q2.n) (Tropic.fork q7 16 (fun h => hnatCast q2.T) fun h => q10)))) }
                                          have q12 := Tropic.spot_intro q7 q11 0 (1 / hnatCast q2.n) 27 rfl rfl
                                          have q13 := Tropic.spot_intro q7 q11 1 (Tropic.Op.inv q7 (hnatCast q2.n)) 27 rfl rfl
                                          have q14 := Tropic.Op.scaleMul _ _ _ (1 / hnatCast q2.n) _ _ (Tropic.Op.divRow q7 q9 (hnatCast q2.n)) (Tropic.Op.oneRow q7)
                                          have q15 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q12 _ _ q13 _ _ q14)
                                          have q16 := Tropic.Lin.rzPlus _ _ _ q15 _ (@Tropic.Lin.rzPlus q7 q11 _ (@Tropic.Lin.radd q7 q11 q4 _ (@Tropic.spot_intro q7 q11 2 q4 27 rfl rfl) _ _ q12 x _
                                            (@Tropic.spot_intro q7 q11 3 x 27 rfl rfl) (@Tropic.Op.subRow q7 x _)) _ (@Tropic.Lin.radd q7 q11 _ _ (@Tropic.spot_intro q7 q11 4 _ 27 rfl rfl) q5 _
                                            (@Tropic.spot_intro q7 q11 5 q5 27 rfl rfl) q4 _ (@Tropic.spot_intro q7 q11 2 q4 27 rfl rfl) (@Tropic.Op.subRow q7 q4 q5)))
                                          have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q11 6 q8 27 rfl rfl) _ _ (Tropic.spot_intro q7 q11 7 h 27 rfl rfl) _ _ (Tropic.spot_intro q7 q11 5 q5 27 rfl rfl) (Tropic.Op.subRow q7 q5 h)
                                          have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q11 8 (h - x) 27 rfl rfl) _ _ (Tropic.spot_intro q7 q11 3 x 27 rfl rfl) _ _ (Tropic.spot_intro q7 q11 7 h 27 rfl rfl)
                                            (Tropic.Op.subRow q7 h x)
                                          have q19 := Tropic.Lin.rzPlus _ _ _ q18 _ (@Tropic.Lin.rzNeg q7 q11 _ (@Tropic.Lin.radd q7 q11 _ _ (@Tropic.spot_intro q7 q11 9 _ 27 rfl rfl) _ _ (Tropic.spot_intro q7 q11 8 (h - x) 27 rfl rfl) _ _
                                            (@Tropic.spot_intro q7 q11 10 _ 27 rfl rfl) (@Tropic.Op.subRow q7 _ _)))
                                          have q20 := Tropic.Lin.rzPlus _ _ _ q16 _ (Tropic.Lin.rzPlus _ _ _ q17 _ q19)
                                          let q22 := Tropic.Step.two q7
                                          have q23 := Tropic.spot_intro q7 q11 15 (hnatCast q2.n) 27 rfl rfl
                                          let q25 := Scale.v q2.sharp
                                          have q26 := @Iff.mp _ (¬Tropic.Cmp q7 q25 (hnatCast q2.T) q9) (@Iff.refl _) (@And.left _ _ (@Settings.bounds q2))
                                          have q28 := fun (q24 : (Tropic.Good q7 false false (hnatCast q2.T ^ 4) :)) => have q27 := (@Iff.mp (Tropic.Good q7 false false (hnatCast q2.T ^ 4) :) (Tropic.Good q7 false false (hnatCast q2.T))
                                            (@Tropic.Step.pow_zero_link q7 _ _ 3 rfl) q24 :); (Tropic.Step.cmp_z _ _ _ _ q26 q27 :)
                                          have q29 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q11 12 q9 27 rfl rfl)
                                          have q30 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q25 _ q29) 5
                                          have q31 := @Iff.mp _ (¬Tropic.Cmp q7 q25 (hnatCast q2.n) (hnatCast q2.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q2))
                                          have q32 := Tropic.Mag.ofInv _ _ _ _ q23 _ _ q13 rfl (Tropic.Step.cmp_z _ _ _ _ q31)
                                          have q33 := Tropic.Mag.ofUnit _ _ q25 _ (Tropic.Mag.negUnit _ _ _ q32)
                                          have q36 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                          have q37 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.u) q2.bar q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                          have q38 := Tropic.Step.cmp_link q7 (Scale.v q2.r) q2.bar q9 (And.left q36) (Tropic.Step.cmp_z _ _ _ _ q37)
                                          have q39 := Tropic.Mag.ofUnit _ _ q25 _ (Tropic.Mag.negUnit _ _ _ q29)
                                          have q41 := Tropic.Mag.ofUnit _ _ q22 _ (Tropic.Mag.negUnit _ _ _ q29)
                                          have q42 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.h) q3 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q36))
                                          have q43 := Tropic.Step.cmp_link _ q22 _ _ (Tropic.Step.cost_lb q7 q3) (Tropic.Step.cmp_z _ _ _ _ q42)
                                          have q49 := @Iff.mp _ (¬Tropic.Cmp q7 q22 q3 q9) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q2))
                                          have q50 := Tropic.checked q7 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                            (Nat.pow 27 12)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 27 13))))))) 27 rfl rfl
                                          have q52 := fun (q40 : Tropic.Cmp q7 q22 (Tropic.Step.cost q7 q3) q9) => have q44 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q7 q11 11 _ 27 rfl rfl) _ _
                                            (Tropic.spot_intro q7 q11 12 q9 27 rfl rfl) q40 q43 (Tropic.Mag.rootMark q7 q22) :); have q45 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q7 q11 11 _ 27 rfl rfl) _
                                            (Tropic.Mag.plus _ _ _ _ q41 _ q44) (@Tropic.checked q7 q11 _ 27 rfl rfl) :); have q46 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q11 11 _ 27 rfl rfl) q45 :);
                                            have q47 := (Tropic.Mag.plus _ _ _ _ q46 _ (@Tropic.Mag.weak q7 q11 q22 q22 q3 _ (Tropic.spot_intro q7 q11 13 q3 27 rfl rfl) _ _ (@Tropic.spot_intro q7 q11 11 _ 27 rfl rfl)
                                            (Tropic.Step.cost_lb q7 q3) (Tropic.Step.cmp_z _ _ _ _ q42) (Tropic.Mag.rootMark q7 q22)) :); have q48 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q22 _ q29) _ q47 :);
                                            have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q11 12 q9 27 rfl rfl) _ _ (Tropic.spot_intro q7 q11 13 q3 27 rfl rfl) q49 q38 _ q48 q50 :); (Tropic.Mag.finish _ _ q51 :)
                                          have q53 := Tropic.Mag.weak _ _ _ q22 _ _ (@Tropic.spot_intro q7 q11 11 _ 27 rfl rfl) _ _ (Tropic.spot_intro q7 q11 13 q3 27 rfl rfl) (Tropic.Step.cost_ub _ _ q52) q43 (Tropic.Mag.twoMark q7 q25)
                                          have q54 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q11 13 q3 27 rfl rfl) _ _ (Tropic.spot_intro q7 q11 12 q9 27 rfl rfl) (@And.right _ _ (@Settings.on_sharp q2))
                                            (Tropic.Step.cmp_z _ _ _ _ q42) (Tropic.Mag.rootMark q7 q25)
                                          have q55 := Tropic.Mag.plus _ _ _ _ q39 _ (Tropic.Mag.plus _ _ _ _ q53 _ q54)
                                          have q56 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q7 q11 11 _ 27 rfl rfl) _ q55 (@Tropic.checked q7 q11 _ 27 rfl rfl)
                                          have q59 := Tropic.Mag.ofUnit _ _ q25 _ (@Tropic.Mag.negUnit q7 q11 _ (@Tropic.Mag.ofPow q7 q11 _ _ (@Tropic.spot_intro q7 q11 16 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q7 q11 14 _ 27 rfl rfl) 4 rfl
                                            (@Tropic.Step.cmp_z q7 q25 _ q9 q26)))
                                          have q66 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q11 _ (@Tropic.Lin.radd q7 q11 q10 _ (@Tropic.spot_intro q7 q11 17 q10 27 rfl rfl) q5 _ (Tropic.spot_intro q7 q11 5 q5 27 rfl rfl) h _
                                            (Tropic.spot_intro q7 q11 7 h 27 rfl rfl) (@Tropic.Op.subRow q7 h q5))) _ (@Tropic.Lin.rzNeg q7 q11 _ q17)
                                          have q74 := Tropic.spot_intro q7 q11 10 (max (h - x) 0) 27 rfl rfl
                                          have q79 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q7 q11 9 _ 27 rfl rfl) (Tropic.Op.maxX q7 (h - x) (Tropic.Step.zero q7))
                                          have q93 := fun (q1 : ¬AlmostEq q3 q5 h) => have q35 := (fun (q34 : ¬Tropic.Cmp q7 q3 q9 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q34) :); have q57 := (Tropic.Mag.weak _ _ _ _ _ _
                                            (Tropic.spot_intro q7 q11 12 q9 27 rfl rfl) _ _ (Tropic.spot_intro q7 q11 6 q8 27 rfl rfl) (Classical.byContradiction q35) q38 q56 :); have q58 := (Tropic.Mag.plus _ _ _ _ q30 _
                                            (Tropic.Mag.plus _ _ _ _ q33 _ q57) :); have q63 := (fun (q21 : Tropic.Cmp q7 q22 q8 (Tropic.Op.inv q7 (hnatCast q2.n))) => have q60 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 q11 q25 _
                                            (@Tropic.Mag.strong q7 q11 q25 q25 q9 _ (Tropic.spot_intro q7 q11 12 q9 27 rfl rfl) _ _ (@Tropic.spot_intro q7 q11 16 _ 27 rfl rfl) q26 q38) 4) _ (@Tropic.Mag.weak q7 q11 q25 q22 q8 _
                                            (Tropic.spot_intro q7 q11 6 q8 27 rfl rfl) _ _ q13 q21 (@Tropic.Step.cmp_link q7 q3 q9 q8 (Classical.byContradiction q35) q38) (Tropic.Mag.twoMark q7 q25)) :);
                                            have q61 := (Tropic.Mag.plus _ _ _ _ q58 _ (Tropic.Mag.plus _ _ _ _ q59 _ q60) :); have q62 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 q11 14 _ 27 rfl rfl) _ _ q23 (@Iff.mp _ _
                                            (@Iff.refl _) (@And.right _ _ (@Settings.bounds q2))) q28 _ q61 (@Tropic.checked q7 q11 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q62 :) :); have q64 := (Tropic.Lin.plus q7 q11 true q8
                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                            (Nat.pow 27 1)) 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 27 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))))) (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10)))))))) (Tropic.Lin.ofZero _ _ true q8 _ q20) (Tropic.Pack.swap
                                            (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q13 q63) :); have q69 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q35) q38 :); have q71 := (fun
                                            (q65 : Tropic.Good q7 false false q10) => have q67 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q7 q11 17 q10 27 rfl rfl) q65 :); have q68 := (Tropic.Lin.plus _ _ _ _ _
                                            (Tropic.Lin.ofZero _ _ false q8 _ q66) (Tropic.Pack.spot (Nat.pow 27 17)) q67 :); (Tropic.Lin.finish q7 q11 false q8 true (Tropic.Pack.spot (Nat.pow 27 6))
                                            (Tropic.spot_intro q7 q11 6 q8 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 17)) (Tropic.Pack.spot
                                            (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.spot (Nat.pow 27 7)))
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))))) (Tropic.Pack.spot (Nat.pow 27 17))) q68 0 (@Tropic.checked q7 q11 _ 27 rfl rfl) q69 :) :); have q72 := (Tropic.Step.of_zero _ _ true
                                            (Tropic.Op.minComp q7 h q4 q71) :); have q73 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (@Tropic.spot_intro q7 q11 4 _ 27 rfl rfl) q72 :); have q78 := (fun (q75 : Tropic.Promo q7 true q8 (max
                                            (h - x) 0)) => have q76 := (Tropic.Step.cmp_link _ q22 _ _ (Tropic.Step.promo_cmp _ _ _ _ q75) q69 :); have q77 := (Tropic.Mag.forceOut _ _ _ _ _ _ q74 _ _
                                            (Tropic.spot_intro q7 q11 12 q9 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) l) q76 _ (@Tropic.Mag.plus q7 q11 q3 _ (@Tropic.Mag.weak q7 q11 q3 q3 q9 _ (Tropic.spot_intro q7 q11 12 q9 27 rfl rfl) q8 _
                                            (Tropic.spot_intro q7 q11 6 q8 27 rfl rfl) (Classical.byContradiction q35) q38 (@Tropic.Mag.rootMark q7 q3)) _ (@Tropic.Mag.weak q7 q11 q3 q22 q8 _
                                            (Tropic.spot_intro q7 q11 6 q8 27 rfl rfl) _ _ q74 (Tropic.Step.promo_cmp _ _ _ _ q75) q69 (@Tropic.Mag.twoMark q7 q3))) (@Tropic.checked q7 q11 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q77 :) :);
                                            have q80 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q74 q78) (Tropic.Pack.spot (Nat.pow 27 9)) q79 :);
                                            have q81 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))) q73 _ q80 :); have q88 := (fun (q83 : Tropic.Good q7 true true q10) =>
                                            have q84 := (Tropic.Step.sign_zero _ _ (Tropic.Op.minX q7 h q4) q83 :); have q85 := (Tropic.Lin.ofGood _ _ false q8 false _ _ (Tropic.spot_intro q7 q11 17 q10 27 rfl rfl) q84 :);
                                            have q86 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q8 _ q66) (Tropic.Pack.spot (Nat.pow 27 17)) q85 :); (Tropic.Lin.finish q7 q11 false q8 true (Tropic.Pack.spot (Nat.pow 27 6))
                                            (Tropic.spot_intro q7 q11 6 q8 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 17)) (Tropic.Pack.spot
                                            (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.spot (Nat.pow 27 7)))
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))))) (Tropic.Pack.spot (Nat.pow 27 17))) q86 0 (@Tropic.checked q7 q11 _ 27 rfl rfl) q69 :) :); have q90 := (fun
                                            (q82 : ¬Tropic.Promo q7 false q10 q8) => Tropic.Lin.finish q7 q11 true q10 true (Tropic.Pack.spot (Nat.pow 27 17)) (Tropic.spot_intro q7 q11 17 q10 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 17)) (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))))) (Tropic.Pack.swap
                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))))) (Tropic.Pack.spot (Nat.pow 27 6)))
                                            (@Tropic.Lin.plus q7 q11 _ q10 _ (@Tropic.Lin.ofZero q7 q11 _ q10 _ q66) _ (@Tropic.Lin.ofNotPromo q7 q11 q10 _ q8 _ (Tropic.spot_intro q7 q11 6 q8 27 rfl rfl) q82)) 0
                                            (@Tropic.checked q7 q11 _ 27 rfl rfl) q88 :); have q91 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q90) :);
                                            (Tropic.Lin.finish q7 q11 true q8 false (Tropic.Pack.spot (Nat.pow 27 6)) (@Tropic.spot_intro _ _ 6 _ 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 1)) 1)))) (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10)))))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 27 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.spot
                                               (Nat.pow 27 9))))) (Tropic.Lin.plus _ _ _ _ _ q64 _ q81) 0 (@Tropic.checked q7 q11 _ 27 rfl rfl) q91 :)
                                          exact Classical.byContradiction q93)
  have bp : 0 ≤ b := by (set_option backward.isDefEq.respectTransparency false in
                         let q2 := z.G
                         let q3 := Scale.R.val (Scale.res q2 h)
                         let q4 := @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (@Scale.R.val q2 0) q3
                         have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                         let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                         let q7 := Tropic.Step.one q6
                         have q8 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q4) fun h => q3) (Tropic.fork q6 2 (fun h => Tropic.Step.zero q6) fun h_1 => b - h))
                                                              (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q7) fun h_1 => h) (Tropic.fork q6 6 (fun h => b) fun h_1 => h - q3)) }) 0 q4 11 rfl rfl
                         have q9 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q4) fun h => q3) (Tropic.fork q6 2 (fun h => Tropic.Step.zero q6) fun h_1 => b - h))
                                                              (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q7) fun h_1 => h) (Tropic.fork q6 6 (fun h => b) fun h_1 => h - q3)) }) 1 q3 11 rfl rfl
                         have q10 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q4) fun h => q3) (Tropic.fork q6 2 (fun h => Tropic.Step.zero q6) fun h_1 => b - h))
                                                               (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q7) fun h_1 => h) (Tropic.fork q6 6 (fun h => b) fun h_1 => h - q3)) }) 2 (Tropic.Step.zero q6) 11 rfl rfl
                         have q11 := Tropic.Lin.radd _ _ _ _ q8 _ _ q9 _ _ q10 (Tropic.Op.subRow q6 (Tropic.Step.zero q6) q3)
                         have q12 := Tropic.Lin.ofZero _ _ false q4 _ (Tropic.Lin.rzNeg _ _ _ q11)
                         let q14 := Tropic.Step.two q6
                         have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 _ _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 3 _ 11 rfl rfl) h _ (@Tropic.spot_intro q6 _ 5 h 11 rfl rfl) b _
                           (@Tropic.spot_intro q6 _ 6 b 11 rfl rfl) (@Tropic.Op.subRow q6 b h))) _ (@Tropic.Lin.rzNeg q6 _ _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 7 _ 11 rfl rfl) q3 _ q9 h _
                           (@Tropic.spot_intro q6 _ 5 h 11 rfl rfl) (@Tropic.Op.subRow q6 h q3)))
                         have q17 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q4) fun h => q3) (Tropic.fork q6 2 (fun h => Tropic.Step.zero q6) fun h_1 => b - h))
                                                               (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q7) fun h_1 => h) (Tropic.fork q6 6 (fun h => b) fun h_1 => h - q3)) }) 6 b 11 rfl rfl
                         have q23 := fun (q21 : Tropic.Good q6 false false q3) => @Iff.mp (@LT.lt (Obj.El (fixed ℝ)) _ (@Scale.R.val q2 0) q3) (¬Tropic.Good q6 true true q3) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q3) (@Iff.mp _ _
                           (@RTrop.lt q2 _ _) pos) (Tropic.Step.of_zero q6 q3 true q21)
                         let q26 := Scale.v q2
                         have q30 := fun (q27 : @Eq (Obj.El (fixed ℝ)) (@Scale.R.val q2 0) q3) => have q28 := (Tropic.Step.of_zero q6 q3 true (@Iff.mp _ _ (@Tropic.Op.eqZero q6 q3) q27) :);
                           (@Iff.mp (@LT.lt (Obj.El (fixed ℝ)) _ (@Scale.R.val q2 0) q3) (¬Tropic.Good q6 true true q3) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q3) (@Iff.mp _ _ (@RTrop.lt q2 _ _) pos) q28 :)
                         have q31 := Tropic.Op.impApp _ _ (@Scale.R.gap q2 0 (Scale.res q2 h)) (Iff.mpr (@Iff.refl _) q30)
                         have q33 := fun (q25 : ¬Tropic.Cmp q6 q26 q7 q4) => @Iff.mp _ (¬¬Grow q26 1 q4) (@Iff.refl _) q31 (@Iff.mpr _ _ (@Iff.refl _) q25)
                         have q34 := And.right (And.right (Settings.gaps z.toSettings))
                         have q35 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v z.u) z.bar q7) (@Iff.refl _) (@And.left _ _ (And.right (Settings.gaps z.toSettings)))
                         have q36 := Tropic.Step.cmp_link q6 (Scale.v z.r) z.bar q7 (And.left (And.right q34)) (Tropic.Step.cmp_z _ _ _ _ q35)
                         have q37 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 4 q7 11 rfl rfl) _ _ q8 (Classical.byContradiction q33) q36 (Tropic.Mag.rootMark q6 q26)
                         have q39 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q36
                         have q41 := Tropic.checked q6 ({ base := 11, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q4) fun h => q3) (Tropic.fork q6 2 (fun h => Tropic.Step.zero q6) fun h_1 => b - h))
                                                            (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q7) fun h_1 => h) (Tropic.fork q6 6 (fun h => b) fun h_1 => h - q3)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                           (Nat.pow 11 2))) (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) 1))) 11 rfl rfl
                         have q43 := fun (q38 : ¬Tropic.Cmp q6 q14 q4 q3) => have q40 := (Tropic.Lin.plus q6
                           ({ base := 11, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q4) fun h => q3) (Tropic.fork q6 2 (fun h => Tropic.Step.zero q6) fun h_1 => b - h)) (Tropic.fork q6 5 (Tropic.fork q6 4
                           (fun h => q7) fun h_1 => h) (Tropic.fork q6 6 (fun h => b) fun h_1 => h - q3)) }) false q4 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofGood _ _ false q4 true _ _ q10 rfl) (Tropic.Pack.spot
                           (Nat.pow 11 1)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q9 q38) :); (Tropic.Lin.finish _ _ _ _ true _ q8 _ (Tropic.Lin.plus _ _ _ _ _ q12 _ q40) 0 q41 q39 :)
                         have q44 := Tropic.Mag.weak _ _ _ _ _ _ q8 _ _ q9 (Classical.byContradiction q43) q39 (Tropic.Mag.twoMark q6 q26)
                         have q46 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q4) fun h => q3) (Tropic.fork q6 2 (fun h => Tropic.Step.zero q6) fun h_1 => b - h))
                                                               (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q7) fun h_1 => h) (Tropic.fork q6 6 (fun h => b) fun h_1 => h - q3)) }) 7 (h - q3) 11 rfl rfl
                         have q47 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q4) fun h => q3) (Tropic.fork q6 2 (fun h => Tropic.Step.zero q6) fun h_1 => b - h))
                                                               (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q7) fun h_1 => h) (Tropic.fork q6 6 (fun h => b) fun h_1 => h - q3)) }) 4 q7 11 rfl rfl
                         have q48 := @Iff.mp _ (¬Tropic.Cmp q6 q26 q7 (h - q3)) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx q2 h) mh)
                         have q49 := Tropic.checked q6 ({ base := 11, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q4) fun h => q3) (Tropic.fork q6 2 (fun h => Tropic.Step.zero q6) fun h_1 => b - h))
                                                            (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q7) fun h_1 => h) (Tropic.fork q6 6 (fun h => b) fun h_1 => h - q3)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                           (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus
                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                           (Nat.pow 11 0))))))) 11 rfl rfl
                         have q51 := fun (q20 : Tropic.Promo q6 false q3 (h - q3)) => have q24 := (Tropic.Step.cmp_link _ q14 _ _ (@Tropic.Step.promo_cmp q6 q3 _ _ q20) q23 :); have q45 := (Tropic.Mag.plus _ _ _ _
                           (@Tropic.Mag.weak q6 _ q26 q14 q3 _ q9 _ _ (@Tropic.spot_intro q6 _ 7 _ 11 rfl rfl) (@Tropic.Step.promo_cmp q6 q3 _ _ q20) q23 (@Tropic.Mag.twoMark q6 q26)) _ q44 :);
                           have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _ q46 _ _ q47 q48 q24 _ (Tropic.Mag.plus _ _ _ _ q37 _ q45) q49 :); (Tropic.Mag.finish _ _ q50 :)
                         have q52 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q4) fun h => q3) (Tropic.fork q6 2 (fun h => Tropic.Step.zero q6) fun h_1 => b - h))
                                                               (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q7) fun h_1 => h) (Tropic.fork q6 6 (fun h => b) fun h_1 => h - q3)) }) 3 (b - h) 11 rfl rfl
                         have q57 := @Iff.mp _ (¬Tropic.Cmp q6 q26 q7 (b - h)) (@Iff.refl _) e
                         have q59 := Tropic.checked q6 ({ base := 11, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q4) fun h => q3) (Tropic.fork q6 2 (fun h => Tropic.Step.zero q6) fun h_1 => b - h))
                                                            (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q7) fun h_1 => h) (Tropic.fork q6 6 (fun h => b) fun h_1 => h - q3)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                           (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus
                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                           (Nat.pow 11 0))))))) 11 rfl rfl
                         have q64 := fun (q1 : ¬0 ≤ b) => have q18 := (Tropic.Lin.ofGood _ _ true q3 true _ _ q17 (Tropic.Step.sign_cover q6 b q1) :); have q19 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q3 _ q16)
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) q18 :); have q55 := (fun (q15 : ¬Tropic.Cmp q6 q14 q3 (b - h)) => have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 3))
                           (Tropic.Lin.ofSmall _ _ true _ false _ _ q52 q15) (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q46 q51) :); (Tropic.Lin.finish q6
                           ({ base := 11, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q4) fun h => q3) (Tropic.fork q6 2 (fun h => Tropic.Step.zero q6) fun h_1 => b - h)) (Tropic.fork q6 5 (Tropic.fork q6 4
                           (fun h => q7) fun h_1 => h) (Tropic.fork q6 6 (fun h => b) fun h_1 => h - q3)) }) true q3 true (Tropic.Pack.spot (Nat.pow 11 1)) q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                           (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6)))) (Tropic.Pack.plus
                           (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 7)))) (Tropic.Lin.plus _ _ _ _ _ q19 _ q53) 0 (@Tropic.checked q6 _ _ 11 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q3)
                           (@Iff.mp _ _ (@RTrop.lt q2 _ _) pos)) :) :); have q56 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q55) q23 :); have q61 := (fun (q13 : Tropic.Cmp q6 q14 q4 q3) =>
                           have q58 := (Tropic.Mag.plus _ _ _ _ q37 _ (@Tropic.Mag.plus q6 _ q26 _ (@Tropic.Mag.weak q6 _ q26 q14 q3 _ q9 _ _ q52 (Classical.byContradiction q55) q23 (Tropic.Mag.twoMark q6 q26)) _
                           (@Tropic.Mag.weak q6 _ q26 q14 q4 _ q8 q3 _ q9 q13 q39 (Tropic.Mag.twoMark q6 q26))) :); have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _ q52 _ _ q47 q57 q56 _ q58 q59 :); (Tropic.Mag.finish _ _ q60 :) :);
                           have q62 := (Tropic.Lin.plus q6 ({ base := 11, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q4) fun h => q3) (Tropic.fork q6 2 (fun h => Tropic.Step.zero q6) fun h_1 => b - h))
                                                                (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q7) fun h_1 => h) (Tropic.fork q6 6 (fun h => b) fun h_1 => h - q3)) }) false q4 (Tropic.Pack.swap (Tropic.Pack.spot
                           (Nat.pow 11 2))) (Tropic.Lin.ofGood _ _ false q4 true _ _ q10 rfl) (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q9 q61) :);
                           (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q12 _ q62) 0 q41 q39 :)
                         exact Classical.byContradiction q64)
  exact ⟨z.pulse p b,z.plays_of_beats (fun c => (z.beats_pulse bp p c).trans e) mh,
    fun c => (z.pulse_est bp c).2.trans (add_le_of_le_sub_left (by
      have k : c.tick / c.freq / z.n ≤ 1/z.n := by (set_option backward.isDefEq.respectTransparency false in
                                                    rename_i qi1
                                                    let q2 := Cell.tick c / Cell.freq c
                                                    let q3 := z.toSettings
                                                    let q4 : (Hy ℝ) := hnatCast q3.n
                                                    let q5 := q2 / q4
                                                    have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                    let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                    let q8 := Tropic.Step.one q7
                                                    let q9 : (Tropic.Basis q7) := { base := 35, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => 1 / q4) fun h => Tropic.Op.inv q7 q4) (Tropic.fork q7 2
                                                                                      (fun h => Tropic.Op.sub q7 q5 (1 / q4)) fun h => q5)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Op.sub q7 (Cell.tick c) (Tropic.Op.inv q7 q4))
                                                                                      fun h => Cell.tick c) (Tropic.fork q7 6 (fun h => hnatCast q3.T ^ 4) fun h => q4))) (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => q8)
                                                      fun h => Cell.freq c) (Tropic.fork q7 10 (fun h => Tropic.Op.inv q7 (Cell.freq c)) fun h => q2)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => hnatCast q3.T) fun h =>
                                                      Tropic.Op.sub q7 q8 (Cell.lo c)) (Tropic.fork q7 14 (fun h => Cell.lo c) fun h => Tropic.Op.sub q7 (Cell.lo c) (Cell.freq c)))) }
                                                    have q10 := Tropic.spot_intro q7 q9 2 (Tropic.Op.sub q7 q5 (1 / q4)) 35 rfl rfl
                                                    have q11 := Tropic.Lin.radd _ _ _ _ q10 _ _ (Tropic.spot_intro q7 q9 0 (1 / q4) 35 rfl rfl) _ _ (Tropic.spot_intro q7 q9 3 q5 35 rfl rfl) (Tropic.Op.subRow q7 q5 (1 / q4))
                                                    have q12 := Tropic.spot_intro q7 q9 5 (Cell.tick c) 35 rfl rfl
                                                    have q13 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q7 q9 4 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q7 q9 1 _ 35 rfl rfl) _ _ q12 (@Tropic.Op.subRow q7 _ _)
                                                    have q14 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q11) _ q13
                                                    have q15 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q9 0 (1 / q4) 35 rfl rfl) _ _ (@Tropic.spot_intro q7 q9 1 _ 35 rfl rfl) _ _ (@Tropic.Op.scaleMul q7 q8 _ _ 1 1
                                                      (@Tropic.Op.divRow q7 q8 q4) (@Tropic.Op.oneRow q7))
                                                    have q16 := Tropic.Lin.ofZero _ _ true (Cell.tick c) _ (Tropic.Lin.rzPlus _ _ _ q15 _ q14)
                                                    let q18 := Tropic.Step.two q7
                                                    let q20 := Scale.v q3.sharp
                                                    have q21 := @Iff.mp _ (¬Tropic.Cmp q7 q20 (hnatCast q3.T) q8) (@Iff.refl _) (@And.left _ _ (@Settings.bounds q3))
                                                    have q23 := fun (q19 : (Tropic.Good q7 false false (hnatCast q3.T ^ 4) :)) => have q22 := (@Iff.mp (Tropic.Good q7 false false (hnatCast q3.T ^ 4) :) (Tropic.Good q7 false false
                                                      (hnatCast q3.T)) (@Tropic.Step.pow_zero_link q7 _ _ 3 rfl) q19 :); (Tropic.Step.cmp_z _ _ _ _ q21 q22 :)
                                                    have q24 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q9 8 q8 35 rfl rfl)
                                                    have q25 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q20 _ q24) 5
                                                    have q26 := Tropic.spot_intro q7 q9 9 (Cell.freq c) 35 rfl rfl
                                                    have q27 := Tropic.spot_intro q7 q9 10 (Tropic.Op.inv q7 (Cell.freq c)) 35 rfl rfl
                                                    have q29 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzPlus q7 q9 _ (@Tropic.Lin.radd q7 q9 _ _ (@Tropic.spot_intro q7 q9 13 _ 35 rfl rfl) _ _
                                                      (@Tropic.spot_intro q7 q9 14 _ 35 rfl rfl) q8 _ (Tropic.spot_intro q7 q9 8 q8 35 rfl rfl) (@Tropic.Op.subRow q7 q8 _)) _ (@Tropic.Lin.radd q7 q9 _ _
                                                      (@Tropic.spot_intro q7 q9 15 _ 35 rfl rfl) _ _ q26 _ _ (@Tropic.spot_intro q7 q9 14 _ 35 rfl rfl) (@Tropic.Op.subRow q7 _ _)))
                                                    have q31 := Tropic.spot_intro q7 q9 13 (Tropic.Op.sub q7 q8 (Cell.lo c)) 35 rfl rfl
                                                    have q32 := @Iff.mp (1 ≤ Cell.lo c) (Tropic.Good q7 true true (Tropic.Op.sub q7 q8 (Cell.lo c))) (Tropic.Op.leSub q7 q8 (Cell.lo c)) (@And.left _ _ (@Cell.frequencies qi1 z p c))
                                                    have q33 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (Cell.lo c) (Cell.freq c))) (Tropic.Op.leSub q7 (Cell.lo c) (Cell.freq c)) (@And.left _ _ (@And.right _ _
                                                      (@Cell.frequencies qi1 z p c)))
                                                    have q34 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (@Tropic.spot_intro q7 q9 15 _ 35 rfl rfl) q33
                                                    have q35 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q31 q32) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 35 15))) q34
                                                    have q37 := fun (q28 : ¬Tropic.Promo q7 true q8 (Cell.freq c)) => have q30 := (Tropic.Lin.plus _ _ _ _ _ q29 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9)))
                                                      (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q26 q28) :); (Tropic.Lin.finish q7 q9 true q8 true (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.spot_intro q7 q9 8 q8 35 rfl rfl) (Tropic.Pack.plus
                                                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.Pack.spot
                                                                                                         (Nat.pow 35 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                         (Nat.pow 35 15)) (Tropic.Pack.spot (Nat.pow 35 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14))))) (Tropic.Pack.swap
                                                                                                         (Tropic.Pack.spot (Nat.pow 35 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13))) (Tropic.Pack.swap
                                                                                                         (Tropic.Pack.spot (Nat.pow 35 15))))) (Tropic.Lin.plus _ _ _ _ _ q30 _ q35) 0 (@Tropic.checked q7 q9 _ 35 rfl rfl)
                                                                                                         (Tropic.Step.pos_one q7) :)
                                                    have q38 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q37)
                                                    have q39 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                    have q40 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q3.u) q3.bar q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                    have q41 := Tropic.Step.cmp_link q7 (Scale.v q3.r) q3.bar q8 (And.left q39) (Tropic.Step.cmp_z _ _ _ _ q40)
                                                    have q42 := Tropic.Mag.ofInv _ _ _ _ q26 _ _ q27 rfl (Tropic.Step.cmp_link _ q18 _ _ q38 q41)
                                                    have q43 := Tropic.Mag.ofUnit _ _ q20 _ (Tropic.Mag.negUnit _ _ _ q42)
                                                    have q45 := Tropic.Op.ltNot q7 (Tropic.Step.zero q7) (Cell.tick c)
                                                    have q47 := fun (q44 : Tropic.Good q7 false false (Cell.tick c)) => @Iff.mp (0 < Cell.tick c) (¬Tropic.Good q7 true true (Cell.tick c)) q45 (@And.left _ _ (@Cell.tick_bounds qi1 z p c))
                                                      (Tropic.Step.of_zero q7 (Cell.tick c) true q44)
                                                    have q50 := fun (q48 : Tropic.Good q7 false false (Tropic.Op.inv q7 (Cell.freq c))) => Tropic.Step.cmp_link _ q18 _ _ q38 q41 (@Iff.mp _ _ (@Tropic.Step.inv_good q7 _ _ rfl _ _) q48)
                                                    have q51 := Tropic.Step.prod_nz q7 (Cell.tick c) (Tropic.Op.inv q7 (Cell.freq c)) q2 (Tropic.Op.divRow q7 (Cell.tick c) (Cell.freq c)) q47 q50
                                                    have q52 := Tropic.Mag.ofMul _ _ _ _ q12 _ _ q27 _ _ (Tropic.spot_intro q7 q9 11 q2 35 rfl rfl) (Tropic.Op.divRow q7 (Cell.tick c) (Cell.freq c)) q51
                                                    have q53 := @Iff.mp _ (¬Tropic.Cmp q7 q20 q4 (hnatCast q3.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q3))
                                                    have q54 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q7 q9 7 q4 35 rfl rfl) _ _ (@Tropic.spot_intro q7 q9 1 _ 35 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q53)
                                                    have q55 := Tropic.Mag.ofUnit _ _ q20 _ (Tropic.Mag.negUnit _ _ _ q54)
                                                    have q56 := Tropic.Mag.ofUnit _ _ q20 _ q52
                                                    have q57 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q25 _ q43) _ (Tropic.Mag.plus _ _ _ _ q56 _ q55)
                                                    have q60 := fun (q58 : Tropic.Good q7 false false (Tropic.Op.inv q7 q4)) => Tropic.Step.cmp_z _ _ _ _ q53 (@Iff.mp _ _ (@Tropic.Step.inv_good q7 q4 _ rfl _ _) q58)
                                                    have q61 := Tropic.Step.prod_nz _ q2 _ q5 (Tropic.Op.divRow q7 q2 q4) q51 q60
                                                    have q62 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q9 11 q2 35 rfl rfl) _ _ (@Tropic.spot_intro q7 q9 1 _ 35 rfl rfl) _ _ (Tropic.spot_intro q7 q9 3 q5 35 rfl rfl)
                                                      (Tropic.Op.divRow q7 q2 q4) q61
                                                    have q63 := Tropic.Mag.ofUnit _ _ q20 _ (@Tropic.Mag.negUnit q7 q9 _ (@Tropic.Mag.ofPow q7 q9 _ _ (@Tropic.spot_intro q7 q9 12 _ 35 rfl rfl) _ _
                                                      (@Tropic.spot_intro q7 q9 6 _ 35 rfl rfl) 4 rfl (@Tropic.Step.cmp_z q7 q20 _ q8 q21)))
                                                    have q64 := Tropic.Mag.ofUnit _ _ q20 _ q62
                                                    have q68 := fun (q17 : Tropic.Cmp q7 q18 (Cell.tick c) q5) => have q65 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 q9 q20 _ (@Tropic.Mag.strong q7 q9 q20 q20 q8 _
                                                      (Tropic.spot_intro q7 q9 8 q8 35 rfl rfl) _ _ (@Tropic.spot_intro q7 q9 12 _ 35 rfl rfl) q21 q41) 4) _ (@Tropic.Mag.plus q7 q9 q20 _ (@Tropic.Mag.weak q7 q9 q20 q18 q8 _
                                                      (Tropic.spot_intro q7 q9 8 q8 35 rfl rfl) _ _ q26 q38 q41 (@Tropic.Mag.twoMark q7 q20)) _ (@Tropic.Mag.weak q7 q9 q20 q18 _ _ q12 q5 _ (Tropic.spot_intro q7 q9 3 q5 35 rfl rfl) q17 q47
                                                      (@Tropic.Mag.twoMark q7 q20))) :); have q66 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q64 _ q63) _ q65 :); have q67 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                      (@Tropic.spot_intro q7 q9 6 _ 35 rfl rfl) _ _ (Tropic.spot_intro q7 q9 7 q4 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.bounds q3))) q23 _
                                                      (Tropic.Mag.plus _ _ _ _ q57 _ q66) (@Tropic.checked q7 q9 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q67 :)
                                                    have q69 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q9 3 q5 35 rfl rfl) q68
                                                    have q70 := Tropic.Lin.plus _ _ _ _ _ q16 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))) q69
                                                    have q75 := Tropic.spot_intro q7 q9 4 (Tropic.Op.sub q7 (Cell.tick c) (Tropic.Op.inv q7 q4)) 35 rfl rfl
                                                    have q76 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (Cell.tick c) (Tropic.Op.inv q7 q4))) (@Tropic.Op.leSub q7 _ _) (@And.right _ _ (@Cell.tick_bounds qi1 z p c))
                                                    have q77 := Tropic.Lin.ofGood _ _ _ (Cell.tick c) _ _ _ q75 q76
                                                    have q80 := fun (q1 : ¬q5 ≤ 1 / q4) => have q73 := (fun (q71 : ¬Tropic.Good q7 true false (Tropic.Op.sub q7 q5 (1 / q4))) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q5 _)
                                                      (@Tropic.Step.sign_cover q7 _ q71)) :); have q74 := (Tropic.Lin.ofGood _ _ _ (Cell.tick c) _ _ _ q10 (Classical.byContradiction q73) :); have q78 := (Tropic.Lin.plus _ _ _ _
                                                      (Tropic.Pack.spot (Nat.pow 35 2)) q74 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4))) q77 :);
                                                      (Tropic.Lin.finish q7 q9 true (Cell.tick c) true (Tropic.Pack.spot (Nat.pow 35 5)) (@Tropic.spot_intro _ _ 5 _ 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 1)) 1))) (Tropic.Pack.plus
                                                         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.Pack.spot (Nat.pow 35 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3)))))
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5)))))) (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 35 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4))))) (Tropic.Lin.plus _ _ _ _ _ q70 _ q78) 0
                                                         (@Tropic.checked q7 q9 _ 35 rfl rfl) (@Iff.mp _ _ q45 (@And.left _ _ (@Cell.tick_bounds qi1 z p c))) :)
                                                    exact Classical.byContradiction q80)
      unfold b; linear_combination k + min_le_right h (x-1/z.n)))⟩

lemma no_earlier (p) {h x : ℝˢ} (mh : z.G.Mod h) (pos : 0 ≤ₐ[z.G.v] h)
    (l : x ≤ₐ[z.G.v] h) :
    ∃ d : z.Pulse p, z.Plays d (z.G.res h) ∧ ∀ c : z.Cell p, x ≤ c.height (d c) := by
  let b := max (max h 0) x
  have e : b =ₐ[z.G.v] h := by unfold b; (set_option backward.isDefEq.respectTransparency false in
                                          let q2 := z.toSettings
                                          let q3 := max h 0
                                          let q4 := max q3 x
                                          have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                          let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                          let q8 := Tropic.Op.sub q7 q4 q3
                                          let q9 := Tropic.Step.one q7
                                          let q10 := q4 - h
                                          let q11 := Tropic.Op.sub q7 q3 h
                                          let q12 := Tropic.Step.zero q7
                                          let q13 : (Tropic.Basis q7) := { base := 21, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h_1 => max (x - h) 0) fun h => q9) (Tropic.fork q7 2 (fun h => q10)
                                                                             fun h => q8)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q11) fun h_1 => h) (Tropic.fork q7 6 (fun h => q3) fun h => q4))) (Tropic.fork q7 11 (Tropic.fork q7 9
                                            (Tropic.fork q7 8 (fun h => Tropic.Op.sub q7 q4 x) fun h => x) (Tropic.fork q7 10 (fun h_1 => x - h) fun h_1 => Tropic.Op.sub q7 (max (x - h) 0) (x - h))) (Tropic.fork q7 13 (Tropic.fork q7 12
                                            (fun h => Tropic.Op.sub q7 q3 q12) fun h => q12) (Tropic.fork q7 14 (fun h_1 => 0 - h) (Tropic.fork q7 15 (fun h_1 => Tropic.Op.sub q7 (max (0 - h) 0) (0 - h)) fun h_1 => max (0 - h) 0)))) }
                                          have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q13 4 q11 21 rfl rfl) _ _ (Tropic.spot_intro q7 q13 5 h 21 rfl rfl) _ _ (Tropic.spot_intro q7 q13 6 q3 21 rfl rfl)
                                            (Tropic.Op.subRow q7 q3 h)
                                          have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q13 3 q8 21 rfl rfl) _ _ (Tropic.spot_intro q7 q13 6 q3 21 rfl rfl) _ _ (Tropic.spot_intro q7 q13 7 q4 21 rfl rfl)
                                            (Tropic.Op.subRow q7 q4 q3)
                                          have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ (Tropic.Lin.rzNeg _ _ _ q15)
                                          have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q13 10 (x - h) 21 rfl rfl) _ _ (Tropic.spot_intro q7 q13 5 h 21 rfl rfl) _ _ (Tropic.spot_intro q7 q13 9 x 21 rfl rfl)
                                            (Tropic.Op.subRow q7 x h)
                                          have q18 := Tropic.Lin.rzPlus _ _ _ q17 _ (@Tropic.Lin.rzNeg q7 q13 _ (@Tropic.Lin.radd q7 q13 _ _ (@Tropic.spot_intro q7 q13 11 _ 21 rfl rfl) _ _ (Tropic.spot_intro q7 q13 10
                                            (x - h) 21 rfl rfl) _ _ (@Tropic.spot_intro q7 q13 0 _ 21 rfl rfl) (@Tropic.Op.subRow q7 _ _)))
                                          have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q13 _ _ (@Tropic.spot_intro q7 q13 8 _ 21 rfl rfl) x _ (@Tropic.spot_intro q7 q13 9 x 21 rfl rfl) q4 _
                                            (Tropic.spot_intro q7 q13 7 q4 21 rfl rfl) (@Tropic.Op.subRow q7 q4 x)) _ q18
                                          have q20 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q19)
                                          have q21 := Tropic.Lin.ofGood _ _ true q8 false _ _ (Tropic.spot_intro q7 q13 4 q11 21 rfl rfl) (Tropic.Op.maxX q7 h q12)
                                          have q22 := Tropic.Lin.plus _ _ _ _ _ q20 (Tropic.Pack.spot (Nat.pow 21 4)) q21
                                          let q24 := Tropic.Step.two q7
                                          have q25 := Tropic.Lin.rzPlus _ _ _ q15 _ (@Tropic.Lin.rzNeg q7 q13 _ (@Tropic.Lin.radd q7 q13 q10 _ (Tropic.spot_intro q7 q13 2 q10 21 rfl rfl) h _ (Tropic.spot_intro q7 q13 5 h 21 rfl rfl) q4 _
                                            (Tropic.spot_intro q7 q13 7 q4 21 rfl rfl) (@Tropic.Op.subRow q7 q4 h)))
                                          have q26 := Tropic.Lin.ofZero _ _ false q10 _ (Tropic.Lin.rzPlus _ _ _ q14 _ q25)
                                          have q28 := Tropic.spot_intro q7 q13 16 (max (0 - h) 0) 21 rfl rfl
                                          have q30 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q13 14 (0 - h) 21 rfl rfl) _ _ (Tropic.spot_intro q7 q13 5 h 21 rfl rfl) _ _ (Tropic.spot_intro q7 q13 13 q12 21 rfl rfl)
                                            (Tropic.Op.subRow q7 q12 h)
                                          have q31 := Tropic.Lin.rzPlus _ _ _ q30 _ (@Tropic.Lin.rzNeg q7 q13 _ (@Tropic.Lin.radd q7 q13 _ _ (@Tropic.spot_intro q7 q13 15 _ 21 rfl rfl) _ _ (Tropic.spot_intro q7 q13 14
                                            (0 - h) 21 rfl rfl) _ _ q28 (@Tropic.Op.subRow q7 _ _)))
                                          have q32 := Tropic.Step.of_zero _ _ false (@Eq.refl (Obj.El (fixed ℝ)) q12)
                                          have q33 := Tropic.Lin.ofGood _ _ _ h _ _ _ (Tropic.spot_intro q7 q13 13 q12 21 rfl rfl) q32
                                          have q34 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true h _ q31) (Tropic.Pack.spot (Nat.pow 21 13)) q33
                                          have q35 := Tropic.Lin.ofGood _ _ true h false _ _ (@Tropic.spot_intro q7 q13 15 _ 21 rfl rfl) (Tropic.Op.maxX q7 (0 - h) q12)
                                          have q38 := Tropic.Lin.ofZero _ _ true q11 _ (@Tropic.Lin.rzPlus q7 q13 _ (Tropic.Lin.rzNeg _ _ _ q14) _ (@Tropic.Lin.radd q7 q13 _ _ (@Tropic.spot_intro q7 q13 12 _ 21 rfl rfl) q12 _
                                            (Tropic.spot_intro q7 q13 13 q12 21 rfl rfl) q3 _ (Tropic.spot_intro q7 q13 6 q3 21 rfl rfl) (@Tropic.Op.subRow q7 q3 q12)))
                                          have q39 := Tropic.Step.of_zero _ _ true (@Eq.refl (Obj.El (fixed ℝ)) q12)
                                          have q40 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q7 q13 13 q12 21 rfl rfl) q39
                                          have q41 := Tropic.Lin.plus _ _ _ _ _ q38 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13))) q40
                                          have q45 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                          have q46 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.u) q2.bar q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                          have q47 := Tropic.Step.cmp_link q7 (Scale.v q2.r) q2.bar q9 (And.left q45) (Tropic.Step.cmp_z _ _ _ _ q46)
                                          have q75 := Tropic.spot_intro q7 q13 0 (max (x - h) 0) 21 rfl rfl
                                          have q76 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q7 q13 11 _ 21 rfl rfl) (Tropic.Op.maxX q7 (x - h) q12)
                                          have q88 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.G) q9 (max (x - h) 0)) (@Iff.refl _) l
                                          have q89 := Tropic.checked q7 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 21 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))))))) 21 rfl rfl
                                          have q91 := fun (q1 : ¬AlmostEq (Scale.v q2.G) q4 h) => have q44 := (fun (q43 : ¬Tropic.Cmp q7 (Scale.v q2.G) q9 q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q43) :);
                                            have q48 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q44) q47 :); have q66 := (fun (q27 : Tropic.Cmp q7 q24 q10 q11) => have q49 := (Tropic.Op.maxComp q7 h q12
                                            (Tropic.Step.cmp_link _ _ _ _ q27 q48) :); have q50 := (Tropic.Step.of_zero _ (Tropic.Op.sub q7 q3 q12) true q49 :); have q51 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _
                                            (@Tropic.spot_intro q7 q13 12 _ 21 rfl rfl) q50 :); have q55 := (fun (q53 : Tropic.Good q7 true true q11) => have q54 := (Tropic.Step.sign_zero _ q11 (Tropic.Op.maxX q7 h q12) q53 :);
                                            (Tropic.Step.cmp_link _ _ _ _ q27 q48 q54 :) :); have q57 := (fun (q37 : ¬Tropic.Promo q7 false q11 h) => have q42 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                            (Tropic.spot_intro q7 q13 5 h 21 rfl rfl) q37 :); have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 5)) q42 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 12))) q51 :);
                                            (Tropic.Lin.finish q7 q13 true q11 true (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.spot_intro q7 q13 4 q11 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.spot (Nat.pow 21 12)) (Tropic.Pack.spot (Nat.pow 21 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13))))
                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 12))))) (Tropic.Lin.plus _ _ _ _ _ q41 _ q52) 0 (@Tropic.checked q7 q13 _ 21 rfl rfl) q55 :) :);
                                            have q58 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q57) :); have q60 := (fun (q29 : ¬Tropic.Promo q7 true h (max (0 - h) 0)) => have q36 := (Tropic.Lin.plus _ _ _ _
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 16))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q28 q29) (Tropic.Pack.spot (Nat.pow 21 15)) q35 :); (Tropic.Lin.finish q7 q13 true h false
                                            (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.spot_intro q7 q13 5 h 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                            (Nat.pow 21 14)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 15))
                                            (Tropic.Pack.spot (Nat.pow 21 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 16)))))) (Tropic.Pack.spot (Nat.pow 21 13))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 21 16))) (Tropic.Pack.spot (Nat.pow 21 15)))) (Tropic.Lin.plus _ _ _ _ _ q34 _ q36) 0 (@Tropic.checked q7 q13 _ 21 rfl rfl) q58 :) :); have q61 := (Tropic.Step.promo_cmp _ _ _ _
                                            (Classical.byContradiction q60) :); have q62 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q57) :); have q63 := (Tropic.Step.cmp_link _ q24 _ _ q62
                                            (Tropic.Step.cmp_link _ _ _ _ q27 q48) :); have q64 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q13 _ _ (@Tropic.Mag.weak q7 q13 _ _ q9 _ (Tropic.spot_intro q7 q13 1 q9 21 rfl rfl) q10 _
                                            (Tropic.spot_intro q7 q13 2 q10 21 rfl rfl) (Classical.byContradiction q44) q47 (@Tropic.Mag.rootMark q7 _)) _ (@Tropic.Mag.weak q7 q13 _ q24 q10 _
                                            (Tropic.spot_intro q7 q13 2 q10 21 rfl rfl) q11 _ (Tropic.spot_intro q7 q13 4 q11 21 rfl rfl) q27 q48 (@Tropic.Mag.twoMark q7 _))) _ (@Tropic.Mag.plus q7 q13 _ _
                                            (@Tropic.Mag.weak q7 q13 _ q24 q11 _ (Tropic.spot_intro q7 q13 4 q11 21 rfl rfl) h _ (Tropic.spot_intro q7 q13 5 h 21 rfl rfl) q62 (Tropic.Step.cmp_link _ _ _ _ q27 q48)
                                            (@Tropic.Mag.twoMark q7 _)) _ (@Tropic.Mag.weak q7 q13 _ q24 h _ (Tropic.spot_intro q7 q13 5 h 21 rfl rfl) _ _ q28 q61 q63 (@Tropic.Mag.twoMark q7 _))) :);
                                            have q65 := (Tropic.Mag.forceOut _ _ _ _ _ _ q28 _ _ (Tropic.spot_intro q7 q13 1 q9 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) pos) (Tropic.Step.cmp_link _ q24 _ _ q61 q63) _ q64
                                            (@Tropic.checked q7 q13 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q65 :) :); have q67 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q13 4 q11 21 rfl rfl) q66 :);
                                            have q71 := (fun (q23 : ¬Tropic.Cmp q7 q24 q10 q8) => have q68 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q13 3 q8 21 rfl rfl) q23 :); have q69 := (Tropic.Lin.plus _ _ _ _
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))) q67 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))) q68 :); (Tropic.Lin.finish q7 q13 false q10 true (Tropic.Pack.spot (Nat.pow 21 2))
                                            (Tropic.spot_intro q7 q13 2 q10 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.spot (Nat.pow 21 5)))
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap
                                            (Tropic.Pack.spot (Nat.pow 21 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 21 7))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))))) (Tropic.Lin.plus _ _ _ _ _ q26 _ q69) 0
                                            (@Tropic.checked q7 q13 _ 21 rfl rfl) q48 :) :); have q72 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q71) q48 :); have q73 := (Tropic.Step.of_zero _ _ true
                                            (Tropic.Op.maxComp q7 q3 x q72) :); have q74 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (@Tropic.spot_intro q7 q13 8 _ 21 rfl rfl) q73 :); have q82 := (fun (q79 : Tropic.Good q7 true true q8) =>
                                            have q80 := (Tropic.Step.sign_zero _ _ (Tropic.Op.maxX q7 q3 x) q79 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q71) q48 q80 :) :); have q84 := (fun (q5 : ¬Tropic.Promo q7 true q8
                                            (max (x - h) 0)) => have q77 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q75 q5) (Tropic.Pack.spot (Nat.pow 21 11)) q76 :);
                                            have q78 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))) q74 _ q77 :); (Tropic.Lin.finish q7 q13 true q8 true (Tropic.Pack.spot (Nat.pow 21 3))
                                            (@Tropic.spot_intro q7 _ 3 q8 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                            (Nat.pow 21 4)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3))
                                            (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot
                                            (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Pack.spot (Nat.pow 21 5)))
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 11)) (Tropic.Pack.spot (Nat.pow 21 10))) (Tropic.Pack.swap
                                            (Tropic.Pack.spot (Nat.pow 21 0)))))))) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.plus (Tropic.Pack.swap
                                            (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.spot (Nat.pow 21 11))))) (Tropic.Lin.plus _ _ _ _ _ q22 _ q78) 0 (@Tropic.checked q7 q13 _ 21 rfl rfl) q82 :) :);
                                            have q85 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q84) :); have q86 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q13 1 q9 21 rfl rfl) _ _
                                            (Tropic.spot_intro q7 q13 2 q10 21 rfl rfl) (Classical.byContradiction q44) q47 (Tropic.Mag.rootMark q7 (Scale.v q2.G)) :); have q87 := (Tropic.Mag.plus _ _ _ _ q86 _ (@Tropic.Mag.plus q7 q13 _ _
                                            (@Tropic.Mag.weak q7 q13 _ q24 q10 _ (Tropic.spot_intro q7 q13 2 q10 21 rfl rfl) q8 _ (Tropic.spot_intro q7 q13 3 q8 21 rfl rfl) (Classical.byContradiction q71) q48 (@Tropic.Mag.twoMark q7 _)) _
                                            (@Tropic.Mag.weak q7 q13 _ q24 q8 _ (Tropic.spot_intro q7 q13 3 q8 21 rfl rfl) _ _ q75 q85 q72 (@Tropic.Mag.twoMark q7 _))) :); have q90 := (Tropic.Mag.forceOut _ _ _ _ _ _ q75 _ _
                                            (Tropic.spot_intro q7 q13 1 q9 21 rfl rfl) q88 (Tropic.Step.cmp_link _ q24 _ _ q85 q72) _ q87 q89 :); (Tropic.Mag.finish _ _ q90 :)
                                          exact Classical.byContradiction q91)
  have bp : 0 ≤ b := (le_max_right ..).trans (le_max_left ..)
  exact ⟨_,z.plays_of_beats (fun c => (z.beats_pulse bp p c).trans e) mh,
    fun c => (le_max_right ..).trans (z.pulse_est bp c).1⟩
variable {s : Slot} (hp : z.Has p) (hs : z.Live s)

include hs

variable {h x : ℝˢ} (mh : z.G.Mod h)
include mh

lemma pulse_low (pos : 0 < z.G.res h) (l : h*s.b ≤ₐ[z.G.v] x) :
    ∃ d : z.Pulse p, z.Plays d (z.G.res h) ∧
      ∀ c : z.Cell p, c.Lit s → c.height (d c) * c.pitch s ≤ x := by
  have r := l.mul_right_nonneg (show 0 ≤ s.b⁻¹ by (set_option backward.isDefEq.respectTransparency false in
                                                   let q2 := HB.b (Slot.I s)
                                                   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                   let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                   have q5 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q2 (HB.a (Slot.I s))) (Tropic.fork q4 1 (fun h => HB.a (Slot.I s)) fun h => q2) }) 0
                                                     (Tropic.Op.sub q4 q2 (HB.a (Slot.I s))) 7 rfl rfl
                                                   have q6 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q2 (HB.a (Slot.I s))) (Tropic.fork q4 1 (fun h => HB.a (Slot.I s)) fun h => q2) }) 1 (HB.a
                                                     (Slot.I s)) 7 rfl rfl
                                                   have q7 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q2 (HB.a (Slot.I s))) (Tropic.fork q4 1 (fun h => HB.a (Slot.I s)) fun h =>
                                                     q2) }) 2 q2 7 rfl rfl
                                                   have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (Tropic.Op.subRow q4 q2 (HB.a (Slot.I s)))
                                                   have q9 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzNeg _ _ _ q8)
                                                   have q10 := Tropic.Step.inv_good q4 (HB.a (Slot.I s)) ((Slot.a s)⁻¹) rfl true false
                                                   have q12 := Tropic.Op.ltNot q4 (Tropic.Step.zero q4) (HB.a (Slot.I s))
                                                   have q14 := fun (q11 : ¬Tropic.Good q4 true false (Slot.a s)⁻¹) => @Iff.mp (0 < HB.a (Slot.I s)) (¬Tropic.Good q4 true true (HB.a (Slot.I s))) q12 (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                                     (@Tropic.Step.inv_good q4 _ _ rfl _ _) (@Tropic.Step.sign_cover q4 _ q11))
                                                   have q15 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ q6 (Iff.mp q10 (Classical.byContradiction q14))
                                                   have q18 := fun (q16 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 q2 (HB.a (Slot.I s)))) => Iff.mp (Tropic.Op.ltNot q4 (HB.a (Slot.I s)) q2) (HB.lt (Slot.I s)) (@Iff.mpr _ _
                                                     (@Tropic.Op.leSub q4 q2 _) (@Tropic.Step.sign_cover q4 _ q16))
                                                   have q19 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ q5 (Classical.byContradiction q18)
                                                   have q20 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 1)) q15 (Tropic.Pack.spot (Nat.pow 7 0)) q19
                                                   have q22 := Tropic.Step.inv_good q4 q2 ((Slot.b s)⁻¹) rfl true false
                                                   have q25 := fun (q1 : ¬0 ≤ (Slot.b s)⁻¹) => have q23 := (fun (q21 : Tropic.Good q4 true false q2) => q1 (Iff.mpr q22 q21) :);
                                                     (Tropic.Lin.finish q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q2 (HB.a (Slot.I s))) (Tropic.fork q4 1 (fun h => HB.a (Slot.I s)) fun h => q2) }) true q2 false
                                                        (Tropic.Pack.spot (Nat.pow 7 2)) (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
                                                        (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.spot (Nat.pow 7 0))))
                                                        (Tropic.Lin.plus _ _ _ _ _ q9 _ q20) 0 (@Tropic.checked q4 _ _ 7 rfl rfl) q23 :)
                                                   exact Classical.byContradiction q25)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                              let q2 := z.toSettings
                                                                                              let q3 := Scale.v q2.G
                                                                                              have q4 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                                              have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                              let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                                              let q7 := Tropic.Step.one q6
                                                                                              have q8 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v (d z)) q2.bar q7) (@Iff.refl _) (@And.right _ _ (@gaps_d z))
                                                                                              have q9 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q2.bar q7 (And.left q4) (Tropic.Step.cmp_z _ _ _ _ q8)
                                                                                              have q11 := Tropic.Step.inv_good q6 (HB.b (Slot.I s)) ((Slot.b s)⁻¹) rfl false false
                                                                                              let q14 := HB.a (Slot.I s)
                                                                                              let q15 := (Slot.a s)⁻¹
                                                                                              have q16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                              let q17 := Tropic.Op.sub q6 (HB.b (Slot.I s)) (2 * Slot.a s)
                                                                                              let q18 : (Tropic.Basis q6) := { base := 17, env := Tropic.fork q6 9 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h =>
                                                                                                                                 (Slot.b s)⁻¹) (Tropic.fork q6 2 (fun h => HB.b (Slot.I s)) (Tropic.fork q6 3 (fun h => q14) fun h => q15)))
                                                                                                                                 (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 (slotCap z)) fun h => slotCap z)
                                                                                                                                 (Tropic.fork q6 7 (fun h => q17) (Tropic.fork q6 8 (fun h => floorWide z) fun h => Tropic.Step.cost q6
                                                                                                                                 (floorWide z))))) (Tropic.fork q6 14 (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Scale.v (d z)) fun h =>
                                                                                                Tropic.Step.cost q6 (Scale.v (d z))) (Tropic.fork q6 12 (fun h => q2.bar) (Tropic.fork q6 13 (fun h => Scale.v q2.h) fun h =>
                                                                                                Tropic.Step.cost q6 (Scale.v q2.h)))) (Tropic.fork q6 16 (Tropic.fork q6 15 (fun h => q3) fun h => Tropic.Step.cost q6 q3) (Tropic.fork q6 17
                                                                                                (fun h => Tropic.Op.sub q6 (HB.b (Slot.I s)) q14) (Tropic.fork q6 18 (fun h => 2 * Slot.a s) fun h => Tropic.Op.sub q6 q15 (slotCap z))))) }
                                                                                              have q19 := Tropic.spot_intro q6 q18 2 (HB.b (Slot.I s)) 17 rfl rfl
                                                                                              have q20 := Tropic.spot_intro q6 q18 1 ((Slot.b s)⁻¹) 17 rfl rfl
                                                                                              let q22 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q3 (slotCap z)) (floorWide z))
                                                                                                (Scale.v (d z))) (Scale.v q2.r)) (Scale.v q2.h)
                                                                                              have q29 := fun (q25 : Tropic.Good q6 false false q14) => have q26 := (Iff.mpr (Tropic.Step.inv_good q6 q14 q15 rfl false false) q25 :);
                                                                                                have q27 := (Iff.mp (Tropic.Step.inv_good q6 q14 q15 rfl true true) (Tropic.Step.of_zero q6 q15 true q26) :);
                                                                                                (@Iff.mp (0 < q14) (¬Tropic.Good q6 true true q14) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q14) (HB.a_pos (Slot.I s)) q27 :)
                                                                                              have q30 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q6 q18 3 q14 17 rfl rfl) _ _ (Tropic.spot_intro q6 q18 4 q15 17 rfl rfl) rfl q29
                                                                                              have q31 := Tropic.spot_intro q6 q18 5 (Tropic.Step.cost q6 (slotCap z)) 17 rfl rfl
                                                                                              have q32 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q6 q22 _ _ (@Tropic.Mag.leftMark q6 q22 _ _ (@Tropic.Mag.rootMark q6 q22)))
                                                                                              have q33 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q32)
                                                                                              have q34 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q22 _ q30) _ (Tropic.Mag.marked _ _ _ _ _ q31 q33)
                                                                                              have q35 := Tropic.spot_intro q6 q18 6 (slotCap z) 17 rfl rfl
                                                                                              have q36 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) (slotCap z) q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap z)))
                                                                                              let q37 := Tropic.Step.two q6
                                                                                              have q38 := Tropic.Mag.weak _ _ _ q37 _ _ q35 _ _ q31 (Tropic.Step.cost_lb q6 (slotCap z)) (Tropic.Step.cmp_z _ _ _ _ q36)
                                                                                                (Tropic.Mag.twoMark q6 q22)
                                                                                              have q40 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q6 q18 _ (@Tropic.Lin.radd q6 q18 _ _ (@Tropic.spot_intro q6 q18 17 _ 17 rfl rfl) q14 _
                                                                                                (Tropic.spot_intro q6 q18 3 q14 17 rfl rfl) _ _ q19 (@Tropic.Op.subRow q6 _ q14))) 2
                                                                                              have q41 := Tropic.spot_intro q6 q18 18 (2 * Slot.a s) 17 rfl rfl
                                                                                              have q42 := Tropic.Op.scaleMul q6 2 q14 (2 * Slot.a s) 1 2 rfl (Tropic.Op.castRow q6 2)
                                                                                              have q43 := Tropic.Lin.rscale _ _ _ _ q41 _ _ (Tropic.spot_intro q6 q18 3 q14 17 rfl rfl) _ _ q42
                                                                                              have q44 := Tropic.Op.subRow q6 (HB.b (Slot.I s)) (2 * Slot.a s)
                                                                                              have q45 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q18 7 q17 17 rfl rfl) _ _ q41 _ _ q19 q44
                                                                                              have q46 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q43) _ q45
                                                                                              have q47 := Tropic.Lin.ofZero _ _ true q17 _ (Tropic.Lin.rzPlus _ _ _ q40 _ q46)
                                                                                              have q50 := fun (q48 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 (HB.b (Slot.I s)) q14)) => Iff.mp (Tropic.Op.ltNot q6 q14 (HB.b (Slot.I s)))
                                                                                                (HB.lt (Slot.I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub q6 _ q14) (@Tropic.Step.sign_cover q6 _ q48))
                                                                                              have q51 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (@Tropic.spot_intro q6 q18 17 _ 17 rfl rfl) (Classical.byContradiction q50)
                                                                                              have q52 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 17)) q51 2
                                                                                              have q59 := Tropic.spot_intro q6 q18 19 (Tropic.Op.sub q6 q15 (slotCap z)) 17 rfl rfl
                                                                                              have q60 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q15 (slotCap z))) (Tropic.Op.leSub q6 q15 (slotCap z)) (And.left
                                                                                                (@And.right _ _ hs))
                                                                                              have q65 := fun (q63 : Tropic.Good q6 true true q15) => @Iff.mp (0 < q14) (¬Tropic.Good q6 true true q14) (Tropic.Op.ltNot q6
                                                                                                (Tropic.Step.zero q6) q14) (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (Tropic.Step.inv_good q6 q14 q15 rfl true true) q63)
                                                                                              have q67 := fun (q58 : ¬Tropic.Cmp q6 q37 q15 (slotCap z)) => have q61 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                (Nat.pow 17 6))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q35 q58) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 19)))
                                                                                                (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q59 q60) :); have q62 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q18 _ q15 _
                                                                                                (@Tropic.Lin.radd q6 q18 _ _ (@Tropic.spot_intro q6 q18 19 _ 17 rfl rfl) _ _ q35 q15 _ (Tropic.spot_intro q6 q18 4 q15 17 rfl rfl)
                                                                                                (@Tropic.Op.subRow q6 q15 _))) _ q61 :); (Tropic.Lin.finish q6 q18 true q15 true (Tropic.Pack.spot (Nat.pow 17 4))
                                                                                                                                            (Tropic.spot_intro q6 q18 4 q15 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                            (Tropic.Pack.spot (Nat.pow 17 19)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap
                                                                                                                                            (Tropic.Pack.spot (Nat.pow 17 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                            (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 19))))) q62 0
                                                                                                                                            (@Tropic.checked q6 q18 _ 17 rfl rfl) q65 :)
                                                                                              have q70 := fun (q68 : Tropic.Good q6 false false q15) => @Iff.mp (0 < q14) (¬Tropic.Good q6 true true q14) (Tropic.Op.ltNot q6
                                                                                                (Tropic.Step.zero q6) q14) (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (Tropic.Step.inv_good q6 q14 q15 rfl true true)
                                                                                                (@Tropic.Step.of_zero q6 q15 _ q68))
                                                                                              have q71 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 4 q15 17 rfl rfl) _ _ q35 (Classical.byContradiction q67) q70
                                                                                                (Tropic.Mag.twoMark q6 q22)
                                                                                              have q75 := Tropic.spot_intro q6 q18 8 (floorWide z) 17 rfl rfl
                                                                                              have q76 := @Iff.mp _ (¬Tropic.Cmp q6 (slotCap z) (floorWide z) q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap z)))
                                                                                              have q77 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q18 0 q7 17 rfl rfl)
                                                                                              have q78 := Tropic.spot_intro q6 q18 9 (Tropic.Step.cost q6 (floorWide z)) 17 rfl rfl
                                                                                              have q79 := Tropic.Mag.marked _ _ _ _ _ q78 (@Tropic.Mag.rightMark q6 q22 _ _ q32)
                                                                                              have q80 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) (floorWide z) q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide z)))
                                                                                              have q81 := Tropic.Mag.weak _ _ _ q37 _ _ q75 _ _ q78 (Tropic.Step.cost_lb q6 (floorWide z)) (Tropic.Step.cmp_z _ _ _ _ q80)
                                                                                                (Tropic.Mag.twoMark q6 q22)
                                                                                              have q82 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q22 _ q77) _ (Tropic.Mag.plus _ _ _ _ q79 _ q81)
                                                                                              have q83 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 0 q7 17 rfl rfl) _ _ q75 q76 q9 _ q82 (@Tropic.checked q6 q18 _ 17 rfl rfl)
                                                                                              have q84 := Tropic.spot_intro q6 q18 10 (Scale.v (d z)) 17 rfl rfl
                                                                                              have q85 := @Iff.mp _ (¬Tropic.Cmp q6 (floorWide z) (Scale.v (d z)) q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide z)))
                                                                                              have q86 := Tropic.spot_intro q6 q18 11 (Tropic.Step.cost q6 (Scale.v (d z))) 17 rfl rfl
                                                                                              have q87 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q6 q22 _ _ (@Tropic.Mag.leftMark q6 q22 _ _ (@Tropic.Mag.rootMark q6 q22)))
                                                                                              have q88 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) (Scale.v (d z)) q7) (@Iff.refl _) (@And.left _ _ (@gaps_d z))
                                                                                              have q89 := Tropic.Mag.weak _ _ _ q37 _ _ q84 _ _ q86 (Tropic.Step.cost_lb q6 (Scale.v (d z))) (Tropic.Step.cmp_z _ _ _ _ q88)
                                                                                                (Tropic.Mag.twoMark q6 q22)
                                                                                              have q90 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q86 q87) _ q89
                                                                                              have q91 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q22 _ q77) _ q90
                                                                                              have q92 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 0 q7 17 rfl rfl) _ _ q84 q85 q9 _ q91 (@Tropic.checked q6 q18 _ 17 rfl rfl)
                                                                                              have q94 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 12 q2.bar 17 rfl rfl) _ _ (Tropic.spot_intro q6 q18 0 q7 17 rfl rfl)
                                                                                                (And.left q4) (Tropic.Step.cmp_z _ _ _ _ q8) (@Tropic.Mag.rightMark q6 q22 _ _ (@Tropic.Mag.leftMark q6 q22 _ _ (@Tropic.Mag.rootMark q6 q22)))
                                                                                              have q95 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 0 q7 17 rfl rfl) _ _
                                                                                                (Tropic.spot_intro q6 q18 12 q2.bar 17 rfl rfl) q8 q9 _ q94 (@Tropic.checked q6 q18 _ 17 rfl rfl)
                                                                                              have q96 := Tropic.spot_intro q6 q18 13 (Scale.v q2.h) 17 rfl rfl
                                                                                              have q97 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q18 14 _ 17 rfl rfl) (@Tropic.Mag.rightMark q6 q22 _ _
                                                                                                (@Tropic.Mag.rootMark q6 q22))
                                                                                              have q98 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.r) (Scale.v q2.h) q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q4))
                                                                                              have q99 := Tropic.Mag.weak _ _ _ q37 _ _ q96 _ _ (@Tropic.spot_intro q6 q18 14 _ 17 rfl rfl) (Tropic.Step.cost_lb q6 (Scale.v q2.h))
                                                                                                (Tropic.Step.cmp_z _ _ _ _ q98) (Tropic.Mag.twoMark q6 q22)
                                                                                              have q100 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q22 _ q77) _ (Tropic.Mag.plus _ _ _ _ q97 _ q99)
                                                                                              have q101 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 0 q7 17 rfl rfl) _ _ q96 (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                                                                                (@And.right _ _ q4))) q9 _ q100 (@Tropic.checked q6 q18 _ 17 rfl rfl)
                                                                                              have q103 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q32)
                                                                                              have q104 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q18 16 _ 17 rfl rfl) q103
                                                                                              have q105 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.h) q3 q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q4))
                                                                                              have q106 := Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q6 q18 15 q3 17 rfl rfl) _ _ (@Tropic.spot_intro q6 q18 16 _ 17 rfl rfl)
                                                                                                (Tropic.Step.cost_lb q6 q3) (Tropic.Step.cmp_z _ _ _ _ q105) (Tropic.Mag.twoMark q6 q22)
                                                                                              have q107 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q22 _ q77) _ (Tropic.Mag.plus _ _ _ _ q104 _ q106)
                                                                                              have q108 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 0 q7 17 rfl rfl) _ _ (Tropic.spot_intro q6 q18 15 q3 17 rfl rfl)
                                                                                                (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@And.right _ _ q4))) q9 _ q107 (@Tropic.checked q6 q18 _ 17 rfl rfl)
                                                                                              have q126 := Tropic.checked q6 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot (Nat.pow 17 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3))
                                                                                                (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2))
                                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.swap
                                                                                                (Tropic.Pack.spot (Nat.pow 17 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                (Nat.pow 17 4)))))))) 17 rfl rfl
                                                                                              have q131 := fun (q1 : ¬Grow q3 (Slot.b s)⁻¹ 1) => have q13 := (fun (q10 : Tropic.Good q6 false false (HB.b (Slot.I s))) =>
                                                                                                Tropic.Step.cmp_z q6 q3 ((Slot.b s)⁻¹) q7 q1 (Iff.mpr q11 q10) :); have q21 := (Tropic.Mag.ofInv _ _ _ _ q19 _ _ q20 (@Eq.refl (Obj.El
                                                                                                (fixed ℝ)) ((Slot.b s)⁻¹)) q13 :); have q23 := (Tropic.Mag.ofUnit _ _ q22 _ (Tropic.Mag.negUnit _ _ _ q21) :);
                                                                                                have q24 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _
                                                                                                (@Tropic.spot_intro q6 _ 0 q7 17 rfl rfl))) _ q23 :); have q110 := (fun (q56 : Tropic.Promo q6 true q14 (HB.b (Slot.I s))) =>
                                                                                                have q57 := (Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q6 q18 3 q14 17 rfl rfl) _ _ q19 (Tropic.Step.promo_cmp _ _ _ _ q56) q29
                                                                                                (Tropic.Mag.twoMark q6 q22) :); have q72 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q18 q22 _
                                                                                                (Tropic.Mag.marked _ _ _ _ _ q31 q33) _ q38) _ (Tropic.Mag.plus _ _ _ _ q57 _ q71) :); have q73 := (Tropic.Mag.plus _ _ _ _
                                                                                                (@Tropic.Mag.plus q6 q18 q22 _ (@Tropic.Mag.ofUnit q6 q18 q22 _ (@Tropic.Mag.ofOne q6 q18 _ (Tropic.spot_intro q6 q18 0 q7 17 rfl rfl))) _
                                                                                                (@Tropic.Mag.plus q6 q18 q22 _ q23 _ (Tropic.Mag.ofUnit _ _ q22 _ q30))) _ q72 :); have q74 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                (Tropic.spot_intro q6 q18 0 q7 17 rfl rfl) _ _ q20 q1 q9 _ q73 (@Tropic.checked q6 q18 _ 17 rfl rfl) :); have q93 := (Tropic.Mag.joinOut _ _ _ _
                                                                                                (Tropic.Mag.joinOut _ _ _ _ q74 q83) q92 :); have q102 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q93 q95) q101 :);
                                                                                                (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q102 q108) :) :); have q115 := (fun (q55 : ¬Tropic.Cmp q6 q37 q14 q17) =>
                                                                                                have q111 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q6 q18 7 q17 17 rfl rfl) q55 :); have q112 := (Tropic.Lin.plus _ _ _ _
                                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q19 q110) (Tropic.Pack.spot (Nat.pow 17 7)) q111 :);
                                                                                                have q113 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q18 _ q14 _ (@Tropic.Lin.rzPlus q6 q18 _ q43 _
                                                                                                (@Tropic.Lin.rzNeg q6 q18 _ q45))) _ q112 :); (Tropic.Lin.finish q6 q18 true q14 true (Tropic.Pack.spot (Nat.pow 17 3))
                                                                                                (Tropic.spot_intro q6 q18 3 q14 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                (Nat.pow 17 18)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 3)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))))
                                                                                                (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.spot (Nat.pow 17 7)))) q113 1
                                                                                                (@Tropic.checked q6 q18 _ 17 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q14) (HB.a_pos (Slot.I s))) :) :);
                                                                                                have q118 := (fun (q54 : Tropic.Good q6 true false q17) => have q116 := (Tropic.Step.sign_zero _ _ q54 (@Iff.mp _ _ (@Tropic.Op.leSub q6 _ _)
                                                                                                (@b_le s)) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q115) q29 q116 :) :); have q120 := (fun (q39 : ¬Tropic.Promo q6 true q17
                                                                                                (HB.b (Slot.I s))) => have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))
                                                                                                (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q19 q39) _ q52 :); (Tropic.Lin.finish q6 q18 true q17 false (Tropic.Pack.spot (Nat.pow 17 7))
                                                                                                (Tropic.spot_intro q6 q18 7 q17 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 17)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                (Nat.pow 17 2))))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 18)) 1)
                                                                                                (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 3)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 17)) 2))) (Tropic.Lin.plus _ _ _ _ _ q47 _ q53) 0
                                                                                                (@Tropic.checked q6 q18 _ 17 rfl rfl) q118 :) :); have q121 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q120) :);
                                                                                                have q122 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q115) q29 :); have q123 := (Tropic.Mag.weak _ _ _ q37 _ _
                                                                                                (Tropic.spot_intro q6 q18 7 q17 17 rfl rfl) _ _ q19 q121 q122 (Tropic.Mag.twoMark q6 q22) :); have q124 := (Tropic.Mag.plus _ _ _ _
                                                                                                (Tropic.Mag.plus _ _ _ _ q38 _ q123) _ (@Tropic.Mag.plus q6 q18 q22 _ (@Tropic.Mag.weak q6 q18 q22 q37 q14 _
                                                                                                (Tropic.spot_intro q6 q18 3 q14 17 rfl rfl) q17 _ (Tropic.spot_intro q6 q18 7 q17 17 rfl rfl) (Classical.byContradiction q115) q29
                                                                                                (Tropic.Mag.twoMark q6 q22)) _ q71) :); have q125 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q24 _ q34) _ q124 :);
                                                                                                have q127 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 0 q7 17 rfl rfl) _ _ q20 q1 q9 _ q125 q126 :);
                                                                                                have q128 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q127 q83) q92 :); have q129 := (Tropic.Mag.joinOut _ _ _ _
                                                                                                (Tropic.Mag.joinOut _ _ _ _ q128 q95) q101 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q129 q108) :)
                                                                                              exact Classical.byContradiction q131))
  rw [mul_inv_cancel_right₀ s.b_pos.ne',← div_eq_mul_inv] at r
  obtain ⟨d,u,q⟩ := z.no_later p mh pos r
  exact ⟨d,u,fun c k =>
    (mul_le_mul_of_nonneg_left (k.pitch hs).2.le (by (set_option backward.isDefEq.respectTransparency false in
                                                      rename_i qqi1
                                                      have qq2 := fun (qq1 : ¬0 ≤ Cell.height c (ieval d c)) => qq1 (@Cell.height_nonneg qqi1 z p c (ieval d c))
                                                      exact Classical.byContradiction qq2))).trans
      ((le_div_iff₀ s.b_pos).mp (q c))⟩

lemma pulse_high (pos : 0 ≤ₐ[z.G.v] h) (l : x ≤ₐ[z.G.v] h*s.a) :
    ∃ d : z.Pulse p, z.Plays d (z.G.res h) ∧
      ∀ c : z.Cell p, c.Lit s → x ≤ c.height (d c) * c.pitch s := by
  have r := l.mul_right_nonneg (show 0 ≤ s.a⁻¹ by (set_option backward.isDefEq.respectTransparency false in
                                                   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                   let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                   have q5 := Tropic.Op.ltNot q4 (Tropic.Step.zero q4) (HB.a (Slot.I s))
                                                   have q7 := fun (q2 : ¬Tropic.Good q4 true false (Slot.a s)⁻¹) => @Iff.mp (0 < HB.a (Slot.I s)) (¬Tropic.Good q4 true true (HB.a (Slot.I s))) q5 (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                                     (@Tropic.Step.inv_good q4 _ _ rfl _ _) (@Tropic.Step.sign_cover q4 _ q2))
                                                   have q8 := fun (q1 : ¬0 ≤ (Slot.a s)⁻¹) => q1 (Classical.byContradiction q7)
                                                   exact Classical.byContradiction q8)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                             let q2 := z.toSettings
                                                                                             let q3 := (Slot.a s)⁻¹
                                                                                             have q4 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                                             have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                             let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                                             let q7 := Tropic.Step.one q6
                                                                                             have q8 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v (d z)) q2.bar q7) (@Iff.refl _) (@And.right _ _ (@gaps_d z))
                                                                                             have q9 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q2.bar q7 (And.left q4) (Tropic.Step.cmp_z _ _ _ _ q8)
                                                                                             have q10 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6
                                                                                               (Scale.v q2.G) (slotCap z)) (floorWide z)) (Scale.v (d z))) (Scale.v q2.r)) (Scale.v q2.h))
                                                                                             have q11 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q10)
                                                                                             have q12 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q11)
                                                                                             have q13 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1
                                                                                                                                   (fun h => q3) fun h => Tropic.Step.cost q6 (slotCap z))) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h =>
                                                                                                                                   slotCap z) fun h => floorWide z) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h =>
                                                                                                                                   Scale.v (d z)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (Scale.v (d z)))
                                                                                               (Tropic.fork q6 8 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q2.h))
                                                                                               fun h => Scale.v q2.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q2.G)) fun h => Tropic.Op.sub q6 q3 (slotCap z)))) }) 2
                                                                                               (Tropic.Step.cost q6 (slotCap z)) 9 rfl rfl
                                                                                             have q14 := Tropic.Mag.marked _ _ _ _ _ q13 (Tropic.Mag.rightMark _ _ _ _ q12)
                                                                                             have q15 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 q7 9 rfl rfl))) _ q14
                                                                                             have q16 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) (slotCap z) q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap z)))
                                                                                             let q17 := Tropic.Step.two q6
                                                                                             have q18 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1
                                                                                                                                   (fun h => q3) fun h => Tropic.Step.cost q6 (slotCap z))) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h =>
                                                                                                                                   slotCap z) fun h => floorWide z) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h =>
                                                                                                                                   Scale.v (d z)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (Scale.v (d z)))
                                                                                               (Tropic.fork q6 8 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q2.h))
                                                                                               fun h => Scale.v q2.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q2.G)) fun h => Tropic.Op.sub q6 q3 (slotCap z)))) }) 3
                                                                                               (slotCap z) 9 rfl rfl
                                                                                             have q19 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6
                                                                                               (Scale.v q2.G) (slotCap z)) (floorWide z)) (Scale.v (d z))) (Scale.v q2.r)) (Scale.v q2.h))
                                                                                             have q20 := Tropic.Mag.weak _ _ _ q17 _ _ q18 _ _ q13 (Tropic.Step.cost_lb q6 (slotCap z)) (Tropic.Step.cmp_z _ _ _ _ q16) q19
                                                                                             have q22 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1
                                                                                                                                   (fun h => q3) fun h => Tropic.Step.cost q6 (slotCap z))) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h =>
                                                                                                                                   slotCap z) fun h => floorWide z) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h =>
                                                                                                                                   Scale.v (d z)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (Scale.v (d z)))
                                                                                               (Tropic.fork q6 8 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q2.h))
                                                                                               fun h => Scale.v q2.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q2.G)) fun h => Tropic.Op.sub q6 q3 (slotCap z)))) }) 13
                                                                                               (Tropic.Op.sub q6 q3 (slotCap z)) 9 rfl rfl
                                                                                             have q23 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q3 (slotCap z))) (Tropic.Op.leSub q6 q3 (slotCap z)) (And.left
                                                                                               (@And.right _ _ hs))
                                                                                             have q27 := Tropic.Op.ltNot q6 (Tropic.Step.zero q6) (HB.a (Slot.I s))
                                                                                             have q29 := fun (q26 : Tropic.Good q6 true true q3) => @Iff.mp (0 < HB.a (Slot.I s)) (¬Tropic.Good q6 true true (HB.a (Slot.I s))) q27 (HB.a_pos
                                                                                               (Slot.I s)) (@Iff.mp _ _ (@Tropic.Step.inv_good q6 _ q3 rfl _ _) q26)
                                                                                             have q31 := fun (q21 : ¬Tropic.Promo q6 true q3 (slotCap z)) => have q24 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                               (Nat.pow 9 3))) (@Tropic.Lin.ofNotPromo q6 _ q3 _ _ _ q18 q21) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 13)))
                                                                                               (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q22 q23) :); have q25 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 _ _ q3 _ (@Tropic.Lin.radd q6 _ _ _
                                                                                               (@Tropic.spot_intro q6 _ 13 _ 9 rfl rfl) _ _ q18 q3 _ (@Tropic.spot_intro q6 _ 1 q3 9 rfl rfl) (@Tropic.Op.subRow q6 q3 _))) _ q24 :);
                                                                                               (Tropic.Lin.finish q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3)
                                                                                                                          fun h => Tropic.Step.cost q6 (slotCap z))) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => slotCap z) fun h =>
                                                                                                                          floorWide z) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (d z))))
                                                                                                                          (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (Scale.v (d z))) (Tropic.fork q6 8 (fun h => q2.bar)
                                                                                                  fun h => Scale.v q2.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q2.h)) fun h => Scale.v q2.G)
                                                                                                  (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q2.G)) fun h => Tropic.Op.sub q6 q3 (slotCap z)))) }) true q3 true (Tropic.Pack.spot
                                                                                                  (Nat.pow 9 1)) (@Tropic.spot_intro q6 _ 1 q3 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                  (Nat.pow 9 13)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                  (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 13))))) q25 0 (@Tropic.checked q6 _ _ 9 rfl rfl) q29 :)
                                                                                             have q32 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q31)
                                                                                             have q35 := fun (q33 : Tropic.Good q6 false false q3) => @Iff.mp (0 < HB.a (Slot.I s)) (¬Tropic.Good q6 true true (HB.a (Slot.I s))) q27 (HB.a_pos
                                                                                               (Slot.I s)) (@Iff.mp _ _ (@Tropic.Step.inv_good q6 _ q3 rfl _ _) (@Tropic.Step.of_zero q6 q3 _ q33))
                                                                                             have q36 := Tropic.Mag.weak _ _ _ q17 _ _ (@Tropic.spot_intro q6 _ 1 q3 9 rfl rfl) _ _ q18 q32 q35 q19
                                                                                             have q37 := Tropic.Mag.plus _ _ _ _ q15 _ (Tropic.Mag.plus _ _ _ _ q20 _ q36)
                                                                                             have q38 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1
                                                                                                                                   (fun h => q3) fun h => Tropic.Step.cost q6 (slotCap z))) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h =>
                                                                                                                                   slotCap z) fun h => floorWide z) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h =>
                                                                                                                                   Scale.v (d z)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (Scale.v (d z)))
                                                                                               (Tropic.fork q6 8 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q2.h))
                                                                                               fun h => Scale.v q2.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q2.G)) fun h => Tropic.Op.sub q6 q3
                                                                                               (slotCap z)))) }) 0 q7 9 rfl rfl
                                                                                             have q39 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1
                                                                                                                                   (fun h => q3) fun h => Tropic.Step.cost q6 (slotCap z))) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h =>
                                                                                                                                   slotCap z) fun h => floorWide z) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h =>
                                                                                                                                   Scale.v (d z)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (Scale.v (d z)))
                                                                                               (Tropic.fork q6 8 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q2.h))
                                                                                               fun h => Scale.v q2.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q2.G)) fun h => Tropic.Op.sub q6 q3
                                                                                               (slotCap z)))) }) 1 q3 9 rfl rfl
                                                                                             have q40 := Tropic.checked q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h =>
                                                                                                                                q3) fun h => Tropic.Step.cost q6 (slotCap z))) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => slotCap z) fun h =>
                                                                                                                                floorWide z) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (d z))))
                                                                                                                                (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (Scale.v (d z))) (Tropic.fork q6 8 (fun h =>
                                                                                               q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q2.h)) fun h => Scale.v q2.G)
                                                                                               (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q2.G)) fun h => Tropic.Op.sub q6 q3 (slotCap z)))) }) (Tropic.Pack.plus
                                                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                               (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                               (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap
                                                                                               (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                                                                                             have q42 := @Iff.mp _ (¬Tropic.Cmp q6 (slotCap z) (floorWide z) q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap z)))
                                                                                             have q43 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) (floorWide z) q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide z)))
                                                                                             have q44 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1
                                                                                                                                   (fun h => q3) fun h => Tropic.Step.cost q6 (slotCap z))) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h =>
                                                                                                                                   slotCap z) fun h => floorWide z) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h =>
                                                                                                                                   Scale.v (d z)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (Scale.v (d z)))
                                                                                               (Tropic.fork q6 8 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q2.h))
                                                                                               fun h => Scale.v q2.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q2.G)) fun h => Tropic.Op.sub q6 q3 (slotCap z)))) }) 4
                                                                                               (floorWide z) 9 rfl rfl
                                                                                             have q45 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1
                                                                                                                                   (fun h => q3) fun h => Tropic.Step.cost q6 (slotCap z))) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h =>
                                                                                                                                   slotCap z) fun h => floorWide z) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h =>
                                                                                                                                   Scale.v (d z)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (Scale.v (d z)))
                                                                                               (Tropic.fork q6 8 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q2.h))
                                                                                               fun h => Scale.v q2.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q2.G)) fun h => Tropic.Op.sub q6 q3 (slotCap z)))) }) 5
                                                                                               (Tropic.Step.cost q6 (floorWide z)) 9 rfl rfl
                                                                                             have q46 := Tropic.Mag.weak _ _ _ q17 _ _ q44 _ _ q45 (Tropic.Step.cost_lb q6 (floorWide z)) (Tropic.Step.cmp_z _ _ _ _ q43) q19
                                                                                             have q47 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ _ _ (@Tropic.spot_intro q6 _ 5 _ 9 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ _
                                                                                               (Tropic.Mag.leftMark _ _ _ _ q11))) _ q46
                                                                                             have q48 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q38)) _ q47
                                                                                             have q49 := Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ (@Tropic.spot_intro q6 _ 4 _ 9 rfl rfl) q42 q9 _ q48 (@Tropic.checked q6 _ _ 9 rfl rfl)
                                                                                             have q50 := @Iff.mp _ (¬Tropic.Cmp q6 (floorWide z) (Scale.v (d z)) q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide z)))
                                                                                             have q51 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) (Scale.v (d z)) q7) (@Iff.refl _) (@And.left _ _ (@gaps_d z))
                                                                                             have q52 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1
                                                                                                                                   (fun h => q3) fun h => Tropic.Step.cost q6 (slotCap z))) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h =>
                                                                                                                                   slotCap z) fun h => floorWide z) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h =>
                                                                                                                                   Scale.v (d z)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (Scale.v (d z)))
                                                                                               (Tropic.fork q6 8 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q2.h))
                                                                                               fun h => Scale.v q2.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q2.G)) fun h => Tropic.Op.sub q6 q3 (slotCap z)))) }) 6 (Scale.v
                                                                                               (d z)) 9 rfl rfl
                                                                                             have q53 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1
                                                                                                                                   (fun h => q3) fun h => Tropic.Step.cost q6 (slotCap z))) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h =>
                                                                                                                                   slotCap z) fun h => floorWide z) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h =>
                                                                                                                                   Scale.v (d z)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (Scale.v (d z)))
                                                                                               (Tropic.fork q6 8 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q2.h))
                                                                                               fun h => Scale.v q2.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q2.G)) fun h => Tropic.Op.sub q6 q3 (slotCap z)))) }) 7
                                                                                               (Tropic.Step.cost q6 (Scale.v (d z))) 9 rfl rfl
                                                                                             have q54 := Tropic.Mag.weak _ _ _ q17 _ _ q52 _ _ q53 (Tropic.Step.cost_lb q6 (Scale.v (d z))) (Tropic.Step.cmp_z _ _ _ _ q51) q19
                                                                                             have q55 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ _ _ (@Tropic.spot_intro q6 _ 7 _ 9 rfl rfl)
                                                                                               (@Tropic.Mag.rightMark q6 _ _ _ q11)) _ q54
                                                                                             have q56 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q38)) _ q55
                                                                                             have q57 := Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ (@Tropic.spot_intro q6 _ 6 _ 9 rfl rfl) q50 q9 _ q56 (@Tropic.checked q6 _ _ 9 rfl rfl)
                                                                                             have q60 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.r) (Scale.v q2.h) q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q4))
                                                                                             have q61 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1
                                                                                                                                   (fun h => q3) fun h => Tropic.Step.cost q6 (slotCap z))) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h =>
                                                                                                                                   slotCap z) fun h => floorWide z) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h =>
                                                                                                                                   Scale.v (d z)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (Scale.v (d z)))
                                                                                               (Tropic.fork q6 8 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q2.h))
                                                                                               fun h => Scale.v q2.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q2.G)) fun h => Tropic.Op.sub q6 q3 (slotCap z)))) }) 9
                                                                                               (Scale.v q2.h) 9 rfl rfl
                                                                                             have q62 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1
                                                                                                                                   (fun h => q3) fun h => Tropic.Step.cost q6 (slotCap z))) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h =>
                                                                                                                                   slotCap z) fun h => floorWide z) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h =>
                                                                                                                                   Scale.v (d z)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (Scale.v (d z)))
                                                                                               (Tropic.fork q6 8 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q2.h))
                                                                                               fun h => Scale.v q2.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q2.G)) fun h => Tropic.Op.sub q6 q3 (slotCap z)))) }) 10
                                                                                               (Tropic.Step.cost q6 (Scale.v q2.h)) 9 rfl rfl
                                                                                             have q63 := Tropic.Mag.weak _ _ _ q17 _ _ q61 _ _ q62 (Tropic.Step.cost_lb q6 (Scale.v q2.h)) (Tropic.Step.cmp_z _ _ _ _ q60) q19
                                                                                             have q64 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ _ _ (@Tropic.spot_intro q6 _ 10 _ 9 rfl rfl)
                                                                                               (@Tropic.Mag.rightMark q6 _ _ _ q10)) _ q63
                                                                                             have q65 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q38)) _ q64
                                                                                             have q66 := Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ (@Tropic.spot_intro q6 _ 9 _ 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                                                                               (@And.right _ _ q4))) q9 _ q65 (@Tropic.checked q6 _ _ 9 rfl rfl)
                                                                                             have q67 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.h) (Scale.v q2.G) q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q4))
                                                                                             have q68 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1
                                                                                                                                   (fun h => q3) fun h => Tropic.Step.cost q6 (slotCap z))) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h =>
                                                                                                                                   slotCap z) fun h => floorWide z) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h =>
                                                                                                                                   Scale.v (d z)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (Scale.v (d z)))
                                                                                               (Tropic.fork q6 8 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q2.h))
                                                                                               fun h => Scale.v q2.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q2.G)) fun h => Tropic.Op.sub q6 q3 (slotCap z)))) }) 11
                                                                                               (Scale.v q2.G) 9 rfl rfl
                                                                                             have q69 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1
                                                                                                                                   (fun h => q3) fun h => Tropic.Step.cost q6 (slotCap z))) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h =>
                                                                                                                                   slotCap z) fun h => floorWide z) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h =>
                                                                                                                                   Scale.v (d z)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (Scale.v (d z)))
                                                                                               (Tropic.fork q6 8 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q2.h))
                                                                                               fun h => Scale.v q2.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q2.G)) fun h => Tropic.Op.sub q6 q3 (slotCap z)))) }) 12
                                                                                               (Tropic.Step.cost q6 (Scale.v q2.G)) 9 rfl rfl
                                                                                             have q70 := Tropic.Mag.weak _ _ _ q17 _ _ q68 _ _ q69 (Tropic.Step.cost_lb q6 (Scale.v q2.G)) (Tropic.Step.cmp_z _ _ _ _ q67) q19
                                                                                             have q71 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ _ _ (@Tropic.spot_intro q6 _ 12 _ 9 rfl rfl)
                                                                                               (@Tropic.Mag.leftMark q6 _ _ _ q12)) _ q70
                                                                                             have q72 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q38)) _ q71
                                                                                             have q73 := Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ (@Tropic.spot_intro q6 _ 11 _ 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                                                               (@And.right _ _ q4))) q9 _ q72 (@Tropic.checked q6 _ _ 9 rfl rfl)
                                                                                             have q75 := fun (q1 : ¬Grow (Scale.v q2.G) q3 1) => have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ q39 q1 q9 _ q37 q40 :);
                                                                                               have q58 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q41 q49) q57 :); have q59 := (Tropic.Mag.joinOut _ _ _ _ q58
                                                                                               (@Tropic.Mag.forceOut q6 _ _ _ q7 _ q38 _ _ (@Tropic.spot_intro q6 _ 8 _ 9 rfl rfl) q8 q9 _ (@Tropic.Mag.weak q6 _ _ _ _ _
                                                                                               (@Tropic.spot_intro q6 _ 8 _ 9 rfl rfl) q7 _ q38 (And.left q4) (Tropic.Step.cmp_z _ _ _ _ q8) (@Tropic.Mag.rightMark q6 _ _ _
                                                                                               (Tropic.Mag.leftMark _ _ _ _ q10))) (@Tropic.checked q6 _ _ 9 rfl rfl)) :); have q74 := (Tropic.Mag.joinOut _ _ _ _
                                                                                               (Tropic.Mag.joinOut _ _ _ _ q59 q66) q73 :); (Tropic.Mag.finish _ _ q74 :)
                                                                                             exact Classical.byContradiction q75))
  rw [mul_inv_cancel_right₀ s.a_pos.ne',← div_eq_mul_inv] at r
  obtain ⟨d,u,q⟩ := z.no_earlier p mh pos r
  exact ⟨d,u,fun c k =>
    ((div_le_iff₀ s.a_pos).mp (q c)).trans
      (mul_le_mul_of_nonneg_left (k.pitch hs).1.le (by (set_option backward.isDefEq.respectTransparency false in
                                                        rename_i qqi1
                                                        have qq2 := fun (qq1 : ¬0 ≤ Cell.height c (ieval d c)) => qq1 (@Cell.height_nonneg qqi1 z p c (ieval d c))
                                                        exact Classical.byContradiction qq2)))⟩

include hp

lemma ballast_le_roll {a : Mode} {e} (pos : 0 < z.G.res h)
    (l : h*s.b ≤ₐ[z.G.v] z.fare p e - s.t * p.log * a.flag) :
    ∃ d : z.Pulse p, z.Plays d (z.G.res h) ∧
      z.ballast e ◃ z.berth s a ≤ z.gust d ◃ z.berth s a := by
  have k := (z.ask_approx hp s).mul_right (show z.G.Mod a.flag by (set_option backward.isDefEq.respectTransparency false in
                                                                   have q2 := And.right (And.right (Settings.gaps z.toSettings))
                                                                   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                   let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                   let q5 := Tropic.Step.one q4
                                                                   have q6 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v (d z)) z.bar q5) (@Iff.refl _) (@And.right _ _ (@gaps_d z))
                                                                   have q7 := Tropic.Step.cmp_link q4 (Scale.v z.r) z.bar q5 (And.left (And.right q2)) (Tropic.Step.cmp_z _ _ _ _ q6)
                                                                   have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => Mode.flag a) fun h => Tropic.Op.sub q4 (Mode.flag a) q5) }) 2
                                                                     (Tropic.Op.sub q4 (Mode.flag a) q5) 7 rfl rfl
                                                                   have q10 := @Iff.mp (Mode.flag a ≤ 1) (Tropic.Good q4 true true (Tropic.Op.sub q4 (Mode.flag a) q5)) (Tropic.Op.leSub q4 (Mode.flag a) q5) (And.right (flag_le a))
                                                                   have q11 := Tropic.Lin.ofGood _ _ _ (Mode.flag a) _ _ _ q9 q10
                                                                   have q12 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => Mode.flag a) fun h => Tropic.Op.sub q4
                                                                     (Mode.flag a) q5) }) 0 q5 7 rfl rfl
                                                                   let q17 := Scale.v z.G
                                                                   have q21 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => Mode.flag a) fun h => Tropic.Op.sub q4
                                                                     (Mode.flag a) q5) }) 1 (Mode.flag a) 7 rfl rfl
                                                                   have q23 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => Mode.flag a) fun h => Tropic.Op.sub q4 (Mode.flag a) q5) })
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                     (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
                                                                   have q25 := fun (q1 : ¬Scale.Mod z.G (Mode.flag a)) => have q18 := (fun (q15 : Tropic.Good q4 true true (Mode.flag a)) => have q16 := (Tropic.Step.sign_zero q4 (Mode.flag a)
                                                                     (And.left (flag_le a)) q15 :); (Tropic.Step.cmp_z q4 q17 (Mode.flag a) q5 q1 q16 :) :); have q20 := (fun (q8 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) (Mode.flag a) q5) =>
                                                                     have q13 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q12 q8) (Tropic.Pack.swap
                                                                     (Tropic.Pack.spot (Nat.pow 7 2))) q11 :); have q14 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 _ _ _ _ (@Tropic.Lin.radd q4 _ _ _
                                                                     (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) q5 _ (@Tropic.spot_intro q4 _ 0 q5 7 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 1 _ 7 rfl rfl) (@Tropic.Op.subRow q4 _ q5))) _ q13 :);
                                                                     (Tropic.Lin.finish q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => Mode.flag a) fun h => Tropic.Op.sub q4 (Mode.flag a) q5) }) true
                                                                     (Mode.flag a) true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q4 _ 1 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                     (Nat.pow 7 2)) (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) q14 0 (@Tropic.checked q4 _ _ 7 rfl rfl) q18 :) :); have q22 := (Tropic.Mag.weak _ _ _ _ _ _ q21 _ _ q12
                                                                     (Classical.byContradiction q20) (Tropic.Step.cmp_z q4 q17 (Mode.flag a) q5 q1) (Tropic.Mag.twoMark q4 q17) :);
                                                                     have q24 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ q21 q1 q7 _ q22 q23 :); (Tropic.Mag.finish _ _ q24 :)
                                                                   exact Classical.byContradiction q25))
  obtain ⟨d,u,q⟩ := z.pulse_low (p := p) hs mh pos
    (show h*s.b ≤ₐ[z.G.v] (z.fare p e - z.ask p s * a.flag) by (set_option backward.isDefEq.respectTransparency false in
                                                                let q2 := Scale.v z.G
                                                                let q3 := fare z p e - ask z p s * Mode.flag a
                                                                have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                let q7 := h * Slot.b s - q3
                                                                let q8 := max q7 0
                                                                let q9 := Tropic.Op.sub q6 q8 (Tropic.Step.zero q6)
                                                                let q10 := Tropic.Step.one q6
                                                                let q11 : (Tropic.Basis q6) := { base := 31, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h =>
                                                                                                   ask z p s * Mode.flag a - Slot.t s * HPrime.log p * Mode.flag a) fun h => q10) (Tropic.fork q6 2 (fun h => q8) fun h => q9))
                                                                                                   (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q3) fun h => ask z p s * Mode.flag a) (Tropic.fork q6 6 (fun h =>
                                                                                                   hintCast e * HPrime.log p / hnatCast z.n) fun h => q7))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h_1 => h * Slot.b s)
                                                                  fun h => Tropic.Op.sub q6 q8 q7) (Tropic.fork q6 10 (fun h => Tropic.Step.zero q6) fun h => fare z p e - Slot.t s * HPrime.log p * Mode.flag a)) (Tropic.fork q6 13
                                                                  (Tropic.fork q6 12 (fun h => Slot.t s * HPrime.log p * Mode.flag a) fun h_1 => h * Slot.b s - (fare z p e - Slot.t s * HPrime.log p * Mode.flag a)) (Tropic.fork q6 14
                                                                  (fun h_1 => Tropic.Op.sub q6 (max (h * Slot.b s - (fare z p e - Slot.t s * HPrime.log p * Mode.flag a)) 0)
                                                                  (h * Slot.b s - (fare z p e - Slot.t s * HPrime.log p * Mode.flag a))) fun h_1 => max (h * Slot.b s - (fare z p e - Slot.t s * HPrime.log p * Mode.flag a)) 0))) }
                                                                have q12 := Tropic.spot_intro q6 q11 5 (ask z p s * Mode.flag a) 31 rfl rfl
                                                                have q13 := Tropic.spot_intro q6 q11 6 (hintCast e * HPrime.log p / hnatCast z.n) 31 rfl rfl
                                                                have q14 := Tropic.Op.subRow q6 (hintCast e * HPrime.log p / hnatCast z.n) (ask z p s * Mode.flag a)
                                                                have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q11 4 q3 31 rfl rfl) _ _ q12 _ _ q13 q14
                                                                have q16 := Tropic.spot_intro q6 q11 8 (h * Slot.b s) 31 rfl rfl
                                                                have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q11 7 q7 31 rfl rfl) _ _ (Tropic.spot_intro q6 q11 4 q3 31 rfl rfl) _ _ q16 (Tropic.Op.subRow q6 (h * Slot.b s) q3)
                                                                have q18 := Tropic.Lin.rzPlus _ _ _ q15 _ (Tropic.Lin.rzNeg _ _ _ q17)
                                                                have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q11 _ _ (@Tropic.spot_intro q6 q11 9 _ 31 rfl rfl) q7 _ (Tropic.spot_intro q6 q11 7 q7 31 rfl rfl) q8 _
                                                                  (@Tropic.spot_intro q6 q11 2 q8 31 rfl rfl) (@Tropic.Op.subRow q6 q8 q7)) _ (@Tropic.Lin.rzNeg q6 q11 _ (@Tropic.Lin.radd q6 q11 q9 _
                                                                  (@Tropic.spot_intro q6 q11 3 q9 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q11 10 _ 31 rfl rfl) q8 _ (@Tropic.spot_intro q6 q11 2 q8 31 rfl rfl) (@Tropic.Op.subRow q6 q8 _)))
                                                                have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q11 _ (@Tropic.Lin.radd q6 q11 _ _ (@Tropic.spot_intro q6 q11 11 _ 31 rfl rfl) _ _
                                                                  (@Tropic.spot_intro q6 q11 12 _ 31 rfl rfl) _ _ q13 (@Tropic.Op.subRow q6 _ _))) _ (@Tropic.Lin.radd q6 q11 _ _ (@Tropic.spot_intro q6 q11 13 _ 31 rfl rfl) _ _
                                                                  (@Tropic.spot_intro q6 q11 11 _ 31 rfl rfl) _ _ q16 (@Tropic.Op.subRow q6 _ _))
                                                                have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q11 _ (@Tropic.Lin.radd q6 q11 _ _ (@Tropic.spot_intro q6 q11 14 _ 31 rfl rfl) _ _
                                                                  (@Tropic.spot_intro q6 q11 13 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q11 15 _ 31 rfl rfl) (@Tropic.Op.subRow q6 _ _))) _ (@Tropic.Lin.radd q6 q11 _ _
                                                                  (@Tropic.spot_intro q6 q11 0 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q11 12 _ 31 rfl rfl) _ _ q12 (@Tropic.Op.subRow q6 _ _))
                                                                have q22 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q18 _ q19) _ (Tropic.Lin.rzPlus _ _ _ q20 _ q21)
                                                                have q23 := Tropic.spot_intro q6 q11 10 (Tropic.Step.zero q6) 31 rfl rfl
                                                                have q24 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q6)
                                                                have q25 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ q23 (Tropic.Step.of_zero _ _ false q24)
                                                                have q27 := Tropic.Lin.ofZero _ _ false q8 _ (@Tropic.Lin.rzNeg q6 q11 _ (@Tropic.Lin.radd q6 q11 q9 _ (@Tropic.spot_intro q6 q11 3 q9 31 rfl rfl) _ _ q23 q8 _
                                                                  (Tropic.spot_intro q6 q11 2 q8 31 rfl rfl) (@Tropic.Op.subRow q6 q8 _)))
                                                                have q33 := And.right (And.right (Settings.gaps z.toSettings))
                                                                have q34 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v (d z)) z.bar q10) (@Iff.refl _) (@And.right _ _ (@gaps_d z))
                                                                have q35 := Tropic.Step.cmp_link q6 (Scale.v z.r) z.bar q10 (And.left (And.right q33)) (Tropic.Step.cmp_z _ _ _ _ q34)
                                                                let q47 := Tropic.Step.two q6
                                                                have q53 := Tropic.checked q6 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot
                                                                  (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 3))))
                                                                  (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 2)) 1))) 31 rfl rfl
                                                                have q61 := Tropic.Lin.ofGood _ _ true q9 false _ _ (@Tropic.spot_intro q6 q11 14 _ 31 rfl rfl) (@Tropic.Op.maxX q6 _ _)
                                                                have q75 := Tropic.spot_intro q6 q11 0 (ask z p s * Mode.flag a - Slot.t s * HPrime.log p * Mode.flag a) 31 rfl rfl
                                                                have q76 := @Iff.mp _ (¬Tropic.Cmp q6 q2 q10 (ask z p s * Mode.flag a - Slot.t s * HPrime.log p * Mode.flag a)) (@Iff.refl _) k
                                                                have q77 := Tropic.checked q6 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Pack.plus
                                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                  (Nat.pow 31 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                  (Nat.pow 31 2))))))) 31 rfl rfl
                                                                have q79 := fun (q1 : ¬AlmostLE q2 (h * Slot.b s) q3) => have q32 := (fun (q31 : ¬Tropic.Cmp q6 q2 q10 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q31) :);
                                                                  have q36 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q32) q35 :); have q38 := (fun (q26 : ¬Tropic.Good q6 false false (Tropic.Op.sub q6 q8 q7)) =>
                                                                  have q28 := (Tropic.Op.maxComp q6 q7 (Tropic.Step.zero q6) q26 :); have q29 := (Tropic.Lin.ofGood _ _ false q8 false _ _ (Tropic.spot_intro q6 q11 3 q9 31 rfl rfl) q28 :);
                                                                  have q30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Lin.ofGood _ _ false q8 false _ _ q23 rfl) (Tropic.Pack.spot (Nat.pow 31 3)) q29 :);
                                                                  (Tropic.Lin.finish q6 q11 false q8 false (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.spot_intro q6 q11 2 q8 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus
                                                                  (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 3)))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q30) 0 (@Tropic.checked q6 q11 _ 31 rfl rfl) q36 :) :);
                                                                  have q39 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q38) :); have q40 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (@Tropic.spot_intro q6 q11 9 _ 31 rfl rfl) q39 :);
                                                                  have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 10)) q25 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))) q40 :);
                                                                  have q42 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q22) _ q41 :); have q46 := (fun (q44 : Tropic.Good q6 false false q9) =>
                                                                  Tropic.Lin.finish q6 q11 false q8 false (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.spot_intro q6 q11 2 q8 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus
                                                                  (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 3)))) (@Tropic.Lin.plus q6 q11 _ q8 _ q27 _ (@Tropic.Lin.plus q6 q11 _ q8 _
                                                                  (Tropic.Lin.ofGood _ _ false q8 false _ _ q23 rfl) _ (@Tropic.Lin.ofGood q6 q11 _ q8 _ q9 _ (Tropic.spot_intro q6 q11 3 q9 31 rfl rfl) q44))) 0
                                                                  (@Tropic.checked q6 q11 _ 31 rfl rfl) q36 :); have q49 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q11 1 q10 31 rfl rfl) _ _
                                                                  (Tropic.spot_intro q6 q11 2 q8 31 rfl rfl) (Classical.byContradiction q32) q35 (Tropic.Mag.rootMark q6 q2) :); have q55 := (fun (q50 : ¬Tropic.Cmp q6 q47 q8 q9) =>
                                                                  have q51 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q11 3 q9 31 rfl rfl) q50 :); have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                  (Nat.pow 31 10)) (Tropic.Lin.ofGood _ _ false q8 false _ _ q23 rfl) (Tropic.Pack.spot (Nat.pow 31 3)) q51 :); (Tropic.Lin.finish q6 q11 false q8 false (Tropic.Pack.spot
                                                                  (Nat.pow 31 2)) (Tropic.spot_intro q6 q11 2 q8 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3))
                                                                  (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot
                                                                  (Nat.pow 31 3)))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q52) 0 q53 q36 :) :); have q56 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q11 2 q8 31 rfl rfl) _ _
                                                                  (Tropic.spot_intro q6 q11 3 q9 31 rfl rfl) (Classical.byContradiction q55) q36 (Tropic.Mag.twoMark q6 q2) :); have q59 := (fun (q43 : Tropic.Promo q6 true q9 (max
                                                                  (h * Slot.b s - (fare z p e - Slot.t s * HPrime.log p * Mode.flag a)) 0)) => have q48 := (Tropic.Step.cmp_link _ q47 _ _ (@Tropic.Step.promo_cmp q6 q9 _ _ q43) q46 :);
                                                                  have q57 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 q11 q2 q47 q9 _ (Tropic.spot_intro q6 q11 3 q9 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q11 15 _ 31 rfl rfl)
                                                                  (@Tropic.Step.promo_cmp q6 q9 _ _ q43) q46 (@Tropic.Mag.twoMark q6 q2)) _ q56 :); have q58 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 q11 15 _ 31 rfl rfl) _ _
                                                                  (Tropic.spot_intro q6 q11 1 q10 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) l) q48 _ (Tropic.Mag.plus _ _ _ _ q49 _ q57) (@Tropic.checked q6 q11 _ 31 rfl rfl) :);
                                                                  (Tropic.Mag.finish _ _ q58 :) :); have q60 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q6 q11 15 _ 31 rfl rfl) q59 :); have q70 := (fun
                                                                  (q65 : Tropic.Good q6 true true q9) => have q66 := (Tropic.Step.sign_zero _ q9 (Tropic.Op.maxY q6 q7 (Tropic.Step.zero q6)) q65 :);
                                                                  have q67 := (Tropic.Lin.ofGood _ _ false q8 false _ _ (Tropic.spot_intro q6 q11 3 q9 31 rfl rfl) q66 :); have q68 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                  (Nat.pow 31 10)) (Tropic.Lin.ofGood _ _ false q8 false _ _ q23 rfl) (Tropic.Pack.spot (Nat.pow 31 3)) q67 :); (Tropic.Lin.finish q6 q11 false q8 false (Tropic.Pack.spot
                                                                  (Nat.pow 31 2)) (Tropic.spot_intro q6 q11 2 q8 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3))
                                                                  (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot
                                                                  (Nat.pow 31 3)))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q68) 0 q53 q36 :) :); have q72 := (fun (q4 : ¬Tropic.Promo q6 true q9
                                                                  (ask z p s * Mode.flag a - Slot.t s * HPrime.log p * Mode.flag a)) => have q62 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q6 q11 0 _ 31 rfl rfl) q4 :);
                                                                  have q63 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 14)) q61 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))) q62 :); have q64 := (Tropic.Lin.plus _ _ _ _
                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15))) q60 _ q63 :); (Tropic.Lin.finish q6 q11 true q9 true (Tropic.Pack.spot (Nat.pow 31 3))
                                                                  (@Tropic.spot_intro q6 _ 3 q9 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8)))))) (Tropic.Pack.plus
                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))
                                                                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                  (Nat.pow 31 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.Pack.spot
                                                                  (Nat.pow 31 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Pack.spot
                                                                  (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                  (Nat.pow 31 14)) (Tropic.Pack.spot (Nat.pow 31 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                  (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10))
                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                  (Nat.pow 31 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))))) (Tropic.Lin.plus _ _ _ _ _ q42 _ q64) 0 (@Tropic.checked q6 q11 _ 31 rfl rfl) q70 :) :);
                                                                  have q73 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q72) :); have q74 := (Tropic.Mag.plus _ _ _ _ q49 _ (@Tropic.Mag.plus q6 q11 q2 _
                                                                  (@Tropic.Mag.weak q6 q11 q2 q47 q9 _ (Tropic.spot_intro q6 q11 3 q9 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q11 0 _ 31 rfl rfl) q73 q46 (Tropic.Mag.twoMark q6 q2)) _ q56) :);
                                                                  have q78 := (Tropic.Mag.forceOut _ _ _ _ _ _ q75 _ _ (Tropic.spot_intro q6 q11 1 q10 31 rfl rfl) q76 (Tropic.Step.cmp_link _ q47 _ _ q73 q46) _ q74 q77 :);
                                                                  (Tropic.Mag.finish _ _ q78 :)
                                                                exact Classical.byContradiction q79))
  exact ⟨d,u,z.ballast_vs_gust (fun c g => le_sub_iff_add_le'.mp (q c g))⟩

lemma roll_le_ballast {a : Mode} {e : ℕˢ}
    (l : z.fare p e + s.t * p.log * a.flag ≤ₐ[z.G.v] h*s.a) :
    ∃ d : z.Pulse p, z.Plays d (z.G.res h) ∧
      z.gust d ◃ z.berth s a ≤ z.ballast e ◃ z.berth s a := by
  have pos : 0 ≤ₐ[z.G.v] h := by (set_option backward.isDefEq.respectTransparency false in
                                  let q2 := z.toSettings
                                  let q3 := Scale.v q2.G
                                  have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                  let q7 := Tropic.Step.two q6
                                  let q8 := max (0 - h) 0
                                  let q9 := Tropic.Step.zero q6
                                  let q10 := Slot.t s * HPrime.log p
                                  let q11 := h * Slot.a s
                                  have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                  let q13 := Tropic.Op.inv q6 2
                                  let q14 := (Slot.a s)⁻¹
                                  let q15 := Tropic.Step.one q6
                                  let q16 := HB.a (Slot.I s)
                                  let q17 : (Tropic.Basis q6) := { base := 19, env := Tropic.fork q6 15 (Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Op.sub q6 q8 q9) fun h => q9) (Tropic.fork q6 2
                                                                     (fun h => q8) fun h_1 => 0 - h)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h_1 => h) fun h_1 => Tropic.Op.sub q6 q8 (0 - h)) (Tropic.fork q6 6 (fun h => hintCast
                                                                     (hnatCast e) * HPrime.log p / hnatCast q2.n) fun h => q10 * Mode.flag a))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => fare z p
                                                                     (hnatCast e) + q10 * Mode.flag a) fun h => fare z p (hnatCast e) + q10 * Mode.flag a - q11) (Tropic.fork q6 10 (fun h => q11) fun h => Tropic.Op.sub q6 (max (fare z p
                                                                     (hnatCast e) + q10 * Mode.flag a - q11) 0) (fare z p (hnatCast e) + q10 * Mode.flag a - q11))) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => max (fare z p
                                                                     (hnatCast e) + q10 * Mode.flag a - q11) 0) fun h => 1 / 2) (Tropic.fork q6 14 (fun h => q13) fun h => Tropic.Op.sub q6 (1 / 2) (HPrime.log p))))) (Tropic.fork q6 23
                                    (Tropic.fork q6 19 (Tropic.fork q6 17 (Tropic.fork q6 16 (fun h => HPrime.log p) fun h => Tropic.Op.sub q6 q14 (slotCap z)) (Tropic.fork q6 18 (fun h => slotCap z) fun h => q14)) (Tropic.fork q6 21
                                    (Tropic.fork q6 20 (fun h => q15) fun h => q16) (Tropic.fork q6 22 (fun h => Tropic.Step.cost q6 (slotCap z)) fun h => floorWide z))) (Tropic.fork q6 27 (Tropic.fork q6 25 (Tropic.fork q6 24 (fun h =>
                                    Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (d z)) (Tropic.fork q6 26 (fun h => Tropic.Step.cost q6 (Scale.v (d z))) fun h => q2.bar)) (Tropic.fork q6 29 (Tropic.fork q6 28 (fun h => Scale.v q2.h)
                                    fun h => Tropic.Step.cost q6 (Scale.v q2.h)) (Tropic.fork q6 30 (fun h => q3) fun h => Tropic.Step.cost q6 q3)))) }
                                  have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q17 3 (0 - h) 19 rfl rfl) _ _ (Tropic.spot_intro q6 q17 4 h 19 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 q9 19 rfl rfl) (Tropic.Op.subRow q6 q9 h)
                                  have q19 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q6 q17 5 _ 19 rfl rfl) _ _ (Tropic.spot_intro q6 q17 3 (0 - h) 19 rfl rfl) _ _ (Tropic.spot_intro q6 q17 2 q8 19 rfl rfl) (Tropic.Op.subRow q6 q8
                                    (0 - h))
                                  have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q18) _ q19
                                  have q21 := Tropic.Step.of_zero _ _ true (@Eq.refl (Obj.El (fixed ℝ)) q9)
                                  have q22 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q6 q17 1 q9 19 rfl rfl) q21
                                  have q23 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q20) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))) q22
                                  have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 9 _ 19 rfl rfl) q11 _ (Tropic.spot_intro q6 q17 10 q11 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 8 _ 19 rfl rfl)
                                    (@Tropic.Op.subRow q6 _ q11)) _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 11 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 9 _ 19 rfl rfl) _ _
                                    (@Tropic.spot_intro q6 q17 12 _ 19 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
                                  have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 6 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 7 _ 19 rfl rfl) _ _
                                    (@Tropic.spot_intro q6 q17 8 _ 19 rfl rfl) rfl)) _ q26
                                  have q28 := Tropic.Lin.ofGood _ _ true q11 false _ _ (@Tropic.spot_intro q6 q17 6 _ 19 rfl rfl) (fare_nonneg z p e)
                                  have q29 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q27) (Tropic.Pack.spot (Nat.pow 19 6)) q28
                                  have q30 := Tropic.spot_intro q6 q17 7 (q10 * Mode.flag a) 19 rfl rfl
                                  have q33 := fun (q31 : ¬Tropic.Good q6 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q6 true true (Slot.t s)) (Tropic.Op.ltNot q6 q9 (Slot.t s)) (Slot.t_pos s)
                                    (Tropic.Step.sign_cover _ _ q31)
                                  have q36 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q6 q15 2) (Tropic.Op.oneRow q6)
                                  have q37 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q17 13 (1 / 2) 19 rfl rfl) _ _ (Tropic.spot_intro q6 q17 14 q13 19 rfl rfl) _ _ q36
                                  have q38 := Tropic.Lin.rzPlus _ _ _ q37 _ (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 15 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 16 _ 19 rfl rfl) _ _ (Tropic.spot_intro q6 q17 13
                                    (1 / 2) 19 rfl rfl) (@Tropic.Op.subRow q6 _ _))
                                  have q39 := Tropic.spot_intro q6 q17 16 (HPrime.log p) 19 rfl rfl
                                  have q40 := Tropic.spot_intro q6 q17 15 (Tropic.Op.sub q6 (1 / 2) (HPrime.log p)) 19 rfl rfl
                                  have q41 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (1 / 2) (HPrime.log p))) (Tropic.Op.leSub q6 (1 / 2) (HPrime.log p)) (And.left (HPrime.log_bounds p))
                                  have q44 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q6 2)
                                  have q46 := fun (q35 : ¬Tropic.Promo q6 true q13 (HPrime.log p)) => have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 16))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q39 q35)
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 15))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q40 q41) :); have q43 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q38) _ q42 :);
                                    (Tropic.Lin.finish q6 q17 true q13 true (Tropic.Pack.spot (Nat.pow 19 14)) (Tropic.spot_intro q6 q17 14 q13 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                       (Tropic.Pack.spot (Nat.pow 19 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 14)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 15))
                                       (Tropic.Pack.spot (Nat.pow 19 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 16))) (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 19 15))))) q43 0 (@Tropic.checked q6 q17 _ 19 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q44) :)
                                  have q48 := fun (q34 : ¬Tropic.Good q6 true false (HPrime.log p)) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q46) (Tropic.Step.sign_cover _ _ q34)
                                  have q49 := Tropic.Step.prod_sign q6 (Slot.t s) (HPrime.log p) q10 rfl false false (Classical.byContradiction q33) (Classical.byContradiction q48)
                                  have q50 := Tropic.Step.prod_sign q6 q10 (Mode.flag a) (q10 * Mode.flag a) rfl false false q49 (And.left (flag_le a))
                                  have q52 := Tropic.Lin.ofGood _ _ true q11 false _ _ (@Tropic.spot_intro q6 q17 11 _ 19 rfl rfl) (@Tropic.Op.maxX q6 _ q9)
                                  have q58 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                  have q59 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v (d z)) q2.bar q15) (@Iff.refl _) (@And.right _ _ (@gaps_d z))
                                  have q60 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q2.bar q15 (And.left q58) (Tropic.Step.cmp_z _ _ _ _ q59)
                                  have q67 := fun (q63 : Tropic.Good q6 false false q16) => have q64 := (Iff.mpr (Tropic.Step.inv_good q6 q16 q14 rfl false false) q63 :); have q65 := (Iff.mp (Tropic.Step.inv_good q6 q16 q14 rfl true true)
                                    (Tropic.Step.of_zero q6 q14 true q64) :); (@Iff.mp (0 < q16) (¬Tropic.Good q6 true true q16) (Tropic.Op.ltNot q6 q9 q16) (HB.a_pos (Slot.I s)) q65 :)
                                  have q71 := fun (q69 : ¬Tropic.Good q6 true false q14) => @Iff.mp (0 < q16) (¬Tropic.Good q6 true true q16) (Tropic.Op.ltNot q6 q9 q16) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                    (Tropic.Step.inv_good q6 q16 q14 rfl true true) (@Tropic.Step.sign_cover q6 q14 q69))
                                  have q72 := Iff.mp (Tropic.Step.inv_good q6 q16 q14 rfl true false) (Classical.byContradiction q71)
                                  have q80 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q3 (slotCap z)) (floorWide z)) (Scale.v (d z))) (Scale.v q2.r))
                                    (Scale.v q2.h))
                                  have q81 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q80)
                                  have q82 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q81)
                                  have q87 := Tropic.spot_intro q6 q17 18 (slotCap z) 19 rfl rfl
                                  have q88 := Tropic.spot_intro q6 q17 22 (Tropic.Step.cost q6 (slotCap z)) 19 rfl rfl
                                  have q89 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) (slotCap z) q15) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap z)))
                                  have q90 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q3 (slotCap z)) (floorWide z)) (Scale.v (d z))) (Scale.v q2.r))
                                    (Scale.v q2.h))
                                  have q91 := Tropic.Mag.weak _ _ _ q7 _ _ q87 _ _ q88 (Tropic.Step.cost_lb q6 (slotCap z)) (Tropic.Step.cmp_z _ _ _ _ q89) q90
                                  have q94 := Tropic.spot_intro q6 q17 17 (Tropic.Op.sub q6 q14 (slotCap z)) 19 rfl rfl
                                  have q95 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q14 (slotCap z))) (Tropic.Op.leSub q6 q14 (slotCap z)) (And.left (@And.right _ _ hs))
                                  have q100 := fun (q98 : Tropic.Good q6 true true q14) => @Iff.mp (0 < q16) (¬Tropic.Good q6 true true q16) (Tropic.Op.ltNot q6 q9 q16) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                    (Tropic.Step.inv_good q6 q16 q14 rfl true true) q98)
                                  have q102 := fun (q93 : ¬Tropic.Cmp q6 q7 q14 (slotCap z)) => have q96 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 18))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q87 q93)
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 17))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q94 q95) :); have q97 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q17 _ q14 _ (@Tropic.Lin.radd q6 q17 _ _
                                    (@Tropic.spot_intro q6 q17 17 _ 19 rfl rfl) _ _ q87 q14 _ (Tropic.spot_intro q6 q17 19 q14 19 rfl rfl) (@Tropic.Op.subRow q6 q14 _))) _ q96 :);
                                    (Tropic.Lin.finish q6 q17 true q14 true (Tropic.Pack.spot (Nat.pow 19 19)) (Tropic.spot_intro q6 q17 19 q14 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                       (Nat.pow 19 17)) (Tropic.Pack.spot (Nat.pow 19 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 19)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 18))) (Tropic.Pack.swap
                                       (Tropic.Pack.spot (Nat.pow 19 17))))) q97 0 (@Tropic.checked q6 q17 _ 19 rfl rfl) q100 :)
                                  have q105 := fun (q103 : Tropic.Good q6 false false q14) => @Iff.mp (0 < q16) (¬Tropic.Good q6 true true q16) (Tropic.Op.ltNot q6 q9 q16) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                    (Tropic.Step.inv_good q6 q16 q14 rfl true true) (@Tropic.Step.of_zero q6 q14 _ q103))
                                  have q106 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 19 q14 19 rfl rfl) _ _ q87 (Classical.byContradiction q102) q105 q90
                                  have q110 := Tropic.spot_intro q6 q17 23 (floorWide z) 19 rfl rfl
                                  have q111 := @Iff.mp _ (¬Tropic.Cmp q6 (slotCap z) (floorWide z) q15) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap z)))
                                  have q112 := Tropic.spot_intro q6 q17 24 (Tropic.Step.cost q6 (floorWide z)) 19 rfl rfl
                                  have q113 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) (floorWide z) q15) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide z)))
                                  have q114 := Tropic.Mag.weak _ _ _ q7 _ _ q110 _ _ q112 (Tropic.Step.cost_lb q6 (floorWide z)) (Tropic.Step.cmp_z _ _ _ _ q113) q90
                                  have q115 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q17 _ _ _ (@Tropic.spot_intro q6 q17 24 _ 19 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q81))) _ q114
                                  have q116 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q17 _ _ (@Tropic.Mag.ofOne q6 q17 _ (Tropic.spot_intro q6 q17 20 q15 19 rfl rfl))) _ q115
                                  have q117 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 20 q15 19 rfl rfl) _ _ q110 q111 q60 _ q116 (@Tropic.checked q6 q17 _ 19 rfl rfl)
                                  have q118 := Tropic.spot_intro q6 q17 25 (Scale.v (d z)) 19 rfl rfl
                                  have q119 := @Iff.mp _ (¬Tropic.Cmp q6 (floorWide z) (Scale.v (d z)) q15) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide z)))
                                  have q120 := Tropic.spot_intro q6 q17 26 (Tropic.Step.cost q6 (Scale.v (d z))) 19 rfl rfl
                                  have q121 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) (Scale.v (d z)) q15) (@Iff.refl _) (@And.left _ _ (@gaps_d z))
                                  have q122 := Tropic.Mag.weak _ _ _ q7 _ _ q118 _ _ q120 (Tropic.Step.cost_lb q6 (Scale.v (d z))) (Tropic.Step.cmp_z _ _ _ _ q121) q90
                                  have q123 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q17 _ _ _ (@Tropic.spot_intro q6 q17 26 _ 19 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ _ q81)) _ q122
                                  have q124 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q17 _ _ (@Tropic.Mag.ofOne q6 q17 _ (Tropic.spot_intro q6 q17 20 q15 19 rfl rfl))) _ q123
                                  have q125 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 20 q15 19 rfl rfl) _ _ q118 q119 q60 _ q124 (@Tropic.checked q6 q17 _ 19 rfl rfl)
                                  have q128 := Tropic.spot_intro q6 q17 28 (Scale.v q2.h) 19 rfl rfl
                                  have q129 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.r) (Scale.v q2.h) q15) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q58))
                                  have q130 := Tropic.Mag.weak _ _ _ q7 _ _ q128 _ _ (@Tropic.spot_intro q6 q17 29 _ 19 rfl rfl) (Tropic.Step.cost_lb q6 (Scale.v q2.h)) (Tropic.Step.cmp_z _ _ _ _ q129) q90
                                  have q131 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q17 _ _ _ (@Tropic.spot_intro q6 q17 29 _ 19 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ _ q80)) _ q130
                                  have q132 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q17 _ _ (@Tropic.Mag.ofOne q6 q17 _ (Tropic.spot_intro q6 q17 20 q15 19 rfl rfl))) _ q131
                                  have q133 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 20 q15 19 rfl rfl) _ _ q128 (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ q58))) q60 _ q132
                                    (@Tropic.checked q6 q17 _ 19 rfl rfl)
                                  have q134 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.h) q3 q15) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q58))
                                  have q135 := Tropic.Mag.weak _ _ _ q7 _ _ (Tropic.spot_intro q6 q17 30 q3 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 31 _ 19 rfl rfl) (Tropic.Step.cost_lb q6 q3) (Tropic.Step.cmp_z _ _ _ _ q134) q90
                                  have q136 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q17 _ q3 _ (@Tropic.spot_intro q6 q17 31 _ 19 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q82)) _ q135
                                  have q137 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q17 _ _ (@Tropic.Mag.ofOne q6 q17 _ (Tropic.spot_intro q6 q17 20 q15 19 rfl rfl))) _ q136
                                  have q138 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 20 q15 19 rfl rfl) _ _ (Tropic.spot_intro q6 q17 30 q3 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                    (@And.right _ _ q58))) q60 _ q137 (@Tropic.checked q6 q17 _ 19 rfl rfl)
                                  have q146 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 0 _ 19 rfl rfl) q9 _ (Tropic.spot_intro q6 q17 1 q9 19 rfl rfl) q8 _
                                    (Tropic.spot_intro q6 q17 2 q8 19 rfl rfl) (@Tropic.Op.subRow q6 q8 q9)))
                                  have q147 := Tropic.Step.of_zero _ _ false (@Eq.refl (Obj.El (fixed ℝ)) q9)
                                  have q148 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q6 q17 1 q9 19 rfl rfl) q147
                                  have q149 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q6 q17 0 _ 19 rfl rfl) (Tropic.Op.maxY q6 (0 - h) q9)
                                  have q150 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 1)) q148 (Tropic.Pack.spot (Nat.pow 19 0)) q149
                                  have q152 := fun (q145 : ¬Tropic.Good q6 true false q8) => Tropic.Lin.finish q6 q17 true q8 false (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.spot_intro q6 q17 2 q8 19 rfl rfl) (Tropic.Pack.plus
                                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Lin.plus _ _ _ _ _ q146 _ q150) 0 (@Tropic.checked q6 q17 _ 19 rfl rfl) q145
                                  have q160 := Tropic.spot_intro q6 q17 0 (Tropic.Op.sub q6 q8 q9) 19 rfl rfl
                                  have q162 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.radd q6 q17 _ _ q160 q9 _ (Tropic.spot_intro q6 q17 1 q9 19 rfl rfl) q8 _ (Tropic.spot_intro q6 q17 2 q8 19 rfl rfl) (@Tropic.Op.subRow q6 q8 q9))
                                  have q164 := fun (q1 : ¬AlmostLE q3 0 h) => have q57 := (fun (q56 : ¬Tropic.Cmp q6 q3 q15 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q56) :); have q61 := (Tropic.Step.cmp_link _ _ _ _
                                    (Classical.byContradiction q57) q60 :); have q83 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 20 q15 19 rfl rfl) _ _ (Tropic.spot_intro q6 q17 2 q8 19 rfl rfl)
                                    (Classical.byContradiction q57) q60 (Tropic.Mag.leftMark _ _ _ _ q82) :); have q84 := (Tropic.Mag.plus _ _ _ _ q83 _ (@Tropic.Mag.ofUnit q6 q17 _ _ (@Tropic.Mag.ofInv q6 q17 q16 _
                                    (@Tropic.spot_intro q6 q17 21 q16 19 rfl rfl) q14 _ (@Tropic.spot_intro q6 q17 19 q14 19 rfl rfl) rfl q67)) :); have q140 := (fun (q24 : Tropic.Promo q6 false q8 h) =>
                                    have q62 := (Tropic.Step.cmp_link _ q7 _ _ (Tropic.Step.promo_cmp _ _ _ _ q24) q61 :); have q68 := (Tropic.Step.sign_cover _ _ (Tropic.Step.promo_sign _ _ _ _ q24) :);
                                    have q73 := (Tropic.Step.prod_sign q6 h q16 q11 rfl true false q68 q72 :); have q75 := (fun (q55 : Tropic.Good q6 true false q11) => Tropic.Step.prod_nz q6 h q16 q11 rfl q62 q67
                                    (Tropic.Step.sign_zero _ _ q55 q73) :); have q77 := (fun (q25 : ¬Tropic.Promo q6 true q11 (max (fare z p (hnatCast e) + q10 * Mode.flag a - q11) 0)) => have q51 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                    (@Tropic.spot_intro q6 q17 12 _ 19 rfl rfl) q25 :); have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12))) q51 (Tropic.Pack.spot (Nat.pow 19 11)) q52 :);
                                    have q54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Lin.ofGood _ _ _ q11 false _ _ q30 q50) _ q53 :); (Tropic.Lin.finish q6 q17 true q11 false (Tropic.Pack.spot (Nat.pow 19 10))
                                    (Tropic.spot_intro q6 q17 10 q11 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot
                                    (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 10)))
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 11)) (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 19 12))))))) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12)))
                                    (Tropic.Pack.spot (Nat.pow 19 11))))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q54) 0 (@Tropic.checked q6 q17 _ 19 rfl rfl) q75 :) :); have q78 := (Tropic.Step.promo_cmp _ _ _ _
                                    (Classical.byContradiction q77) :); have q79 := (Tropic.Step.cmp_link _ q7 _ _ q78 (Tropic.Step.prod_nz q6 h q16 q11 rfl q62 q67) :); have q85 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q6
                                    (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q3 (slotCap z)) (floorWide z)) (Scale.v (d z))) (Scale.v q2.r)) (Scale.v q2.h)) _ (@Tropic.Mag.negUnit q6 q17 _
                                    (@Tropic.Mag.ofMul q6 q17 h _ (Tropic.spot_intro q6 q17 4 h 19 rfl rfl) q16 _ (@Tropic.spot_intro q6 q17 21 q16 19 rfl rfl) q11 _ (Tropic.spot_intro q6 q17 10 q11 19 rfl rfl) rfl
                                    (Tropic.Step.prod_nz q6 h q16 q11 rfl q62 q67))) :); have q86 := (Tropic.Mag.plus _ _ _ _ q85 _ (@Tropic.Mag.marked q6 q17 _ _ _ (@Tropic.spot_intro q6 q17 22 _ 19 rfl rfl)
                                    (@Tropic.Mag.rightMark q6 _ q3 _ q82)) :); have q92 := (Tropic.Mag.plus _ _ _ _ q91 _ (@Tropic.Mag.weak q6 q17 _ q7 q8 _ (Tropic.spot_intro q6 q17 2 q8 19 rfl rfl) h _
                                    (Tropic.spot_intro q6 q17 4 h 19 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q24) q61 q90) :); have q107 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 q17 _ q7 q11 _
                                    (Tropic.spot_intro q6 q17 10 q11 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 12 _ 19 rfl rfl) q78 (Tropic.Step.prod_nz q6 h q16 q11 rfl q62 q67) q90) _ q106 :); have q108 := (Tropic.Mag.plus _ _ _ _
                                    (Tropic.Mag.plus _ _ _ _ q84 _ q86) _ (Tropic.Mag.plus _ _ _ _ q92 _ q107) :); have q109 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 q17 12 _ 19 rfl rfl) _ _
                                    (Tropic.spot_intro q6 q17 20 q15 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) l) q79 _ q108 (@Tropic.checked q6 q17 _ 19 rfl rfl) :); have q126 := (Tropic.Mag.joinOut _ _ _ _
                                    (Tropic.Mag.joinOut _ _ _ _ q109 q117) q125 :); have q127 := (Tropic.Mag.joinOut _ _ _ _ q126 (@Tropic.Mag.forceOut q6 q17 _ _ q15 _ (Tropic.spot_intro q6 q17 20 q15 19 rfl rfl) _ _
                                    (@Tropic.spot_intro q6 q17 27 _ 19 rfl rfl) q59 q60 _ (@Tropic.Mag.weak q6 q17 _ _ _ _ (@Tropic.spot_intro q6 q17 27 _ 19 rfl rfl) q15 _ (Tropic.spot_intro q6 q17 20 q15 19 rfl rfl) (And.left q58)
                                    (Tropic.Step.cmp_z _ _ _ _ q59) (@Tropic.Mag.rightMark q6 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q80))) (@Tropic.checked q6 q17 _ 19 rfl rfl)) :); have q139 := (Tropic.Mag.joinOut _ _ _ _
                                    (Tropic.Mag.joinOut _ _ _ _ q127 q133) q138 :); (Tropic.Mag.finish _ _ q139 :) :); have q141 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q17 4 h 19 rfl rfl) q140 :); have q155 := (fun
                                    (q144 : Tropic.Good q6 true true q8) => have q153 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q152) q144 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q57) q60 q153 :) :);
                                    have q157 := (fun (q4 : ¬Tropic.Cmp q6 q7 q8 (Tropic.Op.sub q6 q8 (0 - h))) => have q142 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q6 q17 5 _ 19 rfl rfl) q4 :);
                                    have q143 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 4)) q141 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) q142 :); (Tropic.Lin.finish q6 q17 true q8 true (Tropic.Pack.spot
                                    (Nat.pow 19 2)) (@Tropic.spot_intro q6 _ 2 q8 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3))
                                    (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 3)))
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 19 5))))) (Tropic.Lin.plus _ _ _ _ _ q23 _ q143) 0 (@Tropic.checked q6 q17 _ 19 rfl rfl) q155 :) :); have q158 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q157) q61 :);
                                    have q159 := (Tropic.Step.of_zero _ (Tropic.Op.sub q6 q8 q9) true (Tropic.Op.maxComp q6 (0 - h) q9 q158) :); have q161 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))) q22
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q160 q159) :);
                                    (Tropic.Lin.finish q6 q17 true q8 true (Tropic.Pack.spot (Nat.pow 19 2)) (@Tropic.spot_intro _ _ 2 _ 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0))
                                       (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 19 0))))) (Tropic.Lin.plus _ _ _ _ _ q162 _ q161) 0 (@Tropic.checked q6 q17 _ 19 rfl rfl) q155 :)
                                  exact Classical.byContradiction q164)
  have k := (z.ask_approx hp s).mul_right (show z.G.Mod a.flag by (set_option backward.isDefEq.respectTransparency false in
                                                                   have q2 := And.right (And.right (Settings.gaps z.toSettings))
                                                                   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                   let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                   let q5 := Tropic.Step.one q4
                                                                   have q6 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v (d z)) z.bar q5) (@Iff.refl _) (@And.right _ _ (@gaps_d z))
                                                                   have q7 := Tropic.Step.cmp_link q4 (Scale.v z.r) z.bar q5 (And.left (And.right q2)) (Tropic.Step.cmp_z _ _ _ _ q6)
                                                                   have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => Mode.flag a) fun h => Tropic.Op.sub q4 (Mode.flag a) q5) }) 2
                                                                     (Tropic.Op.sub q4 (Mode.flag a) q5) 7 rfl rfl
                                                                   have q10 := @Iff.mp (Mode.flag a ≤ 1) (Tropic.Good q4 true true (Tropic.Op.sub q4 (Mode.flag a) q5)) (Tropic.Op.leSub q4 (Mode.flag a) q5) (And.right (flag_le a))
                                                                   have q11 := Tropic.Lin.ofGood _ _ _ (Mode.flag a) _ _ _ q9 q10
                                                                   have q12 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => Mode.flag a) fun h => Tropic.Op.sub q4
                                                                     (Mode.flag a) q5) }) 0 q5 7 rfl rfl
                                                                   let q17 := Scale.v z.G
                                                                   have q21 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => Mode.flag a) fun h => Tropic.Op.sub q4
                                                                     (Mode.flag a) q5) }) 1 (Mode.flag a) 7 rfl rfl
                                                                   have q23 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => Mode.flag a) fun h => Tropic.Op.sub q4 (Mode.flag a) q5) })
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                     (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
                                                                   have q25 := fun (q1 : ¬Scale.Mod z.G (Mode.flag a)) => have q18 := (fun (q15 : Tropic.Good q4 true true (Mode.flag a)) => have q16 := (Tropic.Step.sign_zero q4 (Mode.flag a)
                                                                     (And.left (flag_le a)) q15 :); (Tropic.Step.cmp_z q4 q17 (Mode.flag a) q5 q1 q16 :) :); have q20 := (fun (q8 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) (Mode.flag a) q5) =>
                                                                     have q13 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q12 q8) (Tropic.Pack.swap
                                                                     (Tropic.Pack.spot (Nat.pow 7 2))) q11 :); have q14 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 _ _ _ _ (@Tropic.Lin.radd q4 _ _ _
                                                                     (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) q5 _ (@Tropic.spot_intro q4 _ 0 q5 7 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 1 _ 7 rfl rfl) (@Tropic.Op.subRow q4 _ q5))) _ q13 :);
                                                                     (Tropic.Lin.finish q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => Mode.flag a) fun h => Tropic.Op.sub q4 (Mode.flag a) q5) }) true
                                                                     (Mode.flag a) true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q4 _ 1 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                     (Nat.pow 7 2)) (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) q14 0 (@Tropic.checked q4 _ _ 7 rfl rfl) q18 :) :); have q22 := (Tropic.Mag.weak _ _ _ _ _ _ q21 _ _ q12
                                                                     (Classical.byContradiction q20) (Tropic.Step.cmp_z q4 q17 (Mode.flag a) q5 q1) (Tropic.Mag.twoMark q4 q17) :);
                                                                     have q24 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ q21 q1 q7 _ q22 q23 :); (Tropic.Mag.finish _ _ q24 :)
                                                                   exact Classical.byContradiction q25))
  obtain ⟨d,u,q⟩ := z.pulse_high (p := p) hs mh pos
    (show z.ask p s * a.flag + z.fare p e ≤ₐ[z.G.v] h*s.a by (set_option backward.isDefEq.respectTransparency false in
                                                              let q2 := Scale.v z.G
                                                              let q3 := ask z p s * Mode.flag a + fare z p (hnatCast e)
                                                              have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                              let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                              let q7 := q3 - h * Slot.a s
                                                              let q8 := max q7 0
                                                              let q9 := Tropic.Op.sub q6 q8 (Tropic.Step.zero q6)
                                                              let q10 := Tropic.Step.one q6
                                                              let q11 : (Tropic.Basis q6) := { base := 31, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h =>
                                                                                                 ask z p s * Mode.flag a - Slot.t s * HPrime.log p * Mode.flag a) fun h => q10) (Tropic.fork q6 2 (fun h => q8) fun h => q9)) (Tropic.fork q6 5
                                                                                                 (Tropic.fork q6 4 (fun h => ask z p s * Mode.flag a) fun h => hintCast (hnatCast e) * HPrime.log p / hnatCast z.n) (Tropic.fork q6 6 (fun h =>
                                                                                                 q3) fun h => q7))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h_1 => h * Slot.a s) fun h => Tropic.Op.sub q6 q8 q7)
                                                                (Tropic.fork q6 10 (fun h => Tropic.Step.zero q6) fun h => Slot.t s * HPrime.log p * Mode.flag a)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => fare z p
                                                                (hnatCast e) + Slot.t s * HPrime.log p * Mode.flag a) fun h_1 => fare z p (hnatCast e) + Slot.t s * HPrime.log p * Mode.flag a - h * Slot.a s) (Tropic.fork q6 14 (fun h_1 =>
                                                                Tropic.Op.sub q6 (max (fare z p (hnatCast e) + Slot.t s * HPrime.log p * Mode.flag a - h * Slot.a s) 0) (fare z p
                                                                (hnatCast e) + Slot.t s * HPrime.log p * Mode.flag a - h * Slot.a s)) fun h_1 => max (fare z p (hnatCast e) + Slot.t s * HPrime.log p * Mode.flag a - h * Slot.a s) 0))) }
                                                              have q12 := Tropic.spot_intro q6 q11 4 (ask z p s * Mode.flag a) 31 rfl rfl
                                                              have q13 := Tropic.spot_intro q6 q11 5 (hintCast (hnatCast e) * HPrime.log p / hnatCast z.n) 31 rfl rfl
                                                              have q14 := Tropic.Lin.radd _ _ _ _ q12 _ _ q13 _ _ (Tropic.spot_intro q6 q11 6 q3 31 rfl rfl) (@Eq.refl (Obj.El (fixed ℝ)) q3)
                                                              have q15 := Tropic.spot_intro q6 q11 8 (h * Slot.a s) 31 rfl rfl
                                                              have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q11 7 q7 31 rfl rfl) _ _ q15 _ _ (Tropic.spot_intro q6 q11 6 q3 31 rfl rfl) (Tropic.Op.subRow q6 q3 (h * Slot.a s))
                                                              have q17 := Tropic.Lin.rzPlus _ _ _ q14 _ (Tropic.Lin.rzNeg _ _ _ q16)
                                                              have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q11 _ _ (@Tropic.spot_intro q6 q11 9 _ 31 rfl rfl) q7 _ (Tropic.spot_intro q6 q11 7 q7 31 rfl rfl) q8 _
                                                                (@Tropic.spot_intro q6 q11 2 q8 31 rfl rfl) (@Tropic.Op.subRow q6 q8 q7)) _ (@Tropic.Lin.rzNeg q6 q11 _ (@Tropic.Lin.radd q6 q11 q9 _
                                                                (@Tropic.spot_intro q6 q11 3 q9 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q11 10 _ 31 rfl rfl) q8 _ (@Tropic.spot_intro q6 q11 2 q8 31 rfl rfl) (@Tropic.Op.subRow q6 q8 _)))
                                                              have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q11 _ (@Tropic.Lin.radd q6 q11 _ _ q13 _ _ (@Tropic.spot_intro q6 q11 11 _ 31 rfl rfl) _ _
                                                                (@Tropic.spot_intro q6 q11 12 _ 31 rfl rfl) rfl)) _ (@Tropic.Lin.radd q6 q11 _ _ (@Tropic.spot_intro q6 q11 13 _ 31 rfl rfl) _ _ q15 _ _
                                                                (@Tropic.spot_intro q6 q11 12 _ 31 rfl rfl) (@Tropic.Op.subRow q6 _ _))
                                                              have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q11 _ (@Tropic.Lin.radd q6 q11 _ _ (@Tropic.spot_intro q6 q11 14 _ 31 rfl rfl) _ _
                                                                (@Tropic.spot_intro q6 q11 13 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q11 15 _ 31 rfl rfl) (@Tropic.Op.subRow q6 _ _))) _ (@Tropic.Lin.radd q6 q11 _ _
                                                                (@Tropic.spot_intro q6 q11 0 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q11 11 _ 31 rfl rfl) _ _ q12 (@Tropic.Op.subRow q6 _ _))
                                                              have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q17 _ q18) _ (Tropic.Lin.rzPlus _ _ _ q19 _ q20)
                                                              have q22 := Tropic.spot_intro q6 q11 10 (Tropic.Step.zero q6) 31 rfl rfl
                                                              have q23 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q6)
                                                              have q24 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ q22 (Tropic.Step.of_zero _ _ false q23)
                                                              have q26 := Tropic.Lin.ofZero _ _ false q8 _ (@Tropic.Lin.rzNeg q6 q11 _ (@Tropic.Lin.radd q6 q11 q9 _ (@Tropic.spot_intro q6 q11 3 q9 31 rfl rfl) _ _ q22 q8 _
                                                                (Tropic.spot_intro q6 q11 2 q8 31 rfl rfl) (@Tropic.Op.subRow q6 q8 _)))
                                                              have q32 := And.right (And.right (Settings.gaps z.toSettings))
                                                              have q33 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v (d z)) z.bar q10) (@Iff.refl _) (@And.right _ _ (@gaps_d z))
                                                              have q34 := Tropic.Step.cmp_link q6 (Scale.v z.r) z.bar q10 (And.left (And.right q32)) (Tropic.Step.cmp_z _ _ _ _ q33)
                                                              let q46 := Tropic.Step.two q6
                                                              have q52 := Tropic.checked q6 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot
                                                                (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 3))))
                                                                (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 2)) 1))) 31 rfl rfl
                                                              have q60 := Tropic.Lin.ofGood _ _ true q9 false _ _ (@Tropic.spot_intro q6 q11 14 _ 31 rfl rfl) (@Tropic.Op.maxX q6 _ _)
                                                              have q74 := Tropic.spot_intro q6 q11 0 (ask z p s * Mode.flag a - Slot.t s * HPrime.log p * Mode.flag a) 31 rfl rfl
                                                              have q75 := @Iff.mp _ (¬Tropic.Cmp q6 q2 q10 (ask z p s * Mode.flag a - Slot.t s * HPrime.log p * Mode.flag a)) (@Iff.refl _) k
                                                              have q76 := Tropic.checked q6 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Pack.plus
                                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0))
                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))))) 31 rfl rfl
                                                              have q78 := fun (q1 : ¬AlmostLE q2 q3 (h * Slot.a s)) => have q31 := (fun (q30 : ¬Tropic.Cmp q6 q2 q10 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q30) :);
                                                                have q35 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) q34 :); have q37 := (fun (q25 : ¬Tropic.Good q6 false false (Tropic.Op.sub q6 q8 q7)) =>
                                                                have q27 := (Tropic.Op.maxComp q6 q7 (Tropic.Step.zero q6) q25 :); have q28 := (Tropic.Lin.ofGood _ _ false q8 false _ _ (Tropic.spot_intro q6 q11 3 q9 31 rfl rfl) q27 :);
                                                                have q29 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Lin.ofGood _ _ false q8 false _ _ q22 rfl) (Tropic.Pack.spot (Nat.pow 31 3)) q28 :);
                                                                (Tropic.Lin.finish q6 q11 false q8 false (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.spot_intro q6 q11 2 q8 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus
                                                                (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 3)))) (Tropic.Lin.plus _ _ _ _ _ q26 _ q29) 0 (@Tropic.checked q6 q11 _ 31 rfl rfl) q35 :) :);
                                                                have q38 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q37) :); have q39 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (@Tropic.spot_intro q6 q11 9 _ 31 rfl rfl) q38 :);
                                                                have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 10)) q24 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))) q39 :); have q41 := (Tropic.Lin.plus _ _ _ _ _
                                                                (Tropic.Lin.ofZero _ _ true q9 _ q21) _ q40 :); have q45 := (fun (q43 : Tropic.Good q6 false false q9) => Tropic.Lin.finish q6 q11 false q8 false (Tropic.Pack.spot
                                                                (Nat.pow 31 2)) (Tropic.spot_intro q6 q11 2 q8 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3))
                                                                (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot
                                                                (Nat.pow 31 3)))) (@Tropic.Lin.plus q6 q11 _ q8 _ q26 _ (@Tropic.Lin.plus q6 q11 _ q8 _ (Tropic.Lin.ofGood _ _ false q8 false _ _ q22 rfl) _
                                                                (@Tropic.Lin.ofGood q6 q11 _ q8 _ q9 _ (Tropic.spot_intro q6 q11 3 q9 31 rfl rfl) q43))) 0 (@Tropic.checked q6 q11 _ 31 rfl rfl) q35 :);
                                                                have q48 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q11 1 q10 31 rfl rfl) _ _ (Tropic.spot_intro q6 q11 2 q8 31 rfl rfl) (Classical.byContradiction q31) q34
                                                                (Tropic.Mag.rootMark q6 q2) :); have q54 := (fun (q49 : ¬Tropic.Cmp q6 q46 q8 q9) => have q50 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                (Tropic.spot_intro q6 q11 3 q9 31 rfl rfl) q49 :); have q51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Lin.ofGood _ _ false q8 false _ _ q22 rfl)
                                                                (Tropic.Pack.spot (Nat.pow 31 3)) q50 :); (Tropic.Lin.finish q6 q11 false q8 false (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.spot_intro q6 q11 2 q8 31 rfl rfl)
                                                                (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap
                                                                (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 3))))
                                                                (Tropic.Lin.plus _ _ _ _ _ q26 _ q51) 0 q52 q35 :) :); have q55 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q11 2 q8 31 rfl rfl) _ _
                                                                (Tropic.spot_intro q6 q11 3 q9 31 rfl rfl) (Classical.byContradiction q54) q35 (Tropic.Mag.twoMark q6 q2) :); have q58 := (fun (q42 : Tropic.Promo q6 true q9 (max (fare z p
                                                                (hnatCast e) + Slot.t s * HPrime.log p * Mode.flag a - h * Slot.a s) 0)) => have q47 := (Tropic.Step.cmp_link _ q46 _ _ (@Tropic.Step.promo_cmp q6 q9 _ _ q42) q45 :);
                                                                have q56 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 q11 q2 q46 q9 _ (Tropic.spot_intro q6 q11 3 q9 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q11 15 _ 31 rfl rfl)
                                                                (@Tropic.Step.promo_cmp q6 q9 _ _ q42) q45 (@Tropic.Mag.twoMark q6 q2)) _ q55 :); have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 q11 15 _ 31 rfl rfl) _ _
                                                                (Tropic.spot_intro q6 q11 1 q10 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) l) q47 _ (Tropic.Mag.plus _ _ _ _ q48 _ q56) (@Tropic.checked q6 q11 _ 31 rfl rfl) :);
                                                                (Tropic.Mag.finish _ _ q57 :) :); have q59 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q6 q11 15 _ 31 rfl rfl) q58 :); have q69 := (fun
                                                                (q64 : Tropic.Good q6 true true q9) => have q65 := (Tropic.Step.sign_zero _ q9 (Tropic.Op.maxY q6 q7 (Tropic.Step.zero q6)) q64 :);
                                                                have q66 := (Tropic.Lin.ofGood _ _ false q8 false _ _ (Tropic.spot_intro q6 q11 3 q9 31 rfl rfl) q65 :); have q67 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 10))
                                                                (Tropic.Lin.ofGood _ _ false q8 false _ _ q22 rfl) (Tropic.Pack.spot (Nat.pow 31 3)) q66 :); (Tropic.Lin.finish q6 q11 false q8 false (Tropic.Pack.spot (Nat.pow 31 2))
                                                                (Tropic.spot_intro q6 q11 2 q8 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot
                                                                (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 3))))
                                                                (Tropic.Lin.plus _ _ _ _ _ q26 _ q67) 0 q52 q35 :) :); have q71 := (fun (q4 : ¬Tropic.Promo q6 true q9 (ask z p s * Mode.flag a - Slot.t s * HPrime.log p * Mode.flag a)) =>
                                                                have q61 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q6 q11 0 _ 31 rfl rfl) q4 :); have q62 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 14)) q60
                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))) q61 :); have q63 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15))) q59 _ q62 :);
                                                                (Tropic.Lin.finish q6 q11 true q9 true (Tropic.Pack.spot (Nat.pow 31 3)) (@Tropic.spot_intro q6 _ 3 q9 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                (Nat.pow 31 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                (Nat.pow 31 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.swap
                                                                (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 10)))
                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                (Nat.pow 31 5)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                (Nat.pow 31 13)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.Pack.spot (Nat.pow 31 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15))))) (Tropic.Pack.plus
                                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))))) (Tropic.Pack.plus
                                                                (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15)))
                                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))))) (Tropic.Lin.plus _ _ _ _ _ q41 _ q63) 0
                                                                (@Tropic.checked q6 q11 _ 31 rfl rfl) q69 :) :); have q72 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q71) :); have q73 := (Tropic.Mag.plus _ _ _ _ q48 _
                                                                (@Tropic.Mag.plus q6 q11 q2 _ (@Tropic.Mag.weak q6 q11 q2 q46 q9 _ (Tropic.spot_intro q6 q11 3 q9 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q11 0 _ 31 rfl rfl) q72 q45
                                                                (Tropic.Mag.twoMark q6 q2)) _ q55) :); have q77 := (Tropic.Mag.forceOut _ _ _ _ _ _ q74 _ _ (Tropic.spot_intro q6 q11 1 q10 31 rfl rfl) q75
                                                                (Tropic.Step.cmp_link _ q46 _ _ q72 q45) _ q73 q76 :); (Tropic.Mag.finish _ _ q77 :)
                                                              exact Classical.byContradiction q78))
  exact ⟨d,u,z.gust_vs_ballast q⟩

end Params
end OAI.NumberTheory.RankCircuits.Square
