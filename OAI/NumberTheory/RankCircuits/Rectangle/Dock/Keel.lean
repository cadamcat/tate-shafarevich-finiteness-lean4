-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: geometric layer. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Fares

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096
namespace Params
variable (z : Params)

/-- More generous guard scale than d, for clipped ballast. -/
def buoy := z.d.mid (Scale.of z.bar (by (set_option backward.isDefEq.respectTransparency false in
                                         let q2 := z.toSettings
                                         let q3 := q2.bar
                                         have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                         let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                         let q6 := Tropic.Step.two q5
                                         let q7 := Tropic.Step.one q5
                                         have q8 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Scale.v q2.G) q7) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q2))
                                         have q9 := Tropic.Step.cmp_link q5 (Scale.v q2.sharp) (Scale.v q2.G) q7 (@And.right _ _ (@Settings.on_sharp q2)) (Tropic.Step.cmp_z _ _ _ _ q8)
                                         have q13 := Tropic.Op.ltNot q5 (Tropic.Step.zero q5) horizonH
                                         have q15 := fun (q12 : Tropic.Good q5 false false horizonH) => @Iff.mp (0 < horizonH) (¬Tropic.Good q5 true true horizonH) q13 (And.left horizon_inf) (Tropic.Step.of_zero q5 horizonH true q12)
                                         have q16 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.cost q5 q3) fun h => q7) (Tropic.fork q5 2 (fun h => q3) fun h =>
                                           horizonH) }) 1 q7 7 rfl rfl
                                         have q17 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q16)
                                         have q19 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.u) q3 q7) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
                                         have q20 := Tropic.Step.cmp_link _ q6 _ _ (Tropic.Step.cost_lb q5 q3) (Tropic.Step.cmp_z _ _ _ _ q19)
                                         have q24 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.cost q5 q3) fun h => q7) (Tropic.fork q5 2 (fun h => q3) fun h => horizonH) }) 0
                                           (Tropic.Step.cost q5 q3) 7 rfl rfl
                                         have q28 := fun (q18 : Tropic.Cmp q5 q6 (Tropic.Step.cost q5 q3) q7) => have q21 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 _ 7 rfl rfl) _ _ q16 q18 q20 (Tropic.Mag.twoMark q5
                                           (Scale.v q2.u)) :); have q22 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ q17) _ q21 :); have q23 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 _ 7 rfl rfl) _ q22
                                           (@Tropic.checked q5 _ _ 7 rfl rfl) :); have q25 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q24 q23) _ (@Tropic.Mag.weak q5 _ _ q6 q3 _ (@Tropic.spot_intro q5 _ 2 q3 7 rfl rfl) _ _ q24
                                           (Tropic.Step.cost_lb q5 q3) (Tropic.Step.cmp_z _ _ _ _ q19) (Tropic.Mag.twoMark q5 (Scale.v q2.u))) :); have q26 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _
                                           (Tropic.Mag.ofOne _ _ _ q16)) _ q25 :); have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _ (@Tropic.spot_intro q5 _ 2 q3 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                           (@Settings.on_u q2))) q9 _ q26 (@Tropic.checked q5 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q27 :)
                                         have q29 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.cost q5 q3) fun h => q7) (Tropic.fork q5 2 (fun h => q3) fun h =>
                                           horizonH) }) 2 q3 7 rfl rfl
                                         have q30 := Tropic.Mag.weak _ _ _ q6 _ _ q24 _ _ q29 (Tropic.Step.cost_ub _ _ q28) q20 (Tropic.Mag.twoMark q5 (Scale.v q2.r))
                                         have q31 := Tropic.Mag.plus _ _ _ _ q30 _ (@Tropic.Mag.weak q5 _ _ _ q3 _ q29 q7 _ q16 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q19) (@Tropic.Mag.rootMark q5 _))
                                         have q32 := Tropic.Mag.ofUnit q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.cost q5 q3) fun h => q7) (Tropic.fork q5 2 (fun h => q3) fun h => horizonH) })
                                           (Scale.v q2.r) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) q17
                                         have q33 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 _ 7 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q32 _ q31) (@Tropic.checked q5 _ _ 7 rfl rfl)
                                         have q34 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.cost q5 q3) fun h => q7) (Tropic.fork q5 2 (fun h => q3) fun h =>
                                           horizonH) }) 3 horizonH 7 rfl rfl
                                         have q36 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.r) horizonH q7) (@Iff.refl _) (Scale.below q2.r)
                                         have q37 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.cost q5 q3) fun h => q7) (Tropic.fork q5 2 (fun h => q3) fun h => horizonH) })
                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap
                                           (Tropic.Pack.spot (Nat.pow 7 3))))) 7 rfl rfl
                                         have q39 := fun (q1 : ¬BelowHorizon q3) => have q11 := (fun (q10 : ¬Tropic.Cmp q5 q3 horizonH q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q10) :); have q35 := (Tropic.Mag.weak _ _ _ _ _ _ q34 _ _ q16
                                           (Classical.byContradiction q11) q15 q33 :); have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _ q34 q36 q9 _ q35 q37 :); (Tropic.Mag.finish _ _ q38 :)
                                         exact Classical.byContradiction q39)))

lemma gaps_buoy : z.d < z.buoy ∧ (1 ≺ₐ[z.buoy.v] z.bar) := by
  unfold buoy; (set_option backward.isDefEq.respectTransparency false in
                let q2 := z.toSettings
                let q3 := q2.bar
                have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                let q7 := Tropic.Step.two q6
                let q8 := Tropic.Step.one q6
                have q9 := @Iff.mp _ (¬Tropic.Cmp q6 q7 (Scale.v q2.G) q8) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q2))
                have q10 := Tropic.Step.cmp_link q6 (Scale.v q2.sharp) (Scale.v q2.G) q8 (@And.right _ _ (@Settings.on_sharp q2)) (Tropic.Step.cmp_z _ _ _ _ q9)
                have q14 := Tropic.Op.ltNot q6 (Tropic.Step.zero q6) horizonH
                have q16 := fun (q13 : Tropic.Good q6 false false horizonH) => @Iff.mp (0 < horizonH) (¬Tropic.Good q6 true true horizonH) q14 (And.left horizon_inf) (Tropic.Step.of_zero q6 horizonH true q13)
                let q17 := Tropic.Step.cost q6 q3
                have q18 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q17) fun h => q8) (Tropic.fork q6 2 (fun h => q3) fun h => horizonH) }) 1 q8 7 rfl rfl
                have q19 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q18)
                have q21 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) q3 q8) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
                have q22 := Tropic.Step.cmp_link _ q7 _ _ (Tropic.Step.cost_lb q6 q3) (Tropic.Step.cmp_z _ _ _ _ q21)
                have q26 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q17) fun h => q8) (Tropic.fork q6 2 (fun h => q3) fun h => horizonH) }) 0 q17 7 rfl rfl
                have q30 := fun (q20 : Tropic.Cmp q6 q7 q17 q8) => have q23 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 0 q17 7 rfl rfl) _ _ q18 q20 q22 (Tropic.Mag.twoMark q6 (Scale.v q2.u)) :);
                  have q24 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ q19) _ q23 :); have q25 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 0 q17 7 rfl rfl) _ q24 (@Tropic.checked q6 _ _ 7 rfl rfl) :);
                  have q27 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q26 q25) _ (@Tropic.Mag.weak q6 _ _ q7 q3 _ (@Tropic.spot_intro q6 _ 2 q3 7 rfl rfl) q17 _ q26 (Tropic.Step.cost_lb q6 q3) (Tropic.Step.cmp_z _ _ _ _ q21)
                  (Tropic.Mag.twoMark q6 (Scale.v q2.u))) :); have q28 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (Tropic.Mag.ofOne _ _ _ q18)) _ q27 :); have q29 := (Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _
                  (@Tropic.spot_intro q6 _ 2 q3 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))) q10 _ q28 (@Tropic.checked q6 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q29 :)
                have q31 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q17) fun h => q8) (Tropic.fork q6 2 (fun h => q3) fun h => horizonH) }) 2 q3 7 rfl rfl
                have q32 := Tropic.Mag.weak _ _ _ q7 _ _ q26 _ _ q31 (Tropic.Step.cost_ub _ _ q30) q22 (Tropic.Mag.twoMark q6 (Scale.v q2.r))
                have q33 := Tropic.Mag.plus _ _ _ _ q32 _ (@Tropic.Mag.weak q6 _ _ _ q3 _ q31 q8 _ q18 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q21) (@Tropic.Mag.rootMark q6 _))
                have q34 := Tropic.Mag.ofUnit q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q17) fun h => q8) (Tropic.fork q6 2 (fun h => q3) fun h => horizonH) }) (Scale.v q2.r) (Tropic.Pack.swap (Tropic.Pack.spot
                  (Nat.pow 7 1))) q19
                have q35 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 0 _ 7 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q34 _ q33) (@Tropic.checked q6 _ _ 7 rfl rfl)
                have q36 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q17) fun h => q8) (Tropic.fork q6 2 (fun h => q3) fun h => horizonH) }) 3 horizonH 7 rfl rfl
                have q38 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.r) horizonH q8) (@Iff.refl _) (Scale.below q2.r)
                have q39 := Tropic.checked q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q17) fun h => q8) (Tropic.fork q6 2 (fun h => q3) fun h => horizonH) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                  (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) 7 rfl rfl
                have q41 := fun (q4 : ¬BelowHorizon q3) => have q12 := (fun (q11 : ¬Tropic.Cmp q6 q3 horizonH q8) => q4 (@Iff.mpr _ _ (@Iff.refl _) q11) :); have q37 := (Tropic.Mag.weak _ _ _ _ _ _ q36 _ _ q18
                  (Classical.byContradiction q12) q16 q35 :); have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ q36 q38 q10 _ q37 q39 :); (Tropic.Mag.finish _ _ q40 :)
                have q42 := Classical.byContradiction q41
                let q43 := Scale.of q3 q42
                let q44 := Scale.mid (d z) q43
                let q45 := Scale.v q44
                let q47 := Scale.v q43
                let q48 := Tropic.Step.cost q6 q47
                have q49 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                have q50 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q17) (Tropic.fork q6 1 (fun h => q8) fun h => q3)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q47) fun h => q48)
                  (Tropic.fork q6 5 (fun h => 2) fun h => Tropic.Op.sub q6 2 q47)) }) 1 q8 11 rfl rfl
                have q51 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q50)
                have q55 := fun (q53 : Tropic.Good q6 false false q17) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q53)
                have q57 := Tropic.Mag.ofUnit q6 ({ base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q17) (Tropic.fork q6 1 (fun h => q8) fun h => q3)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q47) fun h => q48)
                  (Tropic.fork q6 5 (fun h => 2) fun h => Tropic.Op.sub q6 2 q47)) }) (Scale.v (d z)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q51
                have q59 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q17) (Tropic.fork q6 1 (fun h => q8) fun h => q3)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q47) fun h => q48)
                  (Tropic.fork q6 5 (fun h => 2) fun h => Tropic.Op.sub q6 2 q47)) }) 0 q17 11 rfl rfl
                have q63 := fun (q52 : Tropic.Cmp q6 q7 q17 q8) => have q56 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 0 q17 11 rfl rfl) _ _ q50 q52 q55 (Tropic.Mag.twoMark q6 (Scale.v (d z))) :);
                  have q58 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 0 q17 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q57 _ q56) (@Tropic.checked q6 _ _ 11 rfl rfl) :); have q60 := (Tropic.Mag.plus _ _ _ _
                  (Tropic.Mag.marked _ _ _ _ _ q59 q58) _ (@Tropic.Mag.weak q6 _ _ q7 q3 _ (@Tropic.spot_intro q6 _ 2 q3 11 rfl rfl) q17 _ q59 (Tropic.Step.cost_lb q6 q3) (Tropic.Step.cmp_z _ _ _ _ q21) (Tropic.Mag.twoMark q6 (Scale.v
                  (d z)))) :); have q61 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (Tropic.Mag.ofOne _ _ _ q50)) _ q60 :); have q62 := (Tropic.Mag.forceOut _ _ _ _ _ _ q50 _ _ (@Tropic.spot_intro q6 _ 2 q3 11 rfl rfl)
                  (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@gaps_d z))) q10 _ q61 (@Tropic.checked q6 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q62 :)
                have q64 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q17) (Tropic.fork q6 1 (fun h => q8) fun h => q3)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q47) fun h => q48)
                  (Tropic.fork q6 5 (fun h => 2) fun h => Tropic.Op.sub q6 2 q47)) }) 2 q3 11 rfl rfl
                have q65 := Tropic.Mag.weak _ _ _ q7 _ _ q59 _ _ q64 (Tropic.Step.cost_ub _ _ q63) q55 (Tropic.Mag.twoMark q6 (Scale.v (d z)))
                have q67 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzPlus q6 _ _ (@Tropic.Lin.rscale q6 _ _ _ (@Tropic.spot_intro q6 _ 5 _ 11 rfl rfl) q8 _ q50 1 2 (@Tropic.Op.castRow q6 2)) _ (@Tropic.Lin.radd q6 _ _ _
                  (@Tropic.spot_intro q6 _ 6 _ 11 rfl rfl) q47 _ (@Tropic.spot_intro q6 _ 3 q47 11 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 5 _ 11 rfl rfl) (@Tropic.Op.subRow q6 _ q47)))
                have q68 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q17) (Tropic.fork q6 1 (fun h => q8) fun h => q3)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q47) fun h => q48)
                  (Tropic.fork q6 5 (fun h => 2) fun h => Tropic.Op.sub q6 2 q47)) }) 3 q47 11 rfl rfl
                have q69 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q17) (Tropic.fork q6 1 (fun h => q8) fun h => q3)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q47) fun h => q48)
                  (Tropic.fork q6 5 (fun h => 2) fun h => Tropic.Op.sub q6 2 q47)) }) 6 (Tropic.Op.sub q6 2 q47) 11 rfl rfl
                have q70 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 2 q47)) (Tropic.Op.leSub q6 2 q47) (Scale.two_le q43)
                have q73 := fun (q66 : ¬Tropic.Promo q6 true q8 q47) => have q71 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q68 q66) (Tropic.Pack.swap
                  (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q69 q70) :);
                  (Tropic.Lin.finish q6 ({ base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q17) (Tropic.fork q6 1 (fun h => q8) fun h => q3)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q47) fun h => q48) (Tropic.fork q6 5
                     (fun h => 2) fun h => Tropic.Op.sub q6 2 q47)) }) true q8 true (Tropic.Pack.spot (Nat.pow 11 1)) q50 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 5)) 1)
                     (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                     (Nat.pow 11 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))) (Tropic.Lin.plus _ _ _ _ _ q67 _ q71) 1
                     (@Tropic.checked q6 _ _ 11 rfl rfl) (Tropic.Step.pos_one q6) :)
                have q74 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q73)
                have q79 := fun (q77 : Tropic.Good q6 false false q48) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q77)
                have q88 := fun (q76 : Tropic.Cmp q6 q7 q48 q8) => have q80 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 4 q48 11 rfl rfl) _ _ q50 q76 q79 (Tropic.Mag.twoMark q6 (Scale.v (d z))) :);
                  have q81 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 4 q48 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q57 _ q80) (@Tropic.checked q6 _ _ 11 rfl rfl) :); have q82 := (Tropic.Mag.weak _ _ _ _ _ _ q64 _ _ q50
                  (@And.right _ _ (@Scale.v_of q3 q42)) (Tropic.Step.cmp_z _ _ _ _ q21) q81 :); have q83 := (Tropic.Mag.plus _ _ _ _ q57 _ (Tropic.Mag.plus _ _ _ _ q65 _ q82) :); have q84 := (Tropic.Mag.forceMark _ _ _ _ _ q59 _ q83
                  (@Tropic.checked q6 _ _ 11 rfl rfl) :); have q85 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q59 q84) _ (@Tropic.Mag.weak q6 _ _ q7 q3 _ q64 q17 _ q59 (Tropic.Step.cost_lb q6 q3)
                  (Tropic.Step.cmp_z _ _ _ _ q21) (Tropic.Mag.twoMark q6 (Scale.v (d z)))) :); have q86 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (Tropic.Mag.ofOne _ _ _ q50)) _ q85 :);
                  have q87 := (Tropic.Mag.forceOut _ _ _ _ _ _ q50 _ _ q64 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@gaps_d z))) q10 _ q86 (@Tropic.checked q6 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q87 :)
                have q89 := Tropic.Mag.weak _ _ _ q7 _ _ (@Tropic.spot_intro q6 _ 4 q48 11 rfl rfl) _ _ q68 (Tropic.Step.cost_ub _ _ q88) q79 (Tropic.Mag.twoMark q6 (Scale.v (d z)))
                have q98 := fun (q46 : Tropic.Cmp q6 (Scale.v (d z)) q47 q8) => have q75 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 3 q47 11 rfl rfl) _ _ q50 q46 (Tropic.Step.cmp_link _ q7 _ _ q74 q10) (Tropic.Mag.rootMark q6
                  (Scale.v (d z))) :); have q90 := (Tropic.Mag.plus _ _ _ _ q57 _ (Tropic.Mag.plus _ _ _ _ q75 _ q89) :); have q91 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 4 q48 11 rfl rfl) _ q90
                  (@Tropic.checked q6 _ _ 11 rfl rfl) :); have q92 := (Tropic.Mag.weak _ _ _ _ _ _ q64 _ _ q50 (@And.right _ _ (@Scale.v_of q3 q42)) (Tropic.Step.cmp_z _ _ _ _ q21) q91 :); have q93 := (Tropic.Mag.plus _ _ _ _ q65 _ q92 :);
                  have q94 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 0 q17 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q57 _ q93) (@Tropic.checked q6 _ _ 11 rfl rfl) :); have q95 := (Tropic.Mag.plus _ _ _ _
                  (Tropic.Mag.marked _ _ _ _ _ q59 q94) _ (@Tropic.Mag.weak q6 _ _ q7 q3 _ q64 q17 _ q59 (Tropic.Step.cost_lb q6 q3) (Tropic.Step.cmp_z _ _ _ _ q21) (Tropic.Mag.twoMark q6 (Scale.v (d z)))) :);
                  have q96 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 1 q8 11 rfl rfl))) _ q95 :); have q97 := (Tropic.Mag.forceOut _ _ _ _ _ _
                  (@Tropic.spot_intro q6 _ 1 q8 11 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 2 q3 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@gaps_d z))) q10 _ q96 (@Tropic.checked q6 _ _ 11 rfl rfl) :);
                  (Tropic.Mag.finish _ _ q97 :)
                have q99 := @Iff.mpr _ (¬Tropic.Cmp q6 (Scale.v (d z)) q47 q8) (Iff.refl (¬Grow (Scale.v (d z)) q47 1)) q98
                have q100 := And.left (Tropic.Op.impApp _ _ (@gaps_mid (d z) q43) q99)
                have q101 := @Iff.mp _ (¬Tropic.Cmp q6 q45 q47 q8) (@Iff.refl _) q100
                have q111 := fun (q1 : ¬(d z < q44 ∧ Much q45 1 q3)) => have q104 := (fun (q102 : ¬Tropic.Cmp q6 q45 q3 q8) => q1 (@And.intro _ _ (@And.right _ _ (Tropic.Op.impApp _ _ (@gaps_mid (d z) q43) q99)) (@Iff.mpr _ _
                  (@Iff.refl _) q102)) :); have q105 := (Tropic.Mag.weak _ _ _ _ _ _ q64 _ _ q50 (Classical.byContradiction q104) (Tropic.Step.cmp_z _ _ _ _ q21) (Tropic.Mag.rootMark q6 q45) :); have q106 := (Tropic.Mag.plus _ _ _ _ q105 _
                  (@Tropic.Mag.weak q6 _ q45 q7 q17 _ q59 q3 _ q64 (Tropic.Step.cost_ub _ _ q63) q55 (@Tropic.Mag.twoMark q6 q45)) :); have q107 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q45 _ q51) _ q106 :);
                  have q108 := (Tropic.Mag.forceMark _ _ _ _ _ q59 _ q107 (@Tropic.checked q6 _ _ 11 rfl rfl) :); have q109 := (Tropic.Mag.weak _ _ _ _ _ _ q68 _ _ q50 (@And.left _ _ (@Scale.v_of q3 q42))
                  (Tropic.Step.cmp_link _ q7 _ _ q74 q10) q108 :); have q110 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 1 q8 11 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 3 _ 11 rfl rfl) q101 q10 _ q109
                  (@Tropic.checked q6 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q110 :)
                exact Classical.byContradiction q111)

def Light (a : Mode) := z.buoy.Mod (z.load a.shift)

def stow (a : Mode) := if |z.load a.shift| ≤ z.buoy.v then a else Mode.canon

lemma light_stow (a : Mode) : z.Light (z.stow a) := by
  unfold stow; split <;> (first
                          | (set_option backward.isDefEq.respectTransparency false in
                             rename_i qi1
                             have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                             let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                             let q4 := Tropic.Step.two q3
                             have q5 := @Iff.mp _ (¬Tropic.Cmp q3 q4 (Scale.v z.G) (Tropic.Step.one q3)) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                             have q6 := Tropic.Step.cmp_link q3 (Scale.v z.sharp) (Scale.v z.G) (Tropic.Step.one q3) (@And.right _ _ (@And.right _ _ (@Settings.on_G _))) (Tropic.Step.cmp_z _ _ _ _ q5)
                             let q7 : (Hy ℝ) := hintCast (Mode.shift a) / hnatCast z.n
                             let q8 := Tropic.Op.sub q3 |load z (Mode.shift a)| (Tropic.Op.neg q3 q7)
                             let q9 := Tropic.Op.sub q3 |load z (Mode.shift a)| q7
                             let q10 : (Tropic.Basis q3) := { base := 23, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => q7) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3 (Scale.v
                                                                (buoy z))) (Tropic.fork q3 3 (fun h => Scale.v (buoy z)) fun h => q8))) (Tropic.fork q3 6 (Tropic.fork q3 5 (fun h => Tropic.Op.neg q3 q7) fun h => Tropic.Step.zero q3)
                               (Tropic.fork q3 7 (fun h => q9) (Tropic.fork q3 8 (fun h => |load z (Mode.shift a)|) fun h => Tropic.Op.sub q3 |load z (Mode.shift a)| (Scale.v (buoy z))))) }
                             have q11 := Tropic.spot_intro q3 q10 0 (Tropic.Step.one q3) 23 rfl rfl
                             have q12 := Tropic.Mag.ofUnit _ _ (Scale.v (buoy z)) _ (Tropic.Mag.ofOne _ _ _ q11)
                             have q13 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q3 q10 2 _ 23 rfl rfl) (Tropic.Mag.rootMark q3 (Scale.v (buoy z)))
                             have q14 := Tropic.spot_intro q3 q10 3 (Scale.v (buoy z)) 23 rfl rfl
                             have q15 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v (d z)) (Scale.v (buoy z)) (Tropic.Step.one q3)) (@Iff.refl _) (@And.left _ _ (@gaps_buoy z))
                             have q16 := Tropic.Mag.weak _ _ _ q4 _ _ q14 _ _ (@Tropic.spot_intro q3 q10 2 _ 23 rfl rfl) (Tropic.Step.cost_lb q3 (Scale.v (buoy z))) (Tropic.Step.cmp_z _ _ _ _ q15) (Tropic.Mag.twoMark q3 (Scale.v (buoy z)))
                             have q18 := Tropic.spot_intro q3 q10 8 (|load z (Mode.shift a)|) 23 rfl rfl
                             have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q10 7 q9 23 rfl rfl) _ _ (Tropic.spot_intro q3 q10 1 q7 23 rfl rfl) _ _ q18 (Tropic.Op.subRow q3 (|load z (Mode.shift a)|) q7)
                             have q20 := Tropic.Lin.rzPlus _ _ _ q19 _ (@Tropic.Lin.rzNeg q3 q10 _ (@Tropic.Lin.radd q3 q10 q8 _ (Tropic.spot_intro q3 q10 4 q8 23 rfl rfl) _ _ (@Tropic.spot_intro q3 q10 5 _ 23 rfl rfl) _ _ q18
                               (@Tropic.Op.subRow q3 _ _)))
                             have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q3 q10 _ _ (@Tropic.spot_intro q3 q10 5 _ 23 rfl rfl) q7 _ (Tropic.spot_intro q3 q10 1 q7 23 rfl rfl) _ _ (@Tropic.spot_intro q3 q10 6 _ 23 rfl rfl)
                               (@Tropic.Op.negRow q3 q7)) _ q20
                             have q22 := Tropic.spot_intro q3 q10 6 (Tropic.Step.zero q3) 23 rfl rfl
                             have q23 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q7 _ q21) (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Lin.ofGood _ _ false q7 false _ _ q22 rfl)
                             have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q10 _ (@Tropic.Lin.radd q3 q10 q8 _ (Tropic.spot_intro q3 q10 4 q8 23 rfl rfl) _ _ (@Tropic.spot_intro q3 q10 5 _ 23 rfl rfl) _ _ q18
                               (@Tropic.Op.subRow q3 _ _))) _ (@Tropic.Lin.rzTimes q3 q10 _ (@Tropic.Lin.radd q3 q10 _ _ (@Tropic.spot_intro q3 q10 9 _ 23 rfl rfl) _ _ q14 _ _ q18 (@Tropic.Op.subRow q3 _ _)) 2)
                             have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q3 q10 _ (@Tropic.Lin.radd q3 q10 _ _ (@Tropic.spot_intro q3 q10 5 _ 23 rfl rfl) q7 _ (Tropic.spot_intro q3 q10 1 q7 23 rfl rfl) _ _ q22
                               (@Tropic.Op.negRow q3 q7)) _ (@Tropic.Lin.rzNeg q3 q10 _ q19)) _ q28
                             have q30 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q3)
                             have q31 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ q22 (Tropic.Step.of_zero _ _ false q30)
                             have q32 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q29) (Tropic.Pack.spot (Nat.pow 23 6)) q31
                             have q34 := Tropic.Lin.ofGood _ _ true q9 false _ _ (Tropic.spot_intro q3 q10 4 q8 23 rfl rfl) (@Tropic.Op.maxY q3 q7 _)
                             have q35 := Tropic.spot_intro q3 q10 9 (Tropic.Op.sub q3 |load z (Mode.shift a)| (Scale.v (buoy z))) 23 rfl rfl
                             have q36 := Tropic.Op.leSub q3 (|load z (Mode.shift a)|) (Scale.v (buoy z))
                             have q37 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 |load z (Mode.shift a)| (Scale.v (buoy z)))) q36 qi1
                             have q38 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q35 q37) 2
                             have q39 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 4)) q34 _ q38
                             have q60 := Tropic.Lin.ofGood _ _ true q8 false _ _ (Tropic.spot_intro q3 q10 7 q9 23 rfl rfl) (@Tropic.Op.maxX q3 q7 _)
                             have q61 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) (@Tropic.Lin.ofGood q3 q10 _ q8 _ _ _ q35 q37) 2
                             have q62 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 7)) q60 _ q61
                             have q63 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ q22 (Tropic.Step.of_zero _ _ false q30)
                             have q64 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q3 q10 _ q8 _ q29) (Tropic.Pack.spot (Nat.pow 23 6)) q63
                             have q77 := Tropic.checked q3 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                               (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))))
                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.swap
                               (Tropic.Pack.spot (Nat.pow 23 4)))))))) 23 rfl rfl
                             have q79 := fun (q1 : ¬Light z a) => have q25 := (Tropic.Step.cmp_z q3 (Scale.v (buoy z)) q7 (Tropic.Step.one q3) q1 :); have q51 := (fun (q24 : Tropic.Cmp q3 q4 q7 q9) =>
                               have q26 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q10 1 q7 23 rfl rfl) _ _ (Tropic.spot_intro q3 q10 7 q9 23 rfl rfl) q24 q25 (Tropic.Mag.twoMark q3 (Scale.v (buoy z))) :); have q43 := (fun
                               (q41 : Tropic.Good q3 true true q9) => have q42 := (Tropic.Step.sign_zero _ q9 (@Tropic.Op.maxX q3 q7 _) q41 :); (Tropic.Step.cmp_link _ _ _ _ q24 q25 q42 :) :); have q45 := (fun
                               (q27 : ¬Tropic.Promo q3 true q9 (Scale.v (buoy z))) => have q33 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q14 q27) 2 :);
                               have q40 := (Tropic.Lin.plus _ _ _ _ _ q32 _ (Tropic.Lin.plus _ _ _ _ _ q33 _ q39) :); (Tropic.Lin.finish q3 q10 true q9 true (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.spot_intro q3 q10 7 q9 23 rfl rfl)
                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap
                               (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 23 8)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 23 8))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) 2)))
                               (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.times
                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) 2)))) q40 0 (@Tropic.checked q3 q10 _ 23 rfl rfl) q43 :) :); have q46 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q45) :);
                               have q47 := (Tropic.Mag.weak _ _ _ q4 _ _ (Tropic.spot_intro q3 q10 7 q9 23 rfl rfl) _ _ q14 q46 (Tropic.Step.cmp_link _ _ _ _ q24 q25) (Tropic.Mag.twoMark q3 (Scale.v (buoy z))) :);
                               have q48 := (Tropic.Mag.plus _ _ _ _ q16 _ (Tropic.Mag.plus _ _ _ _ q26 _ q47) :); have q49 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q12 _ q13) _ q48 :);
                               have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ (Tropic.spot_intro q3 q10 1 q7 23 rfl rfl) q1 q6 _ q49 (@Tropic.checked q3 q10 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q50 :) :);
                               have q52 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q3 q10 7 q9 23 rfl rfl) q51 :); have q56 := (fun (q17 : ¬Tropic.Cmp q3 q4 q7 q8) => have q53 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                               (Tropic.spot_intro q3 q10 4 q8 23 rfl rfl) q17 :); have q54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) q52 (Tropic.Pack.spot (Nat.pow 23 4)) q53 :);
                               (Tropic.Lin.finish q3 q10 false q7 false (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.spot_intro q3 q10 1 q7 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                               (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                               (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4))
                               (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))))) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))
                               (Tropic.Pack.spot (Nat.pow 23 4)))) (Tropic.Lin.plus _ _ _ _ _ q23 _ q54) 1 (@Tropic.checked q3 q10 _ 23 rfl rfl) q25 :) :); have q57 := (Tropic.Mag.weak _ _ _ _ _ _
                               (Tropic.spot_intro q3 q10 1 q7 23 rfl rfl) _ _ (Tropic.spot_intro q3 q10 4 q8 23 rfl rfl) (Classical.byContradiction q56) q25 (Tropic.Mag.twoMark q3 (Scale.v (buoy z))) :); have q69 := (fun
                               (q66 : Tropic.Good q3 true true q8) => have q67 := (Tropic.Step.sign_zero _ q8 (@Tropic.Op.maxY q3 q7 _) q66 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q56) q25 q67 :) :); have q71 := (fun
                               (q58 : ¬Tropic.Promo q3 true q8 (Scale.v (buoy z))) => have q59 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q14 q58) 2 :);
                               have q65 := (Tropic.Lin.plus _ _ _ _ _ q64 _ (Tropic.Lin.plus _ _ _ _ _ q59 _ q62) :); (Tropic.Lin.finish q3 q10 true q8 true (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.spot_intro q3 q10 4 q8 23 rfl rfl)
                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap
                               (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 23 8)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 23 8))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) 2)))
                               (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.times
                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) 2)))) q65 0 (@Tropic.checked q3 q10 _ 23 rfl rfl) q69 :) :); have q72 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q71) :);
                               have q73 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q56) q25 :); have q74 := (Tropic.Mag.weak _ _ _ q4 _ _ (Tropic.spot_intro q3 q10 4 q8 23 rfl rfl) _ _ q14 q72 q73 (Tropic.Mag.twoMark q3
                               (Scale.v (buoy z))) :); have q75 := (Tropic.Mag.plus _ _ _ _ q16 _ (Tropic.Mag.plus _ _ _ _ q57 _ q74) :); have q76 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q12 _ q13) _ q75 :);
                               have q78 := (Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ (Tropic.spot_intro q3 q10 1 q7 23 rfl rfl) q1 q6 _ q76 q77 :); (Tropic.Mag.finish _ _ q78 :)
                             exact Classical.byContradiction q79)
                          | (set_option backward.isDefEq.respectTransparency false in
                             have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                             let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                             have q6 := fun (q2 : ¬Tropic.Cmp q4 (Scale.v (buoy z)) (hintCast (Mode.shift Mode.canon) / hnatCast z.n) (Tropic.Step.one q4)) => Tropic.Step.cmp_z _ _ _ _ q2 (@Tropic.Step.prod_left q4 _ _ _
                               (@Tropic.Op.divRow q4 _ _) cast_shift_canon)
                             have q7 := fun (q1 : ¬Light z Mode.canon) => q1 (Classical.byContradiction q6)
                             exact Classical.byContradiction q7))

lemma stow_valid {a} (ha : z.Valid a) : z.stow a = a := if_pos (by (set_option backward.isDefEq.respectTransparency false in
                                                                    let q2 := |load z (Mode.shift a)|
                                                                    let q3 := Scale.v (buoy z)
                                                                    have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                    let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                    let q6 := Tropic.Step.one q5
                                                                    have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v z.h) (Scale.v z.G) q6) (@Iff.refl _) (@And.left _ _ (@Settings.on_h _))
                                                                    have q8 := Tropic.Step.cmp_link q5 (Scale.v z.sharp) (Scale.v z.G) q6 (@And.right _ _ (@And.right _ _ (@Settings.on_G _))) (Tropic.Step.cmp_z _ _ _ _ q7)
                                                                    let q10 : (Hy ℝ) := hintCast (Mode.shift a) / hnatCast z.n
                                                                    let q11 := Tropic.Op.sub q5 q2 q10
                                                                    have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                    let q13 := Tropic.Op.sub q5 2 q3
                                                                    let q14 := Tropic.Op.neg q5 q10
                                                                    let q15 : (Tropic.Basis q5) := { base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q3) (Tropic.fork q5 2 (fun h => q10)
                                                                                                       (Tropic.fork q5 3 (fun h => q13) fun h => q11))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => q14) (Tropic.fork q5 6 (fun h =>
                                                                      Tropic.Step.zero q5) fun h => q2)) (Tropic.fork q5 8 (fun h => Tropic.Op.sub q5 q2 q14) (Tropic.fork q5 9 (fun h => Tropic.Op.sub q5 q2 q3) fun h => 2))) }
                                                                    have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q15 4 q11 19 rfl rfl) _ _ (Tropic.spot_intro q5 q15 2 q10 19 rfl rfl) _ _
                                                                      (Tropic.spot_intro q5 q15 7 q2 19 rfl rfl) (Tropic.Op.subRow q5 q2 q10)
                                                                    have q17 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q5 q15 8 _ 19 rfl rfl) _ _ (Tropic.spot_intro q5 q15 5 q14 19 rfl rfl) _ _
                                                                      (Tropic.spot_intro q5 q15 7 q2 19 rfl rfl) (Tropic.Op.subRow q5 q2 q14)
                                                                    have q18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q16) _ q17
                                                                    have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 5 _ 19 rfl rfl) q10 _
                                                                      (@Tropic.spot_intro q5 _ 2 q10 19 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 6 _ 19 rfl rfl) (@Tropic.Op.negRow q5 q10))) _ q18
                                                                    have q20 := Tropic.spot_intro q5 q15 6 (Tropic.Step.zero q5) 19 rfl rfl
                                                                    have q21 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q5)
                                                                    have q22 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ q20 (Tropic.Step.of_zero _ _ true q21)
                                                                    have q23 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q19) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) q22
                                                                    let q27 := Tropic.Step.two q5
                                                                    have q28 := Tropic.Lin.rzPlus _ _ _ q16 _ (@Tropic.Lin.rzNeg q5 q15 _ (@Tropic.Lin.radd q5 q15 _ _ (@Tropic.spot_intro q5 q15 9 _ 19 rfl rfl) q3 _
                                                                      (@Tropic.spot_intro q5 q15 1 q3 19 rfl rfl) q2 _ (Tropic.spot_intro q5 q15 7 q2 19 rfl rfl) (@Tropic.Op.subRow q5 q2 q3)))
                                                                    have q29 := Tropic.Lin.rzPlus _ _ _ q28 _ (@Tropic.Lin.rzPlus q5 q15 _ (@Tropic.Lin.rscale q5 q15 _ _ (@Tropic.spot_intro q5 q15 10 _ 19 rfl rfl) q6 _
                                                                      (@Tropic.spot_intro q5 q15 0 q6 19 rfl rfl) 1 2 (@Tropic.Op.castRow q5 2)) _ (@Tropic.Lin.radd q5 q15 q13 _ (Tropic.spot_intro q5 q15 3 q13 19 rfl rfl) q3 _
                                                                      (@Tropic.spot_intro q5 q15 1 q3 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q15 10 _ 19 rfl rfl) (@Tropic.Op.subRow q5 _ q3)))
                                                                    have q32 := fun (q30 : ¬Tropic.Good q5 true false q6) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q30)
                                                                    have q33 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q5 q15 0 q6 19 rfl rfl) (Classical.byContradiction q32)
                                                                    have q34 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 0)) q33 2
                                                                    have q35 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q29) _ q34
                                                                    have q38 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q15 _ (@Tropic.Lin.rscale q5 q15 _ _ (@Tropic.spot_intro q5 q15 10 _ 19 rfl rfl) q6 _
                                                                      (Tropic.spot_intro q5 q15 0 q6 19 rfl rfl) 1 2 (@Tropic.Op.castRow q5 2))) _ (@Tropic.Lin.rzNeg q5 q15 _ (@Tropic.Lin.radd q5 q15 q13 _
                                                                      (Tropic.spot_intro q5 q15 3 q13 19 rfl rfl) q3 _ (Tropic.spot_intro q5 q15 1 q3 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q15 10 _ 19 rfl rfl) (@Tropic.Op.subRow q5 _ q3)))
                                                                    have q40 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v (d z)) q3 q6) (@Iff.refl _) (@And.left _ _ (@gaps_buoy z))
                                                                    have q43 := fun (q39 : Tropic.Cmp q5 q27 q3 q6) => have q41 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 1 q3 19 rfl rfl) _ _
                                                                      (Tropic.spot_intro q5 q15 0 q6 19 rfl rfl) q39 (Tropic.Step.cmp_z _ _ _ _ q40) (Tropic.Mag.twoMark q5 (Scale.v (d z))) :); have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                      (Tropic.spot_intro q5 q15 0 q6 19 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q3 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@gaps_buoy z))) q8 _ q41
                                                                      (@Tropic.checked q5 q15 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q42 :)
                                                                    have q44 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q15 0 q6 19 rfl rfl) q43
                                                                    have q45 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) q44 2
                                                                    have q50 := fun (q37 : ¬Tropic.Cmp q5 q27 q3 q13) => have q46 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q15 3 q13 19 rfl rfl) q37 :);
                                                                      have q47 := (Tropic.Lin.plus _ _ _ _ _ q45 (Tropic.Pack.spot (Nat.pow 19 3)) q46 :); have q48 := (Tropic.Lin.plus _ _ _ _ _
                                                                      (Tropic.Lin.ofZero _ _ false q3 _ q38) _ q47 :); (Tropic.Lin.finish q5 q15 false q3 true (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q5 q15 1 q3 19 rfl rfl)
                                                                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                                          (Nat.pow 19 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 0)) 2)))) (Tropic.Pack.swap
                                                                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 1)))
                                                                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                                                                                                          (Tropic.Pack.spot (Nat.pow 19 0))) 2) (Tropic.Pack.spot (Nat.pow 19 3)))) q48 0 (@Tropic.checked q5 q15 _ 19 rfl rfl)
                                                                                                                          (Tropic.Step.cmp_z _ _ _ _ q40) :)
                                                                    have q51 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q50) (Tropic.Step.cmp_z _ _ _ _ q40)
                                                                    have q56 := fun (q36 : Tropic.Promo q5 true q13 q10) => have q52 := (Tropic.Step.cmp_link _ q27 _ _ (Tropic.Step.promo_cmp _ _ _ _ q36) q51 :);
                                                                      have q53 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 2 q10 19 rfl rfl) _ _ (Tropic.spot_intro q5 q15 0 q6 19 rfl rfl) ha q52 (Tropic.Mag.rootMark q5
                                                                      (Scale.v (d z))) :); have q54 := (Tropic.Mag.plus _ _ _ _ q53 _ (@Tropic.Mag.plus q5 q15 _ _ (@Tropic.Mag.weak q5 q15 _ q27 q3 _
                                                                      (Tropic.spot_intro q5 q15 1 q3 19 rfl rfl) q13 _ (Tropic.spot_intro q5 q15 3 q13 19 rfl rfl) (Classical.byContradiction q50) (Tropic.Step.cmp_z _ _ _ _ q40)
                                                                      (Tropic.Mag.twoMark q5 (Scale.v (d z)))) _ (@Tropic.Mag.weak q5 q15 _ q27 q13 _ (Tropic.spot_intro q5 q15 3 q13 19 rfl rfl) q10 _
                                                                      (Tropic.spot_intro q5 q15 2 q10 19 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q36) q51 (Tropic.Mag.twoMark q5 (Scale.v (d z))))) :);
                                                                      have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 0 q6 19 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q3 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                      (@And.left _ _ (@gaps_buoy z))) q8 _ q54 (@Tropic.checked q5 q15 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q55 :)
                                                                    have q57 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q15 2 q10 19 rfl rfl) q56
                                                                    have q68 := fun (q65 : Tropic.Good q5 true false q13) => have q66 := (Tropic.Step.sign_zero _ _ q65 (@Iff.mp _ _ (@Tropic.Op.leSub q5 _ q3) (@Scale.two_le _)) :);
                                                                      (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q50) (Tropic.Step.cmp_z _ _ _ _ q40) q66 :)
                                                                    have q83 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 1 q3 19 rfl rfl) _ _ (Tropic.spot_intro q5 q15 3 q13 19 rfl rfl) (Classical.byContradiction q50)
                                                                      (Tropic.Step.cmp_z _ _ _ _ q40) (Tropic.Mag.twoMark q5 (Scale.v (d z)))
                                                                    have q85 := Tropic.checked q5 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))))
                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus
                                                                      (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4))
                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                      (Nat.pow 19 4))))))) 19 rfl rfl
                                                                    have q87 := fun (q1 : ¬q2 ≤ q3) => have q61 := (fun (q59 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 q2 q3)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q2 q3)
                                                                      (@Tropic.Step.sign_cover q5 _ q59)) :); have q62 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ (@Tropic.spot_intro q5 q15 9 _ 19 rfl rfl) (Classical.byContradiction q61) :);
                                                                      have q70 := (fun (q26 : ¬Tropic.Cmp q5 q27 q13 q11) => have q58 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q15 4 q11 19 rfl rfl) q26 :);
                                                                      have q63 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) q58 (Tropic.Pack.spot (Nat.pow 19 9)) q62 :);
                                                                      have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) q57 _ q63 :); (Tropic.Lin.finish q5 q15 true q13 false (Tropic.Pack.spot
                                                                      (Nat.pow 19 3)) (Tropic.spot_intro q5 q15 3 q13 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                      (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))))) (Tropic.Pack.plus
                                                                      (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 0)) 2))) (Tropic.Pack.plus
                                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10)))))) (Tropic.Pack.times
                                                                      (Tropic.Pack.spot (Nat.pow 19 0)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                      (Nat.pow 19 4))) (Tropic.Pack.spot (Nat.pow 19 9))))) (Tropic.Lin.plus _ _ _ _ _ q35 _ q64) 0 (@Tropic.checked q5 q15 _ 19 rfl rfl) q68 :) :);
                                                                      have q71 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q70) q51 :); have q72 := (Tropic.Step.of_zero _ (Tropic.Op.sub q5 q2 q14) true
                                                                      (Tropic.Op.maxComp q5 q10 q14 q71) :); have q73 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _ (@Tropic.spot_intro q5 q15 8 _ 19 rfl rfl) q72 :); have q78 := (fun
                                                                      (q75 : Tropic.Good q5 true true q11) => have q76 := (Tropic.Step.sign_zero _ q11 (Tropic.Op.maxX q5 q10 q14) q75 :); (Tropic.Step.cmp_link _ _ _ _
                                                                      (Classical.byContradiction q70) q51 q76 :) :); have q80 := (fun (q9 : ¬Tropic.Promo q5 false q11 q10) => have q24 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                      (Tropic.spot_intro q5 q15 2 q10 19 rfl rfl) q9 :); have q25 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 2)) q24 2 :);
                                                                      have q74 := (Tropic.Lin.plus _ _ _ _ _ q25 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) q73 :); (Tropic.Lin.finish q5 q15 true q11 true (Tropic.Pack.spot
                                                                      (Nat.pow 19 4)) (@Tropic.spot_intro q5 _ 4 q11 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                      (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))))
                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))))
                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 2)) 2) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                      (Nat.pow 19 8))))) (Tropic.Lin.plus _ _ _ _ _ q23 _ q74) 0 (@Tropic.checked q5 q15 _ 19 rfl rfl) q78 :) :); have q81 := (Tropic.Step.promo_cmp _ _ _ _
                                                                      (Classical.byContradiction q80) :); have q82 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 2 q10 19 rfl rfl) _ _ (Tropic.spot_intro q5 q15 0 q6 19 rfl rfl) ha
                                                                      (Tropic.Step.cmp_link _ q27 _ _ q81 q71) (Tropic.Mag.rootMark q5 (Scale.v (d z))) :); have q84 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q82 _ q83) _
                                                                      (@Tropic.Mag.plus q5 q15 _ _ (@Tropic.Mag.weak q5 q15 _ q27 q13 _ (Tropic.spot_intro q5 q15 3 q13 19 rfl rfl) q11 _ (Tropic.spot_intro q5 q15 4 q11 19 rfl rfl)
                                                                      (Classical.byContradiction q70) q51 (Tropic.Mag.twoMark q5 (Scale.v (d z)))) _ (@Tropic.Mag.weak q5 q15 _ q27 q11 _ (Tropic.spot_intro q5 q15 4 q11 19 rfl rfl) q10 _
                                                                      (Tropic.spot_intro q5 q15 2 q10 19 rfl rfl) q81 q71 (Tropic.Mag.twoMark q5 (Scale.v (d z))))) :); have q86 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                      (Tropic.spot_intro q5 q15 0 q6 19 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q3 19 rfl rfl) q40 q8 _ q84 q85 :); (Tropic.Mag.finish _ _ q86 :)
                                                                    exact Classical.byContradiction q87))

lemma load_sub_cast (x y : ℤˢ) :
    ((x-y : ℤˢ) : ℝˢ) = x - y := by (suffices q0 : ∀ (x y : ℤ), Int.cast (x - y) = HSub.hSub (α := ℝ) (Int.cast x) (Int.cast y) from (by
                                        set_option backward.isDefEq.respectTransparency false in
                                        have q11 := @instSubHy._proof_1 ℝ Real.instSub (hintCast x) (hintCast y)
                                        have q25 := fun (q1 : ShelfModel.Stage) => have q23 := (fun (q2 : ShelfModel.Sample → ℤ) (q3 : Rep q1 x q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ x _ q2
                                          (@Transfer.Prog.models_empty q1) q3 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast x) _ q6 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                          (fixed ℝ) _ (hintCast x) _ (fun i => Int.cast (q2 i)) (@Transfer.Prog.models_empty q1) q12 :); have q21 := (fun (q4 : ShelfModel.Sample → ℤ) (q5 : Rep q1 y q4) =>
                                          have q7 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ y _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℤ Int.instSub x y) _ q7 :);
                                          have q9 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (x - y) _ (fun i => q2 i - q4 i) (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _
                                          (@hintCast._proof_1 ℝ Real.instIntCast (x - y)) _ q9 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ y _ q4 (@Transfer.Prog.models_empty q1) q5 :);
                                          have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast y) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hintCast y) _ (fun i => Int.cast
                                          (q4 i)) q13 q15 :); have q17 := (Transfer.tr_eq _ _ (hintCast (x - y)) _ _ _ q10 (Transfer.Prog.rep_read _ _ _ _ _ q11 _ q16) :); have q19 := (fun (q18 : ShelfModel.Sample) => q0 (q2 q18)
                                          (q4 q18) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q17 q19) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q21 :) :);
                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q23 :)
                                        exact Transfer.doneClose _ _ q25); clear x y; intro x y); simp

variable [PrismAPI] {p : HPrime}

def drag (s) (p) (a) := z.debt (z.plain (p := p) s) (z.berth s a)

lemma drag_sub (s) (p) (a b) :
    z.drag s p b - z.drag s p a = z.debt (z.berth (p := p) s a) (z.berth s b) :=
  (sub_eq_of_eq_add' (z.debt_add (z.link_room ..) (z.link_berth ..)).symm)


lemma drag_mono {s a b} (h : z.berth (p := p) s a ≤ z.berth s b) :
    z.drag s p a ≤ z.drag s p b := by
  rw [←sub_nonneg,drag_sub]; exact z.debt_nonneg h

lemma drag_canon (s p) : z.drag s p .canon = 0 := z.debt_self _

variable {s : Slot} (hp : z.Has p) (hs : z.Live s)

include hp hs

lemma drag_twist (a) {e} (me : z.G.Mod (z.load e)) :
    z.drag s p a - z.drag s p (a.twist e) =ₐ[z.G.v] z.fare p e * s.nu := by
  rw [drag_sub,berth_twist]
  exact z.debt_ballast hp hs me a

set_option maxHeartbeats 4000000 in
lemma mod_drag {a} (h : z.Light a) : z.G.Mod (z.drag s p a) := by
  have aux {e} (m : z.G.Mod (z.load e)) : z.G.Mod (z.drag s p (Mode.canon.twist e)) := by
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := z.toSettings
     let q3 := drag z s p (Mode.twist Mode.canon e)
     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
     let q6 := Scale.v q2.u
     let q7 := Tropic.Step.one q5
     have q8 := @Iff.mp _ (¬Tropic.Cmp q5 q6 q2.bar q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
     let q9 := Scale.v q2.r
     have q10 := Tropic.Step.cmp_link q5 q9 q2.bar q7 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q8)
     let q12 := Tropic.Step.two q5
     let q13 := hintCast e * HPrime.log p
     let q14 : (Hy ℝ) := hnatCast q2.n
     let q15 := HB.ell (Slot.I s)
     let q16 := Slot.t s * Slot.ell s
     let q17 := (Slot.a s)⁻¹
     let q18 := Slot.mu s / Slot.a s
     let q19 := slotCap z
     let q20 := Scale.v q2.G
     have q21 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q22 := Tropic.Op.inv q5 2
     let q23 := Tropic.Op.sub q5 (Slot.nu s) q18
     let q24 := HB.b (Slot.I s)
     let q25 := HB.a (Slot.I s)
     let q26 : (Tropic.Basis q5) := { base := 45, env := Tropic.fork q5 20 (Tropic.fork q5 9 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q3) (Tropic.fork q5 2 (fun h =>
                                        drag z s p Mode.canon - q3 - fare z p e * Slot.nu s) (Tropic.fork q5 3 (fun h => drag z s p Mode.canon - q3) fun h => drag z s p Mode.canon))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h =>
                                        fare z p e * Slot.nu s) fun h => hintCast e) (Tropic.fork q5 7 (fun h => HPrime.log p) (Tropic.fork q5 8 (fun h => q13) fun h => Tropic.Op.inv q5 q14)))) (Tropic.fork q5 14 (Tropic.fork q5 11
                                        (Tropic.fork q5 10 (fun h => q13 / q14) fun h => Slot.nu s) (Tropic.fork q5 12 (fun h => hintCast e / q14) (Tropic.fork q5 13 (fun h => Slot.t s) fun h => q15))) (Tropic.fork q5 17 (Tropic.fork q5 15
                                        (fun h => q16) (Tropic.fork q5 16 (fun h => q17) fun h => q18)) (Tropic.fork q5 18 (fun h => Tropic.Step.cost q5 q19) (Tropic.fork q5 19 (fun h => q19) fun h => floorWide z))))) (Tropic.fork q5 31
       (Tropic.fork q5 25 (Tropic.fork q5 22 (Tropic.fork q5 21 (fun h => Tropic.Step.cost q5 (floorWide z)) fun h => Scale.v (d z)) (Tropic.fork q5 23 (fun h => Tropic.Step.cost q5 (Scale.v (d z))) (Tropic.fork q5 24 (fun h => Scale.v
       (buoy z)) fun h => Tropic.Step.cost q5 (Scale.v (buoy z))))) (Tropic.fork q5 28 (Tropic.fork q5 26 (fun h => q2.bar) (Tropic.fork q5 27 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q5 (Scale.v q2.h))) (Tropic.fork q5 29
       (fun h => q20) (Tropic.fork q5 30 (fun h => Tropic.Step.cost q5 q20) fun h => 1 / 2)))) (Tropic.fork q5 36 (Tropic.fork q5 33 (Tropic.fork q5 32 (fun h => q22) fun h => Tropic.Op.sub q5 (1 / 2) (HPrime.log p)) (Tropic.fork q5 34
       (fun h => Tropic.Op.sub q5 q17 q19) (Tropic.fork q5 35 (fun h => Tropic.Op.sub q5 (Slot.t s) q19) fun h => Tropic.Op.sub q5 q7 q15))) (Tropic.fork q5 39 (Tropic.fork q5 37 (fun h => q23) (Tropic.fork q5 38 (fun h => Tropic.Op.sub q5
       (Slot.mu s / Slot.b s) (Slot.nu s)) fun h => Slot.mu s / Slot.b s)) (Tropic.fork q5 40 (fun h => Tropic.Op.sub q5 q24 q25) (Tropic.fork q5 41 (fun h => q25) fun h => q24))))) }
     have q27 := Tropic.spot_intro q5 q26 3 (drag z s p Mode.canon - q3) 45 rfl rfl
     have q28 := Tropic.spot_intro q5 q26 4 (drag z s p Mode.canon) 45 rfl rfl
     have q29 := Tropic.Lin.radd _ _ _ _ q27 _ _ (Tropic.spot_intro q5 q26 1 q3 45 rfl rfl) _ _ q28 (Tropic.Op.subRow q5 (drag z s p Mode.canon) q3)
     have q30 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q5 q26 _ _ (@Tropic.spot_intro q5 q26 2 _ 45 rfl rfl) _ _ (@Tropic.spot_intro q5 q26 5 _ 45 rfl rfl) _ _ q27 (@Tropic.Op.subRow q5 _ _))
     have q31 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q29) _ q30
     have q32 := Tropic.Lin.ofGood _ _ false q3 true _ _ q28 (@drag_canon z qi1 s p)
     have q33 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q3 _ q31) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 4))) q32
     have q34 := Tropic.spot_intro q5 q26 5 (fare z p e * Slot.nu s) 45 rfl rfl
     have q36 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q26 0 q7 45 rfl rfl)
     let q37 := Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q20 q6) q19) (floorWide z)) (Scale.v (d z))) (Scale.v (buoy z))) q9) (Scale.v q2.h)
     have q38 := Tropic.Mag.ofUnit _ _ q37 _ (Tropic.Mag.negUnit _ _ _ q36)
     have q39 := Tropic.spot_intro q5 q26 6 (hintCast e) 45 rfl rfl
     have q40 := Tropic.spot_intro q5 q26 7 (HPrime.log p) 45 rfl rfl
     have q55 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.sharp) q14 (hnatCast q2.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q2))
     have q57 := fun (q54 : Tropic.Good q5 false false (Tropic.Op.inv q5 q14)) => have q56 := (Iff.mp (@Tropic.Step.inv_good q5 q14 _ rfl _ _) q54 :); (Tropic.Step.cmp_z _ _ _ _ q55 q56 :)
     have q61 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q5 q37 _ q9 (@Tropic.Mag.leftMark q5 q37 _ _ (@Tropic.Mag.rootMark q5 q37)))
     have q62 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q61)
     have q63 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q62)
     have q65 := Tropic.spot_intro q5 q26 13 (Slot.t s) 45 rfl rfl
     let q67 := Tropic.Step.zero q5
     have q69 := fun (q66 : Tropic.Good q5 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q5 true true (Slot.t s)) (Tropic.Op.ltNot q5 q67 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q5 (Slot.t s) true q66)
     have q72 := fun (q70 : Tropic.Good q5 false false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q5 true true q15) (Tropic.Op.ltNot q5 q67 q15) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero q5 q15 true q70)
     have q73 := Tropic.Step.prod_nz q5 (Slot.t s) q15 q16 rfl q69 q72
     have q74 := Tropic.Mag.ofMul _ _ _ _ q65 _ _ (Tropic.spot_intro q5 q26 14 q15 45 rfl rfl) _ _ (Tropic.spot_intro q5 q26 15 q16 45 rfl rfl) rfl q73
     have q77 := fun (q75 : Tropic.Good q5 false false q17) => @Iff.mp (0 < q25) (¬Tropic.Good q5 true true q25) (Tropic.Op.ltNot q5 q67 q25) (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (@Tropic.Step.inv_good q5 q25 q17 rfl _ _)
       (@Tropic.Step.of_zero q5 q17 _ q75))
     have q78 := Tropic.Step.prod_nz q5 q16 q17 q18 (Tropic.Op.divRow q5 q16 q25) q73 q77
     have q79 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q5 q26 15 q16 45 rfl rfl) _ _ (Tropic.spot_intro q5 q26 16 q17 45 rfl rfl) _ _ (Tropic.spot_intro q5 q26 17 q18 45 rfl rfl) (Tropic.Op.divRow q5 q16 q25) q78
     have q80 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q37 _ q74) _ (Tropic.Mag.ofUnit _ _ q37 _ q79)
     have q84 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q5 q7 2) (Tropic.Op.oneRow q5)
     have q85 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q26 31 (1 / 2) 45 rfl rfl) _ _ (Tropic.spot_intro q5 q26 32 q22 45 rfl rfl) _ _ q84
     have q86 := Tropic.Lin.rzPlus _ _ _ q85 _ (@Tropic.Lin.radd q5 q26 _ _ (@Tropic.spot_intro q5 q26 33 _ 45 rfl rfl) _ _ q40 _ _ (Tropic.spot_intro q5 q26 31 (1 / 2) 45 rfl rfl) (@Tropic.Op.subRow q5 _ _))
     have q87 := Tropic.spot_intro q5 q26 33 (Tropic.Op.sub q5 (1 / 2) (HPrime.log p)) 45 rfl rfl
     have q88 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (1 / 2) (HPrime.log p))) (Tropic.Op.leSub q5 (1 / 2) (HPrime.log p)) (And.left (HPrime.log_bounds p))
     have q91 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q5 2)
     have q93 := fun (q83 : ¬Tropic.Promo q5 true q22 (HPrime.log p)) => have q89 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 7))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q40 q83) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 45 33))) (Tropic.Lin.ofGood _ _ _ q22 _ _ _ q87 q88) :); have q90 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q22 _ q86) _ q89 :);
       (Tropic.Lin.finish q5 q26 true q22 true (Tropic.Pack.spot (Nat.pow 45 32)) (Tropic.spot_intro q5 q26 32 q22 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 31)) 1)
          (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 32)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 33)) (Tropic.Pack.spot (Nat.pow 45 7))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 45 31))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 33))))) q90 0 (@Tropic.checked q5 q26 _ 45 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q91) :)
     have q94 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q93)
     have q97 := fun (q95 : Tropic.Good q5 false false q22) => Tropic.Op.scalePos _ _ _ _ q91 (Tropic.Step.of_zero _ _ true q95)
     have q98 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q62)
     have q99 := Tropic.Mag.weak _ _ _ _ _ _ q40 _ _ (Tropic.spot_intro q5 q26 0 q7 45 rfl rfl) (Tropic.Op.impApp _ _ (Settings.on_p q2 p) hp) (Tropic.Step.cmp_link _ q12 _ _ q94 q97) q98
     have q100 := Tropic.spot_intro q5 q26 18 (Tropic.Step.cost q5 q19) 45 rfl rfl
     have q101 := Tropic.Mag.marked _ _ _ _ _ q100 (@Tropic.Mag.rightMark q5 q37 _ q19 q62)
     have q102 := Tropic.Mag.plus _ _ _ _ q99 _ (Tropic.Mag.times _ _ _ _ q101 2)
     have q103 := @Iff.mp _ (¬Tropic.Cmp q5 q6 q19 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap z)))
     have q104 := Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q5 q26 19 q19 45 rfl rfl) _ _ q100 (Tropic.Step.cost_lb q5 q19) (Tropic.Step.cmp_z _ _ _ _ q103) (Tropic.Mag.twoMark q5 q37)
     have q107 := Tropic.spot_intro q5 q26 11 (Slot.nu s) 45 rfl rfl
     have q109 := Tropic.Lin.ofZero _ _ false (Slot.nu s) _ (@Tropic.Lin.rzNeg q5 q26 _ (@Tropic.Lin.radd q5 q26 q23 _ (Tropic.spot_intro q5 q26 37 q23 45 rfl rfl) q18 _ (Tropic.spot_intro q5 q26 17 q18 45 rfl rfl) _ _ q107
       (@Tropic.Op.subRow q5 _ q18)))
     have q117 := Tropic.spot_intro q5 q26 34 (Tropic.Op.sub q5 q17 q19) 45 rfl rfl
     have q118 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q17 q19)) (Tropic.Op.leSub q5 q17 q19) (And.left (@And.right _ _ hs))
     have q123 := fun (q121 : Tropic.Good q5 true true q17) => @Iff.mp (0 < q25) (¬Tropic.Good q5 true true q25) (Tropic.Op.ltNot q5 q67 q25) (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (@Tropic.Step.inv_good q5 q25 q17 rfl _ _) q121)
     have q125 := fun (q115 : ¬Tropic.Promo q5 true q17 q19) => have q116 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q26 19 q19 45 rfl rfl) q115 :); have q119 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 45 19))) q116 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 34))) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q117 q118) :); have q120 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q26 _ q17 _ (@Tropic.Lin.radd q5 q26 _ _
       (@Tropic.spot_intro q5 q26 34 _ 45 rfl rfl) q19 _ (Tropic.spot_intro q5 q26 19 q19 45 rfl rfl) q17 _ (Tropic.spot_intro q5 q26 16 q17 45 rfl rfl) (@Tropic.Op.subRow q5 q17 q19))) _ q119 :);
       (Tropic.Lin.finish q5 q26 true q17 true (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.spot_intro q5 q26 16 q17 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 34)) (Tropic.Pack.spot
          (Nat.pow 45 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 16)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 34))))) q120 0
          (@Tropic.checked q5 q26 _ 45 rfl rfl) q123 :)
     have q126 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q125)
     have q127 := Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q5 q26 16 q17 45 rfl rfl) _ _ (Tropic.spot_intro q5 q26 19 q19 45 rfl rfl) q126 q77 (Tropic.Mag.twoMark q5 q37)
     have q130 := Tropic.spot_intro q5 q26 35 (Tropic.Op.sub q5 (Slot.t s) q19) 45 rfl rfl
     have q131 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (Slot.t s) q19)) (Tropic.Op.leSub q5 (Slot.t s) q19) (And.right (@And.right _ _ hs))
     have q132 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ q130 q131
     have q136 := fun (q128 : ¬Tropic.Cmp q5 q12 (Slot.t s) q19) => have q129 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q26 19 q19 45 rfl rfl) q128 :); have q133 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 45 19))) q129 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 35))) q132 :); have q134 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q26 _ _ _ (@Tropic.Lin.radd q5 q26 _ _
       (@Tropic.spot_intro q5 q26 35 _ 45 rfl rfl) q19 _ (Tropic.spot_intro q5 q26 19 q19 45 rfl rfl) _ _ q65 (@Tropic.Op.subRow q5 _ q19))) _ q133 :);
       (Tropic.Lin.finish q5 q26 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 45 13)) q65 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 35)) (Tropic.Pack.spot (Nat.pow 45 19))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 45 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 35))))) q134 0 (@Tropic.checked q5 q26 _ 45 rfl rfl) (@Iff.mp _ _
       (Tropic.Op.ltNot q5 q67 (Slot.t s)) (Slot.t_pos s)) :)
     have q137 := Tropic.Mag.weak _ _ _ _ _ _ q65 _ _ (Tropic.spot_intro q5 q26 19 q19 45 rfl rfl) (Classical.byContradiction q136) q69 (Tropic.Mag.twoMark q5 q37)
     have q139 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzNeg q5 q26 _ (@Tropic.Lin.radd q5 q26 _ _ (@Tropic.spot_intro q5 q26 36 _ 45 rfl rfl) q15 _ (Tropic.spot_intro q5 q26 14 q15 45 rfl rfl) q7 _
       (Tropic.spot_intro q5 q26 0 q7 45 rfl rfl) (@Tropic.Op.subRow q5 q7 q15)))
     have q143 := fun (q141 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 q7 q15)) => @Iff.mp (q15 < 1) _ (Tropic.Op.ltNot q5 q15 q7) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q7 q15) (@Tropic.Step.sign_cover q5 _ q141))
     have q144 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (@Tropic.spot_intro q5 q26 36 _ 45 rfl rfl) (Classical.byContradiction q143)
     have q147 := fun (q138 : ¬Tropic.Cmp q5 q12 q15 q7) => have q140 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q26 0 q7 45 rfl rfl) q138 :); have q145 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 45 0))) q140 (Tropic.Pack.spot (Nat.pow 45 36)) q144 :); (Tropic.Lin.finish q5 q26 true q15 true (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.spot_intro q5 q26 14 q15 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 36)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 0)))))
                                                                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 0))) (Tropic.Pack.spot (Nat.pow 45 36)))) (Tropic.Lin.plus _ _ _ _ _ q139 _ q145) 0
                                                                            (@Tropic.checked q5 q26 _ 45 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q5 q67 q15) (HB.ell_pos (Slot.I s))) :)
     have q148 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q26 14 q15 45 rfl rfl) _ _ (Tropic.spot_intro q5 q26 0 q7 45 rfl rfl) (Classical.byContradiction q147) q72 (Tropic.Mag.twoMark q5 q37)
     have q153 := Tropic.spot_intro q5 q26 20 (floorWide z) 45 rfl rfl
     have q154 := @Iff.mp _ (¬Tropic.Cmp q5 q19 (floorWide z) q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap z)))
     have q155 := Tropic.spot_intro q5 q26 21 (Tropic.Step.cost q5 (floorWide z)) 45 rfl rfl
     have q156 := Tropic.Mag.marked _ _ _ _ _ q155 (@Tropic.Mag.rightMark q5 q37 _ _ (Tropic.Mag.leftMark _ _ _ _ q61))
     have q157 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (floorWide z) q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide z)))
     have q158 := Tropic.Mag.weak _ _ _ q12 _ _ q153 _ _ q155 (Tropic.Step.cost_lb q5 (floorWide z)) (Tropic.Step.cmp_z _ _ _ _ q157) (Tropic.Mag.twoMark q5 q37)
     have q159 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q37 _ q36) _ (Tropic.Mag.plus _ _ _ _ q156 _ q158)
     have q160 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q26 0 q7 45 rfl rfl) _ _ q153 q154 q10 _ q159 (@Tropic.checked q5 q26 _ 45 rfl rfl)
     have q161 := Tropic.spot_intro q5 q26 22 (Scale.v (d z)) 45 rfl rfl
     have q162 := @Iff.mp _ (¬Tropic.Cmp q5 (floorWide z) (Scale.v (d z)) q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide z)))
     have q163 := Tropic.spot_intro q5 q26 23 (Tropic.Step.cost q5 (Scale.v (d z))) 45 rfl rfl
     have q164 := Tropic.Mag.marked _ _ _ _ _ q163 (@Tropic.Mag.rightMark q5 q37 _ _ q61)
     have q165 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Scale.v (d z)) q7) (@Iff.refl _) (@And.left _ _ (@gaps_d z))
     have q166 := Tropic.Mag.weak _ _ _ q12 _ _ q161 _ _ q163 (Tropic.Step.cost_lb q5 (Scale.v (d z))) (Tropic.Step.cmp_z _ _ _ _ q165) (Tropic.Mag.twoMark q5 q37)
     have q167 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q37 _ q36) _ (Tropic.Mag.plus _ _ _ _ q164 _ q166)
     have q168 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q26 0 q7 45 rfl rfl) _ _ q161 q162 q10 _ q167 (@Tropic.checked q5 q26 _ 45 rfl rfl)
     have q170 := Tropic.spot_intro q5 q26 24 (Scale.v (buoy z)) 45 rfl rfl
     have q171 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q5 q37 _ q9 (@Tropic.Mag.leftMark q5 q37 _ _ (@Tropic.Mag.rootMark q5 q37)))
     have q172 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q26 25 _ 45 rfl rfl) q171
     have q173 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v (d z)) (Scale.v (buoy z)) q7) (@Iff.refl _) (@And.left _ _ (@gaps_buoy z))
     have q174 := Tropic.Mag.weak _ _ _ q12 _ _ q170 _ _ (@Tropic.spot_intro q5 q26 25 _ 45 rfl rfl) (Tropic.Step.cost_lb q5 (Scale.v (buoy z))) (Tropic.Step.cmp_z _ _ _ _ q173) (Tropic.Mag.twoMark q5 q37)
     have q175 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q37 _ q36) _ (Tropic.Mag.plus _ _ _ _ q172 _ q174)
     have q176 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q26 0 q7 45 rfl rfl) _ _ q170 (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@gaps_buoy z))) q10 _ q175 (@Tropic.checked q5 q26 _ 45 rfl rfl)
     have q177 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q26 26 q2.bar 45 rfl rfl) _ _ (Tropic.spot_intro q5 q26 0 q7 45 rfl rfl) (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q8)
       (@Tropic.Mag.rightMark q5 q37 _ q9 (@Tropic.Mag.leftMark q5 q37 _ _ (@Tropic.Mag.rootMark q5 q37)))
     have q178 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q26 0 q7 45 rfl rfl) _ _ (Tropic.spot_intro q5 q26 26 q2.bar 45 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@gaps_buoy z))) q10 _ q177
       (@Tropic.checked q5 q26 _ 45 rfl rfl)
     have q180 := Tropic.spot_intro q5 q26 27 (Scale.v q2.h) 45 rfl rfl
     have q181 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
     have q182 := @Iff.mp _ (¬Tropic.Cmp q5 q9 (Scale.v q2.h) q7) (@Iff.refl _) (And.left (And.right q181))
     have q183 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q26 28 _ 45 rfl rfl) (@Tropic.Mag.rightMark q5 q37 _ _ (@Tropic.Mag.rootMark q5 q37))
     have q184 := Tropic.Mag.plus _ _ _ _ q183 _ (@Tropic.Mag.weak q5 q26 q37 q12 _ _ q180 _ _ (@Tropic.spot_intro q5 q26 28 _ 45 rfl rfl) (@Tropic.Step.cost_lb q5 _) (@Tropic.Step.cmp_z q5 q9 _ q7 q182) (Tropic.Mag.twoMark q5 q37))
     have q185 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q37 _ q36) _ q184
     have q186 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q26 0 q7 45 rfl rfl) _ _ q180 q182 q10 _ q185 (@Tropic.checked q5 q26 _ 45 rfl rfl)
     have q187 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q26 30 _ 45 rfl rfl) q63
     have q188 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.h) q20 q7) (@Iff.refl _) (@And.right _ _ (And.right q181))
     have q189 := Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q5 q26 29 q20 45 rfl rfl) _ _ (@Tropic.spot_intro q5 q26 30 _ 45 rfl rfl) (Tropic.Step.cost_lb q5 q20) (Tropic.Step.cmp_z _ _ _ _ q188) (Tropic.Mag.twoMark q5 q37)
     have q190 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q37 _ q36) _ (Tropic.Mag.plus _ _ _ _ q187 _ q189)
     have q191 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q26 0 q7 45 rfl rfl) _ _ (Tropic.spot_intro q5 q26 29 q20 45 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (And.right q181))) q10 _ q190
       (@Tropic.checked q5 q26 _ 45 rfl rfl)
     have q201 := Tropic.Lin.ofZero _ _ true q23 _ (@Tropic.Lin.rzPlus q5 q26 _ (@Tropic.Lin.radd q5 q26 _ _ (@Tropic.spot_intro q5 q26 38 _ 45 rfl rfl) _ _ q107 _ _ (@Tropic.spot_intro q5 q26 39 _ 45 rfl rfl) (@Tropic.Op.subRow q5 _ _)) _
       (@Tropic.Lin.radd q5 q26 q23 _ (Tropic.spot_intro q5 q26 37 q23 45 rfl rfl) q18 _ (Tropic.spot_intro q5 q26 17 q18 45 rfl rfl) _ _ q107 (@Tropic.Op.subRow q5 _ q18)))
     have q202 := Tropic.spot_intro q5 q26 39 (Slot.mu s / Slot.b s) 45 rfl rfl
     have q206 := fun (q204 : ¬Tropic.Good q5 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q5 true true (Slot.t s)) (Tropic.Op.ltNot q5 q67 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.sign_cover _ _ q204)
     have q209 := fun (q207 : ¬Tropic.Good q5 true false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q5 true true q15) (Tropic.Op.ltNot q5 q67 q15) (HB.ell_pos (Slot.I s)) (Tropic.Step.sign_cover _ _ q207)
     have q210 := Tropic.Step.prod_sign q5 (Slot.t s) q15 q16 rfl false false (Classical.byContradiction q206) (Classical.byContradiction q209)
     let q211 := Tropic.Op.inv q5 q24
     have q213 := Tropic.Lin.ofZero _ _ true q24 _ (@Tropic.Lin.rzNeg q5 q26 _ (@Tropic.Lin.radd q5 q26 _ _ (@Tropic.spot_intro q5 q26 40 _ 45 rfl rfl) q25 _ (@Tropic.spot_intro q5 q26 41 q25 45 rfl rfl) q24 _
       (Tropic.spot_intro q5 q26 42 q24 45 rfl rfl) (@Tropic.Op.subRow q5 q24 q25)))
     have q216 := fun (q214 : ¬Tropic.Good q5 true false q17) => @Iff.mp (0 < q25) (¬Tropic.Good q5 true true q25) (Tropic.Op.ltNot q5 q67 q25) (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (@Tropic.Step.inv_good q5 q25 q17 rfl _ _)
       (@Tropic.Step.sign_cover q5 q17 q214))
     have q217 := Iff.mp (Tropic.Step.inv_good q5 q25 q17 rfl true false) (Classical.byContradiction q216)
     have q218 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (Tropic.spot_intro q5 q26 41 q25 45 rfl rfl) q217
     have q221 := fun (q219 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 q24 q25)) => Iff.mp (Tropic.Op.ltNot q5 q25 q24) (HB.lt (Slot.I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q24 q25) (@Tropic.Step.sign_cover q5 _ q219))
     have q222 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (@Tropic.spot_intro q5 q26 40 _ 45 rfl rfl) (Classical.byContradiction q221)
     have q223 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 41)) q218 (Tropic.Pack.spot (Nat.pow 45 40)) q222
     have q225 := fun (q212 : ¬Tropic.Good q5 true false q24) => Tropic.Lin.finish q5 q26 true q24 false (Tropic.Pack.spot (Nat.pow 45 42)) (Tropic.spot_intro q5 q26 42 q24 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 40)) (Tropic.Pack.spot (Nat.pow 45 41))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 42))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 41)) (Tropic.Pack.spot
       (Nat.pow 45 40)))) (Tropic.Lin.plus _ _ _ _ _ q213 _ q223) 0 (@Tropic.checked q5 q26 _ 45 rfl rfl) q212
     have q226 := Iff.mpr (Tropic.Step.inv_good q5 q24 q211 rfl true false) (Classical.byContradiction q225)
     have q227 := Tropic.Step.prod_sign q5 q16 q211 (Slot.mu s / Slot.b s) (Tropic.Op.divRow q5 q16 q24) false false q210 q226
     have q228 := fun (q203 : Tropic.Promo q5 false q23 (Slot.mu s / Slot.b s)) => Tropic.Step.promo_sign _ _ _ _ q203 q227
     have q229 := Tropic.Lin.plus _ _ _ _ _ q201 (Tropic.Pack.spot (Nat.pow 45 39)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q202 q228)
     have q230 := Tropic.spot_intro q5 q26 38 (Tropic.Op.sub q5 (Slot.mu s / Slot.b s) (Slot.nu s)) 45 rfl rfl
     have q231 := Tropic.Op.leSub q5 (Slot.mu s / Slot.b s) (Slot.nu s)
     have q232 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (Slot.mu s / Slot.b s) (Slot.nu s))) q231 (And.left (Slot.nu_bounds s))
     have q258 := Tropic.spot_intro q5 q26 2 (drag z s p Mode.canon - q3 - fare z p e * Slot.nu s) 45 rfl rfl
     have q259 := @Iff.mp _ (¬Tropic.Cmp q5 q20 q7 (drag z s p Mode.canon - q3 - fare z p e * Slot.nu s)) (@Iff.refl _) (@drag_twist _ qi1 _ _ hp hs Mode.canon _ m)
     have q262 := Tropic.checked q5 q26 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 1)))))) 45 rfl rfl
     have q264 := fun (q1 : ¬Scale.Mod q2.G q3) => have q251 := (fun (q35 : Tropic.Cmp q5 q12 q3 (fare z p e * Slot.nu s)) => have q43 := (fun (q41 : Tropic.Good q5 false false q13) => Tropic.Step.cmp_link _ _ _ _ q35
       (Tropic.Step.cmp_z q5 q20 q3 q7 q1) (@Tropic.Step.prod_left q5 _ _ _ rfl (@Tropic.Step.prod_left q5 q13 _ _ (@Tropic.Op.divRow q5 q13 q14) q41)) :); have q44 := (Tropic.Mag.ofMul _ _ _ _ q39 _ _ q40 _ _
       (Tropic.spot_intro q5 q26 8 q13 45 rfl rfl) rfl q43 :); have q45 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q38 2) _ (Tropic.Mag.ofUnit _ _ q37 _ q44) :); have q48 := (fun (q46 : Tropic.Good q5 false false (q13 / q14)) =>
       Tropic.Step.cmp_link _ _ _ _ q35 (Tropic.Step.cmp_z q5 q20 q3 q7 q1) (@Tropic.Step.prod_left q5 _ _ _ rfl q46) :); have q49 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q5 q26 8 q13 45 rfl rfl) _ _
       (@Tropic.spot_intro q5 q26 9 _ 45 rfl rfl) _ _ (@Tropic.spot_intro q5 q26 10 _ 45 rfl rfl) (Tropic.Op.divRow q5 q13 q14) q48 :); have q50 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q37 _ q49) _
       (@Tropic.Mag.ofUnit q5 q26 q37 _ (@Tropic.Mag.ofMul q5 q26 _ _ (@Tropic.spot_intro q5 q26 10 _ 45 rfl rfl) _ _ (@Tropic.spot_intro q5 q26 11 _ 45 rfl rfl) _ _ q34 rfl (@Tropic.Step.cmp_link q5 q12 q3 _ q35
       (Tropic.Step.cmp_z q5 q20 q3 q7 q1)))) :); have q53 := (fun (q51 : Tropic.Good q5 false false (hintCast e)) => Tropic.Step.cmp_link _ _ _ _ q35 (Tropic.Step.cmp_z q5 q20 q3 q7 q1) (@Tropic.Step.prod_left q5 _ _ _ rfl
       (@Tropic.Step.prod_left q5 q13 _ _ (Tropic.Op.divRow q5 q13 q14) (@Tropic.Step.prod_left q5 _ _ q13 rfl q51))) :); have q58 := (Tropic.Step.prod_nz q5 (hintCast e) (Tropic.Op.inv q5 q14) (hintCast e / q14) (Tropic.Op.divRow q5
       (hintCast e) q14) q53 q57 :); have q59 := (Tropic.Mag.ofMul _ _ _ _ q39 _ _ (@Tropic.spot_intro q5 q26 9 _ 45 rfl rfl) _ _ (@Tropic.spot_intro q5 q26 12 _ 45 rfl rfl) (Tropic.Op.divRow q5 (hintCast e) q14) q58 :);
       have q60 := (Tropic.Mag.ofUnit _ _ q37 _ (Tropic.Mag.negUnit _ _ _ q59) :); have q64 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 q26 12 _ 45 rfl rfl) _ _ (Tropic.spot_intro q5 q26 0 q7 45 rfl rfl) m q58 q63 :);
       have q81 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q60 _ q64) _ q80 :); have q82 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q45 _ q50) _ q81 :); have q105 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q5 q26 1 q3 45 rfl rfl) _ _ q34 q35 (Tropic.Step.cmp_z q5 q20 q3 q7 q1) (Tropic.Mag.twoMark q5 q37) :); have q106 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q104 2) _ q105 :); have q113 := (fun
       (q111 : Tropic.Good q5 false false (Slot.nu s)) => Tropic.Step.cmp_link _ _ _ _ q35 (Tropic.Step.cmp_z q5 q20 q3 q7 q1) (@Tropic.Step.prod_right q5 _ _ _ rfl q111) :); have q193 := (fun (q110 : Tropic.Cmp q5 q12 (Slot.nu s) q18) =>
       have q114 := (Tropic.Mag.weak _ _ _ _ _ _ q107 _ _ (Tropic.spot_intro q5 q26 17 q18 45 rfl rfl) q110 q113 (Tropic.Mag.twoMark q5 q37) :); have q149 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q114 _ q127) _
       (Tropic.Mag.plus _ _ _ _ q137 _ q148) :); have q150 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q102 _ q106) _ q149 :); have q151 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q26 0 q7 45 rfl rfl) _ _
       (Tropic.spot_intro q5 q26 1 q3 45 rfl rfl) q1 q10 _ (Tropic.Mag.plus _ _ _ _ q82 _ q150) (@Tropic.checked q5 q26 _ 45 rfl rfl) :); have q152 := (Tropic.Mag.joinOut _ _ _ _ q151 (@Tropic.Mag.forceOut q5 q26 q37 q6 q7 _
       (Tropic.spot_intro q5 q26 0 q7 45 rfl rfl) q19 _ (Tropic.spot_intro q5 q26 19 q19 45 rfl rfl) q103 q10 _ (@Tropic.Mag.plus q5 q26 q37 _ (@Tropic.Mag.ofUnit q5 q26 q37 _ q36) _ (@Tropic.Mag.plus q5 q26 q37 _ q101 _ q104))
       (@Tropic.checked q5 q26 _ 45 rfl rfl)) :); have q169 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q152 q160) q168 :); have q179 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q169 q176) q178 :);
       have q192 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q179 q186) q191 :); (Tropic.Mag.finish _ _ q192 :) :); have q194 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q26 17 q18 45 rfl rfl) q193 :);
       have q198 := (fun (q108 : ¬Tropic.Cmp q5 q12 (Slot.nu s) q23) => have q195 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q26 37 q23 45 rfl rfl) q108 :); have q196 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
       (Nat.pow 45 17)) q194 (Tropic.Pack.spot (Nat.pow 45 37)) q195 :); (Tropic.Lin.finish q5 q26 false (Slot.nu s) false (Tropic.Pack.spot (Nat.pow 45 11)) q107 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 45 37)) (Tropic.Pack.spot (Nat.pow 45 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 11))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 17)) (Tropic.Pack.spot (Nat.pow 45 37))))
       (Tropic.Lin.plus _ _ _ _ _ q109 _ q196) 0 (@Tropic.checked q5 q26 _ 45 rfl rfl) q113 :) :); have q199 := (Tropic.Mag.weak _ _ _ _ _ _ q107 _ _ (Tropic.spot_intro q5 q26 37 q23 45 rfl rfl) (Classical.byContradiction q198) q113
       (Tropic.Mag.twoMark q5 q37) :); have q238 := (fun (q235 : Tropic.Good q5 true false q23) => have q236 := (Tropic.Step.sign_zero _ _ q235 (@Iff.mp _ _ (@Tropic.Op.leSub q5 _ q18) (@And.right _ _ (Slot.nu_bounds s))) :);
       (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q198) q113 q236 :) :); have q240 := (fun (q200 : ¬Tropic.Cmp q5 q12 q23 q18) => have q233 := (Tropic.Lin.ofSmall _ _ true _ true _ _
       (Tropic.spot_intro q5 q26 17 q18 45 rfl rfl) q200 :); have q234 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 38))) (Tropic.Lin.ofGood _ _ _ q23 _ _ _ q230 q232) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 45 17))) q233 :); (Tropic.Lin.finish q5 q26 true q23 false (Tropic.Pack.spot (Nat.pow 45 37)) (Tropic.spot_intro q5 q26 37 q23 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 38)) (Tropic.Pack.spot (Nat.pow 45 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 39)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 37)) (Tropic.Pack.spot
       (Nat.pow 45 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 11))))) (Tropic.Pack.spot (Nat.pow 45 39))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 38))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 45 17))))) (Tropic.Lin.plus _ _ _ _ _ q229 _ q234) 0 (@Tropic.checked q5 q26 _ 45 rfl rfl) q238 :) :); have q241 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q198) q113 :);
       have q242 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q26 37 q23 45 rfl rfl) _ _ (Tropic.spot_intro q5 q26 17 q18 45 rfl rfl) (Classical.byContradiction q240) q241 (Tropic.Mag.twoMark q5 q37) :);
       have q243 := (Tropic.Mag.plus _ _ _ _ q137 _ (Tropic.Mag.plus _ _ _ _ q148 _ q242) :); have q244 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q199 _ q127) _ q243 :); have q245 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.plus _ _ _ _ q102 _ q106) _ q244 :); have q246 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q26 0 q7 45 rfl rfl) _ _ (Tropic.spot_intro q5 q26 1 q3 45 rfl rfl) q1 q10 _ (Tropic.Mag.plus _ _ _ _ q82 _ q245)
       (@Tropic.checked q5 q26 _ 45 rfl rfl) :); have q247 := (Tropic.Mag.joinOut _ _ _ _ q246 (@Tropic.Mag.forceOut q5 q26 q37 q6 q7 _ (Tropic.spot_intro q5 q26 0 q7 45 rfl rfl) q19 _ (Tropic.spot_intro q5 q26 19 q19 45 rfl rfl) q103 q10 _
       (@Tropic.Mag.plus q5 q26 q37 _ (Tropic.Mag.ofUnit _ _ q37 _ q36) _ (@Tropic.Mag.plus q5 q26 q37 _ q101 _ q104)) (@Tropic.checked q5 q26 _ 45 rfl rfl)) :); have q248 := (Tropic.Mag.joinOut _ _ _ _
       (Tropic.Mag.joinOut _ _ _ _ q247 q160) q168 :); have q249 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q248 q176) q178 :); have q250 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q249 q186) q191 :);
       (Tropic.Mag.finish _ _ q250 :) :); have q252 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q34 q251 :); have q256 := (fun (q11 : ¬Tropic.Cmp q5 q12 q3 (drag z s p Mode.canon - q3 - fare z p e * Slot.nu s)) =>
       have q253 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro q5 q26 2 _ 45 rfl rfl) q11 :); have q254 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 5)) q252 (Tropic.Pack.spot (Nat.pow 45 2)) q253 :);
       (Tropic.Lin.finish q5 q26 false q3 true (Tropic.Pack.spot (Nat.pow 45 1)) (@Tropic.spot_intro q5 _ 1 q3 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 45 3)) (Tropic.Pack.spot (Nat.pow 45 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 2)) (Tropic.Pack.spot
       (Nat.pow 45 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 3)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 5)) (Tropic.Pack.spot (Nat.pow 45 2))))
       (Tropic.Lin.plus _ _ _ _ _ q33 _ q254) 0 (@Tropic.checked q5 q26 _ 45 rfl rfl) (Tropic.Step.cmp_z q5 q20 q3 q7 q1) :) :); have q257 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q256)
       (Tropic.Step.cmp_z q5 q20 q3 q7 q1) :); have q260 := (Tropic.Mag.strong _ _ q20 _ _ _ q258 _ _ (Tropic.spot_intro q5 q26 0 q7 45 rfl rfl) q259 q257 :); have q261 := (Tropic.Mag.plus _ _ _ _ q260 _
       (@Tropic.Mag.weak q5 q26 q20 q12 q3 _ (Tropic.spot_intro q5 q26 1 q3 45 rfl rfl) _ _ q258 (Classical.byContradiction q256) (Tropic.Step.cmp_z q5 q20 q3 q7 q1) (@Tropic.Mag.twoMark q5 q20)) :);
       have q263 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q26 0 q7 45 rfl rfl) _ _ (Tropic.spot_intro q5 q26 1 q3 45 rfl rfl) q1 q10 _ q261 q262 :); (Tropic.Mag.finish _ _ q263 :)
     exact Classical.byContradiction q264)
  have lo := z.berth_low (p := p) s a
  have hi := z.berth_high (p := p) s a
  rw [plain,← berth_twist] at lo hi
  have := aux (e := a.shift) (by (set_option backward.isDefEq.respectTransparency false in
                                  let q2 := z.toSettings
                                  have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                  let q5 := Tropic.Step.one q4
                                  have q6 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v q2.u) q2.bar q5) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                  have q7 := Tropic.Step.cmp_link q4 (Scale.v q2.r) q2.bar q5 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q6)
                                  have q8 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Scale.v (buoy z)) (Scale.v q2.r)) (Scale.v q2.h)) (Scale.v q2.G))
                                  have q9 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q8)
                                  have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q4 4 (Tropic.fork q4 3
                                    (fun h => Tropic.Step.cost q4 (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 (Scale.v q2.G)) fun h => hintCast
                                    (Mode.shift a) / hnatCast q2.n)) }) 1 q2.bar 7 rfl rfl
                                  have q11 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q4 4 (Tropic.fork q4 3
                                    (fun h => Tropic.Step.cost q4 (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 (Scale.v q2.G)) fun h => hintCast (Mode.shift a) / hnatCast q2.n)) }) 0 q5 7 rfl rfl
                                  have q12 := Tropic.Mag.weak _ _ _ _ _ _ q10 _ _ q11 (And.right (Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q6) (Tropic.Mag.rightMark _ _ _ _ q9)
                                  have q13 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@gaps_buoy z))) q7 _ q12
                                    (@Tropic.checked q4 _ _ 7 rfl rfl)
                                  have q14 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                  have q15 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v q2.r) (Scale.v q2.h) q5) (@Iff.refl _) (And.left (And.right q14))
                                  have q16 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q11)) _ (@Tropic.Mag.plus q4 _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 3 _ 7 rfl rfl)
                                    (@Tropic.Mag.rightMark q4 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q8))) _ (@Tropic.Mag.weak q4 _ _ _ _ _ (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 3 _ 7 rfl rfl)
                                    (@Tropic.Step.cost_lb q4 _) (@Tropic.Step.cmp_z q4 _ _ q5 q15) (@Tropic.Mag.twoMark q4 _)))
                                  have q17 := Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) q15 q7 _ q16 (@Tropic.checked q4 _ _ 7 rfl rfl)
                                  have q18 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v q2.h) (Scale.v q2.G) q5) (@Iff.refl _) (@And.right _ _ (And.right q14))
                                  have q19 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q4 4 (Tropic.fork q4 3
                                    (fun h => Tropic.Step.cost q4 (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 (Scale.v q2.G)) fun h => hintCast (Mode.shift a) / hnatCast q2.n)) }) 4
                                    (Scale.v q2.G) 7 rfl rfl
                                  have q20 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q4 4 (Tropic.fork q4 3
                                    (fun h => Tropic.Step.cost q4 (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 (Scale.v q2.G)) fun h => hintCast (Mode.shift a) / hnatCast q2.n)) }) 5
                                    (Tropic.Step.cost q4 (Scale.v q2.G)) 7 rfl rfl
                                  have q21 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Scale.v (buoy z)) (Scale.v q2.r)) (Scale.v q2.h)) (Scale.v q2.G))
                                  have q22 := Tropic.Mag.weak _ _ _ (Tropic.Step.two q4) _ _ q19 _ _ q20 (Tropic.Step.cost_lb q4 (Scale.v q2.G)) (Tropic.Step.cmp_z _ _ _ _ q18) q21
                                  have q23 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 5 _ 7 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ _ q8)) _ q22
                                  have q24 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q11)) _ q23
                                  have q25 := Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ (@Tropic.spot_intro q4 _ 4 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (And.right q14))) q7 _ q24 (@Tropic.checked q4 _ _ 7 rfl rfl)
                                  have q26 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q13 q17) q25
                                  have q28 := fun (q1 : ¬Scale.Mod q2.G (load z (Mode.shift a))) => have q27 := (Tropic.Mag.joinOut _ _ _ _ q26 (@Tropic.Mag.forceOut q4 _ _ _ q5 _ q11 _ _ (@Tropic.spot_intro q4 _ 6 _ 7 rfl rfl) q1 q7 _
                                    (@Tropic.Mag.weak q4 _ _ _ _ _ (@Tropic.spot_intro q4 _ 6 _ 7 rfl rfl) q5 _ q11 h (@Tropic.Step.cmp_z q4 _ _ q5 q1) (@Tropic.Mag.leftMark q4 _ _ _ q9)) (@Tropic.checked q4 _ _ 7 rfl rfl)) :);
                                    (Tropic.Mag.finish _ _ q27 :)
                                  exact Classical.byContradiction q28))
  have := aux (e := a.shift - z.fullBill s p) (by (set_option backward.isDefEq.respectTransparency false in
                                                   let q2 := z.toSettings
                                                   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                   let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                   let q5 := Scale.v q2.u
                                                   let q6 := Tropic.Step.one q4
                                                   have q7 := @Iff.mp _ (¬Tropic.Cmp q4 q5 q2.bar q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                   let q8 := Scale.v q2.r
                                                   have q9 := Tropic.Step.cmp_link q4 q8 q2.bar q6 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q7)
                                                   let q10 := Scale.v q2.G
                                                   let q11 := slotCap z
                                                   let q12 := floorWide z
                                                   let q13 := Scale.v q2.h
                                                   let q14 := Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 q10 q11) q12) (Scale.v (d z))) (Scale.v (buoy z))) q8) q13
                                                   let q15 : (Hy ℝ) := hintCast (Mode.shift a - fullBill z s p)
                                                   let q16 : (Hy ℝ) := hnatCast q2.n
                                                   let q17 := Tropic.Op.inv q4 q16
                                                   let q18 : (Hy ℝ) := hintCast (hnatCast (ratioBill z s))
                                                   let q19 := q18 / q16
                                                   have q20 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                   let q21 := Tropic.Op.sub q4 (HB.b (Slot.I s)) (2 * Slot.a s)
                                                   let q22 : (Hy ℝ) := hintCast (Mode.shift a)
                                                   let q23 : (Hy ℝ) := hintCast (hnatCast (sepBill z s p))
                                                   let q24 := Tropic.Op.inv q4 2
                                                   let q25 := HPrime.log p
                                                   let q26 := q23 * q25
                                                   let q27 := q26 / q16
                                                   let q28 := Slot.t s + 1 / q16
                                                   let q29 := 2 * q28
                                                   let q30 := NF.diff z.k p + q25
                                                   let q31 := NF.rd z.k
                                                   let q32 := Tropic.Op.sub q4 (NF.diff z.k p) q31
                                                   let q33 := Tropic.Op.sub q4 (Slot.t s) q11
                                                   let q34 := Tropic.Op.sub q4 q11 q6
                                                   let q35 := Tropic.Op.sub q4 (HB.b (Slot.I s)) q11
                                                   let q36 := HB.a (Slot.I s)
                                                   let q37 := Tropic.Op.sub q4 (HB.b (Slot.I s)) q36
                                                   let q38 := Tropic.Op.sub q4 q19 q28
                                                   let q39 : (Tropic.Basis q4) := { base := 63, env := Tropic.fork q4 27 (Tropic.fork q4 13 (Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h =>
                                                                                      q15 / q16) fun h => q15)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => q17) fun h => q18) (Tropic.fork q4 5 (fun h => q19) fun h =>
                                                                                      Tropic.Step.cost q4 q11))) (Tropic.fork q4 9 (Tropic.fork q4 7 (fun h => q11) (Tropic.fork q4 8 (fun h => q21) fun h => q12)) (Tropic.fork q4 11
                                                                                      (Tropic.fork q4 10 (fun h => Tropic.Step.cost q4 q12) fun h => Scale.v (d z)) (Tropic.fork q4 12 (fun h => Tropic.Step.cost q4 (Scale.v (d z))) fun h =>
                                                                                      Scale.v (buoy z))))) (Tropic.fork q4 20 (Tropic.fork q4 16 (Tropic.fork q4 14 (fun h => Tropic.Step.cost q4 (Scale.v (buoy z))) (Tropic.fork q4 15
                                                                                      (fun h => q2.bar) fun h => q13)) (Tropic.fork q4 18 (Tropic.fork q4 17 (fun h => Tropic.Step.cost q4 q13) fun h => q10) (Tropic.fork q4 19 (fun h =>
                                                                                      Tropic.Step.cost q4 q10) fun h => q22 - hintCast (fullBill z s p)))) (Tropic.fork q4 23 (Tropic.fork q4 21 (fun h => hintCast (fullBill z s p))
                                                                                      (Tropic.fork q4 22 (fun h => q22) fun h => Tropic.Op.sub q4 q15 (q22 - hintCast (fullBill z s p)))) (Tropic.fork q4 25 (Tropic.fork q4 24 (fun h => q23)
                                                                                      fun h => q23 + q18) (Tropic.fork q4 26 (fun h => Tropic.Op.sub q4 (hintCast (fullBill z s p)) (q23 + q18)) fun h => q22 / q16))))) (Tropic.fork q4 41
                                                     (Tropic.fork q4 34 (Tropic.fork q4 30 (Tropic.fork q4 28 (fun h => 1 / 2) (Tropic.fork q4 29 (fun h => q24) fun h => Tropic.Op.sub q4 (1 / 2) q25)) (Tropic.fork q4 32 (Tropic.fork q4 31
                                                     (fun h => q25) fun h => Tropic.Op.sub q4 q27 (q29 * q30)) (Tropic.fork q4 33 (fun h => q29 * q30) fun h => q27))) (Tropic.fork q4 37 (Tropic.fork q4 35 (fun h => q16) (Tropic.fork q4 36
                                                     (fun h => q26) fun h => q29)) (Tropic.fork q4 39 (Tropic.fork q4 38 (fun h => q30) fun h => hnatCast q2.T) (Tropic.fork q4 40 (fun h => hnatCast q2.T ^ 4) fun h => q31))))
                                                     (Tropic.fork q4 48 (Tropic.fork q4 44 (Tropic.fork q4 42 (fun h => NF.diff z.k p) (Tropic.fork q4 43 (fun h => q32) fun h => q33)) (Tropic.fork q4 46 (Tropic.fork q4 45 (fun h =>
                                                     Slot.t s) fun h => 1 / q16) (Tropic.fork q4 47 (fun h => q28) fun h => q34))) (Tropic.fork q4 51 (Tropic.fork q4 49 (fun h => q35) (Tropic.fork q4 50 (fun h => HB.b (Slot.I s)) fun h =>
                                                     q37)) (Tropic.fork q4 53 (Tropic.fork q4 52 (fun h => q36) fun h => 2 * Slot.a s) (Tropic.fork q4 54 (fun h => q38) fun h => Tropic.Op.sub q4 (Slot.t s) q19))))) }
                                                   have q40 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl)
                                                   let q44 := Tropic.Step.two q4
                                                   have q45 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q39 _ _ (@Tropic.spot_intro q4 q39 20 _ 63 rfl rfl) _ _ (@Tropic.spot_intro q4 q39 21 _ 63 rfl rfl) q22 _
                                                     (@Tropic.spot_intro q4 q39 22 q22 63 rfl rfl) (@Tropic.Op.subRow q4 q22 _)) _ (@Tropic.Lin.rzNeg q4 q39 _ (@Tropic.Lin.radd q4 q39 _ _ (@Tropic.spot_intro q4 q39 23 _ 63 rfl rfl) _ _
                                                     (@Tropic.spot_intro q4 q39 20 _ 63 rfl rfl) q15 _ (Tropic.spot_intro q4 q39 2 q15 63 rfl rfl) (@Tropic.Op.subRow q4 q15 _)))
                                                   have q46 := Tropic.Lin.rzPlus _ _ _ q45 _ (@Tropic.Lin.rzPlus q4 q39 _ (@Tropic.Lin.radd q4 q39 q23 _ (@Tropic.spot_intro q4 q39 24 q23 63 rfl rfl) q18 _
                                                     (Tropic.spot_intro q4 q39 4 q18 63 rfl rfl) _ _ (@Tropic.spot_intro q4 q39 25 _ 63 rfl rfl) rfl) _ (@Tropic.Lin.radd q4 q39 _ _ (@Tropic.spot_intro q4 q39 26 _ 63 rfl rfl) _ _
                                                     (@Tropic.spot_intro q4 q39 25 _ 63 rfl rfl) _ _ (@Tropic.spot_intro q4 q39 21 _ 63 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
                                                   have q52 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v q2.sharp) q16 (hnatCast q2.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q2))
                                                   have q54 := fun (q51 : Tropic.Good q4 false false q17) => have q53 := (Iff.mp (Tropic.Step.inv_good q4 q16 q17 rfl false false) q51 :); (Tropic.Step.cmp_z _ _ _ _ q52 q53 :)
                                                   have q59 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 q10 (Scale.v (buoy z))) q8) q13)
                                                   have q60 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q59)
                                                   have q64 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) _ _ (Tropic.spot_intro q4 q39 15 q2.bar 63 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                     (@gaps_buoy z))) q9 _ (@Tropic.Mag.weak q4 q39 _ q8 _ _ (Tropic.spot_intro q4 q39 15 q2.bar 63 rfl rfl) q6 _ (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) (@And.right _ _
                                                     (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q7) (@Tropic.Mag.rightMark q4 _ _ q8 (Tropic.Mag.leftMark _ _ _ _ q59))) (@Tropic.checked q4 q39 _ 63 rfl rfl)
                                                   have q65 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                   have q66 := @Iff.mp _ (¬Tropic.Cmp q4 q8 q13 q6) (@Iff.refl _) (And.left (And.right q65))
                                                   have q67 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q39 _ _ q40) _ (@Tropic.Mag.plus q4 q39 _ _ (@Tropic.Mag.marked q4 q39 _ q13 _ (@Tropic.spot_intro q4 q39 17 _ 63 rfl rfl)
                                                     (@Tropic.Mag.rightMark q4 _ _ q13 q59)) _ (@Tropic.Mag.weak q4 q39 _ q44 q13 _ (Tropic.spot_intro q4 q39 16 q13 63 rfl rfl) _ _ (@Tropic.spot_intro q4 q39 17 _ 63 rfl rfl)
                                                     (@Tropic.Step.cost_lb q4 q13) (@Tropic.Step.cmp_z q4 q8 q13 q6 q66) (@Tropic.Mag.twoMark q4 _)))
                                                   have q68 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) _ _ (Tropic.spot_intro q4 q39 16 q13 63 rfl rfl) q66 q9 _ q67 (@Tropic.checked q4 q39 _ 63 rfl rfl)
                                                   have q70 := @Iff.mp _ (¬Tropic.Cmp q4 q13 q10 q6) (@Iff.refl _) (@And.right _ _ (And.right q65))
                                                   have q71 := Tropic.spot_intro q4 q39 19 (Tropic.Step.cost q4 q10) 63 rfl rfl
                                                   have q72 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 q10 (Scale.v (buoy z))) q8) q13)
                                                   have q73 := Tropic.Mag.weak _ _ _ q44 _ _ (Tropic.spot_intro q4 q39 18 q10 63 rfl rfl) _ _ q71 (Tropic.Step.cost_lb q4 q10) (Tropic.Step.cmp_z _ _ _ _ q70) q72
                                                   have q74 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 q39 _ q10 _ (@Tropic.spot_intro q4 q39 19 _ 63 rfl rfl) (@Tropic.Mag.leftMark q4 _ q10 _ q60)) _ q73
                                                   have q75 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q39 _ _ q40) _ q74
                                                   have q76 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) _ _ (Tropic.spot_intro q4 q39 18 q10 63 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                     (And.right q65))) q9 _ q75 (@Tropic.checked q4 q39 _ 63 rfl rfl)
                                                   have q80 := Tropic.spot_intro q4 q39 23 (Tropic.Op.sub q4 q15 (q22 - hintCast (fullBill z s p))) 63 rfl rfl
                                                   have q81 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 q15 (q22 - hintCast (fullBill z s p)))) (@Tropic.Op.eqSub q4 q15 _) (load_sub_cast (Mode.shift a) (fullBill z s p))
                                                   have q87 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q4 q6 2) (Tropic.Op.oneRow q4)
                                                   have q88 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q4 q39 28 (1 / 2) 63 rfl rfl) _ _ (Tropic.spot_intro q4 q39 29 q24 63 rfl rfl) _ _ q87
                                                   have q89 := Tropic.Lin.rzPlus _ _ _ q88 _ (@Tropic.Lin.radd q4 q39 _ _ (@Tropic.spot_intro q4 q39 30 _ 63 rfl rfl) q25 _ (Tropic.spot_intro q4 q39 31 q25 63 rfl rfl) _ _
                                                     (Tropic.spot_intro q4 q39 28 (1 / 2) 63 rfl rfl) (@Tropic.Op.subRow q4 _ q25))
                                                   have q91 := Tropic.spot_intro q4 q39 30 (Tropic.Op.sub q4 (1 / 2) q25) 63 rfl rfl
                                                   have q92 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (1 / 2) q25)) (Tropic.Op.leSub q4 (1 / 2) q25) (And.left (HPrime.log_bounds p))
                                                   have q95 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q4 2)
                                                   have q97 := fun (q86 : ¬Tropic.Promo q4 true q24 q25) => have q90 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q39 31 q25 63 rfl rfl) q86 :);
                                                     have q93 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 31))) q90 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 30)))
                                                     (Tropic.Lin.ofGood _ _ _ q24 _ _ _ q91 q92) :); have q94 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q24 _ q89) _ q93 :);
                                                     (Tropic.Lin.finish q4 q39 true q24 true (Tropic.Pack.spot (Nat.pow 63 29)) (Tropic.spot_intro q4 q39 29 q24 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 28)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 29)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                        (Tropic.Pack.spot (Nat.pow 63 30)) (Tropic.Pack.spot (Nat.pow 63 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 28))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                        (Nat.pow 63 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 30))))) q94 0 (@Tropic.checked q4 q39 _ 63 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q95) :)
                                                   have q98 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q97)
                                                   have q101 := fun (q99 : Tropic.Good q4 false false q24) => Tropic.Op.scalePos _ _ _ _ q95 (Tropic.Step.of_zero _ _ true q99)
                                                   let q104 := Tropic.Mag.join q4 q14 q5
                                                   have q112 := Tropic.spot_intro q4 q39 32 (Tropic.Op.sub q4 q27 (q29 * q30)) 63 rfl rfl
                                                   have q113 := @Iff.mp (fare z p (hnatCast (sepBill z s p)) ≤ q29 * q30) (Tropic.Good q4 true true (Tropic.Op.sub q4 q27 (q29 * q30))) (@Tropic.Op.leSub q4 q27 _) (@And.right _ _
                                                     (@sepBill_le z s p))
                                                   have q119 := fun (q117 : ¬Tropic.Good q4 true false q25) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q97) (Tropic.Step.sign_cover _ _ q117)
                                                   have q120 := Tropic.Step.prod_sign q4 q23 q25 q26 rfl false false (@And.left _ _ (@sepBill_le z s p)) (Classical.byContradiction q119)
                                                   let q122 := Tropic.Step.zero q4
                                                   have q124 := fun (q121 : ¬Tropic.Good q4 true false q17) => @Iff.mp (q16 > 0) (¬Tropic.Good q4 true true q16) (Tropic.Op.ltNot q4 q122 q16) (@And.left _ _ (@Settings.on_n q2)) (@Iff.mp _ _
                                                     (@Tropic.Step.inv_good q4 q16 q17 rfl _ _) (@Tropic.Step.sign_cover q4 q17 q121))
                                                   have q125 := Tropic.Step.prod_sign q4 q26 q17 q27 (Tropic.Op.divRow q4 q26 q16) false false q120 (Classical.byContradiction q124)
                                                   have q133 := Tropic.spot_intro q4 q39 6 (Tropic.Step.cost q4 q11) 63 rfl rfl
                                                   have q134 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q4 q104 _ q13 (@Tropic.Mag.leftMark q4 q104 q14 q5 (@Tropic.Mag.rootMark q4 q104)))
                                                   have q135 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q134)
                                                   have q136 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q135)
                                                   have q137 := @Iff.mp _ (¬Tropic.Cmp q4 q5 q11 q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap z)))
                                                   have q138 := Tropic.Mag.weak _ _ _ q44 _ _ (Tropic.spot_intro q4 q39 7 q11 63 rfl rfl) _ _ q133 (Tropic.Step.cost_lb q4 q11) (Tropic.Step.cmp_z _ _ _ _ q137) (Tropic.Mag.twoMark q4 q104)
                                                   have q139 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q133 q136) _ q138
                                                   have q144 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q4 q104)
                                                   have q149 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q4 q39 29 q24 63 rfl rfl) _ _ (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) _ _ q95
                                                   have q150 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q4 q39 _ q88 2) _ (@Tropic.Lin.rzTimes q4 q39 _ (@Tropic.Lin.radd q4 q39 _ _ q91 q25 _
                                                     (Tropic.spot_intro q4 q39 31 q25 63 rfl rfl) _ _ (Tropic.spot_intro q4 q39 28 (1 / 2) 63 rfl rfl) (@Tropic.Op.subRow q4 _ q25)) 2)
                                                   have q151 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q149 _ q150)
                                                   have q154 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 30))) (@Tropic.Lin.ofGood q4 q39 _ q6 _ _ _ q91 q92) 2
                                                   have q157 := fun (q148 : ¬Tropic.Cmp q4 q44 q6 q25) => have q152 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q39 31 q25 63 rfl rfl) q148 :);
                                                     have q153 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 31))) q152 2 :); have q155 := (Tropic.Lin.plus _ _ _ _ _ q151 _
                                                     (Tropic.Lin.plus _ _ _ _ _ q153 _ q154) :); (Tropic.Lin.finish q4 q39 true q6 true (Tropic.Pack.spot (Nat.pow 63 0)) (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) (Tropic.Pack.plus
                                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 29)) 2) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                    (Tropic.Pack.spot (Nat.pow 63 0)) 1))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                    (Nat.pow 63 28)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 29)) 1))) 2) (Tropic.Pack.times (Tropic.Pack.plus
                                                                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 30)) (Tropic.Pack.spot (Nat.pow 63 31))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                    (Nat.pow 63 28)))) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 31))) 2) (Tropic.Pack.times
                                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 30))) 2))) q155 0 (@Tropic.checked q4 q39 _ 63 rfl rfl) (Tropic.Step.pos_one q4) :)
                                                   have q158 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) _ _ (Tropic.spot_intro q4 q39 31 q25 63 rfl rfl) (Classical.byContradiction q157) q9
                                                     (Tropic.Mag.twoMark q4 q104)
                                                   have q160 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q4 q39 _ _ (@Tropic.spot_intro q4 q39 46 _ 63 rfl rfl) q17 _ (Tropic.spot_intro q4 q39 3 q17 63 rfl rfl) 1 1
                                                     (@Tropic.Op.scaleMul q4 q6 q17 _ 1 1 (@Tropic.Op.divRow q4 q6 q16) (Tropic.Op.oneRow q4)))
                                                   have q161 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q160 2) _ (@Tropic.Lin.rzTimes q4 q39 _ (@Tropic.Lin.radd q4 q39 _ _ (@Tropic.spot_intro q4 q39 45 _ 63 rfl rfl) _ _
                                                     (@Tropic.spot_intro q4 q39 46 _ 63 rfl rfl) q28 _ (@Tropic.spot_intro q4 q39 47 q28 63 rfl rfl) rfl) 2)
                                                   have q162 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q4 q39 _ (@Tropic.Lin.radd q4 q39 q35 _ (@Tropic.spot_intro q4 q39 49 q35 63 rfl rfl) q11 _
                                                     (Tropic.spot_intro q4 q39 7 q11 63 rfl rfl) _ _ (@Tropic.spot_intro q4 q39 50 _ 63 rfl rfl) (@Tropic.Op.subRow q4 _ q11))) 2
                                                   have q163 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q39 _ (@Tropic.Lin.rscale q4 q39 q29 _ (Tropic.spot_intro q4 q39 37 q29 63 rfl rfl) q28 _
                                                     (@Tropic.spot_intro q4 q39 47 q28 63 rfl rfl) 1 2 (@Tropic.Op.scaleMul q4 _ q28 q29 1 2 rfl (Tropic.Op.castRow q4 2)))) _ q162
                                                   have q164 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q4 q39 _ (@Tropic.Lin.radd q4 q39 q33 _ (@Tropic.spot_intro q4 q39 44 q33 63 rfl rfl) q11 _
                                                     (Tropic.spot_intro q4 q39 7 q11 63 rfl rfl) _ _ (@Tropic.spot_intro q4 q39 45 _ 63 rfl rfl) (@Tropic.Op.subRow q4 _ q11)) 2) _ (@Tropic.Lin.rzTimes q4 q39 _ (@Tropic.Lin.radd q4 q39 q37 _
                                                     (@Tropic.spot_intro q4 q39 51 q37 63 rfl rfl) q36 _ (@Tropic.spot_intro q4 q39 52 q36 63 rfl rfl) _ _ (@Tropic.spot_intro q4 q39 50 _ 63 rfl rfl) (@Tropic.Op.subRow q4 _ q36)) 4)
                                                   have q165 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q4 q39 _ (@Tropic.Lin.radd q4 q39 q21 _ (Tropic.spot_intro q4 q39 8 q21 63 rfl rfl) _ _
                                                     (@Tropic.spot_intro q4 q39 53 _ 63 rfl rfl) _ _ (@Tropic.spot_intro q4 q39 50 _ 63 rfl rfl) (@Tropic.Op.subRow q4 _ _))) 2
                                                   have q166 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q4 q39 _ (@Tropic.Lin.rscale q4 q39 _ _ (@Tropic.spot_intro q4 q39 53 _ 63 rfl rfl) q36 _
                                                     (@Tropic.spot_intro q4 q39 52 q36 63 rfl rfl) 1 2 (@Tropic.Op.scaleMul q4 _ q36 _ 1 2 rfl (Tropic.Op.castRow q4 2))) 2) _ q165
                                                   have q167 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q161 _ q163) _ (Tropic.Lin.rzPlus _ _ _ q164 _ q166)
                                                   have q169 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q4 q39 35 q16 63 rfl rfl) _ _ (Tropic.spot_intro q4 q39 3 q17 63 rfl rfl) rfl (@Tropic.Step.cmp_z q4 _ q16 _ q52)
                                                   let q170 := Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 q10 q5) q11) q12) (Scale.v (d z)))
                                                     (Scale.v (buoy z))) q8) q13
                                                   have q171 := Tropic.Mag.ofUnit _ _ q170 _ (Tropic.Mag.negUnit _ _ _ q169)
                                                   have q172 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q4 q39 _ _ (@Tropic.Mag.ofUnit q4 q39 _ _ q40) 5) _ q171
                                                   have q174 := Tropic.spot_intro q4 q39 39 (hnatCast q2.T) 63 rfl rfl
                                                   have q175 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v q2.sharp) (hnatCast q2.T) q6) (@Iff.refl _) (@And.left _ _ (@Settings.bounds q2))
                                                   have q176 := Tropic.Mag.ofPow _ _ _ _ q174 _ _ (@Tropic.spot_intro q4 q39 40 _ 63 rfl rfl) _ rfl (Tropic.Step.cmp_z _ _ _ _ q175)
                                                   have q177 := Tropic.Mag.ofUnit _ _ q170 _ (Tropic.Mag.negUnit _ _ _ q176)
                                                   have q180 := fun (q178 : (Tropic.Good q4 false false (hnatCast q2.T ^ 4) :)) => Tropic.Step.cmp_z _ _ _ _ q175 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 _ _ 3 rfl) q178)
                                                   have q181 := Tropic.Mag.strong _ _ q170 _ _ _ (@Tropic.spot_intro q4 q39 40 _ 63 rfl rfl) _ _ (Tropic.spot_intro q4 q39 35 q16 63 rfl rfl) q52 q180
                                                   have q185 := Tropic.spot_intro q4 q39 42 (NF.diff z.k p) 63 rfl rfl
                                                   have q186 := Tropic.Lin.ofGood _ _ true q32 false _ _ q185 (NF.diff_nonneg z.k p)
                                                   have q192 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q39 _ (@Tropic.Lin.radd q4 q39 _ _ q185 q25 _ (Tropic.spot_intro q4 q39 31 q25 63 rfl rfl) q30 _
                                                     (Tropic.spot_intro q4 q39 38 q30 63 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q4 q39 _ (@Tropic.Lin.radd q4 q39 q32 _ (Tropic.spot_intro q4 q39 43 q32 63 rfl rfl) q31 _
                                                     (Tropic.spot_intro q4 q39 41 q31 63 rfl rfl) _ _ q185 (@Tropic.Op.subRow q4 _ q31)))
                                                   have q194 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q10 _ q40) 5
                                                   have q197 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q39 q10 _ (Tropic.Mag.negUnit _ _ _ q176)) _ (@Tropic.Mag.plus q4 q39 q10 _ (@Tropic.Mag.strong q4 q39 q10 _ _ _
                                                     (@Tropic.spot_intro q4 q39 40 _ 63 rfl rfl) q16 _ (Tropic.spot_intro q4 q39 35 q16 63 rfl rfl) q52 q180) _ (@Tropic.Mag.times q4 q39 q10 _ (@Tropic.Mag.strong q4 q39 q10 _ q6 _
                                                     (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) _ _ q174 q175 q9) 4))
                                                   have q210 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q170 _ q40) 5
                                                   have q213 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q4 q170 _ q8 (@Tropic.Mag.leftMark q4 q170 _ q13 (@Tropic.Mag.rootMark q4 q170)))
                                                   have q214 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q213)
                                                   have q215 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q214)
                                                   have q222 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q170 _ q40) _ (@Tropic.Mag.plus q4 q39 q170 _ (@Tropic.Mag.marked q4 q39 q170 q11 _ q133
                                                     (@Tropic.Mag.rightMark q4 q170 _ q11 q214)) _ (@Tropic.Mag.weak q4 q39 q170 q44 q11 _ (Tropic.spot_intro q4 q39 7 q11 63 rfl rfl) _ _ q133 (Tropic.Step.cost_lb q4 q11)
                                                     (Tropic.Step.cmp_z _ _ _ _ q137) (Tropic.Mag.twoMark q4 q170)))
                                                   have q223 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) _ _ (Tropic.spot_intro q4 q39 7 q11 63 rfl rfl) q137 q9 _ q222 (@Tropic.checked q4 q39 _ 63 rfl rfl)
                                                   have q224 := @Iff.mp _ (¬Tropic.Cmp q4 q11 q12 q6) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap z)))
                                                   have q225 := Tropic.spot_intro q4 q39 10 (Tropic.Step.cost q4 q12) 63 rfl rfl
                                                   have q226 := Tropic.Mag.marked _ _ _ _ _ q225 (@Tropic.Mag.rightMark q4 q170 _ q12 (Tropic.Mag.leftMark _ _ _ _ q213))
                                                   have q227 := @Iff.mp _ (¬Tropic.Cmp q4 q5 q12 q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide z)))
                                                   have q228 := Tropic.Mag.weak _ _ _ q44 _ _ (Tropic.spot_intro q4 q39 9 q12 63 rfl rfl) _ _ q225 (Tropic.Step.cost_lb q4 q12) (Tropic.Step.cmp_z _ _ _ _ q227) (Tropic.Mag.twoMark q4 q170)
                                                   have q229 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q170 _ q40) _ (Tropic.Mag.plus _ _ _ _ q226 _ q228)
                                                   have q230 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) _ _ (Tropic.spot_intro q4 q39 9 q12 63 rfl rfl) q224 q9 _ q229 (@Tropic.checked q4 q39 _ 63 rfl rfl)
                                                   have q232 := Tropic.spot_intro q4 q39 11 (Scale.v (d z)) 63 rfl rfl
                                                   have q233 := @Iff.mp _ (¬Tropic.Cmp q4 q12 (Scale.v (d z)) q6) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide z)))
                                                   have q234 := Tropic.spot_intro q4 q39 12 (Tropic.Step.cost q4 (Scale.v (d z))) 63 rfl rfl
                                                   have q235 := Tropic.Mag.marked _ _ _ _ _ q234 (@Tropic.Mag.rightMark q4 q170 _ _ q213)
                                                   have q236 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Scale.v (d z)) q6) (@Iff.refl _) (@And.left _ _ (@gaps_d z))
                                                   have q237 := Tropic.Mag.weak _ _ _ q44 _ _ q232 _ _ q234 (Tropic.Step.cost_lb q4 (Scale.v (d z))) (Tropic.Step.cmp_z _ _ _ _ q236) (Tropic.Mag.twoMark q4 q170)
                                                   have q238 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q170 _ q40) _ (Tropic.Mag.plus _ _ _ _ q235 _ q237)
                                                   have q239 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) _ _ q232 q233 q9 _ q238 (@Tropic.checked q4 q39 _ 63 rfl rfl)
                                                   have q240 := Tropic.spot_intro q4 q39 13 (Scale.v (buoy z)) 63 rfl rfl
                                                   have q241 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q4 q170 _ q8 (@Tropic.Mag.leftMark q4 q170 _ q13 (@Tropic.Mag.rootMark q4 q170)))
                                                   have q242 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q39 14 _ 63 rfl rfl) q241
                                                   have q243 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v (d z)) (Scale.v (buoy z)) q6) (@Iff.refl _) (@And.left _ _ (@gaps_buoy z))
                                                   have q244 := Tropic.Mag.weak _ _ _ q44 _ _ q240 _ _ (@Tropic.spot_intro q4 q39 14 _ 63 rfl rfl) (Tropic.Step.cost_lb q4 (Scale.v (buoy z))) (Tropic.Step.cmp_z _ _ _ _ q243)
                                                     (Tropic.Mag.twoMark q4 q170)
                                                   have q245 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q170 _ q40) _ (Tropic.Mag.plus _ _ _ _ q242 _ q244)
                                                   have q246 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) _ _ q240 (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@gaps_buoy z))) q9 _ q245
                                                     (@Tropic.checked q4 q39 _ 63 rfl rfl)
                                                   have q248 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q39 15 q2.bar 63 rfl rfl) _ _ (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) (@And.right _ _ (@Settings.on_r q2))
                                                     (Tropic.Step.cmp_z _ _ _ _ q7) (@Tropic.Mag.rightMark q4 q170 _ q8 (@Tropic.Mag.leftMark q4 q170 _ q13 (@Tropic.Mag.rootMark q4 q170)))
                                                   have q249 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) _ _ (Tropic.spot_intro q4 q39 15 q2.bar 63 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                     (@gaps_buoy z))) q9 _ q248 (@Tropic.checked q4 q39 _ 63 rfl rfl)
                                                   have q250 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q39 17 _ 63 rfl rfl) (@Tropic.Mag.rightMark q4 q170 _ q13 (@Tropic.Mag.rootMark q4 q170))
                                                   have q251 := Tropic.Mag.plus _ _ _ _ q250 _ (@Tropic.Mag.weak q4 q39 q170 q44 q13 _ (Tropic.spot_intro q4 q39 16 q13 63 rfl rfl) _ _ (@Tropic.spot_intro q4 q39 17 _ 63 rfl rfl)
                                                     (@Tropic.Step.cost_lb q4 q13) (@Tropic.Step.cmp_z q4 q8 q13 q6 q66) (Tropic.Mag.twoMark q4 q170))
                                                   have q252 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q170 _ q40) _ q251
                                                   have q253 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) _ _ (Tropic.spot_intro q4 q39 16 q13 63 rfl rfl) q66 q9 _ q252 (@Tropic.checked q4 q39 _ 63 rfl rfl)
                                                   have q255 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q170 _ q40) _ (@Tropic.Mag.plus q4 q39 q170 _ (@Tropic.Mag.marked q4 q39 q170 q10 _ q71 (@Tropic.Mag.leftMark q4 q170 q10 q5
                                                     (Tropic.Mag.leftMark _ _ _ _ q214))) _ (@Tropic.Mag.weak q4 q39 q170 q44 q10 _ (Tropic.spot_intro q4 q39 18 q10 63 rfl rfl) _ _ q71 (Tropic.Step.cost_lb q4 q10)
                                                     (Tropic.Step.cmp_z _ _ _ _ q70) (Tropic.Mag.twoMark q4 q170)))
                                                   have q256 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) _ _ (Tropic.spot_intro q4 q39 18 q10 63 rfl rfl) q70 q9 _ q255 (@Tropic.checked q4 q39 _ 63 rfl rfl)
                                                   have q291 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q4 q14 _ q8 (@Tropic.Mag.leftMark q4 q14 _ q13 (@Tropic.Mag.rootMark q4 q14)))
                                                   have q292 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q291)
                                                   have q293 := Tropic.Mag.marked _ _ _ _ _ q133 (Tropic.Mag.rightMark _ _ _ _ q292)
                                                   have q297 := Tropic.Mag.weak _ _ _ q44 _ _ (Tropic.spot_intro q4 q39 7 q11 63 rfl rfl) _ _ q133 (Tropic.Step.cost_lb q4 q11) (Tropic.Step.cmp_z _ _ _ _ q137) (Tropic.Mag.twoMark q4 q14)
                                                   have q300 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q4 q39 _ (@Tropic.Lin.radd q4 q39 _ _ (@Tropic.spot_intro q4 q39 45 _ 63 rfl rfl) _ _
                                                     (@Tropic.spot_intro q4 q39 46 _ 63 rfl rfl) q28 _ (@Tropic.spot_intro q4 q39 47 q28 63 rfl rfl) rfl) 2) _ (@Tropic.Lin.rzNeg q4 q39 _ (@Tropic.Lin.rscale q4 q39 q29 _
                                                     (Tropic.spot_intro q4 q39 37 q29 63 rfl rfl) q28 _ (@Tropic.spot_intro q4 q39 47 q28 63 rfl rfl) 1 2 (@Tropic.Op.scaleMul q4 _ q28 q29 1 2 rfl (Tropic.Op.castRow q4 2))))
                                                   have q301 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q160 2) _ q300
                                                   have q302 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q4 q39 _ q149 2) _ (@Tropic.Lin.rzTimes q4 q39 _ (@Tropic.Lin.radd q4 q39 q34 _ (Tropic.spot_intro q4 q39 48 q34 63 rfl rfl) q6 _
                                                     (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) q11 _ (Tropic.spot_intro q4 q39 7 q11 63 rfl rfl) (@Tropic.Op.subRow q4 q11 q6)) 2)
                                                   have q303 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q4 q39 _ (@Tropic.Lin.radd q4 q39 q33 _ (@Tropic.spot_intro q4 q39 44 q33 63 rfl rfl) q11 _
                                                     (Tropic.spot_intro q4 q39 7 q11 63 rfl rfl) _ _ (@Tropic.spot_intro q4 q39 45 _ 63 rfl rfl) (@Tropic.Op.subRow q4 _ q11)) 2) _ q302
                                                   have q304 := Tropic.Lin.ofZero _ _ false q29 _ (Tropic.Lin.rzPlus _ _ _ q301 _ q303)
                                                   have q309 := Tropic.spot_intro q4 q39 45 (Slot.t s) 63 rfl rfl
                                                   have q312 := fun (q310 : ¬Tropic.Good q4 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q4 true true (Slot.t s)) (Tropic.Op.ltNot q4 q122 (Slot.t s)) (Slot.t_pos s)
                                                     (Tropic.Step.sign_cover _ _ q310)
                                                   have q313 := Tropic.Lin.ofGood _ _ _ q33 _ _ _ q309 (Classical.byContradiction q312)
                                                   have q327 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q14 _ q40) _ (@Tropic.Mag.plus q4 q39 q14 _ (@Tropic.Mag.marked q4 q39 q14 q12 _ q225 (@Tropic.Mag.rightMark q4 q14 _ q12
                                                     (Tropic.Mag.leftMark _ _ _ _ q291))) _ (@Tropic.Mag.weak q4 q39 q14 q44 q12 _ (Tropic.spot_intro q4 q39 9 q12 63 rfl rfl) _ _ q225 (Tropic.Step.cost_lb q4 q12)
                                                     (Tropic.Step.cmp_z _ _ _ _ q227) (Tropic.Mag.twoMark q4 q14)))
                                                   have q328 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) _ _ (Tropic.spot_intro q4 q39 9 q12 63 rfl rfl) q224 q9 _ q327 (@Tropic.checked q4 q39 _ 63 rfl rfl)
                                                   have q329 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q14 _ q40) _ (@Tropic.Mag.plus q4 q39 q14 _ (@Tropic.Mag.marked q4 q39 q14 _ _ q234 (@Tropic.Mag.rightMark q4 q14 _ _ q291)) _
                                                     (@Tropic.Mag.weak q4 q39 q14 q44 _ _ q232 _ _ q234 (Tropic.Step.cost_lb q4 (Scale.v (d z))) (Tropic.Step.cmp_z _ _ _ _ q236) (Tropic.Mag.twoMark q4 q14)))
                                                   have q330 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) _ _ q232 q233 q9 _ q329 (@Tropic.checked q4 q39 _ 63 rfl rfl)
                                                   have q332 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q4 q14 _ q8 (@Tropic.Mag.leftMark q4 q14 _ q13 (@Tropic.Mag.rootMark q4 q14)))
                                                   have q333 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q39 14 _ 63 rfl rfl) q332
                                                   have q334 := Tropic.Mag.plus _ _ _ _ q333 _ (@Tropic.Mag.weak q4 q39 q14 q44 _ _ q240 _ _ (@Tropic.spot_intro q4 q39 14 _ 63 rfl rfl) (Tropic.Step.cost_lb q4 (Scale.v (buoy z)))
                                                     (Tropic.Step.cmp_z _ _ _ _ q243) (Tropic.Mag.twoMark q4 q14))
                                                   have q335 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q14 _ q40) _ q334
                                                   have q336 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) _ _ q240 q243 q9 _ q335 (@Tropic.checked q4 q39 _ 63 rfl rfl)
                                                   have q337 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q39 15 q2.bar 63 rfl rfl) _ _ (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) (@And.right _ _ (@Settings.on_r q2))
                                                     (Tropic.Step.cmp_z _ _ _ _ q7) (@Tropic.Mag.rightMark q4 q14 _ q8 (@Tropic.Mag.leftMark q4 q14 _ q13 (@Tropic.Mag.rootMark q4 q14)))
                                                   have q338 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) _ _ (Tropic.spot_intro q4 q39 15 q2.bar 63 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                     (@gaps_buoy z))) q9 _ q337 (@Tropic.checked q4 q39 _ 63 rfl rfl)
                                                   have q340 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q39 17 _ 63 rfl rfl) (@Tropic.Mag.rightMark q4 q14 _ q13 (@Tropic.Mag.rootMark q4 q14))
                                                   have q341 := Tropic.Mag.plus _ _ _ _ q340 _ (@Tropic.Mag.weak q4 q39 q14 q44 q13 _ (Tropic.spot_intro q4 q39 16 q13 63 rfl rfl) _ _ (@Tropic.spot_intro q4 q39 17 _ 63 rfl rfl)
                                                     (@Tropic.Step.cost_lb q4 q13) (@Tropic.Step.cmp_z q4 q8 q13 q6 q66) (Tropic.Mag.twoMark q4 q14))
                                                   have q342 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q14 _ q40) _ q341
                                                   have q343 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) _ _ (Tropic.spot_intro q4 q39 16 q13 63 rfl rfl) q66 q9 _ q342 (@Tropic.checked q4 q39 _ 63 rfl rfl)
                                                   have q344 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q14 _ q40) _ (@Tropic.Mag.plus q4 q39 q14 _ (@Tropic.Mag.marked q4 q39 q14 q10 _ q71
                                                     (@Tropic.Mag.leftMark q4 q14 q10 q11 q292)) _ (@Tropic.Mag.weak q4 q39 q14 q44 q10 _ (Tropic.spot_intro q4 q39 18 q10 63 rfl rfl) _ _ q71 (Tropic.Step.cost_lb q4 q10)
                                                     (Tropic.Step.cmp_z _ _ _ _ q70) (Tropic.Mag.twoMark q4 q14)))
                                                   have q345 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) _ _ (Tropic.spot_intro q4 q39 18 q10 63 rfl rfl) q70 q9 _ q344 (@Tropic.checked q4 q39 _ 63 rfl rfl)
                                                   have q351 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q39 31 q25 63 rfl rfl) _ _ (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) (Tropic.Op.impApp _ _ (Settings.on_p q2 p) hp)
                                                     (Tropic.Step.cmp_link _ q44 _ _ q98 q101) q215
                                                   have q372 := Tropic.Lin.ofZero _ _ true q34 _ (@Tropic.Lin.rzNeg q4 q39 _ (@Tropic.Lin.radd q4 q39 q34 _ (Tropic.spot_intro q4 q39 48 q34 63 rfl rfl) q6 _
                                                     (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) q11 _ (Tropic.spot_intro q4 q39 7 q11 63 rfl rfl) (@Tropic.Op.subRow q4 q11 q6)))
                                                   have q375 := fun (q373 : ¬Tropic.Good q4 true false q6) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q373)
                                                   have q376 := Tropic.Lin.ofGood _ _ _ q34 _ _ _ (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) (Classical.byContradiction q375)
                                                   have q381 := fun (q379 : Tropic.Good q4 true true q34) => @Iff.mp (1 < q11) _ (Tropic.Op.ltNot q4 q6 q11) (@And.left _ _ (@gaps_slotCap z)) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q11 q6) q379)
                                                   have q383 := fun (q371 : ¬Tropic.Promo q4 true q34 q11) => have q377 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q39 7 q11 63 rfl rfl) q371 :);
                                                     have q378 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 0)) q376 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 7))) q377 :);
                                                     (Tropic.Lin.finish q4 q39 true q34 true (Tropic.Pack.spot (Nat.pow 63 48)) (Tropic.spot_intro q4 q39 48 q34 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 48)) (Tropic.Pack.spot (Nat.pow 63 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 7))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                        (Nat.pow 63 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 7))))) (Tropic.Lin.plus _ _ _ _ _ q372 _ q378) 0 (@Tropic.checked q4 q39 _ 63 rfl rfl) q381 :)
                                                   have q384 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q383)
                                                   have q388 := fun (q385 : Tropic.Good q4 false false q34) => have q386 := (@Iff.mpr _ (Tropic.Good q4 true true q34) (Tropic.Op.leSub q4 q11 q6) (Tropic.Step.of_zero _ _ true q385) :);
                                                     (@Iff.mp (1 < q11) _ (Tropic.Op.ltNot q4 q6 q11) (And.left (gaps_slotCap z)) q386 :)
                                                   have q389 := Tropic.Mag.weak _ _ _ q44 _ _ (Tropic.spot_intro q4 q39 48 q34 63 rfl rfl) _ _ (Tropic.spot_intro q4 q39 7 q11 63 rfl rfl) q384 q388 (Tropic.Mag.twoMark q4 q14)
                                                   have q404 := Tropic.spot_intro q4 q39 50 (HB.b (Slot.I s)) 63 rfl rfl
                                                   have q405 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q39 49 q35 63 rfl rfl) _ _ (Tropic.spot_intro q4 q39 7 q11 63 rfl rfl) _ _ q404 (Tropic.Op.subRow q4 (HB.b (Slot.I s)) q11)
                                                   have q406 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q4 q39 _ (@Tropic.Lin.radd q4 q39 q37 _ (@Tropic.spot_intro q4 q39 51 q37 63 rfl rfl) q36 _
                                                     (@Tropic.spot_intro q4 q39 52 q36 63 rfl rfl) _ _ q404 (@Tropic.Op.subRow q4 _ q36))) 2
                                                   have q407 := Tropic.spot_intro q4 q39 53 (2 * Slot.a s) 63 rfl rfl
                                                   have q408 := Tropic.Op.subRow q4 (HB.b (Slot.I s)) (2 * Slot.a s)
                                                   have q409 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q39 8 q21 63 rfl rfl) _ _ q407 _ _ q404 q408
                                                   have q410 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q39 _ (@Tropic.Lin.rscale q4 q39 _ _ (@Tropic.spot_intro q4 q39 53 _ 63 rfl rfl) q36 _
                                                     (@Tropic.spot_intro q4 q39 52 q36 63 rfl rfl) 1 2 (@Tropic.Op.scaleMul q4 _ q36 _ 1 2 rfl (Tropic.Op.castRow q4 2)))) _ q409
                                                   have q411 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q405 _ q406) _ q410
                                                   have q416 := fun (q414 : ¬Tropic.Good q4 true false q37) => Iff.mp (Tropic.Op.ltNot q4 q36 (HB.b (Slot.I s))) (HB.lt (Slot.I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ q36)
                                                     (@Tropic.Step.sign_cover q4 q37 q414))
                                                   have q417 := Tropic.Lin.ofGood _ _ _ q35 _ _ _ (Tropic.spot_intro q4 q39 51 q37 63 rfl rfl) (Classical.byContradiction q416)
                                                   have q418 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 51)) q417 2
                                                   have q419 := Tropic.Op.leSub q4 (HB.b (Slot.I s)) (2 * Slot.a s)
                                                   have q420 := @Iff.mp _ (Tropic.Good q4 true true q21) q419 (b_le s)
                                                   have q421 := Tropic.Lin.ofGood _ _ _ q35 _ _ _ (Tropic.spot_intro q4 q39 8 q21 63 rfl rfl) q420
                                                   have q422 := Tropic.Lin.plus _ _ _ _ _ q418 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 8))) q421
                                                   have q432 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q104 _ q40) _ (@Tropic.Mag.plus q4 q39 q104 _ (@Tropic.Mag.marked q4 q39 q104 q12 _ q225
                                                     (@Tropic.Mag.rightMark q4 q104 _ q12 q135)) _ (@Tropic.Mag.weak q4 q39 q104 q44 q12 _ (Tropic.spot_intro q4 q39 9 q12 63 rfl rfl) _ _ q225 (Tropic.Step.cost_lb q4 q12)
                                                     (Tropic.Step.cmp_z _ _ _ _ q227) (Tropic.Mag.twoMark q4 q104)))
                                                   have q433 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) _ _ (Tropic.spot_intro q4 q39 9 q12 63 rfl rfl) q224 q9 _ q432 (@Tropic.checked q4 q39 _ 63 rfl rfl)
                                                   have q434 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q104 _ q40) _ (@Tropic.Mag.plus q4 q39 q104 _ (@Tropic.Mag.marked q4 q39 q104 _ _ q234 (@Tropic.Mag.rightMark q4 q104 _ _
                                                     (Tropic.Mag.leftMark _ _ _ _ q134))) _ (@Tropic.Mag.weak q4 q39 q104 q44 _ _ q232 _ _ q234 (Tropic.Step.cost_lb q4 (Scale.v (d z))) (Tropic.Step.cmp_z _ _ _ _ q236)
                                                     (Tropic.Mag.twoMark q4 q104)))
                                                   have q435 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) _ _ q232 q233 q9 _ q434 (@Tropic.checked q4 q39 _ 63 rfl rfl)
                                                   have q437 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q104 _ q40) _ (@Tropic.Mag.plus q4 q39 q104 _ (@Tropic.Mag.marked q4 q39 q104 _ _ (@Tropic.spot_intro q4 q39 14 _ 63 rfl rfl)
                                                     (@Tropic.Mag.rightMark q4 q104 _ _ q134)) _ (@Tropic.Mag.weak q4 q39 q104 q44 _ _ q240 _ _ (@Tropic.spot_intro q4 q39 14 _ 63 rfl rfl) (Tropic.Step.cost_lb q4 (Scale.v (buoy z)))
                                                     (Tropic.Step.cmp_z _ _ _ _ q243) (Tropic.Mag.twoMark q4 q104)))
                                                   have q438 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) _ _ q240 q243 q9 _ q437 (@Tropic.checked q4 q39 _ 63 rfl rfl)
                                                   have q439 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q39 15 q2.bar 63 rfl rfl) _ _ (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) (@And.right _ _ (@Settings.on_r q2))
                                                     (Tropic.Step.cmp_z _ _ _ _ q7) (@Tropic.Mag.rightMark q4 q104 _ q8 (@Tropic.Mag.leftMark q4 q104 _ q13 (@Tropic.Mag.leftMark q4 q104 q14 q5 (Tropic.Mag.rootMark q4 q104))))
                                                   have q440 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) _ _ (Tropic.spot_intro q4 q39 15 q2.bar 63 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                     (@gaps_buoy z))) q9 _ q439 (@Tropic.checked q4 q39 _ 63 rfl rfl)
                                                   have q442 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q39 17 _ 63 rfl rfl) (@Tropic.Mag.rightMark q4 q104 _ q13 (@Tropic.Mag.leftMark q4 q104 q14 q5
                                                     (Tropic.Mag.rootMark q4 q104)))
                                                   have q443 := Tropic.Mag.plus _ _ _ _ q442 _ (@Tropic.Mag.weak q4 q39 q104 q44 q13 _ (Tropic.spot_intro q4 q39 16 q13 63 rfl rfl) _ _ (@Tropic.spot_intro q4 q39 17 _ 63 rfl rfl)
                                                     (@Tropic.Step.cost_lb q4 q13) (@Tropic.Step.cmp_z q4 q8 q13 q6 q66) (Tropic.Mag.twoMark q4 q104))
                                                   have q444 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q104 _ q40) _ q443
                                                   have q445 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) _ _ (Tropic.spot_intro q4 q39 16 q13 63 rfl rfl) q66 q9 _ q444 (@Tropic.checked q4 q39 _ 63 rfl rfl)
                                                   have q446 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q104 _ q40) _ (@Tropic.Mag.plus q4 q39 q104 _ (@Tropic.Mag.marked q4 q39 q104 q10 _ q71 (@Tropic.Mag.leftMark q4 q104 q10 q11
                                                     (Tropic.Mag.leftMark _ _ _ _ q135))) _ (@Tropic.Mag.weak q4 q39 q104 q44 q10 _ (Tropic.spot_intro q4 q39 18 q10 63 rfl rfl) _ _ q71 (Tropic.Step.cost_lb q4 q10)
                                                     (Tropic.Step.cmp_z _ _ _ _ q70) (Tropic.Mag.twoMark q4 q104)))
                                                   have q447 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) _ _ (Tropic.spot_intro q4 q39 18 q10 63 rfl rfl) q70 q9 _ q446 (@Tropic.checked q4 q39 _ 63 rfl rfl)
                                                   have q501 := @Iff.mp _ (Tropic.Good q4 true true q35) (Tropic.Op.leSub q4 (HB.b (Slot.I s)) q11) (@And.left _ _ hs)
                                                   have q502 := Tropic.Lin.ofGood _ _ _ q37 _ _ _ (Tropic.spot_intro q4 q39 49 q35 63 rfl rfl) q501
                                                   have q503 := Tropic.Lin.ofGood _ _ _ q37 _ _ _ (Tropic.spot_intro q4 q39 8 q21 63 rfl rfl) q420
                                                   have q504 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 49))) q502 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 8))) q503
                                                   have q509 := fun (q507 : Tropic.Good q4 true true q37) => Iff.mp (Tropic.Op.ltNot q4 q36 (HB.b (Slot.I s))) (HB.lt (Slot.I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ q36) q507)
                                                   have q511 := fun (q500 : ¬Tropic.Cmp q4 q44 q37 q11) => have q505 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q39 7 q11 63 rfl rfl) q500 :);
                                                     have q506 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q39 _ q37 _ q411) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 7))) q505 :);
                                                     (Tropic.Lin.finish q4 q39 true q37 true (Tropic.Pack.spot (Nat.pow 63 51)) (Tropic.spot_intro q4 q39 51 q37 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 49)) (Tropic.Pack.spot (Nat.pow 63 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 50))))
                                                        (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 51)) (Tropic.Pack.spot (Nat.pow 63 52))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                        (Nat.pow 63 50))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 53)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                        (Tropic.Pack.spot (Nat.pow 63 52)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 8)) (Tropic.Pack.spot (Nat.pow 63 53))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                        (Nat.pow 63 50)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 49))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                        (Nat.pow 63 8))))) (Tropic.Lin.plus _ _ _ _ _ q506 _ q504) 1 (@Tropic.checked q4 q39 _ 63 rfl rfl) q509 :)
                                                   have q515 := fun (q512 : Tropic.Good q4 false false q37) => have q513 := (@Iff.mpr _ (Tropic.Good q4 true true q37) (Tropic.Op.leSub q4 (HB.b (Slot.I s)) q36)
                                                     (Tropic.Step.of_zero _ _ true q512) :); (Iff.mp (Tropic.Op.ltNot q4 q36 (HB.b (Slot.I s))) (HB.lt (Slot.I s)) q513 :)
                                                   have q516 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q39 51 q37 63 rfl rfl) _ _ (Tropic.spot_intro q4 q39 7 q11 63 rfl rfl) (Classical.byContradiction q511) q515
                                                     (Tropic.Mag.twoMark q4 q104)
                                                   have q534 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (Tropic.spot_intro q4 q39 49 q35 63 rfl rfl) q501
                                                   have q535 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (Tropic.spot_intro q4 q39 51 q37 63 rfl rfl) (Classical.byContradiction q416)
                                                   have q536 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 51)) q535 2
                                                   have q537 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 49))) q534 _ q536
                                                   have q564 := Tropic.checked q4 q39 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                     (Nat.pow 63 42)) (Tropic.Pack.spot (Nat.pow 63 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 38))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                     (Nat.pow 63 43)) (Tropic.Pack.spot (Nat.pow 63 41))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 42)))))) (Tropic.Pack.spot (Nat.pow 63 31))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                     (Nat.pow 63 41)) (Tropic.Pack.spot (Nat.pow 63 43)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 38)) 1))) 63 rfl rfl
                                                   have q578 := Tropic.Lin.ofGood _ _ false q15 true _ _ (@Tropic.spot_intro q4 q39 26 _ 63 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ _) (@cast_fullBill z s p))
                                                   have q591 := Tropic.Lin.rzPlus _ _ _ q160 _ (@Tropic.Lin.rzPlus q4 q39 _ (@Tropic.Lin.radd q4 q39 _ _ q309 _ _ (@Tropic.spot_intro q4 q39 46 _ 63 rfl rfl) q28 _
                                                     (@Tropic.spot_intro q4 q39 47 q28 63 rfl rfl) rfl) _ (@Tropic.Lin.radd q4 q39 q38 _ (@Tropic.spot_intro q4 q39 54 q38 63 rfl rfl) q28 _ (@Tropic.spot_intro q4 q39 47 q28 63 rfl rfl) q19 _
                                                     (Tropic.spot_intro q4 q39 5 q19 63 rfl rfl) (@Tropic.Op.subRow q4 q19 q28)))
                                                   have q592 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q4 q39 _ (@Tropic.Lin.rzNeg q4 q39 _ q405) _ (@Tropic.Lin.radd q4 q39 q33 _ (Tropic.spot_intro q4 q39 44 q33 63 rfl rfl) q11 _
                                                     (Tropic.spot_intro q4 q39 7 q11 63 rfl rfl) _ _ q309 (@Tropic.Op.subRow q4 _ q11))) _ q410
                                                   have q593 := Tropic.Lin.ofZero _ _ false q19 _ (Tropic.Lin.rzPlus _ _ _ q591 _ q592)
                                                   have q607 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q4 q39 _ q160 _ (@Tropic.Lin.radd q4 q39 _ _ q309 _ _ (@Tropic.spot_intro q4 q39 46 _ 63 rfl rfl) q28 _
                                                     (@Tropic.spot_intro q4 q39 47 q28 63 rfl rfl) rfl)) _ (@Tropic.Lin.rzPlus q4 q39 _ (@Tropic.Lin.radd q4 q39 _ _ (@Tropic.spot_intro q4 q39 55 _ 63 rfl rfl) q19 _
                                                     (Tropic.spot_intro q4 q39 5 q19 63 rfl rfl) _ _ q309 (@Tropic.Op.subRow q4 _ q19)) _ (@Tropic.Lin.radd q4 q39 q38 _ (Tropic.spot_intro q4 q39 54 q38 63 rfl rfl) q28 _
                                                     (@Tropic.spot_intro q4 q39 47 q28 63 rfl rfl) q19 _ (Tropic.spot_intro q4 q39 5 q19 63 rfl rfl) (@Tropic.Op.subRow q4 q19 q28)))
                                                   have q609 := Tropic.spot_intro q4 q39 55 (Tropic.Op.sub q4 (Slot.t s) q19) 63 rfl rfl
                                                   have q610 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (Slot.t s) q19)) (Tropic.Op.leSub q4 (Slot.t s) q19) (@And.left _ _ (@ratioBill_load z s))
                                                   have q632 := Tropic.checked q4 q39 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                     (Nat.pow 63 49)) (Tropic.Pack.spot (Nat.pow 63 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 50)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                     (Tropic.Pack.spot (Nat.pow 63 51)) (Tropic.Pack.spot (Nat.pow 63 52))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 50))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 53)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 52)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                     (Tropic.Pack.spot (Nat.pow 63 8)) (Tropic.Pack.spot (Nat.pow 63 53))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 50)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 7))))
                                                     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 51)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 8))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                     (Nat.pow 63 49)) 1))) 63 rfl rfl
                                                   have q647 := Tropic.Lin.rzPlus _ _ _ q405 _ (@Tropic.Lin.rzNeg q4 q39 _ (@Tropic.Lin.radd q4 q39 q37 _ (Tropic.spot_intro q4 q39 51 q37 63 rfl rfl) q36 _
                                                     (Tropic.spot_intro q4 q39 52 q36 63 rfl rfl) _ _ q404 (@Tropic.Op.subRow q4 _ q36)))
                                                   have q650 := Tropic.Lin.ofGood _ _ _ q36 _ _ _ (Tropic.spot_intro q4 q39 49 q35 63 rfl rfl) q501
                                                   have q651 := Tropic.Lin.ofGood _ _ _ q36 _ _ _ (Tropic.spot_intro q4 q39 51 q37 63 rfl rfl) (Classical.byContradiction q416)
                                                   have q652 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 49))) q650 (Tropic.Pack.spot (Nat.pow 63 51)) q651
                                                   have q654 := fun (q646 : ¬Tropic.Cmp q4 q44 q36 q11) => have q648 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q39 7 q11 63 rfl rfl) q646 :);
                                                     have q649 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q36 _ q647) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 7))) q648 :);
                                                     (Tropic.Lin.finish q4 q39 true q36 true (Tropic.Pack.spot (Nat.pow 63 52)) (Tropic.spot_intro q4 q39 52 q36 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 49)) (Tropic.Pack.spot (Nat.pow 63 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 50)))) (Tropic.Pack.swap
                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 51)) (Tropic.Pack.spot (Nat.pow 63 52))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 50)))))) (Tropic.Pack.swap
                                                        (Tropic.Pack.spot (Nat.pow 63 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 49))) (Tropic.Pack.spot (Nat.pow 63 51))))
                                                        (Tropic.Lin.plus _ _ _ _ _ q649 _ q652) 0 (@Tropic.checked q4 q39 _ 63 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 q122 q36) (@HB.a_pos _)) :)
                                                   have q656 := Tropic.Step.inv_good q4 q36 ((Slot.a s)⁻¹) rfl true true
                                                   have q657 := Tropic.Step.inv_good q4 q36 ((Slot.a s)⁻¹) rfl false false
                                                   have q660 := fun (q655 : Tropic.Good q4 false false q36) => have q658 := (Tropic.Step.of_zero q4 ((Slot.a s)⁻¹) true (Iff.mpr q657 q655) :);
                                                     (@Iff.mp (0 < q36) (¬Tropic.Good q4 true true q36) (Tropic.Op.ltNot q4 q122 q36) (HB.a_pos (Slot.I s)) (Iff.mp q656 q658) :)
                                                   have q661 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q39 52 q36 63 rfl rfl) _ _ (Tropic.spot_intro q4 q39 7 q11 63 rfl rfl) (Classical.byContradiction q654) q660
                                                     (Tropic.Mag.twoMark q4 q14)
                                                   have q700 := Tropic.checked q4 q39 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                     (Nat.pow 63 49)) (Tropic.Pack.spot (Nat.pow 63 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 50)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                     (Tropic.Pack.spot (Nat.pow 63 51)) (Tropic.Pack.spot (Nat.pow 63 52))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 50))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 53)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 52)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                     (Tropic.Pack.spot (Nat.pow 63 8)) (Tropic.Pack.spot (Nat.pow 63 53))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 50)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 7))))
                                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 49))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 51)) 2))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                     (Nat.pow 63 8)) 1))) 63 rfl rfl
                                                   have q707 := Tropic.spot_intro q4 q39 1 (q15 / q16) 63 rfl rfl
                                                   have q708 := Tropic.checked q4 q39 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 0)))) (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 0)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 2)) (Tropic.Pack.spot (Nat.pow 63 3)))
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 4)) (Tropic.Pack.spot
                                                     (Nat.pow 63 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 5))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                     (Tropic.Pack.spot (Nat.pow 63 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 63 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 8)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                     (Nat.pow 63 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 5)))))))) 63 rfl rfl
                                                   have q713 := fun (q1 : ¬Scale.Mod q2.G (load z (Mode.shift a - fullBill z s p))) => have q41 := (Tropic.Mag.ofUnit _ _ q14 _ (@Tropic.Mag.ofMul q4 q39 q15 _
                                                     (@Tropic.spot_intro q4 q39 2 q15 63 rfl rfl) q17 _ (@Tropic.spot_intro q4 q39 3 q17 63 rfl rfl) _ _ (@Tropic.spot_intro q4 q39 1 _ 63 rfl rfl) (@Tropic.Op.divRow q4 q15 q16)
                                                     (@Tropic.Step.cmp_z q4 q10 _ q6 q1)) :); have q42 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q14 _ q40) _ q41 :); have q50 := (fun (q48 : Tropic.Good q4 false false q15) =>
                                                     Tropic.Step.cmp_z q4 q10 (q15 / q16) q6 q1 (@Tropic.Step.prod_left q4 q15 q17 _ (@Tropic.Op.divRow q4 q15 q16) q48) :); have q78 := (fun (q47 : Tropic.Cmp q4 q44 q15 q22) =>
                                                     have q55 := (Tropic.Step.prod_nz q4 q22 q17 (q22 / q16) (Tropic.Op.divRow q4 q22 q16) (Tropic.Step.cmp_link _ _ _ _ q47 q50) q54 :); have q56 := (Tropic.Mag.ofMul _ _ _ _
                                                     (Tropic.spot_intro q4 q39 22 q22 63 rfl rfl) _ _ (Tropic.spot_intro q4 q39 3 q17 63 rfl rfl) _ _ (@Tropic.spot_intro q4 q39 27 _ 63 rfl rfl) (Tropic.Op.divRow q4 q22 q16) q55 :);
                                                     have q57 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 q10 (Scale.v (buoy z))) q8) q13) _ (Tropic.Mag.negUnit _ _ _ q56) :);
                                                     have q58 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q39 _ _ (@Tropic.Mag.ofMul q4 q39 q15 _ (Tropic.spot_intro q4 q39 2 q15 63 rfl rfl) q17 _
                                                     (Tropic.spot_intro q4 q39 3 q17 63 rfl rfl) _ _ (@Tropic.spot_intro q4 q39 1 _ 63 rfl rfl) (@Tropic.Op.divRow q4 q15 q16) (@Tropic.Step.cmp_z q4 q10 _ q6 q1))) _ q57 :);
                                                     have q61 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 q39 27 _ 63 rfl rfl) _ _ (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) h q55 (Tropic.Mag.rightMark _ _ _ _ q60) :);
                                                     have q62 := (Tropic.Mag.plus _ _ _ _ q61 _ (@Tropic.Mag.weak q4 q39 _ q44 q15 _ (Tropic.spot_intro q4 q39 2 q15 63 rfl rfl) q22 _ (Tropic.spot_intro q4 q39 22 q22 63 rfl rfl) q47 q50
                                                     (@Tropic.Mag.twoMark q4 _)) :); have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) _ _ (@Tropic.spot_intro q4 q39 1 _ 63 rfl rfl) q1 q9 _
                                                     (Tropic.Mag.plus _ _ _ _ q58 _ q62) (@Tropic.checked q4 q39 _ 63 rfl rfl) :); have q69 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q63 q64) q68 :); (Tropic.Mag.finish _ _
                                                     (Tropic.Mag.joinOut _ _ _ _ q69 q76) :) :); have q79 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q39 22 q22 63 rfl rfl) q78 :); have q82 := (Tropic.Lin.plus _ _ _ _
                                                     (Tropic.Pack.spot (Nat.pow 63 22)) q79 (Tropic.Pack.spot (Nat.pow 63 23)) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q80 q81) :); have q83 := (Tropic.Lin.plus _ _ _ _ _
                                                     (Tropic.Lin.ofZero _ _ false q15 _ q46) _ q82 :); have q195 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q39 q10 _ (Tropic.Mag.negUnit _ _ _ q169)) _
                                                     (@Tropic.Mag.ofUnit q4 q39 q10 _ (@Tropic.Mag.ofMul q4 q39 q15 _ (Tropic.spot_intro q4 q39 2 q15 63 rfl rfl) q17 _ (Tropic.spot_intro q4 q39 3 q17 63 rfl rfl) _ _
                                                     (@Tropic.spot_intro q4 q39 1 _ 63 rfl rfl) (@Tropic.Op.divRow q4 q15 q16) (@Tropic.Step.cmp_z q4 q10 _ q6 q1))) :); have q211 := (Tropic.Mag.plus _ _ _ _ q171 _
                                                     (@Tropic.Mag.ofUnit q4 q39 q170 _ (@Tropic.Mag.ofMul q4 q39 q15 _ (Tropic.spot_intro q4 q39 2 q15 63 rfl rfl) q17 _ (Tropic.spot_intro q4 q39 3 q17 63 rfl rfl) _ _
                                                     (@Tropic.spot_intro q4 q39 1 _ 63 rfl rfl) (@Tropic.Op.divRow q4 q15 q16) (@Tropic.Step.cmp_z q4 q10 _ q6 q1))) :); have q575 := (fun (q84 : Tropic.Cmp q4 q44 q15 q23) =>
                                                     have q102 := (Tropic.Step.prod_nz q4 q23 q25 q26 rfl (Tropic.Step.cmp_link _ _ _ _ q84 q50) (Tropic.Step.cmp_link _ q44 _ _ q98 q101) :); have q103 := (Tropic.Mag.ofMul _ _ _ _
                                                     (Tropic.spot_intro q4 q39 24 q23 63 rfl rfl) _ _ (Tropic.spot_intro q4 q39 31 q25 63 rfl rfl) _ _ (Tropic.spot_intro q4 q39 36 q26 63 rfl rfl) rfl q102 :);
                                                     have q105 := (Tropic.Mag.ofUnit _ _ q104 _ (Tropic.Mag.negUnit _ _ _ q103) :); have q106 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q39 _ _ (@Tropic.Mag.ofMul q4 q39 q15 _
                                                     (Tropic.spot_intro q4 q39 2 q15 63 rfl rfl) q17 _ (Tropic.spot_intro q4 q39 3 q17 63 rfl rfl) _ _ (@Tropic.spot_intro q4 q39 1 _ 63 rfl rfl) (@Tropic.Op.divRow q4 q15 q16)
                                                     (@Tropic.Step.cmp_z q4 q10 _ q6 q1))) _ q105 :); have q107 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q39 _ _ q40) _ q106 :); have q108 := (Tropic.Step.prod_nz _ q26 _ q27
                                                     (Tropic.Op.divRow q4 q26 q16) q102 q54 :); have q109 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q4 q39 36 q26 63 rfl rfl) _ _ (Tropic.spot_intro q4 q39 3 q17 63 rfl rfl) _ _
                                                     (Tropic.spot_intro q4 q39 34 q27 63 rfl rfl) (Tropic.Op.divRow q4 q26 q16) q108 :); have q110 := (Tropic.Mag.ofUnit _ _ q104 _ (Tropic.Mag.negUnit _ _ _ q109) :); have q127 := (fun
                                                     (q116 : Tropic.Good q4 true true q27) => Tropic.Step.prod_nz _ q26 _ _ (Tropic.Op.divRow q4 q26 q16) q102 q54 (Tropic.Step.sign_zero _ _ q125 q116) :); have q129 := (fun
                                                     (q111 : ¬Tropic.Promo q4 true q27 (q29 * q30)) => have q114 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 33))) (@Tropic.Lin.ofNotPromo q4 q39 q27 _ _ _
                                                     (@Tropic.spot_intro q4 q39 33 _ 63 rfl rfl) q111) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 32))) (Tropic.Lin.ofGood _ _ _ q27 _ _ _ q112 q113) :);
                                                     have q115 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q39 _ q27 _ (@Tropic.Lin.radd q4 q39 _ _ (@Tropic.spot_intro q4 q39 32 _ 63 rfl rfl) _ _
                                                     (@Tropic.spot_intro q4 q39 33 _ 63 rfl rfl) q27 _ (Tropic.spot_intro q4 q39 34 q27 63 rfl rfl) (@Tropic.Op.subRow q4 q27 _))) _ q114 :); (Tropic.Lin.finish q4 q39 true q27 true
                                                     (Tropic.Pack.spot (Nat.pow 63 34)) (Tropic.spot_intro q4 q39 34 q27 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 32)) (Tropic.Pack.spot
                                                     (Nat.pow 63 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 34)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 33))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 63 32))))) q115 0 (@Tropic.checked q4 q39 _ 63 rfl rfl) q127 :) :); have q130 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q129) :);
                                                     have q131 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q4 q39 37 q29 63 rfl rfl) _ _ (Tropic.spot_intro q4 q39 38 q30 63 rfl rfl) _ _ (@Tropic.spot_intro q4 q39 33 _ 63 rfl rfl) rfl
                                                     (Tropic.Step.cmp_link _ q44 _ _ q130 q108) :); have q132 := (Tropic.Mag.plus _ _ _ _ q110 _ (Tropic.Mag.ofUnit _ _ q104 _ q131) :); have q140 := (Tropic.Mag.plus _ _ _ _ q107 _
                                                     (Tropic.Mag.plus _ _ _ _ q132 _ q139) :); have q143 := (fun (q141 : Tropic.Good q4 false false q30) => Tropic.Step.cmp_link _ q44 _ _ q130 q108
                                                     (@Tropic.Step.prod_right q4 q29 q30 _ rfl q141) :); have q173 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q39 q170 _ (@Tropic.Mag.ofMul q4 q39 q15 _
                                                     (Tropic.spot_intro q4 q39 2 q15 63 rfl rfl) q17 _ (Tropic.spot_intro q4 q39 3 q17 63 rfl rfl) _ _ (@Tropic.spot_intro q4 q39 1 _ 63 rfl rfl) (@Tropic.Op.divRow q4 q15 q16)
                                                     (@Tropic.Step.cmp_z q4 q10 _ q6 q1))) _ (@Tropic.Mag.ofUnit q4 q39 q170 _ (Tropic.Mag.negUnit _ _ _ q103)) :); have q182 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 q39 q170 _
                                                     (@Tropic.Mag.ofUnit q4 q39 q170 _ (Tropic.Mag.negUnit _ _ _ q109)) _ (@Tropic.Mag.ofUnit q4 q39 q170 _ q131)) _ (Tropic.Mag.plus _ _ _ _ q177 _ q181) :);
                                                     have q183 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q172 _ q173) _ q182 :); have q196 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q194 _ q195) _
                                                     (@Tropic.Mag.plus q4 q39 q10 _ (@Tropic.Mag.ofUnit q4 q39 q10 _ (Tropic.Mag.negUnit _ _ _ q103)) _ (@Tropic.Mag.plus q4 q39 q10 _ (@Tropic.Mag.ofUnit q4 q39 q10 _
                                                     (Tropic.Mag.negUnit _ _ _ q109)) _ (@Tropic.Mag.ofUnit q4 q39 q10 _ q131))) :); have q200 := (fun (q198 : Tropic.Good q4 false false q29) => Tropic.Step.cmp_link _ q44 _ _ q130 q108
                                                     (@Tropic.Step.prod_left q4 q29 q30 _ rfl q198) :); have q212 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q210 _ q211) _ (@Tropic.Mag.plus q4 q39 q170 _
                                                     (@Tropic.Mag.plus q4 q39 q170 _ (@Tropic.Mag.ofUnit q4 q39 q170 _ (Tropic.Mag.negUnit _ _ _ q103)) _ (@Tropic.Mag.ofUnit q4 q39 q170 _ (Tropic.Mag.negUnit _ _ _ q109))) _
                                                     (@Tropic.Mag.plus q4 q39 q170 _ (@Tropic.Mag.ofUnit q4 q39 q170 _ q131) _ q177)) :); have q217 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q39 2 q15 63 rfl rfl) _ _
                                                     (Tropic.spot_intro q4 q39 24 q23 63 rfl rfl) q84 q50 (Tropic.Mag.twoMark q4 q170) :); have q280 := (fun (q168 : Tropic.Cmp q4 q44 q29 q17) => have q201 := (Tropic.Mag.weak _ _ _ _ _ _
                                                     (Tropic.spot_intro q4 q39 37 q29 63 rfl rfl) _ _ (Tropic.spot_intro q4 q39 3 q17 63 rfl rfl) q168 q200 (Tropic.Mag.twoMark q4 q10) :); have q206 := (fun
                                                     (q193 : Tropic.Cmp q4 q44 q30 q25) => have q202 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q39 38 q30 63 rfl rfl) _ _ (Tropic.spot_intro q4 q39 31 q25 63 rfl rfl) q193 q143
                                                     (Tropic.Mag.twoMark q4 q10) :); have q203 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 q39 q10 _ (@Tropic.Mag.weak q4 q39 q10 q44 q15 _
                                                     (Tropic.spot_intro q4 q39 2 q15 63 rfl rfl) q23 _ (Tropic.spot_intro q4 q39 24 q23 63 rfl rfl) q84 q50 (@Tropic.Mag.twoMark q4 q10)) _ (@Tropic.Mag.weak q4 q39 q10 q44 q27 _
                                                     (Tropic.spot_intro q4 q39 34 q27 63 rfl rfl) _ _ (@Tropic.spot_intro q4 q39 33 _ 63 rfl rfl) q130 q108 (@Tropic.Mag.twoMark q4 q10))) _ (Tropic.Mag.plus _ _ _ _ q201 _ q202) :);
                                                     have q204 := (Tropic.Mag.plus _ _ _ _ q196 _ (Tropic.Mag.plus _ _ _ _ q197 _ q203) :); have q205 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) _ _
                                                     (@Tropic.spot_intro q4 q39 1 _ 63 rfl rfl) q1 q9 _ q204 (@Tropic.checked q4 q39 _ 63 rfl rfl) :); (Tropic.Mag.finish _ _ q205 :) :); have q207 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                     (Tropic.spot_intro q4 q39 31 q25 63 rfl rfl) q206 :); have q208 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q30 _ q192) (Tropic.Pack.spot (Nat.pow 63 31)) q207 :);
                                                     have q258 := (fun (q209 : Tropic.Cmp q4 q44 q30 q31) => have q216 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q39 41 q31 63 rfl rfl) _ _
                                                     (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) (mod_rd z) (Tropic.Step.cmp_link _ _ _ _ q209 q143) q215 :); have q218 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 q39 q170 _ q181 _
                                                     (@Tropic.Mag.times q4 q39 q170 _ (@Tropic.Mag.strong q4 q39 q170 _ q6 _ (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) _ _ q174 q175 q9) 4)) _ (Tropic.Mag.plus _ _ _ _ q216 _ q217) :);
                                                     have q219 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 q39 q170 _ (@Tropic.Mag.weak q4 q39 q170 q44 q27 _ (Tropic.spot_intro q4 q39 34 q27 63 rfl rfl) _ _
                                                     (@Tropic.spot_intro q4 q39 33 _ 63 rfl rfl) q130 q108 (Tropic.Mag.twoMark q4 q170)) _ (@Tropic.Mag.weak q4 q39 q170 q44 q29 _ (Tropic.spot_intro q4 q39 37 q29 63 rfl rfl) q17 _
                                                     (Tropic.spot_intro q4 q39 3 q17 63 rfl rfl) q168 q200 (Tropic.Mag.twoMark q4 q170))) _ (@Tropic.Mag.plus q4 q39 q170 _ (@Tropic.Mag.weak q4 q39 q170 q44 q30 _
                                                     (Tropic.spot_intro q4 q39 38 q30 63 rfl rfl) q31 _ (Tropic.spot_intro q4 q39 41 q31 63 rfl rfl) q209 q143 (Tropic.Mag.twoMark q4 q170)) _ (@Tropic.Mag.weak q4 q39 q170 q44 q6 _
                                                     (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) q25 _ (Tropic.spot_intro q4 q39 31 q25 63 rfl rfl) (Classical.byContradiction q157) q9 (Tropic.Mag.twoMark q4 q170))) :);
                                                     have q220 := (Tropic.Mag.plus _ _ _ _ q212 _ (Tropic.Mag.plus _ _ _ _ q218 _ q219) :); have q221 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) _ _
                                                     (@Tropic.spot_intro q4 q39 1 _ 63 rfl rfl) q1 q9 _ q220 (@Tropic.checked q4 q39 _ 63 rfl rfl) :); have q231 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q221 q223) q230 :);
                                                     have q247 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q231 q239) q246 :); have q254 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q247 q249) q253 :);
                                                     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q254 q256) :) :); have q259 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q39 41 q31 63 rfl rfl) q258 :);
                                                     have q263 := (fun (q191 : ¬Tropic.Cmp q4 q44 q30 q32) => have q260 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q39 43 q32 63 rfl rfl) q191 :);
                                                     have q261 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 41)) q259 (Tropic.Pack.spot (Nat.pow 63 43)) q260 :); (Tropic.Lin.finish q4 q39 false q30 false (Tropic.Pack.spot
                                                     (Nat.pow 63 38)) (Tropic.spot_intro q4 q39 38 q30 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                     (Nat.pow 63 42)) (Tropic.Pack.spot (Nat.pow 63 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 38))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                     (Nat.pow 63 43)) (Tropic.Pack.spot (Nat.pow 63 41))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 42)))))) (Tropic.Pack.spot (Nat.pow 63 31))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                     (Nat.pow 63 41)) (Tropic.Pack.spot (Nat.pow 63 43)))) (Tropic.Lin.plus _ _ _ _ _ q208 _ q261) 0 (@Tropic.checked q4 q39 _ 63 rfl rfl) q143 :) :); have q266 := (fun
                                                     (q190 : Tropic.Good q4 true false q32) => have q264 := (Tropic.Step.sign_zero _ _ q190 (@Iff.mp _ _ (@Tropic.Op.leSub q4 _ q31) (@diff_le z p)) :); (Tropic.Step.cmp_link _ _ _ _
                                                     (Classical.byContradiction q263) q143 q264 :) :); have q268 := (fun (q184 : ¬Tropic.Cmp q4 q44 q32 q31) => have q187 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                     (Tropic.spot_intro q4 q39 41 q31 63 rfl rfl) q184 :); have q188 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 42)) q186 (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 63 41))) q187 :); have q189 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q39 _ q32 _ (@Tropic.Lin.radd q4 q39 q32 _ (Tropic.spot_intro q4 q39 43 q32 63 rfl rfl) q31 _
                                                     (Tropic.spot_intro q4 q39 41 q31 63 rfl rfl) _ _ (@Tropic.spot_intro q4 q39 42 _ 63 rfl rfl) (@Tropic.Op.subRow q4 _ q31))) _ q188 :); (Tropic.Lin.finish q4 q39 true q32 false
                                                     (Tropic.Pack.spot (Nat.pow 63 43)) (Tropic.spot_intro q4 q39 43 q32 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 43)) (Tropic.Pack.spot
                                                     (Nat.pow 63 41))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 42)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 42)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 63 41))))) q189 0 (@Tropic.checked q4 q39 _ 63 rfl rfl) q266 :) :); have q269 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q263) q143 :);
                                                     have q270 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q268) q269 :); have q271 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q39 41 q31 63 rfl rfl) _ _
                                                     (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) (mod_rd z) q270 q215 :); have q272 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q4 q39 q170 _ (@Tropic.Mag.strong q4 q39 q170 _ q6 _
                                                     (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) _ _ q174 q175 q9) 4) _ q271 :); have q273 := (Tropic.Mag.plus _ _ _ _ q272 _ (@Tropic.Mag.plus q4 q39 q170 _ q217 _
                                                     (@Tropic.Mag.weak q4 q39 q170 q44 q27 _ (Tropic.spot_intro q4 q39 34 q27 63 rfl rfl) _ _ (@Tropic.spot_intro q4 q39 33 _ 63 rfl rfl) q130 q108 (Tropic.Mag.twoMark q4 q170))) :);
                                                     have q274 := (Tropic.Mag.plus _ _ _ _ q273 _ (@Tropic.Mag.plus q4 q39 q170 _ (@Tropic.Mag.plus q4 q39 q170 _ (@Tropic.Mag.weak q4 q39 q170 q44 q29 _
                                                     (Tropic.spot_intro q4 q39 37 q29 63 rfl rfl) q17 _ (Tropic.spot_intro q4 q39 3 q17 63 rfl rfl) q168 q200 (Tropic.Mag.twoMark q4 q170)) _ (@Tropic.Mag.weak q4 q39 q170 q44 q30 _
                                                     (Tropic.spot_intro q4 q39 38 q30 63 rfl rfl) q32 _ (Tropic.spot_intro q4 q39 43 q32 63 rfl rfl) (Classical.byContradiction q263) q143 (Tropic.Mag.twoMark q4 q170))) _
                                                     (@Tropic.Mag.plus q4 q39 q170 _ (@Tropic.Mag.weak q4 q39 q170 q44 q6 _ (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) q25 _ (Tropic.spot_intro q4 q39 31 q25 63 rfl rfl)
                                                     (Classical.byContradiction q157) q9 (Tropic.Mag.twoMark q4 q170)) _ (@Tropic.Mag.weak q4 q39 q170 q44 q32 _ (Tropic.spot_intro q4 q39 43 q32 63 rfl rfl) q31 _
                                                     (Tropic.spot_intro q4 q39 41 q31 63 rfl rfl) (Classical.byContradiction q268) q269 (Tropic.Mag.twoMark q4 q170)))) :); have q275 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                     (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) _ _ (@Tropic.spot_intro q4 q39 1 _ 63 rfl rfl) q1 q9 _ (Tropic.Mag.plus _ _ _ _ q183 _ q274) (@Tropic.checked q4 q39 _ 63 rfl rfl) :);
                                                     have q276 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q275 q223) q230 :); have q277 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q276 q239) q246 :);
                                                     have q278 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q277 q249) q253 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q278 q256) :) :);
                                                     have q281 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q39 3 q17 63 rfl rfl) q280 :); have q282 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 63 3))) q281 2 :); have q294 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q39 q14 _ q131) _ q293 :); have q295 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q39 q14 _
                                                     (Tropic.Mag.negUnit _ _ _ q109)) _ q294 :); have q296 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 q39 q14 _ (Tropic.Mag.ofUnit _ _ q14 _ q40) _ (@Tropic.Mag.plus q4 q39 q14 _ q41 _
                                                     (@Tropic.Mag.ofUnit q4 q39 q14 _ (Tropic.Mag.negUnit _ _ _ q103)))) _ q295 :); have q298 := (Tropic.Mag.plus _ _ _ _ q297 _ (@Tropic.Mag.plus q4 q39 q14 _
                                                     (@Tropic.Mag.weak q4 q39 q14 q44 q15 _ (Tropic.spot_intro q4 q39 2 q15 63 rfl rfl) q23 _ (Tropic.spot_intro q4 q39 24 q23 63 rfl rfl) q84 q50 (Tropic.Mag.twoMark q4 q14)) _
                                                     (@Tropic.Mag.weak q4 q39 q14 q44 q27 _ (Tropic.spot_intro q4 q39 34 q27 63 rfl rfl) _ _ (@Tropic.spot_intro q4 q39 33 _ 63 rfl rfl) q130 q108 (Tropic.Mag.twoMark q4 q14))) :);
                                                     have q352 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q39 q170 _ q131) _ q351 :); have q353 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q39 q170 _
                                                     (Tropic.Mag.negUnit _ _ _ q109)) _ q352 :); have q396 := (fun (q290 : Tropic.Cmp q4 q44 q30 q25) => have q307 := (Tropic.Mag.weak _ _ _ _ _ _
                                                     (Tropic.spot_intro q4 q39 38 q30 63 rfl rfl) _ _ (Tropic.spot_intro q4 q39 31 q25 63 rfl rfl) q290 q143 (Tropic.Mag.twoMark q4 q14) :); have q347 := (fun
                                                     (q305 : Tropic.Cmp q4 q44 q29 q33) => have q306 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q39 37 q29 63 rfl rfl) _ _ (Tropic.spot_intro q4 q39 44 q33 63 rfl rfl) q305 q200
                                                     (Tropic.Mag.twoMark q4 q14) :); have q319 := (fun (q317 : Tropic.Good q4 true false q33) => have q318 := (Tropic.Step.sign_zero _ _ q317 (@Iff.mp _ _ (@Tropic.Op.leSub q4 _ q11)
                                                     (@And.right _ _ (@And.right _ _ hs))) :); (Tropic.Step.cmp_link _ _ _ _ q305 q200 q318 :) :); have q321 := (fun (q308 : ¬Tropic.Promo q4 true q33 q11) =>
                                                     have q314 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q39 7 q11 63 rfl rfl) q308 :); have q315 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 45)) q313
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 7))) q314 :); have q316 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q39 _ q33 _ (@Tropic.Lin.radd q4 q39 q33 _
                                                     (Tropic.spot_intro q4 q39 44 q33 63 rfl rfl) q11 _ (Tropic.spot_intro q4 q39 7 q11 63 rfl rfl) _ _ (@Tropic.spot_intro q4 q39 45 _ 63 rfl rfl) (@Tropic.Op.subRow q4 _ q11))) _ q315 :);
                                                     (Tropic.Lin.finish q4 q39 true q33 false (Tropic.Pack.spot (Nat.pow 63 44)) (Tropic.spot_intro q4 q39 44 q33 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                     (Tropic.Pack.spot (Nat.pow 63 44)) (Tropic.Pack.spot (Nat.pow 63 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 45)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 45))
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 7))))) q316 0 (@Tropic.checked q4 q39 _ 63 rfl rfl) q319 :) :); have q322 := (Tropic.Step.promo_cmp _ _ _ _
                                                     (Classical.byContradiction q321) :); have q323 := (Tropic.Mag.weak _ _ _ q44 _ _ (Tropic.spot_intro q4 q39 44 q33 63 rfl rfl) _ _ (Tropic.spot_intro q4 q39 7 q11 63 rfl rfl) q322
                                                     (Tropic.Step.cmp_link _ _ _ _ q305 q200) (Tropic.Mag.twoMark q4 q14) :); have q324 := (Tropic.Mag.plus _ _ _ _ q306 _ (Tropic.Mag.plus _ _ _ _ q307 _ q323) :);
                                                     have q325 := (Tropic.Mag.plus _ _ _ _ q296 _ (Tropic.Mag.plus _ _ _ _ q298 _ q324) :); have q326 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) _ _
                                                     (@Tropic.spot_intro q4 q39 1 _ 63 rfl rfl) q1 q9 _ q325 (@Tropic.checked q4 q39 _ 63 rfl rfl) :); have q331 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q326 q328) q330 :);
                                                     have q339 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q331 q336) q338 :); have q346 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q339 q343) q345 :);
                                                     (Tropic.Mag.finish _ _ q346 :) :); have q348 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q39 44 q33 63 rfl rfl) q347 :); have q349 := (Tropic.Lin.times _ _ _ _
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 44))) q348 2 :); have q361 := (fun (q350 : Tropic.Cmp q4 q44 q29 q24) => have q354 := (Tropic.Mag.plus _ _ _ _
                                                     (@Tropic.Mag.plus q4 q39 q170 _ (@Tropic.Mag.weak q4 q39 q170 q44 q24 _ (Tropic.spot_intro q4 q39 29 q24 63 rfl rfl) q25 _ (Tropic.spot_intro q4 q39 31 q25 63 rfl rfl) q98 q101
                                                     (Tropic.Mag.twoMark q4 q170)) _ q217) _ (@Tropic.Mag.plus q4 q39 q170 _ (@Tropic.Mag.weak q4 q39 q170 q44 q27 _ (Tropic.spot_intro q4 q39 34 q27 63 rfl rfl) _ _
                                                     (@Tropic.spot_intro q4 q39 33 _ 63 rfl rfl) q130 q108 (Tropic.Mag.twoMark q4 q170)) _ (@Tropic.Mag.plus q4 q39 q170 _ (@Tropic.Mag.weak q4 q39 q170 q44 q29 _
                                                     (Tropic.spot_intro q4 q39 37 q29 63 rfl rfl) q24 _ (Tropic.spot_intro q4 q39 29 q24 63 rfl rfl) q350 q200 (Tropic.Mag.twoMark q4 q170)) _ (@Tropic.Mag.weak q4 q39 q170 q44 q30 _
                                                     (Tropic.spot_intro q4 q39 38 q30 63 rfl rfl) q25 _ (Tropic.spot_intro q4 q39 31 q25 63 rfl rfl) q290 q143 (Tropic.Mag.twoMark q4 q170)))) :); have q355 := (Tropic.Mag.plus _ _ _ _
                                                     (Tropic.Mag.plus _ _ _ _ q173 _ q353) _ q354 :); have q356 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) _ _
                                                     (@Tropic.spot_intro q4 q39 1 _ 63 rfl rfl) q1 q9 _ q355 (@Tropic.checked q4 q39 _ 63 rfl rfl) :); have q357 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q356 q223) q230 :);
                                                     have q358 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q357 q239) q246 :); have q359 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q358 q249) q253 :);
                                                     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q359 q256) :) :); have q362 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q39 29 q24 63 rfl rfl) q361 :);
                                                     have q363 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 29))) q362 4 :); have q369 := (fun (q299 : ¬Tropic.Cmp q4 q44 q29 q34) =>
                                                     have q364 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q39 48 q34 63 rfl rfl) q299 :); have q365 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 63 48))) q364 2 :); have q366 := (Tropic.Lin.plus _ _ _ _ _ q349 _ (Tropic.Lin.plus _ _ _ _ _ q363 _ q365) :); have q367 := (Tropic.Lin.plus _ _ _ _ _
                                                     (Tropic.Lin.plus _ _ _ _ _ q304 _ q282) _ q366 :); (Tropic.Lin.finish q4 q39 false q29 true (Tropic.Pack.spot (Nat.pow 63 37)) (Tropic.spot_intro q4 q39 37 q29 63 rfl rfl)
                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 46)) 1)
                                                     (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 3)) 1)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 45))
                                                     (Tropic.Pack.spot (Nat.pow 63 46))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 47)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 37)) 1)
                                                     (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 47)) 2)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 44))
                                                     (Tropic.Pack.spot (Nat.pow 63 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 45)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                     (Nat.pow 63 29)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 0)) 1))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                     (Nat.pow 63 48)) (Tropic.Pack.spot (Nat.pow 63 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 7)))) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 3))) 2))
                                                     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 44))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 29))) 4)
                                                     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 48))) 2)))) q367 0 (@Tropic.checked q4 q39 _ 63 rfl rfl) q200 :) :); have q370 := (Tropic.Mag.weak _ _ _ _ _ _
                                                     (Tropic.spot_intro q4 q39 37 q29 63 rfl rfl) _ _ (Tropic.spot_intro q4 q39 48 q34 63 rfl rfl) (Classical.byContradiction q369) q200 (Tropic.Mag.twoMark q4 q14) :);
                                                     have q390 := (Tropic.Mag.plus _ _ _ _ q370 _ (Tropic.Mag.plus _ _ _ _ q307 _ q389) :); have q391 := (Tropic.Mag.plus _ _ _ _ q296 _ (Tropic.Mag.plus _ _ _ _ q298 _ q390) :);
                                                     have q392 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) _ _ (@Tropic.spot_intro q4 q39 1 _ 63 rfl rfl) q1 q9 _ q391
                                                     (@Tropic.checked q4 q39 _ 63 rfl rfl) :); have q393 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q392 q328) q330 :); have q394 := (Tropic.Mag.joinOut _ _ _ _
                                                     (Tropic.Mag.joinOut _ _ _ _ q393 q336) q338 :); have q395 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q394 q343) q345 :); (Tropic.Mag.finish _ _ q395 :) :);
                                                     have q397 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q39 31 q25 63 rfl rfl) q396 :); have q398 := (Tropic.Lin.plus _ _ _ _ _
                                                     (Tropic.Lin.ofZero _ _ false q30 _ q192) (Tropic.Pack.spot (Nat.pow 63 31)) q397 :); have q464 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q39 2 q15 63 rfl rfl) _ _
                                                     (Tropic.spot_intro q4 q39 24 q23 63 rfl rfl) q84 q50 (Tropic.Mag.twoMark q4 q104) :); have q472 := (fun (q283 : Tropic.Cmp q4 q44 q29 q35) => have q402 := (Tropic.Mag.weak _ _ _ _ _ _
                                                     (Tropic.spot_intro q4 q39 37 q29 63 rfl rfl) _ _ (Tropic.spot_intro q4 q39 49 q35 63 rfl rfl) q283 q200 (Tropic.Mag.twoMark q4 q104) :); have q425 := (fun
                                                     (q423 : Tropic.Good q4 true false q35) => have q424 := (Tropic.Step.sign_zero _ _ q423 (@Iff.mp _ _ (@Tropic.Op.leSub q4 _ q11) (@And.left _ _ hs)) :);
                                                     (Tropic.Step.cmp_link _ _ _ _ q283 q200 q424 :) :); have q427 := (fun (q403 : ¬Tropic.Cmp q4 q44 q35 q11) => have q412 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                     (Tropic.spot_intro q4 q39 7 q11 63 rfl rfl) q403 :); have q413 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q35 _ q411) (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 63 7))) q412 :); (Tropic.Lin.finish q4 q39 true q35 false (Tropic.Pack.spot (Nat.pow 63 49)) (Tropic.spot_intro q4 q39 49 q35 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 49)) (Tropic.Pack.spot (Nat.pow 63 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 63 50)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 51)) (Tropic.Pack.spot (Nat.pow 63 52))) (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 63 50))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 53)) 1) (Tropic.Pack.swap
                                                     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 52)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 8)) (Tropic.Pack.spot (Nat.pow 63 53))) (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 63 50)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 7)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 51)) 2) (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 63 8))))) (Tropic.Lin.plus _ _ _ _ _ q413 _ q422) 0 (@Tropic.checked q4 q39 _ 63 rfl rfl) q425 :) :); have q428 := (Tropic.Mag.weak _ _ _ _ _ _
                                                     (Tropic.spot_intro q4 q39 49 q35 63 rfl rfl) _ _ (Tropic.spot_intro q4 q39 7 q11 63 rfl rfl) (Classical.byContradiction q427) (Tropic.Step.cmp_link _ _ _ _ q283 q200)
                                                     (Tropic.Mag.twoMark q4 q104) :); have q450 := (fun (q399 : Tropic.Cmp q4 q44 q30 q31) => have q400 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q39 41 q31 63 rfl rfl) _ _
                                                     (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) (mod_rd z) (Tropic.Step.cmp_link _ _ _ _ q399 q143) q144 :); have q401 := (Tropic.Mag.plus _ _ _ _ q400 _ (@Tropic.Mag.plus q4 q39 q104 _
                                                     (@Tropic.Mag.weak q4 q39 q104 q44 q15 _ (Tropic.spot_intro q4 q39 2 q15 63 rfl rfl) q23 _ (Tropic.spot_intro q4 q39 24 q23 63 rfl rfl) q84 q50 (Tropic.Mag.twoMark q4 q104)) _
                                                     (@Tropic.Mag.weak q4 q39 q104 q44 q27 _ (Tropic.spot_intro q4 q39 34 q27 63 rfl rfl) _ _ (@Tropic.spot_intro q4 q39 33 _ 63 rfl rfl) q130 q108 (Tropic.Mag.twoMark q4 q104))) :);
                                                     have q429 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 q39 q104 _ (@Tropic.Mag.weak q4 q39 q104 q44 q30 _ (Tropic.spot_intro q4 q39 38 q30 63 rfl rfl) q31 _
                                                     (Tropic.spot_intro q4 q39 41 q31 63 rfl rfl) q399 q143 (Tropic.Mag.twoMark q4 q104)) _ q158) _ (Tropic.Mag.plus _ _ _ _ q402 _ q428) :); have q430 := (Tropic.Mag.plus _ _ _ _ q140 _
                                                     (Tropic.Mag.plus _ _ _ _ q401 _ q429) :); have q431 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) _ _
                                                     (@Tropic.spot_intro q4 q39 1 _ 63 rfl rfl) q1 q9 _ q430 (@Tropic.checked q4 q39 _ 63 rfl rfl) :); have q436 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q431 q433) q435 :);
                                                     have q441 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q436 q438) q440 :); have q448 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q441 q445) q447 :);
                                                     have q449 := (Tropic.Mag.joinOut _ _ _ _ q448 (@Tropic.Mag.forceOut q4 q39 q104 q5 q6 _ (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) q11 _
                                                     (Tropic.spot_intro q4 q39 7 q11 63 rfl rfl) q137 q9 _ (@Tropic.Mag.plus q4 q39 q104 _ (Tropic.Mag.ofUnit _ _ q104 _ q40) _ q139) (@Tropic.checked q4 q39 _ 63 rfl rfl)) :);
                                                     (Tropic.Mag.finish _ _ q449 :) :); have q451 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q39 41 q31 63 rfl rfl) q450 :); have q455 := (fun
                                                     (q289 : ¬Tropic.Cmp q4 q44 q30 q32) => have q452 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q39 43 q32 63 rfl rfl) q289 :); have q453 := (Tropic.Lin.plus _ _ _ _
                                                     (Tropic.Pack.spot (Nat.pow 63 41)) q451 (Tropic.Pack.spot (Nat.pow 63 43)) q452 :); (Tropic.Lin.finish q4 q39 false q30 false (Tropic.Pack.spot (Nat.pow 63 38))
                                                     (Tropic.spot_intro q4 q39 38 q30 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 42))
                                                     (Tropic.Pack.spot (Nat.pow 63 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 38))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 43))
                                                     (Tropic.Pack.spot (Nat.pow 63 41))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 42)))))) (Tropic.Pack.spot (Nat.pow 63 31))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 41))
                                                     (Tropic.Pack.spot (Nat.pow 63 43)))) (Tropic.Lin.plus _ _ _ _ _ q398 _ q453) 0 (@Tropic.checked q4 q39 _ 63 rfl rfl) q143 :) :); have q458 := (fun
                                                     (q288 : Tropic.Good q4 true false q32) => have q456 := (Tropic.Step.sign_zero _ _ q288 (@Iff.mp _ _ (@Tropic.Op.leSub q4 _ q31) (@diff_le z p)) :); (Tropic.Step.cmp_link _ _ _ _
                                                     (Classical.byContradiction q455) q143 q456 :) :); have q460 := (fun (q284 : ¬Tropic.Cmp q4 q44 q32 q31) => have q285 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                     (Tropic.spot_intro q4 q39 41 q31 63 rfl rfl) q284 :); have q286 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 42)) q186 (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 63 41))) q285 :); have q287 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q39 _ q32 _ (@Tropic.Lin.radd q4 q39 q32 _ (Tropic.spot_intro q4 q39 43 q32 63 rfl rfl) q31 _
                                                     (Tropic.spot_intro q4 q39 41 q31 63 rfl rfl) _ _ q185 (@Tropic.Op.subRow q4 _ q31))) _ q286 :); (Tropic.Lin.finish q4 q39 true q32 false (Tropic.Pack.spot (Nat.pow 63 43))
                                                     (Tropic.spot_intro q4 q39 43 q32 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 43)) (Tropic.Pack.spot (Nat.pow 63 41))) (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 63 42)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 42)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 41))))) q287 0
                                                     (@Tropic.checked q4 q39 _ 63 rfl rfl) q458 :) :); have q461 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q455) q143 :); have q462 := (Tropic.Step.cmp_link _ _ _ _
                                                     (Classical.byContradiction q460) q461 :); have q463 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q39 41 q31 63 rfl rfl) _ _ (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl)
                                                     (mod_rd z) q462 q144 :); have q465 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q463 _ q464) _ (@Tropic.Mag.plus q4 q39 q104 _ (@Tropic.Mag.weak q4 q39 q104 q44 q27 _
                                                     (Tropic.spot_intro q4 q39 34 q27 63 rfl rfl) _ _ (@Tropic.spot_intro q4 q39 33 _ 63 rfl rfl) q130 q108 (Tropic.Mag.twoMark q4 q104)) _ (@Tropic.Mag.weak q4 q39 q104 q44 q30 _
                                                     (Tropic.spot_intro q4 q39 38 q30 63 rfl rfl) q32 _ (Tropic.spot_intro q4 q39 43 q32 63 rfl rfl) (Classical.byContradiction q455) q143 (Tropic.Mag.twoMark q4 q104))) :);
                                                     have q466 := (Tropic.Mag.plus _ _ _ _ q465 _ (@Tropic.Mag.plus q4 q39 q104 _ (@Tropic.Mag.plus q4 q39 q104 _ q158 _ (@Tropic.Mag.weak q4 q39 q104 q44 q32 _
                                                     (Tropic.spot_intro q4 q39 43 q32 63 rfl rfl) q31 _ (Tropic.spot_intro q4 q39 41 q31 63 rfl rfl) (Classical.byContradiction q460) q461 (Tropic.Mag.twoMark q4 q104))) _
                                                     (Tropic.Mag.plus _ _ _ _ q402 _ q428)) :); have q467 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) _ _ (@Tropic.spot_intro q4 q39 1 _ 63 rfl rfl) q1 q9 _
                                                     (Tropic.Mag.plus _ _ _ _ q140 _ q466) (@Tropic.checked q4 q39 _ 63 rfl rfl) :); have q468 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q467 q433) q435 :);
                                                     have q469 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q468 q438) q440 :); have q470 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q469 q445) q447 :);
                                                     have q471 := (Tropic.Mag.joinOut _ _ _ _ q470 (@Tropic.Mag.forceOut q4 q39 q104 q5 q6 _ (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) q11 _
                                                     (Tropic.spot_intro q4 q39 7 q11 63 rfl rfl) q137 q9 _ (@Tropic.Mag.plus q4 q39 q104 _ (Tropic.Mag.ofUnit _ _ q104 _ q40) _ q139) (@Tropic.checked q4 q39 _ 63 rfl rfl)) :);
                                                     (Tropic.Mag.finish _ _ q471 :) :); have q473 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q39 49 q35 63 rfl rfl) q472 :); have q474 := (Tropic.Lin.times _ _ _ _
                                                     (Tropic.Pack.spot (Nat.pow 63 49)) q473 2 :); have q475 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q29 _ q167) _ (Tropic.Lin.plus _ _ _ _ _ q282 _ q474) :);
                                                     have q554 := (fun (q85 : Tropic.Cmp q4 q44 q30 q31) => have q145 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q39 41 q31 63 rfl rfl) _ _
                                                     (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) (mod_rd z) (Tropic.Step.cmp_link _ _ _ _ q85 q143) q144 :); have q146 := (Tropic.Mag.plus _ _ _ _ q145 _ (@Tropic.Mag.plus q4 q39 q104 _
                                                     (@Tropic.Mag.weak q4 q39 q104 q44 q15 _ (Tropic.spot_intro q4 q39 2 q15 63 rfl rfl) q23 _ (Tropic.spot_intro q4 q39 24 q23 63 rfl rfl) q84 q50 (Tropic.Mag.twoMark q4 q104)) _
                                                     (@Tropic.Mag.weak q4 q39 q104 q44 q27 _ (Tropic.spot_intro q4 q39 34 q27 63 rfl rfl) _ _ (@Tropic.spot_intro q4 q39 33 _ 63 rfl rfl) q130 q108 (Tropic.Mag.twoMark q4 q104))) :);
                                                     have q147 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q39 38 q30 63 rfl rfl) _ _ (Tropic.spot_intro q4 q39 41 q31 63 rfl rfl) q85 q143 (Tropic.Mag.twoMark q4 q104) :);
                                                     have q495 := (fun (q476 : Tropic.Cmp q4 q44 q29 q33) => have q483 := (fun (q481 : Tropic.Good q4 true false q33) => have q482 := (Tropic.Step.sign_zero _ _ q481 (@Iff.mp _ _
                                                     (@Tropic.Op.leSub q4 _ q11) (@And.right _ _ (@And.right _ _ hs))) :); (Tropic.Step.cmp_link _ _ _ _ q476 q200 q482 :) :); have q485 := (fun (q477 : ¬Tropic.Promo q4 true q33 q11) =>
                                                     have q478 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q39 7 q11 63 rfl rfl) q477 :); have q479 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 45)) q313
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 7))) q478 :); have q480 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q39 _ q33 _ (@Tropic.Lin.radd q4 q39 q33 _
                                                     (Tropic.spot_intro q4 q39 44 q33 63 rfl rfl) q11 _ (Tropic.spot_intro q4 q39 7 q11 63 rfl rfl) _ _ q309 (@Tropic.Op.subRow q4 _ q11))) _ q479 :); (Tropic.Lin.finish q4 q39 true q33 false
                                                     (Tropic.Pack.spot (Nat.pow 63 44)) (Tropic.spot_intro q4 q39 44 q33 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 44)) (Tropic.Pack.spot
                                                     (Nat.pow 63 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 45)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 45)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 7))))) q480 0
                                                     (@Tropic.checked q4 q39 _ 63 rfl rfl) q483 :) :); have q486 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q485) :); have q487 := (Tropic.Mag.weak _ _ _ q44 _ _
                                                     (Tropic.spot_intro q4 q39 44 q33 63 rfl rfl) _ _ (Tropic.spot_intro q4 q39 7 q11 63 rfl rfl) q486 (Tropic.Step.cmp_link _ _ _ _ q476 q200) (Tropic.Mag.twoMark q4 q104) :);
                                                     have q488 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 q39 q104 _ (@Tropic.Mag.weak q4 q39 q104 q44 q29 _ (Tropic.spot_intro q4 q39 37 q29 63 rfl rfl) q33 _
                                                     (Tropic.spot_intro q4 q39 44 q33 63 rfl rfl) q476 q200 (Tropic.Mag.twoMark q4 q104)) _ q147) _ (Tropic.Mag.plus _ _ _ _ q158 _ q487) :); have q489 := (Tropic.Mag.plus _ _ _ _ q140 _
                                                     (Tropic.Mag.plus _ _ _ _ q146 _ q488) :); have q490 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) _ _
                                                     (@Tropic.spot_intro q4 q39 1 _ 63 rfl rfl) q1 q9 _ q489 (@Tropic.checked q4 q39 _ 63 rfl rfl) :); have q491 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q490 q433) q435 :);
                                                     have q492 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q491 q438) q440 :); have q493 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q492 q445) q447 :);
                                                     have q494 := (Tropic.Mag.joinOut _ _ _ _ q493 (@Tropic.Mag.forceOut q4 q39 q104 q5 q6 _ (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) q11 _
                                                     (Tropic.spot_intro q4 q39 7 q11 63 rfl rfl) q137 q9 _ (@Tropic.Mag.plus q4 q39 q104 _ (Tropic.Mag.ofUnit _ _ q104 _ q40) _ q139) (@Tropic.checked q4 q39 _ 63 rfl rfl)) :);
                                                     (Tropic.Mag.finish _ _ q494 :) :); have q496 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q39 44 q33 63 rfl rfl) q495 :); have q497 := (Tropic.Lin.times _ _ _ _
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 44))) q496 2 :); have q524 := (fun (q498 : Tropic.Cmp q4 q44 q29 q37) => have q499 := (Tropic.Mag.weak _ _ _ _ _ _
                                                     (Tropic.spot_intro q4 q39 37 q29 63 rfl rfl) _ _ (Tropic.spot_intro q4 q39 51 q37 63 rfl rfl) q498 q200 (Tropic.Mag.twoMark q4 q104) :); have q517 := (Tropic.Mag.plus _ _ _ _
                                                     (Tropic.Mag.plus _ _ _ _ q147 _ q158) _ (Tropic.Mag.plus _ _ _ _ q499 _ q516) :); have q518 := (Tropic.Mag.plus _ _ _ _ q140 _ (Tropic.Mag.plus _ _ _ _ q146 _ q517) :);
                                                     have q519 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) _ _ (@Tropic.spot_intro q4 q39 1 _ 63 rfl rfl) q1 q9 _ q518
                                                     (@Tropic.checked q4 q39 _ 63 rfl rfl) :); have q520 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q519 q433) q435 :); have q521 := (Tropic.Mag.joinOut _ _ _ _
                                                     (Tropic.Mag.joinOut _ _ _ _ q520 q438) q440 :); have q522 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q521 q445) q447 :); have q523 := (Tropic.Mag.joinOut _ _ _ _ q522
                                                     (@Tropic.Mag.forceOut q4 q39 q104 q5 q6 _ (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) q11 _ (Tropic.spot_intro q4 q39 7 q11 63 rfl rfl) q137 q9 _ (@Tropic.Mag.plus q4 q39 q104 _
                                                     (Tropic.Mag.ofUnit _ _ q104 _ q40) _ q139) (@Tropic.checked q4 q39 _ 63 rfl rfl)) :); (Tropic.Mag.finish _ _ q523 :) :); have q525 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                     (Tropic.spot_intro q4 q39 51 q37 63 rfl rfl) q524 :); have q526 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 51))) q525 4 :); have q531 := (fun
                                                     (q159 : ¬Tropic.Cmp q4 q44 q29 q21) => have q527 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q39 8 q21 63 rfl rfl) q159 :); have q528 := (Tropic.Lin.times _ _ _ _
                                                     (Tropic.Pack.spot (Nat.pow 63 8)) q527 2 :); have q529 := (Tropic.Lin.plus _ _ _ _ _ q497 _ (Tropic.Lin.plus _ _ _ _ _ q526 _ q528) :); (Tropic.Lin.finish q4 q39 false q29 true
                                                     (Tropic.Pack.spot (Nat.pow 63 37)) (Tropic.spot_intro q4 q39 37 q29 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 46)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                     (Nat.pow 63 3)) 1)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 45)) (Tropic.Pack.spot (Nat.pow 63 46))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 63 47)))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 37)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                     (Tropic.Pack.spot (Nat.pow 63 47)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 49)) (Tropic.Pack.spot (Nat.pow 63 7)))
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 50))))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 44))
                                                     (Tropic.Pack.spot (Nat.pow 63 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 45)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 51))
                                                     (Tropic.Pack.spot (Nat.pow 63 52))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 50)))) 4)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                     (Nat.pow 63 53)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 52)) 2))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                     (Tropic.Pack.spot (Nat.pow 63 8)) (Tropic.Pack.spot (Nat.pow 63 53))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 50))))) 2)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 63 3))) 2) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 49)) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 63 44))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 51))) 4) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 8)) 2))))
                                                     (Tropic.Lin.plus _ _ _ _ _ q475 _ q529) 0 (@Tropic.checked q4 q39 _ 63 rfl rfl) q200 :) :); have q532 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q39 37 q29 63 rfl rfl) _ _
                                                     (Tropic.spot_intro q4 q39 8 q21 63 rfl rfl) (Classical.byContradiction q531) q200 (Tropic.Mag.twoMark q4 q104) :); have q542 := (fun (q540 : Tropic.Good q4 true false q21) =>
                                                     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q531) q200 (Tropic.Step.sign_zero _ _ q540 q420) :); have q544 := (fun (q533 : ¬Tropic.Cmp q4 q44 q21 q11) =>
                                                     have q538 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q39 7 q11 63 rfl rfl) q533 :); have q539 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q39 _ q21 _ q411)
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 7))) q538 :); (Tropic.Lin.finish q4 q39 true q21 false (Tropic.Pack.spot (Nat.pow 63 8)) (Tropic.spot_intro q4 q39 8 q21 63 rfl rfl)
                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 49)) (Tropic.Pack.spot (Nat.pow 63 7)))
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 50)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 51)) (Tropic.Pack.spot
                                                     (Nat.pow 63 52))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 50))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                     (Nat.pow 63 53)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 52)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 8)) (Tropic.Pack.spot
                                                     (Nat.pow 63 53))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 50)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 63 49))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 51)) 2))) (Tropic.Lin.plus _ _ _ _ _ q539 _ q537) 0 (@Tropic.checked q4 q39 _ 63 rfl rfl) q542 :) :);
                                                     have q545 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q531) q200 :); have q546 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q39 8 q21 63 rfl rfl) _ _
                                                     (Tropic.spot_intro q4 q39 7 q11 63 rfl rfl) (Classical.byContradiction q544) q545 (Tropic.Mag.twoMark q4 q104) :); have q547 := (Tropic.Mag.plus _ _ _ _
                                                     (Tropic.Mag.plus _ _ _ _ q147 _ q158) _ (Tropic.Mag.plus _ _ _ _ q532 _ q546) :); have q548 := (Tropic.Mag.plus _ _ _ _ q140 _ (Tropic.Mag.plus _ _ _ _ q146 _ q547) :);
                                                     have q549 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) _ _ (@Tropic.spot_intro q4 q39 1 _ 63 rfl rfl) q1 q9 _ q548
                                                     (@Tropic.checked q4 q39 _ 63 rfl rfl) :); have q550 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q549 q433) q435 :); have q551 := (Tropic.Mag.joinOut _ _ _ _
                                                     (Tropic.Mag.joinOut _ _ _ _ q550 q438) q440 :); have q552 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q551 q445) q447 :); have q553 := (Tropic.Mag.joinOut _ _ _ _ q552
                                                     (@Tropic.Mag.forceOut q4 q39 q104 q5 q6 _ (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) q11 _ (Tropic.spot_intro q4 q39 7 q11 63 rfl rfl) q137 q9 _ (@Tropic.Mag.plus q4 q39 q104 _
                                                     (Tropic.Mag.ofUnit _ _ q104 _ q40) _ q139) (@Tropic.checked q4 q39 _ 63 rfl rfl)) :); (Tropic.Mag.finish _ _ q553 :) :); have q561 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                     (Tropic.spot_intro q4 q39 41 q31 63 rfl rfl) q554 :); have q566 := (fun (q560 : ¬Tropic.Cmp q4 q44 q30 q32) => have q562 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                     (Tropic.spot_intro q4 q39 43 q32 63 rfl rfl) q560 :); have q563 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 41)) q561 (Tropic.Pack.spot (Nat.pow 63 43)) q562 :);
                                                     (Tropic.Lin.finish q4 q39 false q30 false (Tropic.Pack.spot (Nat.pow 63 38)) (Tropic.spot_intro q4 q39 38 q30 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 42)) (Tropic.Pack.spot (Nat.pow 63 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 38)))))
                                                     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 43)) (Tropic.Pack.spot (Nat.pow 63 41))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 42))))))
                                                     (Tropic.Pack.spot (Nat.pow 63 31))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 41)) (Tropic.Pack.spot (Nat.pow 63 43)))) (Tropic.Lin.plus _ _ _ _ _ q398 _ q563) 0 q564 q143 :) :);
                                                     have q569 := (fun (q559 : Tropic.Good q4 true false q32) => have q567 := (Tropic.Step.sign_zero _ _ q559 (@Iff.mp _ _ (@Tropic.Op.leSub q4 _ q31) (@diff_le z p)) :);
                                                     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q566) q143 q567 :) :); have q571 := (fun (q555 : ¬Tropic.Cmp q4 q44 q32 q31) =>
                                                     have q556 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q39 41 q31 63 rfl rfl) q555 :); have q557 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 42)) q186
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 41))) q556 :); have q558 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q39 _ q32 _ (@Tropic.Lin.radd q4 q39 q32 _
                                                     (Tropic.spot_intro q4 q39 43 q32 63 rfl rfl) q31 _ (Tropic.spot_intro q4 q39 41 q31 63 rfl rfl) _ _ q185 (@Tropic.Op.subRow q4 _ q31))) _ q557 :); (Tropic.Lin.finish q4 q39 true q32 false
                                                     (Tropic.Pack.spot (Nat.pow 63 43)) (Tropic.spot_intro q4 q39 43 q32 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 43)) (Tropic.Pack.spot
                                                     (Nat.pow 63 41))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 42)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 42)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 63 41))))) q558 0 (@Tropic.checked q4 q39 _ 63 rfl rfl) q569 :) :); have q572 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q566) q143 :);
                                                     have q573 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q571) q572 :); have q574 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q39 41 q31 63 rfl rfl) _ _
                                                     (Tropic.spot_intro q4 q39 38 q30 63 rfl rfl) q554 q573 _ (@Tropic.Mag.plus q4 q39 q44 _ (@Tropic.Mag.weak q4 q39 q44 q44 q30 _ (Tropic.spot_intro q4 q39 38 q30 63 rfl rfl) q32 _
                                                     (Tropic.spot_intro q4 q39 43 q32 63 rfl rfl) (Classical.byContradiction q566) q143 (@Tropic.Mag.rootMark q4 q44)) _ (@Tropic.Mag.weak q4 q39 q44 q44 q32 _
                                                     (Tropic.spot_intro q4 q39 43 q32 63 rfl rfl) q31 _ (Tropic.spot_intro q4 q39 41 q31 63 rfl rfl) (Classical.byContradiction q571) q572 (@Tropic.Mag.rootMark q4 q44)))
                                                     (@Tropic.checked q4 q39 _ 63 rfl rfl) :); (Tropic.Mag.finish _ _ q574 :) :); have q576 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q39 24 q23 63 rfl rfl) q575 :);
                                                     have q582 := (fun (q43 : ¬Tropic.Cmp q4 q44 q15 q18) => have q577 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q39 4 q18 63 rfl rfl) q43 :);
                                                     have q579 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 4))) q577 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 26))) q578 :);
                                                     have q580 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 24))) q576 _ q579 :); (Tropic.Lin.finish q4 q39 false q15 false (Tropic.Pack.spot (Nat.pow 63 2))
                                                     (Tropic.spot_intro q4 q39 2 q15 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 20))
                                                     (Tropic.Pack.spot (Nat.pow 63 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 22)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 23))
                                                     (Tropic.Pack.spot (Nat.pow 63 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 24))
                                                     (Tropic.Pack.spot (Nat.pow 63 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 25)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 26)) (Tropic.Pack.spot
                                                     (Nat.pow 63 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 21)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 22)) (Tropic.Pack.spot (Nat.pow 63 23)))) (Tropic.Pack.plus
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 24))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 26))))))
                                                     (Tropic.Lin.plus _ _ _ _ _ q83 _ q580) 0 (@Tropic.checked q4 q39 _ 63 rfl rfl) q50 :) :); have q583 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q582) q50 :);
                                                     have q584 := (Tropic.Step.prod_nz _ q18 _ q19 (Tropic.Op.divRow q4 q18 q16) q583 q54 :); have q585 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q4 q39 4 q18 63 rfl rfl) _ _
                                                     (Tropic.spot_intro q4 q39 3 q17 63 rfl rfl) _ _ (Tropic.spot_intro q4 q39 5 q19 63 rfl rfl) (Tropic.Op.divRow q4 q18 q16) q584 :); have q586 := (Tropic.Mag.ofUnit _ _ q14 _
                                                     (Tropic.Mag.negUnit _ _ _ q585) :); have q587 := (Tropic.Mag.plus _ _ _ _ q42 _ (Tropic.Mag.plus _ _ _ _ q586 _ q293) :); have q595 := (Tropic.Mag.plus _ _ _ _
                                                     (@Tropic.Mag.ofUnit q4 q39 q10 _ (@Tropic.Mag.ofMul q4 q39 q15 _ (Tropic.spot_intro q4 q39 2 q15 63 rfl rfl) q17 _ (Tropic.spot_intro q4 q39 3 q17 63 rfl rfl) _ _
                                                     (@Tropic.spot_intro q4 q39 1 _ 63 rfl rfl) (@Tropic.Op.divRow q4 q15 q16) (@Tropic.Step.cmp_z q4 q10 _ q6 q1))) _ (@Tropic.Mag.ofUnit q4 q39 q10 _ (Tropic.Mag.negUnit _ _ _ q585)) :);
                                                     have q596 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 q39 q10 _ q194 _ (@Tropic.Mag.ofUnit q4 q39 q10 _ (Tropic.Mag.negUnit _ _ _ q169))) _ q595 :); have q599 := (fun
                                                     (q594 : Tropic.Cmp q4 q44 q19 q17) => have q597 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 q39 q10 _ (@Tropic.Mag.ofUnit q4 q39 q10 _ (Tropic.Mag.negUnit _ _ _ q176)) _
                                                     (@Tropic.Mag.strong q4 q39 q10 _ _ _ (@Tropic.spot_intro q4 q39 40 _ 63 rfl rfl) q16 _ (Tropic.spot_intro q4 q39 35 q16 63 rfl rfl) q52 q180)) _ (@Tropic.Mag.plus q4 q39 q10 _
                                                     (@Tropic.Mag.times q4 q39 q10 _ (@Tropic.Mag.strong q4 q39 q10 _ q6 _ (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) _ _ q174 q175 q9) 4) _ (@Tropic.Mag.plus q4 q39 q10 _
                                                     (@Tropic.Mag.weak q4 q39 q10 q44 q15 _ (Tropic.spot_intro q4 q39 2 q15 63 rfl rfl) q18 _ (Tropic.spot_intro q4 q39 4 q18 63 rfl rfl) (Classical.byContradiction q582) q50
                                                     (Tropic.Mag.twoMark q4 q10)) _ (@Tropic.Mag.weak q4 q39 q10 q44 q19 _ (Tropic.spot_intro q4 q39 5 q19 63 rfl rfl) q17 _ (Tropic.spot_intro q4 q39 3 q17 63 rfl rfl) q594 q584
                                                     (Tropic.Mag.twoMark q4 q10)))) :); have q598 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) _ _ (@Tropic.spot_intro q4 q39 1 _ 63 rfl rfl) q1 q9 _
                                                     (Tropic.Mag.plus _ _ _ _ q596 _ q597) (@Tropic.checked q4 q39 _ 63 rfl rfl) :); (Tropic.Mag.finish _ _ q598 :) :); have q600 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                     (Tropic.spot_intro q4 q39 3 q17 63 rfl rfl) q599 :); have q602 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q39 q10 _ (@Tropic.Mag.ofMul q4 q39 q15 _
                                                     (Tropic.spot_intro q4 q39 2 q15 63 rfl rfl) q17 _ (Tropic.spot_intro q4 q39 3 q17 63 rfl rfl) _ _ (@Tropic.spot_intro q4 q39 1 _ 63 rfl rfl) (@Tropic.Op.divRow q4 q15 q16)
                                                     (@Tropic.Step.cmp_z q4 q10 _ q6 q1))) _ (@Tropic.Mag.plus q4 q39 q10 _ (@Tropic.Mag.ofUnit q4 q39 q10 _ (Tropic.Mag.negUnit _ _ _ q585)) _ (@Tropic.Mag.ofUnit q4 q39 q10 _
                                                     (Tropic.Mag.negUnit _ _ _ q176))) :); have q603 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 q39 q10 _ q194 _ (@Tropic.Mag.ofUnit q4 q39 q10 _
                                                     (Tropic.Mag.negUnit _ _ _ q169))) _ q602 :); have q604 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q39 2 q15 63 rfl rfl) _ _ (Tropic.spot_intro q4 q39 4 q18 63 rfl rfl)
                                                     (Classical.byContradiction q582) q50 (Tropic.Mag.twoMark q4 q10) :); have q622 := (fun (q601 : Tropic.Cmp q4 q44 q19 q38) => have q605 := (Tropic.Mag.weak _ _ _ _ _ _
                                                     (Tropic.spot_intro q4 q39 5 q19 63 rfl rfl) _ _ (Tropic.spot_intro q4 q39 54 q38 63 rfl rfl) q601 q584 (Tropic.Mag.twoMark q4 q10) :); have q615 := (fun
                                                     (q613 : Tropic.Good q4 true false q38) => have q614 := (Tropic.Step.sign_zero _ _ q613 (@Iff.mp _ _ (@Tropic.Op.leSub q4 q19 q28) (@And.right _ _ (@ratioBill_load z s))) :);
                                                     (Tropic.Step.cmp_link _ _ _ _ q601 q584 q614 :) :); have q617 := (fun (q606 : ¬Tropic.Cmp q4 q44 q38 q17) => have q608 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                     (Tropic.spot_intro q4 q39 3 q17 63 rfl rfl) q606 :); have q611 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 3))) q608 (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 63 55))) (Tropic.Lin.ofGood _ _ _ q38 _ _ _ q609 q610) :); have q612 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q38 _ q607) _ q611 :);
                                                     (Tropic.Lin.finish q4 q39 true q38 false (Tropic.Pack.spot (Nat.pow 63 54)) (Tropic.spot_intro q4 q39 54 q38 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 46)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 3)) 1)))) (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 45)) (Tropic.Pack.spot (Nat.pow 63 46))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 47))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 55)) (Tropic.Pack.spot (Nat.pow 63 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 45)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                     (Tropic.Pack.spot (Nat.pow 63 54)) (Tropic.Pack.spot (Nat.pow 63 47))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 5)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 63 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 55))))) q612 0 (@Tropic.checked q4 q39 _ 63 rfl rfl) q615 :) :); have q618 := (Tropic.Mag.weak _ _ _ _ _ _
                                                     (Tropic.spot_intro q4 q39 54 q38 63 rfl rfl) _ _ (Tropic.spot_intro q4 q39 3 q17 63 rfl rfl) (Classical.byContradiction q617) (Tropic.Step.cmp_link _ _ _ _ q601 q584)
                                                     (Tropic.Mag.twoMark q4 q10) :); have q619 := (Tropic.Mag.plus _ _ _ _ q604 _ (Tropic.Mag.plus _ _ _ _ q605 _ q618) :); have q620 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 q39 q10 _
                                                     (@Tropic.Mag.strong q4 q39 q10 _ _ _ (@Tropic.spot_intro q4 q39 40 _ 63 rfl rfl) q16 _ (Tropic.spot_intro q4 q39 35 q16 63 rfl rfl) q52 q180) _ (@Tropic.Mag.times q4 q39 q10 _
                                                     (@Tropic.Mag.strong q4 q39 q10 _ q6 _ (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) _ _ q174 q175 q9) 4)) _ q619 :); have q621 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                     (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) _ _ (@Tropic.spot_intro q4 q39 1 _ 63 rfl rfl) q1 q9 _ (Tropic.Mag.plus _ _ _ _ q603 _ q620) (@Tropic.checked q4 q39 _ 63 rfl rfl) :);
                                                     (Tropic.Mag.finish _ _ q621 :) :); have q623 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q39 54 q38 63 rfl rfl) q622 :); have q624 := (Tropic.Lin.plus _ _ _ _
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 3))) q600 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 54))) q623 :); have q642 := (fun (q625 : Tropic.Cmp q4 q44 q19 q35) =>
                                                     have q629 := (fun (q627 : Tropic.Good q4 true false q35) => Tropic.Step.cmp_link _ _ _ _ q625 q584 (Tropic.Step.sign_zero _ _ q627 q501) :); have q634 := (fun
                                                     (q626 : ¬Tropic.Cmp q4 q44 q35 q11) => have q630 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q39 7 q11 63 rfl rfl) q626 :); have q631 := (Tropic.Lin.plus _ _ _ _ _
                                                     (Tropic.Lin.ofZero _ _ true q35 _ q411) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 7))) q630 :); (Tropic.Lin.finish q4 q39 true q35 false (Tropic.Pack.spot (Nat.pow 63 49))
                                                     (Tropic.spot_intro q4 q39 49 q35 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 49))
                                                     (Tropic.Pack.spot (Nat.pow 63 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 50)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                     (Nat.pow 63 51)) (Tropic.Pack.spot (Nat.pow 63 52))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 50))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                                     (Tropic.Pack.spot (Nat.pow 63 53)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 52)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 8))
                                                     (Tropic.Pack.spot (Nat.pow 63 53))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 50)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 7)))) (Tropic.Pack.plus (Tropic.Pack.times
                                                     (Tropic.Pack.spot (Nat.pow 63 51)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 8))))) (Tropic.Lin.plus _ _ _ _ _ q631 _ q422) 0 q632 q629 :) :);
                                                     have q635 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q39 49 q35 63 rfl rfl) _ _ (Tropic.spot_intro q4 q39 7 q11 63 rfl rfl) (Classical.byContradiction q634)
                                                     (Tropic.Step.cmp_link _ _ _ _ q625 q584) (Tropic.Mag.twoMark q4 q14) :); have q636 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q39 5 q19 63 rfl rfl) _ _
                                                     (Tropic.spot_intro q4 q39 49 q35 63 rfl rfl) q625 q584 (Tropic.Mag.twoMark q4 q14) :); have q637 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 q39 q14 _ q297 _
                                                     (@Tropic.Mag.weak q4 q39 q14 q44 q15 _ (Tropic.spot_intro q4 q39 2 q15 63 rfl rfl) q18 _ (Tropic.spot_intro q4 q39 4 q18 63 rfl rfl) (Classical.byContradiction q582) q50
                                                     (Tropic.Mag.twoMark q4 q14))) _ (Tropic.Mag.plus _ _ _ _ q635 _ q636) :); have q638 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) _ _
                                                     (@Tropic.spot_intro q4 q39 1 _ 63 rfl rfl) q1 q9 _ (Tropic.Mag.plus _ _ _ _ q587 _ q637) (@Tropic.checked q4 q39 _ 63 rfl rfl) :); have q639 := (Tropic.Mag.joinOut _ _ _ _
                                                     (Tropic.Mag.joinOut _ _ _ _ q638 q328) q330 :); have q640 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q639 q336) q338 :); have q641 := (Tropic.Mag.joinOut _ _ _ _
                                                     (Tropic.Mag.joinOut _ _ _ _ q640 q343) q345 :); (Tropic.Mag.finish _ _ q641 :) :); have q643 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                     (Tropic.spot_intro q4 q39 49 q35 63 rfl rfl) q642 :); have q667 := (fun (q644 : Tropic.Cmp q4 q44 q19 q36) => have q645 := (Tropic.Mag.weak _ _ _ _ _ _
                                                     (Tropic.spot_intro q4 q39 5 q19 63 rfl rfl) _ _ (Tropic.spot_intro q4 q39 52 q36 63 rfl rfl) q644 q584 (Tropic.Mag.twoMark q4 q14) :); have q662 := (Tropic.Mag.plus _ _ _ _
                                                     (@Tropic.Mag.plus q4 q39 q14 _ q297 _ (@Tropic.Mag.weak q4 q39 q14 q44 q15 _ (Tropic.spot_intro q4 q39 2 q15 63 rfl rfl) q18 _ (Tropic.spot_intro q4 q39 4 q18 63 rfl rfl)
                                                     (Classical.byContradiction q582) q50 (Tropic.Mag.twoMark q4 q14))) _ (Tropic.Mag.plus _ _ _ _ q645 _ q661) :); have q663 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                     (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) _ _ (@Tropic.spot_intro q4 q39 1 _ 63 rfl rfl) q1 q9 _ (Tropic.Mag.plus _ _ _ _ q587 _ q662) (@Tropic.checked q4 q39 _ 63 rfl rfl) :);
                                                     have q664 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q663 q328) q330 :); have q665 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q664 q336) q338 :);
                                                     have q666 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q665 q343) q345 :); (Tropic.Mag.finish _ _ q666 :) :); have q668 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                     (Tropic.spot_intro q4 q39 52 q36 63 rfl rfl) q667 :); have q669 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 52))) q668 2 :);
                                                     have q670 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 49)) q643 _ q669 :); have q689 := (fun (q671 : Tropic.Cmp q4 q44 q19 q33) => have q678 := (fun
                                                     (q676 : Tropic.Good q4 true false q33) => have q677 := (Tropic.Step.sign_zero _ _ q676 (@Iff.mp _ _ (@Tropic.Op.leSub q4 _ q11) (@And.right _ _ (@And.right _ _ hs))) :);
                                                     (Tropic.Step.cmp_link _ _ _ _ q671 q584 q677 :) :); have q680 := (fun (q672 : ¬Tropic.Promo q4 true q33 q11) => have q673 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                     (Tropic.spot_intro q4 q39 7 q11 63 rfl rfl) q672 :); have q674 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 45)) q313 (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 63 7))) q673 :); have q675 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q39 _ q33 _ (@Tropic.Lin.radd q4 q39 q33 _ (Tropic.spot_intro q4 q39 44 q33 63 rfl rfl) q11 _
                                                     (Tropic.spot_intro q4 q39 7 q11 63 rfl rfl) _ _ q309 (@Tropic.Op.subRow q4 _ q11))) _ q674 :); (Tropic.Lin.finish q4 q39 true q33 false (Tropic.Pack.spot (Nat.pow 63 44))
                                                     (Tropic.spot_intro q4 q39 44 q33 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 44)) (Tropic.Pack.spot (Nat.pow 63 7))) (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 63 45)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 45)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 7))))) q675 0
                                                     (@Tropic.checked q4 q39 _ 63 rfl rfl) q678 :) :); have q681 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q680) :); have q682 := (Tropic.Mag.weak _ _ _ q44 _ _
                                                     (Tropic.spot_intro q4 q39 44 q33 63 rfl rfl) _ _ (Tropic.spot_intro q4 q39 7 q11 63 rfl rfl) q681 (Tropic.Step.cmp_link _ _ _ _ q671 q584) (Tropic.Mag.twoMark q4 q14) :);
                                                     have q683 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q39 5 q19 63 rfl rfl) _ _ (Tropic.spot_intro q4 q39 44 q33 63 rfl rfl) q671 q584 (Tropic.Mag.twoMark q4 q14) :);
                                                     have q684 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 q39 q14 _ q297 _ (@Tropic.Mag.weak q4 q39 q14 q44 q15 _ (Tropic.spot_intro q4 q39 2 q15 63 rfl rfl) q18 _
                                                     (Tropic.spot_intro q4 q39 4 q18 63 rfl rfl) (Classical.byContradiction q582) q50 (Tropic.Mag.twoMark q4 q14))) _ (Tropic.Mag.plus _ _ _ _ q682 _ q683) :);
                                                     have q685 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) _ _ (@Tropic.spot_intro q4 q39 1 _ 63 rfl rfl) q1 q9 _ (Tropic.Mag.plus _ _ _ _ q587 _ q684)
                                                     (@Tropic.checked q4 q39 _ 63 rfl rfl) :); have q686 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q685 q328) q330 :); have q687 := (Tropic.Mag.joinOut _ _ _ _
                                                     (Tropic.Mag.joinOut _ _ _ _ q686 q336) q338 :); have q688 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q687 q343) q345 :); (Tropic.Mag.finish _ _ q688 :) :);
                                                     have q690 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q39 44 q33 63 rfl rfl) q689 :); have q695 := (fun (q590 : ¬Tropic.Cmp q4 q44 q19 q21) =>
                                                     have q691 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q39 8 q21 63 rfl rfl) q590 :); have q692 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 63 44))) q690 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 8))) q691 :); have q693 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q593 _ q624) _
                                                     (Tropic.Lin.plus _ _ _ _ _ q670 _ q692) :); (Tropic.Lin.finish q4 q39 false q19 true (Tropic.Pack.spot (Nat.pow 63 5)) (Tropic.spot_intro q4 q39 5 q19 63 rfl rfl) (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 46)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                     (Tropic.Pack.spot (Nat.pow 63 3)) 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 45)) (Tropic.Pack.spot (Nat.pow 63 46))) (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 63 47)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 54)) (Tropic.Pack.spot (Nat.pow 63 47))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 63 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 49)) (Tropic.Pack.spot (Nat.pow 63 7)))
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 50))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 44)) (Tropic.Pack.spot (Nat.pow 63 7))) (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 63 45))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 53)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                     (Tropic.Pack.spot (Nat.pow 63 52)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 8)) (Tropic.Pack.spot (Nat.pow 63 53))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 63 50))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 54))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                     (Tropic.Pack.spot (Nat.pow 63 49)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 52))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 44)))
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 8)))))) q693 0 (@Tropic.checked q4 q39 _ 63 rfl rfl) q584 :) :); have q697 := (fun (q589 : Tropic.Good q4 true false q21) =>
                                                     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q695) q584 (Tropic.Step.sign_zero _ _ q589 q420) :); have q702 := (fun (q588 : ¬Tropic.Cmp q4 q44 q21 q11) =>
                                                     have q698 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q39 7 q11 63 rfl rfl) q588 :); have q699 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q39 _ q21 _ q411)
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 7))) q698 :); (Tropic.Lin.finish q4 q39 true q21 false (Tropic.Pack.spot (Nat.pow 63 8)) (Tropic.spot_intro q4 q39 8 q21 63 rfl rfl)
                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 49)) (Tropic.Pack.spot (Nat.pow 63 7)))
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 50)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 51)) (Tropic.Pack.spot
                                                     (Nat.pow 63 52))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 50))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                     (Nat.pow 63 53)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 52)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 8)) (Tropic.Pack.spot
                                                     (Nat.pow 63 53))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 50)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 63 49))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 51)) 2))) (Tropic.Lin.plus _ _ _ _ _ q699 _ q537) 0 q700 q697 :) :); have q703 := (Tropic.Step.cmp_link _ _ _ _
                                                     (Classical.byContradiction q695) q584 :); have q704 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q39 8 q21 63 rfl rfl) _ _ (Tropic.spot_intro q4 q39 7 q11 63 rfl rfl)
                                                     (Classical.byContradiction q702) q703 (Tropic.Mag.twoMark q4 q14) :); have q705 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q39 5 q19 63 rfl rfl) _ _
                                                     (Tropic.spot_intro q4 q39 8 q21 63 rfl rfl) (Classical.byContradiction q695) q584 (Tropic.Mag.twoMark q4 q14) :); have q706 := (Tropic.Mag.plus _ _ _ _
                                                     (@Tropic.Mag.plus q4 q39 q14 _ q297 _ (@Tropic.Mag.weak q4 q39 q14 q44 q15 _ (Tropic.spot_intro q4 q39 2 q15 63 rfl rfl) q18 _ (Tropic.spot_intro q4 q39 4 q18 63 rfl rfl)
                                                     (Classical.byContradiction q582) q50 (Tropic.Mag.twoMark q4 q14))) _ (Tropic.Mag.plus _ _ _ _ q704 _ q705) :); have q709 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                     (Tropic.spot_intro q4 q39 0 q6 63 rfl rfl) _ _ q707 q1 q9 _ (Tropic.Mag.plus _ _ _ _ q587 _ q706) q708 :); have q710 := (Tropic.Mag.joinOut _ _ _ _
                                                     (Tropic.Mag.joinOut _ _ _ _ q709 q328) q330 :); have q711 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q710 q336) q338 :); have q712 := (Tropic.Mag.joinOut _ _ _ _
                                                     (Tropic.Mag.joinOut _ _ _ _ q711 q343) q345 :); (Tropic.Mag.finish _ _ q712 :)
                                                   exact Classical.byContradiction q713))
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := z.toSettings
   let q3 := drag z s p a
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Step.one q5
   have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.u) q2.bar q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
   have q8 := Tropic.Step.cmp_link q5 (Scale.v q2.r) q2.bar q6 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q7)
   let q10 := drag z s p (Mode.twist Mode.canon (Mode.shift a - fullBill z s p))
   let q11 := Tropic.Op.sub q5 q3 q10
   have q12 := Tropic.Op.subRow q5 (drag z s p (Mode.twist Mode.canon (Mode.shift a))) q3
   let q13 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q3) fun h => q10)) (Tropic.fork q5 3 (fun h => q11) (Tropic.fork q5 4 (fun h => Tropic.Op.sub q5 (drag z s p
     (Mode.twist Mode.canon (Mode.shift a))) q3) fun h => drag z s p (Mode.twist Mode.canon (Mode.shift a)))) }
   have q14 := Tropic.spot_intro q5 q13 4 (Tropic.Op.sub q5 (drag z s p (Mode.twist Mode.canon (Mode.shift a))) q3) 11 rfl rfl
   have q15 := Tropic.spot_intro q5 q13 5 (drag z s p (Mode.twist Mode.canon (Mode.shift a))) 11 rfl rfl
   have q16 := Tropic.Lin.radd _ _ _ _ q14 _ _ (Tropic.spot_intro q5 q13 1 q3 11 rfl rfl) _ _ q15 q12
   have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q13 3 q11 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 2 q10 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 1 q3 11 rfl rfl) (Tropic.Op.subRow q5 q3 q10)
   have q18 := Tropic.Lin.ofZero _ _ true q11 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q17)
   let q21 := Tropic.Step.two q5
   have q42 := Tropic.Op.leSub q5 (drag z s p (Mode.twist Mode.canon (Mode.shift a))) q3
   have q43 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (drag z s p (Mode.twist Mode.canon (Mode.shift a))) q3)) q42 (@drag_mono _ qi1 _ _ _ _ lo)
   have q54 := Tropic.checked q5 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))))) 11 rfl rfl
   have q56 := fun (q1 : ¬Scale.Mod q2.G q3) => have q27 := (fun (q22 : Tropic.Cmp q5 q21 q3 q10) => have q23 := (Tropic.Step.cmp_link _ _ _ _ q22 (Tropic.Step.cmp_z q5 (Scale.v q2.G) q3 q6 q1) :); have q24 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q13 2 q10 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 0 q6 11 rfl rfl) this q23 (Tropic.Mag.rootMark q5 (Scale.v q2.G)) :); have q25 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 1 q3 11 rfl rfl) _ _
     (Tropic.spot_intro q5 q13 2 q10 11 rfl rfl) q22 (Tropic.Step.cmp_z q5 (Scale.v q2.G) q3 q6 q1) (Tropic.Mag.twoMark q5 (Scale.v q2.G)) :); have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q13 0 q6 11 rfl rfl) _ _
     (Tropic.spot_intro q5 q13 1 q3 11 rfl rfl) q1 q8 _ (Tropic.Mag.plus _ _ _ _ q24 _ q25) (@Tropic.checked q5 q13 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q26 :) :); have q28 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q5 q13 2 q10 11 rfl rfl) q27 :); have q33 := (fun (q20 : ¬Tropic.Cmp q5 q21 q3 q11) => have q29 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q13 3 q11 11 rfl rfl) q20 :);
     have q30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q28 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q29 :); have q31 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero q5 q13 _ q3 _ q17) _ q30 :); (Tropic.Lin.finish q5 q13 false q3 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q5 q13 1 q3 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 3))))) q31 0 (@Tropic.checked q5 q13 _ 11 rfl rfl) (Tropic.Step.cmp_z q5 (Scale.v q2.G) q3 q6 q1) :) :); have q34 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) (Tropic.Step.cmp_z q5
     (Scale.v q2.G) q3 q6 q1) :); have q39 := (fun (q19 : Tropic.Promo q5 false q11 (drag z s p (Mode.twist Mode.canon (Mode.shift a)))) => have q35 := (Tropic.Step.cmp_link _ q21 _ _ (Tropic.Step.promo_cmp _ _ _ _ q19) q34 :);
     have q36 := (Tropic.Mag.weak _ _ _ _ _ _ q15 _ _ (Tropic.spot_intro q5 q13 0 q6 11 rfl rfl) qi2 q35 (Tropic.Mag.rootMark q5 (Scale.v q2.G)) :); have q37 := (Tropic.Mag.plus _ _ _ _ q36 _ (@Tropic.Mag.plus q5 q13 _ _
     (@Tropic.Mag.weak q5 q13 _ q21 q3 _ (Tropic.spot_intro q5 q13 1 q3 11 rfl rfl) q11 _ (Tropic.spot_intro q5 q13 3 q11 11 rfl rfl) (Classical.byContradiction q33) (Tropic.Step.cmp_z q5 (Scale.v q2.G) q3 q6 q1) (Tropic.Mag.twoMark q5
     (Scale.v q2.G))) _ (@Tropic.Mag.weak q5 q13 _ q21 q11 _ (Tropic.spot_intro q5 q13 3 q11 11 rfl rfl) _ _ q15 (Tropic.Step.promo_cmp _ _ _ _ q19) q34 (Tropic.Mag.twoMark q5 (Scale.v q2.G)))) :);
     have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q13 0 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 1 q3 11 rfl rfl) q1 q8 _ q37 (@Tropic.checked q5 q13 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q38 :) :);
     have q40 := (Tropic.Lin.plus _ _ _ _ _ q18 (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q15 q39) :); have q48 := (fun (q45 : Tropic.Good q5 true false q11) => have q46 := (Tropic.Step.sign_zero _ _ q45
     (@Iff.mp _ _ (@Tropic.Op.leSub q5 q3 q10) (@drag_mono z qi1 p s a _ hi)) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) (Tropic.Step.cmp_z q5 (Scale.v q2.G) q3 q6 q1) q46 :) :); have q50 := (fun
     (q9 : ¬Tropic.Promo q5 true q11 q10) => have q41 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q13 2 q10 11 rfl rfl) q9 :); have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))
     (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q14 q43) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q41 :); (Tropic.Lin.finish q5 q13 true q11 false (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro q5 _ 3 q11 11 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Lin.plus _ _ _ _ _ q40 _ q44) 0 (@Tropic.checked q5 q13 _ 11 rfl rfl) q48 :) :); have q51 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q50) :); have q52 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 2 q10 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 0 q6 11 rfl rfl) this (Tropic.Step.cmp_link _ q21 _ _ q51 q34)
     (Tropic.Mag.rootMark q5 (Scale.v q2.G)) :); have q53 := (Tropic.Mag.plus _ _ _ _ q52 _ (@Tropic.Mag.plus q5 q13 _ _ (@Tropic.Mag.weak q5 q13 _ q21 q3 _ (Tropic.spot_intro q5 q13 1 q3 11 rfl rfl) q11 _
     (Tropic.spot_intro q5 q13 3 q11 11 rfl rfl) (Classical.byContradiction q33) (Tropic.Step.cmp_z q5 (Scale.v q2.G) q3 q6 q1) (Tropic.Mag.twoMark q5 (Scale.v q2.G))) _ (@Tropic.Mag.weak q5 q13 _ q21 q11 _
     (Tropic.spot_intro q5 q13 3 q11 11 rfl rfl) q10 _ (Tropic.spot_intro q5 q13 2 q10 11 rfl rfl) q51 q34 (Tropic.Mag.twoMark q5 (Scale.v q2.G)))) :); have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q5 q13 0 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 1 q3 11 rfl rfl) q1 q8 _ q53 q54 :); (Tropic.Mag.finish _ _ q55 :)
   exact Classical.byContradiction q56)


omit hp hs
open Classical

def wharf (s : Slot) (p : HPrime) (a : Mode) : z.G.R :=
  if h : z.Has p ∧ z.Live s then
    z.G.res' (z.drag s p (z.stow a)) (z.mod_drag h.1 h.2 (z.light_stow a))
  else 0

set_option maxRecDepth 100000 in
lemma legal_wharf : Legal z.wharf := by unfold wharf; (set_option backward.isDefEq.respectTransparency false in
                                                                rename_i qi1
                                                                let q6 := internalSpace Dyn
                                                                have q15 := instAllLegalEl (fixed (Option ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2)))
                                                                let q16 := z.toSettings
                                                                let q32 := fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ρ.1.2 ≤ ρ.2
                                                                let q53 := q16.G
                                                                let q67 := fun (ρ : PUnit.{1}) => StationField
                                                                let q74 := fun (ρ : (_ : (_ : (_ : Sigma q67) × Nat.Primes) × ℕ) × ℝ) => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2
                                                                let q113 := Space.witness q6
                                                                have q119 := fun (q114 : Slot) (q115 : HPrime) (q116 : Mode) (q117 : Settings.Has q16 q115 ∧ Live z q114) => @mod_drag _ qi1 _ _ (And.left q117) (And.right q117) _
                                                                  (light_stow z q116)
                                                                let q131 := Space.hom q6 q113
                                                                exact fun (q1 : Probe) => have q133 := (fun (q2 : Probe) (q3 : Obj.El (Arr q2.obj q1.obj)) (q4 : Obj.El q2.obj → Slot) (q5 : Plot q4) => have q130 := (fun (q7 : Probe)
                                                                  (q8 : Obj.El (Arr q7.obj q2.obj)) (q9 : Obj.El q7.obj → HPrime) (q10 : Plot q9) => have q128 := (fun (q11 : Probe) (q12 : Obj.El (Arr q11.obj q7.obj))
                                                                  (q13 : Obj.El q11.obj → Mode) (q14 : Plot q13) => have q17 := (@legal_auto _ _ _ q15 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset hPrimes)
                                                                  (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty hPrimes) q16.primes) q11 :); have q18 := (Plot.app
                                                                  (@legal_ieval_const q11.obj q7.obj q12 q11) (plot_id q11) :); have q19 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q17 (Plot.app (Plot.asLegal q10 q11) q18) :);
                                                                  have q20 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) q19 :); have q21 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q11 :);
                                                                  have q24 := (fun (q22 : Obj.El q11.obj) => HB.b._proof_1 (Slot.I (q4 (ieval q8 (ieval q12 q22)))) :); have q26 := (fun (q25 : Obj.El q11.obj) => Slot.I._proof_1 (q4 (ieval q8
                                                                  (ieval q12 q25))) :); have q27 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q11) q18 :); have q28 := (Transfer.Prog.plot_push _ (fun ρ => Stamp) q21 (Plot.app
                                                                  (Plot.asLegal q5 q11) q27) :); have q29 := (@Transfer.Prog.plot_push _ _ (fun ρ => Band) _ _ (fun i => Slot.I (q4 (ieval q8 (ieval q12 i)))) q21
                                                                  (@Transfer.Prog.plot_read _ _ _ _ _ _ q26 q28) :); have q30 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.b (q4 (ieval q8 (ieval q12 i)))) q21
                                                                  (@Transfer.Prog.plot_read _ _ _ _ _ _ q24 q29) :); have q31 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℝ)) (slotCap z) q11 :);
                                                                  have q33 := (Transfer.Prog.plot_readProp _ q32 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q30 q31) :); have q36 := (fun (q34 : Obj.El q11.obj) =>
                                                                  @instInvHy._proof_1 ℝ Real.instInv (Slot.a (q4 (ieval q8 (ieval q12 q34)))) :); have q39 := (fun (q37 : Obj.El q11.obj) => HB.a._proof_1 (Slot.I (q4 (ieval q8
                                                                  (ieval q12 q37)))) :); have q40 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.a (q4 (ieval q8 (ieval q12 i)))) q21
                                                                  (@Transfer.Prog.plot_read _ _ _ _ _ _ q39 q29) :); have q41 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q21 (@Transfer.Prog.plot_read _ _ _ _ _ _ q36 q40) :);
                                                                  have q42 := (Transfer.Prog.plot_readProp _ q32 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q41 q31) :); have q44 := (fun (q43 : Obj.El q11.obj) => Slot.t._proof_1 (q4 (ieval q8
                                                                  (ieval q12 q43))) :); have q45 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.t (q4 (ieval q8 (ieval q12 i)))) q21
                                                                  (@Transfer.Prog.plot_read _ _ _ _ _ _ q44 q28) :); have q46 := (Transfer.Prog.plot_readProp _ q32 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q45 q31) :); have q47 := (Plot.app
                                                                  (Plot.app (legal_and q11) q33) (Plot.app (Plot.app (legal_and q11) q42) q46) :); have q48 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (legal_and q11) q20) (fun i => Live z (q4
                                                                  (ieval q8 (ieval q12 i)))) q47 :); have q112 := (fun (q49 : Probe) (q50 : Obj.El (Arr q49.obj q11.obj)) (q51 : ∀ (j : Obj.El q49.obj), Settings.Has q16 (q9 (ieval q12
                                                                  (ieval q50 j))) ∧ Live z (q4 (ieval q8 (ieval q12 (ieval q50 j))))) (q52 : Plot q51) =>
                                                                  have q58 : (∀ (q54 : Obj.El q49.obj), Transfer.Prog.Fits ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ℝ) (fun
                                                                    (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => HSub.hSub (α := ℝ) ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (fixed ℝ)
                                                                    (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ) (fixed ℝ) Transfer.Prog.empty (vol z (p := q9 (ieval q12 (ieval q50 q54))) (plain z (q4 (ieval q8 (ieval q12
                                                                    (ieval q50 q54))))) (berth z (q4 (ieval q8 (ieval q12 (ieval q50 q54)))) (stow z (q13 (ieval q50 q54)))))) (vol z (p := q9 (ieval q12 (ieval q50 q54))) (berth z (q4
                                                                    (ieval q8 (ieval q12 (ieval q50 q54)))) (stow z (q13 (ieval q50 q54)))) (plain z (q4 (ieval q8 (ieval q12 (ieval q50 q54))))))) (fixed ℝ)) := (fun (q54 : Obj.El q49.obj) =>
                                                                  let q55 : (soil z (q9 (ieval q12 (ieval q50 q54)))) := plain z (q4 (ieval q8 (ieval q12 (ieval q50 q54))));
                                                                  let q56 : (soil z (q9 (ieval q12 (ieval q50 q54)))) := berth z (q4 (ieval q8 (ieval q12 (ieval q50 q54)))) (stow z (q13 (ieval q50 q54))); (@instSubHy._proof_1 ℝ Real.instSub
                                                                  (vol z q55 q56) (vol z q56 q55) :) :); have q59 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q49 :); have q60 := (Plot.app
                                                                  (@legal_ieval_const q49.obj q11.obj q50 q49) (plot_id q49) :); have q61 := (Plot.app (@legal_ieval_const q11.obj q7.obj q12 q49) q60 :); have q62 := (Plot.app
                                                                  (@legal_vol qi1 z q49) (Plot.app (Plot.asLegal q10 q49) q61) :); have q63 := (@legal_auto _ _ _ (instAllLegalEl (GermKit.U.standard Type)) q16.L q49 :); have q66 := (fun
                                                                  (q64 : Obj.El q49.obj) => @berth._proof_1 qi1 z (q9 (ieval q12 (ieval q50 q64))) (q4 (ieval q8 (ieval q12 (ieval q50 q64)))) Mode.canon :); have q68 := (@legal_auto _ _ _
                                                                  (instAllLegalEl (fixed (Option (Sigma q67)))) (Transfer.Prog.push PUnit.{1} q67 (fixed StationField) Transfer.Prog.empty z.k) q49 :); have q69 := (Transfer.Prog.plot_push _
                                                                  (fun ρ => Nat.Primes) q68 (Plot.app (Plot.asLegal q10 q49) q61) :); have q70 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℕ)) q16.n q49 :); have q71 := (@legal_auto _ _ _
                                                                  (instAllLegalEl (fixed ℝ)) q16.bar q49 :); have q72 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) (Transfer.Prog.plot_push _ (fun ρ => ℕ) q69 q70) q71 :);
                                                                  have q73 := (@legal_auto _ _ _ (instAllLegalEl (atlases z)) (maps z) q49 :); have q75 := (Transfer.Prog.plot_push _ (fun ρ => Type)
                                                                  (Transfer.Prog.plot_push _ q74 q72 q73) q63 :); have q76 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q49) q61 :); have q77 := (Transfer.Prog.plot_push _ (fun ρ =>
                                                                  Stamp) q75 (Plot.app (Plot.asLegal q5 q49) q76) :); have q78 := (@legal_auto _ _ _ (instAllLegalEl (fixed Gauge)) Mode.canon q49 :); have q79 := (Transfer.Prog.plot_push _
                                                                  (fun ρ => Gauge) q77 q78 :); have q80 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q62 q63) (fun i => plain z (q4 (ieval q8 (ieval q12 (ieval q50 i)))))
                                                                  (@Transfer.Prog.plot_read _ _ _ _ _ _ q66 q79) :); have q83 := (fun (q81 : Obj.El q49.obj) => @berth._proof_1 qi1 z (q9 (ieval q12 (ieval q50 q81))) (q4 (ieval q8 (ieval q12
                                                                  (ieval q50 q81)))) (stow z (q13 (ieval q50 q81))) :); have q84 := (@legal_abs ℝ Real.linearOrder Real.instAddGroup q49 :); have q87 := (fun (q85 : Obj.El q49.obj) =>
                                                                  @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hintCast (Mode.shift (q13 (ieval q50 q85)))) (hnatCast q16.n) :); have q90 := (fun (q88 : Obj.El q49.obj) =>
                                                                  @hintCast._proof_1 ℝ Real.instIntCast (Mode.shift (q13 (ieval q50 q88))) :); have q92 := (fun (q91 : Obj.El q49.obj) => Mode.shift._proof_1 (q13 (ieval q50 q91)) :);
                                                                  have q93 := (Transfer.Prog.plot_push _ (fun ρ => Gauge) q59 (Plot.app (Plot.asLegal q14 q49) q60) :); have q94 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℤ) _ _ (fun i =>
                                                                  Mode.shift (q13 (ieval q50 i))) q59 (@Transfer.Prog.plot_read _ _ _ _ _ _ q92 q93) :); have q95 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => hintCast
                                                                  (Mode.shift (q13 (ieval q50 i)))) q59 (@Transfer.Prog.plot_read _ _ _ _ _ _ q90 q94) :); have q96 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℝ)) (hnatCast q16.n) q49 :);
                                                                  have q97 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q87 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q95 q96) :); have q98 := (@Plot.app _ _ _ _ _ _ _ _ q84 (fun i => load z
                                                                  (Mode.shift (q13 (ieval q50 i)))) q97 :); have q99 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℝ)) (Scale.v (buoy z)) q49 :); have q100 := (Transfer.Prog.plot_push _
                                                                  (fun ρ => ℝ) (Transfer.Prog.plot_push _ (fun ρ => ℝ) q59 q98) q99 :); have q101 := (plot_ite (Transfer.Prog.plot_readProp _ q32 q100) (Plot.app
                                                                  (Plot.asLegal q14 q49) q60) q78 :); have q102 := (@Transfer.Prog.plot_push _ _ (fun ρ => Gauge) _ _ (fun i => stow z (q13 (ieval q50 i))) q77 q101 :);
                                                                  have q103 := (@Plot.app _ _ _ _ _ _ _ _ q80 (fun i => berth z (q4 (ieval q8 (ieval q12 (ieval q50 i)))) (stow z (q13 (ieval q50 i))))
                                                                  (@Transfer.Prog.plot_read _ _ _ _ _ _ q83 q102) :); have q104 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q62 q63) (fun i => berth z (q4 (ieval q8 (ieval q12 (ieval q50 i))))
                                                                  (stow z (q13 (ieval q50 i)))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q83 q102) :); have q105 := (@Plot.app _ _ _ _ _ _ _ _ q104 (fun i => plain z (q4 (ieval q8 (ieval q12
                                                                  (ieval q50 i))))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q66 q79) :); have q106 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) (Transfer.Prog.plot_push _ (fun ρ =>
                                                                  ℝ) q59 q103) q105 :); have q107 := (@Plot.app _ _ _ _ _ _ _ _ (@Scale.legal_res' q53 q49) (fun i => drag z (q4 (ieval q8 (ieval q12 (ieval q50 i)))) (q9 (ieval q12
                                                                  (ieval q50 i))) (stow z (q13 (ieval q50 i)))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q58 q106) :); have q110 := (fun (q108 : Obj.El q49.obj) => @mod_drag _ qi1 _ _ (And.left
                                                                  (q51 q108)) (@And.right _ _ (q51 q108)) _ (light_stow z (q13 (ieval q50 q108))) :); (@Plot.app _ _ _ _ _ _ _ _ q107 q110 (@plot_proof q49 _ q110) :) :);
                                                                  have q120 := (@plot_fun q11 (fun i => Settings.Has q16 (q9 (ieval q12 i)) ∧ Live z (q4 (ieval q8 (ieval q12 i)))) (fun i x => Scale.R q53) (trivialSpace Unit) q113 (fun i =>
                                                                  instLawTrivialSpaceUnit (Settings.Has q16 (q9 (ieval q12 i)) ∧ Live z (q4 (ieval q8 (ieval q12 i))))) (fun i x => Scale.instLawRWitnessInternalSpaceDyn q53) (fun i h =>
                                                                  Scale.res' q53 (drag z (q4 (ieval q8 (ieval q12 i))) (q9 (ieval q12 i)) (stow z (q13 i))) (q119 (q4 (ieval q8 (ieval q12 i))) (q9 (ieval q12 i)) (q13 i) h)) q112 :);
                                                                  have q126 := (fun (q121 : Probe) (q122 : Obj.El (Arr q121.obj q11.obj)) (q123 : ∀ (j : Obj.El q121.obj), ¬(Settings.Has q16 (q9 (ieval q12 (ieval q122 j))) ∧ Live z (q4
                                                                  (ieval q8 (ieval q12 (ieval q122 j)))))) (q124 : Plot q123) => @legal_auto _ _ _ (Scale.instAllLegalR q53) 0 q121 :); have q127 := (@plot_fun q11 (fun i => ¬(Settings.Has q16
                                                                  (q9 (ieval q12 i)) ∧ Live z (q4 (ieval q8 (ieval q12 i))))) (fun i x => Scale.R q53) (trivialSpace Unit) q113 (fun i => instLawTrivialSpaceUnit ¬(Settings.Has q16 (q9
                                                                  (ieval q12 i)) ∧ Live z (q4 (ieval q8 (ieval q12 i))))) (fun i x => Scale.instLawRWitnessInternalSpaceDyn q53) (fun i h => 0) q126 :); (plot_dite q48 q120 q127 :) :);
                                                                  (@plot_fun q7 (fun i => Mode) (fun i x => Scale.R q53) q6 q113 (fun i => instLawElInternalSpaceDyn (fixed Gauge)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn q53)
                                                                  (fun i a => if h : Settings.Has q16 (q9 i) ∧ Live z (q4 (ieval q8 i)) then Scale.res' q53 (drag z (q4 (ieval q8 i)) (q9 i) (stow z a)) (q119 (q4 (ieval q8 i))
                                                                  (q9 i) a h) else 0) q128 :) :); (@plot_fun q2 (fun i => HPrime) (fun i x => Mode → Scale.R q53) q6 q131 (fun i => instLawElInternalSpaceDyn hPrimes) (fun i x =>
                                                                  instLawForallHom) (fun i p a => if h : Settings.Has q16 p ∧ Live z (q4 i) then Scale.res' q53 (drag z (q4 i) p (stow z a)) (q119 (q4 i) p a h) else 0) q130 :) :);
                                                                  (@plot_fun q1 (fun i => Slot) (fun i x => HPrime → Mode → Scale.R q53) q6 (Space.hom q6 q131) (fun i => instLawElInternalSpaceDyn (fixed Stamp)) (fun i x => instLawForallHom)
                                                                     (fun i s p a => if h : Settings.Has q16 p ∧ Live z s then Scale.res' q53 (drag z s p (stow z a)) (q119 s p a h) else 0) q133 :))

include hp hs

lemma wharf_follows {a} (ha : z.Valid a) :
    z.drag s p a =ₐ[z.G.v] (z.wharf s p a).val := by
  rw [wharf,dif_pos ⟨hp,hs⟩,Scale.res',z.stow_valid ha]
  exact Scale.res_approx (z.mod_drag hp hs (by (set_option backward.isDefEq.respectTransparency false in
                                                have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                have q4 := @Iff.mp _ (¬Tropic.Cmp q3 (Tropic.Step.two q3) (Scale.v z.G) (Tropic.Step.one q3)) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                                have q5 := Tropic.Step.cmp_link q3 (Scale.v z.sharp) (Scale.v z.G) (Tropic.Step.one q3) (@And.right _ _ (@And.right _ _ (@Settings.on_G _))) (Tropic.Step.cmp_z _ _ _ _ q4)
                                                have q6 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v (d z)) (Scale.v (buoy z)) (Tropic.Step.one q3)) (@Iff.refl _) (@And.left _ _ (@gaps_buoy z))
                                                have q7 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => Scale.v (buoy z)) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3
                                                  (Scale.v (buoy z))) fun h => hintCast (Mode.shift a) / hnatCast z.n) }) 1 (Scale.v (buoy z)) 7 rfl rfl
                                                have q8 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => Scale.v (buoy z)) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3
                                                  (Scale.v (buoy z))) fun h => hintCast (Mode.shift a) / hnatCast z.n) }) 2 (Tropic.Step.cost q3 (Scale.v (buoy z))) 7 rfl rfl
                                                have q9 := Tropic.Mag.twoMark q3 (Tropic.Mag.join q3 (Scale.v (d z)) (Scale.v (buoy z)))
                                                have q10 := Tropic.Mag.weak _ _ _ (Tropic.Step.two q3) _ _ q7 _ _ q8 (Tropic.Step.cost_lb q3 (Scale.v (buoy z))) (Tropic.Step.cmp_z _ _ _ _ q6) q9
                                                have q11 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q3 _ _ _ _ (@Tropic.spot_intro q3 _ 2 _ 7 rfl rfl) (@Tropic.Mag.rightMark q3 _ _ _ (@Tropic.Mag.rootMark q3 _))) _ q10
                                                have q12 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 _ _ _ (@Tropic.Mag.ofOne q3 _ _ (@Tropic.spot_intro q3 _ 0 _ 7 rfl rfl))) _ q11
                                                have q13 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => Scale.v (buoy z)) (Tropic.fork q3 2 (fun h =>
                                                  Tropic.Step.cost q3 (Scale.v (buoy z))) fun h => hintCast (Mode.shift a) / hnatCast z.n) }) 0 (Tropic.Step.one q3) 7 rfl rfl
                                                have q14 := Tropic.checked q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => Scale.v (buoy z)) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3
                                                  (Scale.v (buoy z))) fun h => hintCast (Mode.shift a) / hnatCast z.n) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2))
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))))) 7 rfl rfl
                                                have q15 := Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ q7 q6 q5 _ q12 q14
                                                have q16 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => Scale.v (buoy z)) (Tropic.fork q3 2 (fun h =>
                                                  Tropic.Step.cost q3 (Scale.v (buoy z))) fun h => hintCast (Mode.shift a) / hnatCast z.n) }) 3 (hintCast (Mode.shift a) / hnatCast z.n) 7 rfl rfl
                                                have q18 := Tropic.Mag.rootMark q3 (Tropic.Mag.join q3 (Scale.v (d z)) (Scale.v (buoy z)))
                                                have q20 := Tropic.checked q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => Scale.v (buoy z)) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3
                                                  (Scale.v (buoy z))) fun h => hintCast (Mode.shift a) / hnatCast z.n) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) 7 rfl rfl
                                                have q23 := fun (q1 : ¬Light z a) => have q17 := (Tropic.Step.cmp_z q3 (Scale.v (buoy z)) (hintCast (Mode.shift a) / hnatCast z.n) (Tropic.Step.one q3) q1 :);
                                                  have q19 := (Tropic.Mag.weak _ _ _ _ _ _ q16 _ _ q13 ha q17 (Tropic.Mag.leftMark _ _ _ _ q18) :); have q21 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ q16 q1 q5 _ q19 q20 :);
                                                  (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q15 q21) :)
                                                exact byContradiction q23)))

lemma wharf_canon : z.wharf s p .canon = 0 := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Tropic.Step.two q4
   let q6 := Scale.R.val (wharf z s p Mode.canon)
   let q7 := drag z s p Mode.canon - q6
   let q8 := Tropic.Step.one q4
   let q9 := @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ q6 (@Scale.R.val z.G 0)
   let q10 : (Tropic.Basis q4) := { base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q7) (Tropic.fork q4 1 (fun h => q8) fun h => q9)) (Tropic.fork q4 3 (fun h => q6) (Tropic.fork q4 4 (fun h => drag z s p Mode.canon)
     fun h => Tropic.Step.zero q4)) }
   have q11 := Tropic.spot_intro q4 q10 4 (drag z s p Mode.canon) 11 rfl rfl
   have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q10 0 q7 11 rfl rfl) _ _ (Tropic.spot_intro q4 q10 3 q6 11 rfl rfl) _ _ q11 (Tropic.Op.subRow q4 (drag z s p Mode.canon) q6)
   have q13 := Tropic.Lin.ofGood _ _ false q6 false _ _ q11 (@drag_canon z qi1 s p)
   let q23 := Scale.v z.G
   have q26 := And.right (And.right (Settings.gaps z.toSettings))
   have q27 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v (d z)) z.bar q8) (@Iff.refl _) (@And.right _ _ (@gaps_d z))
   have q28 := Tropic.Step.cmp_link q4 (Scale.v z.r) z.bar q8 (And.left (And.right q26)) (Tropic.Step.cmp_z _ _ _ _ q27)
   have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q10 _ (@Tropic.Lin.radd q4 q10 q9 _ (Tropic.spot_intro q4 q10 2 q9 11 rfl rfl) _ _ (@Tropic.spot_intro q4 q10 5 _ 11 rfl rfl) q6 _ (Tropic.spot_intro q4 q10 3 q6 11 rfl rfl)
     (@Tropic.Op.subRow q4 q6 _))) _ (@Tropic.Lin.rzNeg q4 q10 _ q12)
   have q32 := Tropic.spot_intro q4 q10 5 (Tropic.Step.zero q4) 11 rfl rfl
   have q33 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q9 _ q31) (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Lin.ofGood _ _ false q9 false _ _ q32 rfl)
   have q34 := Tropic.Lin.ofGood _ _ false q9 true _ _ q11 (@drag_canon z qi1 s p)
   have q41 := @Iff.mp _ (¬Tropic.Cmp q4 q23 q8 q7) (@Iff.refl _) (@wharf_follows _ qi1 _ _ hp hs _ (valid_canon z))
   have q42 := Tropic.checked q4 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) 11 rfl rfl
   have q44 := fun (q1 : ¬wharf z s p Mode.canon = 0) => have q18 := (fun (q17 : Tropic.Good q4 false false q6) => q1 (@Iff.mpr _ _ (@RTrop.eq _ _ _) q17) :); have q20 := (fun (q2 : ¬Tropic.Cmp q4 q5 q6 q7) =>
     have q14 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q10 0 q7 11 rfl rfl) q2 :); have q15 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 4)) q13 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 0))) q14 :); have q16 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q6 _ q12) _ q15 :); (Tropic.Lin.finish q4 q10 false q6 false (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro q4 _ 3 q6 11 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) q16 0 (@Tropic.checked q4 q10 _ 11 rfl rfl) q18 :) :); have q21 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q20) q18 :); have q25 := (fun (q22 : ¬Tropic.Cmp q4 q23 q8 q9) =>
     @Iff.mp _ (¬¬Grow q23 1 q9) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.R.gap _ _ _) (@Iff.mpr _ _ (@Iff.refl _) q18)) (@Iff.mpr _ _ (@Iff.refl _) q22) :); have q29 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q10 1 q8 11 rfl rfl) _ _ (Tropic.spot_intro q4 q10 2 q9 11 rfl rfl) (byContradiction q25) q28 (Tropic.Mag.rootMark q4 q23) :); have q37 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q25) q28 :);
     have q39 := (fun (q30 : ¬Tropic.Cmp q4 q5 q9 q7) => have q35 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q10 0 q7 11 rfl rfl) q30 :); have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 4))) q34 (Tropic.Pack.spot (Nat.pow 11 0)) q35 :); (Tropic.Lin.finish q4 q10 false q9 true (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q4 q10 2 q9 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))))) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))
     (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Lin.plus _ _ _ _ _ q33 _ q36) 0 (@Tropic.checked q4 q10 _ 11 rfl rfl) q37 :) :); have q40 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q10 2 q9 11 rfl rfl) _ _
     (Tropic.spot_intro q4 q10 0 q7 11 rfl rfl) (byContradiction q39) q37 (Tropic.Mag.twoMark q4 q23) :); have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q10 0 q7 11 rfl rfl) _ _
     (Tropic.spot_intro q4 q10 1 q8 11 rfl rfl) q41 q21 _ (Tropic.Mag.plus _ _ _ _ q29 _ q40) q42 :); (Tropic.Mag.finish _ _ q43 :)
   exact byContradiction q44)

lemma wharf_sep :
    z.wharf s p .sep = z.G.res (s.t * s.nu * z.k.diff p / 2) :=
  (Scale.res_eq ((z.debt_sep hp hs).symm.trans (z.wharf_follows hp hs z.valid_sep))).symm

lemma wharf_twist {a e} (ha : z.Valid a) (me : z.d.Mod (z.load e)) :
    z.wharf s p (a.twist e) = z.wharf s p a - z.G.res (z.fare p e * s.nu) := by
  have h := z.drag_twist hp hs a (e := e) (by (set_option backward.isDefEq.respectTransparency false in
                                               let q2 := z.toSettings
                                               have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                               let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                               let q5 := Tropic.Step.one q4
                                               have q6 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v q2.u) q2.bar q5) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                               have q7 := Tropic.Step.cmp_link q4 (Scale.v q2.r) q2.bar q5 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q6)
                                               have q8 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Scale.v (d z)) (Scale.v q2.r)) (Scale.v q2.h)) (Scale.v q2.G))
                                               have q9 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q8)
                                               have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q4 4
                                                 (Tropic.fork q4 3 (fun h => Tropic.Step.cost q4 (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 (Scale.v q2.G)) fun h =>
                                                 hintCast e / hnatCast q2.n)) }) 1 q2.bar 7 rfl rfl
                                               have q11 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q4 4
                                                 (Tropic.fork q4 3 (fun h => Tropic.Step.cost q4 (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 (Scale.v q2.G)) fun h =>
                                                 hintCast e / hnatCast q2.n)) }) 0 q5 7 rfl rfl
                                               have q12 := Tropic.Mag.weak _ _ _ _ _ _ q10 _ _ q11 (And.right (Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q6) (Tropic.Mag.rightMark _ _ _ _ q9)
                                               have q13 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@gaps_d z))) q7 _ q12
                                                 (@Tropic.checked q4 _ _ 7 rfl rfl)
                                               have q14 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                               have q15 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v q2.r) (Scale.v q2.h) q5) (@Iff.refl _) (And.left (And.right q14))
                                               have q16 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q11)) _ (@Tropic.Mag.plus q4 _ _ _ (@Tropic.Mag.marked q4 _ _ _ _
                                                 (@Tropic.spot_intro q4 _ 3 _ 7 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q8))) _ (@Tropic.Mag.weak q4 _ _ _ _ _ (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) _ _
                                                 (@Tropic.spot_intro q4 _ 3 _ 7 rfl rfl) (@Tropic.Step.cost_lb q4 _) (@Tropic.Step.cmp_z q4 _ _ q5 q15) (@Tropic.Mag.twoMark q4 _)))
                                               have q17 := Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) q15 q7 _ q16 (@Tropic.checked q4 _ _ 7 rfl rfl)
                                               have q18 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v q2.h) (Scale.v q2.G) q5) (@Iff.refl _) (@And.right _ _ (And.right q14))
                                               have q19 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q4 4
                                                 (Tropic.fork q4 3 (fun h => Tropic.Step.cost q4 (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 (Scale.v q2.G)) fun h =>
                                                 hintCast e / hnatCast q2.n)) }) 4 (Scale.v q2.G) 7 rfl rfl
                                               have q20 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q4 4
                                                 (Tropic.fork q4 3 (fun h => Tropic.Step.cost q4 (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 (Scale.v q2.G)) fun h =>
                                                 hintCast e / hnatCast q2.n)) }) 5 (Tropic.Step.cost q4 (Scale.v q2.G)) 7 rfl rfl
                                               have q21 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Scale.v (d z)) (Scale.v q2.r)) (Scale.v q2.h)) (Scale.v q2.G))
                                               have q22 := Tropic.Mag.weak _ _ _ (Tropic.Step.two q4) _ _ q19 _ _ q20 (Tropic.Step.cost_lb q4 (Scale.v q2.G)) (Tropic.Step.cmp_z _ _ _ _ q18) q21
                                               have q23 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 5 _ 7 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ _ q8)) _ q22
                                               have q24 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q11)) _ q23
                                               have q25 := Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ (@Tropic.spot_intro q4 _ 4 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (And.right q14))) q7 _ q24
                                                 (@Tropic.checked q4 _ _ 7 rfl rfl)
                                               have q26 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q13 q17) q25
                                               have q28 := fun (q1 : ¬Scale.Mod q2.G (load z e)) => have q27 := (Tropic.Mag.joinOut _ _ _ _ q26 (@Tropic.Mag.forceOut q4 _ _ _ q5 _ q11 _ _ (@Tropic.spot_intro q4 _ 6 _ 7 rfl rfl) q1 q7 _
                                                 (@Tropic.Mag.weak q4 _ _ _ _ _ (@Tropic.spot_intro q4 _ 6 _ 7 rfl rfl) q5 _ q11 me (@Tropic.Step.cmp_z q4 _ _ q5 q1) (@Tropic.Mag.leftMark q4 _ _ _ q9))
                                                 (@Tropic.checked q4 _ _ 7 rfl rfl)) :); (Tropic.Mag.finish _ _ q27 :)
                                               exact byContradiction q28))
  rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq']
  exact Scale.res_eq (by (set_option backward.isDefEq.respectTransparency false in
                          rename_i qi1
                          let q2 := z.toSettings
                          let q3 := fare z p e * Slot.nu s
                          let q4 := Scale.R.val (wharf z s p a - wharf z s p (Mode.twist a e))
                          have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                          let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                          let q8 := Tropic.Step.two q7
                          let q9 := q3 - q4
                          let q10 := Tropic.Step.one q7
                          have q11 := Tropic.spot_intro q7 ({ base := 23, env := Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => drag z s p a - drag z s p (Mode.twist a e) - q3) (Tropic.fork q7 1 (fun h => q10) fun h => q9))
                                                                (Tropic.fork q7 3 (fun h => Scale.R.val (wharf z s p a) - Scale.R.val (wharf z s p (Mode.twist a e))) (Tropic.fork q7 4 (fun h => Scale.R.val (wharf z s p (Mode.twist a e)))
                                                                fun h => Scale.R.val (wharf z s p a)))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => q3) (Tropic.fork q7 7 (fun h => drag z s p a - Scale.R.val (wharf z s p a)) fun h =>
                            drag z s p a)) (Tropic.fork q7 9 (fun h => drag z s p (Mode.twist a e) - Scale.R.val (wharf z s p (Mode.twist a e))) (Tropic.fork q7 10 (fun h => drag z s p (Mode.twist a e)) fun h => drag z s p a - drag z s p
                            (Mode.twist a e)))) }) 2 q9 23 rfl rfl
                          have q12 := Tropic.spot_intro q7 ({ base := 23, env := Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => drag z s p a - drag z s p (Mode.twist a e) - q3) (Tropic.fork q7 1 (fun h => q10) fun h => q9))
                                                                (Tropic.fork q7 3 (fun h => Scale.R.val (wharf z s p a) - Scale.R.val (wharf z s p (Mode.twist a e))) (Tropic.fork q7 4 (fun h => Scale.R.val (wharf z s p (Mode.twist a e)))
                                                                fun h => Scale.R.val (wharf z s p a)))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => q3) (Tropic.fork q7 7 (fun h => drag z s p a - Scale.R.val (wharf z s p a)) fun h =>
                            drag z s p a)) (Tropic.fork q7 9 (fun h => drag z s p (Mode.twist a e) - Scale.R.val (wharf z s p (Mode.twist a e))) (Tropic.fork q7 10 (fun h => drag z s p (Mode.twist a e)) fun h => drag z s p a - drag z s p
                            (Mode.twist a e)))) }) 3 (Scale.R.val (wharf z s p a) - Scale.R.val (wharf z s p (Mode.twist a e))) 23 rfl rfl
                          have q13 := Tropic.spot_intro q7 ({ base := 23, env := Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => drag z s p a - drag z s p (Mode.twist a e) - q3) (Tropic.fork q7 1 (fun h => q10) fun h => q9))
                                                                (Tropic.fork q7 3 (fun h => Scale.R.val (wharf z s p a) - Scale.R.val (wharf z s p (Mode.twist a e))) (Tropic.fork q7 4 (fun h => Scale.R.val (wharf z s p (Mode.twist a e)))
                                                                fun h => Scale.R.val (wharf z s p a)))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => q3) (Tropic.fork q7 7 (fun h => drag z s p a - Scale.R.val (wharf z s p a)) fun h =>
                            drag z s p a)) (Tropic.fork q7 9 (fun h => drag z s p (Mode.twist a e) - Scale.R.val (wharf z s p (Mode.twist a e))) (Tropic.fork q7 10 (fun h => drag z s p (Mode.twist a e)) fun h => drag z s p a - drag z s p
                            (Mode.twist a e)))) }) 6 q3 23 rfl rfl
                          have q14 := Tropic.Op.subRow q7 q3 (Scale.R.val (wharf z s p a) - Scale.R.val (wharf z s p (Mode.twist a e)))
                          have q15 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q13 q14)
                          have q16 := Tropic.Op.subRow q7 (drag z s p a) (Scale.R.val (wharf z s p a))
                          have q17 := Tropic.spot_intro q7 ({ base := 23, env := Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => drag z s p a - drag z s p (Mode.twist a e) - q3) (Tropic.fork q7 1 (fun h => q10) fun h => q9))
                                                                (Tropic.fork q7 3 (fun h => Scale.R.val (wharf z s p a) - Scale.R.val (wharf z s p (Mode.twist a e))) (Tropic.fork q7 4 (fun h => Scale.R.val (wharf z s p (Mode.twist a e)))
                                                                fun h => Scale.R.val (wharf z s p a)))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => q3) (Tropic.fork q7 7 (fun h => drag z s p a - Scale.R.val (wharf z s p a)) fun h =>
                            drag z s p a)) (Tropic.fork q7 9 (fun h => drag z s p (Mode.twist a e) - Scale.R.val (wharf z s p (Mode.twist a e))) (Tropic.fork q7 10 (fun h => drag z s p (Mode.twist a e)) fun h => drag z s p a - drag z s p
                            (Mode.twist a e)))) }) 7 (drag z s p a - Scale.R.val (wharf z s p a)) 23 rfl rfl
                          have q18 := Tropic.spot_intro q7 ({ base := 23, env := Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => drag z s p a - drag z s p (Mode.twist a e) - q3) (Tropic.fork q7 1 (fun h => q10) fun h => q9))
                                                                (Tropic.fork q7 3 (fun h => Scale.R.val (wharf z s p a) - Scale.R.val (wharf z s p (Mode.twist a e))) (Tropic.fork q7 4 (fun h => Scale.R.val (wharf z s p (Mode.twist a e)))
                                                                fun h => Scale.R.val (wharf z s p a)))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => q3) (Tropic.fork q7 7 (fun h => drag z s p a - Scale.R.val (wharf z s p a)) fun h =>
                            drag z s p a)) (Tropic.fork q7 9 (fun h => drag z s p (Mode.twist a e) - Scale.R.val (wharf z s p (Mode.twist a e))) (Tropic.fork q7 10 (fun h => drag z s p (Mode.twist a e)) fun h => drag z s p a - drag z s p
                            (Mode.twist a e)))) }) 5 (Scale.R.val (wharf z s p a)) 23 rfl rfl
                          have q19 := Tropic.spot_intro q7 ({ base := 23, env := Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => drag z s p a - drag z s p (Mode.twist a e) - q3) (Tropic.fork q7 1 (fun h => q10) fun h => q9))
                                                                (Tropic.fork q7 3 (fun h => Scale.R.val (wharf z s p a) - Scale.R.val (wharf z s p (Mode.twist a e))) (Tropic.fork q7 4 (fun h => Scale.R.val (wharf z s p (Mode.twist a e)))
                                                                fun h => Scale.R.val (wharf z s p a)))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => q3) (Tropic.fork q7 7 (fun h => drag z s p a - Scale.R.val (wharf z s p a)) fun h =>
                            drag z s p a)) (Tropic.fork q7 9 (fun h => drag z s p (Mode.twist a e) - Scale.R.val (wharf z s p (Mode.twist a e))) (Tropic.fork q7 10 (fun h => drag z s p (Mode.twist a e)) fun h => drag z s p a - drag z s p
                            (Mode.twist a e)))) }) 8 (drag z s p a) 23 rfl rfl
                          have q20 := Tropic.Lin.rzPlus _ _ _ q15 _ (Tropic.Lin.radd _ _ _ _ q17 _ _ q18 _ _ q19 q16)
                          have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 _ _ _ (@Tropic.spot_intro q7 _ 3 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 4 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 5 _ 23 rfl rfl)
                            (@Tropic.Op.subRow q7 _ _)) _ q20
                          have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 _ _ (@Tropic.Lin.radd q7 _ _ _ (@Tropic.spot_intro q7 _ 11 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 10 _ 23 rfl rfl) _ _ q19
                            (@Tropic.Op.subRow q7 _ _))) _ (@Tropic.Lin.rzNeg q7 _ _ (@Tropic.Lin.radd q7 _ _ _ (@Tropic.spot_intro q7 _ 0 _ 23 rfl rfl) q3 _ q13 _ _ (@Tropic.spot_intro q7 _ 11 _ 23 rfl rfl) (@Tropic.Op.subRow q7 _ q3)))
                          have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 _ _ (@Tropic.Lin.radd q7 _ _ _ (@Tropic.spot_intro q7 _ 9 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 4 _ 23 rfl rfl) _ _
                            (@Tropic.spot_intro q7 _ 10 _ 23 rfl rfl) (@Tropic.Op.subRow q7 _ _))) _ q22
                          have q24 := Tropic.Lin.ofZero _ _ false q9 _ (Tropic.Lin.rzPlus _ _ _ q21 _ q23)
                          have q28 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.u) q2.bar q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                          have q29 := Tropic.Step.cmp_link q7 (Scale.v q2.r) q2.bar q10 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q28)
                          have q35 := Tropic.spot_intro q7 ({ base := 23, env := Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => drag z s p a - drag z s p (Mode.twist a e) - q3) (Tropic.fork q7 1 (fun h => q10) fun h => q9))
                                                                (Tropic.fork q7 3 (fun h => Scale.R.val (wharf z s p a) - Scale.R.val (wharf z s p (Mode.twist a e))) (Tropic.fork q7 4 (fun h => Scale.R.val (wharf z s p (Mode.twist a e)))
                                                                fun h => Scale.R.val (wharf z s p a)))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => q3) (Tropic.fork q7 7 (fun h => drag z s p a - Scale.R.val (wharf z s p a)) fun h =>
                            drag z s p a)) (Tropic.fork q7 9 (fun h => drag z s p (Mode.twist a e) - Scale.R.val (wharf z s p (Mode.twist a e))) (Tropic.fork q7 10 (fun h => drag z s p (Mode.twist a e)) fun h => drag z s p a - drag z s p
                            (Mode.twist a e)))) }) 9 (drag z s p (Mode.twist a e) - Scale.R.val (wharf z s p (Mode.twist a e))) 23 rfl rfl
                          have q36 := Tropic.spot_intro q7 ({ base := 23, env := Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => drag z s p a - drag z s p (Mode.twist a e) - q3) (Tropic.fork q7 1 (fun h => q10) fun h => q9))
                                                                (Tropic.fork q7 3 (fun h => Scale.R.val (wharf z s p a) - Scale.R.val (wharf z s p (Mode.twist a e))) (Tropic.fork q7 4 (fun h => Scale.R.val (wharf z s p (Mode.twist a e)))
                                                                fun h => Scale.R.val (wharf z s p a)))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => q3) (Tropic.fork q7 7 (fun h => drag z s p a - Scale.R.val (wharf z s p a)) fun h =>
                            drag z s p a)) (Tropic.fork q7 9 (fun h => drag z s p (Mode.twist a e) - Scale.R.val (wharf z s p (Mode.twist a e))) (Tropic.fork q7 10 (fun h => drag z s p (Mode.twist a e)) fun h => drag z s p a - drag z s p
                            (Mode.twist a e)))) }) 1 q10 23 rfl rfl
                          have q37 := @wharf_follows _ qi1 _ _ hp hs _ (Valid.twist ha me)
                          have q38 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.G) q10 (drag z s p (Mode.twist a e) - Scale.R.val (wharf z s p (Mode.twist a e)))) (@Iff.refl _) q37
                          have q40 := Tropic.checked q7 ({ base := 23, env := Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => drag z s p a - drag z s p (Mode.twist a e) - q3) (Tropic.fork q7 1 (fun h => q10) fun h => q9))
                                                             (Tropic.fork q7 3 (fun h => Scale.R.val (wharf z s p a) - Scale.R.val (wharf z s p (Mode.twist a e))) (Tropic.fork q7 4 (fun h => Scale.R.val (wharf z s p (Mode.twist a e)))
                                                             fun h => Scale.R.val (wharf z s p a)))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => q3) (Tropic.fork q7 7 (fun h => drag z s p a - Scale.R.val (wharf z s p a)) fun h =>
                            drag z s p a)) (Tropic.fork q7 9 (fun h => drag z s p (Mode.twist a e) - Scale.R.val (wharf z s p (Mode.twist a e))) (Tropic.fork q7 10 (fun h => drag z s p (Mode.twist a e)) fun h => drag z s p a - drag z s p
                            (Mode.twist a e)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                            (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))) 23 rfl rfl
                          have q43 := Tropic.spot_intro q7 ({ base := 23, env := Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => drag z s p a - drag z s p (Mode.twist a e) - q3) (Tropic.fork q7 1 (fun h => q10) fun h => q9))
                                                                (Tropic.fork q7 3 (fun h => Scale.R.val (wharf z s p a) - Scale.R.val (wharf z s p (Mode.twist a e))) (Tropic.fork q7 4 (fun h => Scale.R.val (wharf z s p (Mode.twist a e)))
                                                                fun h => Scale.R.val (wharf z s p a)))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => q3) (Tropic.fork q7 7 (fun h => drag z s p a - Scale.R.val (wharf z s p a)) fun h =>
                            drag z s p a)) (Tropic.fork q7 9 (fun h => drag z s p (Mode.twist a e) - Scale.R.val (wharf z s p (Mode.twist a e))) (Tropic.fork q7 10 (fun h => drag z s p (Mode.twist a e)) fun h => drag z s p a - drag z s p
                            (Mode.twist a e)))) }) 0 (drag z s p a - drag z s p (Mode.twist a e) - q3) 23 rfl rfl
                          have q48 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.G) q10 (drag z s p a - drag z s p (Mode.twist a e) - q3)) (@Iff.refl _) h
                          have q50 := Tropic.checked q7 ({ base := 23, env := Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => drag z s p a - drag z s p (Mode.twist a e) - q3) (Tropic.fork q7 1 (fun h => q10) fun h => q9))
                                                             (Tropic.fork q7 3 (fun h => Scale.R.val (wharf z s p a) - Scale.R.val (wharf z s p (Mode.twist a e))) (Tropic.fork q7 4 (fun h => Scale.R.val (wharf z s p (Mode.twist a e)))
                                                             fun h => Scale.R.val (wharf z s p a)))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => q3) (Tropic.fork q7 7 (fun h => drag z s p a - Scale.R.val (wharf z s p a)) fun h =>
                            drag z s p a)) (Tropic.fork q7 9 (fun h => drag z s p (Mode.twist a e) - Scale.R.val (wharf z s p (Mode.twist a e))) (Tropic.fork q7 10 (fun h => drag z s p (Mode.twist a e)) fun h => drag z s p a - drag z s p
                            (Mode.twist a e)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                            (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))) 23 rfl rfl
                          have q52 := fun (q1 : ¬AlmostEq (Scale.v q2.G) q3 q4) => have q27 := (fun (q26 : ¬Tropic.Cmp q7 (Scale.v q2.G) q10 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q26) :); have q30 := (Tropic.Step.cmp_link _ _ _ _
                            (byContradiction q27) q29 :); have q32 := (fun (q25 : Tropic.Cmp q7 q8 q9 (drag z s p a - Scale.R.val (wharf z s p a))) => have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _ q17 _ _
                            (@Tropic.spot_intro q7 _ 1 q10 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@wharf_follows z qi1 p s hp hs a ha)) (Tropic.Step.cmp_link _ _ _ _ q25 q30) _ (@Tropic.Mag.plus q7 _ _ _ (@Tropic.Mag.weak q7 _ _ _ q10 _
                            (@Tropic.spot_intro q7 _ 1 q10 23 rfl rfl) q9 _ q11 (byContradiction q27) q29 (@Tropic.Mag.rootMark q7 _)) _ (@Tropic.Mag.weak q7 _ _ q8 q9 _ q11 _ _ q17 q25 q30 (@Tropic.Mag.twoMark q7 _)))
                            (@Tropic.checked q7 _ _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q31 :) :); have q33 := (Tropic.Lin.plus _ _ _ _ _ q24 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))
                            (Tropic.Lin.ofSmall _ _ false _ true _ _ q17 q32) :); have q42 := (fun (q34 : Tropic.Cmp q7 q8 q9 (drag z s p (Mode.twist a e) - Scale.R.val (wharf z s p (Mode.twist a e)))) =>
                            have q39 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 _ _ _ q10 _ q36 q9 _ q11 (byContradiction q27) q29 (@Tropic.Mag.rootMark q7 _)) _ (@Tropic.Mag.weak q7 _ _ q8 q9 _ q11 _ _ q35 q34 q30
                            (@Tropic.Mag.twoMark q7 _)) :); have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _ q35 _ _ q36 q38 (Tropic.Step.cmp_link _ _ _ _ q34 q30) _ q39 q40 :); (Tropic.Mag.finish _ _ q41 :) :); have q46 := (fun
                            (q5 : ¬Tropic.Cmp q7 q8 q9 (drag z s p a - drag z s p (Mode.twist a e) - q3)) => have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q35 q42)
                            (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q43 q5) :); (Tropic.Lin.finish q7
                            ({ base := 23, env := Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => drag z s p a - drag z s p (Mode.twist a e) - q3) (Tropic.fork q7 1 (fun h => q10) fun h => q9)) (Tropic.fork q7 3 (fun h =>
                                 Scale.R.val (wharf z s p a) - Scale.R.val (wharf z s p (Mode.twist a e))) (Tropic.fork q7 4 (fun h => Scale.R.val (wharf z s p (Mode.twist a e))) fun h => Scale.R.val (wharf z s p a)))) (Tropic.fork q7 8
                            (Tropic.fork q7 6 (fun h => q3) (Tropic.fork q7 7 (fun h => drag z s p a - Scale.R.val (wharf z s p a)) fun h => drag z s p a)) (Tropic.fork q7 9 (fun h => drag z s p (Mode.twist a e) - Scale.R.val (wharf z s p
                            (Mode.twist a e))) (Tropic.fork q7 10 (fun h => drag z s p (Mode.twist a e)) fun h => drag z s p a - drag z s p (Mode.twist a e)))) }) false q9 true (Tropic.Pack.spot (Nat.pow 23 2))
                            (@Tropic.spot_intro q7 _ 2 q9 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot
                            (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 3)))
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 23 8)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 23 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 23 8))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))))))))
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Lin.plus _ _ _ _ _ q33 _ q44) 0
                            (@Tropic.checked q7 _ _ 23 rfl rfl) q30 :) :); have q47 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q46) q30 :); have q49 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 _ _ _ q10 _ q36 q9 _ q11
                            (byContradiction q27) q29 (@Tropic.Mag.rootMark q7 _)) _ (@Tropic.Mag.weak q7 _ _ q8 q9 _ q11 _ _ q43 (byContradiction q46) q30 (@Tropic.Mag.twoMark q7 _)) :);
                            have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _ q43 _ _ q36 q48 q47 _ q49 q50 :); (Tropic.Mag.finish _ _ q51 :)
                          exact byContradiction q52))

end Params
end OAI.NumberTheory.RankCircuits.Square
