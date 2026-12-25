-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: station trial signatures. -/
module
public import OAI.NumberTheory.RankCircuits.Square.Station
public import OAI.NumberTheory.RankCircuits.NSA.Between

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

theorem gaps_mid {G H : Scale} (h : G < H) :
    (1 ≺ₐ[(G.mid H).v] H.v) ∧ (1 ≺ₐ[G.v] (G.mid H).v) :=
  (Scale.mid_gap h).symm

namespace Params
variable (z : Params)

def basic := z.u.mid (Scale.of z.bar (by (set_option backward.isDefEq.respectTransparency false in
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
                                            (@Tropic.checked q5 _ _ 7 rfl rfl) :); have q25 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q24 q23) _ (@Tropic.Mag.weak q5 _ _ q6 q3 _
                                            (@Tropic.spot_intro q5 _ 2 q3 7 rfl rfl) _ _ q24 (Tropic.Step.cost_lb q5 q3) (Tropic.Step.cmp_z _ _ _ _ q19) (Tropic.Mag.twoMark q5 (Scale.v q2.u))) :); have q26 := (Tropic.Mag.plus _ _ _ _
                                            (@Tropic.Mag.ofUnit q5 _ _ _ (Tropic.Mag.ofOne _ _ _ q16)) _ q25 :); have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _ (@Tropic.spot_intro q5 _ 2 q3 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                            (@And.right _ _ (@Settings.on_u q2))) q9 _ q26 (@Tropic.checked q5 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q27 :)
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
def bigger := z.basic.mid (Scale.of z.bar (by (set_option backward.isDefEq.respectTransparency false in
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
                                                 (@Tropic.checked q5 _ _ 7 rfl rfl) :); have q25 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q24 q23) _ (@Tropic.Mag.weak q5 _ _ q6 q3 _
                                                 (@Tropic.spot_intro q5 _ 2 q3 7 rfl rfl) _ _ q24 (Tropic.Step.cost_lb q5 q3) (Tropic.Step.cmp_z _ _ _ _ q19) (Tropic.Mag.twoMark q5 (Scale.v q2.u))) :); have q26 := (Tropic.Mag.plus _ _ _ _
                                                 (@Tropic.Mag.ofUnit q5 _ _ _ (Tropic.Mag.ofOne _ _ _ q16)) _ q25 :); have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _ (@Tropic.spot_intro q5 _ 2 q3 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                 (@And.right _ _ (@Settings.on_u q2))) q9 _ q26 (@Tropic.checked q5 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q27 :)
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

/-- Width scale intermediate between user parameters and the bar. Extra
headroom in roomy trials. -/
def d := bif z.roomy then z.bigger else z.basic

theorem gaps_basic :
    z.u < z.basic ∧ (1 ≺ₐ[z.basic.v] z.bar) := by
  unfold basic; (set_option backward.isDefEq.respectTransparency false in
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
                 let q21 := Scale.v q2.u
                 have q22 := @Iff.mp _ (¬Tropic.Cmp q6 q21 q3 q8) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
                 have q23 := Tropic.Step.cmp_link _ q7 _ _ (Tropic.Step.cost_lb q6 q3) (Tropic.Step.cmp_z _ _ _ _ q22)
                 have q27 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q17) fun h => q8) (Tropic.fork q6 2 (fun h => q3) fun h => horizonH) }) 0 q17 7 rfl rfl
                 have q31 := fun (q20 : Tropic.Cmp q6 q7 q17 q8) => have q24 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 0 q17 7 rfl rfl) _ _ q18 q20 q23 (Tropic.Mag.twoMark q6 q21) :); have q25 := (Tropic.Mag.plus _ _ _ _
                   (@Tropic.Mag.ofUnit q6 _ _ _ q19) _ q24 :); have q26 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 0 q17 7 rfl rfl) _ q25 (@Tropic.checked q6 _ _ 7 rfl rfl) :); have q28 := (Tropic.Mag.plus _ _ _ _
                   (Tropic.Mag.marked _ _ _ _ _ q27 q26) _ (@Tropic.Mag.weak q6 _ q21 q7 q3 _ (@Tropic.spot_intro q6 _ 2 q3 7 rfl rfl) q17 _ q27 (Tropic.Step.cost_lb q6 q3) (Tropic.Step.cmp_z _ _ _ _ q22) (Tropic.Mag.twoMark q6 q21)) :);
                   have q29 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (Tropic.Mag.ofOne _ _ _ q18)) _ q28 :); have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ (@Tropic.spot_intro q6 _ 2 q3 7 rfl rfl) (@Iff.mp _ _
                   (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))) q10 _ q29 (@Tropic.checked q6 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q30 :)
                 have q32 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q17) fun h => q8) (Tropic.fork q6 2 (fun h => q3) fun h => horizonH) }) 2 q3 7 rfl rfl
                 have q33 := Tropic.Mag.weak _ _ _ q7 _ _ q27 _ _ q32 (Tropic.Step.cost_ub _ _ q31) q23 (Tropic.Mag.twoMark q6 (Scale.v q2.r))
                 have q34 := Tropic.Mag.plus _ _ _ _ q33 _ (@Tropic.Mag.weak q6 _ _ _ q3 _ q32 q8 _ q18 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q22) (@Tropic.Mag.rootMark q6 _))
                 have q35 := Tropic.Mag.ofUnit q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q17) fun h => q8) (Tropic.fork q6 2 (fun h => q3) fun h => horizonH) }) (Scale.v q2.r) (Tropic.Pack.swap (Tropic.Pack.spot
                   (Nat.pow 7 1))) q19
                 have q36 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 0 _ 7 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q35 _ q34) (@Tropic.checked q6 _ _ 7 rfl rfl)
                 have q37 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q17) fun h => q8) (Tropic.fork q6 2 (fun h => q3) fun h => horizonH) }) 3 horizonH 7 rfl rfl
                 have q39 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.r) horizonH q8) (@Iff.refl _) (Scale.below q2.r)
                 have q40 := Tropic.checked q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q17) fun h => q8) (Tropic.fork q6 2 (fun h => q3) fun h => horizonH) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                   (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) 7 rfl rfl
                 have q42 := fun (q4 : ¬BelowHorizon q3) => have q12 := (fun (q11 : ¬Tropic.Cmp q6 q3 horizonH q8) => q4 (@Iff.mpr _ _ (@Iff.refl _) q11) :); have q38 := (Tropic.Mag.weak _ _ _ _ _ _ q37 _ _ q18
                   (Classical.byContradiction q12) q16 q36 :); have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ q37 q39 q10 _ q38 q40 :); (Tropic.Mag.finish _ _ q41 :)
                 have q43 := Classical.byContradiction q42
                 let q44 := Scale.of q3 q43
                 let q45 := Scale.mid q2.u q44
                 let q46 := Scale.v q45
                 let q48 := Scale.v q44
                 have q49 := @Iff.mp _ (¬Tropic.Cmp q6 q21 q3 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                 let q50 := Tropic.Step.cost q6 q48
                 have q51 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                 have q52 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q17) (Tropic.fork q6 1 (fun h => q8) fun h => q3)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q48) fun h => q50)
                   (Tropic.fork q6 5 (fun h => 2) fun h => Tropic.Op.sub q6 2 q48)) }) 1 q8 11 rfl rfl
                 have q53 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q52)
                 have q57 := fun (q55 : Tropic.Good q6 false false q17) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q55)
                 have q59 := Tropic.Mag.ofUnit q6 ({ base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q17) (Tropic.fork q6 1 (fun h => q8) fun h => q3)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q48) fun h => q50)
                   (Tropic.fork q6 5 (fun h => 2) fun h => Tropic.Op.sub q6 2 q48)) }) q21 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q53
                 have q61 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q17) (Tropic.fork q6 1 (fun h => q8) fun h => q3)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q48) fun h => q50)
                   (Tropic.fork q6 5 (fun h => 2) fun h => Tropic.Op.sub q6 2 q48)) }) 0 q17 11 rfl rfl
                 have q65 := fun (q54 : Tropic.Cmp q6 q7 q17 q8) => have q58 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 0 q17 11 rfl rfl) _ _ q52 q54 q57 (Tropic.Mag.twoMark q6 q21) :);
                   have q60 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 0 q17 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q59 _ q58) (@Tropic.checked q6 _ _ 11 rfl rfl) :); have q62 := (Tropic.Mag.plus _ _ _ _
                   (Tropic.Mag.marked _ _ _ _ _ q61 q60) _ (@Tropic.Mag.weak q6 _ q21 q7 q3 _ (@Tropic.spot_intro q6 _ 2 q3 11 rfl rfl) q17 _ q61 (Tropic.Step.cost_lb q6 q3) (@Tropic.Step.cmp_z q6 q21 q3 q8 q49)
                   (Tropic.Mag.twoMark q6 q21)) :); have q63 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q21 _ (Tropic.Mag.ofOne _ _ _ q52)) _ q62 :); have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _ q52 _ _
                   (@Tropic.spot_intro q6 _ 2 q3 11 rfl rfl) q49 q10 _ q63 (@Tropic.checked q6 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q64 :)
                 have q66 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q17) (Tropic.fork q6 1 (fun h => q8) fun h => q3)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q48) fun h => q50)
                   (Tropic.fork q6 5 (fun h => 2) fun h => Tropic.Op.sub q6 2 q48)) }) 2 q3 11 rfl rfl
                 have q67 := Tropic.Mag.weak _ _ _ q7 _ _ q61 _ _ q66 (Tropic.Step.cost_ub _ _ q65) q57 (Tropic.Mag.twoMark q6 q21)
                 have q69 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzPlus q6 _ _ (@Tropic.Lin.rscale q6 _ _ _ (@Tropic.spot_intro q6 _ 5 _ 11 rfl rfl) q8 _ q52 1 2 (@Tropic.Op.castRow q6 2)) _ (@Tropic.Lin.radd q6 _ _ _
                   (@Tropic.spot_intro q6 _ 6 _ 11 rfl rfl) q48 _ (@Tropic.spot_intro q6 _ 3 q48 11 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 5 _ 11 rfl rfl) (@Tropic.Op.subRow q6 _ q48)))
                 have q70 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q17) (Tropic.fork q6 1 (fun h => q8) fun h => q3)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q48) fun h => q50)
                   (Tropic.fork q6 5 (fun h => 2) fun h => Tropic.Op.sub q6 2 q48)) }) 3 q48 11 rfl rfl
                 have q71 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q17) (Tropic.fork q6 1 (fun h => q8) fun h => q3)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q48) fun h => q50)
                   (Tropic.fork q6 5 (fun h => 2) fun h => Tropic.Op.sub q6 2 q48)) }) 6 (Tropic.Op.sub q6 2 q48) 11 rfl rfl
                 have q72 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 2 q48)) (Tropic.Op.leSub q6 2 q48) (Scale.two_le q44)
                 have q75 := fun (q68 : ¬Tropic.Promo q6 true q8 q48) => have q73 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q70 q68) (Tropic.Pack.swap
                   (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q71 q72) :);
                   (Tropic.Lin.finish q6 ({ base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q17) (Tropic.fork q6 1 (fun h => q8) fun h => q3)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q48) fun h => q50)
                      (Tropic.fork q6 5 (fun h => 2) fun h => Tropic.Op.sub q6 2 q48)) }) true q8 true (Tropic.Pack.spot (Nat.pow 11 1)) q52 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                      (Nat.pow 11 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))) (Tropic.Lin.plus _ _ _ _ _ q69 _ q73) 1
                      (@Tropic.checked q6 _ _ 11 rfl rfl) (Tropic.Step.pos_one q6) :)
                 have q76 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q75)
                 have q81 := fun (q79 : Tropic.Good q6 false false q50) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q79)
                 have q90 := fun (q78 : Tropic.Cmp q6 q7 q50 q8) => have q82 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 4 q50 11 rfl rfl) _ _ q52 q78 q81 (Tropic.Mag.twoMark q6 q21) :);
                   have q83 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 4 q50 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q59 _ q82) (@Tropic.checked q6 _ _ 11 rfl rfl) :); have q84 := (Tropic.Mag.weak _ _ _ _ _ _ q66 _ _ q52
                   (@And.right _ _ (@Scale.v_of q3 q43)) (Tropic.Step.cmp_z _ _ _ _ q49) q83 :); have q85 := (Tropic.Mag.plus _ _ _ _ q59 _ (Tropic.Mag.plus _ _ _ _ q67 _ q84) :); have q86 := (Tropic.Mag.forceMark _ _ _ _ _ q61 _ q85
                   (@Tropic.checked q6 _ _ 11 rfl rfl) :); have q87 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q61 q86) _ (@Tropic.Mag.weak q6 _ q21 q7 q3 _ q66 q17 _ q61 (Tropic.Step.cost_lb q6 q3)
                   (Tropic.Step.cmp_z _ _ _ _ q49) (Tropic.Mag.twoMark q6 q21)) :); have q88 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q21 _ (Tropic.Mag.ofOne _ _ _ q52)) _ q87 :);
                   have q89 := (Tropic.Mag.forceOut _ _ _ _ _ _ q52 _ _ q66 q49 q10 _ q88 (@Tropic.checked q6 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q89 :)
                 have q91 := Tropic.Mag.weak _ _ _ q7 _ _ (@Tropic.spot_intro q6 _ 4 q50 11 rfl rfl) _ _ q70 (Tropic.Step.cost_ub _ _ q90) q81 (Tropic.Mag.twoMark q6 q21)
                 have q100 := fun (q47 : Tropic.Cmp q6 q21 q48 q8) => have q77 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 3 q48 11 rfl rfl) _ _ q52 q47 (Tropic.Step.cmp_link _ q7 _ _ q76 q10) (Tropic.Mag.rootMark q6 q21) :);
                   have q92 := (Tropic.Mag.plus _ _ _ _ q59 _ (Tropic.Mag.plus _ _ _ _ q77 _ q91) :); have q93 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 4 q50 11 rfl rfl) _ q92 (@Tropic.checked q6 _ _ 11 rfl rfl) :);
                   have q94 := (Tropic.Mag.weak _ _ _ _ _ _ q66 _ _ q52 (@And.right _ _ (@Scale.v_of q3 q43)) (Tropic.Step.cmp_z _ _ _ _ q49) q93 :); have q95 := (Tropic.Mag.plus _ _ _ _ q67 _ q94 :);
                   have q96 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 0 q17 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q59 _ q95) (@Tropic.checked q6 _ _ 11 rfl rfl) :); have q97 := (Tropic.Mag.plus _ _ _ _
                   (Tropic.Mag.marked _ _ _ _ _ q61 q96) _ (@Tropic.Mag.weak q6 _ q21 q7 q3 _ q66 q17 _ q61 (Tropic.Step.cost_lb q6 q3) (Tropic.Step.cmp_z _ _ _ _ q49) (Tropic.Mag.twoMark q6 q21)) :); have q98 := (Tropic.Mag.plus _ _ _ _
                   (@Tropic.Mag.ofUnit q6 _ q21 _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 1 q8 11 rfl rfl))) _ q97 :); have q99 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 1 q8 11 rfl rfl) _ _
                   (@Tropic.spot_intro q6 _ 2 q3 11 rfl rfl) q49 q10 _ q98 (@Tropic.checked q6 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q99 :)
                 have q101 := @Iff.mpr _ (¬Tropic.Cmp q6 q21 q48 q8) (Iff.refl (¬Grow q21 q48 1)) q100
                 have q102 := And.left (Tropic.Op.impApp _ _ (@gaps_mid q2.u q44) q101)
                 have q103 := @Iff.mp _ (¬Tropic.Cmp q6 q46 q48 q8) (@Iff.refl _) q102
                 have q113 := fun (q1 : ¬(q2.u < q45 ∧ Much q46 1 q3)) => have q106 := (fun (q104 : ¬Tropic.Cmp q6 q46 q3 q8) => q1 (@And.intro _ _ (@And.right _ _ (Tropic.Op.impApp _ _ (@gaps_mid q2.u q44) q101)) (@Iff.mpr _ _
                   (@Iff.refl _) q104)) :); have q107 := (Tropic.Mag.weak _ _ _ _ _ _ q66 _ _ q52 (Classical.byContradiction q106) (Tropic.Step.cmp_z _ _ _ _ q49) (Tropic.Mag.rootMark q6 q46) :); have q108 := (Tropic.Mag.plus _ _ _ _ q107 _
                   (@Tropic.Mag.weak q6 _ q46 q7 q17 _ q61 q3 _ q66 (Tropic.Step.cost_ub _ _ q65) q57 (@Tropic.Mag.twoMark q6 q46)) :); have q109 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q46 _ q53) _ q108 :);
                   have q110 := (Tropic.Mag.forceMark _ _ _ _ _ q61 _ q109 (@Tropic.checked q6 _ _ 11 rfl rfl) :); have q111 := (Tropic.Mag.weak _ _ _ _ _ _ q70 _ _ q52 (@And.left _ _ (@Scale.v_of q3 q43))
                   (Tropic.Step.cmp_link _ q7 _ _ q76 q10) q110 :); have q112 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 1 q8 11 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 3 _ 11 rfl rfl) q103 q10 _ q111
                   (@Tropic.checked q6 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q112 :)
                 exact Classical.byContradiction q113)

theorem gaps_bigger :
    z.basic < z.bigger ∧ (1 ≺ₐ[z.bigger.v] z.bar) := by
  unfold bigger; (set_option backward.isDefEq.respectTransparency false in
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
                  let q44 := Scale.mid (basic z) q43
                  let q45 := Scale.v q44
                  let q47 := Scale.v (basic z)
                  let q48 := Scale.v q43
                  let q49 := Tropic.Step.cost q6 q48
                  have q50 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                  have q51 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q17) (Tropic.fork q6 1 (fun h => q8) fun h => q3)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q48) fun h => q49)
                    (Tropic.fork q6 5 (fun h => 2) fun h => Tropic.Op.sub q6 2 q48)) }) 1 q8 11 rfl rfl
                  have q52 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q51)
                  have q56 := fun (q54 : Tropic.Good q6 false false q17) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q54)
                  have q58 := Tropic.Mag.ofUnit q6 ({ base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q17) (Tropic.fork q6 1 (fun h => q8) fun h => q3)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q48) fun h => q49)
                    (Tropic.fork q6 5 (fun h => 2) fun h => Tropic.Op.sub q6 2 q48)) }) q47 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q52
                  have q60 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q17) (Tropic.fork q6 1 (fun h => q8) fun h => q3)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q48) fun h => q49)
                    (Tropic.fork q6 5 (fun h => 2) fun h => Tropic.Op.sub q6 2 q48)) }) 0 q17 11 rfl rfl
                  have q64 := fun (q53 : Tropic.Cmp q6 q7 q17 q8) => have q57 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 0 q17 11 rfl rfl) _ _ q51 q53 q56 (Tropic.Mag.twoMark q6 q47) :);
                    have q59 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 0 q17 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q58 _ q57) (@Tropic.checked q6 _ _ 11 rfl rfl) :); have q61 := (Tropic.Mag.plus _ _ _ _
                    (Tropic.Mag.marked _ _ _ _ _ q60 q59) _ (@Tropic.Mag.weak q6 _ q47 q7 q3 _ (@Tropic.spot_intro q6 _ 2 q3 11 rfl rfl) q17 _ q60 (Tropic.Step.cost_lb q6 q3) (Tropic.Step.cmp_z _ _ _ _ q21) (Tropic.Mag.twoMark q6 q47)) :);
                    have q62 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q47 _ (Tropic.Mag.ofOne _ _ _ q51)) _ q61 :); have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ q51 _ _ (@Tropic.spot_intro q6 _ 2 q3 11 rfl rfl) (@Iff.mp _ _
                    (@Iff.refl _) (@And.right _ _ (@gaps_basic z))) q10 _ q62 (@Tropic.checked q6 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q63 :)
                  have q65 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q17) (Tropic.fork q6 1 (fun h => q8) fun h => q3)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q48) fun h => q49)
                    (Tropic.fork q6 5 (fun h => 2) fun h => Tropic.Op.sub q6 2 q48)) }) 2 q3 11 rfl rfl
                  have q66 := Tropic.Mag.weak _ _ _ q7 _ _ q60 _ _ q65 (Tropic.Step.cost_ub _ _ q64) q56 (Tropic.Mag.twoMark q6 q47)
                  have q68 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzPlus q6 _ _ (@Tropic.Lin.rscale q6 _ _ _ (@Tropic.spot_intro q6 _ 5 _ 11 rfl rfl) q8 _ q51 1 2 (@Tropic.Op.castRow q6 2)) _ (@Tropic.Lin.radd q6 _ _ _
                    (@Tropic.spot_intro q6 _ 6 _ 11 rfl rfl) q48 _ (@Tropic.spot_intro q6 _ 3 q48 11 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 5 _ 11 rfl rfl) (@Tropic.Op.subRow q6 _ q48)))
                  have q69 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q17) (Tropic.fork q6 1 (fun h => q8) fun h => q3)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q48) fun h => q49)
                    (Tropic.fork q6 5 (fun h => 2) fun h => Tropic.Op.sub q6 2 q48)) }) 3 q48 11 rfl rfl
                  have q70 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q17) (Tropic.fork q6 1 (fun h => q8) fun h => q3)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q48) fun h => q49)
                    (Tropic.fork q6 5 (fun h => 2) fun h => Tropic.Op.sub q6 2 q48)) }) 6 (Tropic.Op.sub q6 2 q48) 11 rfl rfl
                  have q71 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 2 q48)) (Tropic.Op.leSub q6 2 q48) (Scale.two_le q43)
                  have q74 := fun (q67 : ¬Tropic.Promo q6 true q8 q48) => have q72 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q69 q67) (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q70 q71) :);
                    (Tropic.Lin.finish q6 ({ base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q17) (Tropic.fork q6 1 (fun h => q8) fun h => q3)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q48) fun h => q49)
                       (Tropic.fork q6 5 (fun h => 2) fun h => Tropic.Op.sub q6 2 q48)) }) true q8 true (Tropic.Pack.spot (Nat.pow 11 1)) q51 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                       (Nat.pow 11 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap
                       (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))) (Tropic.Lin.plus _ _ _ _ _ q68 _ q72) 1
                       (@Tropic.checked q6 _ _ 11 rfl rfl) (Tropic.Step.pos_one q6) :)
                  have q75 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q74)
                  have q80 := fun (q78 : Tropic.Good q6 false false q49) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q78)
                  have q89 := fun (q77 : Tropic.Cmp q6 q7 q49 q8) => have q81 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 4 q49 11 rfl rfl) _ _ q51 q77 q80 (Tropic.Mag.twoMark q6 q47) :);
                    have q82 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 4 q49 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q58 _ q81) (@Tropic.checked q6 _ _ 11 rfl rfl) :); have q83 := (Tropic.Mag.weak _ _ _ _ _ _ q65 _ _ q51
                    (@And.right _ _ (@Scale.v_of q3 q42)) (Tropic.Step.cmp_z _ _ _ _ q21) q82 :); have q84 := (Tropic.Mag.plus _ _ _ _ q58 _ (Tropic.Mag.plus _ _ _ _ q66 _ q83) :); have q85 := (Tropic.Mag.forceMark _ _ _ _ _ q60 _ q84
                    (@Tropic.checked q6 _ _ 11 rfl rfl) :); have q86 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q60 q85) _ (@Tropic.Mag.weak q6 _ q47 q7 q3 _ q65 q17 _ q60 (Tropic.Step.cost_lb q6 q3)
                    (Tropic.Step.cmp_z _ _ _ _ q21) (Tropic.Mag.twoMark q6 q47)) :); have q87 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q47 _ (Tropic.Mag.ofOne _ _ _ q51)) _ q86 :);
                    have q88 := (Tropic.Mag.forceOut _ _ _ _ _ _ q51 _ _ q65 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@gaps_basic z))) q10 _ q87 (@Tropic.checked q6 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q88 :)
                  have q90 := Tropic.Mag.weak _ _ _ q7 _ _ (@Tropic.spot_intro q6 _ 4 q49 11 rfl rfl) _ _ q69 (Tropic.Step.cost_ub _ _ q89) q80 (Tropic.Mag.twoMark q6 q47)
                  have q99 := fun (q46 : Tropic.Cmp q6 q47 q48 q8) => have q76 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 3 q48 11 rfl rfl) _ _ q51 q46 (Tropic.Step.cmp_link _ q7 _ _ q75 q10) (Tropic.Mag.rootMark q6 q47) :);
                    have q91 := (Tropic.Mag.plus _ _ _ _ q58 _ (Tropic.Mag.plus _ _ _ _ q76 _ q90) :); have q92 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 4 q49 11 rfl rfl) _ q91 (@Tropic.checked q6 _ _ 11 rfl rfl) :);
                    have q93 := (Tropic.Mag.weak _ _ _ _ _ _ q65 _ _ q51 (@And.right _ _ (@Scale.v_of q3 q42)) (Tropic.Step.cmp_z _ _ _ _ q21) q92 :); have q94 := (Tropic.Mag.plus _ _ _ _ q66 _ q93 :);
                    have q95 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 0 q17 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q58 _ q94) (@Tropic.checked q6 _ _ 11 rfl rfl) :); have q96 := (Tropic.Mag.plus _ _ _ _
                    (Tropic.Mag.marked _ _ _ _ _ q60 q95) _ (@Tropic.Mag.weak q6 _ q47 q7 q3 _ q65 q17 _ q60 (Tropic.Step.cost_lb q6 q3) (Tropic.Step.cmp_z _ _ _ _ q21) (Tropic.Mag.twoMark q6 q47)) :); have q97 := (Tropic.Mag.plus _ _ _ _
                    (@Tropic.Mag.ofUnit q6 _ q47 _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 1 q8 11 rfl rfl))) _ q96 :); have q98 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 1 q8 11 rfl rfl) _ _
                    (@Tropic.spot_intro q6 _ 2 q3 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@gaps_basic z))) q10 _ q97 (@Tropic.checked q6 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q98 :)
                  have q100 := @Iff.mpr _ (¬Tropic.Cmp q6 q47 q48 q8) (Iff.refl (¬Grow q47 q48 1)) q99
                  have q101 := Tropic.Op.impApp _ _ (@gaps_mid (basic z) q43) q100
                  have q102 := @Iff.mp _ (¬Tropic.Cmp q6 q45 q48 q8) (@Iff.refl _) (And.left q101)
                  have q112 := fun (q1 : ¬(basic z < q44 ∧ Much q45 1 q3)) => have q105 := (fun (q103 : ¬Tropic.Cmp q6 q45 q3 q8) => q1 (@And.intro _ _ (@And.right _ _ q101) (@Iff.mpr _ _ (@Iff.refl _) q103)) :);
                    have q106 := (Tropic.Mag.weak _ _ _ _ _ _ q65 _ _ q51 (Classical.byContradiction q105) (Tropic.Step.cmp_z _ _ _ _ q21) (Tropic.Mag.rootMark q6 q45) :); have q107 := (Tropic.Mag.plus _ _ _ _ q106 _
                    (@Tropic.Mag.weak q6 _ q45 q7 q17 _ q60 q3 _ q65 (Tropic.Step.cost_ub _ _ q64) q56 (@Tropic.Mag.twoMark q6 q45)) :); have q108 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q45 _ q52) _ q107 :);
                    have q109 := (Tropic.Mag.forceMark _ _ _ _ _ q60 _ q108 (@Tropic.checked q6 _ _ 11 rfl rfl) :); have q110 := (Tropic.Mag.weak _ _ _ _ _ _ q69 _ _ q51 (@And.left _ _ (@Scale.v_of q3 q42))
                    (Tropic.Step.cmp_link _ q7 _ _ q75 q10) q109 :); have q111 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 1 q8 11 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 3 _ 11 rfl rfl) q102 q10 _ q110
                    (@Tropic.checked q6 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q111 :)
                  exact Classical.byContradiction q112)

theorem basic_le : z.basic ≤ z.d := by
  unfold d
  cases z.roomy
  · exact le_rfl
  · exact z.gaps_bigger.1.le

/-- Width sufficient for 'big' evaluations (mounts). -/
def floorWide := (z.u.mid z.basic).v

/-- Allow slots up to here. -/
def slotCap := (z.u.mid (z.u.mid z.basic)).v

theorem gaps_d :
    z.u < z.d ∧ (1 ≺ₐ[z.d.v] z.bar) := by
  unfold d
  cases z.roomy <;> simp only [Bool.cond_true,Bool.cond_false] <;> (first
                                                                    | (set_option backward.isDefEq.respectTransparency false in
                                                                       have q2 := fun (q1 : ¬(z.u < basic z ∧ Much (Scale.v (basic z)) 1 z.bar)) => q1 (gaps_basic z)
                                                                       exact Classical.byContradiction q2)
                                                                    | (set_option backward.isDefEq.respectTransparency false in
                                                                       have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                       let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                       let q4 := Tropic.Step.one q3
                                                                       have q5 := @Iff.mp _ (¬Tropic.Cmp q3 (Tropic.Step.two q3) (Scale.v z.G) q4) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                                                       have q6 := Tropic.Step.cmp_link q3 (Scale.v z.sharp) (Scale.v z.G) q4 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q5)
                                                                       have q7 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v z.u) (Scale.v (basic z)) q4) (@Iff.refl _) (@And.left _ _ (@gaps_basic z))
                                                                       have q8 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => Scale.v (basic z)) (Tropic.fork q3 2 (fun h =>
                                                                         Tropic.Step.cost q3 (Scale.v (basic z))) fun h => Scale.v (bigger z)) }) 1 (Scale.v (basic z)) 7 rfl rfl
                                                                       have q9 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => Scale.v (basic z)) (Tropic.fork q3 2 (fun h =>
                                                                         Tropic.Step.cost q3 (Scale.v (basic z))) fun h => Scale.v (bigger z)) }) 2 (Tropic.Step.cost q3 (Scale.v (basic z))) 7 rfl rfl
                                                                       have q10 := Tropic.Mag.twoMark q3 (Tropic.Mag.join q3 (Scale.v z.u) (Scale.v (basic z)))
                                                                       have q11 := Tropic.Mag.weak _ _ _ (Tropic.Step.two q3) _ _ q8 _ _ q9 (Tropic.Step.cost_lb q3 (Scale.v (basic z))) (Tropic.Step.cmp_z _ _ _ _ q7) q10
                                                                       have q12 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q3 _ _ _ _ (@Tropic.spot_intro q3 _ 2 _ 7 rfl rfl) (@Tropic.Mag.rightMark q3 _ _ _
                                                                         (@Tropic.Mag.rootMark q3 _))) _ q11
                                                                       have q13 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 _ _ _ (@Tropic.Mag.ofOne q3 _ _ (@Tropic.spot_intro q3 _ 0 q4 7 rfl rfl))) _ q12
                                                                       have q14 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => Scale.v (basic z)) (Tropic.fork q3 2 (fun h =>
                                                                         Tropic.Step.cost q3 (Scale.v (basic z))) fun h => Scale.v (bigger z)) }) 0 q4 7 rfl rfl
                                                                       have q15 := Tropic.checked q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => Scale.v (basic z)) (Tropic.fork q3 2 (fun h =>
                                                                         Tropic.Step.cost q3 (Scale.v (basic z))) fun h => Scale.v (bigger z)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap
                                                                         (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))
                                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))))) 7 rfl rfl
                                                                       have q16 := Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ q8 q7 q6 _ q13 q15
                                                                       have q20 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v (basic z)) (Scale.v (bigger z)) q4) (@Iff.refl _) (@And.left _ _ (@gaps_bigger z))
                                                                       have q21 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => Scale.v (basic z)) (Tropic.fork q3 2 (fun h =>
                                                                         Tropic.Step.cost q3 (Scale.v (basic z))) fun h => Scale.v (bigger z)) }) 3 (Scale.v (bigger z)) 7 rfl rfl
                                                                       have q22 := Tropic.Mag.rootMark q3 (Tropic.Mag.join q3 (Scale.v z.u) (Scale.v (basic z)))
                                                                       have q26 := fun (q1 : ¬(z.u < bigger z ∧ Much (Scale.v (bigger z)) 1 z.bar)) => have q19 := (fun (q17 : ¬Tropic.Cmp q3 (Scale.v z.u) (Scale.v (bigger z)) q4) => q1
                                                                         (@And.intro _ _ (@Iff.mpr _ _ (@Iff.refl _) q17) (@And.right _ _ (@gaps_bigger z))) :); have q23 := (Tropic.Mag.weak _ _ _ _ _ _ q21 _ _ q14
                                                                         (Classical.byContradiction q19) (Tropic.Step.cmp_z _ _ _ _ q20) (Tropic.Mag.leftMark _ _ _ _ q22) :); have q24 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _
                                                                         (@Tropic.spot_intro q3 _ 3 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@gaps_bigger z))) q6 _ q23 (@Tropic.checked q3 _ _ 7 rfl rfl) :);
                                                                         (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q16 q24) :)
                                                                       exact Classical.byContradiction q26))

theorem gaps_floorWide :
    1 < z.floorWide ∧ (1 ≺ₐ[z.u.v] z.floorWide) ∧ (1 ≺ₐ[z.floorWide] z.d.v) := by
  unfold floorWide; (set_option backward.isDefEq.respectTransparency false in
                     let q2 := Scale.v (Scale.mid z.u (basic z))
                     have q3 := And.left (@Tropic.Op.impApp _ _ (@gaps_mid _ _) (@And.left _ _ (@gaps_basic z)))
                     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                     let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                     let q6 := Tropic.Step.one q5
                     have q7 := @Iff.mp _ (¬Tropic.Cmp q5 q2 (Scale.v (basic z)) q6) (@Iff.refl _) q3
                     let q8 := Tropic.Step.two q5
                     have q9 := @Iff.mp _ (¬Tropic.Cmp q5 q8 (Scale.v z.G) q6) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                     have q10 := Tropic.Step.cmp_link q5 (Scale.v z.sharp) (Scale.v z.G) q6 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q9)
                     have q11 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v z.u) (Scale.v (basic z)) q6) (@Iff.refl _) (@And.left _ _ (@gaps_basic z))
                     have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                     let q13 := Tropic.Op.sub q5 2 q2
                     let q14 : (Tropic.Basis q5) := { base := 13, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.cost q5 (Scale.v (d z))) fun h => q6) (Tropic.fork q5 2 (fun h => Scale.v (d z)) fun h =>
                                                        Scale.v (basic z))) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Op.sub q5 q2 q6) fun h => q2) (Tropic.fork q5 6 (fun h => 2) fun h => q13)) }
                     have q15 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q14 1 q6 13 rfl rfl)
                     have q16 := Tropic.Mag.ofUnit _ _ q2 _ (Tropic.Mag.negUnit _ _ _ q15)
                     have q17 := Tropic.spot_intro q5 q14 2 (Scale.v (d z)) 13 rfl rfl
                     have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q14 _ _ (@Tropic.spot_intro q5 q14 4 _ 13 rfl rfl) q6 _ (Tropic.spot_intro q5 q14 1 q6 13 rfl rfl) q2 _ (@Tropic.spot_intro q5 q14 5 q2 13 rfl rfl)
                       (@Tropic.Op.subRow q5 q2 q6)) _ (@Tropic.Lin.rzPlus q5 q14 _ (@Tropic.Lin.rscale q5 q14 _ _ (@Tropic.spot_intro q5 q14 6 _ 13 rfl rfl) q6 _ (Tropic.spot_intro q5 q14 1 q6 13 rfl rfl) 1 2 (@Tropic.Op.castRow q5 2)) _
                       (@Tropic.Lin.radd q5 q14 q13 _ (Tropic.spot_intro q5 q14 7 q13 13 rfl rfl) q2 _ (@Tropic.spot_intro q5 q14 5 q2 13 rfl rfl) _ _ (@Tropic.spot_intro q5 q14 6 _ 13 rfl rfl) (@Tropic.Op.subRow q5 _ q2)))
                     have q24 := fun (q22 : ¬Tropic.Good q5 true false q6) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q22)
                     have q25 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q5 q14 1 q6 13 rfl rfl) (Classical.byContradiction q24)
                     have q30 := Tropic.Lin.ofZero _ _ false q2 _ (@Tropic.Lin.rzPlus q5 q14 _ (@Tropic.Lin.rscale q5 q14 _ _ (@Tropic.spot_intro q5 q14 6 _ 13 rfl rfl) q6 _ (Tropic.spot_intro q5 q14 1 q6 13 rfl rfl) 1 2
                       (@Tropic.Op.castRow q5 2)) _ (@Tropic.Lin.radd q5 q14 q13 _ (Tropic.spot_intro q5 q14 7 q13 13 rfl rfl) q2 _ (Tropic.spot_intro q5 q14 5 q2 13 rfl rfl) _ _ (@Tropic.spot_intro q5 q14 6 _ 13 rfl rfl)
                       (@Tropic.Op.subRow q5 _ q2)))
                     have q32 := And.right (@Tropic.Op.impApp _ _ (@gaps_mid _ _) (@And.left _ _ (@gaps_basic z)))
                     have q33 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v z.u) q2 q6) (@Iff.refl _) q32
                     have q36 := fun (q31 : Tropic.Cmp q5 q8 q2 q6) => have q34 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 5 q2 13 rfl rfl) _ _ (Tropic.spot_intro q5 q14 1 q6 13 rfl rfl) q31 (Tropic.Step.cmp_z _ _ _ _ q33)
                       (Tropic.Mag.twoMark q5 (Scale.v z.u)) :); have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 1 q6 13 rfl rfl) _ _ (Tropic.spot_intro q5 q14 5 q2 13 rfl rfl) q33 q10 _ q34
                       (@Tropic.checked q5 q14 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q35 :)
                     have q37 := Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q14 1 q6 13 rfl rfl) q36
                     have q38 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 1)) q37 2
                     have q42 := fun (q29 : ¬Tropic.Cmp q5 q8 q2 q13) => have q39 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q14 7 q13 13 rfl rfl) q29 :); have q40 := (Tropic.Lin.plus _ _ _ _ _ q38 (Tropic.Pack.swap
                       (Tropic.Pack.spot (Nat.pow 13 7))) q39 :); (Tropic.Lin.finish q5 q14 false q2 false (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.spot_intro q5 q14 5 q2 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                     (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))) (Tropic.Pack.plus (Tropic.Pack.times
                                                                     (Tropic.Pack.spot (Nat.pow 13 1)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))))) (Tropic.Lin.plus _ _ _ _ _ q30 _ q40) 0 (@Tropic.checked q5 q14 _ 13 rfl rfl)
                                                                     (Tropic.Step.cmp_z _ _ _ _ q33) :)
                     have q45 := fun (q28 : Tropic.Good q5 true false q13) => have q43 := (Tropic.Step.sign_zero _ _ q28 (@Iff.mp _ _ (@Tropic.Op.leSub q5 _ q2) (@Scale.two_le _)) :);
                       (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q42) (Tropic.Step.cmp_z _ _ _ _ q33) q43 :)
                     have q47 := fun (q20 : ¬Tropic.Promo q5 true q13 (Tropic.Op.sub q5 q2 q6)) => have q26 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 1)) q25 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))
                       (@Tropic.Lin.ofNotPromo q5 q14 q13 _ _ _ (@Tropic.spot_intro q5 q14 4 _ 13 rfl rfl) q20) :); have q27 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q21) _ q26 :);
                       (Tropic.Lin.finish q5 q14 true q13 false (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.spot_intro q5 q14 7 q13 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                          (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 6)) 1) (Tropic.Pack.swap
                          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                          (Nat.pow 13 6)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) q27 0 (@Tropic.checked q5 q14 _ 13 rfl rfl) q45 :)
                     have q49 := fun (q19 : Tropic.Op.le q5 q2 q6) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q47) (@Iff.mp _ _ (@Tropic.Op.leSub q5 q2 q6) q19)
                     have q50 := @Iff.mpr (1 < q2) _ (Tropic.Op.ltNot q5 q6 q2) q49
                     have q53 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v z.u) (Scale.v (d z)) q6) (@Iff.refl _) (@And.left _ _ (@gaps_d z))
                     have q55 := Tropic.spot_intro q5 q14 0 (Tropic.Step.cost q5 (Scale.v (d z))) 13 rfl rfl
                     have q57 := Tropic.spot_intro q5 q14 3 (Scale.v (basic z)) 13 rfl rfl
                     have q58 := Tropic.Step.cmp_link _ q8 _ _ (Tropic.Step.cost_lb q5 (Scale.v (d z))) (Tropic.Step.cmp_z _ _ _ _ q53)
                     have q63 := fun (q56 : Tropic.Cmp q5 q8 (Tropic.Step.cost q5 (Scale.v (d z))) q6) => have q59 := (Tropic.Mag.weak _ _ _ _ _ _ q55 _ _ (Tropic.spot_intro q5 q14 1 q6 13 rfl rfl) q56 q58 (Tropic.Mag.twoMark q5 q2) :);
                       have q60 := (Tropic.Mag.forceMark _ _ _ _ _ q55 _ (Tropic.Mag.plus _ _ _ _ q16 _ q59) (@Tropic.checked q5 q14 _ 13 rfl rfl) :); have q61 := (Tropic.Mag.weak _ _ _ _ _ _ q57 _ _
                       (Tropic.spot_intro q5 q14 1 q6 13 rfl rfl) (basic_le z) (Tropic.Step.cmp_z _ _ _ _ q11) q60 :); have q62 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 1 q6 13 rfl rfl) _ _ q57 q7 q10 _ q61
                       (@Tropic.checked q5 q14 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q62 :)
                     have q64 := Tropic.Mag.weak _ _ _ q8 _ _ q55 _ _ q17 (Tropic.Step.cost_ub _ _ q63) q58 (Tropic.Mag.twoMark q5 q2)
                     have q69 := fun (q1 : ¬(1 < q2 ∧ Much (Scale.v z.u) 1 q2 ∧ Much q2 1 (Scale.v (d z)))) => have q52 := (fun (q18 : ¬Tropic.Cmp q5 q2 (Scale.v (d z)) q6) => have q51 := (@And.intro _ (Much q2 1 (Scale.v (d z))) q32
                       (@Iff.mpr _ _ (@Iff.refl _) q18) :); (q1 (And.intro q50 q51) :) :); have q54 := (Tropic.Mag.weak _ _ _ _ _ _ q17 _ _ (Tropic.spot_intro q5 q14 1 q6 13 rfl rfl) (Classical.byContradiction q52)
                       (Tropic.Step.cmp_z _ _ _ _ q53) (Tropic.Mag.rootMark q5 q2) :); have q65 := (Tropic.Mag.plus _ _ _ _ q16 _ (Tropic.Mag.plus _ _ _ _ q54 _ q64) :); have q66 := (Tropic.Mag.forceMark _ _ _ _ _
                       (@Tropic.spot_intro q5 _ 0 _ 13 rfl rfl) _ q65 (@Tropic.checked q5 q14 _ 13 rfl rfl) :); have q67 := (Tropic.Mag.weak _ _ _ _ _ _ q57 _ _ (Tropic.spot_intro q5 q14 1 q6 13 rfl rfl) (basic_le z)
                       (Tropic.Step.cmp_z _ _ _ _ q11) q66 :); have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl) _ _ (@Tropic.spot_intro _ _ 3 _ 13 rfl rfl) q7 q10 _ q67
                       (@Tropic.checked q5 q14 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q68 :)
                     exact Classical.byContradiction q69)

theorem gaps_slotCap :
    1 < z.slotCap ∧ (1 ≺ₐ[z.u.v] z.slotCap) ∧ (1 ≺ₐ[z.slotCap] z.floorWide) := by
  unfold slotCap floorWide; (set_option backward.isDefEq.respectTransparency false in
                             let q2 := z.u
                             let q3 := Scale.mid q2 (basic z)
                             let q4 := Scale.v (Scale.mid q2 q3)
                             have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                             let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                             let q7 := Tropic.Step.one q6
                             have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                             have q9 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Op.sub q6 q4 q7) fun h => q7) (Tropic.fork q6 2 (fun h => q4) (Tropic.fork q6 3 (fun h => 2) fun h =>
                               Tropic.Op.sub q6 2 q4)) }) 0 (Tropic.Op.sub q6 q4 q7) 13 rfl rfl
                             have q10 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Op.sub q6 q4 q7) fun h => q7) (Tropic.fork q6 2 (fun h => q4) (Tropic.fork q6 3 (fun h => 2) fun h =>
                               Tropic.Op.sub q6 2 q4)) }) 1 q7 13 rfl rfl
                             have q11 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Op.sub q6 q4 q7) fun h => q7) (Tropic.fork q6 2 (fun h => q4) (Tropic.fork q6 3 (fun h => 2) fun h =>
                               Tropic.Op.sub q6 2 q4)) }) 2 q4 13 rfl rfl
                             have q12 := Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 (Tropic.Op.subRow q6 q4 q7)
                             have q13 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale q6 _ _ _ (@Tropic.spot_intro q6 _ 3 _ 13 rfl rfl) q7 _ q10 1 2 (@Tropic.Op.castRow q6 2)) _ (@Tropic.Lin.radd q6 _ _ _
                               (@Tropic.spot_intro q6 _ 4 _ 13 rfl rfl) q4 _ q11 _ _ (@Tropic.spot_intro q6 _ 3 _ 13 rfl rfl) (@Tropic.Op.subRow q6 _ q4))
                             have q14 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q12 _ q13)
                             have q16 := And.right (@Tropic.Op.impApp _ _ (@gaps_mid q2 _) (@And.left _ _ (@gaps_basic z)))
                             have q17 := And.right (Tropic.Op.impApp _ _ (@gaps_mid q2 q3) q16)
                             have q18 := And.intro q17 (@And.left _ _ (Tropic.Op.impApp _ _ (@gaps_mid q2 q3) q16))
                             have q22 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Op.sub q6 q4 q7) fun h => q7) (Tropic.fork q6 2 (fun h => q4) (Tropic.fork q6 3 (fun h => 2) fun h =>
                               Tropic.Op.sub q6 2 q4)) }) 4 (Tropic.Op.sub q6 2 q4) 13 rfl rfl
                             have q23 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 2 q4)) (Tropic.Op.leSub q6 2 q4) (@Scale.two_le _)
                             have q26 := fun (q1 : ¬(1 < q4 ∧ Much (Scale.v q2) 1 q4 ∧ Much q4 1 (Scale.v q3))) => have q20 := (fun (q15 : ¬Tropic.Op.le q6 q4 q7) => have q19 := (@Iff.mpr (1 < q4) _ (Tropic.Op.ltNot q6 q7 q4) q15 :); (q1
                               (And.intro q19 q18) :) :); have q21 := (@Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q4 q7)) (Tropic.Op.leSub q6 q4 q7) (Classical.byContradiction q20) :); have q24 := (Tropic.Lin.plus _ _ _ _
                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q9 q21) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q22 q23) :);
                               (Tropic.Lin.finish q6 ({ base := 13, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Op.sub q6 q4 q7) fun h => q7) (Tropic.fork q6 2 (fun h => q4) (Tropic.fork q6 3 (fun h => 2) fun h =>
                                  Tropic.Op.sub q6 2 q4)) }) true q7 true (Tropic.Pack.spot (Nat.pow 13 1)) (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                  (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 3)) 1)
                                  (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap
                                  (Tropic.Pack.spot (Nat.pow 13 3)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Lin.plus _ _ _ _ _ q14 _ q24) 0
                                  (@Tropic.checked q6 _ _ 13 rfl rfl) (Tropic.Step.pos_one q6) :)
                             exact Classical.byContradiction q26)

/-- Slot used by the plates. Always holds for user slots (`s.Mod z.u`). -/
def Live (s : Slot) :=
  s.b ≤ z.slotCap ∧ s.a⁻¹ ≤ z.slotCap ∧ s.t ≤ z.slotCap

theorem b_le (s : Slot) : s.I.b ≤ 2 * s.a := s.b_le

theorem live {s : Slot} (hs : s.Mod z.u) : z.Live s := by (set_option backward.isDefEq.respectTransparency false in
                                                           have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                           let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                           let q4 := Scale.v z.u
                                                           let q5 := slotCap z
                                                           let q6 := Tropic.Step.one q3
                                                           have q7 := @Iff.mp _ (¬Tropic.Cmp q3 q4 q5 q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap z)))
                                                           let q8 := Tropic.Step.two q3
                                                           have q9 := @Iff.mp _ (¬Tropic.Cmp q3 q8 (Scale.v z.G) q6) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                                           have q10 := Tropic.Step.cmp_link q3 (Scale.v z.sharp) (Scale.v z.G) q6 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q9)
                                                           let q12 := HB.a (Slot.I s)
                                                           let q13 := Tropic.Step.zero q3
                                                           let q14 := (Slot.a s)⁻¹
                                                           have q18 := fun (q11 : Tropic.Good q3 false false q12) => have q15 := (Iff.mpr (Tropic.Step.inv_good q3 q12 q14 rfl false false) q11 :); have q16 := (Iff.mp
                                                             (Tropic.Step.inv_good q3 q12 q14 rfl true true) (Tropic.Step.of_zero q3 q14 true q15) :);
                                                             (@Iff.mp (0 < q12) (¬Tropic.Good q3 true true q12) (Tropic.Op.ltNot q3 q13 q12) (HB.a_pos (Slot.I s)) q16 :)
                                                           let q19 := Tropic.Op.sub q3 q5 q6
                                                           let q20 := Tropic.Op.sub q3 (HB.b (Slot.I s)) q5
                                                           have q21 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                           let q22 := Tropic.Op.sub q3 (HB.b (Slot.I s)) (2 * Slot.a s)
                                                           let q23 := Tropic.Op.sub q3 q14 q5
                                                           let q24 : (Tropic.Basis q3) := { base := 19, env := Tropic.fork q3 5 (Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q6) (Tropic.fork q3 1 (fun h => q5) fun h => q12))
                                                                                              (Tropic.fork q3 3 (fun h => q19) (Tropic.fork q3 4 (fun h => q20) fun h => HB.b (Slot.I s)))) (Tropic.fork q3 8 (Tropic.fork q3 6 (fun h =>
                                                             2 * Slot.a s) (Tropic.fork q3 7 (fun h => q22) fun h => q14)) (Tropic.fork q3 10 (Tropic.fork q3 9 (fun h => q23) fun h => Tropic.Op.sub q3 (Slot.t s) q5) (Tropic.fork q3 11
                                                             (fun h => Slot.t s) fun h => Tropic.Op.sub q3 (HB.b (Slot.I s)) q12))) }
                                                           have q25 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q24 2 q12 19 rfl rfl) _ _ (Tropic.spot_intro q3 q24 0 q6 19 rfl rfl) (And.left hs) q18 (Tropic.Mag.rootMark q3 q4)
                                                           have q29 := fun (q27 : Tropic.Cmp q3 q8 q5 q6) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q3 q24 q4 q4 q6 _ (Tropic.spot_intro q3 q24 0 q6 19 rfl rfl) q5 _
                                                             (Tropic.spot_intro q3 q24 1 q5 19 rfl rfl) q7 q10 _ (@Tropic.Mag.weak q3 q24 q4 q8 q5 _ (Tropic.spot_intro q3 q24 1 q5 19 rfl rfl) q6 _
                                                             (Tropic.spot_intro q3 q24 0 q6 19 rfl rfl) q27 (@Tropic.Step.cmp_z q3 q4 q5 q6 q7) (@Tropic.Mag.twoMark q3 q4)) (@Tropic.checked q3 q24 _ 19 rfl rfl))
                                                           have q30 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q3 q24 0 q6 19 rfl rfl) q29
                                                           have q35 := fun (q26 : ¬Tropic.Cmp q3 q8 q5 q19) => have q31 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q3 q24 3 q19 19 rfl rfl) q26 :);
                                                             have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) q30 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) q31 :);
                                                             have q33 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q3 q24 _ q5 _ (@Tropic.Lin.radd q3 q24 q19 _ (Tropic.spot_intro q3 q24 3 q19 19 rfl rfl) q6 _
                                                             (Tropic.spot_intro q3 q24 0 q6 19 rfl rfl) q5 _ (Tropic.spot_intro q3 q24 1 q5 19 rfl rfl) (@Tropic.Op.subRow q3 q5 q6))) _ q32 :);
                                                             (Tropic.Lin.finish q3 q24 false q5 true (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q3 q24 1 q5 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))) q33 0 (@Tropic.checked q3 q24 _ 19 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q7) :)
                                                           have q36 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q24 1 q5 19 rfl rfl) _ _ (Tropic.spot_intro q3 q24 3 q19 19 rfl rfl) (Classical.byContradiction q35)
                                                             (Tropic.Step.cmp_z _ _ _ _ q7) (Tropic.Mag.twoMark q3 q4)
                                                           have q38 := Tropic.spot_intro q3 q24 6 (2 * Slot.a s) 19 rfl rfl
                                                           have q39 := Tropic.Op.scaleMul q3 2 q12 (2 * Slot.a s) 1 2 rfl (Tropic.Op.castRow q3 2)
                                                           have q40 := Tropic.Lin.rscale _ _ _ _ q38 _ _ (Tropic.spot_intro q3 q24 2 q12 19 rfl rfl) _ _ q39
                                                           have q41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q24 _ (@Tropic.Lin.radd q3 q24 q20 _ (@Tropic.spot_intro q3 q24 4 q20 19 rfl rfl) q5 _
                                                             (Tropic.spot_intro q3 q24 1 q5 19 rfl rfl) _ _ (@Tropic.spot_intro q3 q24 5 _ 19 rfl rfl) (@Tropic.Op.subRow q3 _ q5))) _ (Tropic.Lin.rzNeg _ _ _ q40)
                                                           have q42 := Tropic.spot_intro q3 q24 5 (HB.b (Slot.I s)) 19 rfl rfl
                                                           have q43 := Tropic.Op.subRow q3 (HB.b (Slot.I s)) (2 * Slot.a s)
                                                           have q44 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q24 7 q22 19 rfl rfl) _ _ q38 _ _ q42 q43
                                                           have q45 := Tropic.Lin.rzPlus _ _ _ q44 _ (@Tropic.Lin.rzNeg q3 q24 _ (@Tropic.Lin.radd q3 q24 q19 _ (Tropic.spot_intro q3 q24 3 q19 19 rfl rfl) q6 _
                                                             (Tropic.spot_intro q3 q24 0 q6 19 rfl rfl) q5 _ (Tropic.spot_intro q3 q24 1 q5 19 rfl rfl) (@Tropic.Op.subRow q3 q5 q6)))
                                                           have q46 := Tropic.Lin.ofZero _ _ true q19 _ (Tropic.Lin.rzPlus _ _ _ q41 _ q45)
                                                           have q49 := fun (q47 : ¬Tropic.Good q3 true false q6) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q47)
                                                           have q50 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (Tropic.spot_intro q3 q24 0 q6 19 rfl rfl) (Classical.byContradiction q49)
                                                           have q51 := Tropic.Lin.plus _ _ _ _ _ q46 (Tropic.Pack.spot (Nat.pow 19 0)) q50
                                                           have q56 := fun (q53 : Tropic.Good q3 false false q19) => have q54 := (@Iff.mpr _ (Tropic.Good q3 true true q19) (Tropic.Op.leSub q3 q5 q6) (Tropic.Step.of_zero _ _ true q53) :);
                                                             (@Iff.mp (1 < q5) _ (Tropic.Op.ltNot q3 q6 q5) (And.left (gaps_slotCap z)) q54 :)
                                                           have q59 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q24 4 q20 19 rfl rfl) _ _ (Tropic.spot_intro q3 q24 1 q5 19 rfl rfl) _ _ q42 (Tropic.Op.subRow q3 (HB.b (Slot.I s)) q5)
                                                           have q60 := Tropic.Lin.rzPlus _ _ _ q59 _ (@Tropic.Lin.rzNeg q3 q24 _ (@Tropic.Lin.radd q3 q24 q23 _ (@Tropic.spot_intro q3 q24 9 q23 19 rfl rfl) q5 _
                                                             (Tropic.spot_intro q3 q24 1 q5 19 rfl rfl) q14 _ (@Tropic.spot_intro q3 q24 8 q14 19 rfl rfl) (@Tropic.Op.subRow q3 q14 q5)))
                                                           have q61 := Tropic.Lin.rzPlus _ _ _ q60 _ (@Tropic.Lin.rzPlus q3 q24 _ q40 _ (@Tropic.Lin.rzNeg q3 q24 _ q44))
                                                           have q64 := fun (q62 : ¬Tropic.Good q3 true false q14) => @Iff.mp (0 < q12) (¬Tropic.Good q3 true true q12) (Tropic.Op.ltNot q3 q13 q12) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                                             (Tropic.Step.inv_good q3 q12 q14 rfl true true) (@Tropic.Step.sign_cover q3 q14 q62))
                                                           have q65 := Iff.mp (Tropic.Step.inv_good q3 q12 q14 rfl true false) (Classical.byContradiction q64)
                                                           have q66 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q3 q24 2 q12 19 rfl rfl) q65
                                                           have q67 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 2)) q66 2
                                                           have q68 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q20 _ q61) _ q67
                                                           have q72 := fun (q70 : Tropic.Good q3 false false q14) => @Iff.mp (0 < q12) (¬Tropic.Good q3 true true q12) (Tropic.Op.ltNot q3 q13 q12) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                                             (Tropic.Step.inv_good q3 q12 q14 rfl true true) (@Tropic.Step.of_zero q3 q14 _ q70))
                                                           have q73 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q24 8 q14 19 rfl rfl) _ _ (Tropic.spot_intro q3 q24 0 q6 19 rfl rfl) (@And.left _ _ (@And.right _ _ hs)) q72
                                                             (Tropic.Mag.rootMark q3 q4)
                                                           have q79 := Tropic.spot_intro q3 q24 11 (Slot.t s) 19 rfl rfl
                                                           have q82 := fun (q80 : Tropic.Good q3 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q3 true true (Slot.t s)) (Tropic.Op.ltNot q3 q13 (Slot.t s)) (Slot.t_pos s)
                                                             (Tropic.Step.of_zero q3 (Slot.t s) true q80)
                                                           have q83 := Tropic.Mag.weak _ _ _ _ _ _ q79 _ _ (Tropic.spot_intro q3 q24 0 q6 19 rfl rfl) (@And.right _ _ (@And.right _ _ hs)) q82 (Tropic.Mag.rootMark q3 q4)
                                                           have q87 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q24 9 q23 19 rfl rfl) _ _ (Tropic.spot_intro q3 q24 1 q5 19 rfl rfl) _ _ (Tropic.spot_intro q3 q24 8 q14 19 rfl rfl)
                                                             (Tropic.Op.subRow q3 q14 q5)
                                                           have q88 := Tropic.Lin.rzPlus _ _ _ q87 _ (@Tropic.Lin.rzNeg q3 q24 _ (@Tropic.Lin.radd q3 q24 _ _ (@Tropic.spot_intro q3 q24 10 _ 19 rfl rfl) q5 _
                                                             (Tropic.spot_intro q3 q24 1 q5 19 rfl rfl) _ _ q79 (@Tropic.Op.subRow q3 _ q5)))
                                                           have q89 := Tropic.Lin.ofGood _ _ _ q23 _ _ _ (Tropic.spot_intro q3 q24 8 q14 19 rfl rfl) (Classical.byContradiction q64)
                                                           have q90 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q23 _ q88) (Tropic.Pack.spot (Nat.pow 19 8)) q89
                                                           have q113 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q24 _ (@Tropic.Lin.radd q3 q24 _ _ (@Tropic.spot_intro q3 q24 12 _ 19 rfl rfl) q12 _
                                                             (Tropic.spot_intro q3 q24 2 q12 19 rfl rfl) _ _ q42 (@Tropic.Op.subRow q3 _ q12))) _ (@Tropic.Lin.rzPlus q3 q24 _ (Tropic.Lin.rzNeg _ _ _ q40) _ q44)
                                                           have q117 := fun (q115 : ¬Tropic.Good q3 true false (Tropic.Op.sub q3 (HB.b (Slot.I s)) q12)) => Iff.mp (Tropic.Op.ltNot q3 q12 (HB.b (Slot.I s))) (HB.lt (Slot.I s)) (@Iff.mpr _ _
                                                             (@Tropic.Op.leSub q3 _ q12) (@Tropic.Step.sign_cover q3 _ q115))
                                                           have q118 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (@Tropic.spot_intro q3 q24 12 _ 19 rfl rfl) (Classical.byContradiction q117)
                                                           have q136 := Tropic.Op.leSub q3 (HB.b (Slot.I s)) (2 * Slot.a s)
                                                           have q137 := @Iff.mp _ (Tropic.Good q3 true true q22) q136 (b_le s)
                                                           have q138 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (Tropic.spot_intro q3 q24 7 q22 19 rfl rfl) q137
                                                           have q143 := fun (q141 : Tropic.Good q3 true true q19) => @Iff.mp (1 < q5) _ (Tropic.Op.ltNot q3 q6 q5) (And.left (gaps_slotCap z)) (@Iff.mpr _ _ (Tropic.Op.leSub q3 q5 q6) q141)
                                                           have q149 := fun (q1 : ¬Live z s) => have q132 := (fun (q52 : Tropic.Promo q3 false q19 q20) => have q57 := (Tropic.Mag.weak _ _ _ q8 _ _
                                                             (Tropic.spot_intro q3 q24 3 q19 19 rfl rfl) _ _ (Tropic.spot_intro q3 q24 4 q20 19 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q52) q56 (Tropic.Mag.twoMark q3 q4) :); have q76 := (fun
                                                             (q69 : Tropic.Cmp q3 q8 q20 q14) => have q74 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q73 _ q36) _ (@Tropic.Mag.plus q3 q24 q4 _ q57 _
                                                             (@Tropic.Mag.weak q3 q24 q4 q8 q20 _ (Tropic.spot_intro q3 q24 4 q20 19 rfl rfl) q14 _ (Tropic.spot_intro q3 q24 8 q14 19 rfl rfl) q69 (@Tropic.Step.cmp_link q3 q8 q19 q20
                                                             (Tropic.Step.promo_cmp _ _ _ _ q52) q56) (Tropic.Mag.twoMark q3 q4))) :); have q75 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q24 0 q6 19 rfl rfl) _ _
                                                             (Tropic.spot_intro q3 q24 1 q5 19 rfl rfl) q7 q10 _ q74 (@Tropic.checked q3 q24 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q75 :) :);
                                                             have q77 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q3 q24 8 q14 19 rfl rfl) q76 :); have q84 := (Tropic.Step.cmp_link _ q8 _ _
                                                             (Tropic.Step.promo_cmp _ _ _ _ q52) q56 :); have q104 := (fun (q78 : Tropic.Promo q3 false q20 q23) => have q85 := (Tropic.Mag.weak _ _ _ q8 _ _
                                                             (Tropic.spot_intro q3 q24 4 q20 19 rfl rfl) _ _ (Tropic.spot_intro q3 q24 9 q23 19 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q78) q84 (Tropic.Mag.twoMark q3 q4) :); have q94 := (fun
                                                             (q91 : ¬Tropic.Good q3 true false (Tropic.Op.sub q3 (Slot.t s) q5)) => have q92 := (And.intro (@Iff.mpr _ _ (@Tropic.Op.leSub q3 q14 q5) (@Tropic.Step.sign_cover q3 q23
                                                             (@Tropic.Step.promo_sign q3 q20 q23 _ q78))) (@Iff.mpr _ _ (@Tropic.Op.leSub q3 _ q5) (@Tropic.Step.sign_cover q3 _ q91)) :); have q93 := (And.intro (@Iff.mpr _ _
                                                             (@Tropic.Op.leSub q3 _ q5) (@Tropic.Step.sign_cover q3 q20 (@Tropic.Step.promo_sign q3 q19 q20 _ q52))) q92 :); (q1 q93 :) :); have q95 := (Tropic.Lin.ofGood _ _ _ q23 _ _ _
                                                             (@Tropic.spot_intro q3 q24 10 _ 19 rfl rfl) (Classical.byContradiction q94) :); have q98 := (fun (q86 : ¬Tropic.Cmp q3 q8 q23 (Slot.t s)) => have q96 := (Tropic.Lin.plus _ _ _ _
                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q79 q86) (Tropic.Pack.spot (Nat.pow 19 10)) q95 :);
                                                             (Tropic.Lin.finish q3 q24 true q23 false (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.spot_intro q3 q24 9 q23 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))) (Tropic.Pack.swap
                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))))))
                                                             (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Pack.spot (Nat.pow 19 10))))
                                                             (Tropic.Lin.plus _ _ _ _ _ q90 _ q96) 0 (@Tropic.checked q3 q24 _ 19 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q78) :) :); have q99 := (Tropic.Step.cmp_link _ q8 _ _
                                                             (Tropic.Step.promo_cmp _ _ _ _ q78) q84 :); have q100 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q24 9 q23 19 rfl rfl) _ _ q79 (Classical.byContradiction q98) q99
                                                             (Tropic.Mag.twoMark q3 q4) :); have q101 := (Tropic.Mag.plus _ _ _ _ q57 _ (Tropic.Mag.plus _ _ _ _ q85 _ q100) :); have q102 := (Tropic.Mag.plus _ _ _ _
                                                             (Tropic.Mag.plus _ _ _ _ q83 _ q36) _ q101 :); have q103 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q24 0 q6 19 rfl rfl) _ _
                                                             (Tropic.spot_intro q3 q24 1 q5 19 rfl rfl) q7 q10 _ q102 (@Tropic.checked q3 q24 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q103 :) :);
                                                             have q105 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q3 q24 9 q23 19 rfl rfl) q104 :); have q110 := (fun (q58 : ¬Tropic.Cmp q3 q8 q20 q22) =>
                                                             have q106 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q3 q24 7 q22 19 rfl rfl) q58 :); have q107 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                             (Nat.pow 19 9)) q105 (Tropic.Pack.spot (Nat.pow 19 7)) q106 :); have q108 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) q77 _ q107 :);
                                                             (Tropic.Lin.finish q3 q24 true q20 false (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.spot_intro q3 q24 4 q20 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))
                                                             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))))
                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 2)) 2)))
                                                             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))))))
                                                             (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 2)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9))
                                                             (Tropic.Pack.spot (Nat.pow 19 7))))) (Tropic.Lin.plus _ _ _ _ _ q68 _ q108) 0 (@Tropic.checked q3 q24 _ 19 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q52) :) :);
                                                             have q111 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q24 4 q20 19 rfl rfl) _ _ (Tropic.spot_intro q3 q24 7 q22 19 rfl rfl) (Classical.byContradiction q110) q84
                                                             (Tropic.Mag.twoMark q3 q4) :); have q124 := (fun (q121 : Tropic.Good q3 true false q22) => have q122 := (Tropic.Step.sign_zero _ _ q121 (@Iff.mp _ _ (@Tropic.Op.leSub q3 _ _)
                                                             (@b_le s)) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q110) q84 q122 :) :); have q126 := (fun (q112 : ¬Tropic.Cmp q3 q8 q22 q12) =>
                                                             have q114 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q3 q24 2 q12 19 rfl rfl) q112 :); have q119 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                             (Nat.pow 19 2))) q114 (Tropic.Pack.spot (Nat.pow 19 12)) q118 :); have q120 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q22 _ q113) _ q119 :);
                                                             (Tropic.Lin.finish q3 q24 true q22 false (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.spot_intro q3 q24 7 q22 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.plus
                                                             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 2)) 2))))
                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))))) (Tropic.Pack.plus
                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.spot (Nat.pow 19 12)))) q120 0 (@Tropic.checked q3 q24 _ 19 rfl rfl) q124 :) :);
                                                             have q127 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q110) q84 :); have q128 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q24 7 q22 19 rfl rfl) _ _
                                                             (Tropic.spot_intro q3 q24 2 q12 19 rfl rfl) (Classical.byContradiction q126) q127 (Tropic.Mag.twoMark q3 q4) :); have q129 := (Tropic.Mag.plus _ _ _ _ q57 _
                                                             (Tropic.Mag.plus _ _ _ _ q111 _ q128) :); have q130 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q3 q24 q4 _ q25 _ q36) _ q129 :); have q131 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                             (Tropic.spot_intro q3 q24 0 q6 19 rfl rfl) _ _ (Tropic.spot_intro q3 q24 1 q5 19 rfl rfl) q7 q10 _ q130 (@Tropic.checked q3 q24 _ 19 rfl rfl) :);
                                                             (Tropic.Mag.finish _ _ q131 :) :); have q133 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q3 q24 4 q20 19 rfl rfl) q132 :); have q145 := (fun
                                                             (q37 : ¬Tropic.Cmp q3 q8 q19 q12) => have q134 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q3 q24 2 q12 19 rfl rfl) q37 :);
                                                             have q135 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) q134 2 :); have q139 := (Tropic.Lin.plus _ _ _ _ _ q135 (Tropic.Pack.swap
                                                             (Tropic.Pack.spot (Nat.pow 19 7))) q138 :); have q140 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 4)) q133 _ q139 :); (Tropic.Lin.finish q3 q24 true q19 true
                                                             (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.spot_intro q3 q24 3 q19 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.swap
                                                             (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 2)) 2))))) (Tropic.Pack.plus
                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.swap
                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))))) (Tropic.Pack.spot
                                                             (Nat.pow 19 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) 2) (Tropic.Pack.swap
                                                             (Tropic.Pack.spot (Nat.pow 19 7)))))) (Tropic.Lin.plus _ _ _ _ _ q51 _ q140) 0 (@Tropic.checked q3 q24 _ 19 rfl rfl) q143 :) :); have q146 := (Tropic.Mag.weak _ _ _ _ _ _
                                                             (Tropic.spot_intro q3 q24 3 q19 19 rfl rfl) _ _ (Tropic.spot_intro q3 q24 2 q12 19 rfl rfl) (Classical.byContradiction q145) q56 (Tropic.Mag.twoMark q3 q4) :);
                                                             have q147 := (Tropic.Mag.plus _ _ _ _ q25 _ (Tropic.Mag.plus _ _ _ _ q36 _ q146) :); have q148 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 19 rfl rfl) _ _
                                                             (@Tropic.spot_intro _ _ 1 _ 19 rfl rfl) q7 q10 _ q147 (@Tropic.checked q3 q24 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q148 :)
                                                           exact Classical.byContradiction q149)

variable {z}

theorem Live.mono {s t : Slot} (hs : z.Live s) (e : t ≤ s) : z.Live t := by
  obtain ⟨u,v⟩ := (Slot.le_def ..).mp e
  obtain ⟨a,b⟩ := HB.subset.mp u
  exact ⟨b.trans hs.1,(inv_anti₀ s.a_pos a).trans hs.2.1,v.trans hs.2.2⟩

theorem Live.mod {s : Slot} (hs : z.Live s) : s.Mod z.d := by (set_option backward.isDefEq.respectTransparency false in
                                                               have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                               let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                               let q4 := slotCap z
                                                               let q5 := Tropic.Step.one q3
                                                               have q6 := @Iff.mp _ (¬Tropic.Cmp q3 q4 (floorWide z) q5) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap z)))
                                                               let q7 := Tropic.Step.two q3
                                                               have q8 := @Iff.mp _ (¬Tropic.Cmp q3 q7 (Scale.v z.G) q5) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                                               have q9 := Tropic.Step.cmp_link q3 (Scale.v z.sharp) (Scale.v z.G) q5 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
                                                               let q10 := (Slot.a s)⁻¹
                                                               let q11 := HB.a (Slot.I s)
                                                               let q12 : (Tropic.Basis q3) := { base := 11, env := Tropic.fork q3 6 (Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q5) (Tropic.fork q3 1 (fun h => floorWide z) fun h =>
                                                                                                  Tropic.Step.cost q3 (floorWide z))) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => Scale.v (d z)) fun h => Tropic.Step.cost q3 (Scale.v (d z)))
                                                                                                  (Tropic.fork q3 5 (fun h => Slot.t s) fun h => Tropic.Step.cost q3 q4))) (Tropic.fork q3 10 (Tropic.fork q3 8 (Tropic.fork q3 7 (fun h => q4)
                                                                 fun h => Tropic.Op.sub q3 q10 q4) (Tropic.fork q3 9 (fun h => q10) fun h => Tropic.Op.sub q3 (HB.b (Slot.I s)) q4)) (Tropic.fork q3 12 (Tropic.fork q3 11 (fun h => HB.b
                                                                 (Slot.I s)) fun h => Tropic.Op.sub q3 (HB.b (Slot.I s)) q11) (Tropic.fork q3 13 (fun h => q11) fun h => Tropic.Op.sub q3 (Slot.t s) q4))) }
                                                               have q13 := Tropic.spot_intro q3 q12 2 (Tropic.Step.cost q3 (floorWide z)) 11 rfl rfl
                                                               have q14 := Tropic.Mag.rootMark q3 (Tropic.Mag.join q3 (Tropic.Mag.join q3 q4 (floorWide z)) (Scale.v (d z)))
                                                               have q15 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q14)
                                                               have q16 := Tropic.spot_intro q3 q12 1 (floorWide z) 11 rfl rfl
                                                               have q17 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v z.u) (floorWide z) q5) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide z)))
                                                               have q18 := Tropic.Mag.twoMark q3 (Tropic.Mag.join q3 (Tropic.Mag.join q3 q4 (floorWide z)) (Scale.v (d z)))
                                                               have q19 := Tropic.Mag.weak _ _ _ q7 _ _ q16 _ _ q13 (Tropic.Step.cost_lb q3 (floorWide z)) (Tropic.Step.cmp_z _ _ _ _ q17) q18
                                                               have q20 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q13 q15) _ q19
                                                               have q21 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 _ _ _ (@Tropic.Mag.ofOne q3 _ _ (@Tropic.spot_intro q3 _ 0 q5 11 rfl rfl))) _ q20
                                                               have q22 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) q6 q9 _ q21 (@Tropic.checked q3 q12 _ 11 rfl rfl)
                                                               have q23 := Tropic.spot_intro q3 q12 3 (Scale.v (d z)) 11 rfl rfl
                                                               have q24 := @Iff.mp _ (¬Tropic.Cmp q3 (floorWide z) (Scale.v (d z)) q5) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide z)))
                                                               have q25 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 q12 _ _ (@Tropic.Mag.ofOne q3 q12 _ (Tropic.spot_intro q3 q12 0 q5 11 rfl rfl))) _ (@Tropic.Mag.plus q3 q12 _ _
                                                                 (@Tropic.Mag.marked q3 q12 _ _ _ (@Tropic.spot_intro q3 q12 4 _ 11 rfl rfl) (@Tropic.Mag.rightMark q3 _ _ _ q14)) _ (@Tropic.Mag.weak q3 q12 _ q7 _ _ q23 _ _
                                                                 (@Tropic.spot_intro q3 q12 4 _ 11 rfl rfl) (@Tropic.Step.cost_lb q3 _) (@Tropic.Step.cmp_z q3 _ _ q5 q24) q18))
                                                               have q26 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q12 0 q5 11 rfl rfl) _ _ q23 q24 q9 _ q25 (@Tropic.checked q3 q12 _ 11 rfl rfl)
                                                               have q29 := Tropic.spot_intro q3 q12 6 (Tropic.Step.cost q3 q4) 11 rfl rfl
                                                               have q30 := Tropic.Mag.rootMark q3 (Tropic.Mag.join q3 (Tropic.Mag.join q3 (Scale.v (d z)) q4) (floorWide z))
                                                               have q31 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q30)
                                                               have q32 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 q12 _ _ (@Tropic.Mag.ofOne q3 q12 _ (Tropic.spot_intro q3 q12 0 q5 11 rfl rfl))) _
                                                                 (Tropic.Mag.marked _ _ _ _ _ q29 q31)
                                                               have q33 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v z.u) q4 q5) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap z)))
                                                               have q34 := Tropic.Mag.twoMark q3 (Tropic.Mag.join q3 (Tropic.Mag.join q3 (Scale.v (d z)) q4) (floorWide z))
                                                               have q35 := Tropic.Mag.weak _ _ _ q7 _ _ (Tropic.spot_intro q3 q12 7 q4 11 rfl rfl) _ _ q29 (Tropic.Step.cost_lb q3 q4) (Tropic.Step.cmp_z _ _ _ _ q33) q34
                                                               have q37 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q3 q12 _ _ (@Tropic.spot_intro q3 q12 10 _ 11 rfl rfl) q4 _ (Tropic.spot_intro q3 q12 7 q4 11 rfl rfl) _ _
                                                                 (@Tropic.spot_intro q3 q12 11 _ 11 rfl rfl) (@Tropic.Op.subRow q3 _ q4)) _ (@Tropic.Lin.rzNeg q3 q12 _ (@Tropic.Lin.radd q3 q12 _ _
                                                                 (@Tropic.spot_intro q3 q12 12 _ 11 rfl rfl) q11 _ (Tropic.spot_intro q3 q12 13 q11 11 rfl rfl) _ _ (@Tropic.spot_intro q3 q12 11 _ 11 rfl rfl) (@Tropic.Op.subRow q3 _ q11)))
                                                               have q42 := fun (q40 : ¬Tropic.Good q3 true false (Tropic.Op.sub q3 (HB.b (Slot.I s)) q11)) => Iff.mp (Tropic.Op.ltNot q3 q11 (HB.b (Slot.I s))) (HB.lt (Slot.I s)) (@Iff.mpr _ _
                                                                 (@Tropic.Op.leSub q3 _ q11) (@Tropic.Step.sign_cover q3 _ q40))
                                                               have q43 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (@Tropic.spot_intro q3 q12 12 _ 11 rfl rfl) (Classical.byContradiction q42)
                                                               have q44 := Tropic.spot_intro q3 q12 10 (Tropic.Op.sub q3 (HB.b (Slot.I s)) q4) 11 rfl rfl
                                                               have q45 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 (HB.b (Slot.I s)) q4)) (Tropic.Op.leSub q3 (HB.b (Slot.I s)) q4) (@And.left _ _ hs)
                                                               have q46 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q44 q45) (Tropic.Pack.spot (Nat.pow 11 12)) q43
                                                               have q48 := fun (q36 : ¬Tropic.Promo q3 true q11 q4) => have q38 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q3 q12 7 q4 11 rfl rfl) q36 :);
                                                                 have q39 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q37) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))) q38 :);
                                                                 (Tropic.Lin.finish q3 q12 true q11 true (Tropic.Pack.spot (Nat.pow 11 13)) (Tropic.spot_intro q3 q12 13 q11 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 10)) (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 11))))
                                                                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 12)) (Tropic.Pack.spot (Nat.pow 11 13))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                    (Nat.pow 11 11)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))) (Tropic.Pack.spot
                                                                    (Nat.pow 11 12)))) (Tropic.Lin.plus _ _ _ _ _ q39 _ q46) 0 (@Tropic.checked q3 q12 _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q3 _ q11) (@HB.a_pos _)) :)
                                                               have q49 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q48)
                                                               let q51 := Tropic.Step.zero q3
                                                               have q55 := fun (q50 : Tropic.Good q3 false false q11) => have q52 := (Iff.mpr (Tropic.Step.inv_good q3 q11 q10 rfl false false) q50 :); have q53 := (Iff.mp
                                                                 (Tropic.Step.inv_good q3 q11 q10 rfl true true) (Tropic.Step.of_zero q3 q10 true q52) :);
                                                                 (@Iff.mp (0 < q11) (¬Tropic.Good q3 true true q11) (Tropic.Op.ltNot q3 q51 q11) (HB.a_pos (Slot.I s)) q53 :)
                                                               have q56 := Tropic.Mag.weak _ _ _ q7 _ _ (Tropic.spot_intro q3 q12 13 q11 11 rfl rfl) _ _ (Tropic.spot_intro q3 q12 7 q4 11 rfl rfl) q49 q55 q34
                                                               have q57 := Tropic.Mag.plus _ _ _ _ q32 _ (Tropic.Mag.plus _ _ _ _ q35 _ q56)
                                                               have q59 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 q12 _ _ (@Tropic.Mag.ofOne q3 q12 _ (Tropic.spot_intro q3 q12 0 q5 11 rfl rfl))) _ (@Tropic.Mag.plus q3 q12 _ _
                                                                 (@Tropic.Mag.marked q3 q12 _ _ _ q13 (@Tropic.Mag.rightMark q3 _ _ _ q30)) _ (@Tropic.Mag.weak q3 q12 _ q7 _ _ q16 _ _ q13 (Tropic.Step.cost_lb q3 (floorWide z))
                                                                 (Tropic.Step.cmp_z _ _ _ _ q17) q34))
                                                               have q60 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q12 0 q5 11 rfl rfl) _ _ q16 q6 q9 _ q59 (@Tropic.checked q3 q12 _ 11 rfl rfl)
                                                               have q61 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 q12 _ _ (@Tropic.Mag.ofOne q3 q12 _ (Tropic.spot_intro q3 q12 0 q5 11 rfl rfl))) _ (@Tropic.Mag.plus q3 q12 _ _
                                                                 (@Tropic.Mag.marked q3 q12 _ _ _ (@Tropic.spot_intro q3 q12 4 _ 11 rfl rfl) (@Tropic.Mag.leftMark q3 _ _ q4 (Tropic.Mag.leftMark _ _ _ _ q30))) _
                                                                 (@Tropic.Mag.weak q3 q12 _ q7 _ _ q23 _ _ (@Tropic.spot_intro q3 q12 4 _ 11 rfl rfl) (@Tropic.Step.cost_lb q3 _) (@Tropic.Step.cmp_z q3 _ _ q5 q24) q34))
                                                               have q62 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q12 0 q5 11 rfl rfl) _ _ q23 q24 q9 _ q61 (@Tropic.checked q3 q12 _ 11 rfl rfl)
                                                               have q64 := fun (q28 : ¬Tropic.Cmp q3 (Scale.v (d z)) q11 q5) => have q58 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q12 0 q5 11 rfl rfl) _ _
                                                                 (Tropic.spot_intro q3 q12 13 q11 11 rfl rfl) q28 q9 _ q57 (@Tropic.checked q3 q12 _ 11 rfl rfl) :); have q63 := (Tropic.Mag.joinOut _ _ _ _
                                                                 (Tropic.Mag.joinOut _ _ _ _ q58 q60) q62 :); (Tropic.Mag.finish _ _ q63 :)
                                                               have q68 := Tropic.spot_intro q3 q12 8 (Tropic.Op.sub q3 q10 q4) 11 rfl rfl
                                                               have q69 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 q10 q4)) (Tropic.Op.leSub q3 q10 q4) (And.left (@And.right _ _ hs))
                                                               have q74 := fun (q72 : Tropic.Good q3 true true q10) => @Iff.mp (0 < q11) (¬Tropic.Good q3 true true q11) (Tropic.Op.ltNot q3 q51 q11) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                                                 (Tropic.Step.inv_good q3 q11 q10 rfl true true) q72)
                                                               have q76 := fun (q66 : ¬Tropic.Cmp q3 q7 q10 q4) => have q67 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q3 q12 7 q4 11 rfl rfl) q66 :);
                                                                 have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))) q67 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8)))
                                                                 (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q68 q69) :); have q71 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q3 q12 _ q10 _ (@Tropic.Lin.radd q3 q12 _ _
                                                                 (@Tropic.spot_intro q3 q12 8 _ 11 rfl rfl) q4 _ (Tropic.spot_intro q3 q12 7 q4 11 rfl rfl) q10 _ (Tropic.spot_intro q3 q12 9 q10 11 rfl rfl)
                                                                 (@Tropic.Op.subRow q3 q10 q4))) _ q70 :); (Tropic.Lin.finish q3 q12 true q10 true (Tropic.Pack.spot (Nat.pow 11 9)) (Tropic.spot_intro q3 q12 9 q10 11 rfl rfl)
                                                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.spot (Nat.pow 11 7)))
                                                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7)))
                                                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))))) q71 0 (@Tropic.checked q3 q12 _ 11 rfl rfl) q74 :)
                                                               have q79 := fun (q77 : Tropic.Good q3 false false q10) => @Iff.mp (0 < q11) (¬Tropic.Good q3 true true q11) (Tropic.Op.ltNot q3 q51 q11) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                                                 (Tropic.Step.inv_good q3 q11 q10 rfl true true) (@Tropic.Step.of_zero q3 q10 _ q77))
                                                               have q80 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q12 9 q10 11 rfl rfl) _ _ (Tropic.spot_intro q3 q12 7 q4 11 rfl rfl) (Classical.byContradiction q76) q79 q34
                                                               have q81 := Tropic.Mag.plus _ _ _ _ q32 _ (Tropic.Mag.plus _ _ _ _ q35 _ q80)
                                                               have q84 := fun (q65 : ¬Tropic.Cmp q3 (Scale.v (d z)) q10 q5) => have q82 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q12 0 q5 11 rfl rfl) _ _
                                                                 (Tropic.spot_intro q3 q12 9 q10 11 rfl rfl) q65 q9 _ q81 (@Tropic.checked q3 q12 _ 11 rfl rfl) :); have q83 := (Tropic.Mag.joinOut _ _ _ _
                                                                 (Tropic.Mag.joinOut _ _ _ _ q82 q60) q62 :); (Tropic.Mag.finish _ _ q83 :)
                                                               have q90 := Tropic.spot_intro q3 q12 14 (Tropic.Op.sub q3 (Slot.t s) q4) 11 rfl rfl
                                                               have q91 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 (Slot.t s) q4)) (Tropic.Op.leSub q3 (Slot.t s) q4) (And.right (@And.right _ _ hs))
                                                               have q95 := fun (q88 : ¬Tropic.Cmp q3 q7 (Slot.t s) q4) => have q89 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q3 q12 7 q4 11 rfl rfl) q88 :);
                                                                 have q92 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))) q89 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 14))) (Tropic.Lin.ofGood _ _ _
                                                                 (Slot.t s) _ _ _ q90 q91) :); have q93 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q3 q12 _ _ _ (@Tropic.Lin.radd q3 q12 _ _
                                                                 (@Tropic.spot_intro q3 q12 14 _ 11 rfl rfl) q4 _ (Tropic.spot_intro q3 q12 7 q4 11 rfl rfl) _ _ (Tropic.spot_intro q3 q12 5 (Slot.t s) 11 rfl rfl)
                                                                 (@Tropic.Op.subRow q3 _ q4))) _ q92 :); (Tropic.Lin.finish q3 q12 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.spot_intro q3 q12 5 (Slot.t s) 11 rfl rfl)
                                                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 14)) (Tropic.Pack.spot (Nat.pow 11 7)))
                                                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7)))
                                                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 14))))) q93 0 (@Tropic.checked q3 q12 _ 11 rfl rfl) (@Iff.mp _ _
                                                                 (@Tropic.Op.ltNot q3 q51 _) (@Slot.t_pos s)) :)
                                                               have q98 := fun (q96 : Tropic.Good q3 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q3 true true (Slot.t s)) (Tropic.Op.ltNot q3 q51 (Slot.t s)) (Slot.t_pos s)
                                                                 (Tropic.Step.of_zero q3 (Slot.t s) true q96)
                                                               have q99 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q12 5 (Slot.t s) 11 rfl rfl) _ _ (Tropic.spot_intro q3 q12 7 q4 11 rfl rfl) (Classical.byContradiction q95) q98 q18
                                                               have q100 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q3 q12 _ q7 q4 _ (Tropic.spot_intro q3 q12 7 q4 11 rfl rfl) _ _ q29 (Tropic.Step.cost_lb q3 q4)
                                                                 (Tropic.Step.cmp_z _ _ _ _ q33) q18) _ q99
                                                               have q101 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q3 q12 _ _ (@Tropic.Mag.ofUnit q3 q12 _ _ (@Tropic.Mag.ofOne q3 q12 _ (Tropic.spot_intro q3 q12 0 q5 11 rfl rfl))) _
                                                                 (@Tropic.Mag.marked q3 q12 _ q4 _ q29 (@Tropic.Mag.leftMark q3 _ q4 _ (Tropic.Mag.leftMark _ _ _ _ q14)))) _ q100
                                                               have q104 := fun (q1 : ¬Slot.Mod (d z) s) => have q87 := (fun (q27 : Tropic.Cmp q3 (Scale.v (d z)) (Slot.t s) q5) => have q85 := (@And.intro (Scale.Mod (d z) q10) (Scale.Mod
                                                                 (d z) (Slot.t s)) (Classical.byContradiction q84) q27 :); have q86 := (@And.intro (Scale.Mod (d z) (Slot.a s)) _ (Classical.byContradiction q64) q85 :); (q1 q86 :) :);
                                                                 have q102 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q12 0 q5 11 rfl rfl) _ _ (Tropic.spot_intro q3 q12 5 (Slot.t s) 11 rfl rfl) q87 q9 _ q101
                                                                 (@Tropic.checked q3 q12 _ 11 rfl rfl) :); have q103 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q22 q26) q102 :); (Tropic.Mag.finish _ _ q103 :)
                                                               exact Classical.byContradiction q104)

/-- Allowable section width. -/
def Width (z : Params) (x : ℝˢ) := 0 ≤ x ∧ z.d.Mod x

/-- Width large enough for mounting. -/
def Wide (z : Params) (x : ℝˢ) :=
  z.Width x ∧ z.floorWide ≤ x

theorem Live.mu {s : Slot} (hs : z.Live s) : z.Width s.mu := by (set_option backward.isDefEq.respectTransparency false in
                                                                 have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                 let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                 let q5 := Tropic.Step.one q4
                                                                 let q7 := Tropic.Step.zero q4
                                                                 have q9 := fun (q6 : ¬Tropic.Good q4 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q4 true true (Slot.t s)) (Tropic.Op.ltNot q4 q7 (Slot.t s)) (Slot.t_pos s)
                                                                   (Tropic.Step.sign_cover _ _ q6)
                                                                 let q11 := HB.ell (Slot.I s)
                                                                 have q13 := fun (q10 : ¬Tropic.Good q4 true false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q4 true true q11) (Tropic.Op.ltNot q4 q7 q11) (HB.ell_pos (Slot.I s))
                                                                   (Tropic.Step.sign_cover _ _ q10)
                                                                 have q14 := Tropic.Step.prod_sign q4 (Slot.t s) q11 (Slot.t s * Slot.ell s) rfl false false (Classical.byContradiction q9) (Classical.byContradiction q13)
                                                                 let q17 := Tropic.Step.two q4
                                                                 have q18 := @Iff.mp _ (¬Tropic.Cmp q4 q17 (Scale.v z.G) q5) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                                                 have q19 := Tropic.Step.cmp_link q4 (Scale.v z.sharp) (Scale.v z.G) q5 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q18)
                                                                 have q22 := fun (q20 : Tropic.Good q4 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q4 true true (Slot.t s)) (Tropic.Op.ltNot q4 q7 (Slot.t s))
                                                                   (Slot.t_pos s) (Tropic.Step.of_zero q4 (Slot.t s) true q20)
                                                                 have q25 := fun (q23 : Tropic.Good q4 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q4 true true q11) (Tropic.Op.ltNot q4 q7 q11) (HB.ell_pos (Slot.I s))
                                                                   (Tropic.Step.of_zero q4 q11 true q23)
                                                                 have q26 := Tropic.Step.prod_nz q4 (Slot.t s) q11 (Slot.t s * Slot.ell s) rfl q22 q25
                                                                 let q27 : (Tropic.Basis q4) := { base := 13, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => Slot.t s * Slot.ell s)
                                                                                                    fun h => Slot.t s)) (Tropic.fork q4 3 (fun h => q11) (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 (slotCap z)) fun h => slotCap z)))
                                                                                                    (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => floorWide z) (Tropic.fork q4 7 (fun h => Tropic.Step.cost q4 (floorWide z)) fun h => Scale.v
                                                                   (d z))) (Tropic.fork q4 9 (fun h => Tropic.Step.cost q4 (Scale.v (d z))) (Tropic.fork q4 10 (fun h => Tropic.Op.sub q4 (Slot.t s) (slotCap z)) fun h =>
                                                                   Tropic.Op.sub q4 q5 q11))) }
                                                                 have q28 := Tropic.spot_intro q4 q27 1 (Slot.t s * Slot.ell s) 13 rfl rfl
                                                                 have q29 := @Eq.refl (Obj.El (fixed ℝ)) (Slot.t s * Slot.ell s)
                                                                 have q30 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q4 q27 2 (Slot.t s) 13 rfl rfl) _ _ (Tropic.spot_intro q4 q27 3 q11 13 rfl rfl) _ _ q28 q29 q26
                                                                 have q31 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Scale.v (d z)) (slotCap z)) (floorWide z)) _ q30
                                                                 have q32 := Tropic.spot_intro q4 q27 4 (Tropic.Step.cost q4 (slotCap z)) 13 rfl rfl
                                                                 have q33 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Scale.v (d z)) (slotCap z)) (floorWide z))
                                                                 have q34 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q33)
                                                                 have q35 := Tropic.Mag.plus _ _ _ _ q31 _ (Tropic.Mag.marked _ _ _ _ _ q32 q34)
                                                                 have q36 := Tropic.spot_intro q4 q27 5 (slotCap z) 13 rfl rfl
                                                                 have q37 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v z.u) (slotCap z) q5) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap z)))
                                                                 have q38 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Scale.v (d z)) (slotCap z)) (floorWide z))
                                                                 have q39 := Tropic.Mag.weak _ _ _ q17 _ _ q36 _ _ q32 (Tropic.Step.cost_lb q4 (slotCap z)) (Tropic.Step.cmp_z _ _ _ _ q37) q38
                                                                 have q41 := Tropic.spot_intro q4 q27 10 (Tropic.Op.sub q4 (Slot.t s) (slotCap z)) 13 rfl rfl
                                                                 have q42 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (Slot.t s) (slotCap z))) (Tropic.Op.leSub q4 (Slot.t s) (slotCap z)) (And.right (@And.right _ _ hs))
                                                                 have q46 := fun (q40 : ¬Tropic.Promo q4 true (Slot.t s) (slotCap z)) => have q43 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))
                                                                   (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q36 q40) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 10))) (Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ q41 q42) :);
                                                                   have q44 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q27 _ _ _ (@Tropic.Lin.radd q4 q27 _ _ (@Tropic.spot_intro q4 q27 10 _ 13 rfl rfl) _ _ q36 _ _
                                                                   (Tropic.spot_intro q4 q27 2 (Slot.t s) 13 rfl rfl) (@Tropic.Op.subRow q4 _ _))) _ q43 :);
                                                                   (Tropic.Lin.finish q4 q27 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q4 q27 2 (Slot.t s) 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 10)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus
                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 10))))) q44 0 (@Tropic.checked q4 q27 _ 13 rfl rfl) (@Iff.mp _ _
                                                                   (Tropic.Op.ltNot q4 q7 (Slot.t s)) (Slot.t_pos s)) :)
                                                                 have q47 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q46)
                                                                 have q48 := Tropic.Mag.weak _ _ _ q17 _ _ (Tropic.spot_intro q4 q27 2 (Slot.t s) 13 rfl rfl) _ _ q36 q47 q22 q38
                                                                 have q50 := Tropic.Lin.ofZero _ _ true q11 _ (@Tropic.Lin.rzNeg q4 q27 _ (@Tropic.Lin.radd q4 q27 _ _ (@Tropic.spot_intro q4 q27 11 _ 13 rfl rfl) q11 _
                                                                   (Tropic.spot_intro q4 q27 3 q11 13 rfl rfl) q5 _ (Tropic.spot_intro q4 q27 0 q5 13 rfl rfl) (@Tropic.Op.subRow q4 q5 q11)))
                                                                 have q54 := fun (q52 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 q5 q11)) => @Iff.mp (q11 < 1) _ (Tropic.Op.ltNot q4 q11 q5) (Slot.ell_lt s) (@Iff.mpr _ _
                                                                   (@Tropic.Op.leSub q4 q5 q11) (@Tropic.Step.sign_cover q4 _ q52))
                                                                 have q55 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (@Tropic.spot_intro q4 q27 11 _ 13 rfl rfl) (Classical.byContradiction q54)
                                                                 have q58 := fun (q49 : ¬Tropic.Cmp q4 q17 q11 q5) => have q51 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q27 0 q5 13 rfl rfl) q49 :);
                                                                   have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q51 (Tropic.Pack.spot (Nat.pow 13 11)) q55 :);
                                                                   (Tropic.Lin.finish q4 q27 true q11 true (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.spot_intro q4 q27 3 q11 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 11)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))) (Tropic.Pack.plus
                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.spot (Nat.pow 13 11)))) (Tropic.Lin.plus _ _ _ _ _ q50 _ q56) 0 (@Tropic.checked q4 q27 _ 13 rfl rfl)
                                                                      (@Iff.mp _ _ (Tropic.Op.ltNot q4 q7 q11) (HB.ell_pos (Slot.I s))) :)
                                                                 have q59 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q27 3 q11 13 rfl rfl) _ _ (Tropic.spot_intro q4 q27 0 q5 13 rfl rfl) (Classical.byContradiction q58) q25 q38
                                                                 have q60 := Tropic.Mag.plus _ _ _ _ q39 _ (Tropic.Mag.plus _ _ _ _ q48 _ q59)
                                                                 have q62 := Tropic.spot_intro q4 q27 6 (floorWide z) 13 rfl rfl
                                                                 have q63 := @Iff.mp _ (¬Tropic.Cmp q4 (slotCap z) (floorWide z) q5) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap z)))
                                                                 have q64 := Tropic.spot_intro q4 q27 7 (Tropic.Step.cost q4 (floorWide z)) 13 rfl rfl
                                                                 have q65 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v z.u) (floorWide z) q5) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide z)))
                                                                 have q66 := Tropic.Mag.weak _ _ _ q17 _ _ q62 _ _ q64 (Tropic.Step.cost_lb q4 (floorWide z)) (Tropic.Step.cmp_z _ _ _ _ q65) q38
                                                                 have q67 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 q27 _ _ _ (@Tropic.spot_intro q4 q27 7 _ 13 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ _ q33)) _ q66
                                                                 have q68 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q27 _ _ (@Tropic.Mag.ofOne q4 q27 _ (Tropic.spot_intro q4 q27 0 q5 13 rfl rfl))) _ q67
                                                                 have q69 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q27 0 q5 13 rfl rfl) _ _ q62 q63 q19 _ q68 (@Tropic.checked q4 q27 _ 13 rfl rfl)
                                                                 have q70 := Tropic.spot_intro q4 q27 8 (Scale.v (d z)) 13 rfl rfl
                                                                 have q71 := @Iff.mp _ (¬Tropic.Cmp q4 (floorWide z) (Scale.v (d z)) q5) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide z)))
                                                                 have q72 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q27 _ _ (@Tropic.Mag.ofOne q4 q27 _ (Tropic.spot_intro q4 q27 0 q5 13 rfl rfl))) _ (@Tropic.Mag.plus q4 q27 _ _
                                                                   (@Tropic.Mag.marked q4 q27 _ _ _ (@Tropic.spot_intro q4 q27 9 _ 13 rfl rfl) (@Tropic.Mag.leftMark q4 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q33))) _
                                                                   (@Tropic.Mag.weak q4 q27 _ q17 _ _ q70 _ _ (@Tropic.spot_intro q4 q27 9 _ 13 rfl rfl) (@Tropic.Step.cost_lb q4 _) (@Tropic.Step.cmp_z q4 _ _ q5 q71) q38))
                                                                 have q73 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q27 0 q5 13 rfl rfl) _ _ q70 q71 q19 _ q72 (@Tropic.checked q4 q27 _ 13 rfl rfl)
                                                                 have q75 := fun (q1 : ¬Width z (Slot.mu s)) => have q16 := (fun (q2 : Tropic.Cmp q4 (Scale.v (d z)) (Slot.t s * Slot.ell s) q5) => have q15 := (@And.intro (0 ≤ Slot.mu s)
                                                                   (Scale.Mod (d z) (Slot.mu s)) q14 q2 :); (q1 q15 :) :); have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) _ _
                                                                   (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl) q16 q19 _ (Tropic.Mag.plus _ _ _ _ q35 _ q60) (@Tropic.checked q4 q27 _ 13 rfl rfl) :); have q74 := (Tropic.Mag.joinOut _ _ _ _
                                                                   (Tropic.Mag.joinOut _ _ _ _ q61 q69) q73 :); (Tropic.Mag.finish _ _ q74 :)
                                                                 exact Classical.byContradiction q75)
theorem Live.lt {s : Slot} (hs : z.Live s) : s.mu < z.floorWide := by (set_option backward.isDefEq.respectTransparency false in
                                                                       let q2 := floorWide z
                                                                       have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                       let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                       let q5 := slotCap z
                                                                       let q6 := Tropic.Step.one q4
                                                                       have q7 := @Iff.mp _ (¬Tropic.Cmp q4 q5 q2 q6) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap z)))
                                                                       let q8 := Tropic.Step.two q4
                                                                       have q9 := @Iff.mp _ (¬Tropic.Cmp q4 q8 (Scale.v z.G) q6) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                                                       have q10 := Tropic.Step.cmp_link q4 (Scale.v z.sharp) (Scale.v z.G) q6 (@And.right _ _ (@And.right _ _ (@Settings.on_G _))) (Tropic.Step.cmp_z _ _ _ _ q9)
                                                                       let q12 := Tropic.Step.zero q4
                                                                       have q14 := fun (q11 : Tropic.Good q4 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q4 true true (Slot.t s)) (Tropic.Op.ltNot q4 q12 (Slot.t s))
                                                                         (Slot.t_pos s) (Tropic.Step.of_zero q4 (Slot.t s) true q11)
                                                                       let q16 := HB.ell (Slot.I s)
                                                                       have q18 := fun (q15 : Tropic.Good q4 false false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q4 true true q16) (Tropic.Op.ltNot q4 q12 q16) (HB.ell_pos (Slot.I s))
                                                                         (Tropic.Step.of_zero q4 q16 true q15)
                                                                       let q19 := Slot.t s * Slot.ell s
                                                                       have q20 := Tropic.Step.prod_nz q4 (Slot.t s) q16 q19 rfl q14 q18
                                                                       let q21 := Tropic.Op.sub q4 q2 q6
                                                                       let q22 := Tropic.Op.sub q4 q6 q16
                                                                       have q23 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                       let q24 : (Tropic.Basis q4) := { base := 23, env := Tropic.fork q4 7 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q2) (Tropic.fork q4 2
                                                                                                          (fun h => Slot.t s) fun h => q16)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q19) fun h => Tropic.Step.cost q4 q5)
                                                                                                          (Tropic.fork q4 6 (fun h => q5) fun h => Scale.v (Scale.of 2 Scale.instBot._proof_1)))) (Tropic.fork q4 11 (Tropic.fork q4 9
                                                                         (Tropic.fork q4 8 (fun h => q21) fun h => q22) (Tropic.fork q4 10 (fun h => 2) fun h => Tropic.Op.sub q4 (Scale.v ⊥) 2)) (Tropic.fork q4 13 (Tropic.fork q4 12
                                                                         (fun h => Scale.v ⊥) fun h => Tropic.Op.sub q4 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))) (Tropic.fork q4 14 (fun h => Tropic.Op.sub q4 q2 q19)
                                                                         fun h => Tropic.Op.sub q4 (Slot.t s) q5))) }
                                                                       have q25 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q4 q24 2 (Slot.t s) 23 rfl rfl) _ _ (Tropic.spot_intro q4 q24 3 q16 23 rfl rfl) _ _
                                                                         (Tropic.spot_intro q4 q24 4 q19 23 rfl rfl) (@Eq.refl (Obj.El (fixed ℝ)) q19) q20
                                                                       have q26 := Tropic.spot_intro q4 q24 5 (Tropic.Step.cost q4 q5) 23 rfl rfl
                                                                       have q27 := Tropic.Mag.marked _ _ _ _ _ q26 (Tropic.Mag.rootMark q4 q5)
                                                                       have q28 := Tropic.Mag.ofUnit _ _ q5 _ q25
                                                                       have q29 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v z.u) q5 q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap z)))
                                                                       have q30 := Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q4 q24 6 q5 23 rfl rfl) _ _ q26 (Tropic.Step.cost_lb q4 q5) (Tropic.Step.cmp_z _ _ _ _ q29)
                                                                         (Tropic.Mag.twoMark q4 q5)
                                                                       have q31 := Tropic.spot_intro q4 q24 7 (Scale.v (Scale.of 2 Scale.instBot._proof_1)) 23 rfl rfl
                                                                       have q33 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q4 q24 _ (@Tropic.Lin.radd q4 q24 q22 _ (@Tropic.spot_intro q4 q24 9 q22 23 rfl rfl) q16 _
                                                                         (Tropic.spot_intro q4 q24 3 q16 23 rfl rfl) q6 _ (Tropic.spot_intro q4 q24 0 q6 23 rfl rfl) (@Tropic.Op.subRow q4 q6 q16))) 2
                                                                       have q34 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q4 q24 10 2 23 rfl rfl) _ _ (Tropic.spot_intro q4 q24 0 q6 23 rfl rfl) _ _ (Tropic.Op.castRow q4 2)
                                                                       have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q24 _ (@Tropic.Lin.radd q4 q24 _ _ (@Tropic.spot_intro q4 q24 11 _ 23 rfl rfl) _ _
                                                                         (Tropic.spot_intro q4 q24 10 2 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q24 12 _ 23 rfl rfl) (@Tropic.Op.subRow q4 _ _))) _ (@Tropic.Lin.radd q4 q24 _ _
                                                                         (@Tropic.spot_intro q4 q24 13 _ 23 rfl rfl) _ _ q31 _ _ (@Tropic.spot_intro q4 q24 12 _ 23 rfl rfl) (@Tropic.Op.subRow q4 _ _))
                                                                       have q36 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q33 _ q34) _ q35
                                                                       have q39 := fun (q37 : ¬Tropic.Good q4 true false q22) => @Iff.mp (q16 < 1) _ (Tropic.Op.ltNot q4 q16 q6) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q6 q16)
                                                                         (@Tropic.Step.sign_cover q4 q22 q37))
                                                                       have q40 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q4 q24 9 q22 23 rfl rfl) (Classical.byContradiction q39)
                                                                       have q41 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 9)) q40 2
                                                                       have q42 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q36) _ q41
                                                                       have q43 := Tropic.spot_intro q4 q24 11 (Tropic.Op.sub q4 (Scale.v ⊥) 2) 23 rfl rfl
                                                                       have q44 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ _) Scale.v_bot)
                                                                       have q45 := Tropic.spot_intro q4 q24 13 (Tropic.Op.sub q4 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))) 23 rfl rfl
                                                                       have q46 := Tropic.Op.eqSub q4 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))
                                                                       have q47 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1)))) q46 rfl
                                                                       have q48 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ q45 (Tropic.Step.of_zero _ _ true q47)
                                                                       have q52 := fun (q32 : ¬Tropic.Promo q4 true q16 (Scale.v (Scale.of 2 Scale.instBot._proof_1))) => have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                         (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q31 q32) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))) q48 :);
                                                                         have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q43 q44) _ q49 :);
                                                                         (Tropic.Lin.finish q4 q24 true q16 true (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.spot_intro q4 q24 3 q16 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot
                                                                            (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 10)) 1)
                                                                            (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 0)) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                            (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                            (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12)))))) (Tropic.Pack.times (Tropic.Pack.spot
                                                                            (Nat.pow 23 9)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap
                                                                            (Tropic.Pack.spot (Nat.pow 23 13)))))) (Tropic.Lin.plus _ _ _ _ _ q42 _ q50) 1 (@Tropic.checked q4 q24 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q4 q12 q16)
                                                                         (HB.ell_pos (Slot.I s))) :)
                                                                       have q53 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q52)
                                                                       have q54 := Tropic.Mag.weak _ _ _ q8 _ _ q31 _ _ (Tropic.spot_intro q4 q24 0 q6 23 rfl rfl) (@And.left _ _ (@Scale.v_of _ Scale.instBot._proof_1))
                                                                         (Tropic.Step.cmp_link _ q8 _ _ q53 q18) (Tropic.Mag.twoMark q4 q5)
                                                                       have q55 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q28 _ q27) _ (Tropic.Mag.plus _ _ _ _ q30 _ q54)
                                                                       have q56 := Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q4 q24 3 q16 23 rfl rfl) _ _ q31 q53 q18 (Tropic.Mag.twoMark q4 q5)
                                                                       have q58 := Tropic.Lin.ofZero _ _ false q2 _ (@Tropic.Lin.rzPlus q4 q24 _ (@Tropic.Lin.radd q4 q24 q22 _ (Tropic.spot_intro q4 q24 9 q22 23 rfl rfl) q16 _
                                                                         (Tropic.spot_intro q4 q24 3 q16 23 rfl rfl) q6 _ (Tropic.spot_intro q4 q24 0 q6 23 rfl rfl) (@Tropic.Op.subRow q4 q6 q16)) _ (@Tropic.Lin.radd q4 q24 q21 _
                                                                         (Tropic.spot_intro q4 q24 8 q21 23 rfl rfl) q6 _ (Tropic.spot_intro q4 q24 0 q6 23 rfl rfl) q2 _ (Tropic.spot_intro q4 q24 1 q2 23 rfl rfl)
                                                                         (@Tropic.Op.subRow q4 q2 q6)))
                                                                       have q62 := fun (q59 : Tropic.Cmp q4 q8 q2 q16) => have q60 := (Tropic.Mag.plus _ _ _ _ q54 _ (@Tropic.Mag.plus q4 q24 q5 _ q56 _ (@Tropic.Mag.weak q4 q24 q5 q8 q2 _
                                                                         (Tropic.spot_intro q4 q24 1 q2 23 rfl rfl) q16 _ (Tropic.spot_intro q4 q24 3 q16 23 rfl rfl) q59 (@Tropic.Step.cmp_z q4 q5 q2 q6 q7) (Tropic.Mag.twoMark q4 q5))) :);
                                                                         have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q24 0 q6 23 rfl rfl) _ _ (Tropic.spot_intro q4 q24 1 q2 23 rfl rfl) q7 q10 _ q60
                                                                         (@Tropic.checked q4 q24 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q61 :)
                                                                       have q63 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q24 3 q16 23 rfl rfl) q62
                                                                       have q64 := Tropic.Lin.plus _ _ _ _ _ q58 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) q63
                                                                       have q67 := Tropic.Lin.ofZero _ _ true q22 _ (@Tropic.Lin.rzNeg q4 q24 _ (@Tropic.Lin.radd q4 q24 q22 _ (Tropic.spot_intro q4 q24 9 q22 23 rfl rfl) q16 _
                                                                         (Tropic.spot_intro q4 q24 3 q16 23 rfl rfl) q6 _ (Tropic.spot_intro q4 q24 0 q6 23 rfl rfl) (@Tropic.Op.subRow q4 q6 q16)))
                                                                       have q71 := fun (q69 : ¬Tropic.Good q4 true false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q4 true true q16) (Tropic.Op.ltNot q4 q12 q16) (HB.ell_pos (Slot.I s))
                                                                         (Tropic.Step.sign_cover _ _ q69)
                                                                       have q72 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (Tropic.spot_intro q4 q24 3 q16 23 rfl rfl) (Classical.byContradiction q71)
                                                                       have q76 := fun (q74 : Tropic.Good q4 true true q22) => @Iff.mp (q16 < 1) _ (Tropic.Op.ltNot q4 q16 q6) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q6 q16) q74)
                                                                       have q78 := fun (q66 : ¬Tropic.Cmp q4 q8 q22 q6) => have q68 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q24 0 q6 23 rfl rfl) q66 :);
                                                                         have q73 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q68 (Tropic.Pack.spot (Nat.pow 23 3)) q72 :);
                                                                         (Tropic.Lin.finish q4 q24 true q22 true (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.spot_intro q4 q24 9 q22 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))))
                                                                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Lin.plus _ _ _ _ _ q67 _ q73) 0
                                                                            (@Tropic.checked q4 q24 _ 23 rfl rfl) q76 :)
                                                                       have q82 := fun (q79 : Tropic.Good q4 false false q22) => have q80 := (@Iff.mpr _ (Tropic.Good q4 true true q22) (Tropic.Op.leSub q4 q6 q16)
                                                                         (Tropic.Step.of_zero _ _ true q79) :); (@Iff.mp (q16 < 1) _ (Tropic.Op.ltNot q4 q16 q6) (Slot.ell_lt s) q80 :)
                                                                       have q83 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q24 9 q22 23 rfl rfl) _ _ (Tropic.spot_intro q4 q24 0 q6 23 rfl rfl) (Classical.byContradiction q78) q82
                                                                         (Tropic.Mag.twoMark q4 q5)
                                                                       have q86 := fun (q65 : Tropic.Cmp q4 q8 q2 q22) => have q84 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q24 1 q2 23 rfl rfl) _ _
                                                                         (Tropic.spot_intro q4 q24 9 q22 23 rfl rfl) q65 (Tropic.Step.cmp_z _ _ _ _ q7) (Tropic.Mag.twoMark q4 q5) :); have q85 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                         (Tropic.spot_intro q4 q24 0 q6 23 rfl rfl) _ _ (Tropic.spot_intro q4 q24 1 q2 23 rfl rfl) q7 q10 _ (Tropic.Mag.plus _ _ _ _ q83 _ q84)
                                                                         (@Tropic.checked q4 q24 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q85 :)
                                                                       have q87 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q24 9 q22 23 rfl rfl) q86
                                                                       have q91 := fun (q57 : ¬Tropic.Cmp q4 q8 q2 q21) => have q88 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q24 8 q21 23 rfl rfl) q57 :);
                                                                         have q89 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) q87 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) q88 :);
                                                                         (Tropic.Lin.finish q4 q24 false q2 true (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.spot_intro q4 q24 1 q2 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                            (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                            (Nat.pow 23 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap
                                                                            (Tropic.Pack.spot (Nat.pow 23 8))))) (Tropic.Lin.plus _ _ _ _ _ q64 _ q89) 0 (@Tropic.checked q4 q24 _ 23 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q7) :)
                                                                       have q92 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q24 1 q2 23 rfl rfl) _ _ (Tropic.spot_intro q4 q24 8 q21 23 rfl rfl) (Classical.byContradiction q91)
                                                                         (Tropic.Step.cmp_z _ _ _ _ q7) (Tropic.Mag.twoMark q4 q5)
                                                                       have q94 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q24 _ (@Tropic.Lin.radd q4 q24 q22 _ (Tropic.spot_intro q4 q24 9 q22 23 rfl rfl) q16 _
                                                                         (Tropic.spot_intro q4 q24 3 q16 23 rfl rfl) q6 _ (Tropic.spot_intro q4 q24 0 q6 23 rfl rfl) (@Tropic.Op.subRow q4 q6 q16))) _ (@Tropic.Lin.rzNeg q4 q24 _
                                                                         (@Tropic.Lin.radd q4 q24 q21 _ (Tropic.spot_intro q4 q24 8 q21 23 rfl rfl) q6 _ (Tropic.spot_intro q4 q24 0 q6 23 rfl rfl) q2 _
                                                                         (Tropic.spot_intro q4 q24 1 q2 23 rfl rfl) (@Tropic.Op.subRow q4 q2 q6)))
                                                                       have q95 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q24 _ _ (@Tropic.spot_intro q4 q24 14 _ 23 rfl rfl) q19 _ (Tropic.spot_intro q4 q24 4 q19 23 rfl rfl) q2 _
                                                                         (Tropic.spot_intro q4 q24 1 q2 23 rfl rfl) (@Tropic.Op.subRow q4 q2 q19)) _ q94
                                                                       have q96 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (Tropic.spot_intro q4 q24 3 q16 23 rfl rfl) (Classical.byContradiction q71)
                                                                       have q97 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q21 _ q95) (Tropic.Pack.spot (Nat.pow 23 3)) q96
                                                                       have q104 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (Tropic.spot_intro q4 q24 9 q22 23 rfl rfl) (Classical.byContradiction q39)
                                                                       have q109 := fun (q107 : Tropic.Good q4 true true q21) => @Iff.mp (1 < q2) _ (Tropic.Op.ltNot q4 q6 q2) (@And.left _ _ (@gaps_floorWide z)) (@Iff.mpr _ _
                                                                         (@Tropic.Op.leSub q4 q2 q6) q107)
                                                                       have q115 := fun (q112 : Tropic.Good q4 false false q21) => have q113 := (@Iff.mpr _ (Tropic.Good q4 true true q21) (Tropic.Op.leSub q4 q2 q6)
                                                                         (Tropic.Step.of_zero _ _ true q112) :); (@Iff.mp (1 < q2) _ (Tropic.Op.ltNot q4 q6 q2) (And.left (gaps_floorWide z)) q113 :)
                                                                       have q119 := Tropic.spot_intro q4 q24 15 (Tropic.Op.sub q4 (Slot.t s) q5) 23 rfl rfl
                                                                       have q120 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (Slot.t s) q5)) (Tropic.Op.leSub q4 (Slot.t s) q5) (And.right (@And.right _ _ hs))
                                                                       have q121 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ q119 q120
                                                                       have q125 := fun (q117 : ¬Tropic.Promo q4 true (Slot.t s) q5) => have q118 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q24 6 q5 23 rfl rfl) q117 :);
                                                                         have q122 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) q118 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15))) q121 :);
                                                                         have q123 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q24 _ _ _ (@Tropic.Lin.radd q4 q24 _ _ (@Tropic.spot_intro q4 q24 15 _ 23 rfl rfl) q5 _
                                                                         (Tropic.spot_intro q4 q24 6 q5 23 rfl rfl) _ _ (Tropic.spot_intro q4 q24 2 (Slot.t s) 23 rfl rfl) (@Tropic.Op.subRow q4 _ q5))) _ q122 :);
                                                                         (Tropic.Lin.finish q4 q24 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q4 q24 2 (Slot.t s) 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 15)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus
                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15))))) q123 0 (@Tropic.checked q4 q24 _ 23 rfl rfl)
                                                                            (@Iff.mp _ _ (Tropic.Op.ltNot q4 q12 (Slot.t s)) (Slot.t_pos s)) :)
                                                                       have q126 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q125)
                                                                       have q127 := Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q4 q24 2 (Slot.t s) 23 rfl rfl) _ _ (Tropic.spot_intro q4 q24 6 q5 23 rfl rfl) q126 q14
                                                                         (Tropic.Mag.twoMark q4 q5)
                                                                       have q130 := fun (q1 : ¬Slot.mu s < q2) => have q101 := (fun (q99 : ¬Tropic.Op.le q4 q2 q19) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q4 q19 q2) q99) :);
                                                                         have q102 := (@Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 q2 q19)) (Tropic.Op.leSub q4 q2 q19) (Classical.byContradiction q101) :);
                                                                         have q103 := (Tropic.Lin.ofGood _ _ _ q21 _ _ _ (@Tropic.spot_intro q4 q24 14 _ 23 rfl rfl) q102 :); have q105 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                         (Tropic.Pack.spot (Nat.pow 23 14))) q103 (Tropic.Pack.spot (Nat.pow 23 9)) q104 :); have q111 := (fun (q93 : ¬Tropic.Cmp q4 q8 q21 q19) =>
                                                                         have q98 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q24 4 q19 23 rfl rfl) q93 :); have q106 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                         (Tropic.Pack.spot (Nat.pow 23 4))) q98 _ q105 :); (Tropic.Lin.finish q4 q24 true q21 true (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.spot_intro q4 q24 8 q21 23 rfl rfl)
                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 14)) (Tropic.Pack.spot (Nat.pow 23 4)))
                                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9))
                                                                         (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                         (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))))) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.plus
                                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Pack.spot (Nat.pow 23 9)))))
                                                                         (Tropic.Lin.plus _ _ _ _ _ q97 _ q106) 0 (@Tropic.checked q4 q24 _ 23 rfl rfl) q109 :) :); have q116 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                         (Tropic.spot_intro q4 q24 8 q21 23 rfl rfl) _ _ (Tropic.spot_intro q4 q24 4 q19 23 rfl rfl) (Classical.byContradiction q111) q115 (Tropic.Mag.twoMark q4 q5) :);
                                                                         have q128 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q56 _ q92) _ (Tropic.Mag.plus _ _ _ _ q116 _ q127) :); have q129 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                         (@Tropic.spot_intro _ _ 0 _ 23 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q2 23 rfl rfl) q7 q10 _ (Tropic.Mag.plus _ _ _ _ q55 _ q128)
                                                                         (@Tropic.checked q4 q24 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q129 :)
                                                                       exact Classical.byContradiction q130)

theorem Wide.width {x} (hw : z.Wide x) : z.Width x := hw.1

theorem width_zero (z : Params) : z.Width 0 := by (set_option backward.isDefEq.respectTransparency false in
                                                   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                   let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                   have q4 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q3)
                                                   have q6 := fun (q5 : ¬Tropic.Cmp q3 (Scale.v (d z)) (Tropic.Step.zero q3) (Tropic.Step.one q3)) => Tropic.Step.cmp_z _ _ _ _ q5 rfl
                                                   have q7 := @And.intro (@LE.le (Obj.El (fixed ℝ)) _ 0 0) (Scale.Mod (d z) 0) (Tropic.Step.of_zero _ _ true q4) (Classical.byContradiction q6)
                                                   exact Classical.byContradiction (fun (q1 : ¬Width z 0) => q1 q7))

/-- Slot order is a power of two. -/
def Dyad (z : Params) (s : Slot) :=
  ∃ k : ℕˢ, s.m z.n = 2 ^ k

end Params
end OAI.NumberTheory.RankCircuits.Square
