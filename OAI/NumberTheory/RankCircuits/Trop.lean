-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Trop.Tactic

public section

namespace OAI.NumberTheory.RankCircuits.Growth

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {g x y z w : K}

theorem AlmostLE.of_le (h : x ≤ y) : x ≤ₐ[g] y := by (set_option backward.isDefEq.respectTransparency false in
                                                      rename_i qi1 qi2 qi3
                                                      let q2 : Tropic.Kit := { K := K, field := qi1, order := qi2, strict := qi3 }
                                                      let q3 := max (x - y) 0
                                                      let q4 := Tropic.Op.sub q2 q3 (Tropic.Step.zero q2)
                                                      let q5 : (Tropic.Basis q2) := { base := 11, env := Tropic.fork q2 1 (Tropic.fork q2 0 (fun h => Tropic.Op.sub q2 q3 (x - y)) fun h => x - y) (Tropic.fork q2 2 (fun h => q3)
                                                        (Tropic.fork q2 3 (fun h => q4) fun h => Tropic.Step.zero q2)) }
                                                      have q6 := Tropic.spot_intro q2 q5 0 (Tropic.Op.sub q2 q3 (x - y)) 11 rfl rfl
                                                      have q7 := Tropic.Lin.radd _ _ _ _ q6 _ _ (Tropic.spot_intro q2 q5 1 (x - y) 11 rfl rfl) _ _ (Tropic.spot_intro q2 q5 2 q3 11 rfl rfl) (Tropic.Op.subRow q2 q3 (x - y))
                                                      have q8 := Tropic.spot_intro q2 q5 4 (Tropic.Step.zero q2) 11 rfl rfl
                                                      have q9 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q2 q5 3 q4 11 rfl rfl) _ _ q8 _ _ (Tropic.spot_intro q2 q5 2 q3 11 rfl rfl) (Tropic.Op.subRow q2 q3 (Tropic.Step.zero q2))
                                                      have q10 := Tropic.Lin.rzPlus _ _ _ q7 _ (Tropic.Lin.rzNeg _ _ _ q9)
                                                      have q11 := Tropic.Step.of_zero _ _ false (@Eq.refl K (Tropic.Step.zero q2))
                                                      have q12 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q10) (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q8 q11)
                                                      have q13 := @Iff.mp _ (Tropic.Good q2 true true (x - y)) (Tropic.Op.leSub q2 x y) h
                                                      have q14 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ (Tropic.spot_intro q2 q5 1 (x - y) 11 rfl rfl) q13
                                                      have q21 := fun (q19 : Tropic.Good q2 false false (Tropic.Step.one q2)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q19)
                                                      have q26 := Tropic.checked q2 q5 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot
                                                        (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.swap
                                                        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 2)) 1))) 11 rfl rfl
                                                      have q38 := fun (q1 : ¬AlmostLE g x y) => have q18 := (fun (q17 : ¬Tropic.Cmp q2 g (Tropic.Step.one q2) q3) => q1 (@Iff.mpr _ _ (@Iff.refl _) q17) :);
                                                        have q22 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q18) q21 :); have q28 := (fun (q16 : ¬Tropic.Cmp q2 (Tropic.Step.two q2) q3 q4) =>
                                                        have q23 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q2 q5 3 q4 11 rfl rfl) q16 :); have q24 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 4))
                                                        (Tropic.Lin.ofGood _ _ false q3 false _ _ q8 rfl) (Tropic.Pack.spot (Nat.pow 11 3)) q23 :); have q25 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q2 q5 _ q3 _
                                                        (Tropic.Lin.rzNeg _ _ _ q9)) _ q24 :); (Tropic.Lin.finish q2 q5 false q3 false (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q2 q5 2 q3 11 rfl rfl) (Tropic.Pack.plus
                                                        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))
                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3)))) q25 0 q26 q22 :) :); have q30 := (fun (q15 : ¬Tropic.Good q2 false false (Tropic.Op.sub q2 q3
                                                        (x - y))) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28) q22 (Tropic.Op.maxComp _ _ (Tropic.Step.zero q2) q15) :); have q31 := (Tropic.Step.of_zero _ _ true
                                                        (Classical.byContradiction q30) :); have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q14 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))
                                                        (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q6 q31) :); have q36 := (fun (q33 : Tropic.Good q2 true true q4) => have q34 := (Tropic.Step.sign_zero _ q4 (Tropic.Op.maxY q2 (x - y)
                                                        (Tropic.Step.zero q2)) q33 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28) q22 q34 :) :);
                                                        (Tropic.Lin.finish q2 q5 true q4 true (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro _ _ 3 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.spot (Nat.pow 11 4)))
                                                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Lin.plus _ _ _ _ _ q12 _ q32) 0
                                                           (@Tropic.checked q2 q5 _ 11 rfl rfl) q36 :)
                                                      exact Classical.byContradiction q38)

theorem AlmostLE.refl (x : K) : x ≤ₐ[g] x := .of_le le_rfl

theorem AlmostLE.trans (h : x ≤ₐ[g] y) (j : y ≤ₐ[g] z) : x ≤ₐ[g] z := by (set_option backward.isDefEq.respectTransparency false in
                                                                          rename_i qi1 qi2 qi3
                                                                          let q3 : Tropic.Kit := { K := K, field := qi1, order := qi2, strict := qi3 }
                                                                          let q4 := max (x - z) 0
                                                                          let q5 := Tropic.Op.sub q3 q4 (Tropic.Step.zero q3)
                                                                          let q6 : (Tropic.Basis q3) := { base := 29, env := Tropic.fork q3 6 (Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => max (y - z) 0) (Tropic.fork q3 1 (fun h =>
                                                                                                            Tropic.Step.one q3) fun h => q4)) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => q5) fun h => x - z) (Tropic.fork q3 5 (fun h => z)
                                                                                                            fun h => x))) (Tropic.fork q3 10 (Tropic.fork q3 8 (Tropic.fork q3 7 (fun h => Tropic.Op.sub q3 q4 (x - z)) fun h =>
                                                                            Tropic.Step.zero q3) (Tropic.fork q3 9 (fun h => x - y) fun h => y)) (Tropic.fork q3 12 (Tropic.fork q3 11 (fun h => Tropic.Op.sub q3 (max (x - y) 0) (x - y))
                                                                            fun h => max (x - y) 0) (Tropic.fork q3 13 (fun h => y - z) fun h => Tropic.Op.sub q3 (max (y - z) 0) (y - z)))) }
                                                                          have q7 := Tropic.spot_intro q3 q6 7 (Tropic.Op.sub q3 q4 (x - z)) 29 rfl rfl
                                                                          have q8 := Tropic.Lin.radd _ _ _ _ q7 _ _ (Tropic.spot_intro q3 q6 4 (x - z) 29 rfl rfl) _ _ (Tropic.spot_intro q3 q6 2 q4 29 rfl rfl) (Tropic.Op.subRow q3 q4
                                                                            (x - z))
                                                                          have q9 := Tropic.spot_intro q3 q6 8 (Tropic.Step.zero q3) 29 rfl rfl
                                                                          have q10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q6 3 q5 29 rfl rfl) _ _ q9 _ _ (Tropic.spot_intro q3 q6 2 q4 29 rfl rfl) (Tropic.Op.subRow q3 q4
                                                                            (Tropic.Step.zero q3))
                                                                          have q11 := Tropic.Lin.rzPlus _ _ _ q8 _ (Tropic.Lin.rzNeg _ _ _ q10)
                                                                          have q12 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 _ _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 4 _ 29 rfl rfl) z _
                                                                            (@Tropic.spot_intro q3 _ 5 z 29 rfl rfl) x _ (@Tropic.spot_intro q3 _ 6 x 29 rfl rfl) (@Tropic.Op.subRow q3 x z))) _ q11
                                                                          have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q6 9 (x - y) 29 rfl rfl) _ _ (Tropic.spot_intro q3 q6 10 y 29 rfl rfl) _ _
                                                                            (Tropic.spot_intro q3 q6 6 x 29 rfl rfl) (Tropic.Op.subRow q3 x y)
                                                                          have q14 := Tropic.Lin.rzPlus _ _ _ q13 _ (@Tropic.Lin.rzNeg q3 q6 _ (@Tropic.Lin.radd q3 q6 _ _ (@Tropic.spot_intro q3 q6 11 _ 29 rfl rfl) _ _
                                                                            (Tropic.spot_intro q3 q6 9 (x - y) 29 rfl rfl) _ _ (@Tropic.spot_intro q3 q6 12 _ 29 rfl rfl) (@Tropic.Op.subRow q3 _ _)))
                                                                          have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q6 13 (y - z) 29 rfl rfl) _ _ (Tropic.spot_intro q3 q6 5 z 29 rfl rfl) _ _
                                                                            (Tropic.spot_intro q3 q6 10 y 29 rfl rfl) (Tropic.Op.subRow q3 y z)
                                                                          have q16 := Tropic.Lin.rzPlus _ _ _ q15 _ (@Tropic.Lin.rzNeg q3 q6 _ (@Tropic.Lin.radd q3 q6 _ _ (@Tropic.spot_intro q3 q6 14 _ 29 rfl rfl) _ _
                                                                            (Tropic.spot_intro q3 q6 13 (y - z) 29 rfl rfl) _ _ (@Tropic.spot_intro q3 q6 0 _ 29 rfl rfl) (@Tropic.Op.subRow q3 _ _)))
                                                                          have q17 := Tropic.Lin.rzPlus _ _ _ q12 _ (Tropic.Lin.rzPlus _ _ _ q14 _ q16)
                                                                          have q18 := Tropic.Step.of_zero _ _ false (@Eq.refl K (Tropic.Step.zero q3))
                                                                          have q23 := @Iff.mp _ (¬Tropic.Cmp q3 g (Tropic.Step.one q3) (max (y - z) 0)) (@Iff.refl _) j
                                                                          have q28 := Tropic.checked q3 q6 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3))
                                                                            (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot
                                                                            (Nat.pow 29 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 2)) 1))) 29 rfl rfl
                                                                          have q36 := Tropic.spot_intro q3 q6 12 (max (x - y) 0) 29 rfl rfl
                                                                          have q38 := Tropic.spot_intro q3 q6 1 (Tropic.Step.one q3) 29 rfl rfl
                                                                          have q45 := Tropic.Lin.ofGood _ _ true q5 false _ _ (@Tropic.spot_intro q3 q6 11 _ 29 rfl rfl) (Tropic.Op.maxX q3 (x - y) (Tropic.Step.zero q3))
                                                                          have q47 := Tropic.spot_intro q3 q6 0 (max (y - z) 0) 29 rfl rfl
                                                                          have q48 := Tropic.Lin.ofGood _ _ true q5 false _ _ (@Tropic.spot_intro q3 q6 14 _ 29 rfl rfl) (Tropic.Op.maxX q3 (y - z) (Tropic.Step.zero q3))
                                                                          have q60 := Tropic.checked q3 q6 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))))
                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                            (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.swap
                                                                            (Tropic.Pack.spot (Nat.pow 29 3))))))) 29 rfl rfl
                                                                          have q62 := fun (q1 : ¬AlmostLE g x z) => have q22 := (fun (q21 : ¬Tropic.Cmp q3 g (Tropic.Step.one q3) q4) => q1 (@Iff.mpr _ _ (@Iff.refl _) q21) :);
                                                                            have q24 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q22) (Tropic.Step.cmp_z _ _ _ _ q23) :); have q30 := (fun (q20 : ¬Tropic.Cmp q3
                                                                            (Tropic.Step.two q3) q4 q5) => have q25 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q3 q6 3 q5 29 rfl rfl) q20 :);
                                                                            have q26 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Lin.ofGood _ _ false q4 false _ _ q9 rfl) (Tropic.Pack.spot (Nat.pow 29 3)) q25 :);
                                                                            have q27 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q3 q6 _ q4 _ (Tropic.Lin.rzNeg _ _ _ q10)) _ q26 :); (Tropic.Lin.finish q3 q6 false q4 false
                                                                            (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.spot_intro q3 q6 2 q4 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                            (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                            (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 3)))) q27 0 q28 q24 :) :); have q32 := (fun (q19 : ¬Tropic.Good q3 false false (Tropic.Op.sub q3 q4 (x - z))) =>
                                                                            Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30) q24 (Tropic.Op.maxComp _ _ (Tropic.Step.zero q3) q19) :); have q33 := (Tropic.Step.of_zero _ _ true
                                                                            (Classical.byContradiction q32) :); have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q9 q18)
                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q7 q33) :); have q35 := (Tropic.Lin.plus _ _ _ _ _
                                                                            (Tropic.Lin.ofZero _ _ true q5 _ q17) _ q34 :); have q39 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30) q24 :);
                                                                            have q41 := (Tropic.Mag.weak _ _ _ _ _ _ q38 _ _ (Tropic.spot_intro q3 q6 2 q4 29 rfl rfl) (Classical.byContradiction q22) (Tropic.Step.cmp_z _ _ _ _ q23)
                                                                            (Tropic.Mag.rootMark q3 g) :); have q44 := (fun (q37 : Tropic.Promo q3 true q5 (max (x - y) 0)) => have q40 := (Tropic.Step.cmp_link _ (Tropic.Step.two q3) _ _
                                                                            (Tropic.Step.promo_cmp _ _ _ _ q37) q39 :); have q42 := (Tropic.Mag.plus _ _ _ _ q41 _ (@Tropic.Mag.plus q3 q6 g _ (@Tropic.Mag.weak q3 q6 g _ q4 _
                                                                            (Tropic.spot_intro q3 q6 2 q4 29 rfl rfl) q5 _ (Tropic.spot_intro q3 q6 3 q5 29 rfl rfl) (Classical.byContradiction q30) q24 (@Tropic.Mag.twoMark q3 g)) _
                                                                            (@Tropic.Mag.weak q3 q6 g _ q5 _ (Tropic.spot_intro q3 q6 3 q5 29 rfl rfl) _ _ q36 (Tropic.Step.promo_cmp _ _ _ _ q37) q39 (@Tropic.Mag.twoMark q3 g))) :);
                                                                            have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ q36 _ _ q38 (@Iff.mp _ _ (@Iff.refl _) h) q40 _ q42 (@Tropic.checked q3 q6 _ 29 rfl rfl) :);
                                                                            (Tropic.Mag.finish _ _ q43 :) :); have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12)))
                                                                            (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q36 q44) (Tropic.Pack.spot (Nat.pow 29 11)) q45 :); have q54 := (fun (q51 : Tropic.Good q3 true true q5) =>
                                                                            have q52 := (Tropic.Step.sign_zero _ q5 (Tropic.Op.maxY q3 (x - z) (Tropic.Step.zero q3)) q51 :); (Tropic.Step.cmp_link _ _ _ _
                                                                            (Classical.byContradiction q30) q24 q52 :) :); have q56 := (fun (q2 : ¬Tropic.Promo q3 true q5 (max (y - z) 0)) => have q49 := (Tropic.Lin.plus _ _ _ _
                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q47 q2) (Tropic.Pack.spot (Nat.pow 29 14)) q48 :);
                                                                            have q50 := (Tropic.Lin.plus _ _ _ _ _ q35 _ (Tropic.Lin.plus _ _ _ _ _ q46 _ q49) :); (Tropic.Lin.finish q3 q6 true q5 true (Tropic.Pack.spot (Nat.pow 29 3))
                                                                            (@Tropic.spot_intro q3 _ 3 q5 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))))) (Tropic.Pack.plus
                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))
                                                                            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                            (Nat.pow 29 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.Pack.spot (Nat.pow 29 10)))
                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.Pack.spot
                                                                            (Nat.pow 29 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 13))
                                                                            (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                            (Nat.pow 29 14)) (Tropic.Pack.spot (Nat.pow 29 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8))
                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))) (Tropic.Pack.spot
                                                                            (Nat.pow 29 11))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.spot (Nat.pow 29 14))))) q50 0
                                                                            (@Tropic.checked q3 q6 _ 29 rfl rfl) q54 :) :); have q57 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q56) :); have q58 := (Tropic.Step.cmp_link _
                                                                            (Tropic.Step.two q3) _ _ q57 q39 :); have q59 := (Tropic.Mag.plus _ _ _ _ q41 _ (@Tropic.Mag.plus q3 q6 g _ (@Tropic.Mag.weak q3 q6 g _ q4 _
                                                                            (Tropic.spot_intro q3 q6 2 q4 29 rfl rfl) q5 _ (Tropic.spot_intro q3 q6 3 q5 29 rfl rfl) (Classical.byContradiction q30) q24 (@Tropic.Mag.twoMark q3 g)) _
                                                                            (@Tropic.Mag.weak q3 q6 g _ q5 _ (Tropic.spot_intro q3 q6 3 q5 29 rfl rfl) _ _ q47 q57 q39 (@Tropic.Mag.twoMark q3 g))) :);
                                                                            have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _ q47 _ _ q38 q23 q58 _ q59 q60 :); (Tropic.Mag.finish _ _ q61 :)
                                                                          exact Classical.byContradiction q62)

theorem AlmostLE.antisymm (h : x ≤ₐ[g] y) (j : y ≤ₐ[g] x) : x =ₐ[g] y := by (set_option backward.isDefEq.respectTransparency false in
                                                                             rename_i qi1 qi2 qi3
                                                                             let q3 : Tropic.Kit := { K := K, field := qi1, order := qi2, strict := qi3 }
                                                                             let q4 := max (y - x) 0
                                                                             let q5 := Tropic.Op.sub q3 q4 (y - x)
                                                                             let q6 := x - y
                                                                             let q7 : (Tropic.Basis q3) := { base := 21, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => max q6 0) fun h => Tropic.Step.one q3)
                                                                                                               (Tropic.fork q3 2 (fun h => q6) (Tropic.fork q3 3 (fun h => q5) fun h => y))) (Tropic.fork q3 7 (Tropic.fork q3 5 (fun h => x)
                                                                               (Tropic.fork q3 6 (fun h => Tropic.Op.sub q3 (max q6 0) q6) fun h => y - x)) (Tropic.fork q3 8 (fun h => q4) (Tropic.fork q3 9 (fun h => Tropic.Op.sub q3 q4
                                                                               (Tropic.Step.zero q3)) fun h => Tropic.Step.zero q3))) }
                                                                             have q8 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q7 2 q6 21 rfl rfl) _ _ (Tropic.spot_intro q3 q7 4 y 21 rfl rfl) _ _
                                                                               (Tropic.spot_intro q3 q7 5 x 21 rfl rfl) (Tropic.Op.subRow q3 x y)
                                                                             have q9 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 q7 _ _ (@Tropic.spot_intro q3 q7 6 _ 21 rfl rfl) q6 _ (Tropic.spot_intro q3 q7 2 q6 21 rfl rfl) _ _
                                                                               (@Tropic.spot_intro q3 q7 0 _ 21 rfl rfl) (@Tropic.Op.subRow q3 _ q6))
                                                                             have q10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q7 7 (y - x) 21 rfl rfl) _ _ (Tropic.spot_intro q3 q7 5 x 21 rfl rfl) _ _
                                                                               (Tropic.spot_intro q3 q7 4 y 21 rfl rfl) (Tropic.Op.subRow q3 y x)
                                                                             have q11 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q7 _ (@Tropic.Lin.radd q3 q7 q5 _ (@Tropic.spot_intro q3 q7 3 q5 21 rfl rfl) _ _
                                                                               (Tropic.spot_intro q3 q7 7 (y - x) 21 rfl rfl) q4 _ (@Tropic.spot_intro q3 q7 8 q4 21 rfl rfl) (@Tropic.Op.subRow q3 q4 _))) _ (@Tropic.Lin.radd q3 q7 _ _
                                                                               (@Tropic.spot_intro q3 q7 9 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q3 q7 10 _ 21 rfl rfl) q4 _ (@Tropic.spot_intro q3 q7 8 q4 21 rfl rfl)
                                                                               (@Tropic.Op.subRow q3 q4 _))
                                                                             have q12 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q8 _ q9) _ (Tropic.Lin.rzPlus _ _ _ q10 _ q11)
                                                                             have q13 := Tropic.spot_intro q3 q7 10 (Tropic.Step.zero q3) 21 rfl rfl
                                                                             have q14 := Tropic.Step.of_zero _ _ true (@Eq.refl K (Tropic.Step.zero q3))
                                                                             have q15 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q12) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10)))
                                                                               (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q13 q14)
                                                                             have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q7 _ q8) _ (@Tropic.Lin.rzPlus q3 q7 _ (@Tropic.Lin.rzNeg q3 q7 _ q10) _ (@Tropic.Lin.radd q3 q7 q5 _
                                                                               (@Tropic.spot_intro q3 q7 3 q5 21 rfl rfl) _ _ (Tropic.spot_intro q3 q7 7 (y - x) 21 rfl rfl) q4 _ (@Tropic.spot_intro q3 q7 8 q4 21 rfl rfl)
                                                                               (@Tropic.Op.subRow q3 q4 _)))
                                                                             have q20 := Tropic.spot_intro q3 q7 1 (Tropic.Step.one q3) 21 rfl rfl
                                                                             have q23 := @Iff.mp _ (¬Tropic.Cmp q3 g (Tropic.Step.one q3) q4) (@Iff.refl _) j
                                                                             have q36 := Tropic.Lin.ofGood _ _ true q5 false _ _ (@Tropic.spot_intro q3 q7 6 _ 21 rfl rfl) (Tropic.Op.maxX q3 q6 (Tropic.Step.zero q3))
                                                                             have q49 := @Iff.mp _ (¬Tropic.Cmp q3 g (Tropic.Step.one q3) (max q6 0)) (@Iff.refl _) h
                                                                             have q50 := Tropic.checked q3 q7 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))))
                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                               (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.swap
                                                                               (Tropic.Pack.spot (Nat.pow 21 3))))))) 21 rfl rfl
                                                                             have q52 := fun (q1 : ¬AlmostEq g x y) => have q22 := (fun (q21 : ¬Tropic.Cmp q3 g (Tropic.Step.one q3) q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q21) :);
                                                                               have q24 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q22) (Tropic.Step.cmp_z _ _ _ _ q23) :); have q26 := (fun (q19 : Tropic.Cmp q3
                                                                               (Tropic.Step.two q3) q6 q4) => have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q7 8 q4 21 rfl rfl) _ _ q20 (@Iff.mp _ _ (@Iff.refl _) j)
                                                                               (Tropic.Step.cmp_link _ _ _ _ q19 q24) _ (@Tropic.Mag.plus q3 q7 g _ (@Tropic.Mag.weak q3 q7 g g _ _ q20 q6 _ (Tropic.spot_intro q3 q7 2 q6 21 rfl rfl)
                                                                               (Classical.byContradiction q22) (Tropic.Step.cmp_z _ _ _ _ q23) (@Tropic.Mag.rootMark q3 g)) _ (@Tropic.Mag.weak q3 q7 g _ q6 _
                                                                               (Tropic.spot_intro q3 q7 2 q6 21 rfl rfl) q4 _ (Tropic.spot_intro q3 q7 8 q4 21 rfl rfl) q19 q24 (@Tropic.Mag.twoMark q3 g)))
                                                                               (@Tropic.checked q3 q7 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q25 :) :); have q27 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                               (Tropic.spot_intro q3 q7 8 q4 21 rfl rfl) q26 :); have q32 := (fun (q17 : ¬Tropic.Cmp q3 (Tropic.Step.two q3) q6 q5) =>
                                                                               have q28 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q3 q7 3 q5 21 rfl rfl) q17 :); have q29 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                               (Nat.pow 21 8)) q27 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))) q28 :); have q30 := (Tropic.Lin.plus _ _ _ _ _
                                                                               (Tropic.Lin.ofZero _ _ false q6 _ q18) _ q29 :); (Tropic.Lin.finish q3 q7 false q6 true (Tropic.Pack.spot (Nat.pow 21 2))
                                                                               (Tropic.spot_intro q3 q7 2 q6 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                               (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.plus
                                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8)))))) (Tropic.Pack.plus
                                                                               (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))))) q30 0 (@Tropic.checked q3 q7 _ 21 rfl rfl) q24 :) :);
                                                                               have q33 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q32) q24 :); have q34 := (Tropic.Step.of_zero _ (Tropic.Op.sub q3 q4
                                                                               (Tropic.Step.zero q3)) true (Tropic.Op.maxComp _ _ (Tropic.Step.zero q3) q33) :); have q35 := (Tropic.Lin.ofGood _ _ _ q5 _ _ _
                                                                               (@Tropic.spot_intro q3 q7 9 _ 21 rfl rfl) q34 :); have q37 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 6)) q36 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                               (Nat.pow 21 9))) q35 :); have q42 := (fun (q39 : Tropic.Good q3 true true q5) => have q40 := (Tropic.Step.sign_zero _ q5 (Tropic.Op.maxX q3 (y - x)
                                                                               (Tropic.Step.zero q3)) q39 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q32) q24 q40 :) :); have q44 := (fun (q2 : ¬Tropic.Promo q3 true q5
                                                                               (max q6 0)) => have q16 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q3 q7 0 (max q6 0) 21 rfl rfl) q2 :); have q38 := (Tropic.Lin.plus _ _ _ _
                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) q16 _ q37 :); (Tropic.Lin.finish q3 q7 true q5 true (Tropic.Pack.spot (Nat.pow 21 3))
                                                                               (@Tropic.spot_intro q3 _ 3 q5 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                               (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.spot (Nat.pow 21 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))))) (Tropic.Pack.plus
                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))
                                                                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap
                                                                               (Tropic.Pack.spot (Nat.pow 21 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 10))) (Tropic.Pack.swap
                                                                               (Tropic.Pack.spot (Nat.pow 21 8))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                               (Nat.pow 21 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))))))
                                                                               (Tropic.Lin.plus _ _ _ _ _ q15 _ q38) 0 (@Tropic.checked q3 q7 _ 21 rfl rfl) q42 :) :); have q45 := (Tropic.Step.promo_cmp _ _ _ _
                                                                               (Classical.byContradiction q44) :); have q46 := (Tropic.Step.cmp_link _ (Tropic.Step.two q3) _ _ q45 q33 :); have q47 := (Tropic.Mag.weak _ _ _ _ _ _ q20 _ _
                                                                               (Tropic.spot_intro q3 q7 2 q6 21 rfl rfl) (Classical.byContradiction q22) (Tropic.Step.cmp_z _ _ _ _ q23) (Tropic.Mag.rootMark q3 g) :);
                                                                               have q48 := (Tropic.Mag.plus _ _ _ _ q47 _ (@Tropic.Mag.plus q3 q7 g _ (@Tropic.Mag.weak q3 q7 g _ q6 _ (Tropic.spot_intro q3 q7 2 q6 21 rfl rfl) q5 _
                                                                               (Tropic.spot_intro q3 q7 3 q5 21 rfl rfl) (Classical.byContradiction q32) q24 (@Tropic.Mag.twoMark q3 g)) _ (@Tropic.Mag.weak q3 q7 g _ q5 _
                                                                               (Tropic.spot_intro q3 q7 3 q5 21 rfl rfl) _ _ (Tropic.spot_intro q3 q7 0 (max q6 0) 21 rfl rfl) q45 q33 (@Tropic.Mag.twoMark q3 g))) :);
                                                                               have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q7 0 (max q6 0) 21 rfl rfl) _ _ q20 q49 q46 _ q48 q50 :); (Tropic.Mag.finish _ _ q51 :)
                                                                             exact Classical.byContradiction q52)

theorem AlmostEq.refl (x : K) : x =ₐ[g] x :=
  AlmostLE.antisymm (.refl x) (.refl x)

theorem AlmostEq.symm (h : x =ₐ[g] y) : y =ₐ[g] x := by (set_option backward.isDefEq.respectTransparency false in
                                                         rename_i qi1 qi2 qi3
                                                         let q3 : Tropic.Kit := { K := K, field := qi1, order := qi2, strict := qi3 }
                                                         have q4 := Tropic.spot_intro q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => x - y) fun h => Tropic.Step.one q3) (Tropic.fork q3 2 (fun h => y - x)
                                                           (Tropic.fork q3 3 (fun h => x) fun h => y)) }) 2 (y - x) 9 rfl rfl
                                                         have q5 := Tropic.spot_intro q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => x - y) fun h => Tropic.Step.one q3) (Tropic.fork q3 2 (fun h => y - x)
                                                           (Tropic.fork q3 3 (fun h => x) fun h => y)) }) 3 x 9 rfl rfl
                                                         have q6 := Tropic.spot_intro q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => x - y) fun h => Tropic.Step.one q3) (Tropic.fork q3 2 (fun h => y - x)
                                                           (Tropic.fork q3 3 (fun h => x) fun h => y)) }) 4 y 9 rfl rfl
                                                         have q7 := Tropic.Lin.radd _ _ _ _ q4 _ _ q5 _ _ q6 (Tropic.Op.subRow q3 y x)
                                                         have q8 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 0 _ 9 rfl rfl) y _ q6 x _ q5 (@Tropic.Op.subRow q3 x y))
                                                         have q9 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q7) _ q8
                                                         have q10 := Tropic.spot_intro q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => x - y) fun h => Tropic.Step.one q3) (Tropic.fork q3 2 (fun h => y - x)
                                                           (Tropic.fork q3 3 (fun h => x) fun h => y)) }) 0 (x - y) 9 rfl rfl
                                                         have q14 := @Iff.mp _ (¬Tropic.Cmp q3 g (Tropic.Step.one q3) (x - y)) (Iff.refl (¬Grow g 1 (x - y))) h
                                                         have q19 := Tropic.spot_intro q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => x - y) fun h => Tropic.Step.one q3) (Tropic.fork q3 2 (fun h => y - x)
                                                           (Tropic.fork q3 3 (fun h => x) fun h => y)) }) 1 (Tropic.Step.one q3) 9 rfl rfl
                                                         have q21 := Tropic.checked q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => x - y) fun h => Tropic.Step.one q3) (Tropic.fork q3 2 (fun h => y - x)
                                                           (Tropic.fork q3 3 (fun h => x) fun h => y)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))
                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0))
                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))))) 9 rfl rfl
                                                         have q23 := fun (q1 : ¬AlmostEq g y x) => have q13 := (fun (q12 : ¬Tropic.Cmp q3 g (Tropic.Step.one q3) (y - x)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q12) :);
                                                           have q15 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q13) (Tropic.Step.cmp_z _ _ _ _ q14) :); have q17 := (fun (q2 : ¬Tropic.Cmp q3 (Tropic.Step.two q3) (y - x)
                                                           (x - y)) => have q11 := (Tropic.Lin.plus q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => x - y) fun h => Tropic.Step.one q3) (Tropic.fork q3 2 (fun h => y - x)
                                                           (Tropic.fork q3 3 (fun h => x) fun h => y)) }) false (y - x) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2))
                                                           (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0))
                                                           (Tropic.Pack.spot (Nat.pow 9 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))))) (Tropic.Lin.ofZero _ _ false (y - x) _ q9) (Tropic.Pack.spot (Nat.pow 9 0))
                                                           (Tropic.Lin.ofSmall _ _ false _ false _ _ q10 q2) :); (Tropic.Lin.finish q3
                                                           ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => x - y) fun h => Tropic.Step.one q3) (Tropic.fork q3 2 (fun h => y - x) (Tropic.fork q3 3 (fun h => x) fun h =>
                                                           y)) }) false (y - x) true (Tropic.Pack.spot (Nat.pow 9 2)) (@Tropic.spot_intro q3 _ 2 _ 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))))) (Tropic.Pack.spot (Nat.pow 9 0))) q11 0
                                                           (@Tropic.checked q3 _ _ 9 rfl rfl) q15 :) :); have q18 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q17) q15 :); have q20 := (Tropic.Mag.plus _ _ _ _
                                                           (@Tropic.Mag.weak q3 _ g g _ _ q19 _ _ q4 (Classical.byContradiction q13) (Tropic.Step.cmp_z _ _ _ _ q14) (@Tropic.Mag.rootMark q3 g)) _ (@Tropic.Mag.weak q3 _ g _ _ _ q4 _ _ q10
                                                           (Classical.byContradiction q17) q15 (@Tropic.Mag.twoMark q3 g)) :); have q22 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ q19 q14 q18 _ q20 q21 :); (Tropic.Mag.finish _ _ q22 :)
                                                         exact Classical.byContradiction q23)

theorem AlmostEq.trans (h : x =ₐ[g] y) (j : y =ₐ[g] z) : x =ₐ[g] z := by (set_option backward.isDefEq.respectTransparency false in
                                                                          rename_i qi1 qi2 qi3
                                                                          let q3 : Tropic.Kit := { K := K, field := qi1, order := qi2, strict := qi3 }
                                                                          have q4 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => y - z) (Tropic.fork q3 1 (fun h => Tropic.Step.one q3) fun h =>
                                                                                                               x - z)) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => z) fun h => x) (Tropic.fork q3 5 (fun h => x - y) fun h => y)) }) 5
                                                                            (x - y) 13 rfl rfl
                                                                          have q5 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => y - z) (Tropic.fork q3 1 (fun h => Tropic.Step.one q3) fun h =>
                                                                                                               x - z)) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => z) fun h => x) (Tropic.fork q3 5 (fun h => x - y) fun h =>
                                                                            y)) }) 6 y 13 rfl rfl
                                                                          have q6 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => y - z) (Tropic.fork q3 1 (fun h => Tropic.Step.one q3) fun h =>
                                                                                                               x - z)) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => z) fun h => x) (Tropic.fork q3 5 (fun h => x - y) fun h =>
                                                                            y)) }) 4 x 13 rfl rfl
                                                                          have q7 := Tropic.Lin.radd _ _ _ _ q4 _ _ q5 _ _ q6 (Tropic.Op.subRow q3 x y)
                                                                          have q8 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 0 _ 13 rfl rfl) z _ (@Tropic.spot_intro q3 _ 3 z 13 rfl rfl) y _ q5
                                                                            (@Tropic.Op.subRow q3 y z))
                                                                          have q9 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q7) _ q8
                                                                          have q10 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 2 _ 13 rfl rfl) z _ (@Tropic.spot_intro q3 _ 3 z 13 rfl rfl) x _
                                                                            (@Tropic.spot_intro q3 _ 4 x 13 rfl rfl) (@Tropic.Op.subRow q3 x z)) _ q9
                                                                          have q14 := @Iff.mp _ (¬Tropic.Cmp q3 g (Tropic.Step.one q3) (y - z)) (Iff.refl (¬Grow g 1 (y - z))) j
                                                                          have q18 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => y - z) (Tropic.fork q3 1 (fun h => Tropic.Step.one q3) fun h =>
                                                                                                                x - z)) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => z) fun h => x) (Tropic.fork q3 5 (fun h => x - y) fun h => y)) }) 0
                                                                            (y - z) 13 rfl rfl
                                                                          have q24 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => y - z) (Tropic.fork q3 1 (fun h => Tropic.Step.one q3) fun h =>
                                                                                                                x - z)) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => z) fun h => x) (Tropic.fork q3 5 (fun h => x - y) fun h => y)) }) 1
                                                                            (Tropic.Step.one q3) 13 rfl rfl
                                                                          have q26 := Tropic.checked q3 ({ base := 13, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => y - z) (Tropic.fork q3 1 (fun h => Tropic.Step.one q3) fun h =>
                                                                                                             x - z)) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => z) fun h => x) (Tropic.fork q3 5 (fun h => x - y) fun h => y)) })
                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                            (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap
                                                                            (Tropic.Pack.spot (Nat.pow 13 2)))))) 13 rfl rfl
                                                                          have q28 := fun (q1 : ¬AlmostEq g x z) => have q13 := (fun (q12 : ¬Tropic.Cmp q3 g (Tropic.Step.one q3) (x - z)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q12) :);
                                                                            have q15 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q13) (Tropic.Step.cmp_z _ _ _ _ q14) :); have q17 := (fun (q11 : Tropic.Cmp q3
                                                                            (Tropic.Step.two q3) (x - z) (x - y)) => have q16 := (Tropic.Mag.forceOut _ _ _ _ _ _ q4 _ _ (@Tropic.spot_intro q3 _ 1 _ 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h)
                                                                            (Tropic.Step.cmp_link _ _ _ _ q11 q15) _ (@Tropic.Mag.plus q3 _ g _ (@Tropic.Mag.weak q3 _ g g _ _ (@Tropic.spot_intro q3 _ 1 _ 13 rfl rfl) _ _
                                                                            (@Tropic.spot_intro q3 _ 2 _ 13 rfl rfl) (Classical.byContradiction q13) (Tropic.Step.cmp_z _ _ _ _ q14) (@Tropic.Mag.rootMark q3 g)) _
                                                                            (@Tropic.Mag.weak q3 _ g _ _ _ (@Tropic.spot_intro q3 _ 2 _ 13 rfl rfl) _ _ q4 q11 q15 (@Tropic.Mag.twoMark q3 g))) (@Tropic.checked q3 _ _ 13 rfl rfl) :);
                                                                            (Tropic.Mag.finish _ _ q16 :) :); have q22 := (fun (q2 : ¬Tropic.Cmp q3 (Tropic.Step.two q3) (x - z) (y - z)) => have q19 := (Tropic.Lin.plus _ _ _ _
                                                                            (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q4 q17) (Tropic.Pack.spot (Nat.pow 13 0))
                                                                            (Tropic.Lin.ofSmall _ _ false _ false _ _ q18 q2) :); have q20 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false (x - z) _ q10) _ q19 :);
                                                                            (Tropic.Lin.finish q3 ({ base := 13, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => y - z) (Tropic.fork q3 1 (fun h => Tropic.Step.one q3) fun h => x - z))
                                                                                                       (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => z) fun h => x) (Tropic.fork q3 5 (fun h => x - y) fun h => y)) }) false (x - z) false
                                                                            (Tropic.Pack.spot (Nat.pow 13 2)) (@Tropic.spot_intro q3 _ 2 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                            (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.swap
                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6)))))))
                                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 0)))) q20 0 (@Tropic.checked q3 _ _ 13 rfl rfl) q15 :) :);
                                                                            have q23 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q22) q15 :); have q25 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q3 _ g g _ _ q24 _ _
                                                                            (@Tropic.spot_intro q3 _ 2 _ 13 rfl rfl) (Classical.byContradiction q13) (Tropic.Step.cmp_z _ _ _ _ q14) (@Tropic.Mag.rootMark q3 g)) _
                                                                            (@Tropic.Mag.weak q3 _ g _ _ _ (@Tropic.spot_intro q3 _ 2 _ 13 rfl rfl) _ _ q18 (Classical.byContradiction q22) q15 (@Tropic.Mag.twoMark q3 g)) :);
                                                                            have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ q24 q14 q23 _ q25 q26 :); (Tropic.Mag.finish _ _ q27 :)
                                                                          exact Classical.byContradiction q28)

theorem AlmostEq.le (h : x =ₐ[g] y) : x ≤ₐ[g] y := by (set_option backward.isDefEq.respectTransparency false in
                                                       rename_i qi1 qi2 qi3
                                                       let q3 : Tropic.Kit := { K := K, field := qi1, order := qi2, strict := qi3 }
                                                       let q4 := max (x - y) 0
                                                       let q5 := Tropic.Op.sub q3 q4 (Tropic.Step.zero q3)
                                                       let q6 : (Tropic.Basis q3) := { base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => x - y) (Tropic.fork q3 1 (fun h => Tropic.Step.one q3) fun h => q4)) (Tropic.fork q3 3
                                                         (fun h => q5) (Tropic.fork q3 4 (fun h => Tropic.Op.sub q3 q4 (x - y)) fun h => Tropic.Step.zero q3)) }
                                                       have q7 := Tropic.spot_intro q3 q6 4 (Tropic.Op.sub q3 q4 (x - y)) 11 rfl rfl
                                                       have q8 := Tropic.Lin.radd _ _ _ _ q7 _ _ (Tropic.spot_intro q3 q6 0 (x - y) 11 rfl rfl) _ _ (Tropic.spot_intro q3 q6 2 q4 11 rfl rfl) (Tropic.Op.subRow q3 q4 (x - y))
                                                       have q9 := Tropic.spot_intro q3 q6 5 (Tropic.Step.zero q3) 11 rfl rfl
                                                       have q10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q6 3 q5 11 rfl rfl) _ _ q9 _ _ (Tropic.spot_intro q3 q6 2 q4 11 rfl rfl) (Tropic.Op.subRow q3 q4 (Tropic.Step.zero q3))
                                                       have q11 := Tropic.Lin.rzPlus _ _ _ q8 _ (Tropic.Lin.rzNeg _ _ _ q10)
                                                       have q12 := Tropic.Step.of_zero _ _ false (@Eq.refl K (Tropic.Step.zero q3))
                                                       have q13 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q11) (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q9 q12)
                                                       have q19 := @Iff.mp _ (¬Tropic.Cmp q3 g (Tropic.Step.one q3) (x - y)) (Iff.refl (¬Grow g 1 (x - y))) h
                                                       have q24 := Tropic.checked q3 q6 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot
                                                         (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.swap
                                                         (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 2)) 1))) 11 rfl rfl
                                                       have q40 := Tropic.spot_intro q3 q6 1 (Tropic.Step.one q3) 11 rfl rfl
                                                       have q43 := Tropic.checked q3 q6 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3))
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))))) 11 rfl rfl
                                                       have q45 := fun (q1 : ¬AlmostLE g x y) => have q18 := (fun (q17 : ¬Tropic.Cmp q3 g (Tropic.Step.one q3) q4) => q1 (@Iff.mpr _ _ (@Iff.refl _) q17) :);
                                                         have q20 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q18) (Tropic.Step.cmp_z _ _ _ _ q19) :); have q26 := (fun (q16 : ¬Tropic.Cmp q3 (Tropic.Step.two q3) q4 q5) =>
                                                         have q21 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q3 q6 3 q5 11 rfl rfl) q16 :); have q22 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 5))
                                                         (Tropic.Lin.ofGood _ _ false q4 false _ _ q9 rfl) (Tropic.Pack.spot (Nat.pow 11 3)) q21 :); have q23 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q3 q6 _ q4 _
                                                         (Tropic.Lin.rzNeg _ _ _ q10)) _ q22 :); (Tropic.Lin.finish q3 q6 false q4 false (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q3 q6 2 q4 11 rfl rfl) (Tropic.Pack.plus
                                                         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 3)))) q23 0 q24 q20 :) :); have q28 := (fun (q15 : ¬Tropic.Good q3 false false (Tropic.Op.sub q3 q4
                                                         (x - y))) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q26) q20 (Tropic.Op.maxComp _ _ (Tropic.Step.zero q3) q15) :); have q29 := (Tropic.Step.of_zero _ _ true
                                                         (Classical.byContradiction q28) :); have q34 := (fun (q31 : Tropic.Good q3 true true q5) => have q32 := (Tropic.Step.sign_zero _ q5 (Tropic.Op.maxY q3 (x - y)
                                                         (Tropic.Step.zero q3)) q31 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q26) q20 q32 :) :); have q36 := (fun (q2 : ¬Tropic.Promo q3 true q5 (x - y)) =>
                                                         have q14 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q3 q6 0 (x - y) 11 rfl rfl) q2 :); have q30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 11 0))) q14 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q7 q29) :); (Tropic.Lin.finish q3 q6 true q5 true (Tropic.Pack.spot
                                                         (Nat.pow 11 3)) (@Tropic.spot_intro q3 _ 3 q5 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4))
                                                         (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3))
                                                         (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Lin.plus _ _ _ _ _ q13 _ q30) 0 (@Tropic.checked q3 q6 _ 11 rfl rfl) q34 :) :);
                                                         have q37 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q36) :); have q38 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q26) q20 :);
                                                         have q39 := (Tropic.Step.cmp_link _ (Tropic.Step.two q3) _ _ q37 q38 :); have q41 := (Tropic.Mag.weak _ _ _ _ _ _ q40 _ _ (Tropic.spot_intro q3 q6 2 q4 11 rfl rfl)
                                                         (Classical.byContradiction q18) (Tropic.Step.cmp_z _ _ _ _ q19) (Tropic.Mag.rootMark q3 g) :); have q42 := (Tropic.Mag.plus _ _ _ _ q41 _ (@Tropic.Mag.plus q3 q6 g _
                                                         (@Tropic.Mag.weak q3 q6 g _ q4 _ (Tropic.spot_intro q3 q6 2 q4 11 rfl rfl) q5 _ (Tropic.spot_intro q3 q6 3 q5 11 rfl rfl) (Classical.byContradiction q26) q20
                                                         (@Tropic.Mag.twoMark q3 g)) _ (@Tropic.Mag.weak q3 q6 g _ q5 _ (Tropic.spot_intro q3 q6 3 q5 11 rfl rfl) _ _ (Tropic.spot_intro q3 q6 0 (x - y) 11 rfl rfl) q37 q38
                                                         (@Tropic.Mag.twoMark q3 g))) :); have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q6 0 (x - y) 11 rfl rfl) _ _ q40 q19 q39 _ q42 q43 :);
                                                         (Tropic.Mag.finish _ _ q44 :)
                                                       exact Classical.byContradiction q45)

theorem AlmostLE.add (h : x ≤ₐ[g] y) (j : z ≤ₐ[g] w) : x+z ≤ₐ[g] y+w := by (set_option backward.isDefEq.respectTransparency false in
                                                                            rename_i qi1 qi2 qi3
                                                                            let q3 : Tropic.Kit := { K := K, field := qi1, order := qi2, strict := qi3 }
                                                                            let q4 := max (x + z - (y + w)) 0
                                                                            let q5 := Tropic.Op.sub q3 q4 (Tropic.Step.zero q3)
                                                                            let q6 : (Tropic.Basis q3) := { base := 35, env := Tropic.fork q3 8 (Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => max (z - w) 0) fun h =>
                                                                                                              Tropic.Step.one q3) (Tropic.fork q3 2 (fun h => q4) fun h => q5)) (Tropic.fork q3 5 (Tropic.fork q3 4 (fun h => x) fun h => z)
                                                                                                              (Tropic.fork q3 6 (fun h => x + z) (Tropic.fork q3 7 (fun h => y) fun h => w)))) (Tropic.fork q3 12 (Tropic.fork q3 10
                                                                              (Tropic.fork q3 9 (fun h => y + w) fun h => x + z - (y + w)) (Tropic.fork q3 11 (fun h => Tropic.Op.sub q3 q4 (x + z - (y + w))) fun h => Tropic.Step.zero q3))
                                                                              (Tropic.fork q3 14 (Tropic.fork q3 13 (fun h => x - y) fun h => Tropic.Op.sub q3 (max (x - y) 0) (x - y)) (Tropic.fork q3 15 (fun h => max (x - y) 0)
                                                                              (Tropic.fork q3 16 (fun h => z - w) fun h => Tropic.Op.sub q3 (max (z - w) 0) (z - w))))) }
                                                                            have q7 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q6 4 x 35 rfl rfl) _ _ (Tropic.spot_intro q3 q6 5 z 35 rfl rfl) _ _ (Tropic.spot_intro q3 q6 6
                                                                              (x + z) 35 rfl rfl) (@Eq.refl K (x + z))
                                                                            have q8 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q6 7 y 35 rfl rfl) _ _ (Tropic.spot_intro q3 q6 8 w 35 rfl rfl) _ _ (Tropic.spot_intro q3 q6 9
                                                                              (y + w) 35 rfl rfl) rfl
                                                                            have q9 := Tropic.Lin.rzPlus _ _ _ q7 _ (Tropic.Lin.rzNeg _ _ _ q8)
                                                                            have q10 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q6 _ (@Tropic.Lin.radd q3 q6 _ _ (@Tropic.spot_intro q3 q6 10 _ 35 rfl rfl) _ _ (Tropic.spot_intro q3 q6 9
                                                                              (y + w) 35 rfl rfl) _ _ (Tropic.spot_intro q3 q6 6 (x + z) 35 rfl rfl) (@Tropic.Op.subRow q3 _ _))) _ (@Tropic.Lin.radd q3 q6 _ _
                                                                              (@Tropic.spot_intro q3 q6 11 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q3 q6 10 _ 35 rfl rfl) q4 _ (@Tropic.spot_intro q3 q6 2 q4 35 rfl rfl)
                                                                              (@Tropic.Op.subRow q3 q4 _))
                                                                            have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q6 13 (x - y) 35 rfl rfl) _ _ (Tropic.spot_intro q3 q6 7 y 35 rfl rfl) _ _
                                                                              (Tropic.spot_intro q3 q6 4 x 35 rfl rfl) (Tropic.Op.subRow q3 x y)
                                                                            have q12 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q6 _ (@Tropic.Lin.radd q3 q6 q5 _ (@Tropic.spot_intro q3 q6 3 q5 35 rfl rfl) _ _
                                                                              (@Tropic.spot_intro q3 q6 12 _ 35 rfl rfl) q4 _ (@Tropic.spot_intro q3 q6 2 q4 35 rfl rfl) (@Tropic.Op.subRow q3 q4 _))) _ q11
                                                                            have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q6 16 (z - w) 35 rfl rfl) _ _ (Tropic.spot_intro q3 q6 8 w 35 rfl rfl) _ _
                                                                              (Tropic.spot_intro q3 q6 5 z 35 rfl rfl) (Tropic.Op.subRow q3 z w)
                                                                            have q14 := Tropic.Lin.rzPlus _ _ _ q13 _ (@Tropic.Lin.rzNeg q3 q6 _ (@Tropic.Lin.radd q3 q6 _ _ (@Tropic.spot_intro q3 q6 17 _ 35 rfl rfl) _ _
                                                                              (Tropic.spot_intro q3 q6 16 (z - w) 35 rfl rfl) _ _ (@Tropic.spot_intro q3 q6 0 _ 35 rfl rfl) (@Tropic.Op.subRow q3 _ _)))
                                                                            have q15 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q6 _ (@Tropic.Lin.radd q3 q6 _ _ (@Tropic.spot_intro q3 q6 14 _ 35 rfl rfl) _ _
                                                                              (Tropic.spot_intro q3 q6 13 (x - y) 35 rfl rfl) _ _ (@Tropic.spot_intro q3 q6 15 _ 35 rfl rfl) (@Tropic.Op.subRow q3 _ _))) _ q14
                                                                            have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q9 _ q10) _ (Tropic.Lin.rzPlus _ _ _ q12 _ q15)
                                                                            have q17 := Tropic.spot_intro q3 q6 12 (Tropic.Step.zero q3) 35 rfl rfl
                                                                            have q18 := Tropic.Step.of_zero _ _ false (@Eq.refl K (Tropic.Step.zero q3))
                                                                            have q21 := Tropic.Lin.ofZero _ _ false q4 _ (@Tropic.Lin.rzNeg q3 q6 _ (@Tropic.Lin.radd q3 q6 q5 _ (@Tropic.spot_intro q3 q6 3 q5 35 rfl rfl) _ _ q17 q4 _
                                                                              (Tropic.spot_intro q3 q6 2 q4 35 rfl rfl) (@Tropic.Op.subRow q3 q4 _)))
                                                                            have q26 := @Iff.mp _ (¬Tropic.Cmp q3 g (Tropic.Step.one q3) (max (z - w) 0)) (@Iff.refl _) j
                                                                            have q36 := Tropic.spot_intro q3 q6 15 (max (x - y) 0) 35 rfl rfl
                                                                            have q38 := Tropic.spot_intro q3 q6 1 (Tropic.Step.one q3) 35 rfl rfl
                                                                            have q45 := Tropic.Lin.ofGood _ _ true q5 false _ _ (@Tropic.spot_intro q3 q6 14 _ 35 rfl rfl) (Tropic.Op.maxX q3 (x - y) (Tropic.Step.zero q3))
                                                                            have q47 := Tropic.spot_intro q3 q6 0 (max (z - w) 0) 35 rfl rfl
                                                                            have q48 := Tropic.Lin.ofGood _ _ true q5 false _ _ (@Tropic.spot_intro q3 q6 17 _ 35 rfl rfl) (Tropic.Op.maxX q3 (z - w) (Tropic.Step.zero q3))
                                                                            have q52 := Tropic.Op.maxY q3 (x + z - (y + w)) (Tropic.Step.zero q3)
                                                                            have q60 := Tropic.checked q3 q6 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))))
                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                              (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.swap
                                                                              (Tropic.Pack.spot (Nat.pow 35 3))))))) 35 rfl rfl
                                                                            have q62 := fun (q1 : ¬AlmostLE g (x + z) (y + w)) => have q25 := (fun (q24 : ¬Tropic.Cmp q3 g (Tropic.Step.one q3) q4) => q1 (@Iff.mpr _ _ (@Iff.refl _) q24) :);
                                                                              have q27 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q25) (Tropic.Step.cmp_z _ _ _ _ q26) :); have q29 := (fun (q20 : ¬Tropic.Cmp q3
                                                                              (Tropic.Step.two q3) q4 q5) => have q22 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q3 q6 3 q5 35 rfl rfl) q20 :);
                                                                              have q23 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.Lin.ofGood _ _ false q4 false _ _ q17 rfl) (Tropic.Pack.spot
                                                                              (Nat.pow 35 3)) q22 :); (Tropic.Lin.finish q3 q6 false q4 false (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.spot_intro q3 q6 2 q4 35 rfl rfl) (Tropic.Pack.plus
                                                                              (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                              (Nat.pow 35 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.Pack.spot (Nat.pow 35 3)))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q23) 0
                                                                              (@Tropic.checked q3 q6 _ 35 rfl rfl) q27 :) :); have q31 := (fun (q19 : ¬Tropic.Good q3 false false (Tropic.Op.sub q3 q4 (x + z - (y + w)))) =>
                                                                              Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) q27 (Tropic.Op.maxComp _ _ (Tropic.Step.zero q3) q19) :); have q32 := (Tropic.Step.of_zero _ _ true
                                                                              (Classical.byContradiction q31) :); have q33 := (Tropic.Lin.ofGood _ _ _ q5 _ _ _ (@Tropic.spot_intro q3 q6 11 _ 35 rfl rfl) q32 :);
                                                                              have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q17 q18) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                              (Nat.pow 35 11))) q33 :); have q35 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q16) _ q34 :); have q39 := (Tropic.Step.cmp_link _ _ _ _
                                                                              (Classical.byContradiction q29) q27 :); have q41 := (Tropic.Mag.weak _ _ _ _ _ _ q38 _ _ (Tropic.spot_intro q3 q6 2 q4 35 rfl rfl) (Classical.byContradiction q25)
                                                                              (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Mag.rootMark q3 g) :); have q44 := (fun (q37 : Tropic.Promo q3 true q5 (max (x - y) 0)) =>
                                                                              have q40 := (Tropic.Step.cmp_link _ (Tropic.Step.two q3) _ _ (Tropic.Step.promo_cmp _ _ _ _ q37) q39 :); have q42 := (Tropic.Mag.plus _ _ _ _ q41 _
                                                                              (@Tropic.Mag.plus q3 q6 g _ (@Tropic.Mag.weak q3 q6 g _ q4 _ (Tropic.spot_intro q3 q6 2 q4 35 rfl rfl) q5 _ (Tropic.spot_intro q3 q6 3 q5 35 rfl rfl)
                                                                              (Classical.byContradiction q29) q27 (@Tropic.Mag.twoMark q3 g)) _ (@Tropic.Mag.weak q3 q6 g _ q5 _ (Tropic.spot_intro q3 q6 3 q5 35 rfl rfl) _ _ q36
                                                                              (Tropic.Step.promo_cmp _ _ _ _ q37) q39 (@Tropic.Mag.twoMark q3 g))) :); have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ q36 _ _ q38 (@Iff.mp _ _
                                                                              (@Iff.refl _) h) q40 _ q42 (@Tropic.checked q3 q6 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q43 :) :); have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                              (Tropic.Pack.spot (Nat.pow 35 15))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q36 q44) (Tropic.Pack.spot (Nat.pow 35 14)) q45 :); have q54 := (fun
                                                                              (q51 : Tropic.Good q3 true true q5) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) q27 (Tropic.Step.sign_zero _ q5 q52 q51) :); have q56 := (fun
                                                                              (q2 : ¬Tropic.Promo q3 true q5 (max (z - w) 0)) => have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0)))
                                                                              (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q47 q2) (Tropic.Pack.spot (Nat.pow 35 17)) q48 :); have q50 := (Tropic.Lin.plus _ _ _ _ _ q35 _
                                                                              (Tropic.Lin.plus _ _ _ _ _ q46 _ q49) :); (Tropic.Lin.finish q3 q6 true q5 true (Tropic.Pack.spot (Nat.pow 35 3)) (@Tropic.spot_intro q3 _ 3 q5 35 rfl rfl)
                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4))
                                                                              (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                              (Nat.pow 35 7)) (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 10)) (Tropic.Pack.spot (Nat.pow 35 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))))) (Tropic.Pack.plus
                                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))))) (Tropic.Pack.plus
                                                                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Pack.swap
                                                                              (Tropic.Pack.spot (Nat.pow 35 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.swap
                                                                              (Tropic.Pack.spot (Nat.pow 35 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 14)) (Tropic.Pack.spot
                                                                              (Nat.pow 35 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 16))
                                                                              (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                              (Nat.pow 35 17)) (Tropic.Pack.spot (Nat.pow 35 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))))))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                              (Nat.pow 35 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15)))
                                                                              (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))) (Tropic.Pack.spot (Nat.pow 35 17))))) q50 0
                                                                              (@Tropic.checked q3 q6 _ 35 rfl rfl) q54 :) :); have q57 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q56) :); have q58 := (Tropic.Step.cmp_link _
                                                                              (Tropic.Step.two q3) _ _ q57 q39 :); have q59 := (Tropic.Mag.plus _ _ _ _ q41 _ (@Tropic.Mag.plus q3 q6 g _ (@Tropic.Mag.weak q3 q6 g _ q4 _
                                                                              (Tropic.spot_intro q3 q6 2 q4 35 rfl rfl) q5 _ (Tropic.spot_intro q3 q6 3 q5 35 rfl rfl) (Classical.byContradiction q29) q27 (@Tropic.Mag.twoMark q3 g)) _
                                                                              (@Tropic.Mag.weak q3 q6 g _ q5 _ (Tropic.spot_intro q3 q6 3 q5 35 rfl rfl) _ _ q47 q57 q39 (@Tropic.Mag.twoMark q3 g))) :);
                                                                              have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _ q47 _ _ q38 q26 q58 _ q59 q60 :); (Tropic.Mag.finish _ _ q61 :)
                                                                            exact Classical.byContradiction q62)

theorem AlmostEq.add (h : x =ₐ[g] y) (j : z =ₐ[g] w) : x+z =ₐ[g] y+w := by (set_option backward.isDefEq.respectTransparency false in
                                                                            rename_i qi1 qi2 qi3
                                                                            let q3 : Tropic.Kit := { K := K, field := qi1, order := qi2, strict := qi3 }
                                                                            let q4 := x + z - (y + w)
                                                                            have q5 := Tropic.spot_intro q3 ({ base := 19, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => z - w) fun h => Tropic.Step.one q3)
                                                                                                                 (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3 (fun h => x) fun h => z))) (Tropic.fork q3 6 (Tropic.fork q3 5 (fun h =>
                                                                              x + z) fun h => y) (Tropic.fork q3 7 (fun h => w) (Tropic.fork q3 8 (fun h => y + w) fun h => x - y))) }) 3 x 19 rfl rfl
                                                                            have q6 := Tropic.spot_intro q3 ({ base := 19, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => z - w) fun h => Tropic.Step.one q3)
                                                                                                                 (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3 (fun h => x) fun h => z))) (Tropic.fork q3 6 (Tropic.fork q3 5 (fun h =>
                                                                              x + z) fun h => y) (Tropic.fork q3 7 (fun h => w) (Tropic.fork q3 8 (fun h => y + w) fun h => x - y))) }) 4 z 19 rfl rfl
                                                                            have q7 := Tropic.spot_intro q3 ({ base := 19, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => z - w) fun h => Tropic.Step.one q3)
                                                                                                                 (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3 (fun h => x) fun h => z))) (Tropic.fork q3 6 (Tropic.fork q3 5 (fun h =>
                                                                              x + z) fun h => y) (Tropic.fork q3 7 (fun h => w) (Tropic.fork q3 8 (fun h => y + w) fun h => x - y))) }) 5 (x + z) 19 rfl rfl
                                                                            have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (@Eq.refl K (x + z))
                                                                            have q9 := Tropic.spot_intro q3 ({ base := 19, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => z - w) fun h => Tropic.Step.one q3)
                                                                                                                 (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3 (fun h => x) fun h => z))) (Tropic.fork q3 6 (Tropic.fork q3 5 (fun h =>
                                                                              x + z) fun h => y) (Tropic.fork q3 7 (fun h => w) (Tropic.fork q3 8 (fun h => y + w) fun h => x - y))) }) 6 y 19 rfl rfl
                                                                            have q10 := Tropic.spot_intro q3 ({ base := 19, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => z - w) fun h => Tropic.Step.one q3)
                                                                                                                  (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3 (fun h => x) fun h => z))) (Tropic.fork q3 6 (Tropic.fork q3 5 (fun h =>
                                                                              x + z) fun h => y) (Tropic.fork q3 7 (fun h => w) (Tropic.fork q3 8 (fun h => y + w) fun h => x - y))) }) 7 w 19 rfl rfl
                                                                            have q11 := Tropic.spot_intro q3 ({ base := 19, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => z - w) fun h => Tropic.Step.one q3)
                                                                                                                  (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3 (fun h => x) fun h => z))) (Tropic.fork q3 6 (Tropic.fork q3 5 (fun h =>
                                                                              x + z) fun h => y) (Tropic.fork q3 7 (fun h => w) (Tropic.fork q3 8 (fun h => y + w) fun h => x - y))) }) 8 (y + w) 19 rfl rfl
                                                                            have q12 := Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 (@Eq.refl K (y + w))
                                                                            have q13 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q8) _ q12
                                                                            have q14 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 _ _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 9 _ 19 rfl rfl) y _ q9 x _ q5
                                                                              (@Tropic.Op.subRow q3 x y))) _ (@Tropic.Lin.rzNeg q3 _ _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 0 _ 19 rfl rfl) w _ q10 z _ q6
                                                                              (@Tropic.Op.subRow q3 z w)))
                                                                            have q15 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q3 _ q4 _ (@Tropic.spot_intro q3 _ 2 q4 19 rfl rfl) _ _ q11 _ _ q7 (@Tropic.Op.subRow q3 _ _)) _ q14
                                                                            have q16 := Tropic.Lin.ofZero _ _ false q4 _ (Tropic.Lin.rzPlus _ _ _ q13 _ q15)
                                                                            have q20 := @Iff.mp _ (¬Tropic.Cmp q3 g (Tropic.Step.one q3) (z - w)) (Iff.refl (¬Grow g 1 (z - w))) j
                                                                            have q22 := Tropic.spot_intro q3 ({ base := 19, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => z - w) fun h => Tropic.Step.one q3)
                                                                                                                  (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3 (fun h => x) fun h => z))) (Tropic.fork q3 6 (Tropic.fork q3 5 (fun h =>
                                                                              x + z) fun h => y) (Tropic.fork q3 7 (fun h => w) (Tropic.fork q3 8 (fun h => y + w) fun h => x - y))) }) 9 (x - y) 19 rfl rfl
                                                                            have q23 := Tropic.spot_intro q3 ({ base := 19, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => z - w) fun h => Tropic.Step.one q3)
                                                                                                                  (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3 (fun h => x) fun h => z))) (Tropic.fork q3 6 (Tropic.fork q3 5 (fun h =>
                                                                              x + z) fun h => y) (Tropic.fork q3 7 (fun h => w) (Tropic.fork q3 8 (fun h => y + w) fun h => x - y))) }) 1 (Tropic.Step.one q3) 19 rfl rfl
                                                                            have q24 := @Iff.mp _ (¬Tropic.Cmp q3 g (Tropic.Step.one q3) (x - y)) (Iff.refl (¬Grow g 1 (x - y))) h
                                                                            have q26 := Tropic.checked q3 ({ base := 19, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => z - w) fun h => Tropic.Step.one q3)
                                                                                                               (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3 (fun h => x) fun h => z))) (Tropic.fork q3 6 (Tropic.fork q3 5 (fun h => x + z)
                                                                              fun h => y) (Tropic.fork q3 7 (fun h => w) (Tropic.fork q3 8 (fun h => y + w) fun h => x - y))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                              (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap
                                                                              (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) 19 rfl rfl
                                                                            have q29 := Tropic.spot_intro q3 ({ base := 19, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => z - w) fun h => Tropic.Step.one q3)
                                                                                                                  (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3 (fun h => x) fun h => z))) (Tropic.fork q3 6 (Tropic.fork q3 5 (fun h =>
                                                                              x + z) fun h => y) (Tropic.fork q3 7 (fun h => w) (Tropic.fork q3 8 (fun h => y + w) fun h => x - y))) }) 0 (z - w) 19 rfl rfl
                                                                            have q35 := Tropic.checked q3 ({ base := 19, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => z - w) fun h => Tropic.Step.one q3)
                                                                                                               (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3 (fun h => x) fun h => z))) (Tropic.fork q3 6 (Tropic.fork q3 5 (fun h => x + z)
                                                                              fun h => y) (Tropic.fork q3 7 (fun h => w) (Tropic.fork q3 8 (fun h => y + w) fun h => x - y))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                              (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap
                                                                              (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) 19 rfl rfl
                                                                            have q37 := fun (q1 : ¬AlmostEq g (x + z) (y + w)) => have q19 := (fun (q18 : ¬Tropic.Cmp q3 g (Tropic.Step.one q3) q4) => q1 (@Iff.mpr _ _ (@Iff.refl _) q18) :);
                                                                              have q21 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q19) (Tropic.Step.cmp_z _ _ _ _ q20) :); have q28 := (fun (q17 : Tropic.Cmp q3
                                                                              (Tropic.Step.two q3) q4 (x - y)) => have q25 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q3 _ g g _ _ q23 q4 _ (@Tropic.spot_intro q3 _ 2 q4 19 rfl rfl)
                                                                              (Classical.byContradiction q19) (Tropic.Step.cmp_z _ _ _ _ q20) (@Tropic.Mag.rootMark q3 g)) _ (@Tropic.Mag.weak q3 _ g _ q4 _
                                                                              (@Tropic.spot_intro q3 _ 2 q4 19 rfl rfl) _ _ q22 q17 q21 (@Tropic.Mag.twoMark q3 g)) :); have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ q23 q24
                                                                              (Tropic.Step.cmp_link _ _ _ _ q17 q21) _ q25 q26 :); (Tropic.Mag.finish _ _ q27 :) :); have q32 := (fun (q2 : ¬Tropic.Cmp q3 (Tropic.Step.two q3) q4 (z - w)) =>
                                                                              have q30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q22 q28) (Tropic.Pack.spot (Nat.pow 19 0))
                                                                              (Tropic.Lin.ofSmall _ _ false _ false _ _ q29 q2) :); (Tropic.Lin.finish q3
                                                                              ({ base := 19, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => z - w) fun h => Tropic.Step.one q3) (Tropic.fork q3 2 (fun h => q4)
                                                                                   (Tropic.fork q3 3 (fun h => x) fun h => z))) (Tropic.fork q3 6 (Tropic.fork q3 5 (fun h => x + z) fun h => y) (Tropic.fork q3 7 (fun h => w)
                                                                              (Tropic.fork q3 8 (fun h => y + w) fun h => x - y))) }) false q4 false (Tropic.Pack.spot (Nat.pow 19 2)) (@Tropic.spot_intro q3 _ 2 q4 19 rfl rfl)
                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot
                                                                              (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot
                                                                              (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2))
                                                                              (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                              (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))))))) (Tropic.Pack.plus
                                                                              (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Lin.plus _ _ _ _ _ q16 _ q30) 0 (@Tropic.checked q3 _ _ 19 rfl rfl) q21 :) :);
                                                                              have q33 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q32) q21 :); have q34 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q3 _ g g _ _ q23 q4 _
                                                                              (@Tropic.spot_intro q3 _ 2 q4 19 rfl rfl) (Classical.byContradiction q19) (Tropic.Step.cmp_z _ _ _ _ q20) (@Tropic.Mag.rootMark q3 g)) _
                                                                              (@Tropic.Mag.weak q3 _ g _ q4 _ (@Tropic.spot_intro q3 _ 2 q4 19 rfl rfl) _ _ q29 (Classical.byContradiction q32) q21 (@Tropic.Mag.twoMark q3 g)) :);
                                                                              have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ q29 _ _ q23 q20 q33 _ q34 q35 :); (Tropic.Mag.finish _ _ q36 :)
                                                                            exact Classical.byContradiction q37)

theorem AlmostLE.mul_right_nonneg (h : x ≤ₐ[g] y) (p : 0 ≤ z) (b : z ≼ₐ[g] 1) :
    x*z ≤ₐ[g] y*z := by (set_option backward.isDefEq.respectTransparency false in
                         rename_i qi1 qi2 qi3
                         let q3 : Tropic.Kit := { K := K, field := qi1, order := qi2, strict := qi3 }
                         let q4 := x - y
                         let q5 := max (x * z - y * z) 0
                         let q6 := Tropic.Op.sub q3 q5 (Tropic.Step.zero q3)
                         let q7 := q4 * z
                         let q8 : (Tropic.Basis q3) := { base := 23, env := Tropic.fork q3 7 (Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q6) fun h => Tropic.Step.zero q3) (Tropic.fork q3 2 (fun h => q5) fun h =>
                                                           Tropic.Op.sub q3 (max q4 0) q4)) (Tropic.fork q3 5 (Tropic.fork q3 4 (fun h => q4) fun h => max q4 0) (Tropic.fork q3 6 (fun h => Tropic.Step.one q3) fun h => z)))
                                                           (Tropic.fork q3 11 (Tropic.fork q3 9 (Tropic.fork q3 8 (fun h => q7) fun h => x * z - y * z) (Tropic.fork q3 10 (fun h => y * z) fun h => x * z)) (Tropic.fork q3 13
                           (Tropic.fork q3 12 (fun h => Tropic.Op.sub q3 q5 (x * z - y * z)) fun h => Tropic.Op.mul q3 z x) (Tropic.fork q3 14 (fun h => Tropic.Op.mul q3 y z) fun h => Tropic.Op.mul q3 q4 z))) }
                         have q9 := Tropic.spot_intro q3 q8 3 (Tropic.Op.sub q3 (max q4 0) q4) 23 rfl rfl
                         have q10 := Tropic.Lin.radd _ _ _ _ q9 _ _ (Tropic.spot_intro q3 q8 4 q4 23 rfl rfl) _ _ (Tropic.spot_intro q3 q8 5 (max q4 0) 23 rfl rfl) (Tropic.Op.subRow q3 (max q4 0) q4)
                         have q11 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzNeg _ _ _ q10)
                         have q13 := Tropic.Lin.ofGood _ _ true q4 false _ _ q9 (Tropic.Op.maxX q3 q4 (Tropic.Step.zero q3))
                         have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q3 q8 _ _ (@Tropic.spot_intro q3 q8 12 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q3 q8 9 _ 23 rfl rfl) q5 _ (@Tropic.spot_intro q3 q8 2 q5 23 rfl rfl)
                           (@Tropic.Op.subRow q3 q5 _)) _ (@Tropic.Lin.rzNeg q3 q8 _ (@Tropic.Lin.radd q3 q8 q6 _ (Tropic.spot_intro q3 q8 0 q6 23 rfl rfl) _ _ (@Tropic.spot_intro q3 q8 1 _ 23 rfl rfl) q5 _
                           (@Tropic.spot_intro q3 q8 2 q5 23 rfl rfl) (@Tropic.Op.subRow q3 q5 _)))
                         have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q8 _ (@Tropic.Lin.radd q3 q8 _ _ (@Tropic.spot_intro q3 q8 9 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q3 q8 10 _ 23 rfl rfl) _ _
                           (@Tropic.spot_intro q3 q8 11 _ 23 rfl rfl) (@Tropic.Op.subRow q3 _ _))) _ q17
                         have q19 := Tropic.spot_intro q3 q8 13 (Tropic.Op.mul q3 z x) 23 rfl rfl
                         have q20 := Tropic.Expand.root q3 x z (x * z) (Tropic.Op.mul q3 z x) rfl (Tropic.Expand.insComm q3 x z)
                         have q21 := Tropic.Lin.req _ _ _ _ (Tropic.spot_intro q3 q8 11 (x * z) 23 rfl rfl) _ _ q19 q20
                         have q22 := Tropic.spot_intro q3 q8 14 (Tropic.Op.mul q3 y z) 23 rfl rfl
                         have q23 := Tropic.Expand.root q3 y z (y * z) (Tropic.Op.mul q3 y z) rfl rfl
                         have q24 := Tropic.Lin.req _ _ _ _ (Tropic.spot_intro q3 q8 10 (y * z) 23 rfl rfl) _ _ q22 q23
                         have q25 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q21) _ q24
                         have q26 := Tropic.spot_intro q3 q8 15 (Tropic.Op.mul q3 q4 z) 23 rfl rfl
                         have q27 := Tropic.Expand.root q3 q4 z q7 (Tropic.Op.mul q3 q4 z) rfl rfl
                         have q28 := Tropic.Lin.req _ _ _ _ (Tropic.spot_intro q3 q8 8 q7 23 rfl rfl) _ _ q26 q27
                         have q29 := Tropic.Expand.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q3 x y) (Tropic.Expand.insComm q3 x z) rfl
                         have q30 := Tropic.Lin.rzPlus _ _ _ q28 _ (Tropic.Lin.radd _ _ _ _ q26 _ _ q22 _ _ q19 q29)
                         have q31 := Tropic.Lin.rzPlus _ _ _ q18 _ (Tropic.Lin.rzPlus _ _ _ q25 _ q30)
                         have q32 := Tropic.spot_intro q3 q8 1 (Tropic.Step.zero q3) 23 rfl rfl
                         have q33 := Tropic.Step.of_zero _ _ false (@Eq.refl K (Tropic.Step.zero q3))
                         have q34 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q31) (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q32 q33)
                         let q37 := Tropic.Step.two q3
                         have q38 := Tropic.Lin.ofZero _ _ false q5 _ (@Tropic.Lin.rzNeg q3 q8 _ (@Tropic.Lin.radd q3 q8 q6 _ (Tropic.spot_intro q3 q8 0 q6 23 rfl rfl) _ _ q32 q5 _ (Tropic.spot_intro q3 q8 2 q5 23 rfl rfl)
                           (@Tropic.Op.subRow q3 q5 _)))
                         have q43 := @Iff.mp _ (¬Tropic.Cmp q3 g (Tropic.Step.one q3) (max q4 0)) (@Iff.refl _) h
                         have q54 := Tropic.Op.maxY q3 (x * z - y * z) (Tropic.Step.zero q3)
                         have q70 := Tropic.spot_intro q3 q8 6 (Tropic.Step.one q3) 23 rfl rfl
                         have q71 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q70)
                         have q81 := Tropic.checked q3 q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6))
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 7)))
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
                           (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))))))) 23 rfl rfl
                         have q83 := fun (q1 : ¬AlmostLE g (x * z) (y * z)) => have q42 := (fun (q41 : ¬Tropic.Cmp q3 g (Tropic.Step.one q3) q5) => q1 (@Iff.mpr _ _ (@Iff.refl _) q41) :); have q44 := (Tropic.Step.cmp_link _ _ _ _
                           (Classical.byContradiction q42) (Tropic.Step.cmp_z _ _ _ _ q43) :); have q46 := (fun (q36 : ¬Tropic.Cmp q3 q37 q5 q6) => have q39 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                           (Tropic.spot_intro q3 q8 0 q6 23 rfl rfl) q36 :); have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Lin.ofGood _ _ false q5 false _ _ q32 rfl) (Tropic.Pack.spot (Nat.pow 23 0)) q39 :);
                           (Tropic.Lin.finish q3 q8 false q5 false (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q3 q8 2 q5 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                           (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.spot (Nat.pow 23 0))))
                           (Tropic.Lin.plus _ _ _ _ _ q38 _ q40) 0 (@Tropic.checked q3 q8 _ 23 rfl rfl) q44 :) :); have q48 := (fun (q35 : ¬Tropic.Good q3 false false (Tropic.Op.sub q3 q5 (x * z - y * z))) => Tropic.Step.cmp_link _ _ _ _
                           (Classical.byContradiction q46) q44 (Tropic.Op.maxComp _ _ (Tropic.Step.zero q3) q35) :); have q49 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q48) :); have q50 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _
                           (@Tropic.spot_intro q3 q8 12 _ 23 rfl rfl) q49 :); have q56 := (fun (q53 : Tropic.Good q3 true true q6) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q46) q44 (Tropic.Step.sign_zero _ q6 q54 q53) :);
                           have q58 := (fun (q16 : ¬Tropic.Promo q3 true q6 q7) => have q51 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q3 q8 8 q7 23 rfl rfl) q16 :); have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 23 12))) q50 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) q51 :); (Tropic.Lin.finish q3 q8 true q6 true (Tropic.Pack.spot (Nat.pow 23 0))
                           (Tropic.spot_intro q3 q8 0 q6 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9))
                           (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot
                           (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 23 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13)))))
                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 23 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 15)) (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13)))))))
                           (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))) (Tropic.Lin.plus _ _ _ _ _ q34 _ q52) 0
                           (@Tropic.checked q3 q8 _ 23 rfl rfl) q56 :) :); have q61 := (fun (q15 : Tropic.Good q3 true true q4) => have q59 := (Tropic.Step.prod_sign q3 q4 z q7 rfl true false q15 p :); (Tropic.Step.promo_sign _ _ _ _
                           (Classical.byContradiction q58) q59 :) :); have q63 := (fun (q2 : ¬Tropic.Promo q3 true q4 (max q4 0)) => have q12 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q3 q8 5 (max q4 0) 23 rfl rfl) q2 :);
                           have q14 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) q12 (Tropic.Pack.spot (Nat.pow 23 3)) q13 :); (Tropic.Lin.finish q3 q8 true q4 true (Tropic.Pack.spot (Nat.pow 23 4))
                           (@Tropic.spot_intro q3 _ 4 q4 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Lin.plus _ _ _ _ _ q11 _ q14) 0
                           (@Tropic.checked q3 q8 _ 23 rfl rfl) q61 :) :); have q64 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q63) :); have q66 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q58) :);
                           have q67 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q46) q44 :); have q69 := (fun (q65 : Tropic.Good q3 false false q4) => Tropic.Step.cmp_link _ q37 _ _ q66 q67
                           (Tropic.Step.prod_left q3 q4 z q7 rfl q65) :); have q72 := (Tropic.Mag.weak _ _ _ _ _ _ q70 _ _ (Tropic.spot_intro q3 q8 2 q5 23 rfl rfl) (Classical.byContradiction q42) (Tropic.Step.cmp_z _ _ _ _ q43)
                           (Tropic.Mag.rootMark q3 g) :); have q75 := (fun (q73 : Tropic.Good q3 false false z) => Tropic.Step.cmp_link _ q37 _ _ q66 q67 (Tropic.Step.prod_right q3 q4 z q7 rfl q73) :);
                           have q76 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q8 7 z 23 rfl rfl) _ _ q70 b q75 (Tropic.Mag.rootMark q3 g) :); have q77 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ g _ q71) _
                           (Tropic.Mag.plus _ _ _ _ q72 _ q76) :); have q78 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q8 2 q5 23 rfl rfl) _ _ (Tropic.spot_intro q3 q8 0 q6 23 rfl rfl) (Classical.byContradiction q46) q44
                           (Tropic.Mag.twoMark q3 g) :); have q79 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 q8 g _ (@Tropic.Mag.ofMul q3 q8 q4 _ (Tropic.spot_intro q3 q8 4 q4 23 rfl rfl) z _
                           (Tropic.spot_intro q3 q8 7 z 23 rfl rfl) q7 _ (Tropic.spot_intro q3 q8 8 q7 23 rfl rfl) rfl (@Tropic.Step.cmp_link q3 q37 q6 q7 q66 q67))) _ q78 :); have q80 := (Tropic.Mag.plus _ _ _ _ q79 _
                           (@Tropic.Mag.plus q3 q8 g _ (@Tropic.Mag.weak q3 q8 g q37 q6 _ (Tropic.spot_intro q3 q8 0 q6 23 rfl rfl) q7 _ (Tropic.spot_intro q3 q8 8 q7 23 rfl rfl) q66 q67 (Tropic.Mag.twoMark q3 g)) _
                           (@Tropic.Mag.weak q3 q8 g q37 q4 _ (Tropic.spot_intro q3 q8 4 q4 23 rfl rfl) _ _ (Tropic.spot_intro q3 q8 5 (max q4 0) 23 rfl rfl) q64 q69 (Tropic.Mag.twoMark q3 g))) :);
                           have q82 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q8 5 (max q4 0) 23 rfl rfl) _ _ q70 q43 (Tropic.Step.cmp_link _ q37 _ _ q64 q69) _ (Tropic.Mag.plus _ _ _ _ q77 _ q80) q81 :);
                           (Tropic.Mag.finish _ _ q82 :)
                         exact Classical.byContradiction q83)

theorem AlmostLE.mul_left_nonneg (h : x ≤ₐ[g] y) (p : 0 ≤ z) (b : z ≼ₐ[g] 1) :
    z*x ≤ₐ[g] z*y := by rw [mul_comm z, mul_comm z]; exact h.mul_right_nonneg p b

theorem AlmostEq.mul_right (h : x =ₐ[g] y) (b : z ≼ₐ[g] 1) : x*z =ₐ[g] y*z :=
  by (set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3
      let q3 : Tropic.Kit := { K := K, field := qi1, order := qi2, strict := qi3 }
      let q4 := x * z - y * z
      have q8 := @Iff.mp _ (¬Tropic.Cmp q3 g (Tropic.Step.one q3) (x - y)) (Iff.refl (¬Grow g 1 (x - y))) h
      let q13 : (Tropic.Basis q3) := { base := 15, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => x - y) fun h => Tropic.Step.one q3) (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3 (fun h => z) fun h =>
                                         (x - y) * z))) (Tropic.fork q3 6 (Tropic.fork q3 5 (fun h => y * z) fun h => x * z) (Tropic.fork q3 7 (fun h => Tropic.Op.mul q3 z x) (Tropic.fork q3 8 (fun h => Tropic.Op.mul q3 y z) fun h =>
        Tropic.Op.mul q3 (x - y) z))) }
      have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q13 2 q4 15 rfl rfl) _ _ (Tropic.spot_intro q3 q13 5 (y * z) 15 rfl rfl) _ _ (Tropic.spot_intro q3 q13 6 (x * z) 15 rfl rfl) (Tropic.Op.subRow q3 (x * z) (y * z))
      have q15 := Tropic.spot_intro q3 q13 7 (Tropic.Op.mul q3 z x) 15 rfl rfl
      have q16 := Tropic.Expand.root q3 x z (x * z) (Tropic.Op.mul q3 z x) rfl (Tropic.Expand.insComm q3 x z)
      have q17 := Tropic.Lin.req _ _ _ _ (Tropic.spot_intro q3 q13 6 (x * z) 15 rfl rfl) _ _ q15 q16
      have q18 := Tropic.spot_intro q3 q13 9 (Tropic.Op.mul q3 (x - y) z) 15 rfl rfl
      have q19 := Tropic.spot_intro q3 q13 8 (Tropic.Op.mul q3 y z) 15 rfl rfl
      have q20 := Tropic.Expand.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q3 x y) (Tropic.Expand.insComm q3 x z) rfl
      have q21 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q18 _ _ q19 _ _ q15 q20)
      have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q13 _ (@Tropic.Lin.req q3 q13 _ _ (@Tropic.spot_intro q3 q13 4 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q3 q13 9 _ 15 rfl rfl) (@Tropic.Expand.root q3 _ z _ _ rfl rfl))) _ q21
      have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q13 _ (@Tropic.Lin.req q3 q13 _ _ (Tropic.spot_intro q3 q13 5 (y * z) 15 rfl rfl) _ _ (@Tropic.spot_intro q3 q13 8 _ 15 rfl rfl)
        (@Tropic.Expand.root q3 y z _ _ rfl rfl))) _ q22
      have q24 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q14 _ q17) _ q23
      have q25 := Tropic.spot_intro q3 q13 4 ((x - y) * z) 15 rfl rfl
      have q32 := Tropic.spot_intro q3 q13 1 (Tropic.Step.one q3) 15 rfl rfl
      have q33 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q32)
      have q40 := Tropic.checked q3 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 15 1))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))))))) 15 rfl rfl
      have q53 := fun (q1 : ¬AlmostEq g (x * z) (y * z)) => have q7 := (fun (q6 : ¬Tropic.Cmp q3 g (Tropic.Step.one q3) q4) => q1 (@Iff.mpr _ _ (@Iff.refl _) q6) :); have q9 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q7)
        (Tropic.Step.cmp_z _ _ _ _ q8) :); have q28 := (fun (q12 : ¬Tropic.Cmp q3 (Tropic.Step.two q3) q4 ((x - y) * z)) => have q26 := (Tropic.Lin.plus q3 q13 false q4 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))))
        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 15 7)))))))) (Tropic.Lin.ofZero _ _ false q4 _ q24) (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q25 q12) :); (Tropic.Lin.finish q3 q13 false q4 false (Tropic.Pack.spot (Nat.pow 15 2))
        (@Tropic.spot_intro q3 _ 2 q4 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 15 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))))) (Tropic.Pack.swap
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))))))) (Tropic.Pack.spot (Nat.pow 15 4))) q26 0
        (@Tropic.checked q3 q13 _ 15 rfl rfl) q9 :) :); have q31 := (fun (q11 : Tropic.Good q3 false false (x - y)) => have q29 := (Tropic.Step.prod_left q3 (x - y) z ((x - y) * z) rfl q11 :); (Tropic.Step.cmp_link _ _ _ _
        (Classical.byContradiction q28) q9 q29 :) :); have q34 := (Tropic.Mag.weak _ _ _ _ _ _ q32 _ _ (Tropic.spot_intro q3 q13 2 q4 15 rfl rfl) (Classical.byContradiction q7) (Tropic.Step.cmp_z _ _ _ _ q8) (Tropic.Mag.rootMark q3 g) :);
        have q35 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ g _ q33) _ q34 :); have q37 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q13 2 q4 15 rfl rfl) _ _ q25 (Classical.byContradiction q28) q9
        (Tropic.Mag.twoMark q3 g) :); have q38 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 q13 g _ (@Tropic.Mag.ofMul q3 q13 _ _ (@Tropic.spot_intro q3 q13 0 _ 15 rfl rfl) z _ (Tropic.spot_intro q3 q13 3 z 15 rfl rfl) _ _ q25 rfl
        (@Tropic.Step.cmp_link q3 _ q4 _ (Classical.byContradiction q28) q9))) _ q37 :); have q42 := (fun (q10 : ¬Tropic.Good q3 false false z) => have q36 := (Tropic.Mag.weak _ _ _ _ _ _
        (Tropic.spot_intro q3 q13 3 z 15 rfl rfl) _ _ q32 b q10 (Tropic.Mag.rootMark q3 g) :); have q39 := (Tropic.Mag.plus _ _ _ _ q35 _ (Tropic.Mag.plus _ _ _ _ q36 _ q38) :); have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _
        (Tropic.spot_intro q3 q13 0 (x - y) 15 rfl rfl) _ _ q32 q8 q31 _ q39 q40 :); (Tropic.Mag.finish _ _ q41 :) :); have q43 := (Tropic.Step.prod_right q3 x z (x * z) rfl (Classical.byContradiction q42) :); have q44 := (fun
        (q5 : Tropic.Cmp q3 (Tropic.Step.two q3) q4 (x * z)) => Tropic.Step.cmp_link _ _ _ _ q5 q9 q43 :); have q45 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q3 q13 6 (x * z) 15 rfl rfl) q44 :); have q50 := (fun
        (q2 : ¬Tropic.Cmp q3 (Tropic.Step.two q3) q4 (y * z)) => have q46 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q3 q13 5 (y * z) 15 rfl rfl) q2 :); have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
        (Nat.pow 15 6)) q45 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) q46 :); have q48 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q3 _ _ q4 _ (@Tropic.Lin.radd q3 _ q4 _ (@Tropic.spot_intro q3 _ 2 q4 15 rfl rfl) _ _
        (@Tropic.spot_intro q3 _ 5 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 6 _ 15 rfl rfl) (@Tropic.Op.subRow q3 _ _))) _ q47 :); (Tropic.Lin.finish q3 q13 false q4 false (Tropic.Pack.spot (Nat.pow 15 2))
        (@Tropic.spot_intro q3 _ 2 q4 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) q48 0 (@Tropic.checked q3 q13 _ 15 rfl rfl) q9 :) :); have q51 := (Tropic.Step.prod_right q3 y z (y * z) rfl
        (Classical.byContradiction q42) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q50) q9 q51 :)
      exact Classical.byContradiction q53)

theorem AlmostEq.mul_left (h : x =ₐ[g] y) (b : z ≼ₐ[g] 1) : z*x =ₐ[g] z*y :=
  by rw [mul_comm z, mul_comm z]; exact h.mul_right b

theorem AlmostEq.mul (h : x =ₐ[g] y) (j : z =ₐ[g] w) (a : x ≼ₐ[g] 1) (b : z ≼ₐ[g] 1) :
    x*z =ₐ[g] y*w :=
  (h.mul_right b).trans (j.mul_left (by (set_option backward.isDefEq.respectTransparency false in
                                         rename_i qi1 qi2 qi3
                                         let q2 : Tropic.Kit := { K := K, field := qi1, order := qi2, strict := qi3 }
                                         have q3 := @Iff.mp _ (¬Tropic.Cmp q2 g (Tropic.Step.one q2) (x - y)) (Iff.refl (¬Grow g 1 (x - y))) h
                                         have q5 := Tropic.spot_intro q2 ({ base := 7, env := Tropic.fork q2 1 (Tropic.fork q2 0 (fun h => Tropic.Step.one q2) fun h => y) (Tropic.fork q2 2 (fun h => x - y) fun h => x) }) 2 (x - y) 7 rfl rfl
                                         have q6 := Tropic.spot_intro q2 ({ base := 7, env := Tropic.fork q2 1 (Tropic.fork q2 0 (fun h => Tropic.Step.one q2) fun h => y) (Tropic.fork q2 2 (fun h => x - y) fun h => x) }) 1 y 7 rfl rfl
                                         have q7 := Tropic.spot_intro q2 ({ base := 7, env := Tropic.fork q2 1 (Tropic.fork q2 0 (fun h => Tropic.Step.one q2) fun h => y) (Tropic.fork q2 2 (fun h => x - y) fun h => x) }) 3 x 7 rfl rfl
                                         have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (Tropic.Op.subRow q2 x y)
                                         have q9 := Tropic.Lin.ofZero _ _ false y _ (Tropic.Lin.rzNeg _ _ _ q8)
                                         have q18 := Tropic.spot_intro q2 ({ base := 7, env := Tropic.fork q2 1 (Tropic.fork q2 0 (fun h => Tropic.Step.one q2) fun h => y) (Tropic.fork q2 2 (fun h => x - y) fun h => x) }) 0
                                           (Tropic.Step.one q2) 7 rfl rfl
                                         have q20 := Tropic.checked q2 ({ base := 7, env := Tropic.fork q2 1 (Tropic.fork q2 0 (fun h => Tropic.Step.one q2) fun h => y) (Tropic.fork q2 2 (fun h => x - y) fun h => x) }) (Tropic.Pack.plus
                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap
                                           (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                         have q22 := fun (q1 : ¬Grow g y 1) => have q13 := (fun (q10 : Tropic.Cmp q2 (Tropic.Step.two q2) y x) => have q11 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q2 _ g g x _ q7 _ _
                                           (@Tropic.spot_intro q2 _ 0 _ 7 rfl rfl) a (@Tropic.Step.cmp_link q2 _ y x q10 (@Tropic.Step.cmp_z q2 g y _ q1)) (@Tropic.Mag.rootMark q2 g)) _ (@Tropic.Mag.weak q2 _ g _ y _ q6 x _ q7 q10
                                           (@Tropic.Step.cmp_z q2 g y _ q1) (@Tropic.Mag.twoMark q2 g)) :); have q12 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q2 _ 0 _ 7 rfl rfl) _ _ q6 q1 (Tropic.Step.cmp_z _ _ _ _ q3) _ q11
                                           (@Tropic.checked q2 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q12 :) :); have q16 := (fun (q4 : ¬Tropic.Cmp q2 (Tropic.Step.two q2) y (x - y)) => have q14 := (Tropic.Lin.plus _ _ _ _
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q7 q13) (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q5 q4) :);
                                           (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q2 _ 1 y 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q9 _ q14) 0 (@Tropic.checked q2 _ _ 7 rfl rfl) (Tropic.Step.cmp_z q2 g y
                                           (Tropic.Step.one q2) q1) :) :); have q17 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q16) (Tropic.Step.cmp_z q2 g y (Tropic.Step.one q2) q1) :); have q19 := (Tropic.Mag.plus _ _ _ _
                                           (Tropic.Mag.strong _ _ g _ _ _ q5 _ _ q18 q3 q17) _ (@Tropic.Mag.weak q2 _ g _ y _ q6 _ _ q5 (Classical.byContradiction q16) (Tropic.Step.cmp_z q2 g y (Tropic.Step.one q2) q1)
                                           (@Tropic.Mag.twoMark q2 g)) :); have q21 := (Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ q6 q1 (Tropic.Step.cmp_z _ _ _ _ q3) _ q19 q20 :); (Tropic.Mag.finish _ _ q21 :)
                                         exact Classical.byContradiction q22)))

theorem AlmostEq.pow (h : x =ₐ[g] y) (a : x ≼ₐ[g] 1) (n : ℕ) :
    x^n =ₐ[g] y^n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact .refl _
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul h (by simpa using a.pow n) a

scoped instance : Trans (Grow g) (Grow g) (Grow g) := ⟨Grow.trans⟩
scoped instance : Trans (Grow g) (Much g) (Much g) := ⟨Grow.trans_much⟩
scoped instance : Trans (Much g) (Grow g) (Much g) := ⟨Much.trans_grow⟩
scoped instance : Trans (Much g) (Much g) (Much g) := ⟨Much.trans⟩

scoped instance : Trans (AlmostLE g) (AlmostLE g) (AlmostLE g) := ⟨AlmostLE.trans⟩
scoped instance : Trans (AlmostEq g) (AlmostEq g) (AlmostEq g) := ⟨AlmostEq.trans⟩
scoped instance : Trans (AlmostLE g) (AlmostEq g) (AlmostLE g) :=
  ⟨fun h j => h.trans j.le⟩
scoped instance : Trans (AlmostEq g) (AlmostLE g) (AlmostLE g) :=
  ⟨fun h j => h.le.trans j⟩

scoped instance : Trans ((· ≤ ·) : K → K → Prop) (AlmostLE g) (AlmostLE g) :=
  ⟨fun h j => (AlmostLE.of_le h).trans j⟩
scoped instance : Trans (AlmostLE g) ((· ≤ ·) : K → K → Prop) (AlmostLE g) :=
  ⟨fun h j => h.trans (.of_le j)⟩
scoped instance : Trans ((· ≤ ·) : K → K → Prop) (AlmostEq g) (AlmostLE g) :=
  ⟨fun h j => (AlmostLE.of_le h).trans j.le⟩
scoped instance : Trans (AlmostEq g) ((· ≤ ·) : K → K → Prop) (AlmostLE g) :=
  ⟨fun h j => h.le.trans (.of_le j)⟩

end OAI.NumberTheory.RankCircuits.Growth
