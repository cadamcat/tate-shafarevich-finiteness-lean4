-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.Range

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096

set_option allowUnsafeReducibility true
attribute [local reducible] HX.Knobs.prod HX.Knobs.pi FQ.Input.pair FQ.Input.pairShape FQ.Input.reg
open HX.Knobs

variable {z : Input} {a b : z.sig.Wire}

abbrev lip (z : Input) := z.G.res z.L
abbrev disc (z : Input) := z.G.res z.d

theorem lip_nonneg : 0 ≤ lip z := by unfold lip; (set_option backward.isDefEq.respectTransparency false in
                                                  have q2 := And.right (@And.right _ _ (@And.right _ _ (@Input.j_size z)))
                                                  have q3 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G (Input.L z)) (And.right q2)
                                                  have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                  let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                  let q6 := Tropic.Step.one q5
                                                  let q7 := Scale.R.val (Scale.res z.G (Input.L z))
                                                  let q8 := Input.L z - q7
                                                  have q9 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v z.G) q6 q8) (@Iff.refl _) q3
                                                  let q11 := Tropic.Op.sub q5 (Input.J z) (Input.l z)
                                                  let q12 := Tropic.Op.sub q5 (Input.l z) (Input.L z)
                                                  let q13 : (Tropic.Basis q5) := { base := 15, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => q6) (Tropic.fork q5 2 (fun h => Input.J z) fun h => q7))
                                                                                     (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Input.L z) fun h => q11) (Tropic.fork q5 6 (fun h => Input.l z) fun h => q12)) }
                                                  have q14 := Tropic.spot_intro q5 q13 4 (Input.L z) 15 rfl rfl
                                                  have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q13 0 q8 15 rfl rfl) _ _ (Tropic.spot_intro q5 q13 3 q7 15 rfl rfl) _ _ q14 (Tropic.Op.subRow q5 (Input.L z) q7)
                                                  have q16 := Tropic.spot_intro q5 q13 6 (Input.l z) 15 rfl rfl
                                                  have q17 := Tropic.spot_intro q5 q13 2 (Input.J z) 15 rfl rfl
                                                  have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q13 5 q11 15 rfl rfl) _ _ q16 _ _ q17 (Tropic.Op.subRow q5 (Input.J z) (Input.l z))
                                                  have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q13 7 q12 15 rfl rfl) _ _ q14 _ _ q16 (Tropic.Op.subRow q5 (Input.l z) (Input.L z))
                                                  have q20 := Tropic.Lin.rzPlus _ _ _ q15 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q19)
                                                  have q26 := And.left (@And.right _ _ (@And.right _ _ (@Input.j_size z)))
                                                  have q27 := @Iff.mp _ (Tropic.Good q5 true true q11) (Tropic.Op.leSub q5 (Input.J z) (Input.l z)) q26
                                                  have q28 := Tropic.Lin.ofGood q5 q13 true (Input.J z) true q11 (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.spot_intro q5 q13 5 q11 15 rfl rfl) q27
                                                  have q29 := @Iff.mp _ (Tropic.Good q5 true true q12) (Tropic.Op.leSub q5 (Input.l z) (Input.L z)) (And.left q2)
                                                  have q30 := Tropic.Lin.ofGood _ _ _ (Input.J z) _ _ _ (Tropic.spot_intro q5 q13 7 q12 15 rfl rfl) q29
                                                  have q31 := Tropic.Lin.plus q5 q13 true (Input.J z) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) q28 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) q30
                                                  have q35 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                  let q36 := Tropic.Step.two q5
                                                  have q37 := @Iff.mp _ (¬Tropic.Cmp q5 q36 (Input.J z) q6) (Iff.refl (¬Grow 2 (Input.J z) 1)) (@And.left _ _ (@Input.j_size z))
                                                  have q38 := fun (q33 : Tropic.Good q5 true true (Input.J z)) => have q34 := (Tropic.Step.sign_zero q5 (Input.J z) (@And.left _ _ (@And.right _ _ (@Input.j_size z))) q33 :);
                                                    (Tropic.Step.cmp_z _ _ _ _ q37 q34 :)
                                                  have q43 := Tropic.Mag.strong _ _ (Scale.v z.G) _ _ _ (Tropic.spot_intro q5 q13 1 q6 15 rfl rfl) _ _ q17 q37 (Tropic.Step.cmp_z _ _ _ _ q9)
                                                  have q46 := Tropic.checked q5 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap
                                                    (Tropic.Pack.spot (Nat.pow 15 2)))))) 15 rfl rfl
                                                  have q48 := fun (q1 : ¬0 ≤ Scale.res z.G (Input.L z)) => have q22 := (fun (q21 : Tropic.Good q5 true false q7) => q1 (@Iff.mpr _ _ (@RTrop.le _ _ _) q21) :);
                                                    have q23 := (Tropic.Lin.ofGood _ _ true (Input.J z) true _ _ (Tropic.spot_intro q5 q13 3 q7 15 rfl rfl) (Tropic.Step.sign_cover _ _ q22) :); have q24 := (Tropic.Lin.plus _ _ _ _ _
                                                    (Tropic.Lin.ofZero _ _ true (Input.J z) _ q20) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) q23 :); have q40 := (fun (q10 : ¬Tropic.Promo q5 true (Input.J z) q8) =>
                                                    have q25 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q13 0 q8 15 rfl rfl) q10 :); have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 15 0))) q25 _ q31 :); (Tropic.Lin.finish q5 q13 true (Input.J z) true (Tropic.Pack.spot (Nat.pow 15 2)) (@Tropic.spot_intro q5 _ 2 _ 15 rfl rfl) (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))))
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q32) 0 (@Tropic.checked q5 q13 _ 15 rfl rfl) q38 :) :);
                                                    have q41 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q40) :); have q42 := (Tropic.Step.cmp_link _ q36 _ _ q41 (Tropic.Step.cmp_z _ _ _ _ q37) :);
                                                    have q44 := (Tropic.Mag.weak _ _ _ q36 _ _ q17 _ _ (Tropic.spot_intro q5 q13 0 q8 15 rfl rfl) q41 (Tropic.Step.cmp_z _ _ _ _ q37) (Tropic.Mag.twoMark q5 (Scale.v z.G)) :);
                                                    have q45 := (Tropic.Mag.plus q5 q13 (Scale.v z.G) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) q43 (Tropic.Pack.plus
                                                    (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) q44 :); have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q13 0 q8 15 rfl rfl) _ _
                                                    (Tropic.spot_intro q5 q13 1 q6 15 rfl rfl) q9 q42 _ q45 q46 :); (Tropic.Mag.finish _ _ q47 :)
                                                  exact Classical.byContradiction q48)
set_option maxHeartbeats 4000000 in
theorem disc_nonneg : 0 ≤ disc z := by unfold disc; (set_option backward.isDefEq.respectTransparency false in
                                                     let q2 := Scale.res z.G (Input.d z)
                                                     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                     let q6 := Scale.v z.G
                                                     let q7 := Tropic.Step.one q5
                                                     let q9 := Scale.R.val q2
                                                     let q13 := Input.d z - q9
                                                     let q14 := @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q9
                                                     let q15 := (Input.l z)⁻¹
                                                     let q16 := Tropic.Op.sub q5 (Input.J z) (Input.l z)
                                                     let q17 : (Tropic.Basis q5) := { base := 13, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q13) fun h => q7) (Tropic.fork q5 2 (fun h => q14) (Tropic.fork q5 3
                                                                                        (fun h => q9) fun h => Input.d z))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Input.l z) (Tropic.fork q5 6 (fun h => q15) fun h => Input.J z))
                                                       (Tropic.fork q5 8 (fun h => q16) (Tropic.fork q5 9 (fun h => Tropic.Op.sub q5 (Input.d z) q15) fun h => Tropic.Step.zero q5))) }
                                                     have q18 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q17 1 q7 13 rfl rfl)
                                                     have q19 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q6 _ q18) 2
                                                     have q20 := Tropic.spot_intro q5 q17 5 (Input.l z) 13 rfl rfl
                                                     have q22 := Tropic.spot_intro q5 q17 7 (Input.J z) 13 rfl rfl
                                                     have q23 := And.left (@And.right _ _ (@And.right _ _ (@Input.j_size z)))
                                                     have q24 := @Iff.mp _ (Tropic.Good q5 true true q16) (Tropic.Op.leSub q5 (Input.J z) (Input.l z)) q23
                                                     have q25 := Tropic.Lin.ofGood _ _ _ (Input.J z) _ _ _ (Tropic.spot_intro q5 q17 8 q16 13 rfl rfl) q24
                                                     have q30 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                     let q31 := Tropic.Step.two q5
                                                     have q32 := @Iff.mp _ (¬Tropic.Cmp q5 q31 (Input.J z) q7) (Iff.refl (¬Grow 2 (Input.J z) 1)) (@And.left _ _ (@Input.j_size z))
                                                     have q33 := fun (q28 : Tropic.Good q5 true true (Input.J z)) => have q29 := (Tropic.Step.sign_zero q5 (Input.J z) (@And.left _ _ (@And.right _ _ (@Input.j_size z))) q28 :);
                                                       (Tropic.Step.cmp_z _ _ _ _ q32 q29 :)
                                                     have q35 := fun (q21 : ¬Tropic.Promo q5 true (Input.J z) (Input.l z)) => have q26 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))
                                                       (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q20 q21) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8))) q25 :); have q27 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q17 _ _ _
                                                       (@Tropic.Lin.radd q5 q17 q16 _ (@Tropic.spot_intro q5 q17 8 q16 13 rfl rfl) _ _ q20 _ _ q22 (@Tropic.Op.subRow q5 _ _))) _ q26 :);
                                                       (Tropic.Lin.finish q5 q17 true (Input.J z) true (Tropic.Pack.spot (Nat.pow 13 7)) q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 8))
                                                          (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap
                                                          (Tropic.Pack.spot (Nat.pow 13 8))))) q27 0 (@Tropic.checked q5 q17 _ 13 rfl rfl) q33 :)
                                                     have q36 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q35)
                                                     have q37 := Tropic.Step.cmp_link _ q31 _ _ q36 (Tropic.Step.cmp_z _ _ _ _ q32)
                                                     have q38 := Tropic.Mag.ofInv _ _ _ _ q20 _ _ (Tropic.spot_intro q5 q17 6 q15 13 rfl rfl) rfl q37
                                                     have q39 := Tropic.Mag.ofUnit _ _ q6 _ (Tropic.Mag.negUnit _ _ _ q38)
                                                     have q41 := Tropic.Mag.weak _ _ _ q31 _ _ q22 _ _ q20 q36 (Tropic.Step.cmp_z _ _ _ _ q32) (Tropic.Mag.twoMark q5 q6)
                                                     have q42 := Tropic.spot_intro q5 q17 4 (Input.d z) 13 rfl rfl
                                                     have q45 := Tropic.spot_intro q5 q17 9 (Tropic.Op.sub q5 (Input.d z) q15) 13 rfl rfl
                                                     have q46 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ q15) (@Input.d_eq z))
                                                     have q47 := Tropic.Lin.ofGood _ _ _ (Input.d z) _ _ _ q45 q46
                                                     have q52 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzNeg q5 q17 _ (@Tropic.Lin.radd q5 q17 _ _ q45 q15 _ (Tropic.spot_intro q5 q17 6 q15 13 rfl rfl) _ _ q42
                                                       (@Tropic.Op.subRow q5 _ q15)))
                                                     have q53 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ q15) (@Input.d_eq z))
                                                     have q57 := fun (q55 : Tropic.Good q5 true true q15) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q35) (@Iff.mp _ _ (@Tropic.Step.inv_good q5 _ q15 rfl _ _) q55)
                                                     have q59 := fun (q51 : ¬Tropic.Cmp q5 q31 q15 (Input.d z)) => have q54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))
                                                       (Tropic.Lin.ofSmall _ _ true _ true _ _ q42 q51) (Tropic.Pack.spot (Nat.pow 13 9)) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q45 q53) :);
                                                       (Tropic.Lin.finish q5 q17 true q15 true (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.spot_intro q5 q17 6 q15 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 9)) (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                          (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.spot (Nat.pow 13 9)))) (Tropic.Lin.plus _ _ _ _ _ q52 _ q54) 0 (@Tropic.checked q5 q17 _ 13 rfl rfl) q57 :)
                                                     have q62 := fun (q60 : Tropic.Good q5 false false q15) => Tropic.Step.cmp_link _ q31 _ _ q36 (Tropic.Step.cmp_z _ _ _ _ q32) (@Iff.mp _ _ (@Tropic.Step.inv_good q5 _ q15 rfl _ _) q60)
                                                     have q64 := Tropic.Lin.ofZero _ _ true (Input.d z) _ (@Tropic.Lin.rzNeg q5 q17 _ (@Tropic.Lin.radd q5 q17 _ _ q45 q15 _ (Tropic.spot_intro q5 q17 6 q15 13 rfl rfl) _ _ q42
                                                       (@Tropic.Op.subRow q5 _ q15)))
                                                     have q67 := fun (q65 : ¬Tropic.Good q5 true false q15) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q35) (@Iff.mp _ _ (@Tropic.Step.inv_good q5 _ q15 rfl _ _)
                                                       (@Tropic.Step.sign_cover q5 q15 q65))
                                                     have q68 := Tropic.Lin.ofGood _ _ _ (Input.d z) _ _ _ (Tropic.spot_intro q5 q17 6 q15 13 rfl rfl) (Classical.byContradiction q67)
                                                     have q69 := Tropic.Lin.ofGood _ _ _ (Input.d z) _ _ _ q45 q53
                                                     have q70 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 6)) q68 (Tropic.Pack.spot (Nat.pow 13 9)) q69
                                                     have q72 := fun (q63 : ¬Tropic.Good q5 true false (Input.d z)) => Tropic.Lin.finish q5 q17 true (Input.d z) false (Tropic.Pack.spot (Nat.pow 13 4)) q42 (Tropic.Pack.plus (Tropic.Pack.swap
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 9)) (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 9)))) (Tropic.Lin.plus _ _ _ _ _ q64 _ q70) 0 (@Tropic.checked q5 q17 _ 13 rfl rfl) q63
                                                     have q75 := fun (q50 : Tropic.Good q5 true true (Input.d z)) => have q73 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q72) q50 :);
                                                       (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q59) q62 q73 :)
                                                     have q77 := fun (q43 : ¬Tropic.Cmp q5 q31 (Input.d z) q15) => have q44 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q17 6 q15 13 rfl rfl) q43 :);
                                                       have q48 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) q44 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 9))) q47 :);
                                                       have q49 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q17 _ _ _ (@Tropic.Lin.radd q5 q17 _ _ (@Tropic.spot_intro q5 q17 9 _ 13 rfl rfl) q15 _
                                                       (Tropic.spot_intro q5 q17 6 q15 13 rfl rfl) _ _ q42 (@Tropic.Op.subRow q5 _ q15))) _ q48 :);
                                                       (Tropic.Lin.finish q5 q17 true (Input.d z) true (Tropic.Pack.spot (Nat.pow 13 4)) q42 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 9))
                                                          (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap
                                                          (Tropic.Pack.spot (Nat.pow 13 9))))) q49 0 (@Tropic.checked q5 q17 _ 13 rfl rfl) q75 :)
                                                     have q78 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q59) q62
                                                     have q79 := Tropic.Mag.weak _ _ _ _ _ _ q42 _ _ (Tropic.spot_intro q5 q17 6 q15 13 rfl rfl) (Classical.byContradiction q77) q78 (Tropic.Mag.twoMark q5 q6)
                                                     have q89 := fun (q87 : Tropic.Promo q5 false q9 (Input.d z)) => Tropic.Step.promo_sign _ _ _ _ q87 (Classical.byContradiction q72)
                                                     have q109 := Tropic.Lin.ofZero _ _ false q14 _ (@Tropic.Lin.rzNeg q5 q17 _ (@Tropic.Lin.radd q5 q17 q14 _ (Tropic.spot_intro q5 q17 2 q14 13 rfl rfl) q9 _
                                                       (Tropic.spot_intro q5 q17 3 q9 13 rfl rfl) _ _ (@Tropic.spot_intro q5 q17 10 _ 13 rfl rfl) (@Tropic.Op.subRow q5 _ q9)))
                                                     have q110 := Tropic.spot_intro q5 q17 10 (Tropic.Step.zero q5) 13 rfl rfl
                                                     have q111 := Tropic.Lin.ofGood _ _ false q14 true _ _ q110 rfl
                                                     have q119 := Tropic.checked q5 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0))
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))))) 13 rfl rfl
                                                     have q121 := fun (q1 : ¬0 ≤ q2) => have q11 := (fun (q8 : Tropic.Good q5 false false q9) => have q10 := (@Iff.mpr _ (Tropic.Good q5 true false q9) (@RTrop.le z.G 0 q2)
                                                       (Tropic.Step.of_zero q5 q9 false q8) :); (q1 q10 :) :); have q12 := (Tropic.Step.cmp_link q5 q6 q9 q7 (@Scale.R.mod z.G q2) q11 :); have q40 := (Tropic.Mag.strong _ _ q6 _ _ _
                                                       (Tropic.spot_intro q5 q17 1 q7 13 rfl rfl) _ _ q22 q32 q12 :); have q80 := (Tropic.Mag.plus _ _ _ _ q40 _ (Tropic.Mag.plus _ _ _ _ q41 _ q79) :); have q81 := (Tropic.Mag.plus _ _ _ _
                                                       (Tropic.Mag.plus _ _ _ _ q19 _ q39) _ q80 :); have q83 := (fun (q3 : ¬Tropic.Cmp q5 q6 (Input.d z) q7) => have q82 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                       (@Tropic.spot_intro q5 _ 1 q7 13 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 4 _ 13 rfl rfl) q3 q12 _ q81 (@Tropic.checked q5 q17 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q82 :) :);
                                                       have q84 := (Tropic.Op.impApp _ _ (@Scale.res_approx z.G (Input.d z)) (Classical.byContradiction q83) :); have q85 := (@Iff.mp _ (¬Tropic.Cmp q5 q6 q7 q13) (@Iff.refl _) q84 :);
                                                       have q94 := (fun (q93 : Tropic.Good q5 true false q9) => q1 (@Iff.mpr _ _ (@RTrop.le z.G 0 q2) q93) :); have q96 := (fun (q86 : ¬Tropic.Promo q5 true q9 q13) =>
                                                       have q90 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q17 0 q13 13 rfl rfl) q86 :); have q91 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 4))
                                                       (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q42 q89) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q90 :); have q92 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q17 _ q9 _
                                                       (@Tropic.Lin.radd q5 q17 q13 _ (@Tropic.spot_intro q5 q17 0 q13 13 rfl rfl) q9 _ (Tropic.spot_intro q5 q17 3 q9 13 rfl rfl) _ _ q42 (@Tropic.Op.subRow q5 _ q9))) _ q91 :);
                                                       (Tropic.Lin.finish q5 q17 true q9 false (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.spot_intro q5 q17 3 q9 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4))
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))) q92 0 (@Tropic.checked q5 q17 _ 13 rfl rfl) q94 :) :); have q97 := (Tropic.Step.promo_cmp _ _ _ _
                                                       (Classical.byContradiction q96) :); have q102 := (fun (q99 : @Eq (Obj.El (fixed ℝ)) (@Scale.R.val z.G 0) q9) => have q100 := (Tropic.Step.of_zero q5 q9 false (@Iff.mp _ _
                                                       (@Tropic.Op.eqZero q5 q9) q99) :); have q101 := (@Iff.mpr _ (Tropic.Good q5 true false q9) (@RTrop.le z.G 0 q2) q100 :); (q1 q101 :) :); have q103 := (Tropic.Op.impApp _ _
                                                       (@Scale.R.gap z.G 0 q2) (Iff.mpr (@Iff.refl _) q102) :); have q105 := (fun (q98 : ¬Tropic.Cmp q5 q6 q7 q14) => @Iff.mp _ (¬¬Grow q6 1 q14) (@Iff.refl _) q103 (@Iff.mpr _ _
                                                       (@Iff.refl _) q98) :); have q106 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q17 1 q7 13 rfl rfl) _ _ (Tropic.spot_intro q5 q17 2 q14 13 rfl rfl)
                                                       (Classical.byContradiction q105) q12 (Tropic.Mag.rootMark q5 q6) :); have q107 := (Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q5 q17 3 q9 13 rfl rfl) _ _
                                                       (Tropic.spot_intro q5 q17 0 q13 13 rfl rfl) q97 q11 (Tropic.Mag.twoMark q5 q6) :); have q114 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q105) q12 :); have q116 := (fun
                                                       (q108 : ¬Tropic.Cmp q5 q31 q14 q9) => have q112 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q17 3 q9 13 rfl rfl) q108 :); have q113 := (Tropic.Lin.plus _ _ _ _
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 10))) q111 (Tropic.Pack.spot (Nat.pow 13 3)) q112 :); (Tropic.Lin.finish q5 q17 false q14 true (Tropic.Pack.spot (Nat.pow 13 2))
                                                       (Tropic.spot_intro q5 q17 2 q14 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3)))
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 10))) (Tropic.Pack.spot (Nat.pow 13 3))))
                                                       (Tropic.Lin.plus _ _ _ _ _ q109 _ q113) 0 (@Tropic.checked q5 q17 _ 13 rfl rfl) q114 :) :); have q117 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q17 2 q14 13 rfl rfl) _ _
                                                       (Tropic.spot_intro q5 q17 3 q9 13 rfl rfl) (Classical.byContradiction q116) q114 (Tropic.Mag.twoMark q5 q6) :); have q118 := (Tropic.Mag.plus _ _ _ _ q106 _
                                                       (Tropic.Mag.plus _ _ _ _ q107 _ q117) :); have q120 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q17 0 q13 13 rfl rfl) _ _ (Tropic.spot_intro q5 q17 1 q7 13 rfl rfl) q85
                                                       (Tropic.Step.cmp_link _ q31 _ _ q97 q11) _ q118 q119 :); (Tropic.Mag.finish _ _ q120 :)
                                                     exact Classical.byContradiction q121)

theorem reads_slack_zero (ω : Oracle.Eye) (a : z.Reg) :
    Reads z ω (iconst _ (slack a)) 0 :=
  ⟨Oracle.bounded_const _, by rw [Oracle.Observer.eval_const]; unfold slack; (set_option backward.isDefEq.respectTransparency false in
                                                                              let q2 := Scale.v z.G
                                                                              let q3 := Input.Gbig z
                                                                              let q4 := Input.sz z a / q3
                                                                              let q5 := (Input.M z)⁻¹ + q4
                                                                              have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                              let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                                              let q8 := Tropic.Step.one q7
                                                                              have q9 := @Iff.mp _ (¬Tropic.Cmp q7 q2 q3 q8) (@Iff.refl _) (And.left (@And.right _ _ (@Input.g_size z)))
                                                                              have q12 := fun (q10 : Tropic.Good q7 false false q8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q10)
                                                                              let q13 := Tropic.Op.inv q7 q3
                                                                              let q14 := @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ q5 (@Scale.R.val z.G 0)
                                                                              let q15 := Tropic.Step.zero q7
                                                                              let q16 := Tropic.Op.sub q7 q3 (Input.M z)
                                                                              let q17 : (Tropic.Basis q7) := { base := 15, env := Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q3) (Tropic.fork q7 2 (fun h =>
                                                                                                                 q13) (Tropic.fork q7 3 (fun h => Input.sz z a) fun h => q4))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => q14)
                                                                                (Tropic.fork q7 6 (fun h => (Input.M z)⁻¹) fun h => q5)) (Tropic.fork q7 8 (fun h => q15) (Tropic.fork q7 9 (fun h => Input.M z) fun h => q16))) }
                                                                              have q18 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q7 q17 1 q3 15 rfl rfl) _ _ (Tropic.spot_intro q7 q17 2 q13 15 rfl rfl) (@Eq.refl (Hy ℝ) q13)
                                                                                (Tropic.Step.cmp_z _ _ _ _ q9)
                                                                              have q19 := Tropic.Mag.ofUnit _ _ q2 _ (Tropic.Mag.negUnit _ _ _ q18)
                                                                              have q20 := Tropic.spot_intro q7 q17 3 (Input.sz z a) 15 rfl rfl
                                                                              let q22 := Tropic.Step.two q7
                                                                              have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q17 5 q14 15 rfl rfl) _ _ (Tropic.spot_intro q7 q17 8 q15 15 rfl rfl) _ _
                                                                                (Tropic.spot_intro q7 q17 7 q5 15 rfl rfl) (Tropic.Op.subRow q7 q5 q15)
                                                                              have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q17 _ (@Tropic.Lin.radd q7 q17 _ _ (@Tropic.spot_intro q7 q17 6 _ 15 rfl rfl) q4 _
                                                                                (Tropic.spot_intro q7 q17 4 q4 15 rfl rfl) q5 _ (@Tropic.spot_intro q7 q17 7 q5 15 rfl rfl) rfl)) _ q23
                                                                              have q25 := Tropic.Lin.ofGood _ _ false q14 true _ _ (Tropic.spot_intro q7 q17 8 q15 15 rfl rfl) rfl
                                                                              have q26 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q14 _ q24) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) q25
                                                                              have q27 := Tropic.spot_intro q7 q17 6 ((Input.M z)⁻¹) 15 rfl rfl
                                                                              have q29 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q17 0 q8 15 rfl rfl)
                                                                              have q30 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q2 _ q29) 2
                                                                              have q31 := Tropic.spot_intro q7 q17 9 (Input.M z) 15 rfl rfl
                                                                              have q33 := @Iff.mp _ (Tropic.Good q7 true true q16) (Tropic.Op.leSub q7 q3 (Input.M z)) (And.right (@And.right _ _ (@Input.g_size z)))
                                                                              have q34 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ (Tropic.spot_intro q7 q17 10 q16 15 rfl rfl) q33
                                                                              have q38 := Iff.mpr (Tropic.Step.inv_good q7 q3 q13 rfl true false) (@And.left _ _ (@Input.g_size z))
                                                                              have q41 := fun (q37 : Tropic.Good q7 true true q3) => have q39 := (Iff.mpr (Tropic.Step.inv_good q7 q3 q13 rfl true true) q37 :); have q40 := (Iff.mp
                                                                                (Tropic.Step.inv_good q7 q3 q13 rfl false false) (Tropic.Step.sign_zero _ _ q38 q39) :); (Tropic.Step.cmp_z _ _ _ _ q9 q40 :)
                                                                              have q43 := fun (q32 : ¬Tropic.Promo q7 true q3 (Input.M z)) => have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9)))
                                                                                (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q31 q32) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))) q34 :); have q36 := (Tropic.Lin.plus _ _ _ _ _
                                                                                (@Tropic.Lin.ofZero q7 q17 _ q3 _ (@Tropic.Lin.radd q7 q17 q16 _ (@Tropic.spot_intro q7 q17 10 q16 15 rfl rfl) _ _ q31 q3 _
                                                                                (Tropic.spot_intro q7 q17 1 q3 15 rfl rfl) (@Tropic.Op.subRow q7 q3 _))) _ q35 :);
                                                                                (Tropic.Lin.finish q7 q17 true q3 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q7 q17 1 q3 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.Pack.spot (Nat.pow 15 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))
                                                                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))))) q36 0
                                                                                   (@Tropic.checked q7 q17 _ 15 rfl rfl) q41 :)
                                                                              have q44 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q43)
                                                                              have q45 := Tropic.Step.cmp_link _ q22 _ _ q44 (Tropic.Step.cmp_z _ _ _ _ q9)
                                                                              have q46 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofInv _ _ _ _ q31 _ _ q27 rfl q45)
                                                                              have q47 := Tropic.Mag.ofUnit _ _ q2 _ q46
                                                                              have q71 := Tropic.checked q7 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))
                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1))
                                                                                (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap
                                                                                (Tropic.Pack.spot (Nat.pow 15 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus
                                                                                (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))))))) 15 rfl rfl
                                                                              have q73 := fun (q1 : @Not (@AlmostEq (Obj.El (fixed ℝ)) _ _ q2 q5 (@Scale.R.val z.G 0))) => have q49 := (fun (q48 : ¬Tropic.Cmp q7 q2 q8 q14) => q1 (@Iff.mpr _ _
                                                                                (@Iff.refl _) q48) :); have q50 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q17 0 q8 15 rfl rfl) _ _ (Tropic.spot_intro q7 q17 5 q14 15 rfl rfl)
                                                                                (Classical.byContradiction q49) q12 (Tropic.Mag.rootMark q7 q2) :); have q54 := (fun (q28 : Tropic.Cmp q7 q22 q14 (Input.M z)⁻¹) =>
                                                                                have q51 := (Tropic.Mag.plus _ _ _ _ q50 _ (@Tropic.Mag.plus q7 q17 q2 _ (@Tropic.Mag.weak q7 q17 q2 q22 q3 _
                                                                                (Tropic.spot_intro q7 q17 1 q3 15 rfl rfl) _ _ q31 q44 (Tropic.Step.cmp_z _ _ _ _ q9) (@Tropic.Mag.twoMark q7 q2)) _ (@Tropic.Mag.weak q7 q17 q2 q22 q14 _
                                                                                (Tropic.spot_intro q7 q17 5 q14 15 rfl rfl) _ _ q27 q28 (@Tropic.Step.cmp_link q7 q2 q8 q14 (Classical.byContradiction q49) q12)
                                                                                (@Tropic.Mag.twoMark q7 q2))) :); have q52 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q30 _ q47) _ q51 :);
                                                                                have q53 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q17 0 q8 15 rfl rfl) _ _ (Tropic.spot_intro q7 q17 1 q3 15 rfl rfl) q9 q12 _ q52
                                                                                (@Tropic.checked q7 q17 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q53 :) :); have q57 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q49) q12 :);
                                                                                have q59 := (fun (q21 : ¬Tropic.Cmp q7 q22 q14 q4) => have q55 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q17 4 q4 15 rfl rfl) q21 :);
                                                                                have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q27 q54) (Tropic.Pack.spot
                                                                                (Nat.pow 15 4)) q55 :); (Tropic.Lin.finish q7 q17 false q14 false (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.spot_intro q7 q17 5 q14 15 rfl rfl)
                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot
                                                                                (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot
                                                                                (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))) (Tropic.Pack.plus
                                                                                (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Lin.plus _ _ _ _ _ q26 _ q56) 0 (@Tropic.checked q7 q17 _ 15 rfl rfl) q57 :) :);
                                                                                have q60 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q59) q57 :); have q61 := (Tropic.Mag.ofMul _ _ _ _ q20 _ _
                                                                                (Tropic.spot_intro q7 q17 2 q13 15 rfl rfl) _ _ (Tropic.spot_intro q7 q17 4 q4 15 rfl rfl) (Tropic.Op.divRow q7 (Input.sz z a) q3) q60 :);
                                                                                have q62 := (Tropic.Mag.ofUnit _ _ q2 _ q61 :); have q63 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ q2 _ (@Tropic.Mag.ofOne q7 _ _
                                                                                (@Tropic.spot_intro q7 _ 0 q8 15 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q19 _ q62) :); have q67 := (fun (q64 : Tropic.Good q7 false false (Input.sz z a)) =>
                                                                                have q65 := (Tropic.Step.prod_left q7 (Input.sz z a) q13 q4 (Tropic.Op.divRow q7 (Input.sz z a) q3) q64 :); (Tropic.Step.cmp_link _ _ _ _
                                                                                (Classical.byContradiction q59) q57 q65 :) :); have q68 := (Tropic.Mag.weak _ _ _ _ _ _ q20 _ _ (Tropic.spot_intro q7 q17 0 q8 15 rfl rfl) (And.right
                                                                                (Input.sz_mod z a)) q67 (Tropic.Mag.rootMark q7 q2) :); have q69 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q17 5 q14 15 rfl rfl) _ _
                                                                                (Tropic.spot_intro q7 q17 4 q4 15 rfl rfl) (Classical.byContradiction q59) q57 (Tropic.Mag.twoMark q7 q2) :); have q70 := (Tropic.Mag.plus _ _ _ _ q50 _
                                                                                (Tropic.Mag.plus _ _ _ _ q68 _ q69) :); have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q17 0 q8 15 rfl rfl) _ _
                                                                                (Tropic.spot_intro q7 q17 1 q3 15 rfl rfl) q9 q12 _ (Tropic.Mag.plus _ _ _ _ q63 _ q70) q71 :); (Tropic.Mag.finish _ _ q72 :)
                                                                              exact Classical.byContradiction q73)⟩

namespace Batch

variable (ω : Oracle.Eye) (x y : Batch a)

/-- Total fee reader. -/
def wallet : Oracle.Read :=
  Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Bundle (Catalog.tokens (delta% (delta% ρ.1).2).C) (delta% ρ.2)) (fun ρ => Oracle.World → ℝ) (fun ρ w => SlotList.total (delta% ρ.2).l
    ((delta% (delta% (delta% ρ.1).1).2).reader.fee w)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Bundle (Catalog.tokens (delta% (delta% ρ.1).2).C) (delta% ρ.2)) (batches a) (Transfer.Prog.push
    ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1)) x) Oracle.Read (by
      (set_option backward.isDefEq.respectTransparency false in
       have q25 := fun (q1 : ShelfModel.Stage) => have q23 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q21 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
         (q6 : Rep q4.stage a.val q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
         have q8 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q8 :); have q20 := (fun
         (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q10.run i))).C) (q5 (q10.run i))) (q12 : Rep q10.stage x q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame)
         (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _
         (fun i => q5 (q10.run i)) q13 (@Rep.reidx _ _ _ a.val q5 q6 q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ q11 q14 q12 :); have q16 := (Transfer.Prog.models_push _
         (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q10.stage) (@Transfer.tr_std q10.stage Type Oracle.World) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q16 (@Transfer.tr_std q10.stage Type ℝ) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q17 :); have q19 := (Transfer.Prog.fits _ (fun ρ =>
         Oracle.World → ℝ) (fun ρ w => SlotList.total ρ.2.l (ρ.1.1.2.reader.fee w)) _ Oracle.Read _ q15 q18 :); (Transfer.doneBase q10.stage _ q19 :) :); (Transfer.discharge _ _ (batches a) _ _ q9 q20 :) :); (Transfer.discharge _ _
         (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q21 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q23 :)
       exact Transfer.doneClose _ _ q25))

def amount := score z ω x.wallet

theorem bounded : Oracle.Bounded x.wallet := by
  (suffices q0 : ∀ (F : Frame), ∀ (capture : Shape F.g), ∀ (x6 : Bundle (Catalog.tokens F.C) capture), @Exists ℝ (fun (b : ℝ) => ∀ (w : Oracle.World), @LE.le ℝ _ (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ ((fun w =>
     SlotList.total x6.l (F.reader.fee w)) w)) b) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q16 := fixed ℝ
      have q58 := fun (q34 : ShelfModel.Stage) => have q56 := (fun (q35 : ShelfModel.Sample → Frame) (q36 : Rep q34 z.f q35) => have q54 := (fun (q37 : Reidx q34) (q38 : (i : ShelfModel.Sample) → Shape (q35 (q37.run i)).g)
        (q39 : Rep q37.stage a.val q38) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q35 (q37.run i)) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx q36 q37) :);
        have q41 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q38 q40 q39 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q41 :); have q53 := (fun
        (q43 : Reidx q37.stage) (q44 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q35 (q37.run (q43.run i))).C) (q38 (q43.run i))) (q45 : Rep q43.stage x q44) => have q46 := (Transfer.Prog.models_push _ (fun ρ => Frame)
        (fixed Frame) _ z.f _ (fun i => q35 (q37.run (q43.run i))) (@Transfer.Prog.models_empty q43.stage) (Rep.reidx (Rep.reidx q36 q37) q43) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _
        (fun i => q38 (q43.run i)) q46 (@Rep.reidx _ _ _ a.val q38 q39 q43) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ q44 q47 q45 :);
        have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q43.stage) (@Transfer.tr_std q43.stage Type Oracle.World) :);
        have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q16 _ (fun i => ℝ) q49 (@Transfer.tr_std q43.stage Type ℝ) :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q50 :);
        have q52 := (Transfer.Prog.fits _ (fun ρ => Oracle.World → ℝ) (fun ρ w => SlotList.total ρ.2.l (ρ.1.1.2.reader.fee w)) _ Oracle.Read _ q48 q51 :); (Transfer.doneBase q43.stage _ q52 :) :); (Transfer.discharge _ _
        (batches a) _ _ q42 q53 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q34 _ _ _ _ (@Transfer.Prog.models_push q34 (PUnit.{1}) _ _ _ z.f _ q35 (@Transfer.Prog.models_empty q34) q36)) q54 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q34 (Type 2) Frame) q56 :)
      have q88 := fun (q1 : ShelfModel.Stage) => have q86 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q84 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) => have q82 := (fun
        (q6 : Reidx q4.stage) (q7 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q6.run i))).g) (q8 : Rep q6.stage a.val q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run i)))
        (@Transfer.Prog.models_empty q6.stage) (Rep.reidx (Rep.reidx q3 q4) q6) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q7 q9 q8 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q10 :); have q81 := (fun (q12 : Reidx q6.stage) (q13 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q6.run (q12.run i)))).C) (q7 (q12.run i))) (q14 : Rep q12.stage x q13) =>
        have q75 := (fun (q15 : Obj.El q16) (q17 : Reidx q12.stage) (q18 : ShelfModel.Sample → ℝ) (q19 : Rep q17.stage q15 q18) =>
        have q73 : (∀ (q20 : Obj.El Oracle.Worlds) (q21 : Reidx q17.stage) (q22 : ShelfModel.Sample → Oracle.World), Rep q21.stage (α := fun (i : ShelfModel.Sample) => Oracle.World) q20 q22 → Transfer.Tr q21.stage (Transfer.Prog.readProp
          ((_ : (_ : Unit) × ℝ) × ℝ) (fun (ρ : (_ : (_ : Unit) × ℝ) × ℝ) => ρ.fst (β := fun (ρ : (_ : Unit) × ℝ) => ℝ).snd (β := fun (ρ : Unit) => ℝ) ≤ ρ.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ)) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun
          (ρ : (_ : Unit) × ℝ) => ℝ) q16 (Transfer.Prog.push Unit (fun (ρ : Unit) => ℝ) q16 Transfer.Prog.empty |ieval (wallet x) q20|) q15)) fun (i : ShelfModel.Sample) => LE.le (α := ℝ) (Sigma.snd (β := fun (ρ : Unit) => ℝ) (Sigma.fst
          (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () |SlotList.total (W := Catalog.Key (g := (q2 (q4.run (q6.run (q12.run (q17.run (q21.run i)))))).g)
          (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q17.run (q21.run i)))))).C)) (Bundle.l (q13 (q17.run (q21.run i)))) (Reader.fee (E := (q2 (q4.run (q6.run (q12.run (q17.run (q21.run i)))))).extra) (book := (q2 (q4.run (q6.run
          (q12.run (q17.run (q21.run i)))))).book) (q2 (q4.run (q6.run (q12.run (q17.run (q21.run i)))))).reader (q22 i))|) (q18 (q21.run i)))) : ℝ) (Sigma.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) =>
          ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () |SlotList.total (W := Catalog.Key (g := (q2 (q4.run (q6.run (q12.run (q17.run (q21.run i)))))).g) (Catalog.tokens (q2 (q4.run (q6.run (q12.run (q17.run (q21.run i)))))).C)) (Bundle.l (q13
          (q17.run (q21.run i)))) (Reader.fee (E := (q2 (q4.run (q6.run (q12.run (q17.run (q21.run i)))))).extra) (book := (q2 (q4.run (q6.run (q12.run (q17.run (q21.run i)))))).book) (q2 (q4.run (q6.run (q12.run (q17.run
          (q21.run i)))))).reader (q22 i))|) (q18 (q21.run i))) : ℝ)) := (fun (q20 : Obj.El Oracle.Worlds) (q21 : Reidx q17.stage) (q22 : ShelfModel.Sample → Oracle.World) (q23 : Rep q21.stage q20 q22) => let q24 := (ieval
        (wallet x) q20 :); have q25 := (@internal_abs ℝ Real.linearOrder Real.instAddGroup q24 :); have q33 := (fun (q26 : ShelfModel.Stage) => have q31 := (fun (q27 : ShelfModel.Sample → ℝ) (q28 : Rep q26 q24 q27) =>
        have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ q24 _ q27 (@Transfer.Prog.models_empty q26) q28 :); have q30 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q16 _ q29 (@Transfer.tr_std q26 Type ℝ) :);
        (Transfer.doneBase q26 _ q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 Type ℝ) q31 :) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q12.run
        (q17.run (q21.run i)))))) (@Transfer.Prog.models_empty q21.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx q3 q4) q6) q12) q17) q21) :); have q60 := (Transfer.Prog.models_push _
        (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q7 (q12.run (q17.run (q21.run i)))) q59 (@Rep.reidx _ _ _ a.val _ (@Rep.reidx _ _ _ a.val _ (@Rep.reidx _ _ _ a.val q7 q8 q12) q17) q21) :);
        have q61 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ (fun i => q13 (q17.run (q21.run i))) q60 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q13 q14 q17) q21) :);
        have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q58) _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World)
        (@Transfer.Prog.models_empty q21.stage) (@Transfer.tr_std q21.stage Type Oracle.World) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q16 _ (fun i => ℝ) q63
        (@Transfer.tr_std q21.stage Type ℝ) :); have q65 := (@Transfer.Prog.models_push q21.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (NSA.Arr Oracle.Worlds q16) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
        (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) q16) (wallet x) (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun i w =>
        SlotList.total (q13 (q17.run (q21.run i))).l ((q2 (q4.run (q6.run (q12.run (q17.run (q21.run i)))))).reader.fee w)) q64 q62 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Oracle.Worlds _ q20 _ q22 q65 q23 :);
        have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Oracle.Worlds q16 (wallet x) q20) _ q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ q24 _ (fun i => SlotList.total (q13 (q17.run (q21.run i))).l ((q2
        (q4.run (q6.run (q12.run (q17.run (q21.run i)))))).reader.fee (q22 i))) (@Transfer.Prog.models_empty q21.stage) q67 :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q33) _ q68 :);
        have q70 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ (|q24|) _ (fun i => |SlotList.total (q13 (q17.run (q21.run i))).l ((q2 (q4.run (q6.run (q12.run (q17.run (q21.run i)))))).reader.fee (q22 i))|)
        (@Transfer.Prog.models_empty q21.stage) (Transfer.rep_rewrite _ _ _ q25 _ _ q69) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ q15 _ (fun i => q18 (q21.run i)) q70 (Rep.reidx q19 q21) :);
        (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q71 :) :); (@Transfer.tr_all q17.stage Oracle.Worlds (fun i => Oracle.World) (fun w => |ieval (wallet x) w| ≤ q15) (fun i w => |SlotList.total (q13 (q17.run i)).l ((q2 (q4.run
        (q6.run (q12.run (q17.run i))))).reader.fee w)| ≤ q18 i) (@Transfer.tr_std q17.stage Type Oracle.World) q73 :) :); have q76 := (Transfer.tr_ex _ _ (fun b => ∀ (w : Obj.El Oracle.Worlds), |ieval (wallet x) w| ≤ b) (fun i b =>
        ∀ (w : Oracle.World), |SlotList.total (q13 i).l ((q2 (q4.run (q6.run (q12.run i)))).reader.fee w)| ≤ b) (@Transfer.tr_std q12.stage Type ℝ) q75 :); have q79 := (fun (q77 : ShelfModel.Sample) => q0 (q2 (q4.run (q6.run
        (q12.run q77)))) (q7 (q12.run q77)) (q13 q77) :); have q80 := (Transfer.finish (Oracle.Bounded (wallet x)) _ q76 q79 :); (Transfer.doneBase q12.stage _ q80 :) :); (Transfer.discharge _ _ (batches a) _ _ q11 q81 :) :);
        (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q82 :) :);
        (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q84 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q86 :)
      exact Transfer.doneClose _ _ q88); clear x bounded; intro F capture x)
  exact Capped.sum (fun i => F.reader.spend_capped (x.l.slot i)) _

theorem wallet_nn (w) : 0 ≤ x.wallet w := by
  (suffices q0 : ∀ (F : Frame) (capture : Shape F.g) (x : Bundle (Catalog.tokens F.C) capture) (w : Oracle.World), 0 ≤ (fun w => SlotList.total x.l (F.reader.fee w)) w from (by
      set_option backward.isDefEq.respectTransparency false in
      have q18 := @ieval._proof_1 Oracle.Worlds (fixed ℝ) (wallet x) w
      have q43 := fun (q19 : ShelfModel.Stage) => have q41 := (fun (q20 : ShelfModel.Sample → Frame) (q21 : Rep q19 z.f q20) => have q39 := (fun (q22 : Reidx q19) (q23 : (i : ShelfModel.Sample) → Shape (q20 (q22.run i)).g)
        (q24 : Rep q22.stage a.val q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q20 (q22.run i)) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx q21 q22) :);
        have q26 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q23 q25 q24 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q26 :); have q38 := (fun
        (q28 : Reidx q22.stage) (q29 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q20 (q22.run (q28.run i))).C) (q23 (q28.run i))) (q30 : Rep q28.stage x q29) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Frame)
        (fixed Frame) _ z.f _ (fun i => q20 (q22.run (q28.run i))) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx (Rep.reidx q21 q22) q28) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _
        (fun i => q23 (q28.run i)) q31 (@Rep.reidx _ _ _ a.val q23 q24 q28) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ q29 q32 q30 :);
        have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q28.stage) (@Transfer.tr_std q28.stage Type Oracle.World) :);
        have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q34 (@Transfer.tr_std q28.stage Type ℝ) :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q35 :);
        have q37 := (Transfer.Prog.fits _ (fun ρ => Oracle.World → ℝ) (fun ρ w => SlotList.total ρ.2.l (ρ.1.1.2.reader.fee w)) _ Oracle.Read _ q33 q36 :); (Transfer.doneBase q28.stage _ q37 :) :); (Transfer.discharge _ _
        (batches a) _ _ q27 q38 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q19 _ _ _ _ (@Transfer.Prog.models_push q19 (PUnit.{1}) _ _ _ z.f _ q20 (@Transfer.Prog.models_empty q19) q21)) q39 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 (Type 2) Frame) q41 :)
      have q67 := fun (q1 : ShelfModel.Stage) => have q65 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q63 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) => have q61 := (fun
        (q6 : Reidx q4.stage) (q7 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q6.run i))).g) (q8 : Rep q6.stage a.val q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run i)))
        (@Transfer.Prog.models_empty q6.stage) (Rep.reidx (Rep.reidx q3 q4) q6) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q7 q9 q8 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q10 :); have q60 := (fun (q12 : Reidx q6.stage) (q13 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q6.run (q12.run i)))).C) (q7 (q12.run i))) (q14 : Rep q12.stage x q13) =>
        have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q12.stage) (@Transfer.tr_std q12.stage ℝ 0) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Frame)
        (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q12.run i)))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q12) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g)
        (Input.shapes z) _ a.val _ (fun i => q7 (q12.run i)) q44 (@Rep.reidx _ _ _ a.val q7 q8 q12) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ q13 q45 q14 :);
        have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q43) _ q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World)
        (@Transfer.Prog.models_empty q12.stage) (@Transfer.tr_std q12.stage Type Oracle.World) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q48
        (@Transfer.tr_std q12.stage Type ℝ) :); have q50 := (@Transfer.Prog.models_push q12.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (NSA.Arr Oracle.Worlds (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
        (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) (fixed ℝ)) (wallet x) (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun i w =>
        SlotList.total (q13 i).l ((q2 (q4.run (q6.run (q12.run i)))).reader.fee w)) q49 q47 :); have q58 := (fun (q15 : ShelfModel.Sample → Oracle.World) (q16 : Rep q12.stage w q15) => have q51 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) Oracle.Worlds _ w _ q15 q50 q16 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (ieval (wallet x) w) _ (fun i => SlotList.total (q13 i).l ((q2 (q4.run (q6.run (q12.run i)))).reader.fee (q15 i))) q17
        (Transfer.Prog.rep_read _ _ _ _ _ q18 _ q51) :); have q53 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q52 :); have q56 := (fun (q54 : ShelfModel.Sample) => q0 (q2 (q4.run (q6.run (q12.run q54)))) (q7 (q12.run q54))
        (q13 q54) (q15 q54) :); (Transfer.doneBase q12.stage _ (Transfer.finish _ _ q53 q56) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12.stage Type Oracle.World) q58 :) :); (Transfer.discharge _ _
        (batches a) _ _ q11 q60 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q61 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q63 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q65 :)
      exact Transfer.doneClose _ _ q67); clear x wallet_nn w; intro F capture x w); exact Finset.sum_nonneg fun _ _ => (F.reader.cap w).nn _

set_option maxHeartbeats 4000000 in
@[simp] theorem wallet_pad : (pad a).wallet = iconst _ 0 := by
  (set_option backward.isDefEq.respectTransparency false in
   let q9 := Input.shapes z
   let q13 := fixed ℝ
   let q14 := Input.sz z a
   have q15 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q16 : Tropic.Kit := { K := Obj.El q13, field := instFieldHy, order := instLinearOrderHy, strict := q15 }
   let q17 := Input.Gbig z
   let q18 := Tropic.Step.one q16
   have q19 := @Iff.mp _ (¬Tropic.Cmp q16 (Scale.v z.G) q17 q18) (@Iff.refl _) (And.left (@And.right _ _ (@Input.g_size z)))
   have q22 := fun (q20 : Tropic.Good q16 false false q18) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q20)
   let q24 := Tropic.Op.sub q16 q14 (Input.M z)
   let q25 := Tropic.Op.sub q16 q17 (Input.M z)
   let q26 : (Tropic.Basis q16) := { base := 11, env := Tropic.fork q16 2 (Tropic.fork q16 0 (fun h => q18) (Tropic.fork q16 1 (fun h => q17) fun h => q14)) (Tropic.fork q16 3 (fun h => q24) (Tropic.fork q16 4 (fun h => Input.M z) fun h =>
     q25)) }
   have q27 := Tropic.spot_intro q16 q26 4 (Input.M z) 11 rfl rfl
   have q28 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q16 q26 3 q24 11 rfl rfl) _ _ q27 _ _ (Tropic.spot_intro q16 q26 2 q14 11 rfl rfl) (Tropic.Op.subRow q16 q14 (Input.M z))
   have q29 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q16 q26 5 q25 11 rfl rfl) _ _ q27 _ _ (Tropic.spot_intro q16 q26 1 q17 11 rfl rfl) (Tropic.Op.subRow q16 q17 (Input.M z))
   have q30 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q28) _ q29
   have q37 := @Iff.mp _ (Tropic.Good q16 true true q25) (Tropic.Op.leSub q16 q17 (Input.M z)) (And.right (@And.right _ _ (@Input.g_size z)))
   have q38 := Tropic.Lin.ofGood q16 q26 true q17 true q25 (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.spot_intro q16 q26 5 q25 11 rfl rfl) q37
   have q42 := fun (q40 : Tropic.Good q16 true true q17) => have q41 := (Tropic.Step.sign_zero q16 q17 (@And.left _ _ (@Input.g_size z)) q40 :); (Tropic.Step.cmp_z _ _ _ _ q19 q41 :)
   have q48 := Tropic.checked q16 q26 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) 11 rfl rfl
   have q50 := fun (q12 : ¬q14 ≤ Input.M z) => have q35 := (fun (q33 : ¬Tropic.Good q16 true false q24) => q12 (@Iff.mpr _ _ (@Tropic.Op.leSub q16 q14 _) (@Tropic.Step.sign_cover q16 q24 q33)) :);
     have q36 := (Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q16 q26 3 q24 11 rfl rfl) (Classical.byContradiction q35) :); have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 3)) q36 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 5))) q38 :); have q44 := (fun (q23 : ¬Tropic.Cmp q16 (Tropic.Step.two q16) q17 q14) => have q31 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q16 q26 2 q14 11 rfl rfl) q23 :);
     have q32 := (@Tropic.Lin.plus.{0} q16 q26 true q17 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Lin.ofZero _ _ true q17 _ q30) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 2))) q31 :); (Tropic.Lin.finish q16 q26 true q17 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q16 _ 1 q17 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5))
     (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 5))))) (Tropic.Lin.plus _ _ _ _ _ q32 _ q39) 0 (@Tropic.checked q16 q26 _ 11 rfl rfl) q42 :) :); have q45 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q44) (Tropic.Step.cmp_z _ _ _ _ q19) :);
     have q46 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q16 q26 2 q14 11 rfl rfl) _ _ (Tropic.spot_intro q16 q26 0 q18 11 rfl rfl) (And.right (Input.sz_mod z a)) q45 (Tropic.Mag.rootMark q16 (Scale.v z.G)) :);
     have q47 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q16 q26 1 q17 11 rfl rfl) _ _ (Tropic.spot_intro q16 q26 2 q14 11 rfl rfl) (Classical.byContradiction q44) (Tropic.Step.cmp_z _ _ _ _ q19) (Tropic.Mag.twoMark q16
     (Scale.v z.G)) :); have q49 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q16 q26 0 q18 11 rfl rfl) _ _ (Tropic.spot_intro q16 q26 1 q17 11 rfl rfl) q19 q22 _ (Tropic.Mag.plus _ _ _ _ q46 _ q47) q48 :);
     (Tropic.Mag.finish _ _ q49 :)
   have q90 := fun (q66 : ShelfModel.Stage) => have q88 := (fun (q67 : ShelfModel.Sample → Frame) (q68 : Rep q66 z.f q67) => have q86 := (fun (q69 : Reidx q66) (q70 : (i : ShelfModel.Sample) → Shape (q67 (q69.run i)).g)
     (q71 : Rep q69.stage a.val q70) => have q72 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q67 (q69.run i)) (@Transfer.Prog.models_empty q69.stage) (Rep.reidx q68 q69) :);
     have q73 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q9 _ a.val _ q70 q72 q71 :); have q74 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q73 :); have q85 := (fun (q75 : Reidx q69.stage)
     (q76 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q67 (q69.run (q75.run i))).C) (q70 (q75.run i))) (q77 : Rep q75.stage (pad a) q76) => have q78 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i =>
     q67 (q69.run (q75.run i))) (@Transfer.Prog.models_empty q75.stage) (Rep.reidx (Rep.reidx q68 q69) q75) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q9 _ a.val _ (fun i => q70 (q75.run i)) q78
     (@Rep.reidx _ q9 _ a.val q70 q71 q75) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ (pad a) _ q76 q79 q77 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Type)
     (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q75.stage) (@Transfer.tr_std q75.stage Type Oracle.World) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Type)
     (GermKit.U.standard Type) _ q13 _ (fun i => ℝ) q81 (@Transfer.tr_std q75.stage Type ℝ) :); have q83 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q82 :); have q84 := (Transfer.Prog.fits _ (fun ρ => Oracle.World → ℝ)
     (fun ρ w => SlotList.total ρ.2.l (ρ.1.1.2.reader.fee w)) _ Oracle.Read _ q80 q83 :); (Transfer.doneBase q75.stage _ q84 :) :); (Transfer.discharge _ _ (batches a) _ _ q74 q85 :) :); (Transfer.discharge _ _ q9 _ _
     (@Transfer.Prog.rep_readType q66 _ _ _ _ (@Transfer.Prog.models_push q66 (PUnit.{1}) _ _ _ z.f _ q67 (@Transfer.Prog.models_empty q66) q68)) q86 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q66 (Type 2) Frame) q88 :)
   let q95 := Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q9 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val
   have q129 := fun (q1 : ShelfModel.Stage) => have q127 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q125 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) => have q123 := (fun
     (q6 : Reidx q4.stage) (q7 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q6.run i))).g) (q8 : Rep q6.stage a.val q7) => have q121 := (fun (q10 : Reidx q6.stage) (q11 : ∀ (i : ShelfModel.Sample), q7 (q10.run i) = q7 (q10.run i)) =>
     have q51 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q10.run i)))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q10) :);
     have q52 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q9 _ a.val _ (fun i => q7 (q10.run i)) q51 (@Rep.reidx _ q9 _ a.val q7 q8 q10) :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.vol._proof_1 z a.val) _ q52 :);
     have q54 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q13 _ q14 _ (fun i => Shape.vol (q7 (q10.run i))) (@Transfer.Prog.models_empty q10.stage) q53 :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.M._proof_1 z) _ q51 :);
     have q56 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q13 _ (Input.M z) _ (fun i => Nat.cast (q2 (q4.run (q6.run (q10.run i)))).s.M) q54 q55 :); have q57 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q56 :);
     have q119 := (fun (q58 : Reidx q10.stage) (q59 : ∀ (i : ShelfModel.Sample), Shape.vol (q7 (q10.run (q58.run i))) ≤ Nat.cast (q2 (q4.run (q6.run (q10.run (q58.run i))))).s.M) => have q60 := (Transfer.Prog.rep_read _ _ _ _ _
     (Input.vol._proof_1 z a.val) _ (@Transfer.Prog.models_push _ _ _ q9 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q58.stage) (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx
     (Rep.reidx q3 q4) q6) q10) q58)) (@Rep.reidx _ q9 _ a.val _ (@Rep.reidx _ q9 _ a.val q7 q8 q10) q58)) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q13 _ q14 _ (fun i => Shape.vol (q7 (q10.run (q58.run i))))
     (@Transfer.Prog.models_empty q58.stage) q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q13 _ (Input.M z) _ (fun i => Nat.cast (q2 (q4.run (q6.run (q10.run (q58.run i))))).s.M) q61 (@Transfer.Prog.rep_read _ _ _ _ _ q13
     (Input.M._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q58.stage) (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q10) q58))) :);
     have q63 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q62 :); have q117 := (fun (q64 : Reidx q58.stage) (q65 : ∀ (i : ShelfModel.Sample), Shape.vol (q7 (q10.run (q58.run (q64.run i)))) ≤ Nat.cast (q2 (q4.run (q6.run
     (q10.run (q58.run (q64.run i)))))).s.M) => have q91 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))) (@Transfer.Prog.models_empty q64.stage)
     (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q10) q58) q64) :); have q92 := (Rep.reidx (@Rep.reidx _ q9 _ a.val _ (@Rep.reidx _ q9 _ a.val q7 q8 q10) q58) q64 :);
     have q93 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q9 _ a.val _ (fun i => q7 (q10.run (q58.run (q64.run i)))) q91 q92 :); have q94 := (Transfer.Prog.rep_read _ _ _ _ _ (@Stamp.pad._proof_3 z a) _
     (@Transfer.Prog.models_assumeProof _ _ _ _ _ (@Stamp.pad._proof_2 z a) _ q65 q93) :); have q96 := (@Transfer.Prog.models_push q64.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Coin ρ.1.2 ρ.2) (stamps a) q95
     (Stamp.pad a) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))⟩, q7 (q10.run (q58.run (q64.run i)))⟩) (fun i => Coin.pad (q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))) (q7 (q10.run (q58.run
     (q64.run i)))) (Stamp.pad._proof_1 ⟨⟨⟨PUnit.unit, q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))⟩, q7 (q10.run (q58.run (q64.run i)))⟩, q65 i⟩)) q93 q94 :); have q97 := (Transfer.Prog.rep_read _ _ _ _ _ (@Stamp.batch._proof_1 z a
     (Stamp.pad a)) _ q96 :); have q98 := (@Transfer.Prog.models_push q64.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) q95 (pad a) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q6.run
     (q10.run (q58.run (q64.run i)))))⟩, q7 (q10.run (q58.run (q64.run i)))⟩) (fun i => Coin.batch (Coin.pad (q2 (q4.run (q6.run (q10.run (q58.run (q64.run i)))))) (q7 (q10.run (q58.run (q64.run i)))) (Stamp.pad._proof_1 ⟨⟨⟨PUnit.unit, q2
     (q4.run (q6.run (q10.run (q58.run (q64.run i)))))⟩, q7 (q10.run (q58.run (q64.run i)))⟩, q65 i⟩))) q93 q97 :); have q99 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q90) _ q98 :);
     have q100 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q64.stage) (@Transfer.tr_std q64.stage Type Oracle.World) :);
     have q101 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q13 _ (fun i => ℝ) q100 (@Transfer.tr_std q64.stage Type ℝ) :); have q102 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) q13 _ 0 _ (fun i => 0) q101
     (@Transfer.tr_std q64.stage ℝ 0) :); have q103 := (Transfer.Prog.rep_read _ _ _ _ _ (@iconst._proof_1 q13 Oracle.Worlds 0) _ q102 :); have q104 := (Transfer.tr_eq _ _ (wallet (pad a)) (iconst Oracle.Worlds 0) _ _ q99 q103 :);
     have q115 : (∀ (q105 : ShelfModel.Sample), (fun x => SlotList.total (Coin.batch (Coin.pad (q2 (q4.run (q6.run (q10.run (q58.run (q64.run q105)))))) (q7 (q10.run (q58.run (q64.run q105)))) (Stamp.pad._proof_1 ⟨⟨⟨PUnit.unit, q2 (q4.run
       (q6.run (q10.run (q58.run (q64.run q105)))))⟩, q7 (q10.run (q58.run (q64.run q105)))⟩, q65 q105⟩))).l ((q2 (q4.run (q6.run (q10.run (q58.run (q64.run q105)))))).reader.fee x)) = fun x => 0) := (fun (q105 : ShelfModel.Sample) =>
     let q107 := (q2 (q4.run (q6.run (q10.run (q58.run (q64.run q105))))) :); let q108 := (q7 (q10.run (q58.run (q64.run q105))) :); let q109 := (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun
     (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g) => @LE.le Real Real.instLE
     (@Shape.vol ρ.1.2.g ρ.2) (@Nat.cast Real Real.instNatCast ρ.1.2.s.M)) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g) (@Sigma.mk PUnit.{1} (fun
     (ρ : PUnit.{1}) => Frame) PUnit.unit q107) q108) (q65 q105) :); have q110 := (Stamp.pad._proof_1 q109 :); have q114 := (fun (q106 : Oracle.World) => have q111 := (@Coin.total q107 q108 (Coin.pad q107 q108 q110)
     (q107.reader.fee q106) :); have q112 := (_root_.id (@congrArg _ Prop _ _ (fun _a => _a = 0) q111) :); (Eq.mpr q112 (Coin.fee_pad _ _ (q59 (q64.run q105)) q106) :) :); (funext q114 :) :); (Transfer.doneBase q64.stage _
     (Transfer.finish _ _ q104 q115) :) :); (Transfer.dischargeProof _ _ _ (_root_.id (@Stamp.pad._proof_2 z a)) _ q63 q117 :) :); (Transfer.dischargeProof _ _ _ (Classical.byContradiction q50) _ q57 q119 :) :);
     (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ q9 _ _ _ q7 q7 q8 q8) q121 :) :); (Transfer.discharge _ _ q9 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _
     (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q123 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q125 :) :);
     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q127 :)
   exact Transfer.doneClose _ _ q129)

@[simp] theorem wallet_chart (f : z.sig.Arr a b) : (x.chart f).wallet = x.wallet := by
  have e : (x.chart f).wallet = x.wallet + (pad b).wallet := by
    (suffices q0 : ∀ (capture : Frame) (capture_1 capture_2 : Shape capture.g) (x : Bundle (Catalog.tokens capture.C) capture_1) (capture_3 : Shape.vol capture_2 ≤ Nat.cast capture.s.M) (f : Shape.Hom capture_1 capture_2)
       (capture_4 : Shape.vol capture_2 ≤ Nat.cast capture.s.M), (fun w => SlotList.total (Bundle.turn (Bundle.prod x (Coin.batch (Coin.pad capture capture_2 (chart._proof_1
       ⟨⟨⟨⟨⟨⟨PUnit.unit, capture⟩, capture_1⟩, capture_2⟩, x⟩, capture_3⟩, f⟩)))) (reflect f)).l (capture.reader.fee w)) = (fun w => SlotList.total x.l (capture.reader.fee w)) + fun w => SlotList.total (Coin.batch
       (Coin.pad capture capture_2 (Stamp.pad._proof_1 ⟨⟨⟨PUnit.unit, capture⟩, capture_2⟩, capture_4⟩))).l (capture.reader.fee w) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed Frame
        let q8 := Input.shapes z
        have q69 := fun (q44 : ShelfModel.Stage) => have q67 := (fun (q45 : ShelfModel.Sample → Frame) (q46 : Rep q44 z.f q45) => have q65 := (fun (q47 : Reidx q44) (q48 : (i : ShelfModel.Sample) → Shape (q45 (q47.run i)).g)
          (q49 : Rep q47.stage (prod a b).val q48) => have q50 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q45 (q47.run i)) (@Transfer.Prog.models_empty q47.stage) (Rep.reidx q46 q47) :);
          have q51 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ ((prod a b).val) _ q48 q50 q49 :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q51 :); have q63 := (fun
          (q53 : Reidx q47.stage) (q54 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q45 (q47.run (q53.run i))).C) (q48 (q53.run i))) (q55 : Rep q53.stage (chart x f) q54) => have q56 := (Transfer.Prog.models_push _ (fun ρ =>
          Frame) q4 _ z.f _ (fun i => q45 (q47.run (q53.run i))) (@Transfer.Prog.models_empty q53.stage) (Rep.reidx (Rep.reidx q46 q47) q53) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ ((prod a b).val) _
          (fun i => q48 (q53.run i)) q56 (@Rep.reidx _ q8 _ _ q48 q49 q53) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches (prod a b)) _ (chart x f) _ q54 q57 q55 :);
          have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q53.stage) (@Transfer.tr_std q53.stage Type Oracle.World) :);
          have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q59 (@Transfer.tr_std q53.stage Type ℝ) :); have q61 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q60 :);
          have q62 := (Transfer.Prog.fits _ (fun ρ => Oracle.World → ℝ) (fun ρ w => SlotList.total ρ.2.l (ρ.1.1.2.reader.fee w)) _ Oracle.Read _ q58 q61 :); (Transfer.doneBase q53.stage _ q62 :) :); (Transfer.discharge _ _ (batches
          (prod a b)) _ _ q52 q63 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q44 _ _ _ _ (@Transfer.Prog.models_push q44 (PUnit.{1}) _ q4 _ z.f _ q45 (@Transfer.Prog.models_empty q44) q46)) q65 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q44 (Type 2) Frame) q67 :)
        have q87 := @instAddElArrFixed._proof_1 Oracle.Worlds ℝ Real.instAdd (wallet x) (wallet (pad b))
        have q113 := fun (q89 : ShelfModel.Stage) => have q111 := (fun (q90 : ShelfModel.Sample → Frame) (q91 : Rep q89 z.f q90) => have q109 := (fun (q92 : Reidx q89) (q93 : (i : ShelfModel.Sample) → Shape (q90 (q92.run i)).g)
          (q94 : Rep q92.stage a.val q93) => have q95 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q90 (q92.run i)) (@Transfer.Prog.models_empty q92.stage) (Rep.reidx q91 q92) :);
          have q96 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ q93 q95 q94 :); have q97 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q96 :); have q108 := (fun
          (q98 : Reidx q92.stage) (q99 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q90 (q92.run (q98.run i))).C) (q93 (q98.run i))) (q100 : Rep q98.stage x q99) => have q101 := (Transfer.Prog.models_push _ (fun ρ =>
          Frame) q4 _ z.f _ (fun i => q90 (q92.run (q98.run i))) (@Transfer.Prog.models_empty q98.stage) (Rep.reidx (Rep.reidx q91 q92) q98) :); have q102 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q93
          (q98.run i)) q101 (@Rep.reidx _ q8 _ a.val q93 q94 q98) :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ q99 q102 q100 :); have q104 := (Transfer.Prog.models_push _
          (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q98.stage) (@Transfer.tr_std q98.stage Type Oracle.World) :); have q105 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q104 (@Transfer.tr_std q98.stage Type ℝ) :); have q106 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q105 :); have q107 := (Transfer.Prog.fits _ (fun ρ =>
          Oracle.World → ℝ) (fun ρ w => SlotList.total ρ.2.l (ρ.1.1.2.reader.fee w)) _ Oracle.Read _ q103 q106 :); (Transfer.doneBase q98.stage _ q107 :) :); (Transfer.discharge _ _ (batches a) _ _ q97 q108 :) :);
          (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q89 _ _ _ _ (@Transfer.Prog.models_push q89 (PUnit.{1}) _ q4 _ z.f _ q90 (@Transfer.Prog.models_empty q89) q91)) q109 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q89 (Type 2) Frame) q111 :)
        have q140 := fun (q116 : ShelfModel.Stage) => have q138 := (fun (q117 : ShelfModel.Sample → Frame) (q118 : Rep q116 z.f q117) => have q136 := (fun (q119 : Reidx q116) (q120 : (i : ShelfModel.Sample) → Shape (q117 (q119.run i)).g)
          (q121 : Rep q119.stage b.val q120) => have q122 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q117 (q119.run i)) (@Transfer.Prog.models_empty q119.stage) (Rep.reidx q118 q119) :);
          have q123 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ b.val _ q120 q122 q121 :); have q124 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q123 :); have q135 := (fun
          (q125 : Reidx q119.stage) (q126 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q117 (q119.run (q125.run i))).C) (q120 (q125.run i))) (q127 : Rep q125.stage (pad b) q126) => have q128 := (Transfer.Prog.models_push _ (fun ρ =>
          Frame) q4 _ z.f _ (fun i => q117 (q119.run (q125.run i))) (@Transfer.Prog.models_empty q125.stage) (Rep.reidx (Rep.reidx q118 q119) q125) :); have q129 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ b.val _ (fun i =>
          q120 (q125.run i)) q128 (@Rep.reidx _ q8 _ b.val q120 q121 q125) :); have q130 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches b) _ (pad b) _ q126 q129 q127 :);
          have q131 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q125.stage) (@Transfer.tr_std q125.stage Type Oracle.World) :);
          have q132 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q131 (@Transfer.tr_std q125.stage Type ℝ) :); have q133 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q132 :); have q134 := (Transfer.Prog.fits _ (fun ρ => Oracle.World → ℝ) (fun ρ w => SlotList.total ρ.2.l (ρ.1.1.2.reader.fee w)) _ Oracle.Read _ q130 q133 :); (Transfer.doneBase q125.stage _ q134 :) :);
          (Transfer.discharge _ _ (batches b) _ _ q124 q135 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q116 _ _ _ _ (@Transfer.Prog.models_push q116 (PUnit.{1}) _ q4 _ z.f _ q117
          (@Transfer.Prog.models_empty q116) q118)) q136 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q116 (Type 2) Frame) q138 :)
        have q166 := fun (q1 : ShelfModel.Stage) => have q164 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q162 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Shape (q2 (q5.run i)).g)
          (q7 : Rep q5.stage a.val q6) => have q160 := (fun (q9 : Reidx q5.stage) (q10 : (i : ShelfModel.Sample) → Shape (q2 (q5.run (q9.run i))).g) (q11 : Rep q9.stage b.val q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ =>
          Frame) q4 _ z.f _ (fun i => q2 (q5.run (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q3 q5) q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q6
          (q9.run i)) q12 (@Rep.reidx _ q8 _ a.val q6 q7 q9) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q13 :); have q159 := (fun (q15 : Reidx q9.stage)
          (q16 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q5.run (q9.run (q15.run i)))).C) (q6 (q9.run (q15.run i)))) (q17 : Rep q15.stage x q16) => have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.vol._proof_1 z b.val) _
          (@Transfer.Prog.models_push _ _ _ q8 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty q15.stage) (@Rep.reidx _ q4 _ z.f _ (Rep.reidx (Rep.reidx q3 q5) q9) q15))
          (@Rep.reidx _ q8 _ b.val q10 q11 q15)) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Input.sz z b) _ (fun i => Shape.vol (q10 (q15.run i))) (@Transfer.Prog.models_empty q15.stage) q18 :);
          have q20 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q9.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q9) q15) :);
          have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.M._proof_1 z) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Input.M z) _ (fun i => Nat.cast (q2 (q5.run (q9.run (q15.run i)))).s.M) q19 q21 :);
          have q23 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q22 :); have q157 := (fun (q24 : Reidx q15.stage) (q25 : ∀ (i : ShelfModel.Sample), Shape.vol (q10 (q15.run (q24.run i))) ≤ Nat.cast (q2 (q5.run (q9.run (q15.run
          (q24.run i))))).s.M) => have q26 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q9) q15) q24 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q9.run (q15.run (q24.run i)))))
          (@Transfer.Prog.models_empty q24.stage) q26 :); have q28 := (Rep.reidx (@Rep.reidx _ q8 _ a.val _ (@Rep.reidx _ q8 _ a.val q6 q7 q9) q15) q24 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _
          (fun i => q6 (q9.run (q15.run (q24.run i)))) q27 q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ (fun i => q10 (q15.run (q24.run i))) q29 (@Rep.reidx _ q8 _ b.val _
          (@Rep.reidx _ q8 _ b.val q10 q11 q15) q24) :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q30 :); have q155 := (fun (q32 : Reidx q24.stage) (q33 : (i : ShelfModel.Sample) → Shape.Hom (q6 (q9.run
          (q15.run (q24.run (q32.run i))))) (q10 (q15.run (q24.run (q32.run i))))) (q34 : Rep q32.stage f q33) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q9.run (q15.run (q24.run
          (q32.run i)))))) (@Transfer.Prog.models_empty q32.stage) (@Rep.reidx _ q4 _ z.f _ q26 q32) :); have q36 := (Rep.reidx (@Rep.reidx _ q8 _ b.val _ (@Rep.reidx _ q8 _ b.val q10 q11 q15) q24) q32 :);
          have q37 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ b.val _ (fun i => q10 (q15.run (q24.run (q32.run i)))) q35 q36 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.vol._proof_1 z b.val) _ q37 :);
          have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Input.sz z b) _ (fun i => Shape.vol (q10 (q15.run (q24.run (q32.run i))))) (@Transfer.Prog.models_empty q32.stage) q38 :); have q40 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) (fixed ℝ) _ (Input.M z) _ (fun i => Nat.cast (q2 (q5.run (q9.run (q15.run (q24.run (q32.run i)))))).s.M) q39 (@Transfer.Prog.rep_read _ _ _ _ _ _ (Input.M._proof_1 z) _ q35) :);
          have q41 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q40 :); have q153 := (fun (q42 : Reidx q32.stage) (q43 : ∀ (i : ShelfModel.Sample), Shape.vol (q10 (q15.run (q24.run (q32.run (q42.run i))))) ≤ Nat.cast (q2
          (q5.run (q9.run (q15.run (q24.run (q32.run (q42.run i))))))).s.M) => have q70 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q9.run (q15.run (q24.run (q32.run (q42.run i)))))))
          (@Transfer.Prog.models_empty q42.stage) (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ q26 q32) q42) :); have q71 := (Rep.reidx (@Rep.reidx _ q8 _ a.val _ q28 q32) q42 :); have q72 := (Transfer.Prog.models_push _ (fun ρ =>
          Shape ρ.2.g) q8 _ a.val _ (fun i => q6 (q9.run (q15.run (q24.run (q32.run (q42.run i)))))) q70 q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ (fun i => q10 (q15.run (q24.run (q32.run
          (q42.run i))))) q72 (@Rep.reidx _ q8 _ b.val _ q36 q42) :); have q74 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 z a.val b.val) _ q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _
          ((prod a b).val) _ (fun i => Shape.prod (q6 (q9.run (q15.run (q24.run (q32.run (q42.run i)))))) (q10 (q15.run (q24.run (q32.run (q42.run i)))))) q70 q74 :); have q77 := (fun (q76 : ShelfModel.Sample) => q25 (q32.run
          (q42.run q76)) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q6 (q9.run (q15.run (q24.run (q32.run (q42.run i)))))) q70 q71 :); have q79 := (Transfer.Prog.models_push _ (fun ρ =>
          Shape ρ.1.2.g) q8 _ b.val _ (fun i => q10 (q15.run (q24.run (q32.run (q42.run i))))) q78 (Rep.reidx q36 q42) :); have q80 := (Rep.reidx (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q16 q17 q24) q32) q42 :);
          have q81 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2) (batches a) _ x _ (fun i => q16 (q24.run (q32.run (q42.run i)))) q79 q80 :); have q82 := (@Transfer.Prog.models_assumeProof q42.stage
          ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2) (fun ρ => Shape.vol ρ.1.2 ≤ Nat.cast ρ.1.1.1.2.s.M) (Input.sz z b ≤ Input.M z) (Transfer.Prog.push
          ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2) (batches a) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q8
          (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) a.val) b.val) x) (@chart._proof_2 z b) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q9.run
          (q15.run (q24.run (q32.run (q42.run i))))))⟩, q6 (q9.run (q15.run (q24.run (q32.run (q42.run i)))))⟩, q10 (q15.run (q24.run (q32.run (q42.run i))))⟩, q16 (q24.run (q32.run (q42.run i)))⟩) q77 q81 :);
          have q83 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (Input.Map z a b) _ f _ (fun i => q33 (q42.run i)) q82 (@Rep.reidx _ _ _ f q33 q34 q42) :); have q84 := (Transfer.Prog.rep_read _ _ _ _ _
          (@chart._proof_3 z a b x f) _ q83 :); have q85 := (@Transfer.Prog.models_push q42.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches (prod a b)) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) (prod a b).val) (chart x f) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q9.run (q15.run (q24.run (q32.run
          (q42.run i))))))⟩, Shape.prod (q6 (q9.run (q15.run (q24.run (q32.run (q42.run i)))))) (q10 (q15.run (q24.run (q32.run (q42.run i)))))⟩) (fun i => Bundle.turn (Bundle.prod (q16 (q24.run (q32.run (q42.run i)))) (Coin.batch (Coin.pad
          (q2 (q5.run (q9.run (q15.run (q24.run (q32.run (q42.run i))))))) (q10 (q15.run (q24.run (q32.run (q42.run i))))) (chart._proof_1 ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q9.run (q15.run (q24.run (q32.run (q42.run i))))))⟩, q6 (q9.run
          (q15.run (q24.run (q32.run (q42.run i)))))⟩, q10 (q15.run (q24.run (q32.run (q42.run i))))⟩, q16 (q24.run (q32.run (q42.run i)))⟩, q25 (q32.run (q42.run i))⟩, q33 (q42.run i)⟩)))) (reflect (q33 (q42.run i)))) q75 q84 :);
          have q86 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q69) _ q85 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World)
          (@Transfer.Prog.models_empty q42.stage) (@Transfer.tr_std q42.stage Type Oracle.World) :); have q114 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q113) _ (@Transfer.Prog.models_push _ _ _ _ _ x _ _ q78 q80) :);
          have q115 := (@Transfer.Prog.models_push q42.stage ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℝ) (NSA.Arr Oracle.Worlds (fixed ℝ)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
          (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) (wallet x) (fun i => ⟨PUnit.unit, Oracle.World⟩) (fun i w => SlotList.total (q16 (q24.run (q32.run (q42.run i)))).l ((q2 (q5.run (q9.run (q15.run (q24.run (q32.run
          (q42.run i))))))).reader.fee w)) q88 q114 :); have q141 := (Transfer.Prog.rep_read _ _ _ _ _ (@Stamp.pad._proof_3 z b) _ (@Transfer.Prog.models_assumeProof _ _ _ _ _ (@Stamp.pad._proof_2 z b) _ q43
          (@Transfer.Prog.models_push _ _ _ q8 _ b.val _ _ q70 (Rep.reidx q36 q42))) :); have q142 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ b.val _ (fun i => q10 (q15.run (q24.run (q32.run (q42.run i))))) q70
          (Rep.reidx q36 q42) :); have q143 := (@Transfer.Prog.models_push q42.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Coin ρ.1.2 ρ.2) (stamps b) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8
          (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) b.val) (Stamp.pad b) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q9.run (q15.run (q24.run (q32.run (q42.run i))))))⟩, q10 (q15.run (q24.run (q32.run
          (q42.run i))))⟩) (fun i => Coin.pad (q2 (q5.run (q9.run (q15.run (q24.run (q32.run (q42.run i))))))) (q10 (q15.run (q24.run (q32.run (q42.run i))))) (Stamp.pad._proof_1 ⟨⟨⟨PUnit.unit, q2 (q5.run (q9.run (q15.run (q24.run (q32.run
          (q42.run i))))))⟩, q10 (q15.run (q24.run (q32.run (q42.run i))))⟩, q43 i⟩)) q142 q141 :); have q144 := (Transfer.Prog.rep_read _ _ _ _ _ (@Stamp.batch._proof_1 z b (Stamp.pad b)) _ q143 :);
          have q145 := (@Transfer.Prog.models_push q42.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches b) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8
          (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) b.val) (pad b) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q9.run (q15.run (q24.run (q32.run (q42.run i))))))⟩, q10 (q15.run (q24.run (q32.run (q42.run i))))⟩)
          (fun i => Coin.batch (Coin.pad (q2 (q5.run (q9.run (q15.run (q24.run (q32.run (q42.run i))))))) (q10 (q15.run (q24.run (q32.run (q42.run i))))) (Stamp.pad._proof_1 ⟨⟨⟨PUnit.unit, q2 (q5.run (q9.run (q15.run (q24.run (q32.run
          (q42.run i))))))⟩, q10 (q15.run (q24.run (q32.run (q42.run i))))⟩, q43 i⟩))) q142 q144 :); have q146 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q140) _ q145 :); have q147 := (@Transfer.Prog.models_push q42.stage
          ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ)) (fun ρ => ρ.1.2 → ℝ) (NSA.Arr Oracle.Worlds (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℝ) (NSA.Arr Oracle.Worlds (fixed ℝ))
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) (wallet x)) (wallet (pad b)) (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, fun w => SlotList.total (q16 (q24.run (q32.run
          (q42.run i)))).l ((q2 (q5.run (q9.run (q15.run (q24.run (q32.run (q42.run i))))))).reader.fee w)⟩) (fun i w => SlotList.total (Coin.batch (Coin.pad (q2 (q5.run (q9.run (q15.run (q24.run (q32.run (q42.run i))))))) (q10 (q15.run
          (q24.run (q32.run (q42.run i))))) (Stamp.pad._proof_1 ⟨⟨⟨PUnit.unit, q2 (q5.run (q9.run (q15.run (q24.run (q32.run (q42.run i))))))⟩, q10 (q15.run (q24.run (q32.run (q42.run i))))⟩, q43 i⟩))).l ((q2 (q5.run (q9.run (q15.run
          (q24.run (q32.run (q42.run i))))))).reader.fee w)) q115 q146 :); have q148 := (Transfer.tr_eq _ _ (wallet (chart x f)) _ _ _ q86 (Transfer.Prog.rep_read _ _ _ _ _ q87 _ q147) :); have q151 := (fun (q149 : ShelfModel.Sample) =>
          q0 _ (q6 (q9.run (q15.run (q24.run (q32.run (q42.run q149)))))) _ (q16 (q24.run (q32.run (q42.run q149)))) (q25 (q32.run (q42.run q149))) (q33 (q42.run q149)) (q43 q149) :); (Transfer.doneBase q42.stage _
          (Transfer.finish _ _ q148 q151) :) :); (Transfer.dischargeProof _ _ _ (_root_.id (@Stamp.pad._proof_2 z b)) _ q41 q153 :) :); (Transfer.discharge _ _ (Input.Map z a b) _ _ q31 q155 :) :); (Transfer.dischargeProof _ _ _ (_root_.id
          (@chart._proof_2 z b)) _ q23 q157 :) :); (Transfer.discharge _ _ (batches a) _ _ q14 q159 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _
          (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ z.f q2 q3 q5))) q160 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ z.f _ q2
          (@Transfer.Prog.models_empty q1) q3)) q162 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q164 :)
        exact Transfer.doneClose _ _ q166); clear x wallet_chart f; intro capture capture capture x capture f capture); funext w; simp [_root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_eq, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.card_bag, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.l_wrap, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_aux, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_mk, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_read, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_key, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Fork.l_input, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_minusI, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Rename.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_turn, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_minusK, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_diff, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Tape.slots_block, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_noop, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_tap, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_c, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_ofBag, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_proj, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_pi]
  rw [e,wallet_pad]; (suffices q0 : ∀ (capture : Frame) (capture_1 : Shape capture.g) (x : Bundle (Catalog.tokens capture.C) capture_1), ((fun w => SlotList.total x.l (capture.reader.fee w)) + fun x => 0) = fun w => SlotList.total x.l
                        (capture.reader.fee w) from (by
                         set_option backward.isDefEq.respectTransparency false in
                         have q13 := @instAddElArrFixed._proof_1 Oracle.Worlds ℝ Real.instAdd (wallet x) (iconst Oracle.Worlds 0)
                         have q39 := fun (q15 : ShelfModel.Stage) => have q37 := (fun (q16 : ShelfModel.Sample → Frame) (q17 : Rep q15 z.f q16) => have q35 := (fun (q18 : Reidx q15) (q19 : (i : ShelfModel.Sample) → Shape (q16
                           (q18.run i)).g) (q20 : Rep q18.stage a.val q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q16 (q18.run i)) (@Transfer.Prog.models_empty q18.stage)
                           (Rep.reidx q17 q18) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q19 q21 q20 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle
                           (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q22 :); have q34 := (fun (q24 : Reidx q18.stage) (q25 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q16 (q18.run (q24.run i))).C) (q19 (q24.run i)))
                           (q26 : Rep q24.stage x q25) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q16 (q18.run (q24.run i))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx
                           (Rep.reidx q17 q18) q24) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q19 (q24.run i)) q27 (@Rep.reidx _ _ _ a.val q19 q20 q24) :);
                           have q29 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ q25 q28 q26 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type)
                           (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q24.stage) (@Transfer.tr_std q24.stage Type Oracle.World) :); have q31 := (Transfer.Prog.models_push _ (fun ρ =>
                           Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q30 (@Transfer.tr_std q24.stage Type ℝ) :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q31 :); have q33 := (Transfer.Prog.fits _
                           (fun ρ => Oracle.World → ℝ) (fun ρ w => SlotList.total ρ.2.l (ρ.1.1.2.reader.fee w)) _ Oracle.Read _ q29 q32 :); (Transfer.doneBase q24.stage _ q33 :) :); (Transfer.discharge _ _ (batches a) _ _ q23 q34 :) :);
                           (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q15 _ _ _ _ (@Transfer.Prog.models_push q15 (PUnit.{1}) _ _ _ z.f _ q16 (@Transfer.Prog.models_empty q15) q17)) q35 :) :);
                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15 (Type 2) Frame) q37 :)
                         let q44 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds
                         have q58 := fun (q1 : ShelfModel.Stage) => have q56 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q54 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
                           (q6 : Rep q4.stage a.val q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                           have q8 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q8 :);
                           have q53 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q10.run i))).C) (q5 (q10.run i))) (q12 : Rep q10.stage x q11) =>
                           have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q10.stage)
                           (@Transfer.tr_std q10.stage Type Oracle.World) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage)
                           (Rep.reidx (Rep.reidx q3 q4) q10) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q5 (q10.run i)) q40 (@Rep.reidx _ _ _ a.val q5 q6 q10) :);
                           have q42 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ q11 q41 q12 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q39) _ q42 :);
                           have q45 := (@Transfer.Prog.models_push q10.stage ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℝ) (NSA.Arr Oracle.Worlds (fixed ℝ)) q44 (wallet x) (fun i => ⟨PUnit.unit, Oracle.World⟩) (fun i w => SlotList.total
                           (q11 i).l ((q2 (q4.run (q10.run i))).reader.fee w)) q14 q43 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (@iconst._proof_1 (fixed ℝ) Oracle.Worlds 0) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _
                           (@Transfer.Prog.models_push _ _ _ _ q44 _ _ _ q14 (@Transfer.tr_std _ Type ℝ)) (@Transfer.tr_std _ ℝ _)) :); have q47 := (@Transfer.Prog.models_push q10.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ)) (fun ρ =>
                           ρ.1.2 → ℝ) (NSA.Arr Oracle.Worlds (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℝ) (NSA.Arr Oracle.Worlds (fixed ℝ)) q44 (wallet x)) (iconst Oracle.Worlds 0) (fun i =>
                           ⟨⟨PUnit.unit, Oracle.World⟩, fun w => SlotList.total (q11 i).l ((q2 (q4.run (q10.run i))).reader.fee w)⟩) (fun i x => 0) q45 q46 :); have q48 := (Transfer.tr_eq _ _ _ (wallet x) _ _
                           (Transfer.Prog.rep_read _ _ _ _ _ q13 _ q47) q43 :); have q51 := (fun (q49 : ShelfModel.Sample) => q0 (q2 (q4.run (q10.run q49))) (q5 (q10.run q49)) (q11 q49) :); (Transfer.doneBase q10.stage _
                           (Transfer.finish _ _ q48 q51) :) :); (Transfer.discharge _ _ (batches a) _ _ q9 q53 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                           (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q56 :)
                         exact Transfer.doneClose _ _ q58); clear x wallet_chart e; intro capture capture x); funext; simp

def reset : Oracle.Read :=
  z.L • (x.diffRead y - x.stage.rateRead + (x.diffRead y - y.stage.rateRead)) +
    iconst _ (slack a)

variable {x y}

theorem reset_reads (h : x.Ready) (k : y.Ready) :
    Reads z ω (x.reset y)
      (lip z * ((y.sale ω k).leak (x.sale ω h) + (x.sale ω h).leak (y.sale ω k))) := by
  rw [← add_zero (lip z * _), HX.Zone.leak_eq,HX.Zone.leak_eq,sup_comm]
  exact ((((diff_reads ω h k).sub (dim_reads ..)).add
    ((diff_reads ω h k).sub (dim_reads ..))).mul (by (set_option backward.isDefEq.respectTransparency false in
                                                      have q2 := And.right (@And.right _ _ (@And.right _ _ (@Input.j_size z)))
                                                      have q3 := fun (q1 : ¬Scale.Mod z.G (Input.L z)) => q1 (And.right q2)
                                                      exact Classical.byContradiction q3))).add (reads_slack_zero ..)

open Inv.Palette.Trade

set_option maxHeartbeats 4000000 in
theorem on_reset (h : x.Ready) (k : y.Ready) :
    On z fun w => y.wallet w ≤ (x.wallet + x.reset y) w := by
  unfold On
  (suffices q0 : ∀ (F : Frame) (a : Shape F.g) {x : Bundle (Catalog.tokens F.C) a}, Inv.Palette.GoodLot F.toPalette x.l → ∀ {y : Bundle (Catalog.tokens F.C) a}, Inv.Palette.GoodLot F.toPalette y.l → ∃ (t : Inv.Palette.Ticket F.toPalette), Requested F.book t ∧ ∀ (w : Oracle.World), Inv.Palette.Holds F.extra
     (F.reader.table w) (F.reader.fee w) t → (fun (w : Oracle.World) => SlotList.total y.l (F.reader.fee w)) w ≤ ((fun (w : Oracle.World) => SlotList.total x.l (F.reader.fee w)) + (F.s.L • (((fun (w : Oracle.World) => Db.diff
     (F.reader.table w) x y) - fun (w : Oracle.World) => ∑ i : (Bundle.ctx x).I, Db.rate (F.reader.table w) ((Bundle.ctx x).slot i)) + ((fun (w : Oracle.World) => Db.diff (F.reader.table w) x y) - fun (w : Oracle.World) =>
     ∑ i : (Bundle.ctx y).I, Db.rate (F.reader.table w) ((Bundle.ctx y).slot i))) + fun (x : Oracle.World) => (Nat.cast F.s.M)⁻¹ + Shape.vol a / Nat.cast F.s.G)) w from (by
      set_option backward.isDefEq.respectTransparency false in
      let q9 := Input.shapes z
      let q18 := batches a
      let q57 := fixed ℝ
      have q82 := fun (q58 : ShelfModel.Stage) => have q80 := (fun (q59 : ShelfModel.Sample → Frame) (q60 : Rep q58 z.f q59) => have q78 := (fun (q61 : Reidx q58) (q62 : (i : ShelfModel.Sample) → Shape (q59 (q61.run i)).g)
        (q63 : Rep q61.stage a.val q62) => have q64 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q59 (q61.run i)) (@Transfer.Prog.models_empty q61.stage) (Rep.reidx q60 q61) :);
        have q65 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q9 _ a.val _ q62 q64 q63 :); have q66 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q65 :); have q77 := (fun
        (q67 : Reidx q61.stage) (q68 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q59 (q61.run (q67.run i))).C) (q62 (q67.run i))) (q69 : Rep q67.stage y q68) => have q70 := (Transfer.Prog.models_push _ (fun ρ => Frame)
        (fixed Frame) _ z.f _ (fun i => q59 (q61.run (q67.run i))) (@Transfer.Prog.models_empty q67.stage) (Rep.reidx (Rep.reidx q60 q61) q67) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q9 _ a.val _ (fun i => q62
        (q67.run i)) q70 (@Rep.reidx _ q9 _ a.val q62 q63 q67) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) q18 _ y _ q68 q71 q69 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q67.stage) (@Transfer.tr_std q67.stage Type Oracle.World) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q57 _ (fun i => ℝ) q73 (@Transfer.tr_std q67.stage Type ℝ) :); have q75 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q74 :); have q76 := (Transfer.Prog.fits _ (fun ρ => Oracle.World → ℝ)
        (fun ρ w => SlotList.total ρ.2.l (ρ.1.1.2.reader.fee w)) _ Oracle.Read _ q72 q75 :); (Transfer.doneBase q67.stage _ q76 :) :); (Transfer.discharge _ _ q18 _ _ q66 q77 :) :); (Transfer.discharge _ _ q9 _ _
        (@Transfer.Prog.rep_readType q58 _ _ _ _ (@Transfer.Prog.models_push q58 (PUnit.{1}) _ _ _ z.f _ q59 (@Transfer.Prog.models_empty q58) q60)) q78 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q58 (Type 2) Frame) q80 :)
      let q86 := NSA.Arr Oracle.Worlds q57
      let q93 := wallet x + reset x y
      have q94 := @instAddElArrFixed._proof_1 Oracle.Worlds ℝ Real.instAdd (wallet x) (reset x y)
      have q119 := fun (q95 : ShelfModel.Stage) => have q117 := (fun (q96 : ShelfModel.Sample → Frame) (q97 : Rep q95 z.f q96) => have q115 := (fun (q98 : Reidx q95) (q99 : (i : ShelfModel.Sample) → Shape (q96 (q98.run i)).g)
        (q100 : Rep q98.stage a.val q99) => have q101 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q96 (q98.run i)) (@Transfer.Prog.models_empty q98.stage) (Rep.reidx q97 q98) :);
        have q102 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q9 _ a.val _ q99 q101 q100 :); have q103 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q102 :); have q114 := (fun
        (q104 : Reidx q98.stage) (q105 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q96 (q98.run (q104.run i))).C) (q99 (q104.run i))) (q106 : Rep q104.stage x q105) => have q107 := (Transfer.Prog.models_push _ (fun ρ => Frame)
        (fixed Frame) _ z.f _ (fun i => q96 (q98.run (q104.run i))) (@Transfer.Prog.models_empty q104.stage) (Rep.reidx (Rep.reidx q97 q98) q104) :); have q108 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q9 _ a.val _ (fun i =>
        q99 (q104.run i)) q107 (@Rep.reidx _ q9 _ a.val q99 q100 q104) :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) q18 _ x _ q105 q108 q106 :); have q110 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q104.stage) (@Transfer.tr_std q104.stage Type Oracle.World) :); have q111 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ q57 _ (fun i => ℝ) q110 (@Transfer.tr_std q104.stage Type ℝ) :); have q112 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q111 :); have q113 := (Transfer.Prog.fits _ (fun ρ =>
        Oracle.World → ℝ) (fun ρ w => SlotList.total ρ.2.l (ρ.1.1.2.reader.fee w)) _ Oracle.Read _ q109 q112 :); (Transfer.doneBase q104.stage _ q113 :) :); (Transfer.discharge _ _ q18 _ _ q103 q114 :) :); (Transfer.discharge _ _ q9 _ _
        (@Transfer.Prog.rep_readType q95 _ _ _ _ (@Transfer.Prog.models_push q95 (PUnit.{1}) _ _ _ z.f _ q96 (@Transfer.Prog.models_empty q95) q97)) q115 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q95 (Type 2) Frame) q117 :)
      let q124 := diffRead x y
      let q125 := q124 - Stage.rateRead (stage x)
      let q126 := q124 - Stage.rateRead (stage y)
      let q127 := q125 + q126
      let q128 := Input.L z • q127
      have q129 := @instAddElArrFixed._proof_1 Oracle.Worlds ℝ Real.instAdd q128 (iconst Oracle.Worlds (slack a))
      have q130 := @instSMulHyElArrFixed._proof_1 Oracle.Worlds ℝ ℝ instSMulOfMul (Input.L z) q127
      have q133 := @instAddElArrFixed._proof_1 Oracle.Worlds ℝ Real.instAdd q125 q126
      have q134 := @instSubElArrFixed._proof_1 Oracle.Worlds ℝ Real.instSub q124 (Stage.rateRead (stage x))
      have q143 := @instSubElArrFixed._proof_1 Oracle.Worlds ℝ Real.instSub q124 (Stage.rateRead (stage y))
      have q151 := @instAddHy._proof_1 ℝ Real.instAdd ((Input.M z)⁻¹) (Input.sz z a / Input.Gbig z)
      have q156 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (Input.sz z a) (Input.Gbig z)
      have q195 := fun (q1 : ShelfModel.Stage) => have q193 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q191 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
        have q189 := (fun (q6 : Reidx q4.stage) (q7 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q6.run i))).g) (q8 : Rep q6.stage a.val q7) => have q187 := (fun (q10 : Reidx q6.stage) (q11 : ∀ (i : ShelfModel.Sample), q7 (q10.run i) = q7
        (q10.run i)) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q10.run i)))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q10) :);
        have q13 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q9 _ a.val _ (fun i => q7 (q10.run i)) q12 (@Rep.reidx _ q9 _ a.val q7 q8 q10) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle
        (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q13 :); have q186 := (fun (q15 : Reidx q10.stage) (q16 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q6.run (q10.run (q15.run i))))).C) (q7 (q10.run (q15.run i))))
        (q17 : Rep q15.stage x q16) => have q19 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q10) q15 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q10.run
        (q15.run i))))) (@Transfer.Prog.models_empty q15.stage) q19 :); have q21 := (Rep.reidx (@Rep.reidx _ q9 _ a.val q7 q8 q10) q15 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q9 _ a.val _ (fun i => q7 (q10.run
        (q15.run i))) q20 q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) q18 _ x _ q16 q22 q17 :); have q24 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        Inv.Palette.GoodLot ρ.1.1.2.toPalette ρ.2.l) _ _ q23 :); have q184 := (fun (q25 : Reidx q15.stage) (q26 : ∀ (i : ShelfModel.Sample), Inv.Palette.GoodLot (q2 (q4.run (q6.run (q10.run (q15.run (q25.run i)))))).toPalette (q16
        (q25.run i)).l) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q10.run (q15.run (q25.run i)))))) (@Transfer.Prog.models_empty q25.stage)
        (@Rep.reidx _ _ _ z.f _ q19 q25) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q9 _ a.val _ (fun i => q7 (q10.run (q15.run (q25.run i)))) q27 (Rep.reidx q21 q25) :); have q29 := (Transfer.Prog.rep_readType _
        (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q28 :); have q183 := (fun (q30 : Reidx q25.stage) (q31 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run i))))))).C) (q7
        (q10.run (q15.run (q25.run (q30.run i)))))) (q32 : Rep q30.stage y q31) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run i)))))))
        (@Transfer.Prog.models_empty q30.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ q19 q25) q30) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q9 _ a.val _ (fun i => q7 (q10.run (q15.run (q25.run
        (q30.run i))))) q33 (Rep.reidx (Rep.reidx q21 q25) q30) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) q18 _ y _ q31 q34 q32 :); have q36 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        Inv.Palette.GoodLot ρ.1.1.2.toPalette ρ.2.l) _ _ q35 :); have q181 := (fun (q37 : Reidx q30.stage) (q38 : ∀ (i : ShelfModel.Sample), Inv.Palette.GoodLot (q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run
        (q37.run i)))))))).toPalette (q31 (q37.run i)).l) => have q39 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run i))))))))
        (@Transfer.Prog.models_empty q37.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ q19 q25) q30) q37) :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => Inv.Palette.Ticket ρ.2.toPalette) _ _ q39 :);
        have q176 := (fun (q41 : Obj.El (Input.Tickets z)) (q42 : Reidx q37.stage) (q43 : (i : ShelfModel.Sample) → Inv.Palette.Ticket (q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run i))))))))).toPalette)
        (q44 : Rep q42.stage q41 q43) => have q45 := (Rep.reidx (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ q19 q25) q30) q37) q42 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Frame)
        (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run i))))))))) (@Transfer.Prog.models_empty q42.stage) q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ =>
        Inv.Palette.Ticket ρ.2.toPalette) (Input.Tickets z) _ q41 _ q43 q46 q44 :); have q48 := (Transfer.Prog.tr_readProp _ (fun ρ => Requested ρ.1.2.book ρ.2) _ _ q47 :); have q120 := (Rep.reidx (@Rep.reidx _ q18 _ x _
        (@Rep.reidx _ q18 _ x _ (@Rep.reidx _ q18 _ x q16 q17 q25) q30) q37) q42 :); have q173 := (fun (q49 : Obj.El Oracle.Worlds) (q50 : Reidx q42.stage) (q51 : ShelfModel.Sample → Oracle.World) (q52 : Rep q50.stage q49 q51) =>
        have q53 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run (q50.run i)))))))))) (@Transfer.Prog.models_empty q50.stage)
        (@Rep.reidx _ _ _ z.f _ q45 q50) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World) Oracle.Worlds _ q49 _ q51 q53 q52 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Inv.Palette.Ticket ρ.1.2.toPalette)
        (Input.Tickets z) _ q41 _ (fun i => q43 (q50.run i)) q54 (Rep.reidx q44 q50) :); have q56 := (Transfer.Prog.tr_readProp _ (fun ρ => Inv.Palette.Holds ρ.1.1.2.extra (ρ.1.1.2.reader.table ρ.1.2)
        (ρ.1.1.2.reader.fee ρ.1.2) ρ.2) _ _ q55 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q9 _ a.val _ (fun i => q7 (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run (q50.run i)))))))) q53
        (@Rep.reidx _ q9 _ a.val _ (@Rep.reidx _ q9 _ a.val _ (@Rep.reidx _ q9 _ a.val _ (Rep.reidx (Rep.reidx q21 q25) q30) q37) q42) q50) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Bundle
        (Catalog.tokens ρ.1.2.C) ρ.2) q18 _ y _ (fun i => q31 (q37.run (q42.run (q50.run i)))) q83 (@Rep.reidx _ q18 _ y _ (@Rep.reidx _ q18 _ y _ (@Rep.reidx _ q18 _ y q31 q32 q37) q42) q50) :);
        have q85 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q82) _ q84 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World)
        (@Transfer.Prog.models_empty q50.stage) (@Transfer.tr_std q50.stage Type Oracle.World) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q57 _ (fun i => ℝ) q87
        (@Transfer.tr_std q50.stage Type ℝ) :); have q89 := (@Transfer.Prog.models_push q50.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q86 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) q57) (wallet y) (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun i w => SlotList.total (q31 (q37.run
        (q42.run (q50.run i)))).l ((q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run (q50.run i)))))))))).reader.fee w)) q88 q85 :); have q90 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) Oracle.Worlds _ q49 _ q51 q89 q52 :); have q91 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Oracle.Worlds q57 (wallet y) q49) _ q90 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q57 _ (ieval
        (wallet y) q49) _ (fun i => SlotList.total (q31 (q37.run (q42.run (q50.run i)))).l ((q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run (q50.run i)))))))))).reader.fee (q51 i)))
        (@Transfer.Prog.models_empty q50.stage) q91 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) q18 _ x _ (fun i => q16 (q25.run (q30.run (q37.run (q42.run (q50.run i)))))) q83
        (Rep.reidx q120 q50) :); have q122 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q119) _ q121 :); have q123 := (@Transfer.Prog.models_push q50.stage ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℝ) q86
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) (wallet x) (fun i => ⟨PUnit.unit, Oracle.World⟩) (fun i w => SlotList.total (q16 (q25.run (q30.run (q37.run (q42.run
        (q50.run i)))))).l ((q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run (q50.run i)))))))))).reader.fee w)) q87 q122 :); have q131 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.L._proof_1 z) _ q53 :);
        have q132 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q57 _ (Input.L z) _ (fun i => (q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run (q50.run i)))))))))).s.L) q87 q131 :);
        have q135 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2) q18 _ y _ (fun i => q31 (q37.run (q42.run (q50.run i)))) q121 (@Rep.reidx _ q18 _ y _ (@Rep.reidx _ q18 _ y _
        (@Rep.reidx _ q18 _ y q31 q32 q37) q42) q50) :); have q136 := (Transfer.Prog.rep_read _ _ _ _ _ (@diffRead._proof_1 z a x y) _ q135 :); have q137 := (@Transfer.Prog.models_push q50.stage ((_ : PUnit.{1}) × Type) (fun ρ =>
        ρ.2 → ℝ) q86 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) q124 (fun i => ⟨PUnit.unit, Oracle.World⟩) (fun i w => Db.diff ((q2 (q4.run (q6.run (q10.run (q15.run (q25.run
        (q30.run (q37.run (q42.run (q50.run i)))))))))).reader.table w) (q16 (q25.run (q30.run (q37.run (q42.run (q50.run i)))))) (q31 (q37.run (q42.run (q50.run i))))) q87 q136 :); have q138 := (Transfer.Prog.rep_read _ _ _ _ _
        (@stage._proof_1 z a x) _ q121 :); have q139 := (@Transfer.Prog.models_push q50.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
        (fixed Frame) Transfer.Prog.empty z.f) (stage x) (fun i => ⟨PUnit.unit, q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run (q50.run i)))))))))⟩) (fun i => Bundle.ctx (q16 (q25.run (q30.run (q37.run (q42.run
        (q50.run i))))))) q53 q138 :); have q140 := (Transfer.Prog.rep_read _ _ _ _ _ (@Stage.rateRead._proof_1 z (stage x)) _ q139 :); have q141 := (@Transfer.Prog.models_push q50.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ)) (fun ρ =>
        ρ.1.2 → ℝ) q86 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℝ) q86 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) q124) (Stage.rateRead (stage x)) (fun i =>
        ⟨⟨PUnit.unit, Oracle.World⟩, fun w => Db.diff ((q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run (q50.run i)))))))))).reader.table w) (q16 (q25.run (q30.run (q37.run (q42.run (q50.run i)))))) (q31 (q37.run
        (q42.run (q50.run i))))⟩) (fun i w => ∑ i_1, Db.rate ((q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run (q50.run i)))))))))).reader.table w) ((Bundle.ctx (q16 (q25.run (q30.run (q37.run (q42.run
        (q50.run i))))))).slot i_1)) q137 q140 :); have q142 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ℝ) q86 _ q125 _ (fun i => (fun w => Db.diff ((q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run
        (q50.run i)))))))))).reader.table w) (q16 (q25.run (q30.run (q37.run (q42.run (q50.run i)))))) (q31 (q37.run (q42.run (q50.run i))))) - fun w => ∑ i_1, Db.rate ((q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run
        (q42.run (q50.run i)))))))))).reader.table w) ((Bundle.ctx (q16 (q25.run (q30.run (q37.run (q42.run (q50.run i))))))).slot i_1)) q87 (Transfer.Prog.rep_read _ _ _ _ _ q134 _ q141) :); have q144 := (Transfer.Prog.rep_read _ _ _ _ _
        (@stage._proof_1 z a y) _ q84 :); have q145 := (@Transfer.Prog.models_push q50.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
        (fixed Frame) Transfer.Prog.empty z.f) (stage y) (fun i => ⟨PUnit.unit, q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run (q50.run i)))))))))⟩) (fun i => Bundle.ctx (q31 (q37.run (q42.run
        (q50.run i))))) q53 q144 :); have q146 := (Transfer.Prog.rep_read _ _ _ _ _ (@Stage.rateRead._proof_1 z (stage y)) _ q145 :); have q147 := (@Transfer.Prog.models_push q50.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ)) (fun ρ =>
        ρ.1.2 → ℝ) q86 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℝ) q86 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) q124) (Stage.rateRead (stage y)) (fun i =>
        ⟨⟨PUnit.unit, Oracle.World⟩, fun w => Db.diff ((q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run (q50.run i)))))))))).reader.table w) (q16 (q25.run (q30.run (q37.run (q42.run (q50.run i)))))) (q31 (q37.run
        (q42.run (q50.run i))))⟩) (fun i w => ∑ i_1, Db.rate ((q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run (q50.run i)))))))))).reader.table w) ((Bundle.ctx (q31 (q37.run (q42.run
        (q50.run i))))).slot i_1)) q137 q146 :); have q148 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q86 _ q126 _ (fun i => (fun w => Db.diff ((q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run
        (q50.run i)))))))))).reader.table w) (q16 (q25.run (q30.run (q37.run (q42.run (q50.run i)))))) (q31 (q37.run (q42.run (q50.run i))))) - fun w => ∑ i_1, Db.rate ((q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run
        (q42.run (q50.run i)))))))))).reader.table w) ((Bundle.ctx (q31 (q37.run (q42.run (q50.run i))))).slot i_1)) q142 (Transfer.Prog.rep_read _ _ _ _ _ q143 _ q147) :); have q149 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → ℝ) q86 _ q127 _ (fun i => ((fun w => Db.diff ((q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run (q50.run i)))))))))).reader.table w) (q16 (q25.run (q30.run (q37.run (q42.run (q50.run i)))))) (q31
        (q37.run (q42.run (q50.run i))))) - fun w => ∑ i_1, Db.rate ((q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run (q50.run i)))))))))).reader.table w) ((Bundle.ctx (q16 (q25.run (q30.run (q37.run (q42.run
        (q50.run i))))))).slot i_1)) + ((fun w => Db.diff ((q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run (q50.run i)))))))))).reader.table w) (q16 (q25.run (q30.run (q37.run (q42.run (q50.run i)))))) (q31
        (q37.run (q42.run (q50.run i))))) - fun w => ∑ i_1, Db.rate ((q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run (q50.run i)))))))))).reader.table w) ((Bundle.ctx (q31 (q37.run (q42.run
        (q50.run i))))).slot i_1))) q132 (Transfer.Prog.rep_read _ _ _ _ _ q133 _ q148) :); have q150 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ℝ) q86 _ q128 _ (fun i => (q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run
        (q42.run (q50.run i)))))))))).s.L • (((fun w => Db.diff ((q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run (q50.run i)))))))))).reader.table w) (q16 (q25.run (q30.run (q37.run (q42.run (q50.run i)))))) (q31
        (q37.run (q42.run (q50.run i))))) - fun w => ∑ i_1, Db.rate ((q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run (q50.run i)))))))))).reader.table w) ((Bundle.ctx (q16 (q25.run (q30.run (q37.run (q42.run
        (q50.run i))))))).slot i_1)) + ((fun w => Db.diff ((q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run (q50.run i)))))))))).reader.table w) (q16 (q25.run (q30.run (q37.run (q42.run (q50.run i)))))) (q31
        (q37.run (q42.run (q50.run i))))) - fun w => ∑ i_1, Db.rate ((q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run (q50.run i)))))))))).reader.table w) ((Bundle.ctx (q31 (q37.run (q42.run
        (q50.run i))))).slot i_1)))) q87 (Transfer.Prog.rep_read _ _ _ _ _ q130 _ q149) :); have q152 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.M._proof_1 z) _ q53 :); have q153 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q57 _
        (Input.M z) _ (fun i => Nat.cast (q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run (q50.run i)))))))))).s.M) (@Transfer.Prog.models_empty q50.stage) q152 :); have q154 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instInvHy._proof_1 ℝ Real.instInv (Input.M z)) _ q153 :); have q155 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q57 _ ((Input.M z)⁻¹) _ (fun i => (Nat.cast (q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run
        (q50.run i)))))))))).s.M)⁻¹) (@Transfer.Prog.models_empty q50.stage) q154 :); have q157 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q9 _ a.val _ (fun i => q7 (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run
        (q50.run i)))))))) q53 (@Rep.reidx _ q9 _ a.val _ (@Rep.reidx _ q9 _ a.val _ (@Rep.reidx _ q9 _ a.val _ (Rep.reidx (Rep.reidx q21 q25) q30) q37) q42) q50) :); have q158 := (Transfer.Prog.rep_read _ _ _ _ _
        (Input.vol._proof_1 z a.val) _ q157 :); have q159 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q57 _ (Input.sz z a) _ (fun i => Shape.vol (q7 (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run (q50.run i)))))))))
        (@Transfer.Prog.models_empty q50.stage) q158 :); have q160 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.Gbig._proof_1 z) _ q53 :); have q161 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q57 _ (Input.Gbig z) _ (fun i => Nat.cast (q2
        (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run (q50.run i)))))))))).s.G) q159 q160 :); have q162 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q57 _ (Input.sz z a / Input.Gbig z) _ (fun i => Shape.vol (q7
        (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run (q50.run i)))))))) / Nat.cast (q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run (q50.run i)))))))))).s.G) q155
        (Transfer.Prog.rep_read _ _ _ _ _ q156 _ q161) :); have q163 := (@Transfer.Prog.models_push q50.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2) q57 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) q57) (slack a) (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun i => (Nat.cast (q2 (q4.run (q6.run
        (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run (q50.run i)))))))))).s.M)⁻¹ + Shape.vol (q7 (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run (q50.run i)))))))) / Nat.cast (q2 (q4.run (q6.run (q10.run (q15.run (q25.run
        (q30.run (q37.run (q42.run (q50.run i)))))))))).s.G) q88 (Transfer.Prog.rep_read _ _ _ _ _ q151 _ q162) :); have q164 := (Transfer.Prog.rep_read _ _ _ _ _ (@iconst._proof_1 q57 Oracle.Worlds (slack a)) _ q163 :);
        have q165 := (@Transfer.Prog.models_push q50.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ)) (fun ρ => ρ.1.2 → ℝ) q86 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℝ) q86 (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) q128) (iconst Oracle.Worlds (slack a)) (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, (q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run
        (q50.run i)))))))))).s.L • (((fun w => Db.diff ((q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run (q50.run i)))))))))).reader.table w) (q16 (q25.run (q30.run (q37.run (q42.run (q50.run i)))))) (q31 (q37.run
        (q42.run (q50.run i))))) - fun w => ∑ i_1, Db.rate ((q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run (q50.run i)))))))))).reader.table w) ((Bundle.ctx (q16 (q25.run (q30.run (q37.run (q42.run
        (q50.run i))))))).slot i_1)) + ((fun w => Db.diff ((q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run (q50.run i)))))))))).reader.table w) (q16 (q25.run (q30.run (q37.run (q42.run (q50.run i)))))) (q31
        (q37.run (q42.run (q50.run i))))) - fun w => ∑ i_1, Db.rate ((q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run (q50.run i)))))))))).reader.table w) ((Bundle.ctx (q31 (q37.run (q42.run
        (q50.run i))))).slot i_1)))⟩) (fun i x => (Nat.cast (q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run (q50.run i)))))))))).s.M)⁻¹ + Shape.vol (q7 (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run
        (q50.run i)))))))) / Nat.cast (q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run (q50.run i)))))))))).s.G) q150 q164 :); have q166 := (@Transfer.Prog.models_push q50.stage
        ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ)) (fun ρ => ρ.1.2 → ℝ) q86 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℝ) q86 (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) (wallet x)) (reset x y) (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, fun w => SlotList.total (q16 (q25.run (q30.run (q37.run (q42.run (q50.run i)))))).l ((q2 (q4.run (q6.run
        (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run (q50.run i)))))))))).reader.fee w)⟩) (fun i => (q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run (q50.run i)))))))))).s.L • (((fun w => Db.diff ((q2
        (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run (q50.run i)))))))))).reader.table w) (q16 (q25.run (q30.run (q37.run (q42.run (q50.run i)))))) (q31 (q37.run (q42.run (q50.run i))))) - fun w => ∑ i_1, Db.rate
        ((q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run (q50.run i)))))))))).reader.table w) ((Bundle.ctx (q16 (q25.run (q30.run (q37.run (q42.run (q50.run i))))))).slot i_1)) + ((fun w => Db.diff ((q2 (q4.run
        (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run (q50.run i)))))))))).reader.table w) (q16 (q25.run (q30.run (q37.run (q42.run (q50.run i)))))) (q31 (q37.run (q42.run (q50.run i))))) - fun w => ∑ i_1, Db.rate ((q2
        (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run (q50.run i)))))))))).reader.table w) ((Bundle.ctx (q31 (q37.run (q42.run (q50.run i))))).slot i_1))) + fun x => (Nat.cast (q2 (q4.run (q6.run (q10.run (q15.run
        (q25.run (q30.run (q37.run (q42.run (q50.run i)))))))))).s.M)⁻¹ + Shape.vol (q7 (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run (q50.run i)))))))) / Nat.cast (q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run
        (q42.run (q50.run i)))))))))).s.G) q123 (Transfer.Prog.rep_read _ _ _ _ _ q129 _ q165) :); have q167 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q86 _ q93 _ (fun i => (fun w => SlotList.total (q16 (q25.run (q30.run
        (q37.run (q42.run (q50.run i)))))).l ((q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run (q50.run i)))))))))).reader.fee w)) + ((q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run
        (q50.run i)))))))))).s.L • (((fun w => Db.diff ((q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run (q50.run i)))))))))).reader.table w) (q16 (q25.run (q30.run (q37.run (q42.run (q50.run i)))))) (q31 (q37.run
        (q42.run (q50.run i))))) - fun w => ∑ i_1, Db.rate ((q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run (q50.run i)))))))))).reader.table w) ((Bundle.ctx (q16 (q25.run (q30.run (q37.run (q42.run
        (q50.run i))))))).slot i_1)) + ((fun w => Db.diff ((q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run (q50.run i)))))))))).reader.table w) (q16 (q25.run (q30.run (q37.run (q42.run (q50.run i)))))) (q31
        (q37.run (q42.run (q50.run i))))) - fun w => ∑ i_1, Db.rate ((q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run (q50.run i)))))))))).reader.table w) ((Bundle.ctx (q31 (q37.run (q42.run
        (q50.run i))))).slot i_1))) + fun x => (Nat.cast (q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run (q50.run i)))))))))).s.M)⁻¹ + Shape.vol (q7 (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run
        (q50.run i)))))))) / Nat.cast (q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run (q50.run i)))))))))).s.G)) q88 (Transfer.Prog.rep_read _ _ _ _ _ q94 _ q166) :); have q168 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.2) Oracle.Worlds _ q49 _ q51 q167 q52 :); have q169 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Oracle.Worlds q57 q93 q49) _ q168 :); have q170 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q57 _
        (ieval q93 q49) _ (fun (i : ShelfModel.Sample) => ((fun (w : Oracle.World) => SlotList.total (q16 (q25.run (q30.run (q37.run (q42.run (q50.run i)))))).l ((q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run
        (q50.run i)))))))))).reader.fee w)) + ((q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run (q50.run i)))))))))).s.L • (((fun (w : Oracle.World) => Db.diff ((q2 (q4.run (q6.run (q10.run (q15.run (q25.run
        (q30.run (q37.run (q42.run (q50.run i)))))))))).reader.table w) (q16 (q25.run (q30.run (q37.run (q42.run (q50.run i)))))) (q31 (q37.run (q42.run (q50.run i))))) - fun (w : Oracle.World) => ∑ i_1 : (Bundle.ctx (q16 (q25.run (q30.run
        (q37.run (q42.run (q50.run i))))))).I, Db.rate ((q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run (q50.run i)))))))))).reader.table w) ((Bundle.ctx (q16 (q25.run (q30.run (q37.run (q42.run
        (q50.run i))))))).slot i_1)) + ((fun (w : Oracle.World) => Db.diff ((q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run (q50.run i)))))))))).reader.table w) (q16 (q25.run (q30.run (q37.run (q42.run
        (q50.run i)))))) (q31 (q37.run (q42.run (q50.run i))))) - fun (w : Oracle.World) => ∑ i_1 : (Bundle.ctx (q31 (q37.run (q42.run (q50.run i))))).I, Db.rate ((q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run
        (q50.run i)))))))))).reader.table w) ((Bundle.ctx (q31 (q37.run (q42.run (q50.run i))))).slot i_1))) + fun (x : Oracle.World) => (Nat.cast (q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run
        (q50.run i)))))))))).s.M)⁻¹ + Shape.vol (q7 (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run (q50.run i)))))))) / Nat.cast (q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run (q50.run i)))))))))).s.G))
        (q51 i)) q92 q169 :); have q171 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q170 :); (Transfer.tr_arrow (Input.Done z q41 q49) _ _ _ q56 q171 :) :); have q174 := (@Transfer.tr_all q42.stage Oracle.Worlds (fun i =>
        Oracle.World) (fun w => Input.Done z q41 w → ieval (wallet y) w ≤ ieval q93 w) (fun (i : ShelfModel.Sample) (w : Oracle.World) => Inv.Palette.Holds (q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run
        (q42.run i))))))))).extra ((q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run i))))))))).reader.table w) ((q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run i))))))))).reader.fee w)
        (q43 i) → SlotList.total (q31 (q37.run (q42.run i))).l ((q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run i))))))))).reader.fee w) ≤ ((fun (w : Oracle.World) => SlotList.total (q16 (q25.run (q30.run (q37.run
        (q42.run i))))).l ((q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run i))))))))).reader.fee w)) + ((q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run i))))))))).s.L • (((fun
        (w : Oracle.World) => Db.diff ((q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run i))))))))).reader.table w) (q16 (q25.run (q30.run (q37.run (q42.run i))))) (q31 (q37.run (q42.run i)))) - fun
        (w : Oracle.World) => ∑ i_1 : (Bundle.ctx (q16 (q25.run (q30.run (q37.run (q42.run i)))))).I, Db.rate ((q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run i))))))))).reader.table w) ((Bundle.ctx (q16 (q25.run
        (q30.run (q37.run (q42.run i)))))).slot i_1)) + ((fun (w : Oracle.World) => Db.diff ((q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run i))))))))).reader.table w) (q16 (q25.run (q30.run (q37.run
        (q42.run i))))) (q31 (q37.run (q42.run i)))) - fun (w : Oracle.World) => ∑ i_1 : (Bundle.ctx (q31 (q37.run (q42.run i)))).I, Db.rate ((q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run
        (q42.run i))))))))).reader.table w) ((Bundle.ctx (q31 (q37.run (q42.run i)))).slot i_1))) + fun (x : Oracle.World) => (Nat.cast (q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run i))))))))).s.M)⁻¹ + Shape.vol
        (q7 (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run i))))))) / Nat.cast (q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run (q42.run i))))))))).s.G)) w) (@Transfer.tr_std q42.stage Type Oracle.World) q173 :);
        (Transfer.tr_and (Input.Needs z q41) _ _ _ q48 q174 :) :); have q177 := (@Transfer.tr_ex q37.stage (Input.Tickets z) (fun i => Inv.Palette.Ticket (q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run i)))))))).toPalette)
        (fun t => Input.Needs z t ∧ ∀ (w : Obj.El Oracle.Worlds), Input.Done z t w → ieval (wallet y) w ≤ ieval q93 w) (fun (i : ShelfModel.Sample) (t : Inv.Palette.Ticket (q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run
        (q37.run i)))))))).toPalette) => Requested (q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run i)))))))).book t ∧ ∀ (w : Oracle.World), Inv.Palette.Holds (q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run
        (q37.run i)))))))).extra ((q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run i)))))))).reader.table w) ((q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run i)))))))).reader.fee w) t → SlotList.total (q31
        (q37.run i)).l ((q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run i)))))))).reader.fee w) ≤ ((fun (w : Oracle.World) => SlotList.total (q16 (q25.run (q30.run (q37.run i)))).l ((q2 (q4.run (q6.run (q10.run (q15.run
        (q25.run (q30.run (q37.run i)))))))).reader.fee w)) + ((q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run i)))))))).s.L • (((fun (w : Oracle.World) => Db.diff ((q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run
        (q37.run i)))))))).reader.table w) (q16 (q25.run (q30.run (q37.run i)))) (q31 (q37.run i))) - fun (w : Oracle.World) => ∑ i_1 : (Bundle.ctx (q16 (q25.run (q30.run (q37.run i))))).I, Db.rate ((q2 (q4.run (q6.run (q10.run (q15.run
        (q25.run (q30.run (q37.run i)))))))).reader.table w) ((Bundle.ctx (q16 (q25.run (q30.run (q37.run i))))).slot i_1)) + ((fun (w : Oracle.World) => Db.diff ((q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run
        (q37.run i)))))))).reader.table w) (q16 (q25.run (q30.run (q37.run i)))) (q31 (q37.run i))) - fun (w : Oracle.World) => ∑ i_1 : (Bundle.ctx (q31 (q37.run i))).I, Db.rate ((q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run
        (q37.run i)))))))).reader.table w) ((Bundle.ctx (q31 (q37.run i))).slot i_1))) + fun (x : Oracle.World) => (Nat.cast (q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run i)))))))).s.M)⁻¹ + Shape.vol (q7 (q10.run (q15.run
        (q25.run (q30.run (q37.run i)))))) / Nat.cast (q2 (q4.run (q6.run (q10.run (q15.run (q25.run (q30.run (q37.run i)))))))).s.G)) w) q40 q176 :); have q179 := (fun (q178 : ShelfModel.Sample) => q0 _ _ (q26 (q30.run (q37.run q178)))
        (q38 q178) :); (Transfer.doneBase q37.stage _ (Transfer.finish _ _ q177 q179) :) :); (Transfer.dischargeProof _ _ _ (Ready.good k) _ q36 q181 :) :); (Transfer.discharge _ _ q18 _ _ q29 q183 :) :); (Transfer.dischargeProof _ _ _
        (Ready.good h) _ q24 q184 :) :); (Transfer.discharge _ _ q18 _ _ q14 q186 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ q9 _ _ _ q7 q7 q8 q8) q187 :) :); (Transfer.discharge _ _ q9 _ _
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q189 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q191 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q193 :)
      exact Transfer.doneClose _ _ q195); clear x y on_reset h k; intro F a x g y k')
  refine ⟨.trade (.reset x y g k'),trivial,?_⟩
  intro w t
  change Honest _ _ _ at t
  simp only [Honest,payout,input,output,payoff,one_mul] at t
  rw [show vol (.reset x y g k') = a.vol from x.vol.symm] at t
  change y.l.total (F.reader.fee w) ≤ x.l.total (F.reader.fee w) +
    (F.s.L * ((F.reader.table w).diff x y - x.l.total (F.reader.table w).rkey +
      ((F.reader.table w).diff x y - y.l.total (F.reader.table w).rkey)) +
      F.s.slack a.vol)
  linarith

/-- Moderate evaluation via comparison with pad. -/
theorem wallet_reads (h : x.Ready) : Reads z ω x.wallet (x.amount ω) := by
  have rp : Reads z ω (pad a).wallet 0 := by rw [wallet_pad]; exact reads_zero
  exact reads_between reads_zero (rp.add (reset_reads ω (pad_ready _) h)) x.bounded
    (on_reset (pad_ready _) h) fun w t =>
      ⟨by rw [iconst_apply]; exact x.wallet_nn w, t⟩

theorem amount_nn (h : x.Ready) : 0 ≤ x.amount ω :=
  reads_zero.le (wallet_reads ω h) on_true fun w _ => by
    rw [iconst_apply]; exact x.wallet_nn w

/-- Lipschitz by Reset ticket (again lengths via differences). -/
theorem change_le (h : x.Ready) (k : y.Ready) :
    x.amount ω ≤ y.amount ω +
      lip z * ((x.sale ω h).leak (y.sale ω k) + (y.sale ω k).leak (x.sale ω h)) :=
  (wallet_reads ω h).le ((wallet_reads ω k).add (reset_reads ω k h)) (on_reset k h) fun _ t => t

theorem amount_eq (h : x.Ready) (k : y.Ready) (e : x.sale ω h = y.sale ω k) :
    x.amount ω = y.amount ω := by
  have zero : (y.sale ω k).leak (y.sale ω k) = 0 := HX.Zone.leak_eq_zero.mpr le_rfl
  exact le_antisymm (by simpa [e,zero] using change_le ω h k)
    (by simpa [e,zero] using change_le ω k h)

end Batch

/-- Total fee on a batch presenting zone; well defined. -/
def ht (U : (C z).Zone a) := (emblem U).batch.amount Oracle.master

theorem Batch.ht_zone (x : Batch a) (h : x.Ready) :
    ht (x.zone h) = x.amount Oracle.master :=
  amount_eq _ (emblem_ready _) h (zone_emblem _)

theorem Batch.ht_reads (x : Batch a) (h : x.Ready) :
    Reads z Oracle.master x.wallet (ht (x.zone h)) := by
  rw [ht_zone]; exact wallet_reads _ h

theorem legal_ht : Legal (@ht z) := by
  suffices h : ∀ (I : Probe) (x : Obj.El ↑I → (Input.sig z).Wire), Plot x → ∀ (x_1 : (i : Obj.El ↑I) → (C z).Zone (x i)), Plot x_1 → Plot fun i => ht (x_1 i) from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => h J_1 (fun j =>
    x (ieval r j)) (Plot.reindex ‹Plot x› r) x_1 ‹Plot x_1›
  refine fun P a ha U hu => (?_ : Plot fun i => ht (U i))
  obtain ⟨x,h,k,rfl⟩ := present_batch (plot_iff_legal.mp ha) (plot_iff_legal.mp hu)
  exact plot_reads (r := fun p => (x p).wallet) (by exact Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => Oracle.World → ℝ) (fun ρ w => SlotList.total ρ.2.l
                                                      (ρ.1.1.2.reader.fee w)) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (Transfer.Prog.plot_push
    ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.2) P) (plot_val ha)) (Plot.app (k P) (plot_id P)))) fun p => (x p).ht_reads (h p)

theorem ht_change (U V : (C z).Zone a) :
    ht U ≤ ht V + lip z * (U.leak V + V.leak U) := by
  obtain ⟨x,h,rfl⟩ := rep U
  obtain ⟨y,k,rfl⟩ := rep V
  rw [Batch.ht_zone,Batch.ht_zone]
  exact Batch.change_le _ h k

theorem ht_prod (U : (C z).Zone a) (V : (C z).Zone b) :
    ht (U.prod V) = ht U + ht V := by
  obtain ⟨x,h,rfl⟩ := rep U
  obtain ⟨y,k,rfl⟩ := rep V
  rw [← Batch.zone_pair]
  refine (Batch.ht_reads ..).eq ((x.ht_reads h).add (y.ht_reads k)) on_true ?_
  (suffices q0 : ∀ (capture : Frame) (capture_1 capture_2 : Shape capture.g) (x : Bundle (Catalog.tokens capture.C) capture_1) (y : Bundle (Catalog.tokens capture.C) capture_2) (w : Oracle.World), True → (fun w => SlotList.total
     (Bundle.prod x y).l (capture.reader.fee w)) w = ((fun w => SlotList.total x.l (capture.reader.fee w)) + fun w => SlotList.total y.l (capture.reader.fee w)) w from (by
      set_option backward.isDefEq.respectTransparency false in
      let q7 := Input.shapes z
      let q27 := Batch.pair x y
      have q54 := fun (q29 : ShelfModel.Stage) => have q52 := (fun (q30 : ShelfModel.Sample → Frame) (q31 : Rep q29 z.f q30) => have q50 := (fun (q32 : Reidx q29) (q33 : (i : ShelfModel.Sample) → Shape (q30 (q32.run i)).g)
        (q34 : Rep q32.stage (prod a b).val q33) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q30 (q32.run i)) (@Transfer.Prog.models_empty q32.stage) (Rep.reidx q31 q32) :);
        have q36 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ ((prod a b).val) _ q33 q35 q34 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q36 :); have q48 := (fun
        (q38 : Reidx q32.stage) (q39 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q30 (q32.run (q38.run i))).C) (q33 (q38.run i))) (q40 : Rep q38.stage q27 q39) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Frame)
        (fixed Frame) _ z.f _ (fun i => q30 (q32.run (q38.run i))) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx (Rep.reidx q31 q32) q38) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ ((prod a b).val) _
        (fun i => q33 (q38.run i)) q41 (@Rep.reidx _ q7 _ _ q33 q34 q38) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches (prod a b)) _ q27 _ q39 q42 q40 :);
        have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q38.stage) (@Transfer.tr_std q38.stage Type Oracle.World) :);
        have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q44 (@Transfer.tr_std q38.stage Type ℝ) :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q45 :);
        have q47 := (Transfer.Prog.fits _ (fun ρ => Oracle.World → ℝ) (fun ρ w => SlotList.total ρ.2.l (ρ.1.1.2.reader.fee w)) _ Oracle.Read _ q43 q46 :); (Transfer.doneBase q38.stage _ q47 :) :); (Transfer.discharge _ _ (batches
        (prod a b)) _ _ q37 q48 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q29 _ _ _ _ (@Transfer.Prog.models_push q29 (PUnit.{1}) _ _ _ z.f _ q30 (@Transfer.Prog.models_empty q29) q31)) q50 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29 (Type 2) Frame) q52 :)
      let q69 := NSA.Arr Oracle.Worlds (fixed ℝ)
      let q74 := Batch.wallet x + Batch.wallet y
      have q75 := @instAddElArrFixed._proof_1 Oracle.Worlds ℝ Real.instAdd (Batch.wallet x) (Batch.wallet y)
      have q100 := fun (q76 : ShelfModel.Stage) => have q98 := (fun (q77 : ShelfModel.Sample → Frame) (q78 : Rep q76 z.f q77) => have q96 := (fun (q79 : Reidx q76) (q80 : (i : ShelfModel.Sample) → Shape (q77 (q79.run i)).g)
        (q81 : Rep q79.stage a.val q80) => have q82 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q77 (q79.run i)) (@Transfer.Prog.models_empty q79.stage) (Rep.reidx q78 q79) :);
        have q83 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ q80 q82 q81 :); have q84 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q83 :); have q95 := (fun
        (q85 : Reidx q79.stage) (q86 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q77 (q79.run (q85.run i))).C) (q80 (q85.run i))) (q87 : Rep q85.stage x q86) => have q88 := (Transfer.Prog.models_push _ (fun ρ => Frame)
        (fixed Frame) _ z.f _ (fun i => q77 (q79.run (q85.run i))) (@Transfer.Prog.models_empty q85.stage) (Rep.reidx (Rep.reidx q78 q79) q85) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q80
        (q85.run i)) q88 (@Rep.reidx _ q7 _ a.val q80 q81 q85) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ q86 q89 q87 :); have q91 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q85.stage) (@Transfer.tr_std q85.stage Type Oracle.World) :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q91 (@Transfer.tr_std q85.stage Type ℝ) :); have q93 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q92 :); have q94 := (Transfer.Prog.fits _ (fun ρ =>
        Oracle.World → ℝ) (fun ρ w => SlotList.total ρ.2.l (ρ.1.1.2.reader.fee w)) _ Oracle.Read _ q90 q93 :); (Transfer.doneBase q85.stage _ q94 :) :); (Transfer.discharge _ _ (batches a) _ _ q84 q95 :) :); (Transfer.discharge _ _ q7 _ _
        (@Transfer.Prog.rep_readType q76 _ _ _ _ (@Transfer.Prog.models_push q76 (PUnit.{1}) _ _ _ z.f _ q77 (@Transfer.Prog.models_empty q76) q78)) q96 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q76 (Type 2) Frame) q98 :)
      have q127 := fun (q103 : ShelfModel.Stage) => have q125 := (fun (q104 : ShelfModel.Sample → Frame) (q105 : Rep q103 z.f q104) => have q123 := (fun (q106 : Reidx q103) (q107 : (i : ShelfModel.Sample) → Shape (q104 (q106.run i)).g)
        (q108 : Rep q106.stage b.val q107) => have q109 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q104 (q106.run i)) (@Transfer.Prog.models_empty q106.stage) (Rep.reidx q105 q106) :);
        have q110 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ b.val _ q107 q109 q108 :); have q111 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q110 :); have q122 := (fun
        (q112 : Reidx q106.stage) (q113 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q104 (q106.run (q112.run i))).C) (q107 (q112.run i))) (q114 : Rep q112.stage y q113) => have q115 := (Transfer.Prog.models_push _ (fun ρ => Frame)
        (fixed Frame) _ z.f _ (fun i => q104 (q106.run (q112.run i))) (@Transfer.Prog.models_empty q112.stage) (Rep.reidx (Rep.reidx q105 q106) q112) :); have q116 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ b.val _
        (fun i => q107 (q112.run i)) q115 (@Rep.reidx _ q7 _ b.val q107 q108 q112) :); have q117 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches b) _ y _ q113 q116 q114 :);
        have q118 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q112.stage) (@Transfer.tr_std q112.stage Type Oracle.World) :);
        have q119 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q118 (@Transfer.tr_std q112.stage Type ℝ) :); have q120 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q119 :); have q121 := (Transfer.Prog.fits _ (fun ρ => Oracle.World → ℝ) (fun ρ w => SlotList.total ρ.2.l (ρ.1.1.2.reader.fee w)) _ Oracle.Read _ q117 q120 :); (Transfer.doneBase q112.stage _ q121 :) :);
        (Transfer.discharge _ _ (batches b) _ _ q111 q122 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q103 _ _ _ _ (@Transfer.Prog.models_push q103 (PUnit.{1}) _ _ _ z.f _ q104
        (@Transfer.Prog.models_empty q103) q105)) q123 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q103 (Type 2) Frame) q125 :)
      have q149 := fun (q1 : ShelfModel.Stage) => have q147 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q145 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
        (q6 : Rep q4.stage a.val q5) => have q143 := (fun (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q8.run i))).g) (q10 : Rep q8.stage b.val q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Frame)
        (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q5
        (q8.run i)) q11 (@Rep.reidx _ q7 _ a.val q5 q6 q8) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q12 :); have q142 := (fun (q14 : Reidx q8.stage)
        (q15 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q8.run (q14.run i)))).C) (q5 (q8.run (q14.run i)))) (q16 : Rep q14.stage x q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _
        (fun i => q2 (q4.run (q8.run (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ b.val _ (fun i => q9
        (q14.run i)) q17 (@Rep.reidx _ q7 _ b.val q9 q10 q14) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q18 :); have q141 := (fun (q20 : Reidx q14.stage)
        (q21 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q8.run (q14.run (q20.run i))))).C) (q9 (q14.run (q20.run i)))) (q22 : Rep q20.stage y q21) => have q135 := (fun (q23 : Obj.El Oracle.Worlds)
        (q24 : Reidx q20.stage) (q25 : ShelfModel.Sample → Oracle.World) (q26 : Rep q24.stage q23 q25) => have q28 := (@ieval._proof_1 Oracle.Worlds (fixed ℝ) (Batch.wallet q27) q23 :); have q55 := (Rep.reidx (@Rep.reidx _ q7 _ a.val _
        (@Rep.reidx _ q7 _ a.val _ (@Rep.reidx _ q7 _ a.val q5 q6 q8) q14) q20) q24 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run (q14.run (q20.run (q24.run i))))))
        (@Transfer.Prog.models_empty q24.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q14) q20) q24) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _
        (fun i => q5 (q8.run (q14.run (q20.run (q24.run i))))) q56 q55 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ (fun i => q9 (q14.run (q20.run (q24.run i)))) q57 (@Rep.reidx _ q7 _ b.val _
        (@Rep.reidx _ q7 _ b.val _ (@Rep.reidx _ q7 _ b.val q9 q10 q14) q20) q24) :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 z a.val b.val) _ q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape ρ.2.g) q7 _ ((prod a b).val) _ (fun i => Shape.prod (q5 (q8.run (q14.run (q20.run (q24.run i))))) (q9 (q14.run (q20.run (q24.run i))))) q56 q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _
        (fun i => q5 (q8.run (q14.run (q20.run (q24.run i))))) q56 q55 :); have q62 := (Rep.reidx (@Rep.reidx _ q7 _ b.val _ (@Rep.reidx _ q7 _ b.val q9 q10 q14) q20) q24 :); have q63 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape ρ.1.2.g) q7 _ b.val _ (fun i => q9 (q14.run (q20.run (q24.run i)))) q61 q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2) (batches a) _ x _ (fun i => q15 (q20.run
        (q24.run i))) q63 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q15 q16 q20) q24) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.1.1.2.C) ρ.1.2) (batches b) _ y _ (fun i => q21 (q24.run i)) q64
        (@Rep.reidx _ _ _ y q21 q22 q24) :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (@Batch.pair._proof_1 z a b x y) _ q65 :); have q67 := (@Transfer.Prog.models_push q24.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ =>
        Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches (prod a b)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f)
        (prod a b).val) q27 (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q8.run (q14.run (q20.run (q24.run i)))))⟩, Shape.prod (q5 (q8.run (q14.run (q20.run (q24.run i))))) (q9 (q14.run (q20.run (q24.run i))))⟩) (fun i => Bundle.prod (q15 (q20.run
        (q24.run i))) (q21 (q24.run i))) q60 q66 :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q54) _ q67 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _
        (fun i => Oracle.World) (@Transfer.Prog.models_empty q24.stage) (@Transfer.tr_std q24.stage Type Oracle.World) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q70
        (@Transfer.tr_std q24.stage Type ℝ) :); have q72 := (@Transfer.Prog.models_push q24.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q69 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) (fixed ℝ)) (Batch.wallet q27) (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun i w => SlotList.total
        (Bundle.prod (q15 (q20.run (q24.run i))) (q21 (q24.run i))).l ((q2 (q4.run (q8.run (q14.run (q20.run (q24.run i)))))).reader.fee w)) q71 q68 :); have q73 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) Oracle.Worlds _ q23 _ q25 q72 q26 :); have q101 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q100) _ (@Transfer.Prog.models_push _ _ _ _ _ x _ _ q61 (@Rep.reidx _ _ _ x _
        (@Rep.reidx _ _ _ x q15 q16 q20) q24)) :); have q102 := (@Transfer.Prog.models_push q24.stage ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℝ) q69 (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) (Batch.wallet x) (fun i => ⟨PUnit.unit, Oracle.World⟩) (fun i w => SlotList.total (q15 (q20.run (q24.run i))).l ((q2 (q4.run (q8.run (q14.run (q20.run
        (q24.run i)))))).reader.fee w)) q70 q101 :); have q128 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q127) _ (@Transfer.Prog.models_push _ _ _ _ _ y _ _ (@Transfer.Prog.models_push _ _ _ q7 _ b.val _ _ q56 q62)
        (@Rep.reidx _ _ _ y q21 q22 q24)) :); have q129 := (@Transfer.Prog.models_push q24.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ)) (fun ρ => ρ.1.2 → ℝ) q69 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℝ) q69
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) (Batch.wallet x)) (Batch.wallet y) (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, fun w => SlotList.total (q15 (q20.run
        (q24.run i))).l ((q2 (q4.run (q8.run (q14.run (q20.run (q24.run i)))))).reader.fee w)⟩) (fun i w => SlotList.total (q21 (q24.run i)).l ((q2 (q4.run (q8.run (q14.run (q20.run (q24.run i)))))).reader.fee w)) q102 q128 :);
        have q130 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q69 _ q74 _ (fun i => (fun w => SlotList.total (q15 (q20.run (q24.run i))).l ((q2 (q4.run (q8.run (q14.run (q20.run (q24.run i)))))).reader.fee w)) + fun w =>
        SlotList.total (q21 (q24.run i)).l ((q2 (q4.run (q8.run (q14.run (q20.run (q24.run i)))))).reader.fee w)) q71 (Transfer.Prog.rep_read _ _ _ _ _ q75 _ q129) :); have q131 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) Oracle.Worlds _ q23 _ q25 q130 q26 :); have q132 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Oracle.Worlds (fixed ℝ) q74 q23) _ q131 :); have q133 := (Transfer.tr_eq _ _ (ieval (Batch.wallet q27) q23)
        (ieval q74 q23) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q28 _ q73) q132 :); (Transfer.tr_arrow _ _ _ _ (@Transfer.tr_const q24.stage True) q133 :) :); have q136 := (Transfer.tr_all _ _ (fun w => True → ieval
        (Batch.wallet q27) w = ieval q74 w) (fun i w => True → SlotList.total (Bundle.prod (q15 (q20.run i)) (q21 i)).l ((q2 (q4.run (q8.run (q14.run (q20.run i))))).reader.fee w) = ((fun w => SlotList.total (q15 (q20.run i)).l ((q2 (q4.run
        (q8.run (q14.run (q20.run i))))).reader.fee w)) + fun w => SlotList.total (q21 i).l ((q2 (q4.run (q8.run (q14.run (q20.run i))))).reader.fee w)) w) (@Transfer.tr_std q20.stage Type Oracle.World) q135 :); have q139 := (fun
        (q137 : ShelfModel.Sample) => q0 (q2 (q4.run (q8.run (q14.run (q20.run q137))))) (q5 (q8.run (q14.run (q20.run q137)))) (q9 (q14.run (q20.run q137))) (q15 (q20.run q137)) (q21 q137) :); (Transfer.doneBase q20.stage _
        (Transfer.finish _ _ q136 q139) :) :); (Transfer.discharge _ _ (batches b) _ _ q19 q141 :) :); (Transfer.discharge _ _ (batches a) _ _ q13 q142 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q143 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q145 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q147 :)
      exact Transfer.doneClose _ _ q149); clear x h y k; intro capture capture capture x y); simp [_root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_eq, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.card_bag, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.l_wrap, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_aux, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_mk, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_read, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_key, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Fork.l_input, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_minusI, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Rename.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_turn, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_minusK, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_diff, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Tape.slots_block, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_noop, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_tap, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_c, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_ofBag, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_proj, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_pi]
