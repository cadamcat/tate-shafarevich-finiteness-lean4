-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.HX.Finite

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA HX Growth

def NSA.Scale.eye (g G : Scale) : Obs G := ⟨min g G,min_le_right ..,1,zero_lt_one⟩

namespace HX

variable {g h G : Scale} {kx : Sig G} {C : HX G kx}

scoped notation:50 u:51 " ⊆ₐ[" g "] " v:51 => LeAt (Scale.eye g _) u v
scoped notation:50 u:51 " ≡ₐ[" g "] " v:51 => EqAt (Scale.eye g _) u v

theorem Obs.eye_vanish {x : G.R} :
    (g.eye G).Vanish x ↔ g.Tiny x.val := by
  change (min g G).Tiny x.val ↔ _
  rcases le_total g G with e|e
  · rw [min_eq_left e]
  rw [min_eq_right e]
  by_cases x0 : x = 0 <;> (first
                           | (set_option backward.isDefEq.respectTransparency false in
                              have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                              let q5 := Tropic.Step.one q4
                              have q9 := fun (q7 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q7)
                              have q11 := fun (q6 : Tropic.Cmp q4 (Scale.v G) q5 (Scale.R.val x)) => Tropic.Step.cmp_link _ _ _ _ q6 q9 (@Iff.mp _ _ (@RTrop.eq G x _) x0)
                              have q12 := @Iff.mpr _ (¬Tropic.Cmp q4 (Scale.v G) q5 (Scale.R.val x)) (Iff.refl (¬Grow (Scale.v G) 1 (Scale.R.val x))) q11
                              have q16 := fun (q1 : ¬(Scale.Tiny G (Scale.R.val x) ↔ Scale.Tiny g (Scale.R.val x))) => have q14 := (fun (q2 : ¬Tropic.Cmp q4 (Scale.v g) q5 (Scale.R.val x)) => have q13 := (Tropic.Op.iffPos (Scale.Tiny G
                                (Scale.R.val x)) (Scale.Tiny g (Scale.R.val x)) q12 (@Iff.mpr _ _ (@Iff.refl _) q2) :); (q1 q13 :) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q14) q9 (@Iff.mp _ _ (@RTrop.eq G x _) x0) :)
                              exact Classical.byContradiction q16)
                           | (set_option backward.isDefEq.respectTransparency false in
                              have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                              let q7 := Tropic.Step.one q6
                              have q10 := fun (q8 : Tropic.Good q6 false false (Scale.R.val x)) => Iff.mp (Iff.refl (¬x = 0)) x0 (@Iff.mpr _ _ (@RTrop.eq G x _) q8)
                              let q12 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val x) (@Scale.R.val G 0)
                              have q13 := Tropic.Op.impApp _ _ (@Scale.R.gap G x 0) (@Iff.mpr _ _ (@Iff.refl _) q10)
                              have q15 := fun (q11 : ¬Tropic.Cmp q6 (Scale.v G) q7 q12) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 q12) (Iff.refl (¬Scale.Tiny G q12)) q13 (@Iff.mpr _ _ (@Iff.refl _) q11)
                              have q16 := Tropic.Step.cmp_link q6 (Scale.v G) (Scale.R.val x) q7 (@Scale.R.mod G x) q10
                              let q17 := Tropic.Step.cost q6 (Scale.v G)
                              have q18 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                              let q19 : (Tropic.Basis q6) := { base := 11, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q17) fun h => q7) (Tropic.fork q6 2 (fun h => Scale.v G) fun h => Scale.R.val x))
                                                                 (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q12) fun h => Tropic.Step.zero q6) (Tropic.fork q6 6 (fun h => 2) fun h => Tropic.Op.sub q6 2 (Scale.v G))) }
                              have q20 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q19 1 q7 11 rfl rfl) _ _ (Tropic.spot_intro q6 q19 4 q12 11 rfl rfl) (Classical.byContradiction q15) q16 (Tropic.Mag.rootMark q6 (Scale.v G))
                              have q21 := Tropic.spot_intro q6 q19 3 (Scale.R.val x) 11 rfl rfl
                              let q23 := Tropic.Step.two q6
                              have q24 := Tropic.Lin.ofZero _ _ false q12 _ (@Tropic.Lin.rzNeg q6 q19 _ (@Tropic.Lin.radd q6 q19 q12 _ (Tropic.spot_intro q6 q19 4 q12 11 rfl rfl) _ _ (@Tropic.spot_intro q6 q19 5 _ 11 rfl rfl) _ _ q21
                                (@Tropic.Op.subRow q6 _ _)))
                              have q25 := Tropic.spot_intro q6 q19 5 (Tropic.Step.zero q6) 11 rfl rfl
                              have q26 := Tropic.Lin.ofGood _ _ false q12 false _ _ q25 rfl
                              have q28 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q15) q16
                              have q30 := fun (q22 : ¬Tropic.Cmp q6 q23 q12 (Scale.R.val x)) => have q27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 5)) q26 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))
                                (Tropic.Lin.ofSmall _ _ false _ true _ _ q21 q22) :); (Tropic.Lin.finish q6 q19 false q12 true (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.spot_intro q6 q19 4 q12 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                         (Nat.pow 11 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))))
                                                                                         (Tropic.Lin.plus _ _ _ _ _ q24 _ q27) 0 (@Tropic.checked q6 q19 _ 11 rfl rfl) q28 :)
                              have q31 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q19 4 q12 11 rfl rfl) _ _ q21 (Classical.byContradiction q30) q28 (Tropic.Mag.twoMark q6 (Scale.v G))
                              have q32 := Tropic.checked q6 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))))) 11 rfl rfl
                              have q34 := fun (q4 : ¬Tropic.Cmp q6 (Scale.v G) q7 (Scale.R.val x)) => have q33 := (Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _ (Tropic.spot_intro q6 q19 1 q7 11 rfl rfl) q4 q10 _
                                (Tropic.Mag.plus _ _ _ _ q20 _ q31) q32 :); (Tropic.Mag.finish _ _ q33 :)
                              have q36 := fun (q3 : ¬Grow (Scale.v G) 1 (Scale.R.val x)) => @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 (Scale.R.val x)) (Iff.refl (¬Grow (Scale.v G) 1 (Scale.R.val x))) q3 (Classical.byContradiction q34)
                              have q40 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q19 1 q7 11 rfl rfl)
                              have q41 := Tropic.Mag.ofUnit _ _ (Scale.v g) _ (Tropic.Mag.negUnit _ _ _ q40)
                              have q42 := Tropic.spot_intro q6 q19 2 (Scale.v G) 11 rfl rfl
                              have q46 := fun (q44 : Tropic.Good q6 false false q17) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q44)
                              have q54 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzPlus q6 q19 _ (@Tropic.Lin.rscale q6 q19 _ _ (@Tropic.spot_intro q6 q19 6 _ 11 rfl rfl) q7 _ (Tropic.spot_intro q6 q19 1 q7 11 rfl rfl) 1 2
                                (@Tropic.Op.castRow q6 2)) _ (@Tropic.Lin.radd q6 q19 _ _ (@Tropic.spot_intro q6 q19 7 _ 11 rfl rfl) _ _ q42 _ _ (@Tropic.spot_intro q6 q19 6 _ 11 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
                              have q55 := Tropic.spot_intro q6 q19 7 (Tropic.Op.sub q6 2 (Scale.v G)) 11 rfl rfl
                              have q56 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 2 (Scale.v G))) (Tropic.Op.leSub q6 2 (Scale.v G)) (Scale.two_le G)
                              have q59 := fun (q53 : ¬Tropic.Promo q6 true q7 (Scale.v G)) => have q57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q42 q53)
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q55 q56) :);
                                (Tropic.Lin.finish q6 q19 true q7 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q6 q19 1 q7 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                   (Nat.pow 11 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.spot (Nat.pow 11 2)))
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7)))))
                                   (Tropic.Lin.plus _ _ _ _ _ q54 _ q57) 1 (@Tropic.checked q6 q19 _ 11 rfl rfl) (Tropic.Step.pos_one q6) :)
                              have q60 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q59)
                              have q61 := Tropic.Mag.weak _ _ _ _ _ _ q42 _ _ (Tropic.spot_intro q6 q19 1 q7 11 rfl rfl) e (Tropic.Step.cmp_link _ q23 _ _ q60 q16) (Tropic.Mag.rootMark q6 (Scale.v g))
                              have q65 := Tropic.checked q6 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3))
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) 11 rfl rfl
                              have q67 := fun (q1 : ¬(Scale.Tiny G (Scale.R.val x) ↔ Scale.Tiny g (Scale.R.val x))) => have q38 := (fun (q2 : ¬¬Grow (Scale.v g) 1 (Scale.R.val x)) => have q37 := (Tropic.Op.iffNeg (Scale.Tiny G
                                (Scale.R.val x)) (Scale.Tiny g (Scale.R.val x)) q36 q2 :); (q1 q37 :) :); have q39 := (@Iff.mp _ (¬Tropic.Cmp q6 (Scale.v g) q7 (Scale.R.val x)) (Iff.refl (¬Grow (Scale.v g) 1 (Scale.R.val x)))
                                (Classical.byContradiction q38) :); have q51 := (fun (q43 : Tropic.Cmp q6 q23 q17 q7) => have q47 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q19 0 q17 11 rfl rfl) _ _
                                (Tropic.spot_intro q6 q19 1 q7 11 rfl rfl) q43 q46 (Tropic.Mag.twoMark q6 (Scale.v g)) :); have q48 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q19 0 q17 11 rfl rfl) _
                                (Tropic.Mag.plus _ _ _ _ q41 _ q47) (@Tropic.checked q6 q19 _ 11 rfl rfl) :); have q49 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q19 1 q7 11 rfl rfl) _ _ q21
                                (Classical.byContradiction q34) q16 q48 :); have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _ (Tropic.spot_intro q6 q19 1 q7 11 rfl rfl) q39 q10 _ q49 (@Tropic.checked q6 q19 _ 11 rfl rfl) :);
                                (Tropic.Mag.finish _ _ q50 :) :); have q52 := (Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q6 q19 0 q17 11 rfl rfl) _ _ q42 (Tropic.Step.cost_ub _ _ q51) q46 (Tropic.Mag.twoMark q6 (Scale.v g)) :);
                                have q62 := (Tropic.Mag.plus _ _ _ _ q41 _ (Tropic.Mag.plus _ _ _ _ q52 _ q61) :); have q63 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q19 0 q17 11 rfl rfl) _ q62
                                (@Tropic.checked q6 q19 _ 11 rfl rfl) :); have q64 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q19 1 q7 11 rfl rfl) _ _ q21 (Classical.byContradiction q34) q16 q63 :);
                                have q66 := (Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _ (Tropic.spot_intro q6 q19 1 q7 11 rfl rfl) q39 q10 _ q64 q65 :); (Tropic.Mag.finish _ _ q66 :)
                              exact Classical.byContradiction q67))

variable {X : C.Obj} {U V : X.Sub}

theorem Obj.Sub.leAt_eye : U ⊆ₐ[g] V ↔ g.Tiny (U.leak V).val := by
  rw [leAt_iff_vanish, Obs.eye_vanish]

theorem LeAt.tiny (e : U ⊆ₐ[g] V) : g.Tiny (U.leak V).val := Obj.Sub.leAt_eye.mp e

theorem LeAt.weaken_eye (e : U ⊆ₐ[g] V) (hg : h ≤ g) : U ⊆ₐ[h] V := by
  rw [Obj.Sub.leAt_eye]; (set_option backward.isDefEq.respectTransparency false in
                          have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                          let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                          let q5 := Tropic.Step.one q4
                          have q7 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v g) q5 (Scale.R.val (Obj.Sub.leak U V))) (@Iff.refl _) (tiny e)
                          let q9 := Tropic.Step.cost q4 (Scale.v h)
                          have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                          have q11 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q9) (Tropic.fork q4 1 (fun h => q5) fun h_1 => Scale.v h)) (Tropic.fork q4 3 (fun h => Scale.R.val
                            (Obj.Sub.leak U V)) (Tropic.fork q4 4 (fun h => 2) fun h_1 => Tropic.Op.sub q4 2 (Scale.v h))) }) 1 q5 11 rfl rfl
                          have q12 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q11)
                          let q14 := Tropic.Step.two q4
                          have q17 := fun (q15 : Tropic.Good q4 false false q9) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q15)
                          have q19 := Tropic.Mag.ofUnit q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q9) (Tropic.fork q4 1 (fun h => q5) fun h_1 => Scale.v h)) (Tropic.fork q4 3 (fun h => Scale.R.val
                            (Obj.Sub.leak U V)) (Tropic.fork q4 4 (fun h => 2) fun h_1 => Tropic.Op.sub q4 2 (Scale.v h))) }) (Scale.v g) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q12
                          have q24 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q9) (Tropic.fork q4 1 (fun h => q5) fun h_1 => Scale.v h)) (Tropic.fork q4 3 (fun h => Scale.R.val
                            (Obj.Sub.leak U V)) (Tropic.fork q4 4 (fun h => 2) fun h_1 => Tropic.Op.sub q4 2 (Scale.v h))) }) 0 q9 11 rfl rfl
                          have q25 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q9) (Tropic.fork q4 1 (fun h => q5) fun h_1 => Scale.v h)) (Tropic.fork q4 3 (fun h => Scale.R.val
                            (Obj.Sub.leak U V)) (Tropic.fork q4 4 (fun h => 2) fun h_1 => Tropic.Op.sub q4 2 (Scale.v h))) }) 2 (Scale.v h) 11 rfl rfl
                          have q28 := Tropic.Lin.ofZero _ _ true q5 _ (@Tropic.Lin.rzPlus q4 _ _ (@Tropic.Lin.rscale q4 _ _ _ (@Tropic.spot_intro q4 _ 4 _ 11 rfl rfl) q5 _ q11 1 2 (@Tropic.Op.castRow q4 2)) _ (@Tropic.Lin.radd q4 _ _ _
                            (@Tropic.spot_intro q4 _ 5 _ 11 rfl rfl) _ _ q25 _ _ (@Tropic.spot_intro q4 _ 4 _ 11 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
                          have q29 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q9) (Tropic.fork q4 1 (fun h => q5) fun h_1 => Scale.v h)) (Tropic.fork q4 3 (fun h => Scale.R.val
                            (Obj.Sub.leak U V)) (Tropic.fork q4 4 (fun h => 2) fun h_1 => Tropic.Op.sub q4 2 (Scale.v h))) }) 5 (Tropic.Op.sub q4 2 (Scale.v h)) 11 rfl rfl
                          have q30 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 (Scale.v h))) (Tropic.Op.leSub q4 2 (Scale.v h)) (Scale.two_le h)
                          have q33 := fun (q27 : ¬Tropic.Promo q4 true q5 (Scale.v h)) => have q31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q25 q27)
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q29 q30) :);
                            (Tropic.Lin.finish q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q9) (Tropic.fork q4 1 (fun h => q5) fun h_1 => Scale.v h)) (Tropic.fork q4 3 (fun h => Scale.R.val (Obj.Sub.leak U V))
                               (Tropic.fork q4 4 (fun h => 2) fun h_1 => Tropic.Op.sub q4 2 (Scale.v h))) }) true q5 true (Tropic.Pack.spot (Nat.pow 11 1)) q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                               (Tropic.Pack.spot (Nat.pow 11 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot
                               (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))))
                               (Tropic.Lin.plus _ _ _ _ _ q28 _ q31) 1 (@Tropic.checked q4 _ _ 11 rfl rfl) (Tropic.Step.pos_one q4) :)
                          have q34 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q33)
                          have q35 := Tropic.Step.cmp_link _ q14 _ _ q34 (Tropic.Step.cmp_z _ _ _ _ q7)
                          have q36 := Tropic.Mag.weak _ _ _ _ _ _ q25 _ _ q11 hg q35 (Tropic.Mag.rootMark q4 (Scale.v g))
                          have q39 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q9) (Tropic.fork q4 1 (fun h => q5) fun h_1 => Scale.v h)) (Tropic.fork q4 3 (fun h => Scale.R.val
                            (Obj.Sub.leak U V)) (Tropic.fork q4 4 (fun h => 2) fun h_1 => Tropic.Op.sub q4 2 (Scale.v h))) }) 3 (Scale.R.val (Obj.Sub.leak U V)) 11 rfl rfl
                          have q41 := Tropic.checked q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q9) (Tropic.fork q4 1 (fun h => q5) fun h_1 => Scale.v h)) (Tropic.fork q4 3 (fun h => Scale.R.val
                            (Obj.Sub.leak U V)) (Tropic.fork q4 4 (fun h => 2) fun h_1 => Tropic.Op.sub q4 2 (Scale.v h))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) 11 rfl rfl
                          have q43 := fun (q1 : ¬Scale.Tiny h (Scale.R.val (Obj.Sub.leak U V))) => have q6 := (fun (q2 : ¬Tropic.Cmp q4 (Scale.v h) q5 (Scale.R.val (Obj.Sub.leak U V))) => q1 (@Iff.mpr _ _ (@Iff.refl _) q2) :);
                            have q8 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q6) (Tropic.Step.cmp_z _ _ _ _ q7) :); have q23 := (fun (q13 : Tropic.Cmp q4 q14 q9 q5) => have q18 := (Tropic.Mag.weak _ _ _ _ _ _
                            (@Tropic.spot_intro q4 _ 0 q9 11 rfl rfl) _ _ q11 q13 q17 (Tropic.Mag.twoMark q4 (Scale.v g)) :); have q20 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q9 11 rfl rfl) _
                            (Tropic.Mag.plus _ _ _ _ q19 _ q18) (@Tropic.checked q4 _ _ 11 rfl rfl) :); have q21 := (Tropic.Mag.weak _ _ _ _ _ _ q11 _ _ (@Tropic.spot_intro q4 _ 3 _ 11 rfl rfl) (Classical.byContradiction q6)
                            (Tropic.Step.cmp_z _ _ _ _ q7) q20 :); have q22 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 3 _ 11 rfl rfl) _ _ q11 q7 q8 _ q21 (@Tropic.checked q4 _ _ 11 rfl rfl) :);
                            (Tropic.Mag.finish _ _ q22 :) :); have q26 := (Tropic.Mag.weak _ _ _ q14 _ _ q24 _ _ q25 (Tropic.Step.cost_ub _ _ q23) q17 (Tropic.Mag.twoMark q4 (Scale.v g)) :);
                            have q37 := (Tropic.Mag.plus _ _ _ _ q26 _ q36 :); have q38 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 _ 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q19 _ q37)
                            (@Tropic.checked q4 _ _ 11 rfl rfl) :); have q40 := (Tropic.Mag.weak _ _ _ _ _ _ q11 _ _ q39 (Classical.byContradiction q6) (Tropic.Step.cmp_z _ _ _ _ q7) q38 :);
                            have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _ q39 _ _ q11 q7 q8 _ q40 q41 :); (Tropic.Mag.finish _ _ q42 :)
                          exact Classical.byContradiction q43)

theorem EqAt.weaken_eye (e : U ≡ₐ[g] V) (hg : h ≤ g) : U ≡ₐ[h] V :=
  ⟨e.1.weaken_eye hg,e.2.weaken_eye hg⟩

theorem LeAt.approx_dim (e : U ⊆ₐ[g] V) : U.dim.val ≤ₐ[g.v] V.dim.val := by
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
   have q4 := Tropic.Op.subRow q3 (Scale.R.val (Obj.Sub.dim U)) (Scale.R.val (Obj.Sub.dim V))
   let q5 := Scale.R.val (Obj.Sub.dim U) - Scale.R.val (Obj.Sub.dim V)
   let q6 := max q5 0
   let q7 := Tropic.Step.zero q3
   let q8 := Tropic.Op.sub q3 q6 q7
   let q9 : (Tropic.Basis q3) := { base := 21, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q5) fun h => Scale.R.val (Obj.Sub.dim V)) (Tropic.fork q3 2 (fun h => Scale.R.val (Obj.Sub.dim U)) (Tropic.fork q3 3
                                     (fun h => Tropic.Op.sub q3 q6 q5) fun h => q6))) (Tropic.fork q3 7 (Tropic.fork q3 5 (fun h => q8) (Tropic.fork q3 6 (fun h => q7) fun h => Scale.R.val (Obj.Sub.leak U V))) (Tropic.fork q3 8 (fun h =>
     Scale.R.val (Obj.Sub.dim V) + Scale.R.val (Obj.Sub.leak U V)) (Tropic.fork q3 9 (fun h => Tropic.Op.sub q3 (Scale.R.val (Obj.Sub.dim U)) (Scale.R.val (Obj.Sub.dim V) + Scale.R.val (Obj.Sub.leak U V))) fun h => Tropic.Step.one q3))) }
   have q10 := Tropic.spot_intro q3 q9 1 (Scale.R.val (Obj.Sub.dim V)) 21 rfl rfl
   have q11 := Tropic.spot_intro q3 q9 2 (Scale.R.val (Obj.Sub.dim U)) 21 rfl rfl
   have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q9 0 q5 21 rfl rfl) _ _ q10 _ _ q11 q4
   have q13 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q3 q9 3 _ 21 rfl rfl) _ _ (Tropic.spot_intro q3 q9 0 q5 21 rfl rfl) _ _ (Tropic.spot_intro q3 q9 4 q6 21 rfl rfl) (Tropic.Op.subRow q3 q6 q5)
   have q14 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q12) _ q13
   have q15 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q9 _ (@Tropic.Lin.radd q3 q9 q8 _ (@Tropic.spot_intro q3 q9 5 q8 21 rfl rfl) q7 _ (@Tropic.spot_intro q3 q9 6 q7 21 rfl rfl) q6 _ (Tropic.spot_intro q3 q9 4 q6 21 rfl rfl)
     (@Tropic.Op.subRow q3 q6 q7))) _ (@Tropic.Lin.rzPlus q3 q9 _ (@Tropic.Lin.radd q3 q9 _ _ q10 _ _ (@Tropic.spot_intro q3 q9 7 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q3 q9 8 _ 21 rfl rfl) rfl) _ (@Tropic.Lin.radd q3 q9 _ _
     (@Tropic.spot_intro q3 q9 9 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q3 q9 8 _ 21 rfl rfl) _ _ q11 (@Tropic.Op.subRow q3 _ _)))
   have q16 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q14 _ q15)
   have q17 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q7)
   have q18 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q3 q9 6 q7 21 rfl rfl) q17
   have q19 := Tropic.Lin.plus _ _ _ _ _ q16 (Tropic.Pack.spot (Nat.pow 21 6)) q18
   have q22 := Tropic.Lin.ofZero _ _ false q6 _ (@Tropic.Lin.rzNeg q3 q9 _ (@Tropic.Lin.radd q3 q9 q8 _ (@Tropic.spot_intro q3 q9 5 q8 21 rfl rfl) q7 _ (Tropic.spot_intro q3 q9 6 q7 21 rfl rfl) q6 _ (Tropic.spot_intro q3 q9 4 q6 21 rfl rfl)
     (@Tropic.Op.subRow q3 q6 q7)))
   have q23 := Tropic.Lin.ofGood _ _ false q6 false _ _ (Tropic.spot_intro q3 q9 6 q7 21 rfl rfl) rfl
   have q28 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v g) (Tropic.Step.one q3) (Scale.R.val (Obj.Sub.leak U V))) (@Iff.refl _) (tiny e)
   have q36 := Tropic.spot_intro q3 q9 7 (Scale.R.val (Obj.Sub.leak U V)) 21 rfl rfl
   have q38 := Tropic.spot_intro q3 q9 10 (Tropic.Step.one q3) 21 rfl rfl
   have q45 := Tropic.spot_intro q3 q9 9 (Tropic.Op.sub q3 (Scale.R.val (Obj.Sub.dim U)) (Scale.R.val (Obj.Sub.dim V) + Scale.R.val (Obj.Sub.leak U V))) 21 rfl rfl
   have q46 := Tropic.Op.leSub q3 (Scale.R.val (Obj.Sub.dim U)) (Scale.R.val (Obj.Sub.dim V) + Scale.R.val (Obj.Sub.leak U V))
   have q47 := @Iff.mp (Scale.R.val (Obj.Sub.dim U) ≤ Scale.R.val (Obj.Sub.dim V + Obj.Sub.leak U V)) (Tropic.Good q3 true true (Tropic.Op.sub q3 (Scale.R.val (Obj.Sub.dim U)) (Scale.R.val (Obj.Sub.dim V) + Scale.R.val
     (Obj.Sub.leak U V)))) q46 (@Iff.mp _ _ (@RTrop.le G _ _) (@Obj.Sub.dim_le_add_leak G kx C X U V))
   have q55 := fun (q1 : ¬AlmostLE (Scale.v g) (Scale.R.val (Obj.Sub.dim U)) (Scale.R.val (Obj.Sub.dim V))) => have q27 := (fun (q26 : ¬Tropic.Cmp q3 (Scale.v g) (Tropic.Step.one q3) q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q26) :);
     have q29 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q27) (Tropic.Step.cmp_z _ _ _ _ q28) :); have q31 := (fun (q21 : ¬Tropic.Cmp q3 (Tropic.Step.two q3) q6 q8) => have q24 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q3 q9 5 q8 21 rfl rfl) q21 :); have q25 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 6)) q23 (Tropic.Pack.spot (Nat.pow 21 5)) q24 :); (Tropic.Lin.finish q3 q9 false q6 false (Tropic.Pack.spot
     (Nat.pow 21 4)) (Tropic.spot_intro q3 q9 4 q6 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.spot (Nat.pow 21 5)))) (Tropic.Lin.plus _ _ _ _ _ q22 _ q25) 0 (@Tropic.checked q3 q9 _ 21 rfl rfl) q29 :) :); have q33 := (fun
     (q20 : ¬Tropic.Good q3 false false (Tropic.Op.sub q3 q6 q5)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) q29 (Tropic.Op.maxComp q3 q5 q7 q20) :); have q34 := (Tropic.Step.of_zero _ _ true
     (Classical.byContradiction q33) :); have q35 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (@Tropic.spot_intro q3 q9 3 _ 21 rfl rfl) q34 :); have q39 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) q29 :);
     have q41 := (Tropic.Mag.weak _ _ _ _ _ _ q38 _ _ (Tropic.spot_intro q3 q9 4 q6 21 rfl rfl) (Classical.byContradiction q27) (Tropic.Step.cmp_z _ _ _ _ q28) (Tropic.Mag.rootMark q3 (Scale.v g)) :); have q44 := (fun
     (q37 : Tropic.Promo q3 true q8 (Scale.R.val (Obj.Sub.leak U V))) => have q40 := (Tropic.Step.cmp_link _ (Tropic.Step.two q3) _ _ (Tropic.Step.promo_cmp _ _ _ _ q37) q39 :); have q42 := (Tropic.Mag.plus _ _ _ _ q41 _
     (@Tropic.Mag.plus q3 q9 _ _ (@Tropic.Mag.weak q3 q9 _ _ q6 _ (Tropic.spot_intro q3 q9 4 q6 21 rfl rfl) q8 _ (Tropic.spot_intro q3 q9 5 q8 21 rfl rfl) (Classical.byContradiction q31) q29 (@Tropic.Mag.twoMark q3 _)) _
     (@Tropic.Mag.weak q3 q9 _ _ q8 _ (Tropic.spot_intro q3 q9 5 q8 21 rfl rfl) _ _ q36 (Tropic.Step.promo_cmp _ _ _ _ q37) q39 (@Tropic.Mag.twoMark q3 _))) :); have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ q36 _ _ q38 q28 q40 _ q42
     (@Tropic.checked q3 q9 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q43 :) :); have q48 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q36 q44) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q45 q47) :); have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))) q35 _ q48 :); have q53 := (fun
     (q50 : Tropic.Good q3 true true q8) => have q51 := (Tropic.Step.sign_zero _ q8 (Tropic.Op.maxY q3 q5 q7) q50 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) q29 q51 :) :);
     (Tropic.Lin.finish q3 q9 true q8 true (Tropic.Pack.spot (Nat.pow 21 5)) (@Tropic.spot_intro _ _ 5 _ 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot
        (Nat.pow 21 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8)))) (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))))) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 21 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9)))))) (Tropic.Lin.plus _ _ _ _ _ q19 _ q49) 0 (@Tropic.checked q3 q9 _ 21 rfl rfl) q53 :)
   exact Classical.byContradiction q55)

theorem EqAt.approx_dim (e : U ≡ₐ[g] V) : U.dim.val =ₐ[g.v] V.dim.val := by
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
   have q4 := Tropic.Op.subRow q3 (Scale.R.val (Obj.Sub.dim U)) (Scale.R.val (Obj.Sub.dim V))
   let q5 := Scale.R.val (Obj.Sub.dim U) - Scale.R.val (Obj.Sub.dim V)
   let q6 := max q5 0
   let q7 := Tropic.Op.sub q3 q6 q5
   let q8 := Tropic.Step.zero q3
   let q9 : (Tropic.Basis q3) := { base := 21, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q5) fun h => Scale.R.val (Obj.Sub.dim V)) (Tropic.fork q3 2 (fun h => Scale.R.val (Obj.Sub.dim U)) (Tropic.fork q3 3
                                     (fun h => q7) fun h => q6))) (Tropic.fork q3 7 (Tropic.fork q3 5 (fun h => Tropic.Op.sub q3 q6 q8) (Tropic.fork q3 6 (fun h => q8) fun h => Scale.R.val (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U)))
     (Tropic.fork q3 8 (fun h => Tropic.Op.sub q3 (max (Scale.R.val (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U)) 0) (Scale.R.val (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U))) (Tropic.fork q3 9 (fun h => max (Scale.R.val
     (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U)) 0) fun h => Tropic.Step.one q3))) }
   have q10 := Tropic.spot_intro q3 q9 1 (Scale.R.val (Obj.Sub.dim V)) 21 rfl rfl
   have q11 := Tropic.spot_intro q3 q9 2 (Scale.R.val (Obj.Sub.dim U)) 21 rfl rfl
   have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q9 0 q5 21 rfl rfl) _ _ q10 _ _ q11 q4
   have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q9 3 q7 21 rfl rfl) _ _ (Tropic.spot_intro q3 q9 0 q5 21 rfl rfl) _ _ (Tropic.spot_intro q3 q9 4 q6 21 rfl rfl) (Tropic.Op.subRow q3 q6 q5)
   have q14 := Tropic.Lin.rzPlus _ _ _ q12 _ (Tropic.Lin.rzNeg _ _ _ q13)
   have q15 := Tropic.spot_intro q3 q9 7 (Scale.R.val (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U)) 21 rfl rfl
   have q16 := Tropic.Op.subRow q3 (Scale.R.val (Obj.Sub.dim V)) (Scale.R.val (Obj.Sub.dim U))
   have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q15 _ _ q11 _ _ q10 q16) _ (@Tropic.Lin.rzNeg q3 q9 _ (@Tropic.Lin.radd q3 q9 _ _ (@Tropic.spot_intro q3 q9 8 _ 21 rfl rfl) _ _ q15 _ _
     (@Tropic.spot_intro q3 q9 9 _ 21 rfl rfl) (@Tropic.Op.subRow q3 _ _)))
   have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q3 q9 _ _ (@Tropic.spot_intro q3 q9 5 _ 21 rfl rfl) q8 _ (@Tropic.spot_intro q3 q9 6 q8 21 rfl rfl) q6 _ (Tropic.spot_intro q3 q9 4 q6 21 rfl rfl) (@Tropic.Op.subRow q3 q6 q8)) _ q17
   have q19 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q14 _ q18)
   have q20 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q8)
   have q21 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q3 q9 6 q8 21 rfl rfl) q20
   have q22 := Tropic.Lin.plus _ _ _ _ _ q19 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))) q21
   let q24 := Tropic.Step.two q3
   have q26 := Tropic.spot_intro q3 q9 10 (Tropic.Step.one q3) 21 rfl rfl
   have q29 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v g) (Tropic.Step.one q3) (max (Scale.R.val (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U)) 0)) (@Iff.refl _) (LeAt.approx_dim (And.right e))
   have q48 := Tropic.Op.maxX q3 (Scale.R.val (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U)) q8
   have q49 := Tropic.Lin.ofGood _ _ true q7 false _ _ (@Tropic.spot_intro q3 q9 8 _ 21 rfl rfl) q48
   have q57 := fun (q1 : ¬AlmostEq (Scale.v g) (Scale.R.val (Obj.Sub.dim U)) (Scale.R.val (Obj.Sub.dim V))) => have q28 := (fun (q27 : ¬Tropic.Cmp q3 (Scale.v g) (Tropic.Step.one q3) q5) => q1 (@Iff.mpr _ _ (@Iff.refl _) q27) :);
     have q30 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28) (Tropic.Step.cmp_z _ _ _ _ q29) :); have q32 := (fun (q25 : Tropic.Cmp q3 q24 q5 q6) => have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q3 q9 4 q6 21 rfl rfl) _ _ q26 (@Iff.mp _ _ (@Iff.refl _) (@LeAt.approx_dim g G kx C X U V (@And.left _ _ e))) (Tropic.Step.cmp_link _ _ _ _ q25 q30) _ (@Tropic.Mag.plus q3 q9 _ _
     (@Tropic.Mag.weak q3 q9 _ _ _ _ q26 q5 _ (Tropic.spot_intro q3 q9 0 q5 21 rfl rfl) (Classical.byContradiction q28) (Tropic.Step.cmp_z _ _ _ _ q29) (@Tropic.Mag.rootMark q3 _)) _ (@Tropic.Mag.weak q3 q9 _ q24 q5 _
     (Tropic.spot_intro q3 q9 0 q5 21 rfl rfl) q6 _ (Tropic.spot_intro q3 q9 4 q6 21 rfl rfl) q25 q30 (@Tropic.Mag.twoMark q3 _))) (@Tropic.checked q3 q9 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q31 :) :);
     have q33 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q3 q9 4 q6 21 rfl rfl) q32 :); have q38 := (fun (q23 : ¬Tropic.Cmp q3 q24 q5 q7) => have q34 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q3 q9 3 q7 21 rfl rfl) q23 :); have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))) q33 (Tropic.Pack.spot (Nat.pow 21 3)) q34 :); have q36 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero q3 q9 _ q5 _ (Tropic.Lin.rzNeg _ _ _ q13)) _ q35 :); (Tropic.Lin.finish q3 q9 false q5 true (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.spot_intro q3 q9 0 q5 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))
     (Tropic.Pack.spot (Nat.pow 21 3)))) q36 0 (@Tropic.checked q3 q9 _ 21 rfl rfl) q30 :) :); have q39 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) q30 :); have q40 := (Tropic.Step.of_zero _
     (Tropic.Op.sub q3 q6 q8) true (Tropic.Op.maxComp q3 q5 q8 q39) :); have q41 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ (@Tropic.spot_intro q3 q9 5 _ 21 rfl rfl) q40 :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _ q26 _ _
     (Tropic.spot_intro q3 q9 0 q5 21 rfl rfl) (Classical.byContradiction q28) (Tropic.Step.cmp_z _ _ _ _ q29) (Tropic.Mag.rootMark q3 (Scale.v g)) :); have q46 := (fun (q42 : Tropic.Promo q3 true q7 (max (Scale.R.val
     (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U)) 0)) => have q44 := (Tropic.Mag.plus _ _ _ _ q43 _ (@Tropic.Mag.plus q3 q9 _ _ (@Tropic.Mag.weak q3 q9 _ q24 q5 _ (Tropic.spot_intro q3 q9 0 q5 21 rfl rfl) q7 _
     (Tropic.spot_intro q3 q9 3 q7 21 rfl rfl) (Classical.byContradiction q38) q30 (@Tropic.Mag.twoMark q3 _)) _ (@Tropic.Mag.weak q3 q9 _ q24 q7 _ (Tropic.spot_intro q3 q9 3 q7 21 rfl rfl) _ _ (@Tropic.spot_intro q3 q9 9 _ 21 rfl rfl)
     (@Tropic.Step.promo_cmp q3 q7 _ _ q42) q39 (@Tropic.Mag.twoMark q3 _))) :); have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q3 q9 9 _ 21 rfl rfl) _ _ q26 q29 (@Tropic.Step.cmp_link q3 q24 q7 _
     (@Tropic.Step.promo_cmp q3 q7 _ _ q42) q39) _ q44 (@Tropic.checked q3 q9 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q45 :) :); have q47 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q3 q9 9 _ 21 rfl rfl) q46 :);
     have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))) q47 (Tropic.Pack.spot (Nat.pow 21 8)) q49 :); have q51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 5))) q41 _ q50 :); have q55 := (fun (q52 : Tropic.Good q3 true true q7) => have q53 := (Tropic.Step.sign_zero _ q7 (Tropic.Op.maxX q3 q5 q8) q52 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q38) q30 q53 :) :); (Tropic.Lin.finish q3 q9 true q7 true (Tropic.Pack.spot (Nat.pow 21 3)) (@Tropic.spot_intro _ _ 3 _ 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.swap
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))))) (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))) (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.swap
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9)))))))) (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 21 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9)))
                                                       (Tropic.Pack.spot (Nat.pow 21 8))))) (Tropic.Lin.plus _ _ _ _ _ q22 _ q51) 0 (@Tropic.checked q3 q9 _ 21 rfl rfl) q55 :)
   exact Classical.byContradiction q57)

theorem LeAt.eq_of_approx_dim (e : U ⊆ₐ[g] V)
    (d : V.dim.val ≤ₐ[g.v] U.dim.val) : U ≡ₐ[g] V := by
  refine ⟨e, Obj.Sub.leAt_eye.mpr ?_⟩
  have := e.tiny
  have := V.leak_nonneg U
  unfold Obj.Sub.leak at *
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Scale.R.val (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim (V ⊓ U))
   have q6 := Tropic.Op.subRow q4 (Scale.R.val (Obj.Sub.dim V)) (Scale.R.val (Obj.Sub.dim (V ⊓ U)))
   have q7 := Tropic.spot_intro q4 ({ base := 21, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val (Obj.Sub.dim U) - Scale.R.val (Obj.Sub.dim (U ⊓ V))) fun h => Tropic.Step.one q4) (Tropic.fork q4 2
                                        (fun h => q5) (Tropic.fork q4 3 (fun h => Scale.R.val (Obj.Sub.dim (V ⊓ U))) fun h => Scale.R.val (Obj.Sub.dim V)))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Op.sub q4 (Scale.R.val
     (Obj.Sub.dim (V ⊓ U))) (Scale.R.val (Obj.Sub.dim (U ⊓ V)))) (Tropic.fork q4 6 (fun h => Scale.R.val (Obj.Sub.dim (U ⊓ V))) fun h => Scale.R.val (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U))) (Tropic.fork q4 8 (fun h => Scale.R.val
     (Obj.Sub.dim U)) (Tropic.fork q4 9 (fun h => Tropic.Op.sub q4 (max (Scale.R.val (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U)) 0) (Scale.R.val (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U))) fun h => max (Scale.R.val
     (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U)) 0))) }) 2 q5 21 rfl rfl
   have q8 := Tropic.spot_intro q4 ({ base := 21, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val (Obj.Sub.dim U) - Scale.R.val (Obj.Sub.dim (U ⊓ V))) fun h => Tropic.Step.one q4) (Tropic.fork q4 2
                                        (fun h => q5) (Tropic.fork q4 3 (fun h => Scale.R.val (Obj.Sub.dim (V ⊓ U))) fun h => Scale.R.val (Obj.Sub.dim V)))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Op.sub q4 (Scale.R.val
     (Obj.Sub.dim (V ⊓ U))) (Scale.R.val (Obj.Sub.dim (U ⊓ V)))) (Tropic.fork q4 6 (fun h => Scale.R.val (Obj.Sub.dim (U ⊓ V))) fun h => Scale.R.val (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U))) (Tropic.fork q4 8 (fun h => Scale.R.val
     (Obj.Sub.dim U)) (Tropic.fork q4 9 (fun h => Tropic.Op.sub q4 (max (Scale.R.val (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U)) 0) (Scale.R.val (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U))) fun h => max (Scale.R.val
     (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U)) 0))) }) 3 (Scale.R.val (Obj.Sub.dim (V ⊓ U))) 21 rfl rfl
   have q9 := Tropic.spot_intro q4 ({ base := 21, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val (Obj.Sub.dim U) - Scale.R.val (Obj.Sub.dim (U ⊓ V))) fun h => Tropic.Step.one q4) (Tropic.fork q4 2
                                        (fun h => q5) (Tropic.fork q4 3 (fun h => Scale.R.val (Obj.Sub.dim (V ⊓ U))) fun h => Scale.R.val (Obj.Sub.dim V)))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Op.sub q4 (Scale.R.val
     (Obj.Sub.dim (V ⊓ U))) (Scale.R.val (Obj.Sub.dim (U ⊓ V)))) (Tropic.fork q4 6 (fun h => Scale.R.val (Obj.Sub.dim (U ⊓ V))) fun h => Scale.R.val (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U))) (Tropic.fork q4 8 (fun h => Scale.R.val
     (Obj.Sub.dim U)) (Tropic.fork q4 9 (fun h => Tropic.Op.sub q4 (max (Scale.R.val (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U)) 0) (Scale.R.val (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U))) fun h => max (Scale.R.val
     (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U)) 0))) }) 4 (Scale.R.val (Obj.Sub.dim V)) 21 rfl rfl
   have q10 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q7 _ _ q8 _ _ q9 q6)
   have q11 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 5 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 6 _ 21 rfl rfl) _ _ q8 (@Tropic.Op.subRow q4 _ _))
   have q12 := Tropic.spot_intro q4 ({ base := 21, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val (Obj.Sub.dim U) - Scale.R.val (Obj.Sub.dim (U ⊓ V))) fun h => Tropic.Step.one q4) (Tropic.fork q4 2
                                         (fun h => q5) (Tropic.fork q4 3 (fun h => Scale.R.val (Obj.Sub.dim (V ⊓ U))) fun h => Scale.R.val (Obj.Sub.dim V)))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Op.sub q4 (Scale.R.val
     (Obj.Sub.dim (V ⊓ U))) (Scale.R.val (Obj.Sub.dim (U ⊓ V)))) (Tropic.fork q4 6 (fun h => Scale.R.val (Obj.Sub.dim (U ⊓ V))) fun h => Scale.R.val (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U))) (Tropic.fork q4 8 (fun h => Scale.R.val
     (Obj.Sub.dim U)) (Tropic.fork q4 9 (fun h => Tropic.Op.sub q4 (max (Scale.R.val (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U)) 0) (Scale.R.val (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U))) fun h => max (Scale.R.val
     (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U)) 0))) }) 9 (Tropic.Op.sub q4 (max (Scale.R.val (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U)) 0) (Scale.R.val (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U))) 21 rfl rfl
   have q13 := Tropic.spot_intro q4 ({ base := 21, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val (Obj.Sub.dim U) - Scale.R.val (Obj.Sub.dim (U ⊓ V))) fun h => Tropic.Step.one q4) (Tropic.fork q4 2
                                         (fun h => q5) (Tropic.fork q4 3 (fun h => Scale.R.val (Obj.Sub.dim (V ⊓ U))) fun h => Scale.R.val (Obj.Sub.dim V)))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Op.sub q4 (Scale.R.val
     (Obj.Sub.dim (V ⊓ U))) (Scale.R.val (Obj.Sub.dim (U ⊓ V)))) (Tropic.fork q4 6 (fun h => Scale.R.val (Obj.Sub.dim (U ⊓ V))) fun h => Scale.R.val (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U))) (Tropic.fork q4 8 (fun h => Scale.R.val
     (Obj.Sub.dim U)) (Tropic.fork q4 9 (fun h => Tropic.Op.sub q4 (max (Scale.R.val (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U)) 0) (Scale.R.val (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U))) fun h => max (Scale.R.val
     (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U)) 0))) }) 7 (Scale.R.val (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U)) 21 rfl rfl
   have q14 := Tropic.spot_intro q4 ({ base := 21, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val (Obj.Sub.dim U) - Scale.R.val (Obj.Sub.dim (U ⊓ V))) fun h => Tropic.Step.one q4) (Tropic.fork q4 2
                                         (fun h => q5) (Tropic.fork q4 3 (fun h => Scale.R.val (Obj.Sub.dim (V ⊓ U))) fun h => Scale.R.val (Obj.Sub.dim V)))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Op.sub q4 (Scale.R.val
     (Obj.Sub.dim (V ⊓ U))) (Scale.R.val (Obj.Sub.dim (U ⊓ V)))) (Tropic.fork q4 6 (fun h => Scale.R.val (Obj.Sub.dim (U ⊓ V))) fun h => Scale.R.val (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U))) (Tropic.fork q4 8 (fun h => Scale.R.val
     (Obj.Sub.dim U)) (Tropic.fork q4 9 (fun h => Tropic.Op.sub q4 (max (Scale.R.val (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U)) 0) (Scale.R.val (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U))) fun h => max (Scale.R.val
     (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U)) 0))) }) 10 (max (Scale.R.val (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U)) 0) 21 rfl rfl
   have q15 := Tropic.Op.subRow q4 (max (Scale.R.val (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U)) 0) (Scale.R.val (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U))
   have q16 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q12 _ _ q13 _ _ q14 q15)
   have q17 := Tropic.Op.subRow q4 (Scale.R.val (Obj.Sub.dim U)) (Scale.R.val (Obj.Sub.dim (U ⊓ V)))
   have q18 := Tropic.spot_intro q4 ({ base := 21, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val (Obj.Sub.dim U) - Scale.R.val (Obj.Sub.dim (U ⊓ V))) fun h => Tropic.Step.one q4) (Tropic.fork q4 2
                                         (fun h => q5) (Tropic.fork q4 3 (fun h => Scale.R.val (Obj.Sub.dim (V ⊓ U))) fun h => Scale.R.val (Obj.Sub.dim V)))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Op.sub q4 (Scale.R.val
     (Obj.Sub.dim (V ⊓ U))) (Scale.R.val (Obj.Sub.dim (U ⊓ V)))) (Tropic.fork q4 6 (fun h => Scale.R.val (Obj.Sub.dim (U ⊓ V))) fun h => Scale.R.val (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U))) (Tropic.fork q4 8 (fun h => Scale.R.val
     (Obj.Sub.dim U)) (Tropic.fork q4 9 (fun h => Tropic.Op.sub q4 (max (Scale.R.val (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U)) 0) (Scale.R.val (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U))) fun h => max (Scale.R.val
     (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U)) 0))) }) 0 (Scale.R.val (Obj.Sub.dim U) - Scale.R.val (Obj.Sub.dim (U ⊓ V))) 21 rfl rfl
   have q19 := Tropic.spot_intro q4 ({ base := 21, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val (Obj.Sub.dim U) - Scale.R.val (Obj.Sub.dim (U ⊓ V))) fun h => Tropic.Step.one q4) (Tropic.fork q4 2
                                         (fun h => q5) (Tropic.fork q4 3 (fun h => Scale.R.val (Obj.Sub.dim (V ⊓ U))) fun h => Scale.R.val (Obj.Sub.dim V)))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Op.sub q4 (Scale.R.val
     (Obj.Sub.dim (V ⊓ U))) (Scale.R.val (Obj.Sub.dim (U ⊓ V)))) (Tropic.fork q4 6 (fun h => Scale.R.val (Obj.Sub.dim (U ⊓ V))) fun h => Scale.R.val (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U))) (Tropic.fork q4 8 (fun h => Scale.R.val
     (Obj.Sub.dim U)) (Tropic.fork q4 9 (fun h => Tropic.Op.sub q4 (max (Scale.R.val (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U)) 0) (Scale.R.val (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U))) fun h => max (Scale.R.val
     (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U)) 0))) }) 6 (Scale.R.val (Obj.Sub.dim (U ⊓ V))) 21 rfl rfl
   have q20 := Tropic.spot_intro q4 ({ base := 21, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val (Obj.Sub.dim U) - Scale.R.val (Obj.Sub.dim (U ⊓ V))) fun h => Tropic.Step.one q4) (Tropic.fork q4 2
                                         (fun h => q5) (Tropic.fork q4 3 (fun h => Scale.R.val (Obj.Sub.dim (V ⊓ U))) fun h => Scale.R.val (Obj.Sub.dim V)))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Op.sub q4 (Scale.R.val
     (Obj.Sub.dim (V ⊓ U))) (Scale.R.val (Obj.Sub.dim (U ⊓ V)))) (Tropic.fork q4 6 (fun h => Scale.R.val (Obj.Sub.dim (U ⊓ V))) fun h => Scale.R.val (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U))) (Tropic.fork q4 8 (fun h => Scale.R.val
     (Obj.Sub.dim U)) (Tropic.fork q4 9 (fun h => Tropic.Op.sub q4 (max (Scale.R.val (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U)) 0) (Scale.R.val (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U))) fun h => max (Scale.R.val
     (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U)) 0))) }) 8 (Scale.R.val (Obj.Sub.dim U)) 21 rfl rfl
   have q21 := Tropic.Lin.rzPlus _ _ _ q16 _ (Tropic.Lin.radd _ _ _ _ q18 _ _ q19 _ _ q20 q17)
   have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 7 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 8 _ 21 rfl rfl) _ _ q9 (@Tropic.Op.subRow q4 _ _)) _ q21
   have q23 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q10 _ q11) _ q22
   have q24 := Tropic.Op.eqSub q4 (Scale.R.val (Obj.Sub.dim (V ⊓ U))) (Scale.R.val (Obj.Sub.dim (U ⊓ V)))
   have q25 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 (Scale.R.val (Obj.Sub.dim (V ⊓ U))) (Scale.R.val (Obj.Sub.dim (U ⊓ V))))) q24 (@Iff.mp _ _ (@RTrop.eq G _ _) (@congrArg _ _ _ _ _ (@inf_comm _ _ V U)))
   have q26 := Tropic.spot_intro q4 ({ base := 21, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val (Obj.Sub.dim U) - Scale.R.val (Obj.Sub.dim (U ⊓ V))) fun h => Tropic.Step.one q4) (Tropic.fork q4 2
                                         (fun h => q5) (Tropic.fork q4 3 (fun h => Scale.R.val (Obj.Sub.dim (V ⊓ U))) fun h => Scale.R.val (Obj.Sub.dim V)))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Op.sub q4 (Scale.R.val
     (Obj.Sub.dim (V ⊓ U))) (Scale.R.val (Obj.Sub.dim (U ⊓ V)))) (Tropic.fork q4 6 (fun h => Scale.R.val (Obj.Sub.dim (U ⊓ V))) fun h => Scale.R.val (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U))) (Tropic.fork q4 8 (fun h => Scale.R.val
     (Obj.Sub.dim U)) (Tropic.fork q4 9 (fun h => Tropic.Op.sub q4 (max (Scale.R.val (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U)) 0) (Scale.R.val (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U))) fun h => max (Scale.R.val
     (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U)) 0))) }) 5 (Tropic.Op.sub q4 (Scale.R.val (Obj.Sub.dim (V ⊓ U))) (Scale.R.val (Obj.Sub.dim (U ⊓ V)))) 21 rfl rfl
   have q27 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ q26 (Tropic.Step.of_zero _ _ false q25)
   have q28 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q23) (Tropic.Pack.spot (Nat.pow 21 5)) q27
   have q32 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v g) (Tropic.Step.one q4) (Scale.R.val (Obj.Sub.dim U) - Scale.R.val (Obj.Sub.dim (U ⊓ V)))) (@Iff.refl _) qi1
   let q34 := Tropic.Step.two q4
   have q38 := Tropic.Op.maxX q4 (Scale.R.val (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U)) (Tropic.Step.zero q4)
   have q42 := @RTrop.le G 0 (Obj.Sub.dim V - Obj.Sub.dim (V ⊓ U))
   have q43 := @Iff.mp _ (Tropic.Good q4 true false q5) q42 this
   have q49 := Tropic.spot_intro q4 ({ base := 21, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val (Obj.Sub.dim U) - Scale.R.val (Obj.Sub.dim (U ⊓ V))) fun h => Tropic.Step.one q4) (Tropic.fork q4 2
                                         (fun h => q5) (Tropic.fork q4 3 (fun h => Scale.R.val (Obj.Sub.dim (V ⊓ U))) fun h => Scale.R.val (Obj.Sub.dim V)))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Op.sub q4 (Scale.R.val
     (Obj.Sub.dim (V ⊓ U))) (Scale.R.val (Obj.Sub.dim (U ⊓ V)))) (Tropic.fork q4 6 (fun h => Scale.R.val (Obj.Sub.dim (U ⊓ V))) fun h => Scale.R.val (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U))) (Tropic.fork q4 8 (fun h => Scale.R.val
     (Obj.Sub.dim U)) (Tropic.fork q4 9 (fun h => Tropic.Op.sub q4 (max (Scale.R.val (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U)) 0) (Scale.R.val (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U))) fun h => max (Scale.R.val
     (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U)) 0))) }) 1 (Tropic.Step.one q4) 21 rfl rfl
   have q51 := Tropic.checked q4 ({ base := 21, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val (Obj.Sub.dim U) - Scale.R.val (Obj.Sub.dim (U ⊓ V))) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h =>
                                      q5) (Tropic.fork q4 3 (fun h => Scale.R.val (Obj.Sub.dim (V ⊓ U))) fun h => Scale.R.val (Obj.Sub.dim V)))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Op.sub q4 (Scale.R.val (Obj.Sub.dim
     (V ⊓ U))) (Scale.R.val (Obj.Sub.dim (U ⊓ V)))) (Tropic.fork q4 6 (fun h => Scale.R.val (Obj.Sub.dim (U ⊓ V))) fun h => Scale.R.val (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U))) (Tropic.fork q4 8 (fun h => Scale.R.val (Obj.Sub.dim U))
     (Tropic.fork q4 9 (fun h => Tropic.Op.sub q4 (max (Scale.R.val (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U)) 0) (Scale.R.val (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U))) fun h => max (Scale.R.val (Obj.Sub.dim V) - Scale.R.val
     (Obj.Sub.dim U)) 0))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))))) 21 rfl rfl
   have q53 := fun (q1 : ¬Scale.Tiny g (Scale.R.val (Obj.Sub.dim V - Obj.Sub.dim (V ⊓ U)))) => have q31 := (fun (q30 : ¬Tropic.Cmp q4 (Scale.v g) (Tropic.Step.one q4) q5) => q1 (@Iff.mpr _ _ (@Iff.refl _) q30) :);
     have q33 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) (Tropic.Step.cmp_z _ _ _ _ q32) :); have q37 := (fun (q29 : Tropic.Promo q4 true q5 (max (Scale.R.val (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U)) 0)) =>
     have q35 := (Tropic.Step.cmp_link _ q34 _ _ (@Tropic.Step.promo_cmp q4 q5 _ _ q29) q33 :); have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ (@Tropic.spot_intro q4 _ 1 _ 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) d) q35 _
     (@Tropic.Mag.plus q4 _ _ _ (@Tropic.Mag.weak q4 _ _ _ _ _ (@Tropic.spot_intro q4 _ 1 _ 21 rfl rfl) q5 _ q7 (Classical.byContradiction q31) (Tropic.Step.cmp_z _ _ _ _ q32) (@Tropic.Mag.rootMark q4 _)) _
     (@Tropic.Mag.weak q4 _ _ q34 q5 _ q7 _ _ q14 (@Tropic.Step.promo_cmp q4 q5 _ _ q29) q33 (@Tropic.Mag.twoMark q4 _))) (@Tropic.checked q4 _ _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q36 :) :); have q45 := (fun
     (q41 : Tropic.Good q4 true true q5) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) (Tropic.Step.cmp_z _ _ _ _ q32) (Tropic.Step.sign_zero _ _ q43 q41) :); have q47 := (fun (q2 : ¬Tropic.Promo q4 true q5 (Scale.R.val
     (Obj.Sub.dim U) - Scale.R.val (Obj.Sub.dim (U ⊓ V)))) => have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Lin.ofGood _ _ true q5 false _ _ q12 q38) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))
     (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q18 q2) :); have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q14 q37) _ q39 :); (Tropic.Lin.finish q4
     ({ base := 21, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val (Obj.Sub.dim U) - Scale.R.val (Obj.Sub.dim (U ⊓ V))) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q5) (Tropic.fork q4 3
          (fun h => Scale.R.val (Obj.Sub.dim (V ⊓ U))) fun h => Scale.R.val (Obj.Sub.dim V)))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Op.sub q4 (Scale.R.val (Obj.Sub.dim (V ⊓ U))) (Scale.R.val (Obj.Sub.dim (U ⊓ V))))
     (Tropic.fork q4 6 (fun h => Scale.R.val (Obj.Sub.dim (U ⊓ V))) fun h => Scale.R.val (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U))) (Tropic.fork q4 8 (fun h => Scale.R.val (Obj.Sub.dim U)) (Tropic.fork q4 9 (fun h => Tropic.Op.sub q4
     (max (Scale.R.val (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U)) 0) (Scale.R.val (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U))) fun h => max (Scale.R.val (Obj.Sub.dim V) - Scale.R.val (Obj.Sub.dim U)) 0))) }) true q5 true
     (Tropic.Pack.spot (Nat.pow 21 2)) (@Tropic.spot_intro q4 _ 2 q5 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2))
     (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))))))) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))))) (Tropic.Lin.plus _ _ _ _ _ q28 _ q40) 0 (@Tropic.checked q4 _ _ 21 rfl rfl) q45 :) :); have q48 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q47) :); have q50 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 _ _ _ _ _ q49 q5 _ q7 (Classical.byContradiction q31) (Tropic.Step.cmp_z _ _ _ _ q32) (@Tropic.Mag.rootMark q4 _)) _
     (@Tropic.Mag.weak q4 _ _ q34 q5 _ q7 _ _ q18 q48 q33 (@Tropic.Mag.twoMark q4 _)) :); have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ q49 q32 (Tropic.Step.cmp_link _ q34 _ _ q48 q33) _ q50 q51 :); (Tropic.Mag.finish _ _ q52 :)
   exact Classical.byContradiction q53)

end HX
end OAI.NumberTheory.RankCircuits
