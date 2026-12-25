-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.NSA.RTrop
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
open Growth
variable {G : Scale} {x y : ℝˢ} {a b : G.R}

/-- `x` represents residue `a` (hence is moderate). -/
def Shine (x : ℝˢ) (a : G.R) := x =ₐ[G.v] a.val

namespace Shine

theorem mod (hx : Shine x a) : G.Mod x := by (set_option backward.isDefEq.respectTransparency false in
                                              have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                              let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                              have q4 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v G) (Tropic.Step.one q3) (x - Scale.R.val a)) (@Iff.refl _) hx
                                              let q6 := Tropic.Step.two q3
                                              have q7 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => x) (Tropic.fork q3 2 (fun h => x - Scale.R.val a) fun h =>
                                                Scale.R.val a) }) 2 (x - Scale.R.val a) 7 rfl rfl
                                              have q8 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => x) (Tropic.fork q3 2 (fun h => x - Scale.R.val a) fun h =>
                                                Scale.R.val a) }) 3 (Scale.R.val a) 7 rfl rfl
                                              have q9 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => x) (Tropic.fork q3 2 (fun h => x - Scale.R.val a) fun h =>
                                                Scale.R.val a) }) 1 x 7 rfl rfl
                                              have q10 := Tropic.Lin.radd _ _ _ _ q7 _ _ q8 _ _ q9 (Tropic.Op.subRow q3 x (Scale.R.val a))
                                              have q11 := Tropic.Lin.ofZero _ _ false x _ (Tropic.Lin.rzNeg _ _ _ q10)
                                              have q21 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => x) (Tropic.fork q3 2 (fun h => x - Scale.R.val a) fun h =>
                                                Scale.R.val a) }) 0 (Tropic.Step.one q3) 7 rfl rfl
                                              have q24 := Tropic.checked q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => x) (Tropic.fork q3 2 (fun h => x - Scale.R.val a) fun h =>
                                                Scale.R.val a) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 7 1)))))) 7 rfl rfl
                                              have q26 := fun (q1 : ¬Scale.Mod G x) => have q15 := (fun (q12 : Tropic.Cmp q3 q6 x (Scale.R.val a)) => have q13 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q3 _ _ _ _ _ q8 _ _
                                                (@Tropic.spot_intro q3 _ 0 _ 7 rfl rfl) (@Scale.R.mod G a) (@Tropic.Step.cmp_link q3 q6 x _ q12 (@Tropic.Step.cmp_z q3 _ x _ q1)) (@Tropic.Mag.rootMark q3 _)) _
                                                (@Tropic.Mag.weak q3 _ _ q6 x _ q9 _ _ q8 q12 (@Tropic.Step.cmp_z q3 _ x _ q1) (@Tropic.Mag.twoMark q3 _)) :); have q14 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                (@Tropic.spot_intro q3 _ 0 _ 7 rfl rfl) _ _ q9 q1 (Tropic.Step.cmp_z _ _ _ _ q4) _ q13 (@Tropic.checked q3 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q14 :) :);
                                                have q17 := (Tropic.Step.cmp_z q3 (Scale.v G) x (Tropic.Step.one q3) q1 :); have q19 := (fun (q5 : ¬Tropic.Cmp q3 q6 x (x - Scale.R.val a)) => have q16 := (Tropic.Lin.plus _ _ _ _
                                                (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q8 q15) (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q7 q5) :);
                                                (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q3 _ 1 x 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q11 _ q16) 0 (@Tropic.checked q3 _ _ 7 rfl rfl) q17 :) :);
                                                have q20 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q19) q17 :); have q22 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ q7 _ _ q21 q4 q20 :);
                                                have q23 := (Tropic.Mag.plus _ _ _ _ q22 _ (@Tropic.Mag.weak q3 _ _ q6 x _ q9 _ _ q7 (Classical.byContradiction q19) q17 (@Tropic.Mag.twoMark q3 _)) :);
                                                have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _ q9 q1 (Tropic.Step.cmp_z _ _ _ _ q4) _ q23 q24 :); (Tropic.Mag.finish _ _ q25 :)
                                              exact Classical.byContradiction q26)

theorem res_eq (hx : Shine x a) : G.res x = a := Scale.res_eq hx

theorem of_mod (hx : G.Mod x) : Shine x (G.res x) := Scale.res_approx hx

theorem val (a : G.R) : Shine a.val a := by (set_option backward.isDefEq.respectTransparency false in
                                             have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                             let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                             have q4 := Tropic.Op.subRow q3 (Scale.R.val a) (Scale.R.val a)
                                             have q5 := Tropic.spot_intro q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => Scale.R.val a - Scale.R.val a) fun h => Scale.R.val a }) 0 (Scale.R.val a - Scale.R.val a) 5 rfl rfl
                                             have q6 := Tropic.spot_intro q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => Scale.R.val a - Scale.R.val a) fun h => Scale.R.val a }) 1 (Scale.R.val a) 5 rfl rfl
                                             have q7 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q6 q4)
                                             have q8 := Tropic.Lin.ofZero _ _ false (Scale.R.val a - Scale.R.val a) _ q7
                                             let q10 := Tropic.Step.one q3
                                             have q14 := fun (q12 : Tropic.Good q3 false false q10) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q12)
                                             have q17 := fun (q1 : ¬Shine (Scale.R.val a) a) => have q11 := (fun (q9 : ¬Tropic.Cmp q3 (Scale.v G) q10 (Scale.R.val a - Scale.R.val a)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q9) :);
                                               have q15 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q11) q14 :);
                                               (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl) _ q8 0 (@Tropic.checked q3 _ _ 5 rfl rfl) q15 :)
                                             exact Classical.byContradiction q17)

theorem zero : Shine 0 (0 : G.R) := by (set_option backward.isDefEq.respectTransparency false in
                                        have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                        let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                        have q4 := Tropic.Op.subRow q3 (Tropic.Step.zero q3) (Tropic.Step.zero q3)
                                        have q5 := Tropic.spot_intro q3 (@Tropic.Basis.mk q3 (nat_lit 5) (@Tropic.fork q3 (nat_lit 0) (fun (h : ℕ) => @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 0
                                          (@Scale.R.val G 0)) (fun h => Tropic.Step.zero q3))) 0 (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 0 (@Scale.R.val G 0)) 5 rfl rfl
                                        have q6 := Tropic.spot_intro q3 (@Tropic.Basis.mk q3 (nat_lit 5) (@Tropic.fork q3 (nat_lit 0) (fun (h : ℕ) => @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 0
                                          (@Scale.R.val G 0)) (fun h => Tropic.Step.zero q3))) 1 (Tropic.Step.zero q3) 5 rfl rfl
                                        have q7 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q6 q4)
                                        have q8 := Tropic.Lin.ofZero _ _ false (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 0 (@Scale.R.val G 0)) _ q7
                                        let q10 := Tropic.Step.one q3
                                        have q14 := fun (q12 : Tropic.Good q3 false false q10) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q12)
                                        have q17 := fun (q1 : @Not (@Shine G 0 0)) => have q11 := (fun (q9 : @Not (@Tropic.Cmp q3 (Scale.v G) q10 (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 0
                                          (@Scale.R.val G 0)))) => q1 (@Iff.mpr _ _ (@Iff.refl _) q9) :); have q15 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q11) q14 :);
                                          (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl) _ q8 0 (@Tropic.checked q3 _ _ 5 rfl rfl) q15 :)
                                        exact Classical.byContradiction q17)
theorem one : Shine 1 (1 : G.R) := by (set_option backward.isDefEq.respectTransparency false in
                                       have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                       let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                       let q4 := Tropic.Step.one q3
                                       have q5 := Tropic.spot_intro q3 (@Tropic.Basis.mk q3 (nat_lit 5) (@Tropic.fork q3 (nat_lit 0) (fun (h : ℕ) => @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 1 (@Scale.R.val G 1))
                                         (fun h => q4))) 0 (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 1 (@Scale.R.val G 1)) 5 rfl rfl
                                       have q6 := Tropic.spot_intro q3 (@Tropic.Basis.mk q3 (nat_lit 5) (@Tropic.fork q3 (nat_lit 0) (fun (h : ℕ) => @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 1 (@Scale.R.val G 1))
                                         (fun h => q4))) 1 q4 5 rfl rfl
                                       have q7 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q6 (Tropic.Op.subRow q3 q4 q4)
                                       have q8 := Tropic.Lin.ofZero _ _ false (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 1 (@Scale.R.val G 1)) _ (Tropic.Lin.rzNeg _ _ _ q7)
                                       have q13 := fun (q11 : Tropic.Good q3 false false q4) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q11)
                                       have q16 := fun (q1 : @Not (@Shine G 1 1)) => have q10 := (fun (q9 : @Not (@Tropic.Cmp q3 (Scale.v G) q4 (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 1
                                         (@Scale.R.val G 1)))) => q1 (@Iff.mpr _ _ (@Iff.refl _) q9) :); have q14 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q10) q13 :);
                                         (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl) _ q8 0 (@Tropic.checked q3 _ _ 5 rfl rfl) q14 :)
                                       exact Classical.byContradiction q16)
theorem two : Shine 2 (2 : G.R) := by (set_option backward.isDefEq.respectTransparency false in
                                       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                       have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                       let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                       have q5 := Tropic.spot_intro q4 (@Tropic.Basis.mk q4 (nat_lit 5) (@Tropic.fork q4 (nat_lit 0) (fun (h : ℕ) => @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 2 (@Scale.R.val G 2))
                                         (fun h => 2))) 0 (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 2 (@Scale.R.val G 2)) 5 rfl rfl
                                       have q6 := Tropic.spot_intro q4 (@Tropic.Basis.mk q4 (nat_lit 5) (@Tropic.fork q4 (nat_lit 0) (fun (h : ℕ) => @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 2 (@Scale.R.val G 2))
                                         (fun h => 2))) 1 2 5 rfl rfl
                                       have q7 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q6 (Tropic.Op.subRow q4 2 2)
                                       have q8 := Tropic.Lin.ofZero _ _ false (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 2 (@Scale.R.val G 2)) _ (Tropic.Lin.rzNeg _ _ _ q7)
                                       let q10 := Tropic.Step.one q4
                                       have q14 := fun (q12 : Tropic.Good q4 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q4 2) (Tropic.Step.of_zero _ _ true q12)
                                       have q15 := Tropic.Step.cmp_link q4 (Scale.v G) 2 q10 (@Scale.R.mod G 2) q14
                                       have q18 := fun (q1 : @Not (@Shine G 2 2)) => have q11 := (fun (q9 : @Not (@Tropic.Cmp q4 (Scale.v G) q10 (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 2
                                         (@Scale.R.val G 2)))) => q1 (@Iff.mpr _ _ (@Iff.refl _) q9) :); have q16 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q11) q15 :);
                                         (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl) _ q8 0 (@Tropic.checked q4 _ _ 5 rfl rfl) q16 :)
                                       exact Classical.byContradiction q18)

theorem neg (hx : Shine x a) : Shine (-x) (-a) := by (set_option backward.isDefEq.respectTransparency false in
                                                      have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                      let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                      let q5 := -x - Scale.R.val (-a)
                                                      have q6 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => x - Scale.R.val a) fun h => Tropic.Step.one q4) (Tropic.fork q4 2
                                                                                           (fun h => q5) fun h => -x)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => x) fun h => Tropic.Step.zero q4) (Tropic.fork q4 6 (fun h =>
                                                        -Scale.R.val a) fun h => Scale.R.val a)) }) 3 (-x) 15 rfl rfl
                                                      have q7 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => x - Scale.R.val a) fun h => Tropic.Step.one q4) (Tropic.fork q4 2
                                                                                           (fun h => q5) fun h => -x)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => x) fun h => Tropic.Step.zero q4) (Tropic.fork q4 6 (fun h =>
                                                        -Scale.R.val a) fun h => Scale.R.val a)) }) 4 x 15 rfl rfl
                                                      have q8 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => x - Scale.R.val a) fun h => Tropic.Step.one q4) (Tropic.fork q4 2
                                                                                           (fun h => q5) fun h => -x)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => x) fun h => Tropic.Step.zero q4) (Tropic.fork q4 6 (fun h =>
                                                        -Scale.R.val a) fun h => Scale.R.val a)) }) 5 (Tropic.Step.zero q4) 15 rfl rfl
                                                      have q9 := Tropic.Lin.radd _ _ _ _ q6 _ _ q7 _ _ q8 (Tropic.Op.negRow q4 x)
                                                      have q10 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q4 _ 6 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 7 _ 15 rfl rfl) _ _ q8 (Tropic.Op.negRow q4 (Scale.R.val a))
                                                      have q11 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q9) _ q10
                                                      have q12 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ q5 _ (@Tropic.spot_intro q4 _ 2 q5 15 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 6 _ 15 rfl rfl) _ _ q6
                                                        (@Tropic.Op.subRow q4 _ _))) _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 0 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 7 _ 15 rfl rfl) x _ q7
                                                        (@Tropic.Op.subRow q4 x _)))
                                                      have q13 := Tropic.Lin.ofZero _ _ false q5 _ (Tropic.Lin.rzPlus _ _ _ q11 _ q12)
                                                      have q14 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => x - Scale.R.val a) fun h => Tropic.Step.one q4) (Tropic.fork q4 2
                                                                                            (fun h => q5) fun h => -x)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => x) fun h => Tropic.Step.zero q4) (Tropic.fork q4 6 (fun h =>
                                                        -Scale.R.val a) fun h => Scale.R.val a)) }) 0 (x - Scale.R.val a) 15 rfl rfl
                                                      have q18 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) (Tropic.Step.one q4) (x - Scale.R.val a)) (@Iff.refl _) hx
                                                      have q23 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => x - Scale.R.val a) fun h => Tropic.Step.one q4) (Tropic.fork q4 2
                                                                                            (fun h => q5) fun h => -x)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => x) fun h => Tropic.Step.zero q4) (Tropic.fork q4 6 (fun h =>
                                                        -Scale.R.val a) fun h => Scale.R.val a)) }) 1 (Tropic.Step.one q4) 15 rfl rfl
                                                      have q25 := Tropic.checked q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => x - Scale.R.val a) fun h => Tropic.Step.one q4) (Tropic.fork q4 2
                                                                                         (fun h => q5) fun h => -x)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => x) fun h => Tropic.Step.zero q4) (Tropic.fork q4 6 (fun h => -Scale.R.val a)
                                                        fun h => Scale.R.val a)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap
                                                        (Tropic.Pack.spot (Nat.pow 15 2)))))) 15 rfl rfl
                                                      have q27 := fun (q1 : ¬Shine (-x) (-a)) => have q17 := (fun (q16 : ¬Tropic.Cmp q4 (Scale.v G) (Tropic.Step.one q4) q5) => q1 (@Iff.mpr _ _ (@Iff.refl _) q16) :);
                                                        have q19 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q17) (Tropic.Step.cmp_z _ _ _ _ q18) :); have q21 := (fun (q2 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) q5
                                                        (x - Scale.R.val a)) => have q15 := (Tropic.Lin.plus _ _ _ _ _ q13 (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q14 q2) :); (Tropic.Lin.finish q4
                                                        ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => x - Scale.R.val a) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q5) fun h => -x))
                                                             (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => x) fun h => Tropic.Step.zero q4) (Tropic.fork q4 6 (fun h => -Scale.R.val a) fun h => Scale.R.val a)) }) false q5 true
                                                        (Tropic.Pack.spot (Nat.pow 15 2)) (@Tropic.spot_intro q4 _ 2 q5 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                        (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                        (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                        (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                        (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))))) (Tropic.Pack.spot (Nat.pow 15 0))) q15 0
                                                        (@Tropic.checked q4 _ _ 15 rfl rfl) q19 :) :); have q22 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q21) q19 :); have q24 := (Tropic.Mag.plus _ _ _ _
                                                        (@Tropic.Mag.weak q4 _ _ _ _ _ q23 q5 _ (@Tropic.spot_intro q4 _ 2 q5 15 rfl rfl) (Classical.byContradiction q17) (Tropic.Step.cmp_z _ _ _ _ q18) (@Tropic.Mag.rootMark q4 _)) _
                                                        (@Tropic.Mag.weak q4 _ _ _ q5 _ (@Tropic.spot_intro q4 _ 2 q5 15 rfl rfl) _ _ q14 (Classical.byContradiction q21) q19 (@Tropic.Mag.twoMark q4 _)) :);
                                                        have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ q23 q18 q22 _ q24 q25 :); (Tropic.Mag.finish _ _ q26 :)
                                                      exact Classical.byContradiction q27)

theorem add (hx : Shine x a) (hy : Shine y b) : Shine (x+y) (a+b) := by (set_option backward.isDefEq.respectTransparency false in
                                                                         have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                         let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                         let q5 := Tropic.Step.two q4
                                                                         let q6 := x + y - Scale.R.val (a + b)
                                                                         have q7 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => y - Scale.R.val b) fun h => Tropic.Step.one q4)
                                                                                                              (Tropic.fork q4 2 (fun h => q6) (Tropic.fork q4 3 (fun h => x) fun h => y))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => x + y)
                                                                           fun h => Scale.R.val a) (Tropic.fork q4 7 (fun h => Scale.R.val b) (Tropic.fork q4 8 (fun h => Scale.R.val a + Scale.R.val b) fun h =>
                                                                           x - Scale.R.val a))) }) 3 x 19 rfl rfl
                                                                         have q8 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => y - Scale.R.val b) fun h => Tropic.Step.one q4)
                                                                                                              (Tropic.fork q4 2 (fun h => q6) (Tropic.fork q4 3 (fun h => x) fun h => y))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => x + y)
                                                                           fun h => Scale.R.val a) (Tropic.fork q4 7 (fun h => Scale.R.val b) (Tropic.fork q4 8 (fun h => Scale.R.val a + Scale.R.val b) fun h =>
                                                                           x - Scale.R.val a))) }) 4 y 19 rfl rfl
                                                                         have q9 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => y - Scale.R.val b) fun h => Tropic.Step.one q4)
                                                                                                              (Tropic.fork q4 2 (fun h => q6) (Tropic.fork q4 3 (fun h => x) fun h => y))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => x + y)
                                                                           fun h => Scale.R.val a) (Tropic.fork q4 7 (fun h => Scale.R.val b) (Tropic.fork q4 8 (fun h => Scale.R.val a + Scale.R.val b) fun h => x - Scale.R.val a))) }) 5
                                                                           (x + y) 19 rfl rfl
                                                                         have q10 := Tropic.Lin.radd _ _ _ _ q7 _ _ q8 _ _ q9 (@Eq.refl (Hy ℝ) (x + y))
                                                                         have q11 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => y - Scale.R.val b) fun h => Tropic.Step.one q4)
                                                                                                               (Tropic.fork q4 2 (fun h => q6) (Tropic.fork q4 3 (fun h => x) fun h => y))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => x + y)
                                                                           fun h => Scale.R.val a) (Tropic.fork q4 7 (fun h => Scale.R.val b) (Tropic.fork q4 8 (fun h => Scale.R.val a + Scale.R.val b) fun h => x - Scale.R.val a))) }) 6
                                                                           (Scale.R.val a) 19 rfl rfl
                                                                         have q12 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => y - Scale.R.val b) fun h => Tropic.Step.one q4)
                                                                                                               (Tropic.fork q4 2 (fun h => q6) (Tropic.fork q4 3 (fun h => x) fun h => y))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => x + y)
                                                                           fun h => Scale.R.val a) (Tropic.fork q4 7 (fun h => Scale.R.val b) (Tropic.fork q4 8 (fun h => Scale.R.val a + Scale.R.val b) fun h => x - Scale.R.val a))) }) 7
                                                                           (Scale.R.val b) 19 rfl rfl
                                                                         have q13 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => y - Scale.R.val b) fun h => Tropic.Step.one q4)
                                                                                                               (Tropic.fork q4 2 (fun h => q6) (Tropic.fork q4 3 (fun h => x) fun h => y))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => x + y)
                                                                           fun h => Scale.R.val a) (Tropic.fork q4 7 (fun h => Scale.R.val b) (Tropic.fork q4 8 (fun h => Scale.R.val a + Scale.R.val b) fun h => x - Scale.R.val a))) }) 8
                                                                           (Scale.R.val a + Scale.R.val b) 19 rfl rfl
                                                                         have q14 := Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q13 (@Eq.refl (Hy ℝ) (Scale.R.val a + Scale.R.val b))
                                                                         have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q10) _ q14
                                                                         have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 9 _ 19 rfl rfl) _ _ q11 x _ q7
                                                                           (@Tropic.Op.subRow q4 x _))) _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 0 _ 19 rfl rfl) _ _ q12 y _ q8
                                                                           (@Tropic.Op.subRow q4 y _)))
                                                                         have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 _ q6 _ (@Tropic.spot_intro q4 _ 2 q6 19 rfl rfl) _ _ q13 _ _ q9 (@Tropic.Op.subRow q4 _ _)) _ q16
                                                                         have q18 := Tropic.Lin.ofZero _ _ false q6 _ (Tropic.Lin.rzPlus _ _ _ q15 _ q17)
                                                                         have q22 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) (Tropic.Step.one q4) (y - Scale.R.val b)) (@Iff.refl _) hy
                                                                         have q24 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => y - Scale.R.val b) fun h => Tropic.Step.one q4)
                                                                                                               (Tropic.fork q4 2 (fun h => q6) (Tropic.fork q4 3 (fun h => x) fun h => y))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => x + y)
                                                                           fun h => Scale.R.val a) (Tropic.fork q4 7 (fun h => Scale.R.val b) (Tropic.fork q4 8 (fun h => Scale.R.val a + Scale.R.val b) fun h => x - Scale.R.val a))) }) 9
                                                                           (x - Scale.R.val a) 19 rfl rfl
                                                                         have q25 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => y - Scale.R.val b) fun h => Tropic.Step.one q4)
                                                                                                               (Tropic.fork q4 2 (fun h => q6) (Tropic.fork q4 3 (fun h => x) fun h => y))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => x + y)
                                                                           fun h => Scale.R.val a) (Tropic.fork q4 7 (fun h => Scale.R.val b) (Tropic.fork q4 8 (fun h => Scale.R.val a + Scale.R.val b) fun h => x - Scale.R.val a))) }) 1
                                                                           (Tropic.Step.one q4) 19 rfl rfl
                                                                         have q26 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) (Tropic.Step.one q4) (x - Scale.R.val a)) (@Iff.refl _) hx
                                                                         have q28 := Tropic.checked q4 ({ base := 19, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => y - Scale.R.val b) fun h => Tropic.Step.one q4)
                                                                                                            (Tropic.fork q4 2 (fun h => q6) (Tropic.fork q4 3 (fun h => x) fun h => y))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => x + y)
                                                                           fun h => Scale.R.val a) (Tropic.fork q4 7 (fun h => Scale.R.val b) (Tropic.fork q4 8 (fun h => Scale.R.val a + Scale.R.val b) fun h => x - Scale.R.val a))) })
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                           (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.swap
                                                                           (Tropic.Pack.spot (Nat.pow 19 2)))))) 19 rfl rfl
                                                                         have q31 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => y - Scale.R.val b) fun h => Tropic.Step.one q4)
                                                                                                               (Tropic.fork q4 2 (fun h => q6) (Tropic.fork q4 3 (fun h => x) fun h => y))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => x + y)
                                                                           fun h => Scale.R.val a) (Tropic.fork q4 7 (fun h => Scale.R.val b) (Tropic.fork q4 8 (fun h => Scale.R.val a + Scale.R.val b) fun h => x - Scale.R.val a))) }) 0
                                                                           (y - Scale.R.val b) 19 rfl rfl
                                                                         have q37 := Tropic.checked q4 ({ base := 19, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => y - Scale.R.val b) fun h => Tropic.Step.one q4)
                                                                                                            (Tropic.fork q4 2 (fun h => q6) (Tropic.fork q4 3 (fun h => x) fun h => y))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => x + y)
                                                                           fun h => Scale.R.val a) (Tropic.fork q4 7 (fun h => Scale.R.val b) (Tropic.fork q4 8 (fun h => Scale.R.val a + Scale.R.val b) fun h => x - Scale.R.val a))) })
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                           (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap
                                                                           (Tropic.Pack.spot (Nat.pow 19 2)))))) 19 rfl rfl
                                                                         have q39 := fun (q1 : ¬Shine (x + y) (a + b)) => have q21 := (fun (q20 : ¬Tropic.Cmp q4 (Scale.v G) (Tropic.Step.one q4) q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q20) :);
                                                                           have q23 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q21) (Tropic.Step.cmp_z _ _ _ _ q22) :); have q30 := (fun (q19 : Tropic.Cmp q4 q5 q6
                                                                           (x - Scale.R.val a)) => have q27 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 _ _ _ _ _ q25 q6 _ (@Tropic.spot_intro q4 _ 2 q6 19 rfl rfl)
                                                                           (Classical.byContradiction q21) (Tropic.Step.cmp_z _ _ _ _ q22) (@Tropic.Mag.rootMark q4 _)) _ (@Tropic.Mag.weak q4 _ _ q5 q6 _
                                                                           (@Tropic.spot_intro q4 _ 2 q6 19 rfl rfl) _ _ q24 q19 q23 (@Tropic.Mag.twoMark q4 _)) :); have q29 := (Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ q25 q26
                                                                           (Tropic.Step.cmp_link _ _ _ _ q19 q23) _ q27 q28 :); (Tropic.Mag.finish _ _ q29 :) :); have q34 := (fun (q2 : ¬Tropic.Cmp q4 q5 q6 (y - Scale.R.val b)) =>
                                                                           have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q24 q30) (Tropic.Pack.spot (Nat.pow 19 0))
                                                                           (Tropic.Lin.ofSmall _ _ false _ false _ _ q31 q2) :); (Tropic.Lin.finish q4
                                                                           ({ base := 19, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => y - Scale.R.val b) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q6)
                                                                                (Tropic.fork q4 3 (fun h => x) fun h => y))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => x + y) fun h => Scale.R.val a) (Tropic.fork q4 7 (fun h =>
                                                                           Scale.R.val b) (Tropic.fork q4 8 (fun h => Scale.R.val a + Scale.R.val b) fun h => x - Scale.R.val a))) }) false q6 false (Tropic.Pack.spot (Nat.pow 19 2))
                                                                           (@Tropic.spot_intro q4 _ 2 q6 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                           (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                           (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.plus
                                                                           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                           (Nat.pow 19 3))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap
                                                                           (Tropic.Pack.spot (Nat.pow 19 4)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 0))))
                                                                           (Tropic.Lin.plus _ _ _ _ _ q18 _ q32) 0 (@Tropic.checked q4 _ _ 19 rfl rfl) q23 :) :); have q35 := (Tropic.Step.cmp_link _ _ _ _
                                                                           (Classical.byContradiction q34) q23 :); have q36 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 _ _ _ _ _ q25 q6 _ (@Tropic.spot_intro q4 _ 2 q6 19 rfl rfl)
                                                                           (Classical.byContradiction q21) (Tropic.Step.cmp_z _ _ _ _ q22) (@Tropic.Mag.rootMark q4 _)) _ (@Tropic.Mag.weak q4 _ _ q5 q6 _
                                                                           (@Tropic.spot_intro q4 _ 2 q6 19 rfl rfl) _ _ q31 (Classical.byContradiction q34) q23 (@Tropic.Mag.twoMark q4 _)) :);
                                                                           have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _ q31 _ _ q25 q22 q35 _ q36 q37 :); (Tropic.Mag.finish _ _ q38 :)
                                                                         exact Classical.byContradiction q39)

theorem sub (hx : Shine x a) (hy : Shine y b) : Shine (x-y) (a-b) := by (set_option backward.isDefEq.respectTransparency false in
                                                                         have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                         let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                         let q5 := Tropic.Step.two q4
                                                                         let q6 := x - y - Scale.R.val (a - b)
                                                                         have q7 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => y - Scale.R.val b) fun h => Tropic.Step.one q4)
                                                                                                              (Tropic.fork q4 2 (fun h => q6) (Tropic.fork q4 3 (fun h => x - y) fun h => y))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => x)
                                                                           fun h => Scale.R.val a - Scale.R.val b) (Tropic.fork q4 7 (fun h => Scale.R.val b) (Tropic.fork q4 8 (fun h => Scale.R.val a) fun h => x - Scale.R.val a))) }) 3
                                                                           (x - y) 19 rfl rfl
                                                                         have q8 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => y - Scale.R.val b) fun h => Tropic.Step.one q4)
                                                                                                              (Tropic.fork q4 2 (fun h => q6) (Tropic.fork q4 3 (fun h => x - y) fun h => y))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => x)
                                                                           fun h => Scale.R.val a - Scale.R.val b) (Tropic.fork q4 7 (fun h => Scale.R.val b) (Tropic.fork q4 8 (fun h => Scale.R.val a) fun h =>
                                                                           x - Scale.R.val a))) }) 4 y 19 rfl rfl
                                                                         have q9 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => y - Scale.R.val b) fun h => Tropic.Step.one q4)
                                                                                                              (Tropic.fork q4 2 (fun h => q6) (Tropic.fork q4 3 (fun h => x - y) fun h => y))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => x)
                                                                           fun h => Scale.R.val a - Scale.R.val b) (Tropic.fork q4 7 (fun h => Scale.R.val b) (Tropic.fork q4 8 (fun h => Scale.R.val a) fun h =>
                                                                           x - Scale.R.val a))) }) 5 x 19 rfl rfl
                                                                         have q10 := Tropic.Lin.radd _ _ _ _ q7 _ _ q8 _ _ q9 (Tropic.Op.subRow q4 x y)
                                                                         have q11 := Tropic.Op.subRow q4 (Scale.R.val a) (Scale.R.val b)
                                                                         have q12 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => y - Scale.R.val b) fun h => Tropic.Step.one q4)
                                                                                                               (Tropic.fork q4 2 (fun h => q6) (Tropic.fork q4 3 (fun h => x - y) fun h => y))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => x)
                                                                           fun h => Scale.R.val a - Scale.R.val b) (Tropic.fork q4 7 (fun h => Scale.R.val b) (Tropic.fork q4 8 (fun h => Scale.R.val a) fun h => x - Scale.R.val a))) }) 6
                                                                           (Scale.R.val a - Scale.R.val b) 19 rfl rfl
                                                                         have q13 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => y - Scale.R.val b) fun h => Tropic.Step.one q4)
                                                                                                               (Tropic.fork q4 2 (fun h => q6) (Tropic.fork q4 3 (fun h => x - y) fun h => y))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => x)
                                                                           fun h => Scale.R.val a - Scale.R.val b) (Tropic.fork q4 7 (fun h => Scale.R.val b) (Tropic.fork q4 8 (fun h => Scale.R.val a) fun h => x - Scale.R.val a))) }) 7
                                                                           (Scale.R.val b) 19 rfl rfl
                                                                         have q14 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => y - Scale.R.val b) fun h => Tropic.Step.one q4)
                                                                                                               (Tropic.fork q4 2 (fun h => q6) (Tropic.fork q4 3 (fun h => x - y) fun h => y))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => x)
                                                                           fun h => Scale.R.val a - Scale.R.val b) (Tropic.fork q4 7 (fun h => Scale.R.val b) (Tropic.fork q4 8 (fun h => Scale.R.val a) fun h => x - Scale.R.val a))) }) 8
                                                                           (Scale.R.val a) 19 rfl rfl
                                                                         have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q10) _ (Tropic.Lin.radd _ _ _ _ q12 _ _ q13 _ _ q14 q11)
                                                                         have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 9 _ 19 rfl rfl) _ _ q14 x _ q9 (@Tropic.Op.subRow q4 x _)) _
                                                                           (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 0 _ 19 rfl rfl) _ _ q13 y _ q8 (@Tropic.Op.subRow q4 y _)))
                                                                         have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ q6 _ (@Tropic.spot_intro q4 _ 2 q6 19 rfl rfl) _ _ q12 _ _ q7
                                                                           (@Tropic.Op.subRow q4 _ _))) _ q16
                                                                         have q18 := Tropic.Lin.ofZero _ _ false q6 _ (Tropic.Lin.rzPlus _ _ _ q15 _ q17)
                                                                         have q22 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) (Tropic.Step.one q4) (y - Scale.R.val b)) (@Iff.refl _) hy
                                                                         have q24 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => y - Scale.R.val b) fun h => Tropic.Step.one q4)
                                                                                                               (Tropic.fork q4 2 (fun h => q6) (Tropic.fork q4 3 (fun h => x - y) fun h => y))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => x)
                                                                           fun h => Scale.R.val a - Scale.R.val b) (Tropic.fork q4 7 (fun h => Scale.R.val b) (Tropic.fork q4 8 (fun h => Scale.R.val a) fun h => x - Scale.R.val a))) }) 9
                                                                           (x - Scale.R.val a) 19 rfl rfl
                                                                         have q25 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => y - Scale.R.val b) fun h => Tropic.Step.one q4)
                                                                                                               (Tropic.fork q4 2 (fun h => q6) (Tropic.fork q4 3 (fun h => x - y) fun h => y))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => x)
                                                                           fun h => Scale.R.val a - Scale.R.val b) (Tropic.fork q4 7 (fun h => Scale.R.val b) (Tropic.fork q4 8 (fun h => Scale.R.val a) fun h => x - Scale.R.val a))) }) 1
                                                                           (Tropic.Step.one q4) 19 rfl rfl
                                                                         have q26 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) (Tropic.Step.one q4) (x - Scale.R.val a)) (@Iff.refl _) hx
                                                                         have q28 := Tropic.checked q4 ({ base := 19, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => y - Scale.R.val b) fun h => Tropic.Step.one q4)
                                                                                                            (Tropic.fork q4 2 (fun h => q6) (Tropic.fork q4 3 (fun h => x - y) fun h => y))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => x)
                                                                           fun h => Scale.R.val a - Scale.R.val b) (Tropic.fork q4 7 (fun h => Scale.R.val b) (Tropic.fork q4 8 (fun h => Scale.R.val a) fun h => x - Scale.R.val a))) })
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                           (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.swap
                                                                           (Tropic.Pack.spot (Nat.pow 19 2)))))) 19 rfl rfl
                                                                         have q31 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => y - Scale.R.val b) fun h => Tropic.Step.one q4)
                                                                                                               (Tropic.fork q4 2 (fun h => q6) (Tropic.fork q4 3 (fun h => x - y) fun h => y))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => x)
                                                                           fun h => Scale.R.val a - Scale.R.val b) (Tropic.fork q4 7 (fun h => Scale.R.val b) (Tropic.fork q4 8 (fun h => Scale.R.val a) fun h => x - Scale.R.val a))) }) 0
                                                                           (y - Scale.R.val b) 19 rfl rfl
                                                                         have q37 := Tropic.checked q4 ({ base := 19, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => y - Scale.R.val b) fun h => Tropic.Step.one q4)
                                                                                                            (Tropic.fork q4 2 (fun h => q6) (Tropic.fork q4 3 (fun h => x - y) fun h => y))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => x)
                                                                           fun h => Scale.R.val a - Scale.R.val b) (Tropic.fork q4 7 (fun h => Scale.R.val b) (Tropic.fork q4 8 (fun h => Scale.R.val a) fun h => x - Scale.R.val a))) })
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                           (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap
                                                                           (Tropic.Pack.spot (Nat.pow 19 2)))))) 19 rfl rfl
                                                                         have q39 := fun (q1 : ¬Shine (x - y) (a - b)) => have q21 := (fun (q20 : ¬Tropic.Cmp q4 (Scale.v G) (Tropic.Step.one q4) q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q20) :);
                                                                           have q23 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q21) (Tropic.Step.cmp_z _ _ _ _ q22) :); have q30 := (fun (q19 : Tropic.Cmp q4 q5 q6
                                                                           (x - Scale.R.val a)) => have q27 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 _ _ _ _ _ q25 q6 _ (@Tropic.spot_intro q4 _ 2 q6 19 rfl rfl)
                                                                           (Classical.byContradiction q21) (Tropic.Step.cmp_z _ _ _ _ q22) (@Tropic.Mag.rootMark q4 _)) _ (@Tropic.Mag.weak q4 _ _ q5 q6 _
                                                                           (@Tropic.spot_intro q4 _ 2 q6 19 rfl rfl) _ _ q24 q19 q23 (@Tropic.Mag.twoMark q4 _)) :); have q29 := (Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ q25 q26
                                                                           (Tropic.Step.cmp_link _ _ _ _ q19 q23) _ q27 q28 :); (Tropic.Mag.finish _ _ q29 :) :); have q34 := (fun (q2 : ¬Tropic.Cmp q4 q5 q6 (y - Scale.R.val b)) =>
                                                                           have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q24 q30) (Tropic.Pack.spot
                                                                           (Nat.pow 19 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q31 q2) :); (Tropic.Lin.finish q4
                                                                           ({ base := 19, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => y - Scale.R.val b) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q6)
                                                                                (Tropic.fork q4 3 (fun h => x - y) fun h => y))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => x) fun h => Scale.R.val a - Scale.R.val b) (Tropic.fork q4 7
                                                                           (fun h => Scale.R.val b) (Tropic.fork q4 8 (fun h => Scale.R.val a) fun h => x - Scale.R.val a))) }) false q6 true (Tropic.Pack.spot (Nat.pow 19 2))
                                                                           (@Tropic.spot_intro q4 _ 2 q6 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                           (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                           (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))))
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                           (Nat.pow 19 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap
                                                                           (Tropic.Pack.spot (Nat.pow 19 4)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.spot (Nat.pow 19 0))))
                                                                           (Tropic.Lin.plus _ _ _ _ _ q18 _ q32) 0 (@Tropic.checked q4 _ _ 19 rfl rfl) q23 :) :); have q35 := (Tropic.Step.cmp_link _ _ _ _
                                                                           (Classical.byContradiction q34) q23 :); have q36 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 _ _ _ _ _ q25 q6 _ (@Tropic.spot_intro q4 _ 2 q6 19 rfl rfl)
                                                                           (Classical.byContradiction q21) (Tropic.Step.cmp_z _ _ _ _ q22) (@Tropic.Mag.rootMark q4 _)) _ (@Tropic.Mag.weak q4 _ _ q5 q6 _
                                                                           (@Tropic.spot_intro q4 _ 2 q6 19 rfl rfl) _ _ q31 (Classical.byContradiction q34) q23 (@Tropic.Mag.twoMark q4 _)) :);
                                                                           have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _ q31 _ _ q25 q22 q35 _ q36 q37 :); (Tropic.Mag.finish _ _ q38 :)
                                                                         exact Classical.byContradiction q39)

theorem mul (hx : Shine x a) (hy : Shine y b) : Shine (x*y) (a*b) := by
  unfold Shine at *
  exact hx.mul hy (by (set_option backward.isDefEq.respectTransparency false in
                       have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                       let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                       have q4 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v G) (Tropic.Step.one q3) (y - Scale.R.val b)) (@Iff.refl _) hy
                       let q6 := Tropic.Step.two q3
                       have q7 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => x) (Tropic.fork q3 2 (fun h => x - Scale.R.val a) fun h => Scale.R.val a) }) 2
                         (x - Scale.R.val a) 7 rfl rfl
                       have q8 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => x) (Tropic.fork q3 2 (fun h => x - Scale.R.val a) fun h => Scale.R.val a) }) 3
                         (Scale.R.val a) 7 rfl rfl
                       have q9 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => x) (Tropic.fork q3 2 (fun h => x - Scale.R.val a) fun h => Scale.R.val a) }) 1 x 7 rfl rfl
                       have q10 := Tropic.Lin.radd _ _ _ _ q7 _ _ q8 _ _ q9 (Tropic.Op.subRow q3 x (Scale.R.val a))
                       have q11 := Tropic.Lin.ofZero _ _ false x _ (Tropic.Lin.rzNeg _ _ _ q10)
                       have q21 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => x) (Tropic.fork q3 2 (fun h => x - Scale.R.val a) fun h => Scale.R.val a) }) 0
                         (Tropic.Step.one q3) 7 rfl rfl
                       have q22 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v G) (Tropic.Step.one q3) (x - Scale.R.val a)) (@Iff.refl _) hx
                       have q25 := Tropic.checked q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => x) (Tropic.fork q3 2 (fun h => x - Scale.R.val a) fun h => Scale.R.val a) })
                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap
                         (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                       have q27 := fun (q1 : ¬Grow (Scale.v G) x 1) => have q15 := (fun (q12 : Tropic.Cmp q3 q6 x (Scale.R.val a)) => have q13 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q3 _ _ _ _ _ q8 _ _
                         (@Tropic.spot_intro q3 _ 0 _ 7 rfl rfl) (@Scale.R.mod G a) (@Tropic.Step.cmp_link q3 q6 x _ q12 (@Tropic.Step.cmp_z q3 _ x _ q1)) (@Tropic.Mag.rootMark q3 _)) _ (@Tropic.Mag.weak q3 _ _ q6 x _ q9 _ _ q8 q12
                         (@Tropic.Step.cmp_z q3 _ x _ q1) (@Tropic.Mag.twoMark q3 _)) :); have q14 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 _ 7 rfl rfl) _ _ q9 q1 (Tropic.Step.cmp_z _ _ _ _ q4) _ q13
                         (@Tropic.checked q3 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q14 :) :); have q17 := (Tropic.Step.cmp_z q3 (Scale.v G) x (Tropic.Step.one q3) q1 :); have q19 := (fun (q5 : ¬Tropic.Cmp q3 q6 x (x - Scale.R.val a)) =>
                         have q16 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q8 q15) (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q7 q5) :);
                         (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q3 _ 1 x 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q11 _ q16) 0 (@Tropic.checked q3 _ _ 7 rfl rfl) q17 :) :); have q20 := (Tropic.Step.cmp_link _ _ _ _
                         (Classical.byContradiction q19) q17 :); have q23 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ q7 _ _ q21 q22 q20 :); have q24 := (Tropic.Mag.plus _ _ _ _ q23 _ (@Tropic.Mag.weak q3 _ _ q6 x _ q9 _ _ q7
                         (Classical.byContradiction q19) q17 (@Tropic.Mag.twoMark q3 _)) :); have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _ q9 q1 (Tropic.Step.cmp_z _ _ _ _ q4) _ q24 q25 :); (Tropic.Mag.finish _ _ q26 :)
                       exact Classical.byContradiction q27)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                  have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                  let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                  have q4 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v G) (Tropic.Step.one q3) (y - Scale.R.val b)) (@Iff.refl _) hy
                                                                  let q6 := Tropic.Step.two q3
                                                                  have q7 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => y) (Tropic.fork q3 2 (fun h =>
                                                                    y - Scale.R.val b) fun h => Scale.R.val b) }) 2 (y - Scale.R.val b) 7 rfl rfl
                                                                  have q8 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => y) (Tropic.fork q3 2 (fun h =>
                                                                    y - Scale.R.val b) fun h => Scale.R.val b) }) 3 (Scale.R.val b) 7 rfl rfl
                                                                  have q9 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => y) (Tropic.fork q3 2 (fun h =>
                                                                    y - Scale.R.val b) fun h => Scale.R.val b) }) 1 y 7 rfl rfl
                                                                  have q10 := Tropic.Lin.radd _ _ _ _ q7 _ _ q8 _ _ q9 (Tropic.Op.subRow q3 y (Scale.R.val b))
                                                                  have q11 := Tropic.Lin.ofZero _ _ false y _ (Tropic.Lin.rzNeg _ _ _ q10)
                                                                  have q21 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => y) (Tropic.fork q3 2 (fun h =>
                                                                    y - Scale.R.val b) fun h => Scale.R.val b) }) 0 (Tropic.Step.one q3) 7 rfl rfl
                                                                  have q24 := Tropic.checked q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => y) (Tropic.fork q3 2 (fun h => y - Scale.R.val b)
                                                                    fun h => Scale.R.val b) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus
                                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap
                                                                    (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                                                  have q26 := fun (q1 : ¬Grow (Scale.v G) y 1) => have q15 := (fun (q12 : Tropic.Cmp q3 q6 y (Scale.R.val b)) => have q13 := (Tropic.Mag.plus _ _ _ _
                                                                    (@Tropic.Mag.weak q3 _ _ _ _ _ q8 _ _ (@Tropic.spot_intro q3 _ 0 _ 7 rfl rfl) (@Scale.R.mod G b) (@Tropic.Step.cmp_link q3 q6 y _ q12 (@Tropic.Step.cmp_z q3 _ y _ q1))
                                                                    (@Tropic.Mag.rootMark q3 _)) _ (@Tropic.Mag.weak q3 _ _ q6 y _ q9 _ _ q8 q12 (@Tropic.Step.cmp_z q3 _ y _ q1) (@Tropic.Mag.twoMark q3 _)) :);
                                                                    have q14 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 _ 7 rfl rfl) _ _ q9 q1 (Tropic.Step.cmp_z _ _ _ _ q4) _ q13 (@Tropic.checked q3 _ _ 7 rfl rfl) :);
                                                                    (Tropic.Mag.finish _ _ q14 :) :); have q17 := (Tropic.Step.cmp_z q3 (Scale.v G) y (Tropic.Step.one q3) q1 :); have q19 := (fun (q5 : ¬Tropic.Cmp q3 q6 y
                                                                    (y - Scale.R.val b)) => have q16 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q8 q15) (Tropic.Pack.spot
                                                                    (Nat.pow 7 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q7 q5) :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q3 _ 1 y 7 rfl rfl) _
                                                                    (Tropic.Lin.plus _ _ _ _ _ q11 _ q16) 0 (@Tropic.checked q3 _ _ 7 rfl rfl) q17 :) :); have q20 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q19) q17 :);
                                                                    have q22 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ q7 _ _ q21 q4 q20 :); have q23 := (Tropic.Mag.plus _ _ _ _ q22 _ (@Tropic.Mag.weak q3 _ _ q6 y _ q9 _ _ q7
                                                                    (Classical.byContradiction q19) q17 (@Tropic.Mag.twoMark q3 _)) :); have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _ q9 q1 (Tropic.Step.cmp_z _ _ _ _ q4) _ q23 q24 :);
                                                                    (Tropic.Mag.finish _ _ q25 :)
                                                                  exact Classical.byContradiction q26))

theorem div (hx : Shine x a) (hy : Shine y b) (hb : b ≠ 0) : Shine (x/y) (a/b) := by
  have h : ¬G.Tiny y := fun h => hb (by (set_option backward.isDefEq.respectTransparency false in
                                         have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                         let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                         let q5 := Tropic.Step.two q4
                                         let q6 := @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (Scale.R.val b) (@Scale.R.val G 0)
                                         have q7 := Tropic.Op.subRow q4 (Scale.R.val b) (Tropic.Step.zero q4)
                                         have q8 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => y) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => q6)) (Tropic.fork q4 3 (fun h =>
                                           Tropic.Step.zero q4) (Tropic.fork q4 4 (fun h => Scale.R.val b) fun h => y - Scale.R.val b)) }) 2 q6 11 rfl rfl
                                         have q9 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => y) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => q6)) (Tropic.fork q4 3 (fun h =>
                                           Tropic.Step.zero q4) (Tropic.fork q4 4 (fun h => Scale.R.val b) fun h => y - Scale.R.val b)) }) 3 (Tropic.Step.zero q4) 11 rfl rfl
                                         have q10 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => y) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => q6)) (Tropic.fork q4 3 (fun h =>
                                           Tropic.Step.zero q4) (Tropic.fork q4 4 (fun h => Scale.R.val b) fun h => y - Scale.R.val b)) }) 4 (Scale.R.val b) 11 rfl rfl
                                         have q11 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q8 _ _ q9 _ _ q10 q7)
                                         have q12 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 5 _ 11 rfl rfl) _ _ q10 y _ (@Tropic.spot_intro q4 _ 0 y 11 rfl rfl) (@Tropic.Op.subRow q4 y _))
                                         have q13 := Tropic.Lin.ofZero _ _ false q6 _ (Tropic.Lin.rzPlus _ _ _ q11 _ q12)
                                         have q14 := Tropic.Lin.plus _ _ _ _ _ q13 (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Lin.ofGood _ _ false q6 false _ _ q9 rfl)
                                         have q17 := Iff.refl (@Not (@Eq (Obj.El (fixed ℝ)) (Scale.R.val b) (@Scale.R.val G 0)))
                                         have q20 := fun (q18 : Tropic.Good q4 false false (Scale.R.val b)) => Iff.mp (Iff.refl (¬b = 0)) hb (@Iff.mpr _ _ (@RTrop.eq G b _) q18)
                                         have q21 := @Iff.mpr _ (¬Tropic.Good q4 false false (Scale.R.val b)) q17 q20
                                         have q23 := fun (q16 : ¬Tropic.Cmp q4 (Scale.v G) (Tropic.Step.one q4) q6) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 q6) (Iff.refl (¬Scale.Tiny G q6)) (Tropic.Op.impApp _ _ (@Scale.R.gap G b 0) q21)
                                           (@Iff.mpr _ _ (@Iff.refl _) q16)
                                         have q24 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) (Tropic.Step.one q4) y) (Iff.refl (¬Grow (Scale.v G) 1 y)) h
                                         have q25 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q23) (Tropic.Step.cmp_z _ _ _ _ q24)
                                         have q26 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => y) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => q6)) (Tropic.fork q4 3 (fun h =>
                                           Tropic.Step.zero q4) (Tropic.fork q4 4 (fun h => Scale.R.val b) fun h => y - Scale.R.val b)) }) 5 (y - Scale.R.val b) 11 rfl rfl
                                         have q27 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => y) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => q6)) (Tropic.fork q4 3 (fun h =>
                                           Tropic.Step.zero q4) (Tropic.fork q4 4 (fun h => Scale.R.val b) fun h => y - Scale.R.val b)) }) 1 (Tropic.Step.one q4) 11 rfl rfl
                                         have q28 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) (Tropic.Step.one q4) (y - Scale.R.val b)) (@Iff.refl _) hy
                                         have q30 := Tropic.checked q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => y) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => q6)) (Tropic.fork q4 3 (fun h =>
                                           Tropic.Step.zero q4) (Tropic.fork q4 4 (fun h => Scale.R.val b) fun h => y - Scale.R.val b)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap
                                           (Tropic.Pack.spot (Nat.pow 11 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                           (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) 11 rfl rfl
                                         have q32 := fun (q15 : Tropic.Cmp q4 q5 q6 (y - Scale.R.val b)) => have q29 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 _ _ _ _ _ q27 q6 _ q8 (Classical.byContradiction q23)
                                           (Tropic.Step.cmp_z _ _ _ _ q24) (@Tropic.Mag.rootMark q4 _)) _ (@Tropic.Mag.weak q4 _ _ q5 q6 _ q8 _ _ q26 q15 q25 (@Tropic.Mag.twoMark q4 _)) :);
                                           have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _ q26 _ _ q27 q28 (Tropic.Step.cmp_link _ _ _ _ q15 q25) _ q29 q30 :); (Tropic.Mag.finish _ _ q31 :)
                                         have q33 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => y) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => q6)) (Tropic.fork q4 3 (fun h =>
                                           Tropic.Step.zero q4) (Tropic.fork q4 4 (fun h => Scale.R.val b) fun h => y - Scale.R.val b)) }) 0 y 11 rfl rfl
                                         have q36 := fun (q2 : ¬Tropic.Cmp q4 q5 q6 y) => have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q33 q2)
                                           (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q26 q32) :);
                                           (Tropic.Lin.finish q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => y) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => q6)) (Tropic.fork q4 3 (fun h =>
                                              Tropic.Step.zero q4) (Tropic.fork q4 4 (fun h => Scale.R.val b) fun h => y - Scale.R.val b)) }) false q6 true (Tropic.Pack.spot (Nat.pow 11 2)) (@Tropic.spot_intro q4 _ 2 q6 11 rfl rfl)
                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap
                                              (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap
                                              (Tropic.Pack.spot (Nat.pow 11 0)))))) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.spot (Nat.pow 11 5))))
                                              (Tropic.Lin.plus _ _ _ _ _ q14 _ q34) 0 (@Tropic.checked q4 _ _ 11 rfl rfl) q25 :)
                                         have q37 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) q25
                                         have q38 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 _ _ _ _ _ q27 q6 _ q8 (Classical.byContradiction q23) (Tropic.Step.cmp_z _ _ _ _ q24) (@Tropic.Mag.rootMark q4 _)) _
                                           (@Tropic.Mag.weak q4 _ _ q5 q6 _ q8 y _ q33 (Classical.byContradiction q36) q25 (@Tropic.Mag.twoMark q4 _))
                                         have q39 := Tropic.checked q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => y) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => q6)) (Tropic.fork q4 3 (fun h =>
                                           Tropic.Step.zero q4) (Tropic.fork q4 4 (fun h => Scale.R.val b) fun h => y - Scale.R.val b)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap
                                           (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                           (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) 11 rfl rfl
                                         have q40 := Tropic.Mag.forceOut _ _ _ _ _ _ q33 _ _ q27 q24 q37 _ q38 q39
                                         exact Classical.byContradiction (fun (q1 : ¬b = 0) => Tropic.Mag.finish _ _ q40)))
  rw [←hx.res_eq,←hy.res_eq,←Scale.res_div hx.mod hy.mod h]
  exact of_mod (by (set_option backward.isDefEq.respectTransparency false in
                    have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                    let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                    let q4 := Tropic.Step.one q3
                    have q5 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v G) q4 (y - Scale.R.val b)) (@Iff.refl _) hy
                    have q8 := fun (q6 : ¬Tropic.Cmp q3 (Scale.v G) q4 y) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 y) (Iff.refl (¬Scale.Tiny G y)) h (@Iff.mpr _ _ (@Iff.refl _) q6)
                    have q9 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q8) (Tropic.Step.cmp_z _ _ _ _ q5)
                    have q10 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q4) (Tropic.fork q3 1 (fun h => x / y) fun h => y)) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => Tropic.Op.inv q3 y)
                      fun h => x) (Tropic.fork q3 5 (fun h => x - Scale.R.val a) fun h => Scale.R.val a)) }) 2 y 15 rfl rfl
                    have q11 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q4) (Tropic.fork q3 1 (fun h => x / y) fun h => y)) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => Tropic.Op.inv q3 y)
                      fun h => x) (Tropic.fork q3 5 (fun h => x - Scale.R.val a) fun h => Scale.R.val a)) }) 3 (Tropic.Op.inv q3 y) 15 rfl rfl
                    have q12 := Tropic.Mag.ofInv _ _ _ _ q10 _ _ q11 (@Eq.refl (Obj.El (fixed ℝ)) (Tropic.Op.inv q3 y)) q9
                    have q13 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q12)
                    let q17 := Tropic.Step.two q3
                    have q18 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q4) (Tropic.fork q3 1 (fun h => x / y) fun h => y)) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => Tropic.Op.inv q3 y)
                      fun h => x) (Tropic.fork q3 5 (fun h => x - Scale.R.val a) fun h => Scale.R.val a)) }) 5 (x - Scale.R.val a) 15 rfl rfl
                    have q19 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q4) (Tropic.fork q3 1 (fun h => x / y) fun h => y)) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => Tropic.Op.inv q3 y)
                      fun h => x) (Tropic.fork q3 5 (fun h => x - Scale.R.val a) fun h => Scale.R.val a)) }) 6 (Scale.R.val a) 15 rfl rfl
                    have q20 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q4) (Tropic.fork q3 1 (fun h => x / y) fun h => y)) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => Tropic.Op.inv q3 y)
                      fun h => x) (Tropic.fork q3 5 (fun h => x - Scale.R.val a) fun h => Scale.R.val a)) }) 4 x 15 rfl rfl
                    have q21 := Tropic.Lin.radd _ _ _ _ q18 _ _ q19 _ _ q20 (Tropic.Op.subRow q3 x (Scale.R.val a))
                    have q22 := Tropic.Lin.ofZero _ _ false x _ (Tropic.Lin.rzNeg _ _ _ q21)
                    have q31 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q4) (Tropic.fork q3 1 (fun h => x / y) fun h => y)) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => Tropic.Op.inv q3 y)
                      fun h => x) (Tropic.fork q3 5 (fun h => x - Scale.R.val a) fun h => Scale.R.val a)) }) 0 q4 15 rfl rfl
                    have q32 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q4) (Tropic.fork q3 1 (fun h => x / y) fun h => y)) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => Tropic.Op.inv q3 y)
                      fun h => x) (Tropic.fork q3 5 (fun h => x - Scale.R.val a) fun h => Scale.R.val a)) }) 1 (x / y) 15 rfl rfl
                    have q33 := Tropic.checked q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q4) (Tropic.fork q3 1 (fun h => x / y) fun h => y)) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => Tropic.Op.inv q3 y)
                      fun h => x) (Tropic.fork q3 5 (fun h => x - Scale.R.val a) fun h => Scale.R.val a)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))
                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus
                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2))
                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))) (Tropic.Pack.plus (Tropic.Pack.spot
                      (Nat.pow 15 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))))))) 15 rfl rfl
                    have q40 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v G) q4 (x - Scale.R.val a)) (@Iff.refl _) hx
                    have q43 := Tropic.checked q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q4) (Tropic.fork q3 1 (fun h => x / y) fun h => y)) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => Tropic.Op.inv q3 y)
                      fun h => x) (Tropic.fork q3 5 (fun h => x - Scale.R.val a) fun h => Scale.R.val a)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))
                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus
                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0))
                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                      (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))))))) 15 rfl rfl
                    have q45 := fun (q1 : ¬Scale.Mod G (x / y)) => have q14 := (Tropic.Mag.plus _ _ _ _ q13 _ (@Tropic.Mag.ofUnit q3 _ _ _ (@Tropic.Mag.ofMul q3 _ x _ (@Tropic.spot_intro q3 _ 4 x 15 rfl rfl) _ _ q11 _ _
                      (@Tropic.spot_intro q3 _ 1 _ 15 rfl rfl) (@Tropic.Op.divRow q3 x y) (@Tropic.Step.cmp_z q3 _ _ q4 q1))) :); have q15 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 _ _ _ (@Tropic.Mag.ofOne q3 _ _
                      (@Tropic.spot_intro q3 _ 0 q4 15 rfl rfl))) _ q14 :); have q27 := (fun (q24 : Tropic.Good q3 false false x) => have q25 := (Tropic.Step.prod_left q3 x (Tropic.Op.inv q3 y) (x / y) (Tropic.Op.divRow q3 x y) q24 :);
                      (Tropic.Step.cmp_z q3 (Scale.v G) (x / y) q4 q1 q25 :) :); have q35 := (fun (q23 : Tropic.Cmp q3 q17 x (Scale.R.val a)) => have q28 := (Tropic.Mag.weak _ _ _ _ _ _ q19 _ _ (@Tropic.spot_intro q3 _ 0 q4 15 rfl rfl)
                      (@Scale.R.mod G a) (Tropic.Step.cmp_link _ _ _ _ q23 q27) (Tropic.Mag.rootMark q3 (Scale.v G)) :); have q29 := (Tropic.Mag.plus _ _ _ _ q28 _ (@Tropic.Mag.weak q3 _ _ q17 x _ q20 _ _ q19 q23 q27
                      (@Tropic.Mag.twoMark q3 _)) :); have q30 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q3 _ _ _ q4 _ (@Tropic.spot_intro q3 _ 0 q4 15 rfl rfl) y _ q10 (Classical.byContradiction q8) (Tropic.Step.cmp_z _ _ _ _ q5)
                      (@Tropic.Mag.rootMark q3 _)) _ q29 :); have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ q31 _ _ q32 q1 (Tropic.Step.cmp_z _ _ _ _ q5) _ (Tropic.Mag.plus _ _ _ _ q15 _ q30) q33 :); (Tropic.Mag.finish _ _ q34 :) :);
                      have q38 := (fun (q16 : ¬Tropic.Cmp q3 q17 x (x - Scale.R.val a)) => have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q19 q35) (Tropic.Pack.spot
                      (Nat.pow 15 5)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q18 q16) :); (Tropic.Lin.finish q3
                      ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q4) (Tropic.fork q3 1 (fun h => x / y) fun h => y)) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => Tropic.Op.inv q3 y) fun h => x) (Tropic.fork q3 5
                      (fun h => x - Scale.R.val a) fun h => Scale.R.val a)) }) false x false (Tropic.Pack.spot (Nat.pow 15 4)) (@Tropic.spot_intro q3 _ 4 x 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                      (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 5))))
                      (Tropic.Lin.plus _ _ _ _ _ q22 _ q36) 0 (@Tropic.checked q3 _ _ 15 rfl rfl) q27 :) :); have q39 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) q27 :); have q41 := (Tropic.Mag.strong _ _
                      (Scale.v G) _ _ _ q18 _ _ q31 q40 q39 :); have q42 := (Tropic.Mag.plus _ _ _ _ q41 _ (@Tropic.Mag.plus q3 _ _ _ (@Tropic.Mag.weak q3 _ _ _ q4 _ q31 y _ q10 (Classical.byContradiction q8) (Tropic.Step.cmp_z _ _ _ _ q5)
                      (Tropic.Mag.rootMark q3 (Scale.v G))) _ (@Tropic.Mag.weak q3 _ _ q17 x _ q20 _ _ q18 (Classical.byContradiction q38) q27 (@Tropic.Mag.twoMark q3 _))) :); have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ q31 _ _ q32 q1
                      (Tropic.Step.cmp_z _ _ _ _ q5) _ (Tropic.Mag.plus _ _ _ _ q15 _ q42) q43 :); (Tropic.Mag.finish _ _ q44 :)
                    exact Classical.byContradiction q45))

end Shine
