-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Low.Tune

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

variable {G L : Scale}
namespace Tune

variable {t : Tune G L} {A B : G.R} {x y : L.R}

theorem Fix.eq (h : t.Fix A x) (k : t.Fix B y) (e : A = B) : x = y := by
  subst B; unfold Fix at *; (set_option backward.isDefEq.respectTransparency false in
                             have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                             let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                             let q5 := Tropic.Step.two q4
                             let q6 := Tropic.Op.sub q4 (Scale.R.val x) (Scale.R.val y)
                             have q7 := Tropic.Op.subRow q4 (Scale.R.val A) (Scale.R.val x)
                             have q8 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Scale.R.val A - Scale.R.val y) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => q6)) (Tropic.fork q4 4
                               (Tropic.fork q4 3 (fun h => Scale.R.val y) fun h => Scale.R.val x) (Tropic.fork q4 5 (fun h => Scale.R.val A - Scale.R.val x) fun h => Scale.R.val A)) }) 5 (Scale.R.val A - Scale.R.val x) 13 rfl rfl
                             have q9 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Scale.R.val A - Scale.R.val y) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => q6)) (Tropic.fork q4 4
                               (Tropic.fork q4 3 (fun h => Scale.R.val y) fun h => Scale.R.val x) (Tropic.fork q4 5 (fun h => Scale.R.val A - Scale.R.val x) fun h => Scale.R.val A)) }) 4 (Scale.R.val x) 13 rfl rfl
                             have q10 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Scale.R.val A - Scale.R.val y) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => q6)) (Tropic.fork q4 4
                               (Tropic.fork q4 3 (fun h => Scale.R.val y) fun h => Scale.R.val x) (Tropic.fork q4 5 (fun h => Scale.R.val A - Scale.R.val x) fun h => Scale.R.val A)) }) 6 (Scale.R.val A) 13 rfl rfl
                             have q11 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 0 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 3 _ 13 rfl rfl) _ _ q10 (@Tropic.Op.subRow q4 _ _))
                             have q12 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q8 _ _ q9 _ _ q10 q7) _ q11
                             have q13 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 _ q6 _ (@Tropic.spot_intro q4 _ 2 q6 13 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 3 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 4 _ 13 rfl rfl)
                               (@Tropic.Op.subRow q4 _ _)) _ q12
                             have q19 := Iff.refl (¬Scale.Tiny L (Scale.R.val x - Scale.R.val y))
                             have q25 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v L) (Tropic.Step.one q4) (Scale.R.val A - Scale.R.val y)) (@Iff.refl _) k
                             have q26 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Scale.R.val A - Scale.R.val y) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => q6)) (Tropic.fork q4 4
                               (Tropic.fork q4 3 (fun h => Scale.R.val y) fun h => Scale.R.val x) (Tropic.fork q4 5 (fun h => Scale.R.val A - Scale.R.val x) fun h => Scale.R.val A)) }) 1 (Tropic.Step.one q4) 13 rfl rfl
                             have q27 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Scale.R.val A - Scale.R.val y) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => q6)) (Tropic.fork q4 4
                               (Tropic.fork q4 3 (fun h => Scale.R.val y) fun h => Scale.R.val x) (Tropic.fork q4 5 (fun h => Scale.R.val A - Scale.R.val x) fun h => Scale.R.val A)) }) 2 q6 13 rfl rfl
                             have q32 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Scale.R.val A - Scale.R.val y) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => q6)) (Tropic.fork q4 4
                               (Tropic.fork q4 3 (fun h => Scale.R.val y) fun h => Scale.R.val x) (Tropic.fork q4 5 (fun h => Scale.R.val A - Scale.R.val x) fun h => Scale.R.val A)) }) 0 (Scale.R.val A - Scale.R.val y) 13 rfl rfl
                             have q39 := Tropic.checked q4 ({ base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Scale.R.val A - Scale.R.val y) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => q6)) (Tropic.fork q4 4
                               (Tropic.fork q4 3 (fun h => Scale.R.val y) fun h => Scale.R.val x) (Tropic.fork q4 5 (fun h => Scale.R.val A - Scale.R.val x) fun h => Scale.R.val A)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                               (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))
                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))) 13 rfl rfl
                             have q41 := fun (q1 : ¬x = y) => have q17 := (fun (q15 : Tropic.Good q4 false false q6) => have q16 := (Iff.mpr (@RTrop.eq L x y) (@Iff.mpr _ _ (@Tropic.Op.eqSub q4 _ _) q15) :); (q1 q16 :) :); have q21 := (fun
                               (q20 : Scale.R.val x = Scale.R.val y) => q1 (Iff.mpr (@RTrop.eq L x y) q20) :); have q22 := (Iff.mpr (Iff.refl (¬Scale.R.val x = Scale.R.val y)) q21 :); have q24 := (fun (q18 : ¬Tropic.Cmp q4 (Scale.v L)
                               (Tropic.Step.one q4) q6) => @Iff.mp _ (¬¬Grow (Scale.v L) 1 (Scale.R.val x - Scale.R.val y)) q19 (Tropic.Op.impApp _ _ (@Scale.R.gap L x y) q22) (@Iff.mpr _ _ (@Iff.refl _) q18) :);
                               have q28 := (Tropic.Mag.weak _ _ _ _ _ _ q26 _ _ q27 (Classical.byContradiction q24) (Tropic.Step.cmp_z _ _ _ _ q25) (Tropic.Mag.rootMark q4 (Scale.v L)) :); have q31 := (fun (q14 : Tropic.Cmp q4 q5 q6
                               (Scale.R.val A - Scale.R.val x)) => have q29 := (Tropic.Mag.plus _ _ _ _ q28 _ (@Tropic.Mag.weak q4 _ _ q5 q6 _ q27 _ _ q8 q14 q17 (@Tropic.Mag.twoMark q4 _)) :);
                               have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ q8 _ _ (@Tropic.spot_intro q4 _ 1 _ 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h) (Tropic.Step.cmp_link _ _ _ _ q14 q17) _ q29 (@Tropic.checked q4 _ _ 13 rfl rfl) :);
                               (Tropic.Mag.finish _ _ q30 :) :); have q36 := (fun (q2 : ¬Tropic.Cmp q4 q5 q6 (Scale.R.val A - Scale.R.val y)) => have q33 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))
                               (Tropic.Lin.ofSmall _ _ false _ true _ _ q8 q31) (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q32 q2) :); have q34 := (Tropic.Lin.plus _ _ _ _ _
                               (Tropic.Lin.ofZero _ _ false q6 _ q13) _ q33 :); (Tropic.Lin.finish q4 ({ base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Scale.R.val A - Scale.R.val y) (Tropic.fork q4 1 (fun h =>
                                                                                                           Tropic.Step.one q4) fun h => q6)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Scale.R.val y) fun h => Scale.R.val x)
                               (Tropic.fork q4 5 (fun h => Scale.R.val A - Scale.R.val x) fun h => Scale.R.val A)) }) false q6 false (Tropic.Pack.spot (Nat.pow 13 2)) (@Tropic.spot_intro q4 _ 2 q6 13 rfl rfl) (Tropic.Pack.plus
                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus
                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6)))) (Tropic.Pack.swap (Tropic.Pack.plus
                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 13 5))) (Tropic.Pack.spot (Nat.pow 13 0)))) q34 0 (@Tropic.checked q4 _ _ 13 rfl rfl) q17 :) :); have q37 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) q17 :);
                               have q38 := (Tropic.Mag.plus _ _ _ _ q28 _ (@Tropic.Mag.weak q4 _ _ q5 q6 _ q27 _ _ q32 (Classical.byContradiction q36) q17 (@Tropic.Mag.twoMark q4 _)) :);
                               have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _ q32 _ _ q26 q25 q37 _ q38 q39 :); (Tropic.Mag.finish _ _ q40 :)
                             exact Classical.byContradiction q41)
theorem Span.eq (h : t.Span A x) (k : t.Span B y) (e : A = B) : x = y := by
  subst B; unfold Span at *; (set_option backward.isDefEq.respectTransparency false in
                              have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                              let q5 := Tropic.Step.two q4
                              let q6 := Tropic.Op.sub q4 (Scale.R.val x) (Scale.R.val y)
                              let q7 := Scale.R.val t.unit
                              have q8 := Tropic.Op.subRow q4 (Scale.R.val A / q7) (Scale.R.val x)
                              let q9 := Tropic.Step.one q4
                              have q10 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Scale.R.val (A / t.unit) - Scale.R.val y) (Tropic.fork q4 1 (fun h => q9) fun h => q6)) (Tropic.fork q4 4
                                (Tropic.fork q4 3 (fun h => Scale.R.val y) fun h => Scale.R.val x) (Tropic.fork q4 5 (fun h => Scale.R.val (A / t.unit) - Scale.R.val x) fun h => Scale.R.val A / q7)) }) 5 (Scale.R.val
                                (A / t.unit) - Scale.R.val x) 13 rfl rfl
                              have q11 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Scale.R.val (A / t.unit) - Scale.R.val y) (Tropic.fork q4 1 (fun h => q9) fun h => q6)) (Tropic.fork q4 4
                                (Tropic.fork q4 3 (fun h => Scale.R.val y) fun h => Scale.R.val x) (Tropic.fork q4 5 (fun h => Scale.R.val (A / t.unit) - Scale.R.val x) fun h => Scale.R.val A / q7)) }) 4 (Scale.R.val x) 13 rfl rfl
                              have q12 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Scale.R.val (A / t.unit) - Scale.R.val y) (Tropic.fork q4 1 (fun h => q9) fun h => q6)) (Tropic.fork q4 4
                                (Tropic.fork q4 3 (fun h => Scale.R.val y) fun h => Scale.R.val x) (Tropic.fork q4 5 (fun h => Scale.R.val (A / t.unit) - Scale.R.val x) fun h => Scale.R.val A / q7)) }) 6 (Scale.R.val A / q7) 13 rfl rfl
                              have q13 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 0 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 3 _ 13 rfl rfl) _ _ q12 (@Tropic.Op.subRow q4 _ _))
                              have q14 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q10 _ _ q11 _ _ q12 q8) _ q13
                              have q15 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 _ q6 _ (@Tropic.spot_intro q4 _ 2 q6 13 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 3 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 4 _ 13 rfl rfl)
                                (@Tropic.Op.subRow q4 _ _)) _ q14
                              have q21 := Iff.refl (¬Scale.Tiny L (Scale.R.val x - Scale.R.val y))
                              have q28 := Tropic.Step.inv_good q4 q7 (Tropic.Op.inv q4 q7) rfl true true
                              have q29 := Tropic.Step.inv_good q4 q7 (Tropic.Op.inv q4 q7) rfl false false
                              have q32 := fun (q27 : Tropic.Good q4 false false q7) => have q30 := (Iff.mp q28 (Tropic.Step.of_zero _ _ true (Iff.mpr q29 q27)) :);
                                (@Iff.mp (@LT.lt (Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q7) (¬Tropic.Good q4 true true q7) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q7) (Iff.mp (@RTrop.lt G 0 t.unit) (@pos G L t)) q30 :)
                              have q33 := Tropic.Step.cmp_link q4 (Scale.v G) q7 q9 (@Scale.R.mod G t.unit) q32
                              have q34 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Scale.R.val (A / t.unit) - Scale.R.val y) (Tropic.fork q4 1 (fun h => q9) fun h => q6)) (Tropic.fork q4 4
                                (Tropic.fork q4 3 (fun h => Scale.R.val y) fun h => Scale.R.val x) (Tropic.fork q4 5 (fun h => Scale.R.val (A / t.unit) - Scale.R.val x) fun h => Scale.R.val A / q7)) }) 1 q9 13 rfl rfl
                              have q35 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Scale.R.val (A / t.unit) - Scale.R.val y) (Tropic.fork q4 1 (fun h => q9) fun h => q6)) (Tropic.fork q4 4
                                (Tropic.fork q4 3 (fun h => Scale.R.val y) fun h => Scale.R.val x) (Tropic.fork q4 5 (fun h => Scale.R.val (A / t.unit) - Scale.R.val x) fun h => Scale.R.val A / q7)) }) 2 q6 13 rfl rfl
                              have q40 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Scale.R.val (A / t.unit) - Scale.R.val y) (Tropic.fork q4 1 (fun h => q9) fun h => q6)) (Tropic.fork q4 4
                                (Tropic.fork q4 3 (fun h => Scale.R.val y) fun h => Scale.R.val x) (Tropic.fork q4 5 (fun h => Scale.R.val (A / t.unit) - Scale.R.val x) fun h => Scale.R.val A / q7)) }) 0 (Scale.R.val
                                (A / t.unit) - Scale.R.val y) 13 rfl rfl
                              have q46 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v L) q9 (Scale.R.val (A / t.unit) - Scale.R.val y)) (@Iff.refl _) k
                              have q48 := Tropic.checked q4 ({ base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Scale.R.val (A / t.unit) - Scale.R.val y) (Tropic.fork q4 1 (fun h => q9) fun h => q6)) (Tropic.fork q4 4
                                (Tropic.fork q4 3 (fun h => Scale.R.val y) fun h => Scale.R.val x) (Tropic.fork q4 5 (fun h => Scale.R.val (A / t.unit) - Scale.R.val x) fun h => Scale.R.val A / q7)) }) (Tropic.Pack.plus (Tropic.Pack.plus
                                (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))) 13 rfl rfl
                              have q50 := fun (q1 : ¬x = y) => have q19 := (fun (q17 : Tropic.Good q4 false false q6) => have q18 := (Iff.mpr (@RTrop.eq L x y) (@Iff.mpr _ _ (@Tropic.Op.eqSub q4 _ _) q17) :); (q1 q18 :) :); have q23 := (fun
                                (q22 : Scale.R.val x = Scale.R.val y) => q1 (Iff.mpr (@RTrop.eq L x y) q22) :); have q24 := (Iff.mpr (Iff.refl (¬Scale.R.val x = Scale.R.val y)) q23 :); have q26 := (fun (q20 : ¬Tropic.Cmp q4
                                (Scale.v L) q9 q6) => @Iff.mp _ (¬¬Grow (Scale.v L) 1 (Scale.R.val x - Scale.R.val y)) q21 (Tropic.Op.impApp _ _ (@Scale.R.gap L x y) q24) (@Iff.mpr _ _ (@Iff.refl _) q20) :);
                                have q36 := (Tropic.Mag.weak _ _ _ _ _ _ q34 _ _ q35 (Classical.byContradiction q26) q33 (Tropic.Mag.rootMark q4 (Scale.v L)) :); have q39 := (fun (q16 : Tropic.Cmp q4 q5 q6 (Scale.R.val
                                (A / t.unit) - Scale.R.val x)) => have q37 := (Tropic.Mag.plus _ _ _ _ q36 _ (@Tropic.Mag.weak q4 _ _ q5 q6 _ q35 _ _ q10 q16 q19 (@Tropic.Mag.twoMark q4 _)) :);
                                have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ (@Tropic.spot_intro q4 _ 1 q9 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h) (Tropic.Step.cmp_link _ _ _ _ q16 q19) _ q37
                                (@Tropic.checked q4 _ _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q38 :) :); have q44 := (fun (q2 : ¬Tropic.Cmp q4 q5 q6 (Scale.R.val (A / t.unit) - Scale.R.val y)) => have q41 := (Tropic.Lin.plus _ _ _ _
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q10 q39) (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q40 q2) :);
                                have q42 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q6 _ q15) _ q41 :); (Tropic.Lin.finish q4
                                ({ base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Scale.R.val (A / t.unit) - Scale.R.val y) (Tropic.fork q4 1 (fun h => q9) fun h => q6)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h =>
                                Scale.R.val y) fun h => Scale.R.val x) (Tropic.fork q4 5 (fun h => Scale.R.val (A / t.unit) - Scale.R.val x) fun h => Scale.R.val A / q7)) }) false q6 false (Tropic.Pack.spot (Nat.pow 13 2))
                                (@Tropic.spot_intro q4 _ 2 q6 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap
                                (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                (Nat.pow 13 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6)))))))
                                (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.spot (Nat.pow 13 0)))) q42 0 (@Tropic.checked q4 _ _ 13 rfl rfl) q19 :) :); have q45 := (Tropic.Step.cmp_link _ _ _ _
                                (Classical.byContradiction q44) q19 :); have q47 := (Tropic.Mag.plus _ _ _ _ q36 _ (@Tropic.Mag.weak q4 _ _ q5 q6 _ q35 _ _ q40 (Classical.byContradiction q44) q19 (@Tropic.Mag.twoMark q4 _)) :);
                                have q49 := (Tropic.Mag.forceOut _ _ _ _ _ _ q40 _ _ q34 q46 q45 _ q47 q48 :); (Tropic.Mag.finish _ _ q49 :)
                              exact Classical.byContradiction q50)

theorem Fix.le (h : t.Fix A x) (k : t.Fix B y) (e : A ≤ B) : x ≤ y := by
  unfold Fix at *
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Tropic.Op.sub q4 (Scale.R.val x) (Scale.R.val y)
   have q6 := Tropic.Op.subRow q4 (Scale.R.val x) (Scale.R.val y)
   have q7 := Tropic.spot_intro q4 ({ base := 17, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val B - Scale.R.val y) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q5) fun h => Scale.R.val y))
                                        (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Scale.R.val x) fun h => Scale.R.val A - Scale.R.val x) (Tropic.fork q4 6 (fun h => Scale.R.val A) (Tropic.fork q4 7 (fun h => Scale.R.val B) fun h =>
     Tropic.Op.sub q4 (Scale.R.val A) (Scale.R.val B)))) }) 2 q5 17 rfl rfl
   have q8 := Tropic.spot_intro q4 ({ base := 17, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val B - Scale.R.val y) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q5) fun h => Scale.R.val y))
                                        (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Scale.R.val x) fun h => Scale.R.val A - Scale.R.val x) (Tropic.fork q4 6 (fun h => Scale.R.val A) (Tropic.fork q4 7 (fun h => Scale.R.val B) fun h =>
     Tropic.Op.sub q4 (Scale.R.val A) (Scale.R.val B)))) }) 3 (Scale.R.val y) 17 rfl rfl
   have q9 := Tropic.spot_intro q4 ({ base := 17, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val B - Scale.R.val y) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q5) fun h => Scale.R.val y))
                                        (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Scale.R.val x) fun h => Scale.R.val A - Scale.R.val x) (Tropic.fork q4 6 (fun h => Scale.R.val A) (Tropic.fork q4 7 (fun h => Scale.R.val B) fun h =>
     Tropic.Op.sub q4 (Scale.R.val A) (Scale.R.val B)))) }) 4 (Scale.R.val x) 17 rfl rfl
   have q10 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q7 _ _ q8 _ _ q9 q6)
   have q11 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 5 _ 17 rfl rfl) _ _ q9 _ _ (@Tropic.spot_intro q4 _ 6 _ 17 rfl rfl) (@Tropic.Op.subRow q4 _ _))
   have q12 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q10 _ q11) _ (@Tropic.Lin.rzPlus q4 _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 0 _ 17 rfl rfl) _ _ q8 _ _ (@Tropic.spot_intro q4 _ 7 _ 17 rfl rfl)
     (@Tropic.Op.subRow q4 _ _)) _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 8 _ 17 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 7 _ 17 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 6 _ 17 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
   have q15 := Tropic.Op.leSub q4 (Scale.R.val x) (Scale.R.val y)
   let q18 := Tropic.Step.two q4
   have q21 := Iff.refl (¬Scale.Tiny L (Scale.R.val x - Scale.R.val y))
   have q29 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v L) (Tropic.Step.one q4) (Scale.R.val B - Scale.R.val y)) (@Iff.refl _) k
   have q32 := Tropic.spot_intro q4 ({ base := 17, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val B - Scale.R.val y) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q5) fun h => Scale.R.val y))
                                         (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Scale.R.val x) fun h => Scale.R.val A - Scale.R.val x) (Tropic.fork q4 6 (fun h => Scale.R.val A) (Tropic.fork q4 7 (fun h => Scale.R.val B) fun h =>
     Tropic.Op.sub q4 (Scale.R.val A) (Scale.R.val B)))) }) 5 (Scale.R.val A - Scale.R.val x) 17 rfl rfl
   have q33 := Tropic.spot_intro q4 ({ base := 17, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val B - Scale.R.val y) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q5) fun h => Scale.R.val y))
                                         (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Scale.R.val x) fun h => Scale.R.val A - Scale.R.val x) (Tropic.fork q4 6 (fun h => Scale.R.val A) (Tropic.fork q4 7 (fun h => Scale.R.val B) fun h =>
     Tropic.Op.sub q4 (Scale.R.val A) (Scale.R.val B)))) }) 1 (Tropic.Step.one q4) 17 rfl rfl
   have q34 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v L) (Tropic.Step.one q4) (Scale.R.val A - Scale.R.val x)) (@Iff.refl _) h
   have q35 := Tropic.checked q4 ({ base := 17, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val B - Scale.R.val y) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q5) fun h => Scale.R.val y))
                                      (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Scale.R.val x) fun h => Scale.R.val A - Scale.R.val x) (Tropic.fork q4 6 (fun h => Scale.R.val A) (Tropic.fork q4 7 (fun h => Scale.R.val B) fun h =>
     Tropic.Op.sub q4 (Scale.R.val A) (Scale.R.val B)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 17 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))) 17 rfl rfl
   have q39 := Tropic.spot_intro q4 ({ base := 17, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val B - Scale.R.val y) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q5) fun h => Scale.R.val y))
                                         (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Scale.R.val x) fun h => Scale.R.val A - Scale.R.val x) (Tropic.fork q4 6 (fun h => Scale.R.val A) (Tropic.fork q4 7 (fun h => Scale.R.val B) fun h =>
     Tropic.Op.sub q4 (Scale.R.val A) (Scale.R.val B)))) }) 8 (Tropic.Op.sub q4 (Scale.R.val A) (Scale.R.val B)) 17 rfl rfl
   have q40 := Tropic.Op.leSub q4 (Scale.R.val A) (Scale.R.val B)
   have q41 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (Scale.R.val A) (Scale.R.val B))) q40 (Iff.mp (@RTrop.le G A B) e)
   have q42 := Tropic.spot_intro q4 ({ base := 17, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val B - Scale.R.val y) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q5) fun h => Scale.R.val y))
                                         (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Scale.R.val x) fun h => Scale.R.val A - Scale.R.val x) (Tropic.fork q4 6 (fun h => Scale.R.val A) (Tropic.fork q4 7 (fun h => Scale.R.val B) fun h =>
     Tropic.Op.sub q4 (Scale.R.val A) (Scale.R.val B)))) }) 0 (Scale.R.val B - Scale.R.val y) 17 rfl rfl
   have q51 := Tropic.checked q4 ({ base := 17, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val B - Scale.R.val y) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q5) fun h => Scale.R.val y))
                                      (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Scale.R.val x) fun h => Scale.R.val A - Scale.R.val x) (Tropic.fork q4 6 (fun h => Scale.R.val A) (Tropic.fork q4 7 (fun h => Scale.R.val B) fun h =>
     Tropic.Op.sub q4 (Scale.R.val A) (Scale.R.val B)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 17 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))) 17 rfl rfl
   have q53 := fun (q1 : ¬x ≤ y) => have q17 := (fun (q14 : Tropic.Good q4 false false q5) => have q16 := (@Iff.mpr _ (Tropic.Good q4 true true q5) q15 (Tropic.Step.of_zero _ _ true q14) :); (q1 (Iff.mpr (@RTrop.le L x y) q16) :) :);
     have q25 := (fun (q22 : Scale.R.val x = Scale.R.val y) => have q23 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ _) q22) :); have q24 := (Iff.mpr (@RTrop.le L x y) (@Iff.mpr _
     (Tropic.Good q4 true true q5) q15 q23) :); (q1 q24 :) :); have q26 := (Iff.mpr (Iff.refl (¬Scale.R.val x = Scale.R.val y)) q25 :); have q28 := (fun (q20 : ¬Tropic.Cmp q4 (Scale.v L) (Tropic.Step.one q4) q5) => @Iff.mp _ (¬¬Grow
     (Scale.v L) 1 (Scale.R.val x - Scale.R.val y)) q21 (Tropic.Op.impApp _ _ (@Scale.R.gap L x y) q26) (@Iff.mpr _ _ (@Iff.refl _) q20) :); have q30 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 1 _ 17 rfl rfl) _ _ q7
     (Classical.byContradiction q28) (Tropic.Step.cmp_z _ _ _ _ q29) (Tropic.Mag.rootMark q4 (Scale.v L)) :); have q37 := (fun (q13 : Tropic.Promo q4 false q5 (Scale.R.val A - Scale.R.val x)) => have q19 := (Tropic.Step.cmp_link _ q18 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q13) q17 :); have q31 := (Tropic.Mag.plus _ _ _ _ q30 _ (@Tropic.Mag.weak q4 _ _ q18 q5 _ q7 _ _ (@Tropic.spot_intro q4 _ 5 _ 17 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q13) q17
     (@Tropic.Mag.twoMark q4 _)) :); have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ q32 _ _ q33 q34 q19 _ q31 q35 :); (Tropic.Mag.finish _ _ q36 :) :); have q38 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q12)
     (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q32 q37) :); have q46 := (fun (q44 : Tropic.Good q4 true true q5) => q1 (Iff.mpr (@RTrop.le L x y) (@Iff.mpr _ _ q15 q44)) :); have q48 := (fun
     (q2 : ¬Tropic.Promo q4 true q5 (Scale.R.val B - Scale.R.val y)) => have q43 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q42 q2) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 8))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q39 q41) :); (Tropic.Lin.finish q4 ({ base := 17, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val B - Scale.R.val y) fun h => Tropic.Step.one q4)
                                                                                                (Tropic.fork q4 2 (fun h => q5) fun h => Scale.R.val y)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Scale.R.val x) fun h =>
     Scale.R.val A - Scale.R.val x) (Tropic.fork q4 6 (fun h => Scale.R.val A) (Tropic.fork q4 7 (fun h => Scale.R.val B) fun h => Tropic.Op.sub q4 (Scale.R.val A) (Scale.R.val B)))) }) true q5 true (Tropic.Pack.spot (Nat.pow 17 2))
     (@Tropic.spot_intro q4 _ 2 q5 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot
     (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))))) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))))) (Tropic.Lin.plus _ _ _ _ _ q38 _ q43) 0 (@Tropic.checked q4 _ _ 17 rfl rfl) q46 :) :); have q49 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q48) :);
     have q50 := (Tropic.Mag.plus _ _ _ _ q30 _ (@Tropic.Mag.weak q4 _ _ q18 q5 _ q7 _ _ q42 q49 q17 (@Tropic.Mag.twoMark q4 _)) :); have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _ q42 _ _ q33 q29
     (Tropic.Step.cmp_link _ q18 _ _ q49 q17) _ q50 q51 :); (Tropic.Mag.finish _ _ q52 :)
   exact Classical.byContradiction q53)
theorem Span.le (h : t.Span A x) (k : t.Span B y) (e : A ≤ B) : x ≤ y :=
  Fix.le (t := t) h k (by gcongr; exact t.pos.le)

theorem fix0 (t : Tune G L) : t.Fix 0 0 := by unfold Fix; (set_option backward.isDefEq.respectTransparency false in
                                                           have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                           let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                           have q4 := Tropic.Op.subRow q3 (Tropic.Step.zero q3) (Tropic.Step.zero q3)
                                                           have q5 := Tropic.spot_intro q3 (@Tropic.Basis.mk q3 (nat_lit 5) (@Tropic.fork q3 (nat_lit 0) (fun (h : ℕ) => @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _
                                                             (@Scale.R.val G 0) (@Scale.R.val L 0)) (fun h => Tropic.Step.zero q3))) 0 (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (@Scale.R.val G 0)
                                                             (@Scale.R.val L 0)) 5 rfl rfl
                                                           have q6 := Tropic.spot_intro q3 (@Tropic.Basis.mk q3 (nat_lit 5) (@Tropic.fork q3 (nat_lit 0) (fun (h : ℕ) => @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _
                                                             (@Scale.R.val G 0) (@Scale.R.val L 0)) (fun h => Tropic.Step.zero q3))) 1 (Tropic.Step.zero q3) 5 rfl rfl
                                                           have q7 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q6 q4)
                                                           have q8 := Tropic.Lin.ofZero _ _ false (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (@Scale.R.val L 0)) _ q7
                                                           let q10 := Tropic.Step.one q3
                                                           have q14 := fun (q12 : Tropic.Good q3 false false q10) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q12)
                                                           have q17 := fun (q1 : @Not (@AlmostEq (Obj.El (fixed ℝ)) _ _ (Scale.v L) (@Scale.R.val G 0) (@Scale.R.val L 0))) => have q11 := (fun (q9 : @Not (@Tropic.Cmp q3 (Scale.v L) q10
                                                             (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (@Scale.R.val L 0)))) => q1 (@Iff.mpr _ _ (@Iff.refl _) q9) :);
                                                             have q15 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q11) q14 :);
                                                             (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl) _ q8 0 (@Tropic.checked q3 _ _ 5 rfl rfl) q15 :)
                                                           exact Classical.byContradiction q17)
theorem fix1 (t : Tune G L) : t.Fix 1 1 := by unfold Fix; (set_option backward.isDefEq.respectTransparency false in
                                                           have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                           let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                           let q4 := Tropic.Step.one q3
                                                           have q5 := Tropic.spot_intro q3 (@Tropic.Basis.mk q3 (nat_lit 5) (@Tropic.fork q3 (nat_lit 0) (fun (h : ℕ) => @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _
                                                             (@Scale.R.val G 1) (@Scale.R.val L 1)) (fun h => q4))) 0 (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (@Scale.R.val G 1) (@Scale.R.val L 1)) 5 rfl rfl
                                                           have q6 := Tropic.spot_intro q3 (@Tropic.Basis.mk q3 (nat_lit 5) (@Tropic.fork q3 (nat_lit 0) (fun (h : ℕ) => @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _
                                                             (@Scale.R.val G 1) (@Scale.R.val L 1)) (fun h => q4))) 1 q4 5 rfl rfl
                                                           have q7 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q6 (Tropic.Op.subRow q3 q4 q4)
                                                           have q8 := Tropic.Lin.ofZero _ _ false (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (@Scale.R.val G 1) (@Scale.R.val L 1)) _ (Tropic.Lin.rzNeg _ _ _ q7)
                                                           have q13 := fun (q11 : Tropic.Good q3 false false q4) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q11)
                                                           have q16 := fun (q1 : @Not (@AlmostEq (Obj.El (fixed ℝ)) _ _ (Scale.v L) (@Scale.R.val G 1) (@Scale.R.val L 1))) => have q10 := (fun (q9 : @Not (@Tropic.Cmp q3 (Scale.v L) q4
                                                             (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (@Scale.R.val G 1) (@Scale.R.val L 1)))) => q1 (@Iff.mpr _ _ (@Iff.refl _) q9) :);
                                                             have q14 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q10) q13 :);
                                                             (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl) _ q8 0 (@Tropic.checked q3 _ _ 5 rfl rfl) q14 :)
                                                           exact Classical.byContradiction q16)
theorem fix2 (t : Tune G L) : t.Fix 2 2 := by unfold Fix; (set_option backward.isDefEq.respectTransparency false in
                                                           have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                           have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                           let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                           have q5 := Tropic.spot_intro q4 (@Tropic.Basis.mk q4 (nat_lit 5) (@Tropic.fork q4 (nat_lit 0) (fun (h : ℕ) => @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _
                                                             (@Scale.R.val G 2) (@Scale.R.val L 2)) (fun h => 2))) 0 (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) (@Scale.R.val L 2)) 5 rfl rfl
                                                           have q6 := Tropic.spot_intro q4 (@Tropic.Basis.mk q4 (nat_lit 5) (@Tropic.fork q4 (nat_lit 0) (fun (h : ℕ) => @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _
                                                             (@Scale.R.val G 2) (@Scale.R.val L 2)) (fun h => 2))) 1 2 5 rfl rfl
                                                           have q7 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q6 (Tropic.Op.subRow q4 2 2)
                                                           have q8 := Tropic.Lin.ofZero _ _ false (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) (@Scale.R.val L 2)) _ (Tropic.Lin.rzNeg _ _ _ q7)
                                                           let q10 := Tropic.Step.one q4
                                                           have q14 := fun (q12 : Tropic.Good q4 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q4 2) (Tropic.Step.of_zero _ _ true q12)
                                                           have q15 := Tropic.Step.cmp_link q4 (Scale.v G) 2 q10 (@Scale.R.mod G 2) q14
                                                           have q18 := fun (q1 : @Not (@AlmostEq (Obj.El (fixed ℝ)) _ _ (Scale.v L) (@Scale.R.val G 2) (@Scale.R.val L 2))) => have q11 := (fun (q9 : @Not (@Tropic.Cmp q4 (Scale.v L) q10
                                                             (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) (@Scale.R.val L 2)))) => q1 (@Iff.mpr _ _ (@Iff.refl _) q9) :);
                                                             have q16 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q11) q15 :);
                                                             (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl) _ q8 0 (@Tropic.checked q4 _ _ 5 rfl rfl) q16 :)
                                                           exact Classical.byContradiction q18)
theorem fix3 (t : Tune G L) : t.Fix 3 3 := by unfold Fix; (set_option backward.isDefEq.respectTransparency false in
                                                           have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                                                           have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                           let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                           have q5 := Tropic.spot_intro q4 (@Tropic.Basis.mk q4 (nat_lit 5) (@Tropic.fork q4 (nat_lit 0) (fun (h : ℕ) => @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _
                                                             (@Scale.R.val G 3) (@Scale.R.val L 3)) (fun h => 3))) 0 (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (@Scale.R.val G 3) (@Scale.R.val L 3)) 5 rfl rfl
                                                           have q6 := Tropic.spot_intro q4 (@Tropic.Basis.mk q4 (nat_lit 5) (@Tropic.fork q4 (nat_lit 0) (fun (h : ℕ) => @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _
                                                             (@Scale.R.val G 3) (@Scale.R.val L 3)) (fun h => 3))) 1 3 5 rfl rfl
                                                           have q7 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q6 (Tropic.Op.subRow q4 3 3)
                                                           have q8 := Tropic.Lin.ofZero _ _ false (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (@Scale.R.val G 3) (@Scale.R.val L 3)) _ (Tropic.Lin.rzNeg _ _ _ q7)
                                                           let q10 := Tropic.Step.one q4
                                                           have q14 := fun (q12 : Tropic.Good q4 false false 3) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q4 3) (Tropic.Step.of_zero _ _ true q12)
                                                           have q15 := Tropic.Step.cmp_link q4 (Scale.v G) 3 q10 (@Scale.R.mod G 3) q14
                                                           have q18 := fun (q1 : @Not (@AlmostEq (Obj.El (fixed ℝ)) _ _ (Scale.v L) (@Scale.R.val G 3) (@Scale.R.val L 3))) => have q11 := (fun (q9 : @Not (@Tropic.Cmp q4 (Scale.v L) q10
                                                             (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (@Scale.R.val G 3) (@Scale.R.val L 3)))) => q1 (@Iff.mpr _ _ (@Iff.refl _) q9) :);
                                                             have q16 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q11) q15 :);
                                                             (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl) _ q8 0 (@Tropic.checked q4 _ _ 5 rfl rfl) q16 :)
                                                           exact Classical.byContradiction q18)

theorem Fix.add (h : t.Fix A x) (k : t.Fix B y) :
    t.Fix (A+B) (x+y) := by
  unfold Fix at *
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Tropic.Step.two q4
   let q6 := Scale.R.val (A + B) - Scale.R.val (x + y)
   have q7 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val B - Scale.R.val y) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q6) (Tropic.fork q4 3 (fun h =>
                                        Scale.R.val A) fun h => Scale.R.val B))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Scale.R.val A + Scale.R.val B) fun h => Scale.R.val x) (Tropic.fork q4 7 (fun h => Scale.R.val y)
     (Tropic.fork q4 8 (fun h => Scale.R.val x + Scale.R.val y) fun h => Scale.R.val A - Scale.R.val x))) }) 3 (Scale.R.val A) 19 rfl rfl
   have q8 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val B - Scale.R.val y) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q6) (Tropic.fork q4 3 (fun h =>
                                        Scale.R.val A) fun h => Scale.R.val B))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Scale.R.val A + Scale.R.val B) fun h => Scale.R.val x) (Tropic.fork q4 7 (fun h => Scale.R.val y)
     (Tropic.fork q4 8 (fun h => Scale.R.val x + Scale.R.val y) fun h => Scale.R.val A - Scale.R.val x))) }) 4 (Scale.R.val B) 19 rfl rfl
   have q9 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val B - Scale.R.val y) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q6) (Tropic.fork q4 3 (fun h =>
                                        Scale.R.val A) fun h => Scale.R.val B))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Scale.R.val A + Scale.R.val B) fun h => Scale.R.val x) (Tropic.fork q4 7 (fun h => Scale.R.val y)
     (Tropic.fork q4 8 (fun h => Scale.R.val x + Scale.R.val y) fun h => Scale.R.val A - Scale.R.val x))) }) 5 (Scale.R.val A + Scale.R.val B) 19 rfl rfl
   have q10 := Tropic.Lin.radd _ _ _ _ q7 _ _ q8 _ _ q9 (@Eq.refl (Hy ℝ) (Scale.R.val A + Scale.R.val B))
   have q11 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val B - Scale.R.val y) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q6) (Tropic.fork q4 3 (fun h =>
                                         Scale.R.val A) fun h => Scale.R.val B))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Scale.R.val A + Scale.R.val B) fun h => Scale.R.val x) (Tropic.fork q4 7 (fun h => Scale.R.val y)
     (Tropic.fork q4 8 (fun h => Scale.R.val x + Scale.R.val y) fun h => Scale.R.val A - Scale.R.val x))) }) 6 (Scale.R.val x) 19 rfl rfl
   have q12 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val B - Scale.R.val y) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q6) (Tropic.fork q4 3 (fun h =>
                                         Scale.R.val A) fun h => Scale.R.val B))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Scale.R.val A + Scale.R.val B) fun h => Scale.R.val x) (Tropic.fork q4 7 (fun h => Scale.R.val y)
     (Tropic.fork q4 8 (fun h => Scale.R.val x + Scale.R.val y) fun h => Scale.R.val A - Scale.R.val x))) }) 7 (Scale.R.val y) 19 rfl rfl
   have q13 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val B - Scale.R.val y) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q6) (Tropic.fork q4 3 (fun h =>
                                         Scale.R.val A) fun h => Scale.R.val B))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Scale.R.val A + Scale.R.val B) fun h => Scale.R.val x) (Tropic.fork q4 7 (fun h => Scale.R.val y)
     (Tropic.fork q4 8 (fun h => Scale.R.val x + Scale.R.val y) fun h => Scale.R.val A - Scale.R.val x))) }) 8 (Scale.R.val x + Scale.R.val y) 19 rfl rfl
   have q14 := Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q13 (@Eq.refl (Hy ℝ) (Scale.R.val x + Scale.R.val y))
   have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q10) _ q14
   have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 9 _ 19 rfl rfl) _ _ q11 _ _ q7 (@Tropic.Op.subRow q4 _ _))) _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ _ _
     (@Tropic.spot_intro q4 _ 0 _ 19 rfl rfl) _ _ q12 _ _ q8 (@Tropic.Op.subRow q4 _ _)))
   have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 _ q6 _ (@Tropic.spot_intro q4 _ 2 q6 19 rfl rfl) _ _ q13 _ _ q9 (@Tropic.Op.subRow q4 _ _)) _ q16
   have q18 := Tropic.Lin.ofZero _ _ false q6 _ (Tropic.Lin.rzPlus _ _ _ q15 _ q17)
   have q22 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v L) (Tropic.Step.one q4) (Scale.R.val B - Scale.R.val y)) (@Iff.refl _) k
   have q24 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val B - Scale.R.val y) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q6) (Tropic.fork q4 3 (fun h =>
                                         Scale.R.val A) fun h => Scale.R.val B))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Scale.R.val A + Scale.R.val B) fun h => Scale.R.val x) (Tropic.fork q4 7 (fun h => Scale.R.val y)
     (Tropic.fork q4 8 (fun h => Scale.R.val x + Scale.R.val y) fun h => Scale.R.val A - Scale.R.val x))) }) 9 (Scale.R.val A - Scale.R.val x) 19 rfl rfl
   have q25 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val B - Scale.R.val y) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q6) (Tropic.fork q4 3 (fun h =>
                                         Scale.R.val A) fun h => Scale.R.val B))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Scale.R.val A + Scale.R.val B) fun h => Scale.R.val x) (Tropic.fork q4 7 (fun h => Scale.R.val y)
     (Tropic.fork q4 8 (fun h => Scale.R.val x + Scale.R.val y) fun h => Scale.R.val A - Scale.R.val x))) }) 1 (Tropic.Step.one q4) 19 rfl rfl
   have q26 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v L) (Tropic.Step.one q4) (Scale.R.val A - Scale.R.val x)) (@Iff.refl _) h
   have q28 := Tropic.checked q4 ({ base := 19, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val B - Scale.R.val y) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q6) (Tropic.fork q4 3 (fun h =>
                                      Scale.R.val A) fun h => Scale.R.val B))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Scale.R.val A + Scale.R.val B) fun h => Scale.R.val x) (Tropic.fork q4 7 (fun h => Scale.R.val y) (Tropic.fork q4 8
     (fun h => Scale.R.val x + Scale.R.val y) fun h => Scale.R.val A - Scale.R.val x))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) 19 rfl rfl
   have q31 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val B - Scale.R.val y) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q6) (Tropic.fork q4 3 (fun h =>
                                         Scale.R.val A) fun h => Scale.R.val B))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Scale.R.val A + Scale.R.val B) fun h => Scale.R.val x) (Tropic.fork q4 7 (fun h => Scale.R.val y)
     (Tropic.fork q4 8 (fun h => Scale.R.val x + Scale.R.val y) fun h => Scale.R.val A - Scale.R.val x))) }) 0 (Scale.R.val B - Scale.R.val y) 19 rfl rfl
   have q37 := Tropic.checked q4 ({ base := 19, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val B - Scale.R.val y) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q6) (Tropic.fork q4 3 (fun h =>
                                      Scale.R.val A) fun h => Scale.R.val B))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Scale.R.val A + Scale.R.val B) fun h => Scale.R.val x) (Tropic.fork q4 7 (fun h => Scale.R.val y) (Tropic.fork q4 8
     (fun h => Scale.R.val x + Scale.R.val y) fun h => Scale.R.val A - Scale.R.val x))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) 19 rfl rfl
   have q39 := fun (q1 : ¬AlmostEq (Scale.v L) (Scale.R.val (A + B)) (Scale.R.val (x + y))) => have q21 := (fun (q20 : ¬Tropic.Cmp q4 (Scale.v L) (Tropic.Step.one q4) q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q20) :);
     have q23 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q21) (Tropic.Step.cmp_z _ _ _ _ q22) :); have q30 := (fun (q19 : Tropic.Cmp q4 q5 q6 (Scale.R.val A - Scale.R.val x)) => have q27 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.weak q4 _ _ _ _ _ q25 q6 _ (@Tropic.spot_intro q4 _ 2 q6 19 rfl rfl) (Classical.byContradiction q21) (Tropic.Step.cmp_z _ _ _ _ q22) (@Tropic.Mag.rootMark q4 _)) _ (@Tropic.Mag.weak q4 _ _ q5 q6 _
     (@Tropic.spot_intro q4 _ 2 q6 19 rfl rfl) _ _ q24 q19 q23 (@Tropic.Mag.twoMark q4 _)) :); have q29 := (Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ q25 q26 (Tropic.Step.cmp_link _ _ _ _ q19 q23) _ q27 q28 :);
     (Tropic.Mag.finish _ _ q29 :) :); have q34 := (fun (q2 : ¬Tropic.Cmp q4 q5 q6 (Scale.R.val B - Scale.R.val y)) => have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q24 q30)
     (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q31 q2) :); (Tropic.Lin.finish q4
     ({ base := 19, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val B - Scale.R.val y) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q6) (Tropic.fork q4 3 (fun h => Scale.R.val A) fun h =>
          Scale.R.val B))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Scale.R.val A + Scale.R.val B) fun h => Scale.R.val x) (Tropic.fork q4 7 (fun h => Scale.R.val y) (Tropic.fork q4 8 (fun h => Scale.R.val x + Scale.R.val y) fun h =>
     Scale.R.val A - Scale.R.val x))) }) false q6 false (Tropic.Pack.spot (Nat.pow 19 2)) (@Tropic.spot_intro q4 _ 2 q6 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 7)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 0))))
     (Tropic.Lin.plus _ _ _ _ _ q18 _ q32) 0 (@Tropic.checked q4 _ _ 19 rfl rfl) q23 :) :); have q35 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) q23 :); have q36 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.weak q4 _ _ _ _ _ q25 q6 _ (@Tropic.spot_intro q4 _ 2 q6 19 rfl rfl) (Classical.byContradiction q21) (Tropic.Step.cmp_z _ _ _ _ q22) (@Tropic.Mag.rootMark q4 _)) _ (@Tropic.Mag.weak q4 _ _ q5 q6 _
     (@Tropic.spot_intro q4 _ 2 q6 19 rfl rfl) _ _ q31 (Classical.byContradiction q34) q23 (@Tropic.Mag.twoMark q4 _)) :); have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _ q31 _ _ q25 q22 q35 _ q36 q37 :); (Tropic.Mag.finish _ _ q38 :)
   exact Classical.byContradiction q39)

theorem Fix.sub (h : t.Fix A x) (k : t.Fix B y) :
    t.Fix (A-B) (x-y) := by
  unfold Fix at *
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Tropic.Step.two q4
   let q6 := Scale.R.val (A - B) - Scale.R.val (x - y)
   have q7 := Tropic.Op.subRow q4 (Scale.R.val A) (Scale.R.val B)
   have q8 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val B - Scale.R.val y) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q6) (Tropic.fork q4 3 (fun h =>
                                        Scale.R.val A - Scale.R.val B) fun h => Scale.R.val B))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Scale.R.val A) fun h => Scale.R.val x - Scale.R.val y) (Tropic.fork q4 7 (fun h => Scale.R.val y)
     (Tropic.fork q4 8 (fun h => Scale.R.val x) fun h => Scale.R.val A - Scale.R.val x))) }) 3 (Scale.R.val A - Scale.R.val B) 19 rfl rfl
   have q9 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val B - Scale.R.val y) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q6) (Tropic.fork q4 3 (fun h =>
                                        Scale.R.val A - Scale.R.val B) fun h => Scale.R.val B))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Scale.R.val A) fun h => Scale.R.val x - Scale.R.val y) (Tropic.fork q4 7 (fun h => Scale.R.val y)
     (Tropic.fork q4 8 (fun h => Scale.R.val x) fun h => Scale.R.val A - Scale.R.val x))) }) 4 (Scale.R.val B) 19 rfl rfl
   have q10 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val B - Scale.R.val y) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q6) (Tropic.fork q4 3 (fun h =>
                                         Scale.R.val A - Scale.R.val B) fun h => Scale.R.val B))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Scale.R.val A) fun h => Scale.R.val x - Scale.R.val y) (Tropic.fork q4 7 (fun h =>
     Scale.R.val y) (Tropic.fork q4 8 (fun h => Scale.R.val x) fun h => Scale.R.val A - Scale.R.val x))) }) 5 (Scale.R.val A) 19 rfl rfl
   have q11 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q8 _ _ q9 _ _ q10 q7)
   have q12 := Tropic.Op.subRow q4 (Scale.R.val x) (Scale.R.val y)
   have q13 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val B - Scale.R.val y) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q6) (Tropic.fork q4 3 (fun h =>
                                         Scale.R.val A - Scale.R.val B) fun h => Scale.R.val B))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Scale.R.val A) fun h => Scale.R.val x - Scale.R.val y) (Tropic.fork q4 7 (fun h =>
     Scale.R.val y) (Tropic.fork q4 8 (fun h => Scale.R.val x) fun h => Scale.R.val A - Scale.R.val x))) }) 6 (Scale.R.val x - Scale.R.val y) 19 rfl rfl
   have q14 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val B - Scale.R.val y) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q6) (Tropic.fork q4 3 (fun h =>
                                         Scale.R.val A - Scale.R.val B) fun h => Scale.R.val B))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Scale.R.val A) fun h => Scale.R.val x - Scale.R.val y) (Tropic.fork q4 7 (fun h =>
     Scale.R.val y) (Tropic.fork q4 8 (fun h => Scale.R.val x) fun h => Scale.R.val A - Scale.R.val x))) }) 7 (Scale.R.val y) 19 rfl rfl
   have q15 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val B - Scale.R.val y) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q6) (Tropic.fork q4 3 (fun h =>
                                         Scale.R.val A - Scale.R.val B) fun h => Scale.R.val B))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Scale.R.val A) fun h => Scale.R.val x - Scale.R.val y) (Tropic.fork q4 7 (fun h =>
     Scale.R.val y) (Tropic.fork q4 8 (fun h => Scale.R.val x) fun h => Scale.R.val A - Scale.R.val x))) }) 8 (Scale.R.val x) 19 rfl rfl
   have q16 := Tropic.Lin.rzPlus _ _ _ q11 _ (Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ q15 q12)
   have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 9 _ 19 rfl rfl) _ _ q15 _ _ q10 (@Tropic.Op.subRow q4 _ _)) _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ _ _
     (@Tropic.spot_intro q4 _ 0 _ 19 rfl rfl) _ _ q14 _ _ q9 (@Tropic.Op.subRow q4 _ _)))
   have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ q6 _ (@Tropic.spot_intro q4 _ 2 q6 19 rfl rfl) _ _ q13 _ _ q8 (@Tropic.Op.subRow q4 _ _))) _ q17
   have q19 := Tropic.Lin.ofZero _ _ false q6 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q18)
   have q23 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v L) (Tropic.Step.one q4) (Scale.R.val B - Scale.R.val y)) (@Iff.refl _) k
   have q25 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val B - Scale.R.val y) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q6) (Tropic.fork q4 3 (fun h =>
                                         Scale.R.val A - Scale.R.val B) fun h => Scale.R.val B))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Scale.R.val A) fun h => Scale.R.val x - Scale.R.val y) (Tropic.fork q4 7 (fun h =>
     Scale.R.val y) (Tropic.fork q4 8 (fun h => Scale.R.val x) fun h => Scale.R.val A - Scale.R.val x))) }) 9 (Scale.R.val A - Scale.R.val x) 19 rfl rfl
   have q26 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val B - Scale.R.val y) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q6) (Tropic.fork q4 3 (fun h =>
                                         Scale.R.val A - Scale.R.val B) fun h => Scale.R.val B))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Scale.R.val A) fun h => Scale.R.val x - Scale.R.val y) (Tropic.fork q4 7 (fun h =>
     Scale.R.val y) (Tropic.fork q4 8 (fun h => Scale.R.val x) fun h => Scale.R.val A - Scale.R.val x))) }) 1 (Tropic.Step.one q4) 19 rfl rfl
   have q27 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v L) (Tropic.Step.one q4) (Scale.R.val A - Scale.R.val x)) (@Iff.refl _) h
   have q29 := Tropic.checked q4 ({ base := 19, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val B - Scale.R.val y) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q6) (Tropic.fork q4 3 (fun h =>
                                      Scale.R.val A - Scale.R.val B) fun h => Scale.R.val B))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Scale.R.val A) fun h => Scale.R.val x - Scale.R.val y) (Tropic.fork q4 7 (fun h => Scale.R.val y)
     (Tropic.fork q4 8 (fun h => Scale.R.val x) fun h => Scale.R.val A - Scale.R.val x))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) 19 rfl rfl
   have q32 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val B - Scale.R.val y) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q6) (Tropic.fork q4 3 (fun h =>
                                         Scale.R.val A - Scale.R.val B) fun h => Scale.R.val B))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Scale.R.val A) fun h => Scale.R.val x - Scale.R.val y) (Tropic.fork q4 7 (fun h =>
     Scale.R.val y) (Tropic.fork q4 8 (fun h => Scale.R.val x) fun h => Scale.R.val A - Scale.R.val x))) }) 0 (Scale.R.val B - Scale.R.val y) 19 rfl rfl
   have q38 := Tropic.checked q4 ({ base := 19, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val B - Scale.R.val y) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q6) (Tropic.fork q4 3 (fun h =>
                                      Scale.R.val A - Scale.R.val B) fun h => Scale.R.val B))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Scale.R.val A) fun h => Scale.R.val x - Scale.R.val y) (Tropic.fork q4 7 (fun h => Scale.R.val y)
     (Tropic.fork q4 8 (fun h => Scale.R.val x) fun h => Scale.R.val A - Scale.R.val x))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) 19 rfl rfl
   have q40 := fun (q1 : ¬AlmostEq (Scale.v L) (Scale.R.val (A - B)) (Scale.R.val (x - y))) => have q22 := (fun (q21 : ¬Tropic.Cmp q4 (Scale.v L) (Tropic.Step.one q4) q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q21) :);
     have q24 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q22) (Tropic.Step.cmp_z _ _ _ _ q23) :); have q31 := (fun (q20 : Tropic.Cmp q4 q5 q6 (Scale.R.val A - Scale.R.val x)) => have q28 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.weak q4 _ _ _ _ _ q26 q6 _ (@Tropic.spot_intro q4 _ 2 q6 19 rfl rfl) (Classical.byContradiction q22) (Tropic.Step.cmp_z _ _ _ _ q23) (@Tropic.Mag.rootMark q4 _)) _ (@Tropic.Mag.weak q4 _ _ q5 q6 _
     (@Tropic.spot_intro q4 _ 2 q6 19 rfl rfl) _ _ q25 q20 q24 (@Tropic.Mag.twoMark q4 _)) :); have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ q25 _ _ q26 q27 (Tropic.Step.cmp_link _ _ _ _ q20 q24) _ q28 q29 :);
     (Tropic.Mag.finish _ _ q30 :) :); have q35 := (fun (q2 : ¬Tropic.Cmp q4 q5 q6 (Scale.R.val B - Scale.R.val y)) => have q33 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))
     (Tropic.Lin.ofSmall _ _ false _ true _ _ q25 q31) (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q32 q2) :); (Tropic.Lin.finish q4
     ({ base := 19, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val B - Scale.R.val y) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q6) (Tropic.fork q4 3 (fun h => Scale.R.val A - Scale.R.val B)
          fun h => Scale.R.val B))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Scale.R.val A) fun h => Scale.R.val x - Scale.R.val y) (Tropic.fork q4 7 (fun h => Scale.R.val y) (Tropic.fork q4 8 (fun h => Scale.R.val x) fun h =>
     Scale.R.val A - Scale.R.val x))) }) false q6 true (Tropic.Pack.spot (Nat.pow 19 2)) (@Tropic.spot_intro q4 _ 2 q6 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 7)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.spot
     (Nat.pow 19 0)))) (Tropic.Lin.plus _ _ _ _ _ q19 _ q33) 0 (@Tropic.checked q4 _ _ 19 rfl rfl) q24 :) :); have q36 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q35) q24 :); have q37 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.weak q4 _ _ _ _ _ q26 q6 _ (@Tropic.spot_intro q4 _ 2 q6 19 rfl rfl) (Classical.byContradiction q22) (Tropic.Step.cmp_z _ _ _ _ q23) (@Tropic.Mag.rootMark q4 _)) _ (@Tropic.Mag.weak q4 _ _ q5 q6 _
     (@Tropic.spot_intro q4 _ 2 q6 19 rfl rfl) _ _ q32 (Classical.byContradiction q35) q24 (@Tropic.Mag.twoMark q4 _)) :); have q39 := (Tropic.Mag.forceOut _ _ _ _ _ _ q32 _ _ q26 q23 q36 _ q37 q38 :); (Tropic.Mag.finish _ _ q39 :)
   exact Classical.byContradiction q40)

theorem Fix.mul (h : t.Fix A x) (k : t.Fix B y) :
    t.Fix (A*B) (x*y) := by
  unfold Fix at *
  have m : L.Mod A.val := by (set_option backward.isDefEq.respectTransparency false in
                              have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                              have q4 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v L) (Tropic.Step.one q3) (Scale.R.val B - Scale.R.val y)) (@Iff.refl _) k
                              let q6 := Tropic.Step.two q3
                              have q7 := Tropic.Op.subRow q3 (Scale.R.val A) (Scale.R.val x)
                              have q8 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => Scale.R.val A) (Tropic.fork q3 2 (fun h => Scale.R.val A - Scale.R.val x) fun h =>
                                Scale.R.val x) }) 2 (Scale.R.val A - Scale.R.val x) 7 rfl rfl
                              have q9 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => Scale.R.val A) (Tropic.fork q3 2 (fun h => Scale.R.val A - Scale.R.val x) fun h =>
                                Scale.R.val x) }) 3 (Scale.R.val x) 7 rfl rfl
                              have q10 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => Scale.R.val A) (Tropic.fork q3 2 (fun h => Scale.R.val A - Scale.R.val x) fun h =>
                                Scale.R.val x) }) 1 (Scale.R.val A) 7 rfl rfl
                              have q11 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q8 _ _ q9 _ _ q10 q7)
                              have q12 := Tropic.Lin.ofZero _ _ false (Scale.R.val A) _ q11
                              have q22 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => Scale.R.val A) (Tropic.fork q3 2 (fun h => Scale.R.val A - Scale.R.val x) fun h =>
                                Scale.R.val x) }) 0 (Tropic.Step.one q3) 7 rfl rfl
                              have q23 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v L) (Tropic.Step.one q3) (Scale.R.val A - Scale.R.val x)) (@Iff.refl _) h
                              have q26 := Tropic.checked q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => Scale.R.val A) (Tropic.fork q3 2 (fun h => Scale.R.val A - Scale.R.val x) fun h =>
                                Scale.R.val x) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                              have q28 := fun (q1 : ¬Scale.Mod L (Scale.R.val A)) => have q16 := (fun (q13 : Tropic.Cmp q3 q6 (Scale.R.val A) (Scale.R.val x)) => have q14 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q3 _ _ _ _ _ q9 _ _
                                (@Tropic.spot_intro q3 _ 0 _ 7 rfl rfl) (@Scale.R.mod L x) (@Tropic.Step.cmp_link q3 q6 _ _ q13 (@Tropic.Step.cmp_z q3 _ _ _ q1)) (@Tropic.Mag.rootMark q3 _)) _ (@Tropic.Mag.weak q3 _ _ q6 _ _ q10 _ _ q9 q13
                                (@Tropic.Step.cmp_z q3 _ _ _ q1) (@Tropic.Mag.twoMark q3 _)) :); have q15 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 _ 7 rfl rfl) _ _ q10 q1 (Tropic.Step.cmp_z _ _ _ _ q4) _ q14
                                (@Tropic.checked q3 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q15 :) :); have q18 := (Tropic.Step.cmp_z q3 (Scale.v L) (Scale.R.val A) (Tropic.Step.one q3) q1 :); have q20 := (fun (q5 : ¬Tropic.Cmp q3 q6
                                (Scale.R.val A) (Scale.R.val A - Scale.R.val x)) => have q17 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q9 q16) (Tropic.Pack.spot (Nat.pow 7 2))
                                (Tropic.Lin.ofSmall _ _ false _ false _ _ q8 q5) :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q3 _ 1 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q12 _ q17) 0
                                (@Tropic.checked q3 _ _ 7 rfl rfl) q18 :) :); have q21 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q20) q18 :); have q24 := (Tropic.Mag.strong _ _ (Scale.v L) _ _ _ q8 _ _ q22 q23 q21 :);
                                have q25 := (Tropic.Mag.plus _ _ _ _ q24 _ (@Tropic.Mag.weak q3 _ _ q6 _ _ q10 _ _ q8 (Classical.byContradiction q20) q18 (@Tropic.Mag.twoMark q3 _)) :);
                                have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ q10 q1 (Tropic.Step.cmp_z _ _ _ _ q4) _ q25 q26 :); (Tropic.Mag.finish _ _ q27 :)
                              exact Classical.byContradiction q28)
  have n : L.Mod B.val := by (set_option backward.isDefEq.respectTransparency false in
                              have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                              have q4 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v L) (Tropic.Step.one q3) (Scale.R.val B - Scale.R.val y)) (@Iff.refl _) k
                              let q6 := Tropic.Step.two q3
                              have q7 := Tropic.Op.subRow q3 (Scale.R.val B) (Scale.R.val y)
                              have q8 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => Scale.R.val B) (Tropic.fork q3 2 (fun h => Scale.R.val B - Scale.R.val y) fun h =>
                                Scale.R.val y) }) 2 (Scale.R.val B - Scale.R.val y) 7 rfl rfl
                              have q9 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => Scale.R.val B) (Tropic.fork q3 2 (fun h => Scale.R.val B - Scale.R.val y) fun h =>
                                Scale.R.val y) }) 3 (Scale.R.val y) 7 rfl rfl
                              have q10 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => Scale.R.val B) (Tropic.fork q3 2 (fun h => Scale.R.val B - Scale.R.val y) fun h =>
                                Scale.R.val y) }) 1 (Scale.R.val B) 7 rfl rfl
                              have q11 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q8 _ _ q9 _ _ q10 q7)
                              have q12 := Tropic.Lin.ofZero _ _ false (Scale.R.val B) _ q11
                              have q22 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => Scale.R.val B) (Tropic.fork q3 2 (fun h => Scale.R.val B - Scale.R.val y) fun h =>
                                Scale.R.val y) }) 0 (Tropic.Step.one q3) 7 rfl rfl
                              have q25 := Tropic.checked q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => Scale.R.val B) (Tropic.fork q3 2 (fun h => Scale.R.val B - Scale.R.val y) fun h =>
                                Scale.R.val y) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                              have q27 := fun (q1 : ¬Scale.Mod L (Scale.R.val B)) => have q16 := (fun (q13 : Tropic.Cmp q3 q6 (Scale.R.val B) (Scale.R.val y)) => have q14 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q3 _ _ _ _ _ q9 _ _
                                (@Tropic.spot_intro q3 _ 0 _ 7 rfl rfl) (@Scale.R.mod L y) (@Tropic.Step.cmp_link q3 q6 _ _ q13 (@Tropic.Step.cmp_z q3 _ _ _ q1)) (@Tropic.Mag.rootMark q3 _)) _ (@Tropic.Mag.weak q3 _ _ q6 _ _ q10 _ _ q9 q13
                                (@Tropic.Step.cmp_z q3 _ _ _ q1) (@Tropic.Mag.twoMark q3 _)) :); have q15 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 _ 7 rfl rfl) _ _ q10 q1 (Tropic.Step.cmp_z _ _ _ _ q4) _ q14
                                (@Tropic.checked q3 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q15 :) :); have q18 := (Tropic.Step.cmp_z q3 (Scale.v L) (Scale.R.val B) (Tropic.Step.one q3) q1 :); have q20 := (fun (q5 : ¬Tropic.Cmp q3 q6
                                (Scale.R.val B) (Scale.R.val B - Scale.R.val y)) => have q17 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q9 q16) (Tropic.Pack.spot (Nat.pow 7 2))
                                (Tropic.Lin.ofSmall _ _ false _ false _ _ q8 q5) :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q3 _ 1 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q12 _ q17) 0
                                (@Tropic.checked q3 _ _ 7 rfl rfl) q18 :) :); have q21 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q20) q18 :); have q23 := (Tropic.Mag.strong _ _ (Scale.v L) _ _ _ q8 _ _ q22 q4 q21 :);
                                have q24 := (Tropic.Mag.plus _ _ _ _ q23 _ (@Tropic.Mag.weak q3 _ _ q6 _ _ q10 _ _ q8 (Classical.byContradiction q20) q18 (@Tropic.Mag.twoMark q3 _)) :);
                                have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ q10 q1 (Tropic.Step.cmp_z _ _ _ _ q4) _ q24 q25 :); (Tropic.Mag.finish _ _ q26 :)
                              exact Classical.byContradiction q27)
  rw [Scale.R.val_mul]
  rw [← Scale.res_eq h, ← Scale.res_eq k, ← Scale.res_mul m n]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Scale.R.val A * Scale.R.val B
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   have q8 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v L) (Tropic.Step.one q5) (Scale.R.val B - Scale.R.val y)) (@Iff.refl _) k
   have q9 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q2) (Tropic.fork q5 2 (fun h => Scale.R.val A) fun h => Scale.R.val B) }) 0 (Tropic.Step.one q5) 11 rfl rfl
   have q10 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q9)
   have q22 := fun (q1 : ¬AlmostEq (Scale.v L) q2 (Scale.R.val (Scale.res L q2))) => have q7 := (fun (q3 : Tropic.Cmp q5 (Scale.v L) q2 (Tropic.Step.one q5)) => q1 (@Tropic.Op.impApp _ _ (@Scale.res_approx L q2) q3) :);
     have q11 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v L) _ q10) _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofMul q5 _ _ _ (@Tropic.spot_intro q5 _ 2 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 3 _ 11 rfl rfl) q2 _
     (@Tropic.spot_intro q5 _ 1 q2 11 rfl rfl) rfl (@Tropic.Step.cmp_z q5 _ q2 _ q7))) :); have q14 := (fun (q12 : Tropic.Good q5 false false (Scale.R.val A)) => have q13 := (Tropic.Step.prod_left q5 (Scale.R.val A)
     (Scale.R.val B) q2 rfl q12 :); (Tropic.Step.cmp_z _ _ _ _ q7 q13 :) :); have q15 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 2 _ 11 rfl rfl) _ _ q9 m q14 (Tropic.Mag.rootMark q5 (Scale.v L)) :); have q18 := (fun
     (q16 : Tropic.Good q5 false false (Scale.R.val B)) => have q17 := (Tropic.Step.prod_right q5 (Scale.R.val A) (Scale.R.val B) q2 rfl q16 :); (Tropic.Step.cmp_z _ _ _ _ q7 q17 :) :); have q19 := (Tropic.Mag.weak _ _ _ _ _ _
     (@Tropic.spot_intro q5 _ 3 _ 11 rfl rfl) _ _ q9 n q18 (Tropic.Mag.rootMark q5 (Scale.v L)) :); have q20 := (Tropic.Mag.plus _ _ _ _ q11 _ (Tropic.Mag.plus _ _ _ _ q15 _ q19) :); have q21 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q2 11 rfl rfl) q7 (Tropic.Step.cmp_z _ _ _ _ q8) _ q20 (@Tropic.checked q5 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q21 :)
   exact Classical.byContradiction q22)

theorem Fix.max (h : t.Fix A x) (k : t.Fix B y) :
    t.Fix (max A B) (max x y) := by
  unfold Fix at *
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Tropic.Step.two q4
   let q6 := Scale.R.val (Max.max A B) - Scale.R.val (Max.max x y)
   have q7 := Tropic.Op.subRow q4 (Max.max (Scale.R.val A) (Scale.R.val B)) (Scale.R.val A)
   let q8 := Tropic.Op.sub q4 (Max.max (Scale.R.val A) (Scale.R.val B)) (Scale.R.val A)
   let q9 := Tropic.Op.sub q4 (Max.max (Scale.R.val x) (Scale.R.val y)) (Scale.R.val x)
   let q10 : (Tropic.Basis q4) := { base := 25, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Scale.R.val A - Scale.R.val x) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => q6)) (Tropic.fork q4 4
                                      (Tropic.fork q4 3 (fun h => q8) fun h => Scale.R.val A) (Tropic.fork q4 5 (fun h => Max.max (Scale.R.val A) (Scale.R.val B)) fun h => q9))) (Tropic.fork q4 9 (Tropic.fork q4 7 (fun h => Scale.R.val x)
     (Tropic.fork q4 8 (fun h => Max.max (Scale.R.val x) (Scale.R.val y)) fun h => Tropic.Op.sub q4 (Max.max (Scale.R.val A) (Scale.R.val B)) (Scale.R.val B))) (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h => Scale.R.val B) fun h =>
     Tropic.Op.sub q4 (Max.max (Scale.R.val x) (Scale.R.val y)) (Scale.R.val y)) (Tropic.fork q4 12 (fun h => Scale.R.val y) fun h => Scale.R.val B - Scale.R.val y))) }
   have q11 := Tropic.spot_intro q4 q10 4 (Scale.R.val A) 25 rfl rfl
   have q12 := Tropic.spot_intro q4 q10 5 (Max.max (Scale.R.val A) (Scale.R.val B)) 25 rfl rfl
   have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q10 3 q8 25 rfl rfl) _ _ q11 _ _ q12 q7
   have q14 := Tropic.spot_intro q4 q10 7 (Scale.R.val x) 25 rfl rfl
   have q15 := Tropic.spot_intro q4 q10 8 (Max.max (Scale.R.val x) (Scale.R.val y)) 25 rfl rfl
   have q16 := Tropic.Op.subRow q4 (Max.max (Scale.R.val x) (Scale.R.val y)) (Scale.R.val x)
   have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q10 6 q9 25 rfl rfl) _ _ q14 _ _ q15 q16
   have q18 := Tropic.Lin.rzPlus _ _ _ q13 _ (Tropic.Lin.rzNeg _ _ _ q17)
   have q19 := Tropic.spot_intro q4 q10 0 (Scale.R.val A - Scale.R.val x) 25 rfl rfl
   have q20 := Tropic.Op.subRow q4 (Scale.R.val A) (Scale.R.val x)
   have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q10 _ (@Tropic.Lin.radd q4 q10 q6 _ (@Tropic.spot_intro q4 q10 2 q6 25 rfl rfl) _ _ q15 _ _ q12 (@Tropic.Op.subRow q4 _ _))) _ (Tropic.Lin.radd _ _ _ _ q19 _ _ q14 _ _ q11 q20)
   have q22 := Tropic.Lin.ofZero _ _ false q6 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q21)
   have q24 := Tropic.spot_intro q4 q10 13 (Scale.R.val B - Scale.R.val y) 25 rfl rfl
   have q26 := Tropic.spot_intro q4 q10 1 (Tropic.Step.one q4) 25 rfl rfl
   have q29 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v L) (Tropic.Step.one q4) (Scale.R.val B - Scale.R.val y)) (@Iff.refl _) k
   have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q10 _ q13) _ (@Tropic.Lin.rzPlus q4 q10 _ (@Tropic.Lin.radd q4 q10 _ _ (@Tropic.spot_intro q4 q10 9 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q4 q10 10 _ 25 rfl rfl) _ _ q12
     (@Tropic.Op.subRow q4 _ _)) _ q17)
   have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q10 _ (@Tropic.Lin.radd q4 q10 _ _ (@Tropic.spot_intro q4 q10 11 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q4 q10 12 _ 25 rfl rfl) _ _ q15 (@Tropic.Op.subRow q4 _ _))) _
     (@Tropic.Lin.rzPlus q4 q10 _ (@Tropic.Lin.rzNeg q4 q10 _ (Tropic.Lin.radd _ _ _ _ q19 _ _ q14 _ _ q11 q20)) _ (@Tropic.Lin.radd q4 q10 _ _ q24 _ _ (@Tropic.spot_intro q4 q10 12 _ 25 rfl rfl) _ _
     (@Tropic.spot_intro q4 q10 10 _ 25 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
   have q36 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q34 _ q35)
   have q37 := Tropic.spot_intro q4 q10 9 (Tropic.Op.sub q4 (Max.max (Scale.R.val A) (Scale.R.val B)) (Scale.R.val B)) 25 rfl rfl
   have q42 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q10 _ _ q37 _ _ (@Tropic.spot_intro q4 q10 10 _ 25 rfl rfl) _ _ q12 (@Tropic.Op.subRow q4 _ _)) _ (@Tropic.Lin.rzNeg q4 q10 _ (@Tropic.Lin.radd q4 q10 _ _
     (@Tropic.spot_intro q4 q10 11 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q4 q10 12 _ 25 rfl rfl) _ _ q15 (@Tropic.Op.subRow q4 _ _)))
   have q43 := Tropic.spot_intro q4 q10 12 (Scale.R.val y) 25 rfl rfl
   have q44 := Tropic.spot_intro q4 q10 10 (Scale.R.val B) 25 rfl rfl
   have q45 := Tropic.Op.subRow q4 (Scale.R.val B) (Scale.R.val y)
   have q46 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q10 _ (@Tropic.Lin.radd q4 q10 q6 _ (Tropic.spot_intro q4 q10 2 q6 25 rfl rfl) _ _ q15 _ _ q12 (@Tropic.Op.subRow q4 _ _))) _ (Tropic.Lin.radd _ _ _ _ q24 _ _ q43 _ _ q44 q45)
   have q47 := Tropic.Lin.ofZero _ _ false q6 _ (Tropic.Lin.rzPlus _ _ _ q42 _ q46)
   have q65 := Tropic.Op.maxY q4 (Scale.R.val x) (Scale.R.val y)
   have q66 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q4 q10 11 _ 25 rfl rfl) q65
   have q70 := Tropic.Op.maxX q4 (Scale.R.val A) (Scale.R.val B)
   have q83 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q10 _ (@Tropic.Lin.radd q4 q10 _ _ q37 _ _ q44 _ _ q12 (@Tropic.Op.subRow q4 _ _))) _ (Tropic.Lin.rzNeg _ _ _ q17)
   have q84 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q13 _ q83) _ (@Tropic.Lin.rzPlus q4 q10 _ (@Tropic.Lin.radd q4 q10 _ _ (@Tropic.spot_intro q4 q10 11 _ 25 rfl rfl) _ _ q43 _ _ q15 (@Tropic.Op.subRow q4 _ _)) _
     (@Tropic.Lin.rzPlus q4 q10 _ (Tropic.Lin.radd _ _ _ _ q19 _ _ q14 _ _ q11 q20) _ (@Tropic.Lin.rzNeg q4 q10 _ (Tropic.Lin.radd _ _ _ _ q24 _ _ q43 _ _ q44 q45))))
   have q95 := Tropic.Op.maxY q4 (Scale.R.val A) (Scale.R.val B)
   have q103 := Tropic.spot_intro q4 q10 11 (Tropic.Op.sub q4 (Max.max (Scale.R.val x) (Scale.R.val y)) (Scale.R.val y)) 25 rfl rfl
   have q107 := Tropic.Op.maxX q4 (Scale.R.val x) (Scale.R.val y)
   have q121 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v L) (Tropic.Step.one q4) (Scale.R.val A - Scale.R.val x)) (@Iff.refl _) h
   have q123 := Tropic.checked q4 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))))) 25 rfl rfl
   have q125 := fun (q1 : ¬AlmostEq (Scale.v L) (Scale.R.val (Max.max A B)) (Scale.R.val (Max.max x y))) => have q28 := (fun (q27 : ¬Tropic.Cmp q4 (Scale.v L) (Tropic.Step.one q4) q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q27) :);
     have q30 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28) (Tropic.Step.cmp_z _ _ _ _ q29) :); have q32 := (fun (q25 : Tropic.Cmp q4 q5 q6 (Scale.R.val B - Scale.R.val y)) =>
     have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ q26 (@Iff.mp _ _ (@Iff.refl _) k) (Tropic.Step.cmp_link _ _ _ _ q25 q30) _ (@Tropic.Mag.plus q4 q10 _ _ (@Tropic.Mag.weak q4 q10 _ _ _ _ q26 q6 _
     (Tropic.spot_intro q4 q10 2 q6 25 rfl rfl) (Classical.byContradiction q28) (Tropic.Step.cmp_z _ _ _ _ q29) (@Tropic.Mag.rootMark q4 _)) _ (@Tropic.Mag.weak q4 q10 _ q5 q6 _ (Tropic.spot_intro q4 q10 2 q6 25 rfl rfl) _ _ q24 q25 q30
     (@Tropic.Mag.twoMark q4 _))) (@Tropic.checked q4 q10 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q31 :) :); have q60 := (Tropic.Mag.weak _ _ _ _ _ _ q26 _ _ (Tropic.spot_intro q4 q10 2 q6 25 rfl rfl) (Classical.byContradiction q28)
     (Tropic.Step.cmp_z _ _ _ _ q29) (Tropic.Mag.rootMark q4 (Scale.v L)) :); have q78 := (fun (q23 : Tropic.Cmp q4 q5 q6 q8) => have q38 := (Tropic.Op.maxComp q4 (Scale.R.val A) (Scale.R.val B) (Tropic.Step.cmp_link _ _ _ _ q23 q30) :);
     have q39 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q37 (Tropic.Step.of_zero _ _ true q38) :); have q48 := (Tropic.Lin.plus _ _ _ _ _ q47 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9)))
     (Tropic.Lin.ofGood _ _ false q6 true _ _ q37 q38) :); have q53 := (fun (q41 : ¬Tropic.Good q4 false false q9) => have q49 := (Tropic.Op.maxComp q4 (Scale.R.val x) (Scale.R.val y) q41 :);
     have q50 := (Tropic.Lin.ofGood _ _ false q6 false _ _ (@Tropic.spot_intro q4 q10 11 _ 25 rfl rfl) q49 :); have q51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 11)) q50 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13)))
     (Tropic.Lin.ofSmall _ _ false _ true _ _ q24 q32) :); (Tropic.Lin.finish q4 q10 false q6 true (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.spot_intro q4 q10 2 q6 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2))
     (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 13)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 10)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13))))) (Tropic.Lin.plus _ _ _ _ _ q48 _ q51) 0
     (@Tropic.checked q4 q10 _ 25 rfl rfl) q30 :) :); have q55 := (fun (q40 : Tropic.Cmp q4 q5 q8 q9) => Tropic.Step.cmp_link _ _ _ _ q40 (Tropic.Step.cmp_link _ _ _ _ q23 q30) (Classical.byContradiction q53) :);
     have q56 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q10 6 q9 25 rfl rfl) q55 :); have q57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))) q39 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 6))) q56 :); have q63 := (fun (q58 : Tropic.Promo q4 false q8 (Scale.R.val A - Scale.R.val x)) => have q59 := (Tropic.Step.cmp_link _ q5 _ _ (Tropic.Step.promo_cmp _ _ _ _ q58) (Tropic.Step.cmp_link _ _ _ _ q23 q30) :);
     have q61 := (Tropic.Mag.plus _ _ _ _ q60 _ (@Tropic.Mag.plus q4 q10 _ _ (@Tropic.Mag.weak q4 q10 _ q5 q6 _ (Tropic.spot_intro q4 q10 2 q6 25 rfl rfl) q8 _ (Tropic.spot_intro q4 q10 3 q8 25 rfl rfl) q23 q30 (@Tropic.Mag.twoMark q4 _)) _
     (@Tropic.Mag.weak q4 q10 _ q5 q8 _ (Tropic.spot_intro q4 q10 3 q8 25 rfl rfl) _ _ q19 (Tropic.Step.promo_cmp _ _ _ _ q58) (Tropic.Step.cmp_link _ _ _ _ q23 q30) (@Tropic.Mag.twoMark q4 _))) :);
     have q62 := (Tropic.Mag.forceOut _ _ _ _ _ _ q19 _ _ q26 (@Iff.mp _ _ (@Iff.refl _) h) q59 _ q61 (@Tropic.checked q4 q10 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q62 :) :); have q72 := (fun (q69 : Tropic.Good q4 true true q8) =>
     Tropic.Step.cmp_link _ _ _ _ q23 q30 (Tropic.Step.sign_zero _ _ q70 q69) :); have q74 := (fun (q33 : ¬Tropic.Promo q4 true q8 (Scale.R.val B - Scale.R.val y)) => have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 0))
     (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q19 q63) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q24 q33) :); have q67 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 11)) q66 _ q64 :);
     have q68 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q36 _ q57) _ q67 :); (Tropic.Lin.finish q4 q10 true q8 true (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.spot_intro q4 q10 3 q8 25 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot
     (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 13)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 13)))))) q68 0 (@Tropic.checked q4 q10 _ 25 rfl rfl) q72 :) :); have q75 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q74) :); have q76 := (Tropic.Step.cmp_link _ q5 _ _ q75
     (Tropic.Step.cmp_link _ _ _ _ q23 q30) :); have q77 := (Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ (Tropic.spot_intro q4 q10 2 q6 25 rfl rfl) q32 q76 _ (@Tropic.Mag.plus q4 q10 q5 _ (@Tropic.Mag.weak q4 q10 q5 q5 q6 _
     (Tropic.spot_intro q4 q10 2 q6 25 rfl rfl) q8 _ (Tropic.spot_intro q4 q10 3 q8 25 rfl rfl) q23 q30 (@Tropic.Mag.rootMark q4 q5)) _ (@Tropic.Mag.weak q4 q10 q5 q5 q8 _ (Tropic.spot_intro q4 q10 3 q8 25 rfl rfl) _ _ q24 q75
     (Tropic.Step.cmp_link _ _ _ _ q23 q30) (@Tropic.Mag.rootMark q4 q5))) (@Tropic.checked q4 q10 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q77 :) :); have q79 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q4 q10 3 q8 25 rfl rfl) q78 :); have q80 := (Tropic.Lin.plus _ _ _ _ _ q22 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))) q79 :); have q115 := (fun (q81 : Tropic.Cmp q4 q5 q6 q9) =>
     have q86 := (Tropic.Op.maxComp q4 (Scale.R.val x) (Scale.R.val y) (Tropic.Step.cmp_link _ _ _ _ q81 q30) :); have q87 := (Tropic.Lin.ofGood _ _ false q6 false _ _ (@Tropic.spot_intro q4 q10 11 _ 25 rfl rfl) q86 :);
     have q88 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 11)) q87 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q24 q32) :); have q92 := (fun
     (q85 : ¬Tropic.Good q4 false false q8) => have q89 := (Tropic.Op.maxComp q4 (Scale.R.val A) (Scale.R.val B) q85 :); have q90 := (Tropic.Lin.plus _ _ _ _ _ q47 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9)))
     (Tropic.Lin.ofGood _ _ false q6 true _ _ q37 q89) :); (Tropic.Lin.finish q4 q10 false q6 true (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.spot_intro q4 q10 2 q6 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2))
     (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 13)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 10)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13))))) (Tropic.Lin.plus _ _ _ _ _ q90 _ q88) 0
     (@Tropic.checked q4 q10 _ 25 rfl rfl) q30 :) :); have q93 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q92) :); have q94 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q4 q10 3 q8 25 rfl rfl) q93 :);
     have q96 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))) q94 (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Lin.ofGood _ _ true q9 false _ _ q37 q95) :); have q97 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q9 _ q84) _ q96 :); have q101 := (fun (q98 : Tropic.Promo q4 false q9 (Scale.R.val B - Scale.R.val y)) => have q99 := (Tropic.Step.cmp_link _ q5 _ _ (Tropic.Step.promo_cmp _ _ _ _ q98)
     (Tropic.Step.cmp_link _ _ _ _ q81 q30) :); have q100 := (Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ (Tropic.spot_intro q4 q10 2 q6 25 rfl rfl) q32 q99 _ (@Tropic.Mag.plus q4 q10 q5 _ (@Tropic.Mag.weak q4 q10 q5 q5 q6 _
     (Tropic.spot_intro q4 q10 2 q6 25 rfl rfl) q9 _ (Tropic.spot_intro q4 q10 6 q9 25 rfl rfl) q81 q30 (@Tropic.Mag.rootMark q4 q5)) _ (@Tropic.Mag.weak q4 q10 q5 q5 q9 _ (Tropic.spot_intro q4 q10 6 q9 25 rfl rfl) _ _ q24
     (Tropic.Step.promo_cmp _ _ _ _ q98) (Tropic.Step.cmp_link _ _ _ _ q81 q30) (@Tropic.Mag.rootMark q4 q5))) (@Tropic.checked q4 q10 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q100 :) :); have q104 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q103
     (Tropic.Step.of_zero _ _ true q86) :); have q109 := (fun (q106 : Tropic.Good q4 true true q9) => Tropic.Step.cmp_link _ _ _ _ q81 q30 (Tropic.Step.sign_zero _ _ q107 q106) :); have q111 := (fun (q82 : ¬Tropic.Cmp q4 q5 q9
     (Scale.R.val A - Scale.R.val x)) => have q102 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q19 q82) (Tropic.Pack.spot (Nat.pow 25 13))
     (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q24 q101) :); have q105 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))) q104 _ q102 :); (Tropic.Lin.finish q4 q10 true q9 true (Tropic.Pack.spot (Nat.pow 25 6))
     (Tropic.spot_intro q4 q10 6 q9 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 4)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0))
     (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 13)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 10)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.spot (Nat.pow 25 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11)))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.spot (Nat.pow 25 13))))) (Tropic.Lin.plus _ _ _ _ _ q97 _ q105) 0 (@Tropic.checked q4 q10 _ 25 rfl rfl) q109 :) :);
     have q112 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q111) (Tropic.Step.cmp_link _ _ _ _ q81 q30) :); have q113 := (Tropic.Mag.plus _ _ _ _ q60 _ (@Tropic.Mag.plus q4 q10 _ _ (@Tropic.Mag.weak q4 q10 _ q5 q6 _
     (Tropic.spot_intro q4 q10 2 q6 25 rfl rfl) q9 _ (Tropic.spot_intro q4 q10 6 q9 25 rfl rfl) q81 q30 (@Tropic.Mag.twoMark q4 _)) _ (@Tropic.Mag.weak q4 q10 _ q5 q9 _ (Tropic.spot_intro q4 q10 6 q9 25 rfl rfl) _ _ q19
     (Classical.byContradiction q111) (Tropic.Step.cmp_link _ _ _ _ q81 q30) (@Tropic.Mag.twoMark q4 _))) :); have q114 := (Tropic.Mag.forceOut _ _ _ _ _ _ q19 _ _ q26 (@Iff.mp _ _ (@Iff.refl _) h) q112 _ q113
     (@Tropic.checked q4 q10 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q114 :) :); have q116 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q10 6 q9 25 rfl rfl) q115 :); have q119 := (fun (q2 : ¬Tropic.Cmp q4 q5 q6
     (Scale.R.val A - Scale.R.val x)) => have q117 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 6)) q116 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q19 q2) :);
     (Tropic.Lin.finish q4 q10 false q6 true (Tropic.Pack.spot (Nat.pow 25 2)) (@Tropic.spot_intro q4 _ 2 q6 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot
     (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))))) (Tropic.Lin.plus _ _ _ _ _ q80 _ q117) 0 (@Tropic.checked q4 q10 _ 25 rfl rfl) q30 :) :);
     have q120 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q119) q30 :); have q122 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q10 2 q6 25 rfl rfl) _ _ q19 (Classical.byContradiction q119) q30
     (Tropic.Mag.twoMark q4 (Scale.v L)) :); have q124 := (Tropic.Mag.forceOut _ _ _ _ _ _ q19 _ _ q26 q121 q120 _ (Tropic.Mag.plus _ _ _ _ q60 _ q122) q123 :); (Tropic.Mag.finish _ _ q124 :)
   exact Classical.byContradiction q125)

theorem Fix.min (h : t.Fix A x) (k : t.Fix B y) :
    t.Fix (min A B) (min x y) := by
  unfold Fix at *
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Tropic.Step.two q4
   let q6 := Scale.R.val (Min.min A B) - Scale.R.val (Min.min x y)
   have q7 := Tropic.Op.subRow q4 (Scale.R.val A) (Min.min (Scale.R.val A) (Scale.R.val B))
   let q8 := Tropic.Op.sub q4 (Scale.R.val A) (Min.min (Scale.R.val A) (Scale.R.val B))
   let q9 := Tropic.Op.sub q4 (Scale.R.val x) (Min.min (Scale.R.val x) (Scale.R.val y))
   let q10 : (Tropic.Basis q4) := { base := 25, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Scale.R.val A - Scale.R.val x) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => q6)) (Tropic.fork q4 4
                                      (Tropic.fork q4 3 (fun h => q8) fun h => Min.min (Scale.R.val A) (Scale.R.val B)) (Tropic.fork q4 5 (fun h => Scale.R.val A) fun h => q9))) (Tropic.fork q4 9 (Tropic.fork q4 7 (fun h => Min.min
     (Scale.R.val x) (Scale.R.val y)) (Tropic.fork q4 8 (fun h => Scale.R.val x) fun h => Tropic.Op.sub q4 (Scale.R.val B) (Min.min (Scale.R.val A) (Scale.R.val B)))) (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h => Scale.R.val B) fun h =>
     Tropic.Op.sub q4 (Scale.R.val y) (Min.min (Scale.R.val x) (Scale.R.val y))) (Tropic.fork q4 12 (fun h => Scale.R.val y) fun h => Scale.R.val B - Scale.R.val y))) }
   have q11 := Tropic.spot_intro q4 q10 4 (Min.min (Scale.R.val A) (Scale.R.val B)) 25 rfl rfl
   have q12 := Tropic.spot_intro q4 q10 5 (Scale.R.val A) 25 rfl rfl
   have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q10 3 q8 25 rfl rfl) _ _ q11 _ _ q12 q7
   have q14 := Tropic.spot_intro q4 q10 7 (Min.min (Scale.R.val x) (Scale.R.val y)) 25 rfl rfl
   have q15 := Tropic.spot_intro q4 q10 8 (Scale.R.val x) 25 rfl rfl
   have q16 := Tropic.Op.subRow q4 (Scale.R.val x) (Min.min (Scale.R.val x) (Scale.R.val y))
   have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q10 6 q9 25 rfl rfl) _ _ q14 _ _ q15 q16
   have q18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ q17
   have q19 := Tropic.spot_intro q4 q10 0 (Scale.R.val A - Scale.R.val x) 25 rfl rfl
   have q20 := Tropic.Op.subRow q4 (Scale.R.val A) (Scale.R.val x)
   have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q10 _ (@Tropic.Lin.radd q4 q10 q6 _ (@Tropic.spot_intro q4 q10 2 q6 25 rfl rfl) _ _ q14 _ _ q11 (@Tropic.Op.subRow q4 _ _))) _ (Tropic.Lin.radd _ _ _ _ q19 _ _ q15 _ _ q12 q20)
   have q22 := Tropic.Lin.ofZero _ _ false q6 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q21)
   have q24 := Tropic.spot_intro q4 q10 13 (Scale.R.val B - Scale.R.val y) 25 rfl rfl
   have q26 := Tropic.spot_intro q4 q10 1 (Tropic.Step.one q4) 25 rfl rfl
   have q29 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v L) (Tropic.Step.one q4) (Scale.R.val B - Scale.R.val y)) (@Iff.refl _) k
   have q34 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ (@Tropic.Lin.rzPlus q4 q10 _ (@Tropic.Lin.radd q4 q10 _ _ (@Tropic.spot_intro q4 q10 9 _ 25 rfl rfl) _ _ q11 _ _ (@Tropic.spot_intro q4 q10 10 _ 25 rfl rfl)
     (@Tropic.Op.subRow q4 _ _)) _ q17)
   have q35 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q19 _ _ q15 _ _ q12 q20) _ (@Tropic.Lin.rzNeg q4 q10 _ (@Tropic.Lin.radd q4 q10 _ _ q24 _ _ (@Tropic.spot_intro q4 q10 12 _ 25 rfl rfl) _ _
     (@Tropic.spot_intro q4 q10 10 _ 25 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
   have q36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q10 _ (@Tropic.Lin.radd q4 q10 _ _ (@Tropic.spot_intro q4 q10 11 _ 25 rfl rfl) _ _ q14 _ _ (@Tropic.spot_intro q4 q10 12 _ 25 rfl rfl) (@Tropic.Op.subRow q4 _ _))) _ q35
   have q37 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q34 _ q36)
   have q38 := Tropic.spot_intro q4 q10 9 (Tropic.Op.sub q4 (Scale.R.val B) (Min.min (Scale.R.val A) (Scale.R.val B))) 25 rfl rfl
   have q43 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q10 _ (@Tropic.Lin.radd q4 q10 _ _ q38 _ _ q11 _ _ (@Tropic.spot_intro q4 q10 10 _ 25 rfl rfl) (@Tropic.Op.subRow q4 _ _))) _ (@Tropic.Lin.radd q4 q10 _ _
     (@Tropic.spot_intro q4 q10 11 _ 25 rfl rfl) _ _ q14 _ _ (@Tropic.spot_intro q4 q10 12 _ 25 rfl rfl) (@Tropic.Op.subRow q4 _ _))
   have q44 := Tropic.spot_intro q4 q10 12 (Scale.R.val y) 25 rfl rfl
   have q45 := Tropic.spot_intro q4 q10 10 (Scale.R.val B) 25 rfl rfl
   have q46 := Tropic.Op.subRow q4 (Scale.R.val B) (Scale.R.val y)
   have q47 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q10 _ (@Tropic.Lin.radd q4 q10 q6 _ (Tropic.spot_intro q4 q10 2 q6 25 rfl rfl) _ _ q14 _ _ q11 (@Tropic.Op.subRow q4 _ _))) _ (Tropic.Lin.radd _ _ _ _ q24 _ _ q44 _ _ q45 q46)
   have q48 := Tropic.Lin.ofZero _ _ false q6 _ (Tropic.Lin.rzPlus _ _ _ q43 _ q47)
   have q66 := Tropic.Op.minY q4 (Scale.R.val x) (Scale.R.val y)
   have q67 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q4 q10 11 _ 25 rfl rfl) q66
   have q71 := Tropic.Op.minX q4 (Scale.R.val A) (Scale.R.val B)
   have q84 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q10 _ (@Tropic.Lin.radd q4 q10 _ _ q38 _ _ q11 _ _ q45 (@Tropic.Op.subRow q4 _ _))) _ (@Tropic.Lin.rzNeg q4 q10 _ q17)
   have q85 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q13 _ q84) _ (@Tropic.Lin.rzPlus q4 q10 _ (@Tropic.Lin.radd q4 q10 _ _ (@Tropic.spot_intro q4 q10 11 _ 25 rfl rfl) _ _ q14 _ _ q44 (@Tropic.Op.subRow q4 _ _)) _
     (@Tropic.Lin.rzPlus q4 q10 _ (@Tropic.Lin.rzNeg q4 q10 _ (Tropic.Lin.radd _ _ _ _ q19 _ _ q15 _ _ q12 q20)) _ (Tropic.Lin.radd _ _ _ _ q24 _ _ q44 _ _ q45 q46)))
   have q96 := Tropic.Op.minY q4 (Scale.R.val A) (Scale.R.val B)
   have q104 := Tropic.spot_intro q4 q10 11 (Tropic.Op.sub q4 (Scale.R.val y) (Min.min (Scale.R.val x) (Scale.R.val y))) 25 rfl rfl
   have q108 := Tropic.Op.minX q4 (Scale.R.val x) (Scale.R.val y)
   have q122 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v L) (Tropic.Step.one q4) (Scale.R.val A - Scale.R.val x)) (@Iff.refl _) h
   have q124 := Tropic.checked q4 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))))) 25 rfl rfl
   have q126 := fun (q1 : ¬AlmostEq (Scale.v L) (Scale.R.val (Min.min A B)) (Scale.R.val (Min.min x y))) => have q28 := (fun (q27 : ¬Tropic.Cmp q4 (Scale.v L) (Tropic.Step.one q4) q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q27) :);
     have q30 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28) (Tropic.Step.cmp_z _ _ _ _ q29) :); have q32 := (fun (q25 : Tropic.Cmp q4 q5 q6 (Scale.R.val B - Scale.R.val y)) =>
     have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ q26 (@Iff.mp _ _ (@Iff.refl _) k) (Tropic.Step.cmp_link _ _ _ _ q25 q30) _ (@Tropic.Mag.plus q4 q10 _ _ (@Tropic.Mag.weak q4 q10 _ _ _ _ q26 q6 _
     (Tropic.spot_intro q4 q10 2 q6 25 rfl rfl) (Classical.byContradiction q28) (Tropic.Step.cmp_z _ _ _ _ q29) (@Tropic.Mag.rootMark q4 _)) _ (@Tropic.Mag.weak q4 q10 _ q5 q6 _ (Tropic.spot_intro q4 q10 2 q6 25 rfl rfl) _ _ q24 q25 q30
     (@Tropic.Mag.twoMark q4 _))) (@Tropic.checked q4 q10 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q31 :) :); have q61 := (Tropic.Mag.weak _ _ _ _ _ _ q26 _ _ (Tropic.spot_intro q4 q10 2 q6 25 rfl rfl) (Classical.byContradiction q28)
     (Tropic.Step.cmp_z _ _ _ _ q29) (Tropic.Mag.rootMark q4 (Scale.v L)) :); have q79 := (fun (q23 : Tropic.Cmp q4 q5 q6 q8) => have q39 := (Tropic.Op.minComp q4 (Scale.R.val A) (Scale.R.val B) (Tropic.Step.cmp_link _ _ _ _ q23 q30) :);
     have q40 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q38 (Tropic.Step.of_zero _ _ true q39) :); have q49 := (Tropic.Lin.plus _ _ _ _ _ q48 (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Lin.ofGood _ _ false q6 false _ _ q38 q39) :);
     have q54 := (fun (q42 : ¬Tropic.Good q4 false false q9) => have q50 := (Tropic.Op.minComp q4 (Scale.R.val x) (Scale.R.val y) q42 :); have q51 := (Tropic.Lin.ofGood _ _ false q6 true _ _
     (@Tropic.spot_intro q4 q10 11 _ 25 rfl rfl) q50 :); have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))) q51 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13)))
     (Tropic.Lin.ofSmall _ _ false _ true _ _ q24 q32) :); (Tropic.Lin.finish q4 q10 false q6 true (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.spot_intro q4 q10 2 q6 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2))
     (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 13)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 10)))))) (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13))))) (Tropic.Lin.plus _ _ _ _ _ q49 _ q52) 0
     (@Tropic.checked q4 q10 _ 25 rfl rfl) q30 :) :); have q56 := (fun (q41 : Tropic.Cmp q4 q5 q8 q9) => Tropic.Step.cmp_link _ _ _ _ q41 (Tropic.Step.cmp_link _ _ _ _ q23 q30) (Classical.byContradiction q54) :);
     have q57 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q10 6 q9 25 rfl rfl) q56 :); have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))) q40 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 6))) q57 :); have q64 := (fun (q59 : Tropic.Promo q4 true q8 (Scale.R.val A - Scale.R.val x)) => have q60 := (Tropic.Step.cmp_link _ q5 _ _ (Tropic.Step.promo_cmp _ _ _ _ q59) (Tropic.Step.cmp_link _ _ _ _ q23 q30) :);
     have q62 := (Tropic.Mag.plus _ _ _ _ q61 _ (@Tropic.Mag.plus q4 q10 _ _ (@Tropic.Mag.weak q4 q10 _ q5 q6 _ (Tropic.spot_intro q4 q10 2 q6 25 rfl rfl) q8 _ (Tropic.spot_intro q4 q10 3 q8 25 rfl rfl) q23 q30 (@Tropic.Mag.twoMark q4 _)) _
     (@Tropic.Mag.weak q4 q10 _ q5 q8 _ (Tropic.spot_intro q4 q10 3 q8 25 rfl rfl) _ _ q19 (Tropic.Step.promo_cmp _ _ _ _ q59) (Tropic.Step.cmp_link _ _ _ _ q23 q30) (@Tropic.Mag.twoMark q4 _))) :);
     have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ q19 _ _ q26 (@Iff.mp _ _ (@Iff.refl _) h) q60 _ q62 (@Tropic.checked q4 q10 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q63 :) :); have q73 := (fun (q70 : Tropic.Good q4 true true q8) =>
     Tropic.Step.cmp_link _ _ _ _ q23 q30 (Tropic.Step.sign_zero _ _ q71 q70) :); have q75 := (fun (q33 : ¬Tropic.Promo q4 false q8 (Scale.R.val B - Scale.R.val y)) => have q65 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 0))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q19 q64) (Tropic.Pack.spot (Nat.pow 25 13)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q24 q33) :); have q68 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 11)) q67 _ q65 :);
     have q69 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q37 _ q58) _ q68 :); (Tropic.Lin.finish q4 q10 true q8 true (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.spot_intro q4 q10 3 q8 25 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot
     (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 13)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10)))))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))
     (Tropic.Pack.spot (Nat.pow 25 13))))) q69 0 (@Tropic.checked q4 q10 _ 25 rfl rfl) q73 :) :); have q76 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q75) :); have q77 := (Tropic.Step.cmp_link _ q5 _ _ q76
     (Tropic.Step.cmp_link _ _ _ _ q23 q30) :); have q78 := (Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ (Tropic.spot_intro q4 q10 2 q6 25 rfl rfl) q32 q77 _ (@Tropic.Mag.plus q4 q10 q5 _ (@Tropic.Mag.weak q4 q10 q5 q5 q6 _
     (Tropic.spot_intro q4 q10 2 q6 25 rfl rfl) q8 _ (Tropic.spot_intro q4 q10 3 q8 25 rfl rfl) q23 q30 (@Tropic.Mag.rootMark q4 q5)) _ (@Tropic.Mag.weak q4 q10 q5 q5 q8 _ (Tropic.spot_intro q4 q10 3 q8 25 rfl rfl) _ _ q24 q76
     (Tropic.Step.cmp_link _ _ _ _ q23 q30) (@Tropic.Mag.rootMark q4 q5))) (@Tropic.checked q4 q10 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q78 :) :); have q80 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q4 q10 3 q8 25 rfl rfl) q79 :); have q81 := (Tropic.Lin.plus _ _ _ _ _ q22 (Tropic.Pack.spot (Nat.pow 25 3)) q80 :); have q116 := (fun (q82 : Tropic.Cmp q4 q5 q6 q9) => have q87 := (Tropic.Op.minComp q4
     (Scale.R.val x) (Scale.R.val y) (Tropic.Step.cmp_link _ _ _ _ q82 q30) :); have q88 := (Tropic.Lin.ofGood _ _ false q6 true _ _ (@Tropic.spot_intro q4 q10 11 _ 25 rfl rfl) q87 :); have q89 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 11))) q88 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q24 q32) :); have q93 := (fun (q86 : ¬Tropic.Good q4 false false q8) =>
     have q90 := (Tropic.Op.minComp q4 (Scale.R.val A) (Scale.R.val B) q86 :); have q91 := (Tropic.Lin.plus _ _ _ _ _ q48 (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Lin.ofGood _ _ false q6 false _ _ q38 q90) :);
     (Tropic.Lin.finish q4 q10 false q6 true (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.spot_intro q4 q10 2 q6 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot
     (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 13)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10)))))) (Tropic.Pack.spot (Nat.pow 25 9)))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13))))) (Tropic.Lin.plus _ _ _ _ _ q91 _ q89) 0 (@Tropic.checked q4 q10 _ 25 rfl rfl) q30 :) :);
     have q94 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q93) :); have q95 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q4 q10 3 q8 25 rfl rfl) q94 :); have q97 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 3))) q95 (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Lin.ofGood _ _ true q9 false _ _ q38 q96) :); have q98 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q85) _ q97 :); have q102 := (fun
     (q99 : Tropic.Promo q4 true q9 (Scale.R.val B - Scale.R.val y)) => have q100 := (Tropic.Step.cmp_link _ q5 _ _ (Tropic.Step.promo_cmp _ _ _ _ q99) (Tropic.Step.cmp_link _ _ _ _ q82 q30) :);
     have q101 := (Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ (Tropic.spot_intro q4 q10 2 q6 25 rfl rfl) q32 q100 _ (@Tropic.Mag.plus q4 q10 q5 _ (@Tropic.Mag.weak q4 q10 q5 q5 q6 _ (Tropic.spot_intro q4 q10 2 q6 25 rfl rfl) q9 _
     (Tropic.spot_intro q4 q10 6 q9 25 rfl rfl) q82 q30 (@Tropic.Mag.rootMark q4 q5)) _ (@Tropic.Mag.weak q4 q10 q5 q5 q9 _ (Tropic.spot_intro q4 q10 6 q9 25 rfl rfl) _ _ q24 (Tropic.Step.promo_cmp _ _ _ _ q99)
     (Tropic.Step.cmp_link _ _ _ _ q82 q30) (@Tropic.Mag.rootMark q4 q5))) (@Tropic.checked q4 q10 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q101 :) :); have q105 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q104
     (Tropic.Step.of_zero _ _ true q87) :); have q110 := (fun (q107 : Tropic.Good q4 true true q9) => Tropic.Step.cmp_link _ _ _ _ q82 q30 (Tropic.Step.sign_zero _ _ q108 q107) :); have q112 := (fun (q83 : ¬Tropic.Cmp q4 q5 q9
     (Scale.R.val A - Scale.R.val x)) => have q103 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Lin.ofSmall _ _ true _ false _ _ q19 q83) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13)))
     (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q24 q102) :); have q106 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))) q105 _ q103 :); (Tropic.Lin.finish q4 q10 true q9 true (Tropic.Pack.spot (Nat.pow 25 6))
     (Tropic.spot_intro q4 q10 6 q9 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 4)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 10))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 13)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 10))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.spot (Nat.pow 25 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11)))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13)))))) (Tropic.Lin.plus _ _ _ _ _ q98 _ q106) 0 (@Tropic.checked q4 q10 _ 25 rfl rfl) q110 :) :);
     have q113 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q112) (Tropic.Step.cmp_link _ _ _ _ q82 q30) :); have q114 := (Tropic.Mag.plus _ _ _ _ q61 _ (@Tropic.Mag.plus q4 q10 _ _ (@Tropic.Mag.weak q4 q10 _ q5 q6 _
     (Tropic.spot_intro q4 q10 2 q6 25 rfl rfl) q9 _ (Tropic.spot_intro q4 q10 6 q9 25 rfl rfl) q82 q30 (@Tropic.Mag.twoMark q4 _)) _ (@Tropic.Mag.weak q4 q10 _ q5 q9 _ (Tropic.spot_intro q4 q10 6 q9 25 rfl rfl) _ _ q19
     (Classical.byContradiction q112) (Tropic.Step.cmp_link _ _ _ _ q82 q30) (@Tropic.Mag.twoMark q4 _))) :); have q115 := (Tropic.Mag.forceOut _ _ _ _ _ _ q19 _ _ q26 (@Iff.mp _ _ (@Iff.refl _) h) q113 _ q114
     (@Tropic.checked q4 q10 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q115 :) :); have q117 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q10 6 q9 25 rfl rfl) q116 :); have q120 := (fun (q2 : ¬Tropic.Cmp q4 q5 q6
     (Scale.R.val A - Scale.R.val x)) => have q118 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))) q117 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))
     (Tropic.Lin.ofSmall _ _ false _ true _ _ q19 q2) :); (Tropic.Lin.finish q4 q10 false q6 true (Tropic.Pack.spot (Nat.pow 25 2)) (@Tropic.spot_intro q4 _ 2 q6 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2))
     (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 5)))))) (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))))) (Tropic.Lin.plus _ _ _ _ _ q81 _ q118) 0
     (@Tropic.checked q4 q10 _ 25 rfl rfl) q30 :) :); have q121 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q120) q30 :); have q123 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q10 2 q6 25 rfl rfl) _ _ q19
     (Classical.byContradiction q120) q30 (Tropic.Mag.twoMark q4 (Scale.v L)) :); have q125 := (Tropic.Mag.forceOut _ _ _ _ _ _ q19 _ _ q26 q122 q121 _ (Tropic.Mag.plus _ _ _ _ q61 _ q123) q124 :); (Tropic.Mag.finish _ _ q125 :)
   exact Classical.byContradiction q126)

theorem Fix.half (h : t.Fix A x) : t.Fix (A/2) (x/2) := by
  unfold Fix at *
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Scale.R.val (A / 2) - Scale.R.val (x / 2)
   let q7 := Tropic.Op.inv q5 2
   have q8 := Tropic.Op.flipMul q5 (Scale.R.val A) q7 (@HDiv.hDiv (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (Scale.R.val A) (@Scale.R.val G 2)) (Tropic.Op.divRow q5 (Scale.R.val A) 2)
   have q9 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q5 2)
   have q10 := Tropic.spot_intro q5 (@Tropic.Basis.mk q5 (nat_lit 19) (@Tropic.fork q5 (nat_lit 2) (Tropic.fork q5 0 (fun h => Scale.R.val A - Scale.R.val x) (Tropic.fork q5 1 (fun h => Tropic.Step.one q5) fun h => q6)) (@Tropic.fork q5
     (nat_lit 4) (@Tropic.fork q5 (nat_lit 3) (fun (x14 : ℕ) => @HDiv.hDiv (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (Scale.R.val A) (@Scale.R.val G 2)) (fun h => Scale.R.val A)) (@Tropic.fork q5 (nat_lit 5) (fun
     (x14 : ℕ) => @HDiv.hDiv (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (Scale.R.val x) (@Scale.R.val L 2)) (fun h => Scale.R.val x))))) 3 (@HDiv.hDiv (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _
     (Scale.R.val A) (@Scale.R.val G 2)) 19 rfl rfl
   have q11 := Tropic.spot_intro q5 (@Tropic.Basis.mk q5 (nat_lit 19) (@Tropic.fork q5 (nat_lit 2) (Tropic.fork q5 0 (fun h => Scale.R.val A - Scale.R.val x) (Tropic.fork q5 1 (fun h => Tropic.Step.one q5) fun h => q6)) (@Tropic.fork q5
     (nat_lit 4) (@Tropic.fork q5 (nat_lit 3) (fun (x14 : ℕ) => @HDiv.hDiv (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (Scale.R.val A) (@Scale.R.val G 2)) (fun h => Scale.R.val A)) (@Tropic.fork q5 (nat_lit 5) (fun
     (x14 : ℕ) => @HDiv.hDiv (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (Scale.R.val x) (@Scale.R.val L 2)) (fun h => Scale.R.val x))))) 4 (Scale.R.val A) 19 rfl rfl
   have q12 := Tropic.Lin.rscale _ _ _ _ q10 _ _ q11 _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q8 q9)
   have q13 := Tropic.Op.flipMul q5 (Scale.R.val x) q7 (@HDiv.hDiv (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (Scale.R.val x) (@Scale.R.val L 2)) (Tropic.Op.divRow q5 (Scale.R.val x) 2)
   have q14 := Tropic.spot_intro q5 (@Tropic.Basis.mk q5 (nat_lit 19) (@Tropic.fork q5 (nat_lit 2) (Tropic.fork q5 0 (fun h => Scale.R.val A - Scale.R.val x) (Tropic.fork q5 1 (fun h => Tropic.Step.one q5) fun h => q6)) (@Tropic.fork q5
     (nat_lit 4) (@Tropic.fork q5 (nat_lit 3) (fun (x14 : ℕ) => @HDiv.hDiv (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (Scale.R.val A) (@Scale.R.val G 2)) (fun h => Scale.R.val A)) (@Tropic.fork q5 (nat_lit 5) (fun
     (x14 : ℕ) => @HDiv.hDiv (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (Scale.R.val x) (@Scale.R.val L 2)) (fun h => Scale.R.val x))))) 5 (@HDiv.hDiv (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _
     (Scale.R.val x) (@Scale.R.val L 2)) 19 rfl rfl
   have q15 := Tropic.spot_intro q5 (@Tropic.Basis.mk q5 (nat_lit 19) (@Tropic.fork q5 (nat_lit 2) (Tropic.fork q5 0 (fun h => Scale.R.val A - Scale.R.val x) (Tropic.fork q5 1 (fun h => Tropic.Step.one q5) fun h => q6)) (@Tropic.fork q5
     (nat_lit 4) (@Tropic.fork q5 (nat_lit 3) (fun (x14 : ℕ) => @HDiv.hDiv (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (Scale.R.val A) (@Scale.R.val G 2)) (fun h => Scale.R.val A)) (@Tropic.fork q5 (nat_lit 5) (fun
     (x14 : ℕ) => @HDiv.hDiv (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (Scale.R.val x) (@Scale.R.val L 2)) (fun h => Scale.R.val x))))) 6 (Scale.R.val x) 19 rfl rfl
   have q16 := Tropic.Lin.rscale _ _ _ _ q14 _ _ q15 _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q13 q9)
   have q17 := Tropic.Lin.rzPlus _ _ _ q12 _ (Tropic.Lin.rzNeg _ _ _ q16)
   have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q5 _ _ (@Tropic.Lin.radd q5 _ q6 _ (@Tropic.spot_intro q5 _ 2 q6 19 rfl rfl) _ _ q14 _ _ q10 (@Tropic.Op.subRow q5 _ _)) 2) _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ _ _
     (@Tropic.spot_intro q5 _ 0 _ 19 rfl rfl) _ _ q15 _ _ q11 (@Tropic.Op.subRow q5 _ _)))
   have q19 := Tropic.Lin.ofZero _ _ false q6 _ (Tropic.Lin.rzPlus _ _ _ q17 _ q18)
   have q20 := Tropic.spot_intro q5 (@Tropic.Basis.mk q5 (nat_lit 19) (@Tropic.fork q5 (nat_lit 2) (Tropic.fork q5 0 (fun h => Scale.R.val A - Scale.R.val x) (Tropic.fork q5 1 (fun h => Tropic.Step.one q5) fun h => q6)) (@Tropic.fork q5
     (nat_lit 4) (@Tropic.fork q5 (nat_lit 3) (fun (x14 : ℕ) => @HDiv.hDiv (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (Scale.R.val A) (@Scale.R.val G 2)) (fun h => Scale.R.val A)) (@Tropic.fork q5 (nat_lit 5) (fun
     (x14 : ℕ) => @HDiv.hDiv (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (Scale.R.val x) (@Scale.R.val L 2)) (fun h => Scale.R.val x))))) 0 (Scale.R.val A - Scale.R.val x) 19 rfl rfl
   have q24 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v L) (Tropic.Step.one q5) (Scale.R.val A - Scale.R.val x)) (@Iff.refl _) h
   have q29 := Tropic.spot_intro q5 (@Tropic.Basis.mk q5 (nat_lit 19) (@Tropic.fork q5 (nat_lit 2) (Tropic.fork q5 0 (fun h => Scale.R.val A - Scale.R.val x) (Tropic.fork q5 1 (fun h => Tropic.Step.one q5) fun h => q6)) (@Tropic.fork q5
     (nat_lit 4) (@Tropic.fork q5 (nat_lit 3) (fun (x14 : ℕ) => @HDiv.hDiv (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (Scale.R.val A) (@Scale.R.val G 2)) (fun h => Scale.R.val A)) (@Tropic.fork q5 (nat_lit 5) (fun
     (x14 : ℕ) => @HDiv.hDiv (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (Scale.R.val x) (@Scale.R.val L 2)) (fun h => Scale.R.val x))))) 1 (Tropic.Step.one q5) 19 rfl rfl
   have q31 := Tropic.checked q5 (@Tropic.Basis.mk q5 (nat_lit 19) (@Tropic.fork q5 (nat_lit 2) (Tropic.fork q5 0 (fun h => Scale.R.val A - Scale.R.val x) (Tropic.fork q5 1 (fun h => Tropic.Step.one q5) fun h => q6)) (@Tropic.fork q5
     (nat_lit 4) (@Tropic.fork q5 (nat_lit 3) (fun (x14 : ℕ) => @HDiv.hDiv (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (Scale.R.val A) (@Scale.R.val G 2)) (fun h => Scale.R.val A)) (@Tropic.fork q5 (nat_lit 5) (fun
     (x14 : ℕ) => @HDiv.hDiv (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (Scale.R.val x) (@Scale.R.val L 2)) (fun h => Scale.R.val x))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 19 2)))))) 19 rfl rfl
   have q33 := fun (q1 : ¬AlmostEq (Scale.v L) (Scale.R.val (A / 2)) (Scale.R.val (x / 2))) => have q23 := (fun (q22 : ¬Tropic.Cmp q5 (Scale.v L) (Tropic.Step.one q5) q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q22) :);
     have q25 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q23) (Tropic.Step.cmp_z _ _ _ _ q24) :); have q27 := (fun (q3 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q6 (Scale.R.val A - Scale.R.val x)) =>
     have q21 := (Tropic.Lin.plus _ _ _ _ _ q19 (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q20 q3) :); (Tropic.Lin.finish q5 (@Tropic.Basis.mk q5 (nat_lit 19) (@Tropic.fork q5 (nat_lit 2) (Tropic.fork q5 0
     (fun h => Scale.R.val A - Scale.R.val x) (Tropic.fork q5 1 (fun h => Tropic.Step.one q5) fun h => q6)) (@Tropic.fork q5 (nat_lit 4) (@Tropic.fork q5 (nat_lit 3) (fun (x14 : ℕ) => @HDiv.hDiv (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El
     (fixed ℝ)) _ (Scale.R.val A) (@Scale.R.val G 2)) (fun h => Scale.R.val A)) (@Tropic.fork q5 (nat_lit 5) (fun (x14 : ℕ) => @HDiv.hDiv (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (Scale.R.val x) (@Scale.R.val L 2))
     (fun h => Scale.R.val x))))) false q6 false (Tropic.Pack.spot (Nat.pow 19 2)) (@Tropic.spot_intro q5 _ 2 q6 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 19 3)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 4)) 1))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 5)) 2) (Tropic.Pack.swap (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 19 6)) 1))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 3)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))))) (Tropic.Pack.spot
     (Nat.pow 19 0))) q21 1 (@Tropic.checked q5 _ _ 19 rfl rfl) q25 :) :); have q28 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q27) q25 :); have q30 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ _ _ _ _ q29 q6 _
     (@Tropic.spot_intro q5 _ 2 q6 19 rfl rfl) (Classical.byContradiction q23) (Tropic.Step.cmp_z _ _ _ _ q24) (@Tropic.Mag.rootMark q5 _)) _ (@Tropic.Mag.weak q5 _ _ _ q6 _ (@Tropic.spot_intro q5 _ 2 q6 19 rfl rfl) _ _ q20
     (Classical.byContradiction q27) q25 (@Tropic.Mag.twoMark q5 _)) :); have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ q20 _ _ q29 q24 q28 _ q30 q31 :); (Tropic.Mag.finish _ _ q32 :)
   exact Classical.byContradiction q33)

theorem Fix.times (h : t.Fix A x) (k : t.Span B y) : t.Span (A*B) (x*y) := by
  rw [Span,mul_div_assoc]
  exact h.mul k

theorem fix_res (t : Tune G L) {a : ℝˢ} (m : L.Mod a) : t.Fix (G.res a) (L.res a) := by
  unfold Fix; (set_option backward.isDefEq.respectTransparency false in
               have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
               let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
               let q5 := Tropic.Step.two q4
               let q6 := Scale.R.val (Scale.res G a) - Scale.R.val (Scale.res L a)
               have q7 := Tropic.Op.subRow q4 a (Scale.R.val (Scale.res G a))
               let q8 := Tropic.Step.one q4
               let q9 := Tropic.Step.cost q4 (Scale.v L)
               have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
               let q11 : (Tropic.Basis q4) := { base := 13, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => a - Scale.R.val (Scale.res L a)) fun h => q8) (Tropic.fork q4 2 (fun h => q6) (Tropic.fork q4 3 (fun h =>
                                                  Scale.R.val (Scale.res L a)) fun h => Scale.R.val (Scale.res G a)))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => a - Scale.R.val (Scale.res G a)) (Tropic.fork q4 6 (fun h => a) fun h =>
                 q9)) (Tropic.fork q4 8 (fun h => Scale.v L) (Tropic.fork q4 9 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v L)))) }
               have q12 := Tropic.spot_intro q4 q11 5 (a - Scale.R.val (Scale.res G a)) 13 rfl rfl
               have q13 := Tropic.spot_intro q4 q11 4 (Scale.R.val (Scale.res G a)) 13 rfl rfl
               have q14 := Tropic.Lin.radd _ _ _ _ q12 _ _ q13 _ _ (Tropic.spot_intro q4 q11 6 a 13 rfl rfl) q7
               have q15 := Tropic.spot_intro q4 q11 0 (a - Scale.R.val (Scale.res L a)) 13 rfl rfl
               have q16 := Tropic.spot_intro q4 q11 3 (Scale.R.val (Scale.res L a)) 13 rfl rfl
               have q17 := Tropic.Op.subRow q4 a (Scale.R.val (Scale.res L a))
               have q18 := Tropic.Lin.radd _ _ _ _ q15 _ _ q16 _ _ (Tropic.spot_intro q4 q11 6 a 13 rfl rfl) q17
               have q19 := Tropic.Lin.rzPlus _ _ _ q14 _ (Tropic.Lin.rzNeg _ _ _ q18)
               have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 _ q6 _ (@Tropic.spot_intro q4 _ 2 q6 13 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 3 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 4 _ 13 rfl rfl)
                 (@Tropic.Op.subRow q4 _ _)) _ q19
               have q23 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v L) q8 (a - Scale.R.val (Scale.res L a))) (@Iff.refl _) (Tropic.Op.impApp _ _ (@Scale.res_approx L a) m)
               have q24 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q11 1 q8 13 rfl rfl)
               have q25 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q24)
               have q26 := Tropic.spot_intro q4 q11 8 (Scale.v L) 13 rfl rfl
               have q30 := fun (q28 : Tropic.Good q4 false false q9) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q28)
               have q38 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzPlus q4 q11 _ (@Tropic.Lin.rscale q4 q11 _ _ (@Tropic.spot_intro q4 q11 9 _ 13 rfl rfl) q8 _ (Tropic.spot_intro q4 q11 1 q8 13 rfl rfl) 1 2
                 (@Tropic.Op.castRow q4 2)) _ (@Tropic.Lin.radd q4 q11 _ _ (@Tropic.spot_intro q4 q11 10 _ 13 rfl rfl) _ _ q26 _ _ (@Tropic.spot_intro q4 q11 9 _ 13 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
               have q39 := Tropic.spot_intro q4 q11 10 (Tropic.Op.sub q4 2 (Scale.v L)) 13 rfl rfl
               have q40 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 (Scale.v L))) (Tropic.Op.leSub q4 2 (Scale.v L)) (Scale.two_le L)
               have q43 := fun (q37 : ¬Tropic.Promo q4 true q8 (Scale.v L)) => have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q26 q37) (Tropic.Pack.swap
                 (Tropic.Pack.spot (Nat.pow 13 10))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q39 q40) :); (Tropic.Lin.finish q4 q11 true q8 true (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.spot_intro q4 q11 1 q8 13 rfl rfl) (Tropic.Pack.plus
                                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                       (Tropic.Pack.spot (Nat.pow 13 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 10)) (Tropic.Pack.spot
                                                                                                       (Nat.pow 13 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                       (Nat.pow 13 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 10))))) (Tropic.Lin.plus _ _ _ _ _ q38 _ q41) 1
                                                                                                       (@Tropic.checked q4 q11 _ 13 rfl rfl) (Tropic.Step.pos_one q4) :)
               have q44 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q43)
               have q45 := Tropic.Step.cmp_link _ q5 _ _ q44 (Tropic.Step.cmp_z _ _ _ _ q23)
               have q46 := Tropic.Mag.weak _ _ _ _ _ _ q26 _ _ (Tropic.spot_intro q4 q11 1 q8 13 rfl rfl) (@le G L t) q45 (Tropic.Mag.rootMark q4 (Scale.v G))
               have q51 := fun (q22 : ¬Tropic.Cmp q4 (Scale.v G) a q8) => have q35 := (fun (q27 : Tropic.Cmp q4 q5 q9 q8) => have q31 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 7 q9 13 rfl rfl) _ _
                 (Tropic.spot_intro q4 q11 1 q8 13 rfl rfl) q27 q30 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q32 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q11 7 q9 13 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q25 _ q31)
                 (@Tropic.checked q4 q11 _ 13 rfl rfl) :); have q33 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 6 a 13 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 q8 13 rfl rfl) m (Tropic.Step.cmp_z _ _ _ _ q22) q32 :);
                 have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q11 1 q8 13 rfl rfl) _ _ (Tropic.spot_intro q4 q11 6 a 13 rfl rfl) q22 (Tropic.Step.cmp_z _ _ _ _ q23) _ q33 (@Tropic.checked q4 q11 _ 13 rfl rfl) :);
                 (Tropic.Mag.finish _ _ q34 :) :); have q36 := (Tropic.Mag.weak _ _ _ q5 _ _ (Tropic.spot_intro q4 q11 7 q9 13 rfl rfl) _ _ q26 (Tropic.Step.cost_ub _ _ q35) q30 (Tropic.Mag.twoMark q4 (Scale.v G)) :);
                 have q47 := (Tropic.Mag.plus _ _ _ _ q25 _ (Tropic.Mag.plus _ _ _ _ q36 _ q46) :); have q48 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q11 7 q9 13 rfl rfl) _ q47 (@Tropic.checked q4 q11 _ 13 rfl rfl) :);
                 have q49 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 6 a 13 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 q8 13 rfl rfl) m (Tropic.Step.cmp_z _ _ _ _ q22) q48 :); have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _
                 (Tropic.spot_intro q4 q11 1 q8 13 rfl rfl) _ _ (Tropic.spot_intro q4 q11 6 a 13 rfl rfl) q22 (Tropic.Step.cmp_z _ _ _ _ q23) _ q49 (@Tropic.checked q4 q11 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q50 :)
               have q52 := Tropic.Op.impApp _ _ (@Scale.res_approx G a) (Classical.byContradiction q51)
               have q53 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q8 (a - Scale.R.val (Scale.res G a))) (@Iff.refl _) q52
               have q74 := fun (q1 : ¬AlmostEq (Scale.v L) (Scale.R.val (Scale.res G a)) (Scale.R.val (Scale.res L a))) => have q55 := (fun (q54 : ¬Tropic.Cmp q4 (Scale.v L) q8 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q54) :);
                 have q56 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q55) (Tropic.Step.cmp_z _ _ _ _ q23) :); have q67 := (fun (q21 : Tropic.Cmp q4 q5 q6 (a - Scale.R.val (Scale.res G a))) =>
                 have q59 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 2 q6 13 rfl rfl) _ _ q12 q21 q56 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q61 := (fun (q57 : Tropic.Cmp q4 q5 q9 q8) =>
                 have q58 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 1 q8 13 rfl rfl) _ _ (Tropic.spot_intro q4 q11 2 q6 13 rfl rfl) (Classical.byContradiction q55) (Tropic.Step.cmp_z _ _ _ _ q23)
                 (@Tropic.Mag.forceMark q4 q11 _ _ _ (Tropic.spot_intro q4 q11 7 q9 13 rfl rfl) _ (@Tropic.Mag.plus q4 q11 _ _ q25 _ (@Tropic.Mag.weak q4 q11 _ q5 q9 _ (Tropic.spot_intro q4 q11 7 q9 13 rfl rfl) q8 _
                 (Tropic.spot_intro q4 q11 1 q8 13 rfl rfl) q57 q30 (Tropic.Mag.twoMark q4 (Scale.v G)))) (@Tropic.checked q4 q11 _ 13 rfl rfl)) :); have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _
                 (Tropic.spot_intro q4 q11 1 q8 13 rfl rfl) q53 (Tropic.Step.cmp_link _ _ _ _ q21 q56) _ (Tropic.Mag.plus _ _ _ _ q58 _ q59) (@Tropic.checked q4 q11 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q60 :) :);
                 have q62 := (Tropic.Mag.weak _ _ _ q5 _ _ (Tropic.spot_intro q4 q11 7 q9 13 rfl rfl) _ _ q26 (Tropic.Step.cost_ub _ _ q61) q30 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q63 := (Tropic.Mag.plus _ _ _ _ q25 _
                 (Tropic.Mag.plus _ _ _ _ q62 _ q46) :); have q64 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q11 7 q9 13 rfl rfl) _ q63 (@Tropic.checked q4 q11 _ 13 rfl rfl) :); have q65 := (Tropic.Mag.weak _ _ _ _ _ _
                 (Tropic.spot_intro q4 q11 1 q8 13 rfl rfl) _ _ (Tropic.spot_intro q4 q11 2 q6 13 rfl rfl) (Classical.byContradiction q55) (Tropic.Step.cmp_z _ _ _ _ q23) q64 :); have q66 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _
                 (Tropic.spot_intro q4 q11 1 q8 13 rfl rfl) q53 (Tropic.Step.cmp_link _ _ _ _ q21 q56) _ (Tropic.Mag.plus _ _ _ _ q65 _ q59) (@Tropic.checked q4 q11 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q66 :) :); have q71 := (fun
                 (q2 : ¬Tropic.Cmp q4 q5 q6 (a - Scale.R.val (Scale.res L a))) => have q68 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q12 q67) (Tropic.Pack.spot
                 (Nat.pow 13 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q15 q2) :); have q69 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q6 _ q20) _ q68 :); (Tropic.Lin.finish q4 q11 false q6 false (Tropic.Pack.spot
                 (Nat.pow 13 2)) (@Tropic.spot_intro q4 _ 2 q6 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap
                 (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))
                 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))))) (Tropic.Pack.plus (Tropic.Pack.swap
                 (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.spot (Nat.pow 13 0)))) q69 0 (@Tropic.checked q4 q11 _ 13 rfl rfl) q56 :) :); have q72 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q71) q56 :);
                 have q73 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx L a) m)) q72 _
                 (@Tropic.Mag.plus q4 q11 _ _ (@Tropic.Mag.weak q4 q11 _ _ q8 _ (Tropic.spot_intro q4 q11 1 q8 13 rfl rfl) q6 _ (Tropic.spot_intro q4 q11 2 q6 13 rfl rfl) (Classical.byContradiction q55) (Tropic.Step.cmp_z _ _ _ _ q23)
                 (@Tropic.Mag.rootMark q4 _)) _ (@Tropic.Mag.weak q4 q11 _ q5 q6 _ (Tropic.spot_intro q4 q11 2 q6 13 rfl rfl) _ _ q15 (Classical.byContradiction q71) q56 (@Tropic.Mag.twoMark q4 _))) (@Tropic.checked q4 q11 _ 13 rfl rfl) :);
                 (Tropic.Mag.finish _ _ q73 :)
               exact Classical.byContradiction q74)

theorem lift_fix (t : Tune G L) (x : L.R) : ∃ A, t.Fix A x :=
  ⟨_, by simpa using t.fix_res (a := x.val) (by (set_option backward.isDefEq.respectTransparency false in
                                                 have q2 := fun (q1 : ¬Scale.Mod L (Scale.R.val x)) => q1 (@Scale.R.mod L x)
                                                 exact Classical.byContradiction q2))⟩

end Tune
