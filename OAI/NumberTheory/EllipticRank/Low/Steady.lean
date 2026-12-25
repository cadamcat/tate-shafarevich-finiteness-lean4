-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Low.FilmSize
public import OAI.NumberTheory.RankCircuits.HX.BarDepth

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

attribute [local instance] topSmall

variable {r : Reel} {h : Hall r} {a b c : r.sig.Wire}
open Obj Cable

variable {t : Tune r.G r.L}

section
variable {G L : Scale}

namespace Tune

variable (t : Tune G L)

/-- Time lift to High. Not required jointly legal. -/
def climb (_t : Tune G L) (x : L.R) : G.R := G.res x

theorem climb_add (x y) : t.climb (x+y) = t.climb x + t.climb y :=
  Scale.res_add (x := x.val) (y := y.val) (by (set_option backward.isDefEq.respectTransparency false in
                                               have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                               let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                               let q4 := Tropic.Step.one q3
                                               let q7 := Tropic.Step.cost q3 (Scale.v L)
                                               have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                               have q9 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q7) (Tropic.fork q3 1 (fun h => q4) fun h => Scale.v L)) (Tropic.fork q3 3 (fun h =>
                                                 Scale.R.val x) (Tropic.fork q3 4 (fun h => 2) fun h => Tropic.Op.sub q3 2 (Scale.v L))) }) 1 q4 11 rfl rfl
                                               have q10 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q9)
                                               have q12 := Tropic.Lin.ofZero _ _ true q4 _ (@Tropic.Lin.rzPlus q3 _ _ (@Tropic.Lin.rscale q3 _ _ _ (@Tropic.spot_intro q3 _ 4 _ 11 rfl rfl) q4 _ q9 1 2 (@Tropic.Op.castRow q3 2)) _
                                                 (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 5 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 2 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 4 _ 11 rfl rfl) (@Tropic.Op.subRow q3 _ _)))
                                               have q13 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q7) (Tropic.fork q3 1 (fun h => q4) fun h => Scale.v L)) (Tropic.fork q3 3 (fun h =>
                                                 Scale.R.val x) (Tropic.fork q3 4 (fun h => 2) fun h => Tropic.Op.sub q3 2 (Scale.v L))) }) 2 (Scale.v L) 11 rfl rfl
                                               have q14 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q7) (Tropic.fork q3 1 (fun h => q4) fun h => Scale.v L)) (Tropic.fork q3 3 (fun h =>
                                                 Scale.R.val x) (Tropic.fork q3 4 (fun h => 2) fun h => Tropic.Op.sub q3 2 (Scale.v L))) }) 5 (Tropic.Op.sub q3 2 (Scale.v L)) 11 rfl rfl
                                               have q15 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 2 (Scale.v L))) (Tropic.Op.leSub q3 2 (Scale.v L)) (Scale.two_le L)
                                               have q18 := fun (q11 : ¬Tropic.Promo q3 true q4 (Scale.v L)) => have q16 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
                                                 (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q13 q11) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q14 q15) :);
                                                 (Tropic.Lin.finish q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q7) (Tropic.fork q3 1 (fun h => q4) fun h => Scale.v L)) (Tropic.fork q3 3 (fun h => Scale.R.val x)
                                                    (Tropic.fork q3 4 (fun h => 2) fun h => Tropic.Op.sub q3 2 (Scale.v L))) }) true q4 true (Tropic.Pack.spot (Nat.pow 11 1)) q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                    (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Lin.plus _ _ _ _ _ q12 _ q16) 1 (@Tropic.checked q3 _ _ 11 rfl rfl) (Tropic.Step.pos_one q3) :)
                                               have q19 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q18)
                                               let q20 := Tropic.Step.two q3
                                               have q25 := fun (q23 : Tropic.Good q3 false false q7) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q23)
                                               have q27 := Tropic.Mag.ofUnit q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q7) (Tropic.fork q3 1 (fun h => q4) fun h => Scale.v L)) (Tropic.fork q3 3 (fun h =>
                                                 Scale.R.val x) (Tropic.fork q3 4 (fun h => 2) fun h => Tropic.Op.sub q3 2 (Scale.v L))) }) (Scale.v G) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q10
                                               have q35 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q7) (Tropic.fork q3 1 (fun h => q4) fun h => Scale.v L)) (Tropic.fork q3 3 (fun h =>
                                                 Scale.R.val x) (Tropic.fork q3 4 (fun h => 2) fun h => Tropic.Op.sub q3 2 (Scale.v L))) }) 3 (Scale.R.val x) 11 rfl rfl
                                               have q37 := Tropic.checked q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q7) (Tropic.fork q3 1 (fun h => q4) fun h => Scale.v L)) (Tropic.fork q3 3 (fun h =>
                                                 Scale.R.val x) (Tropic.fork q3 4 (fun h => 2) fun h => Tropic.Op.sub q3 2 (Scale.v L))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) 11 rfl rfl
                                               have q39 := fun (q1 : ¬Scale.Mod G (Scale.R.val x)) => have q5 := (Tropic.Step.cmp_z q3 (Scale.v G) (Scale.R.val x) q4 q1 :); have q6 := (Tropic.Step.cmp_link q3 (Scale.v L) (Scale.R.val x) q4
                                                 (@Scale.R.mod L x) q5 :); have q21 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q3 _ 2 _ 11 rfl rfl) _ _ q9 (@le G L t) (Tropic.Step.cmp_link _ q20 _ _ q19 q6) (Tropic.Mag.rootMark q3
                                                 (Scale.v G)) :); have q31 := (fun (q22 : Tropic.Cmp q3 q20 q7 q4) => have q26 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 q7 11 rfl rfl) _ _ q9 q22 q25 (Tropic.Mag.twoMark q3
                                                 (Scale.v G)) :); have q28 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 q7 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q27 _ q26) (@Tropic.checked q3 _ _ 11 rfl rfl) :);
                                                 have q29 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q3 _ 3 _ 11 rfl rfl) _ _ q9 (@Scale.R.mod L x) q5 q28 :); have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ q9 _ _
                                                 (@Tropic.spot_intro q3 _ 3 _ 11 rfl rfl) q1 q6 _ q29 (@Tropic.checked q3 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q30 :) :); have q32 := (Tropic.Mag.weak _ _ _ q20 _ _
                                                 (@Tropic.spot_intro q3 _ 0 q7 11 rfl rfl) _ _ q13 (Tropic.Step.cost_ub _ _ q31) q25 (Tropic.Mag.twoMark q3 (Scale.v G)) :); have q33 := (Tropic.Mag.plus _ _ _ _ q21 _ q32 :);
                                                 have q34 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 _ 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q27 _ q33) (@Tropic.checked q3 _ _ 11 rfl rfl) :);
                                                 have q36 := (Tropic.Mag.weak _ _ _ _ _ _ q35 _ _ q9 (@Scale.R.mod L x) q5 q34 :); have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _ q9 _ _ q35 q1 q6 _ q36 q37 :); (Tropic.Mag.finish _ _ q38 :)
                                               exact Classical.byContradiction q39)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                          have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                          let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                                          let q4 := Tropic.Step.one q3
                                                                                          let q7 := Tropic.Step.cost q3 (Scale.v L)
                                                                                          have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                          have q9 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q7) (Tropic.fork q3 1 (fun h => q4) fun h =>
                                                                                                                               Scale.v L)) (Tropic.fork q3 3 (fun h => Scale.R.val y) (Tropic.fork q3 4 (fun h => 2) fun h => Tropic.Op.sub q3 2
                                                                                            (Scale.v L))) }) 1 q4 11 rfl rfl
                                                                                          have q10 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q9)
                                                                                          have q12 := Tropic.Lin.ofZero _ _ true q4 _ (@Tropic.Lin.rzPlus q3 _ _ (@Tropic.Lin.rscale q3 _ _ _
                                                                                            (@Tropic.spot_intro q3 _ 4 _ 11 rfl rfl) q4 _ q9 1 2 (@Tropic.Op.castRow q3 2)) _ (@Tropic.Lin.radd q3 _ _ _
                                                                                            (@Tropic.spot_intro q3 _ 5 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 2 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 4 _ 11 rfl rfl)
                                                                                            (@Tropic.Op.subRow q3 _ _)))
                                                                                          have q13 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q7) (Tropic.fork q3 1 (fun h => q4) fun h =>
                                                                                                                                Scale.v L)) (Tropic.fork q3 3 (fun h => Scale.R.val y) (Tropic.fork q3 4 (fun h => 2) fun h =>
                                                                                            Tropic.Op.sub q3 2 (Scale.v L))) }) 2 (Scale.v L) 11 rfl rfl
                                                                                          have q14 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q7) (Tropic.fork q3 1 (fun h => q4) fun h =>
                                                                                                                                Scale.v L)) (Tropic.fork q3 3 (fun h => Scale.R.val y) (Tropic.fork q3 4 (fun h => 2) fun h =>
                                                                                            Tropic.Op.sub q3 2 (Scale.v L))) }) 5 (Tropic.Op.sub q3 2 (Scale.v L)) 11 rfl rfl
                                                                                          have q15 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 2 (Scale.v L))) (Tropic.Op.leSub q3 2 (Scale.v L)) (Scale.two_le L)
                                                                                          have q18 := fun (q11 : ¬Tropic.Promo q3 true q4 (Scale.v L)) => have q16 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                            (Nat.pow 11 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q13 q11) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))
                                                                                            (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q14 q15) :);
                                                                                            (Tropic.Lin.finish q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q7) (Tropic.fork q3 1 (fun h => q4) fun h => Scale.v L))
                                                                                                                       (Tropic.fork q3 3 (fun h => Scale.R.val y) (Tropic.fork q3 4 (fun h => 2) fun h => Tropic.Op.sub q3 2
                                                                                               (Scale.v L))) }) true q4 true (Tropic.Pack.spot (Nat.pow 11 1)) q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                                                               (Tropic.Pack.spot (Nat.pow 11 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus
                                                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))))
                                                                                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))))
                                                                                               (Tropic.Lin.plus _ _ _ _ _ q12 _ q16) 1 (@Tropic.checked q3 _ _ 11 rfl rfl) (Tropic.Step.pos_one q3) :)
                                                                                          have q19 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q18)
                                                                                          let q20 := Tropic.Step.two q3
                                                                                          have q25 := fun (q23 : Tropic.Good q3 false false q7) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q23)
                                                                                          have q27 := Tropic.Mag.ofUnit q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q7) (Tropic.fork q3 1 (fun h => q4) fun h =>
                                                                                                                                Scale.v L)) (Tropic.fork q3 3 (fun h => Scale.R.val y) (Tropic.fork q3 4 (fun h => 2) fun h =>
                                                                                            Tropic.Op.sub q3 2 (Scale.v L))) }) (Scale.v G) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q10
                                                                                          have q35 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q7) (Tropic.fork q3 1 (fun h => q4) fun h =>
                                                                                                                                Scale.v L)) (Tropic.fork q3 3 (fun h => Scale.R.val y) (Tropic.fork q3 4 (fun h => 2) fun h =>
                                                                                            Tropic.Op.sub q3 2 (Scale.v L))) }) 3 (Scale.R.val y) 11 rfl rfl
                                                                                          have q37 := Tropic.checked q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q7) (Tropic.fork q3 1 (fun h => q4) fun h =>
                                                                                                                             Scale.v L)) (Tropic.fork q3 3 (fun h => Scale.R.val y) (Tropic.fork q3 4 (fun h => 2) fun h => Tropic.Op.sub q3 2
                                                                                            (Scale.v L))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))
                                                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) 11 rfl rfl
                                                                                          have q39 := fun (q1 : ¬Scale.Mod G (Scale.R.val y)) => have q5 := (Tropic.Step.cmp_z q3 (Scale.v G) (Scale.R.val y) q4 q1 :);
                                                                                            have q6 := (Tropic.Step.cmp_link q3 (Scale.v L) (Scale.R.val y) q4 (@Scale.R.mod L y) q5 :); have q21 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                            (@Tropic.spot_intro q3 _ 2 _ 11 rfl rfl) _ _ q9 (@le G L t) (Tropic.Step.cmp_link _ q20 _ _ q19 q6) (Tropic.Mag.rootMark q3 (Scale.v G)) :);
                                                                                            have q31 := (fun (q22 : Tropic.Cmp q3 q20 q7 q4) => have q26 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                            (@Tropic.spot_intro q3 _ 0 q7 11 rfl rfl) _ _ q9 q22 q25 (Tropic.Mag.twoMark q3 (Scale.v G)) :); have q28 := (Tropic.Mag.forceMark _ _ _ _ _
                                                                                            (@Tropic.spot_intro q3 _ 0 q7 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q27 _ q26) (@Tropic.checked q3 _ _ 11 rfl rfl) :);
                                                                                            have q29 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q3 _ 3 _ 11 rfl rfl) _ _ q9 (@Scale.R.mod L y) q5 q28 :);
                                                                                            have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ q9 _ _ (@Tropic.spot_intro q3 _ 3 _ 11 rfl rfl) q1 q6 _ q29 (@Tropic.checked q3 _ _ 11 rfl rfl) :);
                                                                                            (Tropic.Mag.finish _ _ q30 :) :); have q32 := (Tropic.Mag.weak _ _ _ q20 _ _ (@Tropic.spot_intro q3 _ 0 q7 11 rfl rfl) _ _ q13
                                                                                            (Tropic.Step.cost_ub _ _ q31) q25 (Tropic.Mag.twoMark q3 (Scale.v G)) :); have q33 := (Tropic.Mag.plus _ _ _ _ q21 _ q32 :);
                                                                                            have q34 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 _ 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q27 _ q33)
                                                                                            (@Tropic.checked q3 _ _ 11 rfl rfl) :); have q36 := (Tropic.Mag.weak _ _ _ _ _ _ q35 _ _ q9 (@Scale.R.mod L y) q5 q34 :);
                                                                                            have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _ q9 _ _ q35 q1 q6 _ q36 q37 :); (Tropic.Mag.finish _ _ q38 :)
                                                                                          exact Classical.byContradiction q39))

theorem climb_pos {x} (h : 0 ≤ x) : 0 ≤ t.climb x := by unfold climb; (set_option backward.isDefEq.respectTransparency false in
                                                                       let q2 := Scale.res G (Scale.R.val x)
                                                                       have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                       let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                       let q6 := Tropic.Step.one q5
                                                                       let q8 := Scale.R.val q2
                                                                       let q9 := Scale.R.val x - q8
                                                                       have q11 := Tropic.Op.subRow q5 (Tropic.Step.zero q5) (Scale.R.val x)
                                                                       let q12 := Tropic.Step.cost q5 (Scale.v L)
                                                                       have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                       let q14 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q8
                                                                       let q15 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val L 0) (Scale.R.val x)
                                                                       let q16 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q12) fun h => q6) (Tropic.fork q5 2 (fun h =>
                                                                                                          Scale.v L) (Tropic.fork q5 3 (fun h => Scale.R.val x) fun h => 2))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Op.sub q5 2
                                                                         (Scale.v L)) (Tropic.fork q5 6 (fun h => q14) fun h => q8)) (Tropic.fork q5 8 (fun h => Tropic.Step.zero q5) (Tropic.fork q5 9 (fun h => q9) fun h => q15))) }
                                                                       have q17 := Tropic.spot_intro q5 q16 3 (Scale.R.val x) 11 rfl rfl
                                                                       have q18 := Tropic.spot_intro q5 q16 8 (Tropic.Step.zero q5) 11 rfl rfl
                                                                       have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q16 10 q15 11 rfl rfl) _ _ q17 _ _ q18 q11
                                                                       have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q16 9 q9 11 rfl rfl) _ _ (Tropic.spot_intro q5 q16 7 q8 11 rfl rfl) _ _ q17 (Tropic.Op.subRow q5
                                                                         (Scale.R.val x) q8)
                                                                       have q21 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q19 _ q20)
                                                                       have q22 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q5))
                                                                       have q23 := Tropic.Lin.plus _ _ _ _ _ q21 (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q18 q22)
                                                                       have q26 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) (Tropic.Step.zero q5))
                                                                       have q27 := @Iff.mp _ (Tropic.Good q5 true false (Scale.R.val x)) (@RTrop.le L 0 x) h
                                                                       have q28 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q18 q26) (Tropic.Pack.spot (Nat.pow 11 3))
                                                                         (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q17 q27)
                                                                       have q29 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q16 _ q15 _ (@Tropic.Lin.rzNeg q5 q16 _ q19)) _ q28
                                                                       have q31 := fun (q25 : ¬Tropic.Good q5 true true q15) => Tropic.Lin.finish q5 q16 true q15 true (Tropic.Pack.spot (Nat.pow 11 10))
                                                                         (Tropic.spot_intro q5 q16 10 q15 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 10))
                                                                         (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8)))
                                                                         (Tropic.Pack.spot (Nat.pow 11 3)))) q29 0 (@Tropic.checked q5 q16 _ 11 rfl rfl) q25
                                                                       have q33 := fun (q24 : Tropic.Promo q5 true q8 q15) => Tropic.Step.promo_sign _ _ _ _ q24 (Classical.byContradiction q31)
                                                                       have q34 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q16 10 q15 11 rfl rfl) q33
                                                                       let q45 := Tropic.Step.two q5
                                                                       have q47 := Iff.refl (@Not (@Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 0) q8))
                                                                       have q59 := Tropic.Lin.ofZero _ _ false q14 _ (@Tropic.Lin.rzNeg q5 q16 _ (@Tropic.Lin.radd q5 q16 q14 _ (Tropic.spot_intro q5 q16 6 q14 11 rfl rfl) q8 _
                                                                         (Tropic.spot_intro q5 q16 7 q8 11 rfl rfl) _ _ q18 (@Tropic.Op.subRow q5 _ q8)))
                                                                       have q71 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q16 1 q6 11 rfl rfl)
                                                                       have q72 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q71)
                                                                       have q73 := Tropic.spot_intro q5 q16 2 (Scale.v L) 11 rfl rfl
                                                                       have q75 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzPlus q5 q16 _ (@Tropic.Lin.rscale q5 q16 _ _ (@Tropic.spot_intro q5 q16 4 _ 11 rfl rfl) q6 _
                                                                         (Tropic.spot_intro q5 q16 1 q6 11 rfl rfl) 1 2 (@Tropic.Op.castRow q5 2)) _ (@Tropic.Lin.radd q5 q16 _ _ (@Tropic.spot_intro q5 q16 5 _ 11 rfl rfl) _ _ q73 _ _
                                                                         (@Tropic.spot_intro q5 q16 4 _ 11 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
                                                                       have q76 := Tropic.spot_intro q5 q16 5 (Tropic.Op.sub q5 2 (Scale.v L)) 11 rfl rfl
                                                                       have q77 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 2 (Scale.v L))) (Tropic.Op.leSub q5 2 (Scale.v L)) (Scale.two_le L)
                                                                       have q80 := fun (q74 : ¬Tropic.Promo q5 true q6 (Scale.v L)) => have q78 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
                                                                         (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q73 q74) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q76 q77) :);
                                                                         (Tropic.Lin.finish q5 q16 true q6 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q5 q16 1 q6 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                            (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2)))
                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))))
                                                                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))))
                                                                            (Tropic.Lin.plus _ _ _ _ _ q75 _ q78) 1 (@Tropic.checked q5 q16 _ 11 rfl rfl) (Tropic.Step.pos_one q5) :)
                                                                       have q81 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q80)
                                                                       have q86 := fun (q84 : Tropic.Good q5 false false q12) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q84)
                                                                       have q97 := fun (q1 : ¬0 ≤ q2) => have q38 := (fun (q37 : Tropic.Good q5 true false q8) => q1 (@Iff.mpr _ _ (@RTrop.le G _ q2) q37) :); have q40 := (fun
                                                                         (q10 : ¬Tropic.Promo q5 true q8 q9) => have q35 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q16 9 q9 11 rfl rfl) q10 :);
                                                                         have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))) q34 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))) q35 :);
                                                                         (Tropic.Lin.finish q5 q16 true q8 false (Tropic.Pack.spot (Nat.pow 11 7)) (@Tropic.spot_intro q5 _ 7 q8 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 10)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                         (Nat.pow 11 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 9)) (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                         (Nat.pow 11 3))))) (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                         (Nat.pow 11 9))))) (Tropic.Lin.plus _ _ _ _ _ q23 _ q36) 0 (@Tropic.checked q5 q16 _ 11 rfl rfl) q38 :) :); have q41 := (Tropic.Step.promo_cmp _ _ _ _
                                                                         (Classical.byContradiction q40) :); have q44 := (fun (q42 : Tropic.Good q5 false false q8) => have q43 := (@Iff.mpr _ (Tropic.Good q5 true false q8) (@RTrop.le G 0 q2)
                                                                         (Tropic.Step.of_zero q5 q8 false q42) :); (q1 q43 :) :); have q51 := (fun (q48 : @Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 0) q8) =>
                                                                         have q49 := (Tropic.Step.of_zero q5 q8 false (@Iff.mp _ _ (@Tropic.Op.eqZero q5 q8) q48) :); have q50 := (@Iff.mpr _ (Tropic.Good q5 true false q8)
                                                                         (@RTrop.le G 0 q2) q49 :); (q1 q50 :) :); have q52 := (Tropic.Op.impApp _ _ (@Scale.R.gap G 0 q2) (Iff.mpr q47 q51) :); have q54 := (fun (q46 : ¬Tropic.Cmp q5
                                                                         (Scale.v G) q6 q14) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 q14) (@Iff.refl _) q52 (@Iff.mpr _ _ (@Iff.refl _) q46) :); have q55 := (Tropic.Step.cmp_link q5
                                                                         (Scale.v G) q8 q6 (@Scale.R.mod G q2) q44 :); have q56 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 1 q6 11 rfl rfl) _ _
                                                                         (Tropic.spot_intro q5 q16 6 q14 11 rfl rfl) (Classical.byContradiction q54) q55 (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q57 := (Tropic.Mag.weak _ _ _ q45 _ _
                                                                         (Tropic.spot_intro q5 q16 7 q8 11 rfl rfl) _ _ (Tropic.spot_intro q5 q16 9 q9 11 rfl rfl) q41 q44 (Tropic.Mag.twoMark q5 (Scale.v G)) :);
                                                                         have q62 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q54) q55 :); have q64 := (fun (q58 : ¬Tropic.Cmp q5 q45 q14 q8) =>
                                                                         have q60 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q16 7 q8 11 rfl rfl) q58 :); have q61 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                         (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Lin.ofGood _ _ false q14 true _ _ q18 rfl) (Tropic.Pack.spot (Nat.pow 11 7)) q60 :);
                                                                         (Tropic.Lin.finish q5 q16 false q14 true (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.spot_intro q5 q16 6 q14 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8)))))
                                                                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Pack.spot (Nat.pow 11 7)))) (Tropic.Lin.plus _ _ _ _ _ q59 _ q61) 0
                                                                         (@Tropic.checked q5 q16 _ 11 rfl rfl) q62 :) :); have q65 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 6 q14 11 rfl rfl) _ _
                                                                         (Tropic.spot_intro q5 q16 7 q8 11 rfl rfl) (Classical.byContradiction q64) q62 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q66 := (Tropic.Mag.plus _ _ _ _ q56 _
                                                                         (Tropic.Mag.plus _ _ _ _ q57 _ q65) :); have q68 := (fun (q7 : ¬Tropic.Cmp q5 (Scale.v G) q6 q9) => have q67 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                         (@Tropic.spot_intro q5 _ 9 q9 11 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 1 q6 11 rfl rfl) q7 (Tropic.Step.cmp_link _ q45 _ _ q41 q44) _ q66
                                                                         (@Tropic.checked q5 q16 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q67 :) :); have q70 := (fun (q3 : Tropic.Cmp q5 (Scale.v G) (Scale.R.val x) q6) => @Iff.mp _
                                                                         (¬Tropic.Cmp q5 (Scale.v G) q6 q9) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) q3) (Classical.byContradiction q68) :);
                                                                         have q82 := (Tropic.Mag.weak _ _ _ _ _ _ q73 _ _ (Tropic.spot_intro q5 q16 1 q6 11 rfl rfl) (@le G L t) (Tropic.Step.cmp_link _ q45 _ _ q81 q55)
                                                                         (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q91 := (fun (q83 : Tropic.Cmp q5 q45 q12 q6) => have q87 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                         (Tropic.spot_intro q5 q16 0 q12 11 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q6 11 rfl rfl) q83 q86 (Tropic.Mag.twoMark q5 (Scale.v G)) :);
                                                                         have q88 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q16 0 q12 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q72 _ q87) (@Tropic.checked q5 q16 _ 11 rfl rfl) :);
                                                                         have q89 := (Tropic.Mag.weak _ _ _ _ _ _ q17 _ _ (Tropic.spot_intro q5 q16 1 q6 11 rfl rfl) (@Scale.R.mod L x) (Tropic.Step.cmp_z _ _ _ _ q70) q88 :);
                                                                         have q90 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 1 q6 11 rfl rfl) _ _ q17 q70 q55 _ q89 (@Tropic.checked q5 q16 _ 11 rfl rfl) :);
                                                                         (Tropic.Mag.finish _ _ q90 :) :); have q92 := (Tropic.Mag.weak _ _ _ q45 _ _ (Tropic.spot_intro q5 q16 0 q12 11 rfl rfl) _ _ q73 (Tropic.Step.cost_ub _ _ q91) q86
                                                                         (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q93 := (Tropic.Mag.plus _ _ _ _ q72 _ (Tropic.Mag.plus _ _ _ _ q82 _ q92) :); have q94 := (Tropic.Mag.forceMark _ _ _ _ _
                                                                         (Tropic.spot_intro q5 q16 0 q12 11 rfl rfl) _ q93 (@Tropic.checked q5 q16 _ 11 rfl rfl) :); have q95 := (Tropic.Mag.weak _ _ _ _ _ _ q17 _ _
                                                                         (Tropic.spot_intro q5 q16 1 q6 11 rfl rfl) (@Scale.R.mod L x) (Tropic.Step.cmp_z _ _ _ _ q70) q94 :); have q96 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                         (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) _ _ (@Tropic.spot_intro _ _ 3 _ 11 rfl rfl) q70 q55 _ q95 (@Tropic.checked q5 q16 _ 11 rfl rfl) :);
                                                                         (Tropic.Mag.finish _ _ q96 :)
                                                                       exact Classical.byContradiction q97)
theorem climb_nonpos {x} (h : x ≤ 0) : t.climb x ≤ 0 := by unfold climb; (set_option backward.isDefEq.respectTransparency false in
                                                                          have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                          let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                          let q5 := Tropic.Step.one q4
                                                                          let q7 := Scale.R.val (Scale.res G (Scale.R.val x))
                                                                          let q8 := Scale.R.val x - q7
                                                                          have q10 := Tropic.Op.subRow q4 (Scale.R.val x) (Tropic.Step.zero q4)
                                                                          let q11 := Tropic.Step.cost q4 (Scale.v L)
                                                                          have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                          let q13 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q7 (@Scale.R.val G 0)
                                                                          let q14 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val x) (@Scale.R.val L 0)
                                                                          let q15 : (Tropic.Basis q4) := { base := 11, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q11) fun h => q5) (Tropic.fork q4 2 (fun h =>
                                                                                                             Scale.v L) (Tropic.fork q4 3 (fun h => Scale.R.val x) fun h => 2))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h =>
                                                                            Tropic.Op.sub q4 2 (Scale.v L)) (Tropic.fork q4 6 (fun h => q13) fun h => Tropic.Step.zero q4)) (Tropic.fork q4 8 (fun h => q7) (Tropic.fork q4 9 (fun h => q8)
                                                                            fun h => q14))) }
                                                                          have q16 := Tropic.spot_intro q4 q15 7 (Tropic.Step.zero q4) 11 rfl rfl
                                                                          have q17 := Tropic.spot_intro q4 q15 3 (Scale.R.val x) 11 rfl rfl
                                                                          have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q15 10 q14 11 rfl rfl) _ _ q16 _ _ q17 q10
                                                                          have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q15 9 q8 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 8 q7 11 rfl rfl) _ _ q17 (Tropic.Op.subRow q4
                                                                            (Scale.R.val x) q7)
                                                                          have q20 := Tropic.Lin.rzPlus _ _ _ q18 _ (Tropic.Lin.rzNeg _ _ _ q19)
                                                                          have q21 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) (Tropic.Step.zero q4))
                                                                          have q22 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q20) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7)))
                                                                            (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q16 q21)
                                                                          have q25 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q4))
                                                                          have q26 := @Iff.mp _ (Tropic.Good q4 true true (Scale.R.val x)) (@RTrop.le L x 0) h
                                                                          have q27 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q16 q25) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))
                                                                            (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q17 q26)
                                                                          have q28 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q15 _ q14 _ (@Tropic.Lin.rzNeg q4 q15 _ q18)) _ q27
                                                                          have q30 := fun (q24 : ¬Tropic.Good q4 true true q14) => Tropic.Lin.finish q4 q15 true q14 true (Tropic.Pack.spot (Nat.pow 11 10))
                                                                            (Tropic.spot_intro q4 q15 10 q14 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 10))
                                                                            (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.swap
                                                                            (Tropic.Pack.spot (Nat.pow 11 3))))) q28 0 (@Tropic.checked q4 q15 _ 11 rfl rfl) q24
                                                                          have q32 := fun (q23 : Tropic.Promo q4 true q7 q14) => Tropic.Step.promo_sign _ _ _ _ q23 (Classical.byContradiction q30)
                                                                          have q33 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q15 10 q14 11 rfl rfl) q32
                                                                          let q44 := Tropic.Step.two q4
                                                                          have q52 := Tropic.Lin.ofZero _ _ false q13 _ (@Tropic.Lin.rzNeg q4 q15 _ (@Tropic.Lin.radd q4 q15 q13 _ (Tropic.spot_intro q4 q15 6 q13 11 rfl rfl) _ _ q16 q7 _
                                                                            (Tropic.spot_intro q4 q15 8 q7 11 rfl rfl) (@Tropic.Op.subRow q4 q7 _)))
                                                                          have q53 := Tropic.Lin.ofGood _ _ false q13 false _ _ q16 rfl
                                                                          have q65 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q15 1 q5 11 rfl rfl)
                                                                          have q66 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q65)
                                                                          have q67 := Tropic.spot_intro q4 q15 2 (Scale.v L) 11 rfl rfl
                                                                          have q69 := Tropic.Lin.ofZero _ _ true q5 _ (@Tropic.Lin.rzPlus q4 q15 _ (@Tropic.Lin.rscale q4 q15 _ _ (@Tropic.spot_intro q4 q15 4 _ 11 rfl rfl) q5 _
                                                                            (Tropic.spot_intro q4 q15 1 q5 11 rfl rfl) 1 2 (@Tropic.Op.castRow q4 2)) _ (@Tropic.Lin.radd q4 q15 _ _ (@Tropic.spot_intro q4 q15 5 _ 11 rfl rfl) _ _ q67 _ _
                                                                            (@Tropic.spot_intro q4 q15 4 _ 11 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
                                                                          have q70 := Tropic.spot_intro q4 q15 5 (Tropic.Op.sub q4 2 (Scale.v L)) 11 rfl rfl
                                                                          have q71 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 (Scale.v L))) (Tropic.Op.leSub q4 2 (Scale.v L)) (Scale.two_le L)
                                                                          have q74 := fun (q68 : ¬Tropic.Promo q4 true q5 (Scale.v L)) => have q72 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
                                                                            (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q67 q68) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q70 q71) :);
                                                                            (Tropic.Lin.finish q4 q15 true q5 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q4 q15 1 q5 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                               (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2)))
                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))))
                                                                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))))
                                                                               (Tropic.Lin.plus _ _ _ _ _ q69 _ q72) 1 (@Tropic.checked q4 q15 _ 11 rfl rfl) (Tropic.Step.pos_one q4) :)
                                                                          have q75 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q74)
                                                                          have q80 := fun (q78 : Tropic.Good q4 false false q11) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q78)
                                                                          have q91 := fun (q1 : ¬Scale.res G (Scale.R.val x) ≤ 0) => have q37 := (fun (q36 : Tropic.Good q4 true true q7) => q1 (@Iff.mpr _ _ (@RTrop.le G _ _) q36) :);
                                                                            have q39 := (fun (q9 : ¬Tropic.Promo q4 false q7 q8) => have q34 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q15 9 q8 11 rfl rfl) q9 :);
                                                                            have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))) q33 (Tropic.Pack.spot (Nat.pow 11 9)) q34 :);
                                                                            (Tropic.Lin.finish q4 q15 true q7 true (Tropic.Pack.spot (Nat.pow 11 8)) (@Tropic.spot_intro q4 _ 8 q7 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 10)) (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                            (Nat.pow 11 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 9)) (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Pack.swap
                                                                            (Tropic.Pack.spot (Nat.pow 11 3)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10)))
                                                                            (Tropic.Pack.spot (Nat.pow 11 9)))) (Tropic.Lin.plus _ _ _ _ _ q22 _ q35) 0 (@Tropic.checked q4 q15 _ 11 rfl rfl) q37 :) :);
                                                                            have q40 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q39) :); have q43 := (fun (q41 : Tropic.Good q4 false false q7) => have q42 := (@Iff.mpr _
                                                                            (Tropic.Good q4 true true q7) (@RTrop.le G (Scale.res G (Scale.R.val x)) 0) (Tropic.Step.of_zero q4 q7 true q41) :); (q1 q42 :) :); have q47 := (fun
                                                                            (q45 : ¬Tropic.Cmp q4 (Scale.v G) q5 q13) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 q13) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.R.gap G _ _) (@Iff.mpr _ _
                                                                            (@Iff.refl _) q43)) (@Iff.mpr _ _ (@Iff.refl _) q45) :); have q48 := (Tropic.Step.cmp_link q4 (Scale.v G) q7 q5 (@Scale.R.mod G (Scale.res G
                                                                            (Scale.R.val x))) q43 :); have q49 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 1 q5 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 6 q13 11 rfl rfl)
                                                                            (Classical.byContradiction q47) q48 (Tropic.Mag.rootMark q4 (Scale.v G)) :); have q50 := (Tropic.Mag.weak _ _ _ q44 _ _
                                                                            (Tropic.spot_intro q4 q15 8 q7 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 9 q8 11 rfl rfl) q40 q43 (Tropic.Mag.twoMark q4 (Scale.v G)) :);
                                                                            have q56 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q47) q48 :); have q58 := (fun (q51 : ¬Tropic.Cmp q4 q44 q13 q7) =>
                                                                            have q54 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q15 8 q7 11 rfl rfl) q51 :); have q55 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                            (Nat.pow 11 7)) q53 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))) q54 :); (Tropic.Lin.finish q4 q15 false q13 true (Tropic.Pack.spot (Nat.pow 11 6))
                                                                            (Tropic.spot_intro q4 q15 6 q13 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6))
                                                                            (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.swap
                                                                            (Tropic.Pack.spot (Nat.pow 11 8))))) (Tropic.Lin.plus _ _ _ _ _ q52 _ q55) 0 (@Tropic.checked q4 q15 _ 11 rfl rfl) q56 :) :);
                                                                            have q59 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 6 q13 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 8 q7 11 rfl rfl)
                                                                            (Classical.byContradiction q58) q56 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q60 := (Tropic.Mag.plus _ _ _ _ q49 _ (Tropic.Mag.plus _ _ _ _ q50 _ q59) :);
                                                                            have q62 := (fun (q6 : ¬Tropic.Cmp q4 (Scale.v G) q5 q8) => have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 9 q8 11 rfl rfl) _ _
                                                                            (@Tropic.spot_intro q4 _ 1 q5 11 rfl rfl) q6 (Tropic.Step.cmp_link _ q44 _ _ q40 q43) _ q60 (@Tropic.checked q4 q15 _ 11 rfl rfl) :);
                                                                            (Tropic.Mag.finish _ _ q61 :) :); have q64 := (fun (q2 : Tropic.Cmp q4 (Scale.v G) (Scale.R.val x) q5) => @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q5 q8) (@Iff.refl _)
                                                                            (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) q2) (Classical.byContradiction q62) :); have q76 := (Tropic.Mag.weak _ _ _ _ _ _ q67 _ _
                                                                            (Tropic.spot_intro q4 q15 1 q5 11 rfl rfl) (@le G L t) (Tropic.Step.cmp_link _ q44 _ _ q75 q48) (Tropic.Mag.rootMark q4 (Scale.v G)) :); have q85 := (fun
                                                                            (q77 : Tropic.Cmp q4 q44 q11 q5) => have q81 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q11 11 rfl rfl) _ _
                                                                            (Tropic.spot_intro q4 q15 1 q5 11 rfl rfl) q77 q80 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q82 := (Tropic.Mag.forceMark _ _ _ _ _
                                                                            (Tropic.spot_intro q4 q15 0 q11 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q66 _ q81) (@Tropic.checked q4 q15 _ 11 rfl rfl) :);
                                                                            have q83 := (Tropic.Mag.weak _ _ _ _ _ _ q17 _ _ (Tropic.spot_intro q4 q15 1 q5 11 rfl rfl) (@Scale.R.mod L x) (Tropic.Step.cmp_z _ _ _ _ q64) q82 :);
                                                                            have q84 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 1 q5 11 rfl rfl) _ _ q17 q64 q48 _ q83 (@Tropic.checked q4 q15 _ 11 rfl rfl) :);
                                                                            (Tropic.Mag.finish _ _ q84 :) :); have q86 := (Tropic.Mag.weak _ _ _ q44 _ _ (Tropic.spot_intro q4 q15 0 q11 11 rfl rfl) _ _ q67 (Tropic.Step.cost_ub _ _ q85) q80
                                                                            (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q87 := (Tropic.Mag.plus _ _ _ _ q66 _ (Tropic.Mag.plus _ _ _ _ q76 _ q86) :);
                                                                            have q88 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q11 11 rfl rfl) _ q87 (@Tropic.checked q4 q15 _ 11 rfl rfl) :);
                                                                            have q89 := (Tropic.Mag.weak _ _ _ _ _ _ q17 _ _ (Tropic.spot_intro q4 q15 1 q5 11 rfl rfl) (@Scale.R.mod L x) (Tropic.Step.cmp_z _ _ _ _ q64) q88 :);
                                                                            have q90 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) _ _ (@Tropic.spot_intro _ _ 3 _ 11 rfl rfl) q64 q48 _ q89
                                                                            (@Tropic.checked q4 q15 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q90 :)
                                                                          exact Classical.byContradiction q91)

theorem climb_fix (x) : t.Fix (t.climb x) x := by unfold climb Fix; (set_option backward.isDefEq.respectTransparency false in
                                                                     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                     let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                     let q5 := Tropic.Step.one q4
                                                                     let q7 := Scale.R.val x - Scale.R.val (Scale.res G (Scale.R.val x))
                                                                     let q9 := Tropic.Step.two q4
                                                                     let q10 := Scale.R.val (Scale.res G (Scale.R.val x)) - Scale.R.val x
                                                                     have q11 := Tropic.Op.subRow q4 (Scale.R.val (Scale.res G (Scale.R.val x))) (Scale.R.val x)
                                                                     let q12 := Tropic.Step.cost q4 (Scale.v L)
                                                                     have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                     let q14 : (Tropic.Basis q4) := { base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q12) fun h => q5) (Tropic.fork q4 2 (fun h => Scale.v L)
                                                                                                        fun h => Scale.R.val x)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q7) fun h => q10) (Tropic.fork q4 6 (fun h => Scale.R.val
                                                                       (Scale.res G (Scale.R.val x))) (Tropic.fork q4 7 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v L)))) }
                                                                     have q15 := Tropic.spot_intro q4 q14 3 (Scale.R.val x) 11 rfl rfl
                                                                     have q16 := Tropic.spot_intro q4 q14 6 (Scale.R.val (Scale.res G (Scale.R.val x))) 11 rfl rfl
                                                                     have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q14 5 q10 11 rfl rfl) _ _ q15 _ _ q16 q11
                                                                     have q18 := Tropic.Op.subRow q4 (Scale.R.val x) (Scale.R.val (Scale.res G (Scale.R.val x)))
                                                                     have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q14 4 q7 11 rfl rfl) _ _ q16 _ _ q15 q18
                                                                     have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q17) _ (Tropic.Lin.rzNeg _ _ _ q19)
                                                                     have q27 := fun (q25 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q25)
                                                                     have q32 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q14 1 q5 11 rfl rfl)
                                                                     have q33 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q32)
                                                                     have q34 := Tropic.spot_intro q4 q14 2 (Scale.v L) 11 rfl rfl
                                                                     have q38 := fun (q36 : Tropic.Good q4 false false q12) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q36)
                                                                     have q47 := Tropic.Lin.ofZero _ _ true q5 _ (@Tropic.Lin.rzPlus q4 q14 _ (@Tropic.Lin.rscale q4 q14 _ _ (@Tropic.spot_intro q4 q14 7 _ 11 rfl rfl) q5 _
                                                                       (Tropic.spot_intro q4 q14 1 q5 11 rfl rfl) 1 2 (@Tropic.Op.castRow q4 2)) _ (@Tropic.Lin.radd q4 q14 _ _ (@Tropic.spot_intro q4 q14 8 _ 11 rfl rfl) _ _ q34 _ _
                                                                       (@Tropic.spot_intro q4 q14 7 _ 11 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
                                                                     have q48 := Tropic.spot_intro q4 q14 8 (Tropic.Op.sub q4 2 (Scale.v L)) 11 rfl rfl
                                                                     have q49 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 (Scale.v L))) (Tropic.Op.leSub q4 2 (Scale.v L)) (Scale.two_le L)
                                                                     have q52 := fun (q46 : ¬Tropic.Promo q4 true q5 (Scale.v L)) => have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
                                                                       (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q34 q46) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q48 q49) :);
                                                                       (Tropic.Lin.finish q4 q14 true q5 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q4 q14 1 q5 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus
                                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))))) (Tropic.Pack.plus
                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))))) (Tropic.Lin.plus _ _ _ _ _ q47 _ q50) 1
                                                                          (@Tropic.checked q4 q14 _ 11 rfl rfl) (Tropic.Step.pos_one q4) :)
                                                                     have q53 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q52)
                                                                     have q54 := Tropic.Mag.weak _ _ _ _ _ _ q34 _ _ (Tropic.spot_intro q4 q14 1 q5 11 rfl rfl) (@le G L t) (Tropic.Step.cmp_link _ q9 _ _ q53 q27) (Tropic.Mag.rootMark q4
                                                                       (Scale.v G))
                                                                     have q70 := Tropic.checked q4 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))
                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) 11 rfl rfl
                                                                     have q72 := fun (q1 : ¬AlmostEq (Scale.v L) (Scale.R.val (Scale.res G (Scale.R.val x))) (Scale.R.val x)) => have q24 := (fun (q23 : ¬Tropic.Cmp q4 (Scale.v L) q5 q10) =>
                                                                       q1 (@Iff.mpr _ _ (@Iff.refl _) q23) :); have q28 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24) q27 :); have q30 := (fun
                                                                       (q8 : ¬Tropic.Cmp q4 q9 q10 q7) => have q21 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q14 4 q7 11 rfl rfl) q8 :);
                                                                       have q22 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q10 _ q20) (Tropic.Pack.spot (Nat.pow 11 4)) q21 :); (Tropic.Lin.finish q4 q14 false q10 true
                                                                       (Tropic.Pack.spot (Nat.pow 11 5)) (@Tropic.spot_intro q4 _ 5 q10 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                       (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))))) (Tropic.Pack.spot
                                                                       (Nat.pow 11 4))) q22 0 (@Tropic.checked q4 q14 _ 11 rfl rfl) q28 :) :); have q31 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30) q28 :);
                                                                       have q42 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q14 5 q10 11 rfl rfl) _ _ (Tropic.spot_intro q4 q14 4 q7 11 rfl rfl) (Classical.byContradiction q30) q28
                                                                       (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q59 := (fun (q6 : ¬Tropic.Cmp q4 (Scale.v G) q5 q7) => have q44 := (fun (q35 : Tropic.Cmp q4 q9 q12 q5) =>
                                                                       have q39 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q14 0 q12 11 rfl rfl) _ _ (Tropic.spot_intro q4 q14 1 q5 11 rfl rfl) q35 q38 (Tropic.Mag.twoMark q4
                                                                       (Scale.v G)) :); have q40 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q14 0 q12 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q33 _ q39)
                                                                       (@Tropic.checked q4 q14 _ 11 rfl rfl) :); have q41 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q14 1 q5 11 rfl rfl) _ _
                                                                       (Tropic.spot_intro q4 q14 5 q10 11 rfl rfl) (Classical.byContradiction q24) q27 q40 :); have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                       (Tropic.spot_intro q4 q14 4 q7 11 rfl rfl) _ _ (Tropic.spot_intro q4 q14 1 q5 11 rfl rfl) q6 q31 _ (Tropic.Mag.plus _ _ _ _ q41 _ q42)
                                                                       (@Tropic.checked q4 q14 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q43 :) :); have q45 := (Tropic.Mag.weak _ _ _ q9 _ _ (Tropic.spot_intro q4 q14 0 q12 11 rfl rfl) _ _ q34
                                                                       (Tropic.Step.cost_ub _ _ q44) q38 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q55 := (Tropic.Mag.plus _ _ _ _ q33 _ (Tropic.Mag.plus _ _ _ _ q45 _ q54) :);
                                                                       have q56 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q14 0 q12 11 rfl rfl) _ q55 (@Tropic.checked q4 q14 _ 11 rfl rfl) :);
                                                                       have q57 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q14 1 q5 11 rfl rfl) _ _ (Tropic.spot_intro q4 q14 5 q10 11 rfl rfl)
                                                                       (Classical.byContradiction q24) q27 q56 :); have q58 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 4 q7 11 rfl rfl) _ _
                                                                       (@Tropic.spot_intro q4 _ 1 q5 11 rfl rfl) q6 q31 _ (Tropic.Mag.plus _ _ _ _ q57 _ q42) (@Tropic.checked q4 q14 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q58 :) :);
                                                                       have q61 := (fun (q2 : Tropic.Cmp q4 (Scale.v G) (Scale.R.val x) q5) => @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q5 q7) (@Iff.refl _) (@Tropic.Op.impApp _ _
                                                                       (@Scale.res_approx G _) q2) (Classical.byContradiction q59) :); have q65 := (fun (q62 : Tropic.Cmp q4 q9 q12 q5) => have q63 := (Tropic.Mag.weak _ _ _ _ _ _ q15 _ _
                                                                       (Tropic.spot_intro q4 q14 1 q5 11 rfl rfl) (@Scale.R.mod L x) (Tropic.Step.cmp_z _ _ _ _ q61) (@Tropic.Mag.forceMark q4 q14 _ _ _
                                                                       (Tropic.spot_intro q4 q14 0 q12 11 rfl rfl) _ (@Tropic.Mag.plus q4 q14 _ _ q33 _ (@Tropic.Mag.weak q4 q14 _ q9 q12 _ (Tropic.spot_intro q4 q14 0 q12 11 rfl rfl) q5 _
                                                                       (Tropic.spot_intro q4 q14 1 q5 11 rfl rfl) q62 q38 (Tropic.Mag.twoMark q4 (Scale.v G)))) (@Tropic.checked q4 q14 _ 11 rfl rfl)) :);
                                                                       have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q14 1 q5 11 rfl rfl) _ _ q15 q61 q27 _ q63 (@Tropic.checked q4 q14 _ 11 rfl rfl) :);
                                                                       (Tropic.Mag.finish _ _ q64 :) :); have q66 := (Tropic.Mag.weak _ _ _ q9 _ _ (Tropic.spot_intro q4 q14 0 q12 11 rfl rfl) _ _ q34 (Tropic.Step.cost_ub _ _ q65) q38
                                                                       (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q67 := (Tropic.Mag.plus _ _ _ _ q33 _ (Tropic.Mag.plus _ _ _ _ q66 _ q54) :); have q68 := (Tropic.Mag.forceMark _ _ _ _ _
                                                                       (Tropic.spot_intro q4 q14 0 q12 11 rfl rfl) _ q67 (@Tropic.checked q4 q14 _ 11 rfl rfl) :); have q69 := (Tropic.Mag.weak _ _ _ _ _ _ q15 _ _
                                                                       (Tropic.spot_intro q4 q14 1 q5 11 rfl rfl) (@Scale.R.mod L x) (Tropic.Step.cmp_z _ _ _ _ q61) q68 :); have q71 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                       (Tropic.spot_intro q4 q14 1 q5 11 rfl rfl) _ _ q15 q61 q27 _ q69 q70 :); (Tropic.Mag.finish _ _ q71 :)
                                                                     exact Classical.byContradiction q72)

theorem legal_lift_fix {P : Probe} {x : P → L.R} (hx : Legal x) :
    ∃ X : P → G.R, Legal X ∧ ∀ i, t.Fix (X i) (x i) := by
  obtain ⟨f,h,rfl⟩ := hx.liftRes
  exact ⟨fun i => G.res (f i),Scale.legal_res_of_mod (by exact fun I => legal_ieval_const f I) (fun i => by (set_option backward.isDefEq.respectTransparency false in
                                                                                                             have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                             let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                                                             let q4 := Tropic.Step.one q3
                                                                                                             let q7 := Tropic.Step.cost q3 (Scale.v L)
                                                                                                             have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                             have q9 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q7) (Tropic.fork q3 1 (fun h =>
                                                                                                                                                  q4) fun h => Scale.v L)) (Tropic.fork q3 3 (fun h => ieval f i) (Tropic.fork q3 4 (fun h => 2)
                                                                                                               fun h => Tropic.Op.sub q3 2 (Scale.v L))) }) 1 q4 11 rfl rfl
                                                                                                             have q10 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q9)
                                                                                                             let q12 := Tropic.Step.two q3
                                                                                                             have q15 := fun (q13 : Tropic.Good q3 false false q7) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q13)
                                                                                                             have q17 := Tropic.Mag.ofUnit q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q7) (Tropic.fork q3 1 (fun h =>
                                                                                                                                                   q4) fun h => Scale.v L)) (Tropic.fork q3 3 (fun h => ieval f i) (Tropic.fork q3 4 (fun h =>
                                                                                                               2) fun h => Tropic.Op.sub q3 2 (Scale.v L))) }) (Scale.v G) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q10
                                                                                                             have q22 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q7) (Tropic.fork q3 1 (fun h =>
                                                                                                                                                   q4) fun h => Scale.v L)) (Tropic.fork q3 3 (fun h => ieval f i) (Tropic.fork q3 4 (fun h =>
                                                                                                               2) fun h => Tropic.Op.sub q3 2 (Scale.v L))) }) 0 q7 11 rfl rfl
                                                                                                             have q23 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q7) (Tropic.fork q3 1 (fun h =>
                                                                                                                                                   q4) fun h => Scale.v L)) (Tropic.fork q3 3 (fun h => ieval f i) (Tropic.fork q3 4 (fun h =>
                                                                                                               2) fun h => Tropic.Op.sub q3 2 (Scale.v L))) }) 2 (Scale.v L) 11 rfl rfl
                                                                                                             have q26 := Tropic.Lin.ofZero _ _ true q4 _ (@Tropic.Lin.rzPlus q3 _ _ (@Tropic.Lin.rscale q3 _ _ _
                                                                                                               (@Tropic.spot_intro q3 _ 4 _ 11 rfl rfl) q4 _ q9 1 2 (@Tropic.Op.castRow q3 2)) _ (@Tropic.Lin.radd q3 _ _ _
                                                                                                               (@Tropic.spot_intro q3 _ 5 _ 11 rfl rfl) _ _ q23 _ _ (@Tropic.spot_intro q3 _ 4 _ 11 rfl rfl) (@Tropic.Op.subRow q3 _ _)))
                                                                                                             have q27 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q7) (Tropic.fork q3 1 (fun h =>
                                                                                                                                                   q4) fun h => Scale.v L)) (Tropic.fork q3 3 (fun h => ieval f i) (Tropic.fork q3 4 (fun h =>
                                                                                                               2) fun h => Tropic.Op.sub q3 2 (Scale.v L))) }) 5 (Tropic.Op.sub q3 2 (Scale.v L)) 11 rfl rfl
                                                                                                             have q28 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 2 (Scale.v L))) (Tropic.Op.leSub q3 2 (Scale.v L))
                                                                                                               (Scale.two_le L)
                                                                                                             have q31 := fun (q25 : ¬Tropic.Promo q3 true q4 (Scale.v L)) => have q29 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                                                               (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q23 q25) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                               (Nat.pow 11 5))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q27 q28) :);
                                                                                                               (Tropic.Lin.finish q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q7) (Tropic.fork q3 1 (fun h => q4)
                                                                                                                                          fun h => Scale.v L)) (Tropic.fork q3 3 (fun h => ieval f i) (Tropic.fork q3 4 (fun h => 2) fun h =>
                                                                                                                  Tropic.Op.sub q3 2 (Scale.v L))) }) true q4 true (Tropic.Pack.spot (Nat.pow 11 1)) q9 (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                  (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                                  (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot
                                                                                                                  (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                  (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Lin.plus _ _ _ _ _ q26 _ q29) 1
                                                                                                                  (@Tropic.checked q3 _ _ 11 rfl rfl) (Tropic.Step.pos_one q3) :)
                                                                                                             have q32 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q31)
                                                                                                             have q36 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q7) (Tropic.fork q3 1 (fun h =>
                                                                                                                                                   q4) fun h => Scale.v L)) (Tropic.fork q3 3 (fun h => ieval f i) (Tropic.fork q3 4 (fun h =>
                                                                                                               2) fun h => Tropic.Op.sub q3 2 (Scale.v L))) }) 3 (ieval f i) 11 rfl rfl
                                                                                                             have q38 := Tropic.checked q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q7) (Tropic.fork q3 1 (fun h =>
                                                                                                                                                q4) fun h => Scale.v L)) (Tropic.fork q3 3 (fun h => ieval f i) (Tropic.fork q3 4 (fun h => 2)
                                                                                                               fun h => Tropic.Op.sub q3 2 (Scale.v L))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3))
                                                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap
                                                                                                               (Tropic.Pack.spot (Nat.pow 11 3))))) 11 rfl rfl
                                                                                                             have q40 := fun (q1 : ¬Scale.Mod G (ieval f i)) => have q5 := (Tropic.Step.cmp_z q3 (Scale.v G) (ieval f i) q4 q1 :);
                                                                                                               have q6 := (Tropic.Step.cmp_link q3 (Scale.v L) (ieval f i) q4 (h i) q5 :); have q21 := (fun (q11 : Tropic.Cmp q3 q12 q7 q4) =>
                                                                                                               have q16 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 q7 11 rfl rfl) _ _ q9 q11 q15 (Tropic.Mag.twoMark q3
                                                                                                               (Scale.v G)) :); have q18 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 q7 11 rfl rfl) _
                                                                                                               (Tropic.Mag.plus _ _ _ _ q17 _ q16) (@Tropic.checked q3 _ _ 11 rfl rfl) :); have q19 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                               (@Tropic.spot_intro q3 _ 3 _ 11 rfl rfl) _ _ q9 (h i) q5 q18 :); have q20 := (Tropic.Mag.forceOut _ _ _ _ _ _ q9 _ _
                                                                                                               (@Tropic.spot_intro q3 _ 3 _ 11 rfl rfl) q1 q6 _ q19 (@Tropic.checked q3 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q20 :) :);
                                                                                                               have q24 := (Tropic.Mag.weak _ _ _ q12 _ _ q22 _ _ q23 (Tropic.Step.cost_ub _ _ q21) q15 (Tropic.Mag.twoMark q3 (Scale.v G)) :);
                                                                                                               have q33 := (Tropic.Mag.weak _ _ _ _ _ _ q23 _ _ q9 (@le G L t) (Tropic.Step.cmp_link _ q12 _ _ q32 q6) (Tropic.Mag.rootMark q3
                                                                                                               (Scale.v G)) :); have q34 := (Tropic.Mag.plus _ _ _ _ q24 _ q33 :); have q35 := (Tropic.Mag.forceMark _ _ _ _ _
                                                                                                               (@Tropic.spot_intro q3 _ 0 _ 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q17 _ q34) (@Tropic.checked q3 _ _ 11 rfl rfl) :);
                                                                                                               have q37 := (Tropic.Mag.weak _ _ _ _ _ _ q36 _ _ q9 (h i) q5 q35 :);
                                                                                                               have q39 := (Tropic.Mag.forceOut _ _ _ _ _ _ q9 _ _ q36 q1 q6 _ q37 q38 :); (Tropic.Mag.finish _ _ q39 :)
                                                                                                             exact Classical.byContradiction q40)),fun i => t.fix_res (h i)⟩

variable {t}

theorem Span.pinch {A B} (h : t.Span A 0) (p : 0 ≤ B) (q : B ≤ A) : t.Span B 0 := by
  have b := (h.fits.of_le p q).span
  rwa [le_antisymm (b.le h q) (t.zero.le b p)] at b

end Tune
end

variable [h.B.Rolls]

class Steady (h : Hall r) (t : Tune r.G r.L) [h.B.Rolls] : Prop where
  free (a : r.sig.Wire) : ∃ D M, (h.box a).Free D M ∧ t.Fits M ∧ 0 ≤ M

variable [Steady h t]

/-- Roll inclusions at nearby times. -/
theorem roll_near (U : (h.box a).Sub) {X Y x} (e : t.Fix X x) (k : t.Fix Y x) :
    U.roll X ⊆[t.zoom ⊤] U.roll Y := by
  let d := max (max Y 0 - max X 0) 0
  have dp : 0 ≤ d := le_max_right _ _
  have d0 : t.Fix d 0 := by simpa using
    ((k.max t.fix0).sub (e.max t.fix0)).max t.fix0
  have step : (U.roll X).roll d ≤ U.roll Y := by
    have w : U.roll X = U.roll (max X 0) := by
      rcases le_total X 0 with g|g
      · simp [max_eq_right g,U.roll_nonpos g]
      · rw [max_eq_left g]
    rw [w,Sub.roll_roll _ (le_max_right ..) dp]
    have : max Y 0 - max X 0 ≤ d := le_max_left _ _
    exact U.roll_anti (by linarith [le_max_left Y 0])

  obtain ⟨D,M,u,m,p⟩ := Steady.free (h := h) (t := t) a
  refine LeAt.trans ?_ (LeAt.of_le step)
  rw [Sub.leAt_iff_vanish, Sub.leak, inf_eq_right.mpr (Sub.roll_le_self ..)]
  have e0 : t.Span (d * M) 0 := by simpa using d0.times m.span
  have b : t.Span ((U.roll X).depth d) 0 := by
    apply e0.pinch (Sub.depth_nonneg ..)
    refine (Sub.depth_mono le_top _).trans ?_
    rw [Sub.depth_top,u.depth, max_eq_left dp]
    exact mul_le_mul_of_nonneg_right (min_le_left ..) p
  exact (b.vanish ⊤).mpr (vanish_top.mpr rfl)

theorem back_near (U : (h.box a).Sub) {X Y x} (e : t.Fix X x) (k : t.Fix Y x) :
    U.back X ⊆[t.zoom ⊤] U.back Y :=
  Sub.roll_leAt.mp ((roll_near (U.back X) k e).trans (Sub.roll_leAt.mpr (LeAt.refl _)))
