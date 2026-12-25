-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.HX.Obs

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

/-- Timeline, change of scale, and monetary unit for Portal. -/
structure Tune (G L : Scale) where
  le : L ≤ G
  unit : G.R
  pos : 0 < unit
  total : G.R
  total_pos : 0 < total
  idx : NSA.Obj.{0}
  [small : G.Small idx]

attribute [instance] Tune.small

variable {G L : Scale}

namespace Tune

variable (t : Tune G L)

abbrev obs : Obs G := ⟨L, t.le, t.total, t.total_pos⟩

def Span (x : G.R) (y : L.R) : Prop :=
  (x / t.unit).val =ₐ[L.v] y.val

/-- No change of unit. -/
def Fix (_t : Tune G L) (x : G.R) (y : L.R) : Prop :=
  x.val =ₐ[L.v] y.val

theorem zero : t.Span 0 0 := by unfold Span; (set_option backward.isDefEq.respectTransparency false in
                                              have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                              let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                              let q4 := Scale.R.val t.unit
                                              have q5 := Tropic.Op.scaleMul _ _ _ (@HDiv.hDiv (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q4) _ _ (Tropic.Op.divRow q3 (Tropic.Step.zero q3) q4)
                                                (Tropic.Op.zeroRow q3)
                                              let q6 := @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (Scale.R.val (0 / t.unit)) (@Scale.R.val L 0)
                                              have q7 := Tropic.spot_intro q3 (@Tropic.Basis.mk q3 (nat_lit 7) (@Tropic.fork q3 (nat_lit 1) (@Tropic.fork q3 (nat_lit 0) (fun (h : ℕ) => @HDiv.hDiv (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ))
                                                (Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q4) (fun h => Tropic.Op.inv q3 q4)) (Tropic.fork q3 2 (fun h => q6) fun h => Tropic.Step.zero q3))) 0 (@HDiv.hDiv (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ))
                                                (Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q4) 7 rfl rfl
                                              have q8 := Tropic.spot_intro q3 (@Tropic.Basis.mk q3 (nat_lit 7) (@Tropic.fork q3 (nat_lit 1) (@Tropic.fork q3 (nat_lit 0) (fun (h : ℕ) => @HDiv.hDiv (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ))
                                                (Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q4) (fun h => Tropic.Op.inv q3 q4)) (Tropic.fork q3 2 (fun h => q6) fun h => Tropic.Step.zero q3))) 1 (Tropic.Op.inv q3 q4) 7 rfl rfl
                                              have q9 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q7 _ _ q8 _ _ q5)
                                              have q10 := Tropic.Lin.rzPlus _ _ _ q9 _ (@Tropic.Lin.rzNeg q3 _ _ (@Tropic.Lin.radd q3 _ q6 _ (@Tropic.spot_intro q3 _ 2 q6 7 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 3 _ 7 rfl rfl) _ _ q7
                                                (@Tropic.Op.subRow q3 _ _)))
                                              have q11 := Tropic.spot_intro q3 (@Tropic.Basis.mk q3 (nat_lit 7) (@Tropic.fork q3 (nat_lit 1) (@Tropic.fork q3 (nat_lit 0) (fun (h : ℕ) => @HDiv.hDiv (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ))
                                                (Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q4) (fun h => Tropic.Op.inv q3 q4)) (Tropic.fork q3 2 (fun h => q6) fun h => Tropic.Step.zero q3))) 3 (Tropic.Step.zero q3) 7 rfl rfl
                                              have q12 := Tropic.Lin.ofGood _ _ false q6 false _ _ q11 (@Eq.refl (Hy ℝ) (Tropic.Step.zero q3))
                                              have q13 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q6 _ q10) (Tropic.Pack.spot (Nat.pow 7 3)) q12
                                              let q15 := Tropic.Step.one q3
                                              have q18 := Tropic.Step.inv_good q3 q4 (Tropic.Op.inv q3 q4) rfl true true
                                              have q19 := Tropic.Step.inv_good q3 q4 (Tropic.Op.inv q3 q4) rfl false false
                                              have q22 := fun (q17 : Tropic.Good q3 false false q4) => have q20 := (Iff.mp q18 (Tropic.Step.of_zero _ _ true (Iff.mpr q19 q17)) :);
                                                (@Iff.mp (@LT.lt (Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q4) (¬Tropic.Good q3 true true q4) (Tropic.Op.ltNot q3 (Tropic.Step.zero q3) q4) (Iff.mp (@RTrop.lt G 0 t.unit) (@pos G L t)) q20 :)
                                              have q23 := Tropic.Step.cmp_link q3 (Scale.v G) q4 q15 (@Scale.R.mod G t.unit) q22
                                              have q26 := fun (q1 : @Not (@AlmostEq (Obj.El (fixed ℝ)) _ _ (Scale.v L) (Scale.R.val (0 / t.unit)) (@Scale.R.val L 0))) => have q16 := (fun (q14 : ¬Tropic.Cmp q3 (Scale.v L) q15 q6) => q1
                                                (@Iff.mpr _ _ (@Iff.refl _) q14) :); have q24 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q16) q23 :);
                                                (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) _ q13 0 (@Tropic.checked q3 _ _ 7 rfl rfl) q24 :)
                                              exact Classical.byContradiction q26)

variable {t} {x x' : G.R} {y y' : L.R}

theorem Span.add (h : t.Span x y) (k : t.Span x' y') :
    t.Span (x+x') (y+y') := by
  unfold Span at *
  rw [add_div]
  have : G.Mod L.v := t.le
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Scale.R.val (x / t.unit + x' / t.unit)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Step.two q5
   let q7 := q2 - Scale.R.val (y + y')
   let q8 := Tropic.Step.one q5
   let q9 := Scale.R.val t.unit
   have q10 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Scale.R.val (x' / t.unit) - Scale.R.val y') fun h => q8) (Tropic.fork q5 2 (fun h => q7) (Tropic.fork q5 3 (fun h =>
                                         Scale.R.val x / q9) fun h => Scale.R.val x' / q9))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Scale.R.val (x / t.unit) + Scale.R.val (x' / t.unit)) fun h => Scale.R.val y) (Tropic.fork q5 7
     (fun h => Scale.R.val y') (Tropic.fork q5 8 (fun h => Scale.R.val y + Scale.R.val y') fun h => Scale.R.val (x / t.unit) - Scale.R.val y))) }) 3 (Scale.R.val x / q9) 19 rfl rfl
   have q11 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Scale.R.val (x' / t.unit) - Scale.R.val y') fun h => q8) (Tropic.fork q5 2 (fun h => q7) (Tropic.fork q5 3 (fun h =>
                                         Scale.R.val x / q9) fun h => Scale.R.val x' / q9))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Scale.R.val (x / t.unit) + Scale.R.val (x' / t.unit)) fun h => Scale.R.val y) (Tropic.fork q5 7
     (fun h => Scale.R.val y') (Tropic.fork q5 8 (fun h => Scale.R.val y + Scale.R.val y') fun h => Scale.R.val (x / t.unit) - Scale.R.val y))) }) 4 (Scale.R.val x' / q9) 19 rfl rfl
   have q12 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Scale.R.val (x' / t.unit) - Scale.R.val y') fun h => q8) (Tropic.fork q5 2 (fun h => q7) (Tropic.fork q5 3 (fun h =>
                                         Scale.R.val x / q9) fun h => Scale.R.val x' / q9))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Scale.R.val (x / t.unit) + Scale.R.val (x' / t.unit)) fun h => Scale.R.val y) (Tropic.fork q5 7
     (fun h => Scale.R.val y') (Tropic.fork q5 8 (fun h => Scale.R.val y + Scale.R.val y') fun h => Scale.R.val (x / t.unit) - Scale.R.val y))) }) 5 (Scale.R.val (x / t.unit) + Scale.R.val (x' / t.unit)) 19 rfl rfl
   have q13 := @Eq.refl (Hy ℝ) (Scale.R.val (x / t.unit) + Scale.R.val (x' / t.unit))
   have q14 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q10 _ _ q11 _ _ q12 q13)
   have q15 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Scale.R.val (x' / t.unit) - Scale.R.val y') fun h => q8) (Tropic.fork q5 2 (fun h => q7) (Tropic.fork q5 3 (fun h =>
                                         Scale.R.val x / q9) fun h => Scale.R.val x' / q9))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Scale.R.val (x / t.unit) + Scale.R.val (x' / t.unit)) fun h => Scale.R.val y) (Tropic.fork q5 7
     (fun h => Scale.R.val y') (Tropic.fork q5 8 (fun h => Scale.R.val y + Scale.R.val y') fun h => Scale.R.val (x / t.unit) - Scale.R.val y))) }) 6 (Scale.R.val y) 19 rfl rfl
   have q16 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Scale.R.val (x' / t.unit) - Scale.R.val y') fun h => q8) (Tropic.fork q5 2 (fun h => q7) (Tropic.fork q5 3 (fun h =>
                                         Scale.R.val x / q9) fun h => Scale.R.val x' / q9))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Scale.R.val (x / t.unit) + Scale.R.val (x' / t.unit)) fun h => Scale.R.val y) (Tropic.fork q5 7
     (fun h => Scale.R.val y') (Tropic.fork q5 8 (fun h => Scale.R.val y + Scale.R.val y') fun h => Scale.R.val (x / t.unit) - Scale.R.val y))) }) 7 (Scale.R.val y') 19 rfl rfl
   have q17 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Scale.R.val (x' / t.unit) - Scale.R.val y') fun h => q8) (Tropic.fork q5 2 (fun h => q7) (Tropic.fork q5 3 (fun h =>
                                         Scale.R.val x / q9) fun h => Scale.R.val x' / q9))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Scale.R.val (x / t.unit) + Scale.R.val (x' / t.unit)) fun h => Scale.R.val y) (Tropic.fork q5 7
     (fun h => Scale.R.val y') (Tropic.fork q5 8 (fun h => Scale.R.val y + Scale.R.val y') fun h => Scale.R.val (x / t.unit) - Scale.R.val y))) }) 8 (Scale.R.val y + Scale.R.val y') 19 rfl rfl
   have q18 := Tropic.Lin.radd _ _ _ _ q15 _ _ q16 _ _ q17 (@Eq.refl (Hy ℝ) (Scale.R.val y + Scale.R.val y'))
   have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 9 _ 19 rfl rfl) _ _ q15 _ _ q10 (@Tropic.Op.subRow q5 _ _))) _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ _ _
     (@Tropic.spot_intro q5 _ 0 _ 19 rfl rfl) _ _ q16 _ _ q11 (@Tropic.Op.subRow q5 _ _)))
   have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 _ q7 _ (@Tropic.spot_intro q5 _ 2 q7 19 rfl rfl) _ _ q17 _ _ q12 (@Tropic.Op.subRow q5 _ _)) _ q19
   have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q14 _ q18) _ q20
   have q26 := Tropic.Step.inv_good q5 q9 (Tropic.Op.inv q5 q9) rfl true true
   have q27 := Tropic.Step.inv_good q5 q9 (Tropic.Op.inv q5 q9) rfl false false
   have q30 := fun (q25 : Tropic.Good q5 false false q9) => have q28 := (Iff.mp q26 (Tropic.Step.of_zero _ _ true (Iff.mpr q27 q25)) :);
     (@Iff.mp (@LT.lt (Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q9) (¬Tropic.Good q5 true true q9) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q9) (Iff.mp (@RTrop.lt G 0 t.unit) (@pos G L t)) q28 :)
   have q31 := Tropic.Step.cmp_link q5 (Scale.v G) q9 q8 (@Scale.R.mod G t.unit) q30
   have q33 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Scale.R.val (x' / t.unit) - Scale.R.val y') fun h => q8) (Tropic.fork q5 2 (fun h => q7) (Tropic.fork q5 3 (fun h =>
                                         Scale.R.val x / q9) fun h => Scale.R.val x' / q9))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Scale.R.val (x / t.unit) + Scale.R.val (x' / t.unit)) fun h => Scale.R.val y) (Tropic.fork q5 7
     (fun h => Scale.R.val y') (Tropic.fork q5 8 (fun h => Scale.R.val y + Scale.R.val y') fun h => Scale.R.val (x / t.unit) - Scale.R.val y))) }) 9 (Scale.R.val (x / t.unit) - Scale.R.val y) 19 rfl rfl
   have q34 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Scale.R.val (x' / t.unit) - Scale.R.val y') fun h => q8) (Tropic.fork q5 2 (fun h => q7) (Tropic.fork q5 3 (fun h =>
                                         Scale.R.val x / q9) fun h => Scale.R.val x' / q9))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Scale.R.val (x / t.unit) + Scale.R.val (x' / t.unit)) fun h => Scale.R.val y) (Tropic.fork q5 7
     (fun h => Scale.R.val y') (Tropic.fork q5 8 (fun h => Scale.R.val y + Scale.R.val y') fun h => Scale.R.val (x / t.unit) - Scale.R.val y))) }) 1 q8 19 rfl rfl
   have q35 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v L) q8 (Scale.R.val (x / t.unit) - Scale.R.val y)) (@Iff.refl _) h
   have q37 := Tropic.checked q5 ({ base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Scale.R.val (x' / t.unit) - Scale.R.val y') fun h => q8) (Tropic.fork q5 2 (fun h => q7) (Tropic.fork q5 3 (fun h =>
                                      Scale.R.val x / q9) fun h => Scale.R.val x' / q9))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Scale.R.val (x / t.unit) + Scale.R.val (x' / t.unit)) fun h => Scale.R.val y) (Tropic.fork q5 7
     (fun h => Scale.R.val y') (Tropic.fork q5 8 (fun h => Scale.R.val y + Scale.R.val y') fun h => Scale.R.val (x / t.unit) - Scale.R.val y))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 19 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 19 2)))))) 19 rfl rfl
   have q40 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Scale.R.val (x' / t.unit) - Scale.R.val y') fun h => q8) (Tropic.fork q5 2 (fun h => q7) (Tropic.fork q5 3 (fun h =>
                                         Scale.R.val x / q9) fun h => Scale.R.val x' / q9))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Scale.R.val (x / t.unit) + Scale.R.val (x' / t.unit)) fun h => Scale.R.val y) (Tropic.fork q5 7
     (fun h => Scale.R.val y') (Tropic.fork q5 8 (fun h => Scale.R.val y + Scale.R.val y') fun h => Scale.R.val (x / t.unit) - Scale.R.val y))) }) 0 (Scale.R.val (x' / t.unit) - Scale.R.val y') 19 rfl rfl
   have q46 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v L) q8 (Scale.R.val (x' / t.unit) - Scale.R.val y')) (@Iff.refl _) k
   have q48 := Tropic.checked q5 ({ base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Scale.R.val (x' / t.unit) - Scale.R.val y') fun h => q8) (Tropic.fork q5 2 (fun h => q7) (Tropic.fork q5 3 (fun h =>
                                      Scale.R.val x / q9) fun h => Scale.R.val x' / q9))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Scale.R.val (x / t.unit) + Scale.R.val (x' / t.unit)) fun h => Scale.R.val y) (Tropic.fork q5 7
     (fun h => Scale.R.val y') (Tropic.fork q5 8 (fun h => Scale.R.val y + Scale.R.val y') fun h => Scale.R.val (x / t.unit) - Scale.R.val y))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 19 2)))))) 19 rfl rfl
   have q50 := fun (q1 : ¬AlmostEq (Scale.v L) q2 (Scale.R.val (y + y'))) => have q24 := (fun (q23 : ¬Tropic.Cmp q5 (Scale.v L) q8 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q23) :); have q32 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q24) q31 :); have q39 := (fun (q22 : Tropic.Cmp q5 q6 q7 (Scale.R.val (x / t.unit) - Scale.R.val y)) => have q36 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ _ _ q8 _ q34 q7 _
     (@Tropic.spot_intro q5 _ 2 q7 19 rfl rfl) (Classical.byContradiction q24) q31 (@Tropic.Mag.rootMark q5 _)) _ (@Tropic.Mag.weak q5 _ _ q6 q7 _ (@Tropic.spot_intro q5 _ 2 q7 19 rfl rfl) _ _ q33 q22 q32 (@Tropic.Mag.twoMark q5 _)) :);
     have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _ q33 _ _ q34 q35 (Tropic.Step.cmp_link _ _ _ _ q22 q32) _ q36 q37 :); (Tropic.Mag.finish _ _ q38 :) :); have q44 := (fun (q3 : ¬Tropic.Cmp q5 q6 q7 (Scale.R.val
     (x' / t.unit) - Scale.R.val y')) => have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q33 q39) (Tropic.Pack.spot (Nat.pow 19 0))
     (Tropic.Lin.ofSmall _ _ false _ false _ _ q40 q3) :); have q42 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q7 _ q21) _ q41 :); (Tropic.Lin.finish q5
     ({ base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Scale.R.val (x' / t.unit) - Scale.R.val y') fun h => q8) (Tropic.fork q5 2 (fun h => q7) (Tropic.fork q5 3 (fun h => Scale.R.val x / q9) fun h =>
          Scale.R.val x' / q9))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Scale.R.val (x / t.unit) + Scale.R.val (x' / t.unit)) fun h => Scale.R.val y) (Tropic.fork q5 7 (fun h => Scale.R.val y') (Tropic.fork q5 8 (fun h =>
     Scale.R.val y + Scale.R.val y') fun h => Scale.R.val (x / t.unit) - Scale.R.val y))) }) false q7 false (Tropic.Pack.spot (Nat.pow 19 2)) (@Tropic.spot_intro q5 _ 2 q7 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 8)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 3))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))))))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 0)))) q42 0 (@Tropic.checked q5 _ _ 19 rfl rfl) q32 :) :); have q45 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q44) q32 :); have q47 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.weak q5 _ _ _ q8 _ q34 q7 _ (@Tropic.spot_intro q5 _ 2 q7 19 rfl rfl) (Classical.byContradiction q24) q31 (@Tropic.Mag.rootMark q5 _)) _ (@Tropic.Mag.weak q5 _ _ q6 q7 _ (@Tropic.spot_intro q5 _ 2 q7 19 rfl rfl) _ _ q40
     (Classical.byContradiction q44) q32 (@Tropic.Mag.twoMark q5 _)) :); have q49 := (Tropic.Mag.forceOut _ _ _ _ _ _ q40 _ _ q34 q46 q45 _ q47 q48 :); (Tropic.Mag.finish _ _ q49 :)
   exact Classical.byContradiction q50)

theorem Span.sub (h : t.Span x y) (k : t.Span x' y') :
    t.Span (x-x') (y-y') := by
  unfold Span at *
  rw [sub_div]
  have : G.Mod L.v := t.le
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Scale.R.val (x / t.unit - x' / t.unit)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Step.two q5
   let q7 := q2 - Scale.R.val (y - y')
   let q8 := Scale.R.val t.unit
   have q9 := Tropic.Op.subRow q5 (Scale.R.val x / q8) (Scale.R.val x' / q8)
   let q10 := Tropic.Step.one q5
   have q11 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Scale.R.val (x' / t.unit) - Scale.R.val y') fun h => q10) (Tropic.fork q5 2 (fun h => q7) (Tropic.fork q5 3 (fun h =>
                                         Scale.R.val (x / t.unit) - Scale.R.val (x' / t.unit)) fun h => Scale.R.val x' / q8))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Scale.R.val x / q8) fun h => Scale.R.val y - Scale.R.val y')
     (Tropic.fork q5 7 (fun h => Scale.R.val y') (Tropic.fork q5 8 (fun h => Scale.R.val y) fun h => Scale.R.val (x / t.unit) - Scale.R.val y))) }) 3 (Scale.R.val (x / t.unit) - Scale.R.val (x' / t.unit)) 19 rfl rfl
   have q12 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Scale.R.val (x' / t.unit) - Scale.R.val y') fun h => q10) (Tropic.fork q5 2 (fun h => q7) (Tropic.fork q5 3 (fun h =>
                                         Scale.R.val (x / t.unit) - Scale.R.val (x' / t.unit)) fun h => Scale.R.val x' / q8))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Scale.R.val x / q8) fun h => Scale.R.val y - Scale.R.val y')
     (Tropic.fork q5 7 (fun h => Scale.R.val y') (Tropic.fork q5 8 (fun h => Scale.R.val y) fun h => Scale.R.val (x / t.unit) - Scale.R.val y))) }) 4 (Scale.R.val x' / q8) 19 rfl rfl
   have q13 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Scale.R.val (x' / t.unit) - Scale.R.val y') fun h => q10) (Tropic.fork q5 2 (fun h => q7) (Tropic.fork q5 3 (fun h =>
                                         Scale.R.val (x / t.unit) - Scale.R.val (x' / t.unit)) fun h => Scale.R.val x' / q8))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Scale.R.val x / q8) fun h => Scale.R.val y - Scale.R.val y')
     (Tropic.fork q5 7 (fun h => Scale.R.val y') (Tropic.fork q5 8 (fun h => Scale.R.val y) fun h => Scale.R.val (x / t.unit) - Scale.R.val y))) }) 5 (Scale.R.val x / q8) 19 rfl rfl
   have q14 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q13 q9)
   have q15 := Tropic.Op.subRow q5 (Scale.R.val y) (Scale.R.val y')
   have q16 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Scale.R.val (x' / t.unit) - Scale.R.val y') fun h => q10) (Tropic.fork q5 2 (fun h => q7) (Tropic.fork q5 3 (fun h =>
                                         Scale.R.val (x / t.unit) - Scale.R.val (x' / t.unit)) fun h => Scale.R.val x' / q8))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Scale.R.val x / q8) fun h => Scale.R.val y - Scale.R.val y')
     (Tropic.fork q5 7 (fun h => Scale.R.val y') (Tropic.fork q5 8 (fun h => Scale.R.val y) fun h => Scale.R.val (x / t.unit) - Scale.R.val y))) }) 6 (Scale.R.val y - Scale.R.val y') 19 rfl rfl
   have q17 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Scale.R.val (x' / t.unit) - Scale.R.val y') fun h => q10) (Tropic.fork q5 2 (fun h => q7) (Tropic.fork q5 3 (fun h =>
                                         Scale.R.val (x / t.unit) - Scale.R.val (x' / t.unit)) fun h => Scale.R.val x' / q8))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Scale.R.val x / q8) fun h => Scale.R.val y - Scale.R.val y')
     (Tropic.fork q5 7 (fun h => Scale.R.val y') (Tropic.fork q5 8 (fun h => Scale.R.val y) fun h => Scale.R.val (x / t.unit) - Scale.R.val y))) }) 7 (Scale.R.val y') 19 rfl rfl
   have q18 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Scale.R.val (x' / t.unit) - Scale.R.val y') fun h => q10) (Tropic.fork q5 2 (fun h => q7) (Tropic.fork q5 3 (fun h =>
                                         Scale.R.val (x / t.unit) - Scale.R.val (x' / t.unit)) fun h => Scale.R.val x' / q8))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Scale.R.val x / q8) fun h => Scale.R.val y - Scale.R.val y')
     (Tropic.fork q5 7 (fun h => Scale.R.val y') (Tropic.fork q5 8 (fun h => Scale.R.val y) fun h => Scale.R.val (x / t.unit) - Scale.R.val y))) }) 8 (Scale.R.val y) 19 rfl rfl
   have q19 := Tropic.Lin.rzPlus _ _ _ q14 _ (Tropic.Lin.radd _ _ _ _ q16 _ _ q17 _ _ q18 q15)
   have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 9 _ 19 rfl rfl) _ _ q18 _ _ q13 (@Tropic.Op.subRow q5 _ _)) _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ _ _
     (@Tropic.spot_intro q5 _ 0 _ 19 rfl rfl) _ _ q17 _ _ q12 (@Tropic.Op.subRow q5 _ _)))
   have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ q7 _ (@Tropic.spot_intro q5 _ 2 q7 19 rfl rfl) _ _ q16 _ _ q11 (@Tropic.Op.subRow q5 _ _))) _ q20
   have q22 := Tropic.Lin.ofZero _ _ false q7 _ (Tropic.Lin.rzPlus _ _ _ q19 _ q21)
   have q27 := Tropic.Step.inv_good q5 q8 (Tropic.Op.inv q5 q8) rfl true true
   have q28 := Tropic.Step.inv_good q5 q8 (Tropic.Op.inv q5 q8) rfl false false
   have q31 := fun (q26 : Tropic.Good q5 false false q8) => have q29 := (Iff.mp q27 (Tropic.Step.of_zero _ _ true (Iff.mpr q28 q26)) :);
     (@Iff.mp (@LT.lt (Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q8) (¬Tropic.Good q5 true true q8) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q8) (Iff.mp (@RTrop.lt G 0 t.unit) (@pos G L t)) q29 :)
   have q32 := Tropic.Step.cmp_link q5 (Scale.v G) q8 q10 (@Scale.R.mod G t.unit) q31
   have q34 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Scale.R.val (x' / t.unit) - Scale.R.val y') fun h => q10) (Tropic.fork q5 2 (fun h => q7) (Tropic.fork q5 3 (fun h =>
                                         Scale.R.val (x / t.unit) - Scale.R.val (x' / t.unit)) fun h => Scale.R.val x' / q8))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Scale.R.val x / q8) fun h => Scale.R.val y - Scale.R.val y')
     (Tropic.fork q5 7 (fun h => Scale.R.val y') (Tropic.fork q5 8 (fun h => Scale.R.val y) fun h => Scale.R.val (x / t.unit) - Scale.R.val y))) }) 9 (Scale.R.val (x / t.unit) - Scale.R.val y) 19 rfl rfl
   have q35 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Scale.R.val (x' / t.unit) - Scale.R.val y') fun h => q10) (Tropic.fork q5 2 (fun h => q7) (Tropic.fork q5 3 (fun h =>
                                         Scale.R.val (x / t.unit) - Scale.R.val (x' / t.unit)) fun h => Scale.R.val x' / q8))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Scale.R.val x / q8) fun h => Scale.R.val y - Scale.R.val y')
     (Tropic.fork q5 7 (fun h => Scale.R.val y') (Tropic.fork q5 8 (fun h => Scale.R.val y) fun h => Scale.R.val (x / t.unit) - Scale.R.val y))) }) 1 q10 19 rfl rfl
   have q36 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v L) q10 (Scale.R.val (x / t.unit) - Scale.R.val y)) (@Iff.refl _) h
   have q38 := Tropic.checked q5 ({ base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Scale.R.val (x' / t.unit) - Scale.R.val y') fun h => q10) (Tropic.fork q5 2 (fun h => q7) (Tropic.fork q5 3 (fun h =>
                                      Scale.R.val (x / t.unit) - Scale.R.val (x' / t.unit)) fun h => Scale.R.val x' / q8))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Scale.R.val x / q8) fun h => Scale.R.val y - Scale.R.val y')
     (Tropic.fork q5 7 (fun h => Scale.R.val y') (Tropic.fork q5 8 (fun h => Scale.R.val y) fun h => Scale.R.val (x / t.unit) - Scale.R.val y))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 19 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 19 2)))))) 19 rfl rfl
   have q41 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Scale.R.val (x' / t.unit) - Scale.R.val y') fun h => q10) (Tropic.fork q5 2 (fun h => q7) (Tropic.fork q5 3 (fun h =>
                                         Scale.R.val (x / t.unit) - Scale.R.val (x' / t.unit)) fun h => Scale.R.val x' / q8))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Scale.R.val x / q8) fun h => Scale.R.val y - Scale.R.val y')
     (Tropic.fork q5 7 (fun h => Scale.R.val y') (Tropic.fork q5 8 (fun h => Scale.R.val y) fun h => Scale.R.val (x / t.unit) - Scale.R.val y))) }) 0 (Scale.R.val (x' / t.unit) - Scale.R.val y') 19 rfl rfl
   have q46 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v L) q10 (Scale.R.val (x' / t.unit) - Scale.R.val y')) (@Iff.refl _) k
   have q48 := Tropic.checked q5 ({ base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Scale.R.val (x' / t.unit) - Scale.R.val y') fun h => q10) (Tropic.fork q5 2 (fun h => q7) (Tropic.fork q5 3 (fun h =>
                                      Scale.R.val (x / t.unit) - Scale.R.val (x' / t.unit)) fun h => Scale.R.val x' / q8))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Scale.R.val x / q8) fun h => Scale.R.val y - Scale.R.val y')
     (Tropic.fork q5 7 (fun h => Scale.R.val y') (Tropic.fork q5 8 (fun h => Scale.R.val y) fun h => Scale.R.val (x / t.unit) - Scale.R.val y))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 19 2)))))) 19 rfl rfl
   have q50 := fun (q1 : ¬AlmostEq (Scale.v L) q2 (Scale.R.val (y - y'))) => have q25 := (fun (q24 : ¬Tropic.Cmp q5 (Scale.v L) q10 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q24) :); have q33 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q25) q32 :); have q40 := (fun (q23 : Tropic.Cmp q5 q6 q7 (Scale.R.val (x / t.unit) - Scale.R.val y)) => have q37 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ _ _ q10 _ q35 q7 _
     (@Tropic.spot_intro q5 _ 2 q7 19 rfl rfl) (Classical.byContradiction q25) q32 (@Tropic.Mag.rootMark q5 _)) _ (@Tropic.Mag.weak q5 _ _ q6 q7 _ (@Tropic.spot_intro q5 _ 2 q7 19 rfl rfl) _ _ q34 q23 q33 (@Tropic.Mag.twoMark q5 _)) :);
     have q39 := (Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ q35 q36 (Tropic.Step.cmp_link _ _ _ _ q23 q33) _ q37 q38 :); (Tropic.Mag.finish _ _ q39 :) :); have q44 := (fun (q3 : ¬Tropic.Cmp q5 q6 q7 (Scale.R.val
     (x' / t.unit) - Scale.R.val y')) => have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q34 q40) (Tropic.Pack.spot (Nat.pow 19 0))
     (Tropic.Lin.ofSmall _ _ false _ false _ _ q41 q3) :); (Tropic.Lin.finish q5 ({ base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Scale.R.val (x' / t.unit) - Scale.R.val y') fun h => q10)
                                                                                      (Tropic.fork q5 2 (fun h => q7) (Tropic.fork q5 3 (fun h => Scale.R.val (x / t.unit) - Scale.R.val (x' / t.unit)) fun h => Scale.R.val x' / q8)))
                                                                                      (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Scale.R.val x / q8) fun h => Scale.R.val y - Scale.R.val y') (Tropic.fork q5 7 (fun h => Scale.R.val y')
     (Tropic.fork q5 8 (fun h => Scale.R.val y) fun h => Scale.R.val (x / t.unit) - Scale.R.val y))) }) false q7 true (Tropic.Pack.spot (Nat.pow 19 2)) (@Tropic.spot_intro q5 _ 2 q7 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2))
     (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Lin.plus _ _ _ _ _ q22 _ q42) 0 (@Tropic.checked q5 _ _ 19 rfl rfl) q33 :) :); have q45 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q44) q33 :); have q47 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ _ _ q10 _ q35 q7 _ (@Tropic.spot_intro q5 _ 2 q7 19 rfl rfl) (Classical.byContradiction q25) q32 (@Tropic.Mag.rootMark q5 _)) _
     (@Tropic.Mag.weak q5 _ _ q6 q7 _ (@Tropic.spot_intro q5 _ 2 q7 19 rfl rfl) _ _ q41 (Classical.byContradiction q44) q33 (@Tropic.Mag.twoMark q5 _)) :); have q49 := (Tropic.Mag.forceOut _ _ _ _ _ _ q41 _ _ q35 q46 q45 _ q47 q48 :);
     (Tropic.Mag.finish _ _ q49 :)
   exact Classical.byContradiction q50)

end Tune
