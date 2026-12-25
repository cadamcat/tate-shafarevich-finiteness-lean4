-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.NSA.RTrop

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA

open Growth

/-- Observation precision: a scale and a unit for measuring loss.
Nonnegative costs matter insofar as, after division by the unit,
they are not tiny at this scale. -/
structure Obs (G : Scale) where
  q : Scale
  le : q ≤ G
  unit : G.R := 1
  pos : 0 < unit := by exact zero_lt_one


variable {G : Scale}

theorem Obs.q_mod (s : Obs G) : G.Mod s.q.v := s.le

/-- Finest observation precision; no further strictification. -/
instance : Top (Obs G) := ⟨{ q := G, le := le_rfl }⟩

@[simp] theorem Obs.top_q : (⊤ : Obs G).q = G := rfl
@[simp] theorem Obs.top_unit : (⊤ : Obs G).unit = 1 := rfl

def Obs.Vanish (s : Obs G) (x : G.R) :=
  x.val ≺ₐ[s.q.v] s.unit.val

theorem Obs.vanish_iff (s : Obs G) (x : G.R) :
    s.Vanish x ↔ s.q.Tiny (x / s.unit).val := by (set_option backward.isDefEq.respectTransparency false in
                                                  let q2 := Scale.R.val (x / s.unit)
                                                  let q4 := Scale.v s.q
                                                  let q6 := Scale.R.val s.unit
                                                  have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                  let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                                                  let q11 := Tropic.Step.one q9
                                                  let q12 := Scale.R.val x / q6
                                                  let q16 := Tropic.Op.inv q9 q6
                                                  have q20 := fun (q15 : Tropic.Good q9 false false q6) => have q17 := (Iff.mpr (Tropic.Step.inv_good q9 q6 q16 rfl false false) q15 :); have q18 := (Iff.mp
                                                    (Tropic.Step.inv_good q9 q6 q16 rfl true true) (Tropic.Step.of_zero _ _ true q17) :);
                                                    (@Iff.mp (@LT.lt (Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q6) (¬Tropic.Good q9 true true q6) (Tropic.Op.ltNot q9 (Tropic.Step.zero q9) q6) (Iff.mp (@RTrop.lt G 0 s.unit) (@pos G s)) q18 :)
                                                  have q21 := Tropic.Step.cmp_link q9 (Scale.v G) q6 q11 (@Scale.R.mod G s.unit) q20
                                                  have q25 := Tropic.spot_intro q9 ({ base := 11, env := Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q12) fun h => q11) (Tropic.fork q9 2 (fun h => q6) (Tropic.fork q9 3 (fun h =>
                                                    Scale.R.val x) fun h => q16)) }) 2 q6 11 rfl rfl
                                                  have q26 := Tropic.spot_intro q9 ({ base := 11, env := Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q12) fun h => q11) (Tropic.fork q9 2 (fun h => q6) (Tropic.fork q9 3 (fun h =>
                                                    Scale.R.val x) fun h => q16)) }) 4 q16 11 rfl rfl
                                                  have q27 := Tropic.Mag.ofInv _ _ _ _ q25 _ _ q26 (@Eq.refl (Hy ℝ) q16) q20
                                                  have q28 := Tropic.Mag.ofUnit _ _ q4 _ (Tropic.Mag.negUnit _ _ _ q27)
                                                  have q29 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ q4 _ (@Tropic.Mag.ofOne q9 _ _ (@Tropic.spot_intro q9 _ 1 q11 11 rfl rfl))) _ q28
                                                  have q31 := Tropic.spot_intro q9 ({ base := 11, env := Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q12) fun h => q11) (Tropic.fork q9 2 (fun h => q6) (Tropic.fork q9 3 (fun h =>
                                                    Scale.R.val x) fun h => q16)) }) 3 (Scale.R.val x) 11 rfl rfl
                                                  have q33 := Tropic.checked q9 ({ base := 11, env := Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q12) fun h => q11) (Tropic.fork q9 2 (fun h => q6) (Tropic.fork q9 3 (fun h => Scale.R.val x)
                                                    fun h => q16)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                    (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))))) 11 rfl rfl
                                                  have q53 := fun (q51 : Tropic.Good q9 false false q16) => @Iff.mp (@LT.lt (Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q6) (¬Tropic.Good q9 true true q6) (Tropic.Op.ltNot q9
                                                    (Tropic.Step.zero q9) q6) (Iff.mp (@RTrop.lt G 0 s.unit) (@pos G s)) (@Iff.mp _ _ (Tropic.Step.inv_good q9 q6 q16 rfl true true) (@Tropic.Step.of_zero q9 q16 _ q51))
                                                  have q55 := Tropic.spot_intro q9 ({ base := 11, env := Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q12) fun h => q11) (Tropic.fork q9 2 (fun h => q6) (Tropic.fork q9 3 (fun h =>
                                                    Scale.R.val x) fun h => q16)) }) 1 q11 11 rfl rfl
                                                  have q56 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q55)
                                                  have q58 := Tropic.Mag.ofUnit q9 ({ base := 11, env := Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q12) fun h => q11) (Tropic.fork q9 2 (fun h => q6) (Tropic.fork q9 3 (fun h =>
                                                    Scale.R.val x) fun h => q16)) }) q4 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q56
                                                  have q63 := fun (q1 : ¬(Vanish s x ↔ Scale.Tiny s.q q2)) => have q35 := (fun (q5 : ¬Grow q4 q6 (Scale.R.val x)) => have q14 := (fun (q10 : ¬Tropic.Cmp q9 q4 q11 q12) =>
                                                    have q13 := (Tropic.Op.iffPos (Vanish s x) (Scale.Tiny s.q q2) q5 (@Iff.mpr _ _ (@Iff.refl _) q10) :); (q1 q13 :) :); have q24 := (fun (q7 : Tropic.Good q9 false false (Scale.R.val x)) =>
                                                    have q22 := (Tropic.Step.prod_left q9 (Scale.R.val x) q16 q12 (Tropic.Op.divRow q9 (Scale.R.val x) q6) q7 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q14) q21 q22 :) :);
                                                    have q30 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ q4 _ (@Tropic.Mag.ofMul q9 _ _ _ (@Tropic.spot_intro q9 _ 3 _ 11 rfl rfl) q16 _ q26 q12 _
                                                    (@Tropic.spot_intro q9 _ 0 q12 11 rfl rfl) (Tropic.Op.divRow q9 (Scale.R.val x) q6) (@Tropic.Step.cmp_link q9 q4 q11 q12 (Classical.byContradiction q14) q21))) _
                                                    (@Tropic.Mag.weak q9 _ q4 q4 q11 _ (@Tropic.spot_intro q9 _ 1 q11 11 rfl rfl) q12 _ (@Tropic.spot_intro q9 _ 0 q12 11 rfl rfl) (Classical.byContradiction q14) q21
                                                    (@Tropic.Mag.rootMark q9 q4)) :); have q32 := (@Iff.mp _ (¬Tropic.Cmp q9 q4 q6 (Scale.R.val x)) (@Iff.refl _) q5 :); have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ q31 _ _ q25 q32 q24 _
                                                    (Tropic.Mag.plus _ _ _ _ q29 _ q30) q33 :); (Tropic.Mag.finish _ _ q34 :) :); have q37 := (fun (q3 : ¬¬Grow q4 1 q2) => have q36 := (Tropic.Op.iffNeg (Vanish s x)
                                                    (Scale.Tiny s.q q2) q35 q3 :); (q1 q36 :) :); have q38 := (@Iff.mp _ (¬Tropic.Cmp q9 q4 q11 q12) (@Iff.refl _) (Classical.byContradiction q37) :); have q49 := (fun
                                                    (q39 : ¬Tropic.Cmp q9 q4 q6 (Scale.R.val x)) => have q43 := (fun (q41 : ¬Tropic.Cmp q9 q4 q11 q12) => have q42 := (Tropic.Op.iffPos (Vanish s x) (Scale.Tiny s.q q2) (@Iff.mpr _ _
                                                    (@Iff.refl _) q39) (@Iff.mpr _ _ (@Iff.refl _) q41) :); (q1 q42 :) :); have q46 := (fun (q40 : Tropic.Good q9 false false (Scale.R.val x)) => have q44 := (Tropic.Step.prod_left q9
                                                    (Scale.R.val x) q16 q12 (Tropic.Op.divRow q9 (Scale.R.val x) q6) q40 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q43) q21 q44 :) :); have q47 := (Tropic.Mag.plus _ _ _ _
                                                    (@Tropic.Mag.ofUnit q9 _ q4 _ (@Tropic.Mag.ofMul q9 _ _ _ q31 q16 _ q26 q12 _ (@Tropic.spot_intro q9 _ 0 q12 11 rfl rfl) (Tropic.Op.divRow q9 (Scale.R.val x) q6)
                                                    (@Tropic.Step.cmp_link q9 q4 q11 q12 (Classical.byContradiction q43) q21))) _ (@Tropic.Mag.weak q9 _ q4 q4 q11 _ (@Tropic.spot_intro q9 _ 1 q11 11 rfl rfl) q12 _
                                                    (@Tropic.spot_intro q9 _ 0 q12 11 rfl rfl) (Classical.byContradiction q43) q21 (@Tropic.Mag.rootMark q9 q4)) :); have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _ q31 _ _ q25 (@Iff.mp _ _
                                                    (@Iff.refl _) (@Iff.mpr _ _ (@Iff.refl _) q39)) q46 _ (Tropic.Mag.plus _ _ _ _ q29 _ q47) q33 :); (Tropic.Mag.finish _ _ q48 :) :); have q50 := (Tropic.Step.cmp_link _ _ _ _
                                                    (Classical.byContradiction q49) q20 :); have q54 := (Tropic.Step.prod_nz _ (Scale.R.val x) _ q12 (Tropic.Op.divRow q9 (Scale.R.val x) q6) q50 q53 :);
                                                    have q57 := (Tropic.Mag.weak _ _ _ _ _ _ q25 _ _ q31 (Classical.byContradiction q49) q20 (Tropic.Mag.rootMark q9 q4) :); have q59 := (Tropic.Mag.ofUnit _ _ q4 _ (@Tropic.Mag.negUnit q9 _ _
                                                    (@Tropic.Mag.ofMul q9 _ _ _ q31 q16 _ q26 q12 _ (@Tropic.spot_intro q9 _ 0 q12 11 rfl rfl) (Tropic.Op.divRow q9 (Scale.R.val x) q6) q54)) :); have q60 := (Tropic.Mag.plus _ _ _ _
                                                    (@Tropic.Mag.ofUnit q9 _ q4 _ q27) _ q59 :); have q61 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q58 _ q57) _ q60 :); have q62 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                    (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) q38 q54 _ q61 (@Tropic.checked q9 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q62 :)
                                                  exact Classical.byContradiction q63)

@[simp] theorem vanish_top {x : G.R} : (⊤ : Obs G).Vanish x ↔ x = 0 := by
  rw [Obs.vanish_iff, Obs.top_q, Obs.top_unit, div_one]
  (set_option backward.isDefEq.respectTransparency false in
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Tropic.Step.one q6
   have q10 := fun (q8 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q8)
   let q27 := @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (Scale.R.val x) (@Scale.R.val G 0)
   have q31 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Scale.R.val x) fun h => q7) (Tropic.fork q6 2 (fun h => q27) fun h => Tropic.Step.zero q6) }) 1 q7 7 rfl rfl
   have q32 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Scale.R.val x) fun h => q7) (Tropic.fork q6 2 (fun h => q27) fun h => Tropic.Step.zero q6) }) 2 q27 7 rfl rfl
   have q35 := Tropic.Lin.ofZero _ _ false q27 _ (@Tropic.Lin.rzNeg q6 _ _ (@Tropic.Lin.radd q6 _ q27 _ q32 _ _ (@Tropic.spot_intro q6 _ 3 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 0 _ 7 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
   have q36 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Scale.R.val x) fun h => q7) (Tropic.fork q6 2 (fun h => q27) fun h => Tropic.Step.zero q6) }) 3 (Tropic.Step.zero q6) 7 rfl rfl
   have q37 := Tropic.Lin.ofGood _ _ false q27 false _ _ q36 (@Eq.refl (Hy ℝ) (Tropic.Step.zero q6))
   have q38 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Scale.R.val x) fun h => q7) (Tropic.fork q6 2 (fun h => q27) fun h => Tropic.Step.zero q6) }) 0 (Scale.R.val x) 7 rfl rfl
   have q44 := Tropic.checked q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Scale.R.val x) fun h => q7) (Tropic.fork q6 2 (fun h => q27) fun h => Tropic.Step.zero q6) }) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
   have q46 := fun (q1 : ¬(Scale.Tiny G (Scale.R.val x) ↔ x = 0)) => have q15 := (fun (q3 : x = 0) => have q12 := (fun (q4 : Tropic.Cmp q6 (Scale.v G) q7 (Scale.R.val x)) => Tropic.Step.cmp_link _ _ _ _ q4 q10 (@Iff.mp _ _
     (@RTrop.eq G x _) q3) :); have q13 := (@Iff.mpr _ (¬Tropic.Cmp q6 (Scale.v G) q7 (Scale.R.val x)) (Iff.refl (¬Grow (Scale.v G) 1 (Scale.R.val x))) q12 :); have q14 := (Tropic.Op.iffPos (Scale.Tiny G (Scale.R.val x)) _ q13 (@Iff.mpr _ _
     (@RTrop.eq G x _) (@Iff.mp _ _ (@RTrop.eq G x _) q3)) :); (q1 q14 :) :); have q17 := (fun (q2 : ¬¬Grow (Scale.v G) 1 (Scale.R.val x)) => have q16 := (Tropic.Op.iffNeg (Scale.Tiny G (Scale.R.val x)) _ q2 q15 :); (q1 q16 :) :);
     have q18 := (@Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 (Scale.R.val x)) (Iff.refl (¬Grow (Scale.v G) 1 (Scale.R.val x))) (Classical.byContradiction q17) :); have q25 := (fun (q19 : Tropic.Good q6 false false (Scale.R.val x)) =>
     have q21 := (fun (q20 : Tropic.Cmp q6 (Scale.v G) q7 (Scale.R.val x)) => Tropic.Step.cmp_link _ _ _ _ q20 q10 q19 :); have q22 := (@Iff.mpr _ (¬Tropic.Cmp q6 (Scale.v G) q7 (Scale.R.val x)) (Iff.refl (¬Grow (Scale.v G) 1
     (Scale.R.val x))) q21 :); have q23 := (@Iff.mpr _ (Tropic.Good q6 false false (Scale.R.val x)) (@RTrop.eq G x 0) q19 :); have q24 := (Tropic.Op.iffPos (Scale.Tiny G (Scale.R.val x)) _ q22 q23 :); (q1 q24 :) :);
     have q28 := (Tropic.Op.impApp _ _ (@Scale.R.gap G x 0) (@Iff.mpr _ _ (@Iff.refl _) q25) :); have q30 := (fun (q26 : ¬Tropic.Cmp q6 (Scale.v G) q7 q27) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 q27) (Iff.refl (¬Scale.Tiny G q27)) q28
     (@Iff.mpr _ _ (@Iff.refl _) q26) :); have q33 := (Tropic.Mag.weak _ _ _ _ _ _ q31 _ _ q32 (Classical.byContradiction q30) q10 (Tropic.Mag.rootMark q6 (Scale.v G)) :); have q40 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q30) q10 :); have q42 := (fun (q34 : ¬Tropic.Cmp q6 (Tropic.Step.two q6) q27 (Scale.R.val x)) => have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 3)) q37 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 7 0))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q38 q34) :); (Tropic.Lin.finish _ _ _ _ true _ q32 _ (Tropic.Lin.plus _ _ _ _ _ q35 _ q39) 0 (@Tropic.checked q6 _ _ 7 rfl rfl) q40 :) :);
     have q43 := (Tropic.Mag.weak _ _ _ _ _ _ q32 _ _ (@Tropic.spot_intro q6 _ 0 _ 7 rfl rfl) (Classical.byContradiction q42) q40 (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ q31 q18 q25 _
     (Tropic.Mag.plus _ _ _ _ q33 _ q43) q44 :); (Tropic.Mag.finish _ _ q45 :)
   exact Classical.byContradiction q46)

/-- Pull arity hypothesis up to the finest scale. -/
theorem Obs.small (s : Obs G) (I : NSA.Obj) [s.q.Small I] : G.Small I :=
  ⟨s.q.small_hFinite I, by (set_option backward.isDefEq.respectTransparency false in
                            rename_i qi1
                            have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                            let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                            let q4 := Tropic.Step.one q3
                            let q7 := Tropic.Step.cost q3 (Scale.v s.q)
                            have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                            have q9 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q7) (Tropic.fork q3 1 (fun h => q4) fun h => Scale.v s.q)) (Tropic.fork q3 3 (fun h => hnatCast (hcard I))
                              (Tropic.fork q3 4 (fun h => 2) fun h => Tropic.Op.sub q3 2 (Scale.v s.q))) }) 1 q4 11 rfl rfl
                            have q10 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q9)
                            let q12 := Tropic.Step.two q3
                            have q15 := fun (q13 : Tropic.Good q3 false false q7) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q13)
                            have q17 := Tropic.Mag.ofUnit q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q7) (Tropic.fork q3 1 (fun h => q4) fun h => Scale.v s.q)) (Tropic.fork q3 3 (fun h => hnatCast (hcard I))
                              (Tropic.fork q3 4 (fun h => 2) fun h => Tropic.Op.sub q3 2 (Scale.v s.q))) }) (Scale.v G) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q10
                            have q22 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q7) (Tropic.fork q3 1 (fun h => q4) fun h => Scale.v s.q)) (Tropic.fork q3 3 (fun h => hnatCast (hcard I))
                              (Tropic.fork q3 4 (fun h => 2) fun h => Tropic.Op.sub q3 2 (Scale.v s.q))) }) 0 q7 11 rfl rfl
                            have q23 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q7) (Tropic.fork q3 1 (fun h => q4) fun h => Scale.v s.q)) (Tropic.fork q3 3 (fun h => hnatCast (hcard I))
                              (Tropic.fork q3 4 (fun h => 2) fun h => Tropic.Op.sub q3 2 (Scale.v s.q))) }) 2 (Scale.v s.q) 11 rfl rfl
                            have q26 := Tropic.Lin.ofZero _ _ true q4 _ (@Tropic.Lin.rzPlus q3 _ _ (@Tropic.Lin.rscale q3 _ _ _ (@Tropic.spot_intro q3 _ 4 _ 11 rfl rfl) q4 _ q9 1 2 (@Tropic.Op.castRow q3 2)) _ (@Tropic.Lin.radd q3 _ _ _
                              (@Tropic.spot_intro q3 _ 5 _ 11 rfl rfl) _ _ q23 _ _ (@Tropic.spot_intro q3 _ 4 _ 11 rfl rfl) (@Tropic.Op.subRow q3 _ _)))
                            have q27 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q7) (Tropic.fork q3 1 (fun h => q4) fun h => Scale.v s.q)) (Tropic.fork q3 3 (fun h => hnatCast (hcard I))
                              (Tropic.fork q3 4 (fun h => 2) fun h => Tropic.Op.sub q3 2 (Scale.v s.q))) }) 5 (Tropic.Op.sub q3 2 (Scale.v s.q)) 11 rfl rfl
                            have q28 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 2 (Scale.v s.q))) (Tropic.Op.leSub q3 2 (Scale.v s.q)) (Scale.two_le s.q)
                            have q31 := fun (q25 : ¬Tropic.Promo q3 true q4 (Scale.v s.q)) => have q29 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q23 q25)
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q27 q28) :);
                              (Tropic.Lin.finish q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q7) (Tropic.fork q3 1 (fun h => q4) fun h => Scale.v s.q)) (Tropic.fork q3 3 (fun h => hnatCast (hcard I))
                                 (Tropic.fork q3 4 (fun h => 2) fun h => Tropic.Op.sub q3 2 (Scale.v s.q))) }) true q4 true (Tropic.Pack.spot (Nat.pow 11 1)) q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                 (Tropic.Pack.spot (Nat.pow 11 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot
                                 (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))))
                                 (Tropic.Lin.plus _ _ _ _ _ q26 _ q29) 1 (@Tropic.checked q3 _ _ 11 rfl rfl) (Tropic.Step.pos_one q3) :)
                            have q32 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q31)
                            have q36 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q7) (Tropic.fork q3 1 (fun h => q4) fun h => Scale.v s.q)) (Tropic.fork q3 3 (fun h => hnatCast (hcard I))
                              (Tropic.fork q3 4 (fun h => 2) fun h => Tropic.Op.sub q3 2 (Scale.v s.q))) }) 3 (hnatCast (hcard I)) 11 rfl rfl
                            have q38 := Tropic.checked q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q7) (Tropic.fork q3 1 (fun h => q4) fun h => Scale.v s.q)) (Tropic.fork q3 3 (fun h => hnatCast (hcard I))
                              (Tropic.fork q3 4 (fun h => 2) fun h => Tropic.Op.sub q3 2 (Scale.v s.q))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))
                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) 11 rfl rfl
                            have q40 := fun (q1 : ¬Scale.Mod G (hnatCast (hcard I))) => have q5 := (Tropic.Step.cmp_z q3 (Scale.v G) (hnatCast (hcard I)) q4 q1 :); have q6 := (Tropic.Step.cmp_link q3 (Scale.v s.q) (hnatCast (hcard I)) q4
                              (@Scale.small_mod _ _ qi1) q5 :); have q21 := (fun (q11 : Tropic.Cmp q3 q12 q7 q4) => have q16 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 q7 11 rfl rfl) _ _ q9 q11 q15 (Tropic.Mag.twoMark q3
                              (Scale.v G)) :); have q18 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 q7 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q17 _ q16) (@Tropic.checked q3 _ _ 11 rfl rfl) :);
                              have q19 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q3 _ 3 _ 11 rfl rfl) _ _ q9 (@Scale.small_mod _ _ qi1) q5 q18 :); have q20 := (Tropic.Mag.forceOut _ _ _ _ _ _ q9 _ _
                              (@Tropic.spot_intro q3 _ 3 _ 11 rfl rfl) q1 q6 _ q19 (@Tropic.checked q3 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q20 :) :); have q24 := (Tropic.Mag.weak _ _ _ q12 _ _ q22 _ _ q23
                              (Tropic.Step.cost_ub _ _ q21) q15 (Tropic.Mag.twoMark q3 (Scale.v G)) :); have q33 := (Tropic.Mag.weak _ _ _ _ _ _ q23 _ _ q9 (@q_mod G s) (Tropic.Step.cmp_link _ q12 _ _ q32 q6) (Tropic.Mag.rootMark q3
                              (Scale.v G)) :); have q34 := (Tropic.Mag.plus _ _ _ _ q24 _ q33 :); have q35 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 _ 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q17 _ q34)
                              (@Tropic.checked q3 _ _ 11 rfl rfl) :); have q37 := (Tropic.Mag.weak _ _ _ _ _ _ q36 _ _ q9 (@Scale.small_mod _ _ qi1) q5 q35 :); have q39 := (Tropic.Mag.forceOut _ _ _ _ _ _ q9 _ _ q36 q1 q6 _ q37 q38 :);
                              (Tropic.Mag.finish _ _ q39 :)
                            exact Classical.byContradiction q40)⟩


end OAI.NumberTheory.RankCircuits.HX
