-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Rebase.Layer

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

/-- Integrate finite increments with quadratic loss. -/
theorem slope_interval {G : Scale} {a b : ℝˢ}
    (ha : G.Mod a) (hb : G.Mod b) (hab : a ≤ b)
    (f : ℝˢ → G.R) (d C : G.R)
    (step : ∀ x y, a ≤ x → x < y → y ≤ b →
      d * G.res (y-x) - C * G.res ((y-x)^2) ≤ f y - f x)
    (hf : Legal f) :
    d * G.res (b-a) ≤ f b - f a := by
  rcases hab.eq_or_lt with rfl|l
  · simp
  let t x := max a (min x b)
  have fix {x} (i : a ≤ x) (j : x ≤ b) : t x = x := by unfold t; (set_option backward.isDefEq.respectTransparency false in
                                                                  let q2 := max a (min x b)
                                                                  have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                  let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                  let q5 := Tropic.Op.sub q4 x (min x b)
                                                                  let q6 := Tropic.Op.sub q4 q2 (min x b)
                                                                  let q7 := Tropic.Op.sub q4 q2 x
                                                                  let q8 : (Tropic.Basis q4) := { base := 17, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => min x b) fun h => x))
                                                                                                    (Tropic.fork q4 3 (fun h => Tropic.Op.sub q4 q2 a) (Tropic.fork q4 4 (fun h => a) fun h => q2))) (Tropic.fork q4 8 (Tropic.fork q4 6
                                                                    (fun h => q6) (Tropic.fork q4 7 (fun h => Tropic.Op.sub q4 a x) fun h => Tropic.Op.sub q4 b (min x b))) (Tropic.fork q4 9 (fun h => b) (Tropic.fork q4 10 (fun h =>
                                                                    Tropic.Op.sub q4 x b) fun h => q7))) }
                                                                  have q9 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q8 6 q6 17 rfl rfl) _ _ (Tropic.spot_intro q4 q8 1 (min x b) 17 rfl rfl) _ _
                                                                    (Tropic.spot_intro q4 q8 5 q2 17 rfl rfl) (Tropic.Op.subRow q4 q2 (min x b))
                                                                  have q10 := Tropic.spot_intro q4 q8 7 (Tropic.Op.sub q4 a x) 17 rfl rfl
                                                                  have q11 := Tropic.Lin.radd _ _ _ _ q10 _ _ (Tropic.spot_intro q4 q8 2 x 17 rfl rfl) _ _ (Tropic.spot_intro q4 q8 4 a 17 rfl rfl) (Tropic.Op.subRow q4 a x)
                                                                  have q12 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q9) _ q11
                                                                  have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q8 0 q5 17 rfl rfl) _ _ (Tropic.spot_intro q4 q8 1 (min x b) 17 rfl rfl) _ _
                                                                    (Tropic.spot_intro q4 q8 2 x 17 rfl rfl) (Tropic.Op.subRow q4 x (min x b))
                                                                  have q14 := Tropic.Lin.rzPlus _ _ _ q13 _ (@Tropic.Lin.radd q4 q8 _ _ (@Tropic.spot_intro q4 q8 3 _ 17 rfl rfl) a _ (Tropic.spot_intro q4 q8 4 a 17 rfl rfl) q2 _
                                                                    (Tropic.spot_intro q4 q8 5 q2 17 rfl rfl) (@Tropic.Op.subRow q4 q2 a))
                                                                  have q15 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q14 _ q12)
                                                                  have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q8 _ q13) _ (@Tropic.Lin.rzPlus q4 q8 _ (@Tropic.Lin.radd q4 q8 _ _ (@Tropic.spot_intro q4 q8 8 _ 17 rfl rfl) _ _
                                                                    (Tropic.spot_intro q4 q8 1 (min x b) 17 rfl rfl) b _ (@Tropic.spot_intro q4 q8 9 b 17 rfl rfl) (@Tropic.Op.subRow q4 b _)) _ (@Tropic.Lin.radd q4 q8 _ _
                                                                    (@Tropic.spot_intro q4 q8 10 _ 17 rfl rfl) b _ (@Tropic.spot_intro q4 q8 9 b 17 rfl rfl) x _ (Tropic.spot_intro q4 q8 2 x 17 rfl rfl) (@Tropic.Op.subRow q4 x b)))
                                                                  have q18 := Tropic.spot_intro q4 q8 8 (Tropic.Op.sub q4 b (min x b)) 17 rfl rfl
                                                                  have q20 := Tropic.spot_intro q4 q8 10 (Tropic.Op.sub q4 x b) 17 rfl rfl
                                                                  have q21 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 x b)) (Tropic.Op.leSub q4 x b) j
                                                                  have q28 := fun (q16 : ¬Tropic.Good q4 false false q5) => have q19 := (Tropic.Step.of_zero _ _ true (Tropic.Op.minComp q4 x b q16) :); have q22 := (Tropic.Lin.plus _ _ _ _
                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q18 q19) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 10)))
                                                                    (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q20 q21) :); have q23 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q17) _ q22 :); have q26 := (fun
                                                                    (q24 : Tropic.Good q4 true true q5) => have q25 := (Tropic.Step.sign_zero _ _ (Tropic.Op.minX q4 x b) q24 :); (q16 q25 :) :);
                                                                    (Tropic.Lin.finish q4 q8 true q5 true (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.spot_intro q4 q8 0 q5 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 17 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 10)) (Tropic.Pack.spot (Nat.pow 17 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 17 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 10))))) q23 0
                                                                       (@Tropic.checked q4 q8 _ 17 rfl rfl) q26 :)
                                                                  have q29 := Tropic.Step.of_zero _ _ true (Classical.byContradiction q28)
                                                                  have q30 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q4 q8 0 q5 17 rfl rfl) q29
                                                                  have q31 := Tropic.Lin.plus _ _ _ _ _ q15 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) q30
                                                                  have q33 := Tropic.Lin.rzPlus _ _ _ q9 _ (@Tropic.Lin.rzNeg q4 q8 _ (@Tropic.Lin.radd q4 q8 q7 _ (Tropic.spot_intro q4 q8 11 q7 17 rfl rfl) x _
                                                                    (Tropic.spot_intro q4 q8 2 x 17 rfl rfl) q2 _ (Tropic.spot_intro q4 q8 5 q2 17 rfl rfl) (@Tropic.Op.subRow q4 q2 x)))
                                                                  have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q8 _ q13) _ q33
                                                                  have q35 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q4 q8 0 q5 17 rfl rfl) (Classical.byContradiction q28)
                                                                  have q45 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 a x)) (Tropic.Op.leSub q4 a x) i
                                                                  have q55 := fun (q1 : ¬q2 = x) => have q40 := (fun (q39 : Tropic.Good q4 false false q7) => q1 (@Iff.mpr _ _ (@Tropic.Op.eqSub q4 q2 x) q39) :); have q42 := (fun
                                                                    (q32 : ¬Tropic.Good q4 false false (Tropic.Op.sub q4 q2 a)) => have q36 := (Tropic.Lin.ofGood _ _ false q7 true _ _ (Tropic.spot_intro q4 q8 6 q6 17 rfl rfl)
                                                                    (Tropic.Op.maxComp q4 a (min x b) q32) :); have q37 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 0)) q35 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                    (Nat.pow 17 6))) q36 :); have q38 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q7 _ q34) _ q37 :); (Tropic.Lin.finish q4 q8 false q7 true (Tropic.Pack.spot
                                                                    (Nat.pow 17 11)) (Tropic.spot_intro q4 q8 11 q7 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                    (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                    (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 11)) (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))))) (Tropic.Pack.plus
                                                                    (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))) q38 0 (@Tropic.checked q4 q8 _ 17 rfl rfl) q40 :) :);
                                                                    have q43 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q42) :); have q44 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _
                                                                    (@Tropic.spot_intro q4 q8 3 _ 17 rfl rfl) q43 :); have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))) q44 (Tropic.Pack.swap
                                                                    (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q10 q45) :); have q53 := (fun (q47 : Tropic.Good q4 true true q6) =>
                                                                    have q48 := (Tropic.Step.sign_zero _ _ (Tropic.Op.maxY q4 a (min x b)) q47 :); have q49 := (Tropic.Lin.ofGood _ _ false q7 true _ _
                                                                    (Tropic.spot_intro q4 q8 6 q6 17 rfl rfl) q48 :); have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 0)) q35 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                    (Nat.pow 17 6))) q49 :); have q51 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q7 _ q34) _ q50 :); (Tropic.Lin.finish q4 q8 false q7 true (Tropic.Pack.spot
                                                                    (Nat.pow 17 11)) (Tropic.spot_intro q4 q8 11 q7 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                    (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                    (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 11)) (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))))) (Tropic.Pack.plus
                                                                    (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))) q51 0 (@Tropic.checked q4 q8 _ 17 rfl rfl) q40 :) :);
                                                                    (Tropic.Lin.finish q4 q8 true q6 true (Tropic.Pack.spot (Nat.pow 17 6)) (@Tropic.spot_intro _ _ 6 _ 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 17 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 17 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 1)))
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 2)))
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))))) (Tropic.Lin.plus _ _ _ _ _ q31 _ q46) 0 (@Tropic.checked q4 q8 _ 17 rfl rfl) q53 :)
                                                                  exact Classical.byContradiction q55)
  have h := tight_interval (legal_start := by 
                                  (set_option backward.isDefEq.respectTransparency false in
                                   let q5 := fixed ℝ
                                   have q18 := instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℝ)))
                                   let q31 := min a b
                                   let q32 := max a q31
                                   have q35 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                   let q36 : Tropic.Kit := { K := NSA.Obj.El q5, field := instFieldHy, order := instLinearOrderHy, strict := q35 }
                                   let q37 := Tropic.Step.two q36
                                   let q39 := Tropic.Step.one q36
                                   have q41 := fun (q38 : Tropic.Good q36 false false q39) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q38)
                                   let q43 := Tropic.Op.sub q36 q32 a
                                   let q44 := fun (h : ℕ) => q43
                                   let q45 := Tropic.Op.sub q36 b a
                                   let q46 := Tropic.Op.sub q36 b q31
                                   let q47 := Tropic.fork q36 4 (Tropic.fork q36 3 (fun h => q39) fun h => q45) (Tropic.fork q36 5 (fun h => a) fun h => q46)
                                   let q48 := Tropic.fork q36 7 (fun h => q31) fun h => q32
                                   let q49 := Tropic.Op.sub q36 q32 q31
                                   let q50 := fun (h : ℕ) => q49
                                   have q152 := fun (q150 : Tropic.Good q36 true true q45) => Iff.mp (Tropic.Op.ltNot q36 a b) l (@Iff.mpr _ _ (@Tropic.Op.leSub q36 b a) q150)
                                   have q158 := fun (q156 : Tropic.Good q36 false false q45) => have q157 := (@Iff.mpr _ (Tropic.Good q36 true true q45) (Tropic.Op.leSub q36 b a) (Tropic.Step.of_zero _ _ true q156) :);
                                     (Iff.mp (Tropic.Op.ltNot q36 a b) l q157 :)
                                   have q373 := fun (q214 : NSA.Obj.El q5) => have q217 := (Tropic.spot_intro q36 ({ base := 19, env := Tropic.fork q36 6 (Tropic.fork q36 2 (Tropic.fork q36 0 (fun h => b) (Tropic.fork q36 1 (fun h => max a
                                                                                                                       (min q214 b) - q32) q44)) q47) (Tropic.fork q36 10 (Tropic.fork q36 8 q48 (Tropic.fork q36 9 q50 fun h =>
                                     Tropic.Op.sub q36 (max a (min q214 b)) a)) (Tropic.fork q36 12 (Tropic.fork q36 11 (fun h => max a (min q214 b)) fun h => Tropic.Op.sub q36 b (min q214 b)) (Tropic.fork q36 13 (fun h => min q214 b)
                                     fun h => Tropic.Op.sub q36 (max a (min q214 b)) (min q214 b)))) }) 0 b 19 rfl rfl :); have q218 := (Tropic.spot_intro q36
                                     ({ base := 19, env := Tropic.fork q36 6 (Tropic.fork q36 2 (Tropic.fork q36 0 (fun h => b) (Tropic.fork q36 1 (fun h => max a (min q214 b) - q32) q44)) q47) (Tropic.fork q36 10 (Tropic.fork q36 8 q48
                                     (Tropic.fork q36 9 q50 fun h => Tropic.Op.sub q36 (max a (min q214 b)) a)) (Tropic.fork q36 12 (Tropic.fork q36 11 (fun h => max a (min q214 b)) fun h => Tropic.Op.sub q36 b (min q214 b))
                                     (Tropic.fork q36 13 (fun h => min q214 b) fun h => Tropic.Op.sub q36 (max a (min q214 b)) (min q214 b)))) }) 3 q39 19 rfl rfl :); have q222 := (Tropic.spot_intro q36
                                     ({ base := 19, env := Tropic.fork q36 6 (Tropic.fork q36 2 (Tropic.fork q36 0 (fun h => b) (Tropic.fork q36 1 (fun h => max a (min q214 b) - q32) q44)) q47) (Tropic.fork q36 10 (Tropic.fork q36 8 q48
                                     (Tropic.fork q36 9 q50 fun h => Tropic.Op.sub q36 (max a (min q214 b)) a)) (Tropic.fork q36 12 (Tropic.fork q36 11 (fun h => max a (min q214 b)) fun h => Tropic.Op.sub q36 b (min q214 b))
                                     (Tropic.fork q36 13 (fun h => min q214 b) fun h => Tropic.Op.sub q36 (max a (min q214 b)) (min q214 b)))) }) 1 (max a (min q214 b) - q32) 19 rfl rfl :); have q223 := (Tropic.checked q36
                                     ({ base := 19, env := Tropic.fork q36 6 (Tropic.fork q36 2 (Tropic.fork q36 0 (fun h => b) (Tropic.fork q36 1 (fun h => max a (min q214 b) - q32) q44)) q47) (Tropic.fork q36 10 (Tropic.fork q36 8 q48
                                     (Tropic.fork q36 9 q50 fun h => Tropic.Op.sub q36 (max a (min q214 b)) a)) (Tropic.fork q36 12 (Tropic.fork q36 11 (fun h => max a (min q214 b)) fun h => Tropic.Op.sub q36 b (min q214 b))
                                     (Tropic.fork q36 13 (fun h => min q214 b) fun h => Tropic.Op.sub q36 (max a (min q214 b)) (min q214 b)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                     (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))))) 19 rfl rfl :); have q227 := (Tropic.Lin.ofZero _ _ true q45 _ (@Tropic.Lin.rzNeg q36 _ _ (@Tropic.Lin.radd q36 _ q45 _
                                     (@Tropic.spot_intro q36 _ 4 q45 19 rfl rfl) a _ (@Tropic.spot_intro q36 _ 5 a 19 rfl rfl) b _ q217 (@Tropic.Op.subRow q36 b a))) :); have q231 := (Tropic.spot_intro q36
                                     ({ base := 19, env := Tropic.fork q36 6 (Tropic.fork q36 2 (Tropic.fork q36 0 (fun h => b) (Tropic.fork q36 1 (fun h => max a (min q214 b) - q32) q44)) q47) (Tropic.fork q36 10 (Tropic.fork q36 8 q48
                                     (Tropic.fork q36 9 q50 fun h => Tropic.Op.sub q36 (max a (min q214 b)) a)) (Tropic.fork q36 12 (Tropic.fork q36 11 (fun h => max a (min q214 b)) fun h => Tropic.Op.sub q36 b (min q214 b))
                                     (Tropic.fork q36 13 (fun h => min q214 b) fun h => Tropic.Op.sub q36 (max a (min q214 b)) (min q214 b)))) }) 10 (Tropic.Op.sub q36 (max a (min q214 b)) a) 19 rfl rfl :);
                                     have q232 := (Tropic.spot_intro q36 ({ base := 19, env := Tropic.fork q36 6 (Tropic.fork q36 2 (Tropic.fork q36 0 (fun h => b) (Tropic.fork q36 1 (fun h => max a (min q214 b) - q32) q44)) q47)
                                                                              (Tropic.fork q36 10 (Tropic.fork q36 8 q48 (Tropic.fork q36 9 q50 fun h => Tropic.Op.sub q36 (max a (min q214 b)) a)) (Tropic.fork q36 12 (Tropic.fork q36 11
                                     (fun h => max a (min q214 b)) fun h => Tropic.Op.sub q36 b (min q214 b)) (Tropic.fork q36 13 (fun h => min q214 b) fun h => Tropic.Op.sub q36 (max a (min q214 b)) (min q214 b)))) }) 5 a 19 rfl rfl :);
                                     have q233 := (Tropic.spot_intro q36 ({ base := 19, env := Tropic.fork q36 6 (Tropic.fork q36 2 (Tropic.fork q36 0 (fun h => b) (Tropic.fork q36 1 (fun h => max a (min q214 b) - q32) q44)) q47)
                                                                              (Tropic.fork q36 10 (Tropic.fork q36 8 q48 (Tropic.fork q36 9 q50 fun h => Tropic.Op.sub q36 (max a (min q214 b)) a)) (Tropic.fork q36 12 (Tropic.fork q36 11
                                     (fun h => max a (min q214 b)) fun h => Tropic.Op.sub q36 b (min q214 b)) (Tropic.fork q36 13 (fun h => min q214 b) fun h => Tropic.Op.sub q36 (max a (min q214 b)) (min q214 b)))) }) 11 (max a
                                     (min q214 b)) 19 rfl rfl :); have q234 := (Tropic.Lin.radd _ _ _ _ q231 _ _ q232 _ _ q233 (Tropic.Op.subRow q36 (max a (min q214 b)) a) :); have q235 := (Tropic.Op.subRow q36 (max a (min q214 b))
                                     (min q214 b) :); have q236 := (Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q36 _ 14 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q36 _ 13 _ 19 rfl rfl) _ _ q233 q235 :); have q237 := (Tropic.Lin.rzPlus _ _ _
                                     (Tropic.Lin.rzNeg _ _ _ q234) _ q236 :); have q238 := (Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q36 _ _ (@Tropic.Lin.radd q36 _ _ _ (@Tropic.spot_intro q36 _ 12 _ 19 rfl rfl) _ _
                                     (@Tropic.spot_intro q36 _ 13 _ 19 rfl rfl) b _ q217 (@Tropic.Op.subRow q36 b _))) _ q237 :); have q239 := (Tropic.Lin.ofZero _ _ true (Tropic.Op.sub q36 b (min q214 b)) _ q238 :);
                                     have q245 := (Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q36 _ _ (@Tropic.Lin.radd q36 _ _ _ (@Tropic.spot_intro q36 _ 12 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q36 _ 13 _ 19 rfl rfl) b _ q217
                                     (@Tropic.Op.subRow q36 b _)) _ (@Tropic.Lin.rzNeg q36 _ _ q236)) _ (@Tropic.Lin.rzPlus q36 _ _ (@Tropic.Lin.radd q36 _ q43 _ (@Tropic.spot_intro q36 _ 2 q43 19 rfl rfl) a _ q232 q32 _
                                     (@Tropic.spot_intro q36 _ 8 q32 19 rfl rfl) (@Tropic.Op.subRow q36 q32 a)) _ (@Tropic.Lin.radd q36 _ _ _ q222 q32 _ (@Tropic.spot_intro q36 _ 8 q32 19 rfl rfl) _ _ q233
                                     (@Tropic.Op.subRow q36 _ q32))) :); have q246 := (Tropic.Lin.ofZero _ _ false (max a (min q214 b) - q32) _ q245 :); have q252 := (Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q234) _
                                     (@Tropic.Lin.rzPlus q36 _ _ (@Tropic.Lin.radd q36 _ q43 _ (@Tropic.spot_intro q36 _ 2 q43 19 rfl rfl) a _ q232 q32 _ (@Tropic.spot_intro q36 _ 8 q32 19 rfl rfl) (@Tropic.Op.subRow q36 q32 a)) _
                                     (@Tropic.Lin.radd q36 _ _ _ q222 q32 _ (@Tropic.spot_intro q36 _ 8 q32 19 rfl rfl) _ _ q233 (@Tropic.Op.subRow q36 _ q32))) :); have q253 := (Tropic.Lin.ofZero _ _ false (max a
                                     (min q214 b) - q32) _ q252 :); have q256 := (Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q36 _ _ (@Tropic.Lin.radd q36 _ q43 _ (@Tropic.spot_intro q36 _ 2 q43 19 rfl rfl) a _ q232 q32 _
                                     (@Tropic.spot_intro q36 _ 8 q32 19 rfl rfl) (@Tropic.Op.subRow q36 q32 a))) _ (@Tropic.Lin.radd q36 _ q49 _ (@Tropic.spot_intro q36 _ 9 q49 19 rfl rfl) q31 _
                                     (@Tropic.spot_intro q36 _ 7 q31 19 rfl rfl) q32 _ (@Tropic.spot_intro q36 _ 8 q32 19 rfl rfl) (Tropic.Op.subRow q36 q32 q31)) :); have q257 := (Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q36 _ _
                                     (@Tropic.Lin.radd q36 _ q46 _ (@Tropic.spot_intro q36 _ 6 q46 19 rfl rfl) q31 _ (@Tropic.spot_intro q36 _ 7 q31 19 rfl rfl) b _ q217 (@Tropic.Op.subRow q36 b q31))) _ q256 :);
                                     have q265 := (Tropic.spot_intro q36 ({ base := 19, env := Tropic.fork q36 6 (Tropic.fork q36 2 (Tropic.fork q36 0 (fun h => b) (Tropic.fork q36 1 (fun h => max a (min q214 b) - q32) q44)) q47)
                                                                              (Tropic.fork q36 10 (Tropic.fork q36 8 q48 (Tropic.fork q36 9 q50 fun h => Tropic.Op.sub q36 (max a (min q214 b)) a)) (Tropic.fork q36 12 (Tropic.fork q36 11
                                     (fun h => max a (min q214 b)) fun h => Tropic.Op.sub q36 b (min q214 b)) (Tropic.fork q36 13 (fun h => min q214 b) fun h => Tropic.Op.sub q36 (max a (min q214 b)) (min q214 b)))) }) 9 q49 19 rfl rfl :);
                                     have q267 := (Tropic.spot_intro q36 ({ base := 19, env := Tropic.fork q36 6 (Tropic.fork q36 2 (Tropic.fork q36 0 (fun h => b) (Tropic.fork q36 1 (fun h => max a (min q214 b) - q32) q44)) q47)
                                                                              (Tropic.fork q36 10 (Tropic.fork q36 8 q48 (Tropic.fork q36 9 q50 fun h => Tropic.Op.sub q36 (max a (min q214 b)) a)) (Tropic.fork q36 12 (Tropic.fork q36 11
                                     (fun h => max a (min q214 b)) fun h => Tropic.Op.sub q36 b (min q214 b)) (Tropic.fork q36 13 (fun h => min q214 b) fun h => Tropic.Op.sub q36 (max a (min q214 b)) (min q214 b)))) }) 6 q46 19 rfl rfl :);
                                     have q268 := (Tropic.Lin.ofGood _ _ true q43 false _ _ q267 (Tropic.Op.minY q36 a b) :); have q282 := (Tropic.spot_intro q36
                                     ({ base := 19, env := Tropic.fork q36 6 (Tropic.fork q36 2 (Tropic.fork q36 0 (fun h => b) (Tropic.fork q36 1 (fun h => max a (min q214 b) - q32) q44)) q47) (Tropic.fork q36 10 (Tropic.fork q36 8 q48
                                     (Tropic.fork q36 9 q50 fun h => Tropic.Op.sub q36 (max a (min q214 b)) a)) (Tropic.fork q36 12 (Tropic.fork q36 11 (fun h => max a (min q214 b)) fun h => Tropic.Op.sub q36 b (min q214 b))
                                     (Tropic.fork q36 13 (fun h => min q214 b) fun h => Tropic.Op.sub q36 (max a (min q214 b)) (min q214 b)))) }) 2 q43 19 rfl rfl :); have q289 := (Tropic.spot_intro q36
                                     ({ base := 19, env := Tropic.fork q36 6 (Tropic.fork q36 2 (Tropic.fork q36 0 (fun h => b) (Tropic.fork q36 1 (fun h => max a (min q214 b) - q32) q44)) q47) (Tropic.fork q36 10 (Tropic.fork q36 8 q48
                                     (Tropic.fork q36 9 q50 fun h => Tropic.Op.sub q36 (max a (min q214 b)) a)) (Tropic.fork q36 12 (Tropic.fork q36 11 (fun h => max a (min q214 b)) fun h => Tropic.Op.sub q36 b (min q214 b))
                                     (Tropic.fork q36 13 (fun h => min q214 b) fun h => Tropic.Op.sub q36 (max a (min q214 b)) (min q214 b)))) }) 14 (Tropic.Op.sub q36 (max a (min q214 b)) (min q214 b)) 19 rfl rfl :);
                                     have q292 := (Tropic.spot_intro q36 ({ base := 19, env := Tropic.fork q36 6 (Tropic.fork q36 2 (Tropic.fork q36 0 (fun h => b) (Tropic.fork q36 1 (fun h => max a (min q214 b) - q32) q44)) q47)
                                                                              (Tropic.fork q36 10 (Tropic.fork q36 8 q48 (Tropic.fork q36 9 q50 fun h => Tropic.Op.sub q36 (max a (min q214 b)) a)) (Tropic.fork q36 12 (Tropic.fork q36 11
                                     (fun h => max a (min q214 b)) fun h => Tropic.Op.sub q36 b (min q214 b)) (Tropic.fork q36 13 (fun h => min q214 b) fun h => Tropic.Op.sub q36 (max a (min q214 b)) (min q214 b)))) }) 12
                                     (Tropic.Op.sub q36 b (min q214 b)) 19 rfl rfl :); have q307 := (Tropic.Lin.ofGood _ _ true (Tropic.Op.sub q36 b (min q214 b)) false _ _ q231 (Tropic.Op.maxX q36 a (min q214 b)) :);
                                     have q332 := (Tropic.Lin.ofGood _ _ true (Tropic.Op.sub q36 (max a (min q214 b)) a) false _ _ q292 (Tropic.Op.minY q36 q214 b) :); have q335 := (Tropic.Lin.ofZero _ _ true (Tropic.Op.sub q36 (max a
                                     (min q214 b)) a) _ q238 :); have q372 := (fun (q215 : ¬Scale.Mod G (max a (min q214 b) - q32)) => have q225 := (fun (q216 : Tropic.Cmp q36 q37 (max a (min q214 b) - q32) b) =>
                                     have q219 := (Tropic.Step.cmp_link _ _ _ _ q216 (@Tropic.Step.cmp_z q36 _ _ q39 q215) :); have q220 := (Tropic.Mag.weak _ _ _ _ _ _ q217 _ _ q218 hb q219 (Tropic.Mag.rootMark q36 (Scale.v G)) :);
                                     have q221 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q36 _ 1 _ 19 rfl rfl) _ _ q217 q216 (@Tropic.Step.cmp_z q36 _ _ q39 q215) (Tropic.Mag.twoMark q36 (Scale.v G)) :);
                                     have q224 := (Tropic.Mag.forceOut _ _ _ _ _ _ q218 _ _ q222 q215 q41 _ (Tropic.Mag.plus _ _ _ _ q220 _ q221) q223 :); (Tropic.Mag.finish _ _ q224 :) :);
                                     have q248 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q217 q225 :); have q320 := (fun (q229 : ¬Tropic.Good q36 false false a) => have q243 := (fun (q241 : Tropic.Cmp q36 q37 (max a
                                     (min q214 b) - q32) a) => have q242 := (Tropic.Mag.forceOut _ _ _ _ _ _ q218 _ _ q222 q215 q41 _ (@Tropic.Mag.plus q36 _ _ _ (@Tropic.Mag.weak q36 _ _ _ a _ q232 q39 _ q218 ha q229
                                     (Tropic.Mag.rootMark q36 (Scale.v G))) _ (@Tropic.Mag.weak q36 _ _ q37 _ _ q222 a _ q232 q241 (@Tropic.Step.cmp_z q36 _ _ q39 q215) (Tropic.Mag.twoMark q36 (Scale.v G))))
                                     (@Tropic.checked q36 _ _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q242 :) :); have q247 := (Tropic.Lin.ofSmall _ _ false _ true _ _ q232 q243 :); have q249 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 19 5))) q247 (Tropic.Pack.spot (Nat.pow 19 0)) q248 :); have q281 := (fun (q254 : Tropic.Cmp q36 q37 (max a (min q214 b) - q32) q43) => have q261 := (fun
                                     (q258 : Tropic.Cmp q36 q37 q43 a) => have q259 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q36 _ q37 q37 _ _ q222 q43 _ (@Tropic.spot_intro q36 _ 2 q43 19 rfl rfl) q254
                                     (@Tropic.Step.cmp_z q36 _ _ q39 q215) (Tropic.Mag.rootMark q36 q37)) _ (@Tropic.Mag.weak q36 _ q37 q37 q43 _ (@Tropic.spot_intro q36 _ 2 q43 19 rfl rfl) a _ q232 q258
                                     (@Tropic.Step.cmp_link q36 q37 _ q43 q254 (@Tropic.Step.cmp_z q36 _ _ q39 q215)) (Tropic.Mag.rootMark q36 q37)) :); have q260 := (Tropic.Mag.forceOut _ _ _ _ _ _ q232 _ _ q222 q243 q229 _ q259
                                     (@Tropic.checked q36 _ _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q260 :) :); have q262 := (Tropic.Lin.ofSmall _ _ true _ false _ _ q232 q261 :); have q263 := (Tropic.Lin.plus _ _ _ _ _
                                     (Tropic.Lin.ofZero _ _ true q43 _ q257) (Tropic.Pack.spot (Nat.pow 19 5)) q262 :); have q264 := (Tropic.Op.maxComp q36 a q31 (@Tropic.Step.cmp_link q36 q37 _ q43 q254
                                     (@Tropic.Step.cmp_z q36 _ _ q39 q215)) :); have q266 := (Tropic.Lin.ofGood _ _ _ q43 _ _ _ q265 (Tropic.Step.of_zero _ _ true q264) :); have q269 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                     (Nat.pow 19 6)) q268 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) q266 :); have q274 := (fun (q271 : Tropic.Good q36 true true q43) => have q272 := (Tropic.Step.sign_zero _ _
                                     (Tropic.Op.maxX q36 a q31) q271 :); (Tropic.Step.cmp_link _ _ _ _ q254 (@Tropic.Step.cmp_z q36 _ _ q39 q215) q272 :) :); have q276 := (fun (q255 : ¬Tropic.Promo q36 true q43 b) =>
                                     have q270 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) (@Tropic.Lin.ofNotPromo q36 _ q43 _ b _ q217 q255) _ q269 :); (Tropic.Lin.finish q36
                                     ({ base := 19, env := Tropic.fork q36 6 (Tropic.fork q36 2 (Tropic.fork q36 0 (fun h => b) (Tropic.fork q36 1 (fun h => max a (min q214 b) - q32) q44)) q47) (Tropic.fork q36 10 (Tropic.fork q36 8 q48
                                     (Tropic.fork q36 9 q50 fun h => Tropic.Op.sub q36 (max a (min q214 b)) a)) (Tropic.fork q36 12 (Tropic.fork q36 11 (fun h => max a (min q214 b)) fun h => Tropic.Op.sub q36 b (min q214 b))
                                     (Tropic.fork q36 13 (fun h => min q214 b) fun h => Tropic.Op.sub q36 (max a (min q214 b)) (min q214 b)))) }) true q43 true (Tropic.Pack.spot (Nat.pow 19 2)) (@Tropic.spot_intro q36 _ 2 q43 19 rfl rfl)
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 19 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 19 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))))
                                     (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 19 9)))))) (Tropic.Lin.plus _ _ _ _ _ q263 _ q270) 0 (@Tropic.checked q36 _ _ 19 rfl rfl) q274 :) :); have q277 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q276) :);
                                     have q278 := (Tropic.Step.cmp_link _ q37 _ _ q277 (@Tropic.Step.cmp_link q36 q37 _ q43 q254 (@Tropic.Step.cmp_z q36 _ _ q39 q215)) :); have q279 := (Tropic.Mag.plus _ _ _ _
                                     (@Tropic.Mag.weak q36 _ q37 q37 _ _ q222 q43 _ (@Tropic.spot_intro q36 _ 2 q43 19 rfl rfl) q254 (@Tropic.Step.cmp_z q36 _ _ q39 q215) (Tropic.Mag.rootMark q36 q37)) _
                                     (@Tropic.Mag.weak q36 _ q37 q37 q43 _ (@Tropic.spot_intro q36 _ 2 q43 19 rfl rfl) b _ q217 q277 (@Tropic.Step.cmp_link q36 q37 _ q43 q254 (@Tropic.Step.cmp_z q36 _ _ q39 q215))
                                     (Tropic.Mag.rootMark q36 q37)) :); have q280 := (Tropic.Mag.forceOut _ _ _ _ _ _ q217 _ _ q222 q225 q278 _ q279 (@Tropic.checked q36 _ _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q280 :) :);
                                     have q283 := (Tropic.Lin.ofSmall _ _ false _ true _ _ q282 q281 :); have q286 := (fun (q251 : Tropic.Good q36 false false (Tropic.Op.sub q36 (max a (min q214 b)) a)) =>
                                     have q284 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 10)) (@Tropic.Lin.ofGood q36 _ _ _ _ _ _ q231 q251) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) q283 :);
                                     (Tropic.Lin.finish q36 ({ base := 19, env := Tropic.fork q36 6 (Tropic.fork q36 2 (Tropic.fork q36 0 (fun h => b) (Tropic.fork q36 1 (fun h => max a (min q214 b) - q32) q44)) q47) (Tropic.fork q36 10
                                     (Tropic.fork q36 8 q48 (Tropic.fork q36 9 q50 fun h => Tropic.Op.sub q36 (max a (min q214 b)) a)) (Tropic.fork q36 12 (Tropic.fork q36 11 (fun h => max a (min q214 b)) fun h => Tropic.Op.sub q36 b
                                     (min q214 b)) (Tropic.fork q36 13 (fun h => min q214 b) fun h => Tropic.Op.sub q36 (max a (min q214 b)) (min q214 b)))) }) false (max a (min q214 b) - q32) false (Tropic.Pack.spot (Nat.pow 19 1)) q222
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 19 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11)))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                     (Nat.pow 19 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Lin.plus _ _ _ _ _ q253 _ q284) 0 (@Tropic.checked q36 _ _ 19 rfl rfl) (@Tropic.Step.cmp_z q36 _ _ q39 q215) :) :);
                                     have q288 := (fun (q250 : Tropic.Cmp q36 q37 (max a (min q214 b) - q32) (Tropic.Op.sub q36 (max a (min q214 b)) (min q214 b))) => Tropic.Step.cmp_link _ _ _ _ q250 (@Tropic.Step.cmp_z q36 _ _ q39 q215)
                                     (Tropic.Op.maxComp q36 a (min q214 b) q286) :); have q290 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q289 q288 :); have q291 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 14)) q290
                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) q283 :); have q297 := (fun (q244 : ¬Tropic.Cmp q36 q37 (max a (min q214 b) - q32) (Tropic.Op.sub q36 b (min q214 b))) =>
                                     have q293 := (Tropic.Lin.ofSmall _ _ false _ true _ _ q292 q244 :); have q294 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12))) q293 _ q291 :);
                                     have q295 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q246 _ q249) _ q294 :); (Tropic.Lin.finish q36
                                     ({ base := 19, env := Tropic.fork q36 6 (Tropic.fork q36 2 (Tropic.fork q36 0 (fun h => b) (Tropic.fork q36 1 (fun h => max a (min q214 b) - q32) q44)) q47) (Tropic.fork q36 10 (Tropic.fork q36 8 q48
                                     (Tropic.fork q36 9 q50 fun h => Tropic.Op.sub q36 (max a (min q214 b)) a)) (Tropic.fork q36 12 (Tropic.fork q36 11 (fun h => max a (min q214 b)) fun h => Tropic.Op.sub q36 b (min q214 b))
                                     (Tropic.fork q36 13 (fun h => min q214 b) fun h => Tropic.Op.sub q36 (max a (min q214 b)) (min q214 b)))) }) false (max a (min q214 b) - q32) false (Tropic.Pack.spot (Nat.pow 19 1)) q222
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.Pack.spot (Nat.pow 19 13))) (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 14)) (Tropic.Pack.spot (Nat.pow 19 13))) (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 19 11)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11)))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 14))
                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) q295 0 (@Tropic.checked q36 _ _ 19 rfl rfl) (@Tropic.Step.cmp_z q36 _ _ q39 q215) :) :); have q298 := (Tropic.Mag.weak _ _ _ _ _ _ q222 _ _
                                     (@Tropic.spot_intro q36 _ 12 _ 19 rfl rfl) (Classical.byContradiction q297) (@Tropic.Step.cmp_z q36 _ _ q39 q215) (Tropic.Mag.rootMark q36 q37) :); have q301 := (fun (q240 : Tropic.Cmp q36 q37
                                     (Tropic.Op.sub q36 b (min q214 b)) a) => have q299 := (Tropic.Mag.plus _ _ _ _ q298 _ (@Tropic.Mag.weak q36 _ q37 q37 _ _ q292 a _ q232 q240 (@Tropic.Step.cmp_link q36 q37 _ _
                                     (Classical.byContradiction q297) (@Tropic.Step.cmp_z q36 _ _ q39 q215)) (Tropic.Mag.rootMark q36 q37)) :); have q300 := (Tropic.Mag.forceOut _ _ _ _ _ _ q232 _ _ q222 q243 q229 _ q299
                                     (@Tropic.checked q36 _ _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q300 :) :); have q302 := (Tropic.Lin.ofSmall _ _ true _ false _ _ q232 q301 :); have q303 := (Tropic.Lin.plus _ _ _ _ _ q239
                                     (Tropic.Pack.spot (Nat.pow 19 5)) q302 :); have q306 := (fun (q304 : Tropic.Cmp q36 q37 (Tropic.Op.sub q36 b (min q214 b)) (Tropic.Op.sub q36 (max a (min q214 b)) (min q214 b))) =>
                                     Tropic.Step.cmp_link _ _ _ _ q304 (@Tropic.Step.cmp_link q36 q37 _ _ (Classical.byContradiction q297) (@Tropic.Step.cmp_z q36 _ _ q39 q215)) (Tropic.Op.maxComp q36 a (min q214 b) q286) :);
                                     have q308 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 10)) q307 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q289 q306) :);
                                     have q313 := (fun (q310 : Tropic.Good q36 true true (Tropic.Op.sub q36 b (min q214 b))) => have q311 := (Tropic.Step.sign_zero _ _ (Tropic.Op.minY q36 q214 b) q310 :); (Tropic.Step.cmp_link _ _ _ _
                                     (Classical.byContradiction q297) (@Tropic.Step.cmp_z q36 _ _ q39 q215) q311 :) :); have q315 := (fun (q230 : ¬Tropic.Promo q36 true (Tropic.Op.sub q36 b (min q214 b)) b) =>
                                     have q309 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) (@Tropic.Lin.ofNotPromo q36 _ _ _ b _ q217 q230) _ q308 :); (Tropic.Lin.finish q36
                                     ({ base := 19, env := Tropic.fork q36 6 (Tropic.fork q36 2 (Tropic.fork q36 0 (fun h => b) (Tropic.fork q36 1 (fun h => max a (min q214 b) - q32) q44)) q47) (Tropic.fork q36 10 (Tropic.fork q36 8 q48
                                     (Tropic.fork q36 9 q50 fun h => Tropic.Op.sub q36 (max a (min q214 b)) a)) (Tropic.fork q36 12 (Tropic.fork q36 11 (fun h => max a (min q214 b)) fun h => Tropic.Op.sub q36 b (min q214 b))
                                     (Tropic.fork q36 13 (fun h => min q214 b) fun h => Tropic.Op.sub q36 (max a (min q214 b)) (min q214 b)))) }) true (Tropic.Op.sub q36 b (min q214 b)) true (Tropic.Pack.spot (Nat.pow 19 12))
                                     (@Tropic.spot_intro q36 _ 12 _ 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.Pack.spot
                                     (Nat.pow 19 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.spot
                                     (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 14)) (Tropic.Pack.spot (Nat.pow 19 13))) (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 19 11)))))) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10))
                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14)))))) (Tropic.Lin.plus _ _ _ _ _ q303 _ q309) 0 (@Tropic.checked q36 _ _ 19 rfl rfl) q313 :) :); have q316 := (Tropic.Step.promo_cmp _ _ _ _
                                     (Classical.byContradiction q315) :); have q317 := (Tropic.Step.cmp_link _ q37 _ _ q316 (@Tropic.Step.cmp_link q36 q37 _ _ (Classical.byContradiction q297) (@Tropic.Step.cmp_z q36 _ _ q39 q215)) :);
                                     have q318 := (Tropic.Mag.plus _ _ _ _ q298 _ (@Tropic.Mag.weak q36 _ q37 q37 _ _ q292 b _ q217 q316 (@Tropic.Step.cmp_link q36 q37 _ _ (Classical.byContradiction q297)
                                     (@Tropic.Step.cmp_z q36 _ _ q39 q215)) (Tropic.Mag.rootMark q36 q37)) :); have q319 := (Tropic.Mag.forceOut _ _ _ _ _ _ q217 _ _ q222 q225 q317 _ q318 (@Tropic.checked q36 _ _ 19 rfl rfl) :);
                                     (Tropic.Mag.finish _ _ q319 :) :); have q321 := (Tropic.Step.of_zero q36 a false (Classical.byContradiction q320) :); have q322 := (fun (q228 : Tropic.Promo q36 false q45 a) =>
                                     Tropic.Step.promo_sign _ _ _ _ q228 q321 :); have q325 := (fun (q226 : ¬Tropic.Promo q36 true q45 b) => have q323 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 5))
                                     (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q232 q322) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) (@Tropic.Lin.ofNotPromo q36 _ q45 _ b _ q217 q226) :); (Tropic.Lin.finish q36
                                     ({ base := 19, env := Tropic.fork q36 6 (Tropic.fork q36 2 (Tropic.fork q36 0 (fun h => b) (Tropic.fork q36 1 (fun h => max a (min q214 b) - q32) q44)) q47) (Tropic.fork q36 10 (Tropic.fork q36 8 q48
                                     (Tropic.fork q36 9 q50 fun h => Tropic.Op.sub q36 (max a (min q214 b)) a)) (Tropic.fork q36 12 (Tropic.fork q36 11 (fun h => max a (min q214 b)) fun h => Tropic.Op.sub q36 b (min q214 b))
                                     (Tropic.fork q36 13 (fun h => min q214 b) fun h => Tropic.Op.sub q36 (max a (min q214 b)) (min q214 b)))) }) true q45 true (Tropic.Pack.spot (Nat.pow 19 4)) (@Tropic.spot_intro q36 _ 4 q45 19 rfl rfl)
                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))))
                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))))) (Tropic.Lin.plus _ _ _ _ _ q227 _ q323) 0 (@Tropic.checked q36 _ _ 19 rfl rfl) q152 :) :);
                                     have q326 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q325) :); have q336 := (Tropic.Lin.ofGood _ _ _ (Tropic.Op.sub q36 (max a (min q214 b)) a) _ _ _ q232 q321 :);
                                     have q337 := (Tropic.Lin.plus _ _ _ _ _ q335 (Tropic.Pack.spot (Nat.pow 19 5)) q336 :); have q346 := (fun (q328 : Tropic.Cmp q36 q37 (max a (min q214 b) - q32) (Tropic.Op.sub q36 (max a
                                     (min q214 b)) a)) => have q330 := (Tropic.Op.maxComp q36 a (min q214 b) (@Tropic.Step.cmp_link q36 q37 _ _ q328 (@Tropic.Step.cmp_z q36 _ _ q39 q215)) :); have q331 := (Tropic.Lin.ofGood _ _ _
                                     (Tropic.Op.sub q36 (max a (min q214 b)) a) _ _ _ q289 (Tropic.Step.of_zero _ _ true q330) :); have q333 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 12)) q332 (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 19 14))) q331 :); have q340 := (fun (q338 : Tropic.Good q36 true true (Tropic.Op.sub q36 (max a (min q214 b)) a)) => Tropic.Step.cmp_link _ _ _ _ q328
                                     (@Tropic.Step.cmp_z q36 _ _ q39 q215) (@Tropic.Step.sign_zero q36 _ (Tropic.Op.maxX q36 a (min q214 b)) q338) :); have q342 := (fun (q329 : ¬Tropic.Cmp q36 q37 (Tropic.Op.sub q36 (max a
                                     (min q214 b)) a) b) => have q334 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q217 q329) _ q333 :); (Tropic.Lin.finish q36
                                     ({ base := 19, env := Tropic.fork q36 6 (Tropic.fork q36 2 (Tropic.fork q36 0 (fun h => b) (Tropic.fork q36 1 (fun h => max a (min q214 b) - q32) q44)) q47) (Tropic.fork q36 10 (Tropic.fork q36 8 q48
                                     (Tropic.fork q36 9 q50 fun h => Tropic.Op.sub q36 (max a (min q214 b)) a)) (Tropic.fork q36 12 (Tropic.fork q36 11 (fun h => max a (min q214 b)) fun h => Tropic.Op.sub q36 b (min q214 b))
                                     (Tropic.fork q36 13 (fun h => min q214 b) fun h => Tropic.Op.sub q36 (max a (min q214 b)) (min q214 b)))) }) true (Tropic.Op.sub q36 (max a (min q214 b)) a) true (Tropic.Pack.spot (Nat.pow 19 10)) q231
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.Pack.spot (Nat.pow 19 13))) (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 19 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 19 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 14)) (Tropic.Pack.spot (Nat.pow 19 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))))))
                                     (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 19 14)))))) (Tropic.Lin.plus _ _ _ _ _ q337 _ q334) 0 (@Tropic.checked q36 _ _ 19 rfl rfl) q340 :) :); have q343 := (Tropic.Mag.weak _ _ _ _ _ _ q231 _ _ q217 (Classical.byContradiction q342)
                                     (@Tropic.Step.cmp_link q36 q37 _ _ q328 (@Tropic.Step.cmp_z q36 _ _ q39 q215)) (Tropic.Mag.rootMark q36 q37) :); have q344 := (Tropic.Mag.plus _ _ _ _
                                     (@Tropic.Mag.weak q36 _ q37 q37 _ _ q222 _ _ q231 q328 (@Tropic.Step.cmp_z q36 _ _ q39 q215) (Tropic.Mag.rootMark q36 q37)) _ q343 :); have q345 := (Tropic.Mag.forceOut _ _ _ _ _ _ q217 _ _ q222 q225
                                     (Tropic.Step.cmp_link _ q37 _ _ q326 q158) _ q344 (@Tropic.checked q36 _ _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q345 :) :); have q347 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q231 q346 :);
                                     have q351 := (fun (q327 : ¬Tropic.Cmp q36 q37 (max a (min q214 b) - q32) q43) => have q348 := (Tropic.Lin.ofSmall _ _ false _ true _ _ q282 q327 :); have q349 := (Tropic.Lin.plus _ _ _ _
                                     (Tropic.Pack.spot (Nat.pow 19 10)) q347 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) q348 :); (Tropic.Lin.finish q36
                                     ({ base := 19, env := Tropic.fork q36 6 (Tropic.fork q36 2 (Tropic.fork q36 0 (fun h => b) (Tropic.fork q36 1 (fun h => max a (min q214 b) - q32) q44)) q47) (Tropic.fork q36 10 (Tropic.fork q36 8 q48
                                     (Tropic.fork q36 9 q50 fun h => Tropic.Op.sub q36 (max a (min q214 b)) a)) (Tropic.fork q36 12 (Tropic.fork q36 11 (fun h => max a (min q214 b)) fun h => Tropic.Op.sub q36 b (min q214 b))
                                     (Tropic.fork q36 13 (fun h => min q214 b) fun h => Tropic.Op.sub q36 (max a (min q214 b)) (min q214 b)))) }) false (max a (min q214 b) - q32) false (Tropic.Pack.spot (Nat.pow 19 1)) q222
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 19 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11)))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                     (Nat.pow 19 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Lin.plus _ _ _ _ _ q253 _ q349) 0 (@Tropic.checked q36 _ _ 19 rfl rfl) (@Tropic.Step.cmp_z q36 _ _ q39 q215) :) :);
                                     have q352 := (Tropic.Mag.weak _ _ _ _ _ _ q222 _ _ q282 (Classical.byContradiction q351) (@Tropic.Step.cmp_z q36 _ _ q39 q215) (Tropic.Mag.rootMark q36 q37) :); have q356 := (fun
                                     (q354 : Tropic.Cmp q36 q37 q43 a) => Tropic.Step.cmp_link _ _ _ _ q354 (@Tropic.Step.cmp_link q36 q37 _ q43 (Classical.byContradiction q351) (@Tropic.Step.cmp_z q36 _ _ q39 q215))
                                     (Classical.byContradiction q320) :); have q357 := (Tropic.Lin.ofSmall _ _ true _ false _ _ q232 q356 :); have q358 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q43 _ q257) (Tropic.Pack.spot
                                     (Nat.pow 19 5)) q357 :); have q359 := (Tropic.Op.maxComp q36 a q31 (@Tropic.Step.cmp_link q36 q37 _ q43 (Classical.byContradiction q351) (@Tropic.Step.cmp_z q36 _ _ q39 q215)) :);
                                     have q360 := (Tropic.Lin.ofGood _ _ _ q43 _ _ _ q265 (Tropic.Step.of_zero _ _ true q359) :); have q361 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 6)) q268 (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 19 9))) q360 :); have q366 := (fun (q363 : Tropic.Good q36 true true q43) => have q364 := (Tropic.Step.sign_zero _ _ (Tropic.Op.maxX q36 a q31) q363 :);
                                     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q351) (@Tropic.Step.cmp_z q36 _ _ q39 q215) q364 :) :); have q368 := (fun (q353 : ¬Tropic.Promo q36 true q43 b) =>
                                     have q362 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) (@Tropic.Lin.ofNotPromo q36 _ q43 _ b _ q217 q353) _ q361 :); (Tropic.Lin.finish q36
                                     ({ base := 19, env := Tropic.fork q36 6 (Tropic.fork q36 2 (Tropic.fork q36 0 (fun h => b) (Tropic.fork q36 1 (fun h => max a (min q214 b) - q32) q44)) q47) (Tropic.fork q36 10 (Tropic.fork q36 8 q48
                                     (Tropic.fork q36 9 q50 fun h => Tropic.Op.sub q36 (max a (min q214 b)) a)) (Tropic.fork q36 12 (Tropic.fork q36 11 (fun h => max a (min q214 b)) fun h => Tropic.Op.sub q36 b (min q214 b))
                                     (Tropic.fork q36 13 (fun h => min q214 b) fun h => Tropic.Op.sub q36 (max a (min q214 b)) (min q214 b)))) }) true q43 true (Tropic.Pack.spot (Nat.pow 19 2)) q282 (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))))
                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))))
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))))) (Tropic.Pack.spot (Nat.pow 19 5)))
                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))))))
                                     (Tropic.Lin.plus _ _ _ _ _ q358 _ q362) 0 (@Tropic.checked q36 _ _ 19 rfl rfl) q366 :) :); have q369 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q368) :);
                                     have q370 := (Tropic.Mag.weak _ _ _ q37 _ _ q282 _ _ q217 q369 (@Tropic.Step.cmp_link q36 q37 _ q43 (Classical.byContradiction q351) (@Tropic.Step.cmp_z q36 _ _ q39 q215))
                                     (Tropic.Mag.rootMark q36 q37) :); have q371 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q36 _ 0 b 19 rfl rfl) _ _ (@Tropic.spot_intro q36 _ 1 _ 19 rfl rfl) q225
                                     (Tropic.Step.cmp_link _ q37 _ _ q326 q158) _ (Tropic.Mag.plus _ _ _ _ q352 _ q370) (@Tropic.checked q36 _ _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q371 :) :); (id (Classical.byContradiction q372) :)
                                   exact fun (q1 : Probe) => have q213 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El q5) (q6 : Plot q4) => have q7 := (Plot.app (@Scale.legal_sub G q2)
                                     (Plot.app (hf q2) q6) :); have q8 := (@legal_auto _ _ _ (Scale.instAllLegalR G) (f a) q2 :); have q9 := (Plot.app (@Scale.legal_sub G q2) (Plot.app q7 q8) :); have q10 := (Plot.app
                                     (@Scale.legal_mul G q2) (@legal_auto _ _ _ (Scale.instAllLegalR G) d q2) :); have q13 := (fun (q11 : NSA.Obj.El q2.obj) => @instSubHy._proof_1 ℝ Real.instSub (t (q4 q11)) (t a) :);
                                     have q14 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q2 :); have q17 := (fun (q15 : NSA.Obj.El q2.obj) => @instMaxHy._proof_1 ℝ Real.instMax a (min (q4 q15) b) :);
                                     have q19 := (@legal_auto _ _ _ q18 (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) q5 Transfer.Prog.empty a) q2 :); have q21 := (fun (q20 : NSA.Obj.El q2.obj) => @instMinHy._proof_1 ℝ Real.instMin
                                     (q4 q20) b :); have q22 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) (Transfer.Prog.plot_push _ (fun ρ => ℝ) q14 q6) (@legal_auto _ _ _ (instAllLegalEl q5) b q2) :); have q23 := (Transfer.Prog.plot_push _
                                     (fun ρ => ℝ) q19 (@Transfer.Prog.plot_read _ _ _ _ _ _ q21 q22) :); have q24 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q14 (@Transfer.Prog.plot_read _ _ _ _ _ _ q17 q23) :);
                                     have q25 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q24 (@legal_auto _ _ _ (instAllLegalEl q5) (t a) q2) :); have q26 := (Plot.app (@Scale.legal_res' G q2)
                                     (@Transfer.Prog.plot_read _ _ _ _ _ _ q13 q25) :); have q211 : (∀ (q27 : NSA.Obj.El q2.obj), Scale.Mod G (max a (min (q4 q27) b) - q32)) := (fun (q27 : NSA.Obj.El q2.obj) => let q29 := (min
                                     (q4 q27) b :); let q30 := (max a q29 :); let q33 := (q30 - q32 :); let q51 := (Tropic.Op.sub q36 q30 a :); let q52 := (Tropic.Op.sub q36 b q29 :); let q53 := (Tropic.Op.sub q36 q30 q29 :);
                                     let q54 : (Tropic.Basis q36) := { base := 19, env := Tropic.fork q36 6 (Tropic.fork q36 2 (Tropic.fork q36 0 (fun h => b) (Tropic.fork q36 1 (fun h => q33) q44)) q47) (Tropic.fork q36 10
                                     (Tropic.fork q36 8 q48 (Tropic.fork q36 9 q50 fun h => q51)) (Tropic.fork q36 12 (Tropic.fork q36 11 (fun h => q30) fun h => q52) (Tropic.fork q36 13 (fun h => q29) fun h => q53))) };
                                     have q57 := (Tropic.checked q36 q54 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 19 1)))))) 19 rfl rfl :); have q61 := (Tropic.Lin.ofZero _ _ true q45 _ (@Tropic.Lin.rzNeg q36 q54 _ (@Tropic.Lin.radd q36 q54 q45 _ (Tropic.spot_intro q36 q54 4 q45 19 rfl rfl) a _
                                     (@Tropic.spot_intro q36 q54 5 a 19 rfl rfl) b _ (Tropic.spot_intro q36 q54 0 b 19 rfl rfl) (@Tropic.Op.subRow q36 b a))) :); have q65 := (Tropic.Lin.radd _ _ _ _
                                     (Tropic.spot_intro q36 q54 14 q53 19 rfl rfl) _ _ (Tropic.spot_intro q36 q54 13 q29 19 rfl rfl) _ _ (Tropic.spot_intro q36 q54 11 q30 19 rfl rfl) (Tropic.Op.subRow q36 q30 q29) :);
                                     have q66 := (Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q36 q54 _ (@Tropic.Lin.radd q36 q54 q51 _ (@Tropic.spot_intro q36 q54 10 q51 19 rfl rfl) a _ (Tropic.spot_intro q36 q54 5 a 19 rfl rfl) q30 _
                                     (@Tropic.spot_intro q36 q54 11 q30 19 rfl rfl) (@Tropic.Op.subRow q36 q30 a))) _ q65 :); have q67 := (Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q36 q54 _ (@Tropic.Lin.radd q36 q54 q52 _
                                     (Tropic.spot_intro q36 q54 12 q52 19 rfl rfl) q29 _ (@Tropic.spot_intro q36 q54 13 q29 19 rfl rfl) b _ (Tropic.spot_intro q36 q54 0 b 19 rfl rfl) (@Tropic.Op.subRow q36 b q29))) _ q66 :);
                                     have q73 := (Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q36 q54 _ (@Tropic.Lin.radd q36 q54 q52 _ (Tropic.spot_intro q36 q54 12 q52 19 rfl rfl) q29 _ (Tropic.spot_intro q36 q54 13 q29 19 rfl rfl) b _
                                     (Tropic.spot_intro q36 q54 0 b 19 rfl rfl) (@Tropic.Op.subRow q36 b q29)) _ (@Tropic.Lin.rzNeg q36 q54 _ q65)) _ (@Tropic.Lin.rzPlus q36 q54 _ (@Tropic.Lin.radd q36 q54 q43 _
                                     (@Tropic.spot_intro q36 q54 2 q43 19 rfl rfl) a _ (Tropic.spot_intro q36 q54 5 a 19 rfl rfl) q32 _ (@Tropic.spot_intro q36 q54 8 q32 19 rfl rfl) (@Tropic.Op.subRow q36 q32 a)) _
                                     (@Tropic.Lin.radd q36 q54 q33 _ (Tropic.spot_intro q36 q54 1 q33 19 rfl rfl) q32 _ (@Tropic.spot_intro q36 q54 8 q32 19 rfl rfl) q30 _ (Tropic.spot_intro q36 q54 11 q30 19 rfl rfl)
                                     (@Tropic.Op.subRow q36 q30 q32))) :); have q81 := (Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q36 q54 _ (@Tropic.Lin.radd q36 q54 q51 _ (@Tropic.spot_intro q36 q54 10 q51 19 rfl rfl) a _
                                     (Tropic.spot_intro q36 q54 5 a 19 rfl rfl) q30 _ (Tropic.spot_intro q36 q54 11 q30 19 rfl rfl) (@Tropic.Op.subRow q36 q30 a))) _ (@Tropic.Lin.rzPlus q36 q54 _ (@Tropic.Lin.radd q36 q54 q43 _
                                     (@Tropic.spot_intro q36 q54 2 q43 19 rfl rfl) a _ (Tropic.spot_intro q36 q54 5 a 19 rfl rfl) q32 _ (@Tropic.spot_intro q36 q54 8 q32 19 rfl rfl) (@Tropic.Op.subRow q36 q32 a)) _
                                     (@Tropic.Lin.radd q36 q54 q33 _ (Tropic.spot_intro q36 q54 1 q33 19 rfl rfl) q32 _ (@Tropic.spot_intro q36 q54 8 q32 19 rfl rfl) q30 _ (Tropic.spot_intro q36 q54 11 q30 19 rfl rfl)
                                     (@Tropic.Op.subRow q36 q30 q32))) :); have q85 := (Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q36 q54 9 q49 19 rfl rfl) _ _ (Tropic.spot_intro q36 q54 7 q31 19 rfl rfl) _ _
                                     (Tropic.spot_intro q36 q54 8 q32 19 rfl rfl) (Tropic.Op.subRow q36 q32 q31) :); have q86 := (Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q36 q54 _ (@Tropic.Lin.radd q36 q54 q43 _
                                     (Tropic.spot_intro q36 q54 2 q43 19 rfl rfl) a _ (Tropic.spot_intro q36 q54 5 a 19 rfl rfl) q32 _ (@Tropic.spot_intro q36 q54 8 q32 19 rfl rfl) (@Tropic.Op.subRow q36 q32 a))) _ q85 :);
                                     have q87 := (Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q36 q54 _ (@Tropic.Lin.radd q36 q54 q46 _ (@Tropic.spot_intro q36 q54 6 q46 19 rfl rfl) q31 _ (@Tropic.spot_intro q36 q54 7 q31 19 rfl rfl) b _
                                     (Tropic.spot_intro q36 q54 0 b 19 rfl rfl) (@Tropic.Op.subRow q36 b q31))) _ q86 :); have q94 := (Tropic.Lin.ofGood _ _ true q43 false _ _ (Tropic.spot_intro q36 q54 6 q46 19 rfl rfl)
                                     (Tropic.Op.minY q36 a b) :); have q129 := (Tropic.Lin.ofGood _ _ true q52 false _ _ (Tropic.spot_intro q36 q54 10 q51 19 rfl rfl) (Tropic.Op.maxX q36 a q29) :);
                                     have q164 := (Tropic.Lin.ofGood _ _ true q51 false _ _ (Tropic.spot_intro q36 q54 12 q52 19 rfl rfl) (Tropic.Op.minY q36 (q4 q27) b) :); have q208 := (Tropic.checked q36 q54 (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) 19 rfl rfl :); have q210 := (fun
                                     (q28 : ¬Scale.Mod G q33) => have q59 := (fun (q34 : Tropic.Cmp q36 q37 q33 b) => have q42 := (Tropic.Step.cmp_link _ _ _ _ q34 (Tropic.Step.cmp_z q36 (Scale.v G) q33 q39 q28) :);
                                     have q55 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q36 q54 0 b 19 rfl rfl) _ _ (Tropic.spot_intro q36 q54 3 q39 19 rfl rfl) hb q42 (Tropic.Mag.rootMark q36 (Scale.v G)) :);
                                     have q56 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q36 q54 1 q33 19 rfl rfl) _ _ (Tropic.spot_intro q36 q54 0 b 19 rfl rfl) q34 (Tropic.Step.cmp_z q36 (Scale.v G) q33 q39 q28)
                                     (Tropic.Mag.twoMark q36 (Scale.v G)) :); have q58 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q36 q54 3 q39 19 rfl rfl) _ _ (Tropic.spot_intro q36 q54 1 q33 19 rfl rfl) q28 q41 _
                                     (Tropic.Mag.plus _ _ _ _ q55 _ q56) q57 :); (Tropic.Mag.finish _ _ q58 :) :); have q75 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q36 q54 0 b 19 rfl rfl) q59 :); have q144 := (fun
                                     (q63 : ¬Tropic.Good q36 false false a) => have q71 := (fun (q69 : Tropic.Cmp q36 q37 q33 a) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q36 q54 _ _ q39 _
                                     (Tropic.spot_intro q36 q54 3 q39 19 rfl rfl) q33 _ (Tropic.spot_intro q36 q54 1 q33 19 rfl rfl) q28 q41 _ (@Tropic.Mag.plus q36 q54 _ _ (@Tropic.Mag.weak q36 q54 _ _ a _
                                     (Tropic.spot_intro q36 q54 5 a 19 rfl rfl) q39 _ (Tropic.spot_intro q36 q54 3 q39 19 rfl rfl) ha q63 (Tropic.Mag.rootMark q36 (Scale.v G))) _ (@Tropic.Mag.weak q36 q54 _ q37 q33 _
                                     (Tropic.spot_intro q36 q54 1 q33 19 rfl rfl) a _ (Tropic.spot_intro q36 q54 5 a 19 rfl rfl) q69 (Tropic.Step.cmp_z q36 (Scale.v G) q33 q39 q28) (Tropic.Mag.twoMark q36 (Scale.v G))))
                                     (@Tropic.checked q36 q54 _ 19 rfl rfl)) :); have q74 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q36 q54 5 a 19 rfl rfl) q71 :); have q76 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 19 5))) q74 (Tropic.Pack.spot (Nat.pow 19 0)) q75 :); have q77 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q33 _ q73) _ q76 :); have q108 := (fun
                                     (q83 : Tropic.Cmp q36 q37 q33 q43) => have q90 := (fun (q88 : Tropic.Cmp q36 q37 q43 a) => have q89 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q36 q54 5 a 19 rfl rfl) _ _
                                     (Tropic.spot_intro q36 q54 1 q33 19 rfl rfl) q71 q63 _ (@Tropic.Mag.plus q36 q54 q37 _ (@Tropic.Mag.weak q36 q54 q37 q37 q33 _ (Tropic.spot_intro q36 q54 1 q33 19 rfl rfl) q43 _
                                     (Tropic.spot_intro q36 q54 2 q43 19 rfl rfl) q83 (Tropic.Step.cmp_z q36 (Scale.v G) q33 q39 q28) (@Tropic.Mag.rootMark q36 q37)) _ (@Tropic.Mag.weak q36 q54 q37 q37 q43 _
                                     (Tropic.spot_intro q36 q54 2 q43 19 rfl rfl) a _ (Tropic.spot_intro q36 q54 5 a 19 rfl rfl) q88 (@Tropic.Step.cmp_link q36 q37 q33 q43 q83 (Tropic.Step.cmp_z q36 (Scale.v G) q33 q39 q28))
                                     (@Tropic.Mag.rootMark q36 q37))) (@Tropic.checked q36 q54 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q89 :) :); have q91 := (Tropic.Lin.ofSmall _ _ true _ false _ _
                                     (Tropic.spot_intro q36 q54 5 a 19 rfl rfl) q90 :); have q92 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q43 _ q87) (Tropic.Pack.spot (Nat.pow 19 5)) q91 :);
                                     have q95 := (Tropic.Step.cmp_link _ _ _ _ q83 (Tropic.Step.cmp_z q36 (Scale.v G) q33 q39 q28) :); have q96 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp q36 a q31 q95) :);
                                     have q97 := (Tropic.Lin.ofGood _ _ _ q43 _ _ _ (Tropic.spot_intro q36 q54 9 q49 19 rfl rfl) q96 :); have q98 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 6)) q94 (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 19 9))) q97 :); have q103 := (fun (q100 : Tropic.Good q36 true true q43) => have q101 := (Tropic.Step.sign_zero _ _ (Tropic.Op.maxX q36 a q31) q100 :);
                                     (Tropic.Step.cmp_link _ _ _ _ q83 (Tropic.Step.cmp_z q36 (Scale.v G) q33 q39 q28) q101 :) :); have q105 := (fun (q84 : ¬Tropic.Promo q36 true q43 b) => have q93 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                     (Tropic.spot_intro q36 q54 0 b 19 rfl rfl) q84 :); have q99 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) q93 _ q98 :); (Tropic.Lin.finish q36 q54 true q43 true
                                     (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.spot_intro q36 q54 2 q43 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9))
                                     (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))))) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))
                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))))) (Tropic.Lin.plus _ _ _ _ _ q92 _ q99) 0 (@Tropic.checked q36 q54 _ 19 rfl rfl) q103 :) :);
                                     have q106 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q105) :); have q107 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q36 q54 0 b 19 rfl rfl) _ _
                                     (Tropic.spot_intro q36 q54 1 q33 19 rfl rfl) q59 (Tropic.Step.cmp_link _ q37 _ _ q106 q95) _ (@Tropic.Mag.plus q36 q54 q37 _ (@Tropic.Mag.weak q36 q54 q37 q37 q33 _
                                     (Tropic.spot_intro q36 q54 1 q33 19 rfl rfl) q43 _ (Tropic.spot_intro q36 q54 2 q43 19 rfl rfl) q83 (Tropic.Step.cmp_z q36 (Scale.v G) q33 q39 q28) (@Tropic.Mag.rootMark q36 q37)) _
                                     (@Tropic.Mag.weak q36 q54 q37 q37 q43 _ (Tropic.spot_intro q36 q54 2 q43 19 rfl rfl) b _ (Tropic.spot_intro q36 q54 0 b 19 rfl rfl) q106 q95 (@Tropic.Mag.rootMark q36 q37)))
                                     (@Tropic.checked q36 q54 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q107 :) :); have q109 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q36 q54 2 q43 19 rfl rfl) q108 :); have q113 := (fun
                                     (q80 : Tropic.Good q36 false false q51) => have q82 := (Tropic.Lin.ofGood _ _ _ q33 _ _ _ (Tropic.spot_intro q36 q54 10 q51 19 rfl rfl) q80 :); have q110 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                     (Nat.pow 19 10)) q82 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) q109 :); have q111 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q33 _ q81) _ q110 :);
                                     (Tropic.Lin.finish q36 q54 false q33 false (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q36 q54 1 q33 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1))
                                     (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 19 2))))) q111 0 (@Tropic.checked q36 q54 _ 19 rfl rfl) (Tropic.Step.cmp_z q36 (Scale.v G) q33 q39 q28) :) :); have q115 := (fun (q79 : Tropic.Cmp q36 q37 q33 q53) =>
                                     Tropic.Step.cmp_link _ _ _ _ q79 (Tropic.Step.cmp_z q36 (Scale.v G) q33 q39 q28) (Tropic.Op.maxComp q36 a q29 q113) :); have q116 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                     (Tropic.spot_intro q36 q54 14 q53 19 rfl rfl) q115 :); have q117 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 14)) q116 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) q109 :);
                                     have q120 := (fun (q72 : ¬Tropic.Cmp q36 q37 q33 q52) => have q78 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q36 q54 12 q52 19 rfl rfl) q72 :); have q118 := (Tropic.Lin.plus _ _ _ _
                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12))) q78 _ q117 :); (Tropic.Lin.finish q36 q54 false q33 false (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q36 q54 1 q33 19 rfl rfl)
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.Pack.spot (Nat.pow 19 13))) (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 14)) (Tropic.Pack.spot (Nat.pow 19 13))) (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 19 11)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11)))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 14))
                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) (Tropic.Lin.plus _ _ _ _ _ q77 _ q118) 0 (@Tropic.checked q36 q54 _ 19 rfl rfl) (Tropic.Step.cmp_z q36 (Scale.v G) q33 q39 q28) :) :);
                                     have q121 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q36 q54 1 q33 19 rfl rfl) _ _ (Tropic.spot_intro q36 q54 12 q52 19 rfl rfl) (Classical.byContradiction q120) (Tropic.Step.cmp_z q36
                                     (Scale.v G) q33 q39 q28) (Tropic.Mag.rootMark q36 q37) :); have q122 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q120) (Tropic.Step.cmp_z q36 (Scale.v G) q33 q39 q28) :);
                                     have q125 := (fun (q68 : Tropic.Cmp q36 q37 q52 a) => have q123 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q36 q54 12 q52 19 rfl rfl) _ _ (Tropic.spot_intro q36 q54 5 a 19 rfl rfl) q68 q122
                                     (Tropic.Mag.rootMark q36 q37) :); have q124 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q36 q54 5 a 19 rfl rfl) _ _ (Tropic.spot_intro q36 q54 1 q33 19 rfl rfl) q71 q63 _
                                     (Tropic.Mag.plus _ _ _ _ q121 _ q123) (@Tropic.checked q36 q54 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q124 :) :); have q126 := (Tropic.Lin.ofSmall _ _ true _ false _ _
                                     (Tropic.spot_intro q36 q54 5 a 19 rfl rfl) q125 :); have q127 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q52 _ q67) (Tropic.Pack.spot (Nat.pow 19 5)) q126 :); have q132 := (fun
                                     (q130 : Tropic.Cmp q36 q37 q52 q53) => Tropic.Step.cmp_link _ _ _ _ q130 q122 (Tropic.Op.maxComp q36 a q29 q113) :); have q133 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                     (Tropic.spot_intro q36 q54 14 q53 19 rfl rfl) q132 :); have q134 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 10)) q129 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14))) q133 :);
                                     have q139 := (fun (q136 : Tropic.Good q36 true true q52) => have q137 := (Tropic.Step.sign_zero _ _ (Tropic.Op.minY q36 (q4 q27) b) q136 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q120)
                                     (Tropic.Step.cmp_z q36 (Scale.v G) q33 q39 q28) q137 :) :); have q141 := (fun (q64 : ¬Tropic.Promo q36 true q52 b) => have q128 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                     (Tropic.spot_intro q36 q54 0 b 19 rfl rfl) q64 :); have q135 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) q128 _ q134 :); (Tropic.Lin.finish q36 q54 true q52 true
                                     (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.spot_intro q36 q54 12 q52 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.Pack.spot (Nat.pow 19 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 14))
                                     (Tropic.Pack.spot (Nat.pow 19 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11)))))) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))
                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14)))))) (Tropic.Lin.plus _ _ _ _ _ q127 _ q135) 0 (@Tropic.checked q36 q54 _ 19 rfl rfl) q139 :) :);
                                     have q142 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q141) :); have q143 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q36 q54 0 b 19 rfl rfl) _ _
                                     (Tropic.spot_intro q36 q54 1 q33 19 rfl rfl) q59 (Tropic.Step.cmp_link _ q37 _ _ q142 q122) _ (@Tropic.Mag.plus q36 q54 q37 _ q121 _ (@Tropic.Mag.weak q36 q54 q37 q37 q52 _
                                     (Tropic.spot_intro q36 q54 12 q52 19 rfl rfl) b _ (Tropic.spot_intro q36 q54 0 b 19 rfl rfl) q142 q122 (Tropic.Mag.rootMark q36 q37))) (@Tropic.checked q36 q54 _ 19 rfl rfl) :);
                                     (Tropic.Mag.finish _ _ q143 :) :); have q145 := (Tropic.Step.of_zero q36 a false (Classical.byContradiction q144) :); have q146 := (fun (q62 : Tropic.Promo q36 false q45 a) =>
                                     Tropic.Step.promo_sign _ _ _ _ q62 q145 :); have q147 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q36 q54 5 a 19 rfl rfl) q146 :); have q154 := (fun (q60 : ¬Tropic.Promo q36 true q45 b) =>
                                     have q148 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q36 q54 0 b 19 rfl rfl) q60 :); have q149 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 5)) q147 (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 19 0))) q148 :); (Tropic.Lin.finish q36 q54 true q45 true (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.spot_intro q36 q54 4 q45 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                     (Nat.pow 19 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))))) (Tropic.Lin.plus _ _ _ _ _ q61 _ q149) 0 (@Tropic.checked q36 q54 _ 19 rfl rfl) q152 :) :);
                                     have q155 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q154) :); have q170 := (Tropic.Lin.ofGood _ _ _ q51 _ _ _ (Tropic.spot_intro q36 q54 5 a 19 rfl rfl) q145 :);
                                     have q171 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q36 q54 _ q51 _ q67) (Tropic.Pack.spot (Nat.pow 19 5)) q170 :); have q180 := (fun (q160 : Tropic.Cmp q36 q37 q33 q51) =>
                                     have q161 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q36 q54 1 q33 19 rfl rfl) _ _ (Tropic.spot_intro q36 q54 10 q51 19 rfl rfl) q160 (Tropic.Step.cmp_z q36 (Scale.v G) q33 q39 q28)
                                     (Tropic.Mag.rootMark q36 q37) :); have q165 := (Tropic.Step.cmp_link _ _ _ _ q160 (Tropic.Step.cmp_z q36 (Scale.v G) q33 q39 q28) :); have q166 := (Tropic.Step.of_zero _ _ true
                                     (Tropic.Op.maxComp q36 a q29 q165) :); have q167 := (Tropic.Lin.ofGood _ _ _ q51 _ _ _ (Tropic.spot_intro q36 q54 14 q53 19 rfl rfl) q166 :); have q168 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                     (Nat.pow 19 12)) q164 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14))) q167 :); have q175 := (fun (q172 : Tropic.Good q36 true true q51) => have q173 := (Tropic.Step.sign_zero _ _
                                     (Tropic.Op.maxX q36 a q29) q172 :); (Tropic.Step.cmp_link _ _ _ _ q160 (Tropic.Step.cmp_z q36 (Scale.v G) q33 q39 q28) q173 :) :); have q177 := (fun (q162 : ¬Tropic.Cmp q36 q37 q51 b) =>
                                     have q163 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q36 q54 0 b 19 rfl rfl) q162 :); have q169 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 19 0))) q163 _ q168 :); (Tropic.Lin.finish q36 q54 true q51 true (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.spot_intro q36 q54 10 q51 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.Pack.spot (Nat.pow 19 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))))
                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11)))))
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 14)) (Tropic.Pack.spot (Nat.pow 19 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11)))))) (Tropic.Pack.spot (Nat.pow 19 5)))
                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14))))))
                                     (Tropic.Lin.plus _ _ _ _ _ q171 _ q169) 0 (@Tropic.checked q36 q54 _ 19 rfl rfl) q175 :) :); have q178 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q36 q54 10 q51 19 rfl rfl) _ _
                                     (Tropic.spot_intro q36 q54 0 b 19 rfl rfl) (Classical.byContradiction q177) q165 (Tropic.Mag.rootMark q36 q37) :); have q179 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                     (Tropic.spot_intro q36 q54 0 b 19 rfl rfl) _ _ (Tropic.spot_intro q36 q54 1 q33 19 rfl rfl) q59 (Tropic.Step.cmp_link _ q37 _ _ q155 q158) _ (Tropic.Mag.plus _ _ _ _ q161 _ q178)
                                     (@Tropic.checked q36 q54 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q179 :) :); have q181 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q36 q54 10 q51 19 rfl rfl) q180 :);
                                     have q186 := (fun (q159 : ¬Tropic.Cmp q36 q37 q33 q43) => have q182 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q36 q54 2 q43 19 rfl rfl) q159 :); have q183 := (Tropic.Lin.plus _ _ _ _
                                     (Tropic.Pack.spot (Nat.pow 19 10)) q181 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) q182 :); have q184 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q33 _ q81) _ q183 :);
                                     (Tropic.Lin.finish q36 q54 false q33 false (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q36 q54 1 q33 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1))
                                     (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 19 2))))) q184 0 (@Tropic.checked q36 q54 _ 19 rfl rfl) (Tropic.Step.cmp_z q36 (Scale.v G) q33 q39 q28) :) :); have q187 := (Tropic.Mag.weak _ _ _ _ _ _
                                     (Tropic.spot_intro q36 q54 1 q33 19 rfl rfl) _ _ (Tropic.spot_intro q36 q54 2 q43 19 rfl rfl) (Classical.byContradiction q186) (Tropic.Step.cmp_z q36 (Scale.v G) q33 q39 q28)
                                     (Tropic.Mag.rootMark q36 q37) :); have q190 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q186) (Tropic.Step.cmp_z q36 (Scale.v G) q33 q39 q28) :); have q192 := (fun
                                     (q189 : Tropic.Cmp q36 q37 q43 a) => Tropic.Step.cmp_link _ _ _ _ q189 q190 (Classical.byContradiction q144) :); have q193 := (Tropic.Lin.ofSmall _ _ true _ false _ _
                                     (Tropic.spot_intro q36 q54 5 a 19 rfl rfl) q192 :); have q194 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q43 _ q87) (Tropic.Pack.spot (Nat.pow 19 5)) q193 :);
                                     have q196 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp q36 a q31 q190) :); have q197 := (Tropic.Lin.ofGood _ _ _ q43 _ _ _ (Tropic.spot_intro q36 q54 9 q49 19 rfl rfl) q196 :);
                                     have q198 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 6)) q94 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) q197 :); have q203 := (fun (q200 : Tropic.Good q36 true true q43) =>
                                     have q201 := (Tropic.Step.sign_zero _ _ (Tropic.Op.maxX q36 a q31) q200 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q186) (Tropic.Step.cmp_z q36 (Scale.v G) q33 q39 q28) q201 :) :);
                                     have q205 := (fun (q188 : ¬Tropic.Promo q36 true q43 b) => have q195 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q36 q54 0 b 19 rfl rfl) q188 :); have q199 := (Tropic.Lin.plus _ _ _ _
                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) q195 _ q198 :); (Tropic.Lin.finish q36 q54 true q43 true (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.spot_intro q36 q54 2 q43 19 rfl rfl)
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 19 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 19 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))))
                                     (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 19 9)))))) (Tropic.Lin.plus _ _ _ _ _ q194 _ q199) 0 (@Tropic.checked q36 q54 _ 19 rfl rfl) q203 :) :); have q206 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q205) :);
                                     have q207 := (Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q36 q54 2 q43 19 rfl rfl) _ _ (Tropic.spot_intro q36 q54 0 b 19 rfl rfl) q206 q190 (Tropic.Mag.rootMark q36 q37) :);
                                     have q209 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q36 q54 0 b 19 rfl rfl) _ _ (Tropic.spot_intro q36 q54 1 q33 19 rfl rfl) q59 (Tropic.Step.cmp_link _ q37 _ _ q155 q158) _
                                     (Tropic.Mag.plus _ _ _ _ q187 _ q207) q208 :); (Tropic.Mag.finish _ _ q209 :) :); (id (Classical.byContradiction q210) :) :); have q212 := (@Plot.app _ _ _ _ _ _ _ _ q26 q211 (plot_proof q211) :);
                                     (Plot.app q9 (Plot.app q10 q212) :) :); (@plot_fun q1 (fun i => NSA.Obj.El q5) (fun i x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (fun i => instLawElInternalSpaceDyn q5)
                                                                                (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i y => f y - f a - d * Scale.res' G (t y - t a) (q373 y)) q213 :))) ha hb l
    (fun x y => f y - f x - d * G.res' (t y - t x) (by unfold t; (set_option backward.isDefEq.respectTransparency false in
                                                                  let q2 := min y b
                                                                  let q3 := max a q2 - max a (min x b)
                                                                  have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                  let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                  let q7 := Tropic.Step.two q6
                                                                  have q10 := fun (q8 : Tropic.Good q6 false false (Tropic.Step.one q6)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q8)
                                                                  let q12 := Tropic.Op.sub q6 (max a (min x b)) a
                                                                  let q13 := Tropic.Op.sub q6 b a
                                                                  let q14 := Tropic.Op.sub q6 (max a q2) a
                                                                  let q15 := Tropic.Op.sub q6 b q2
                                                                  let q16 := Tropic.Op.sub q6 (max a q2) q2
                                                                  let q17 : (Tropic.Basis q6) := { base := 19, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => b) (Tropic.fork q6 1 (fun h => q3) fun h => q12))
                                                                                                     (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => Tropic.Step.one q6) fun h => q13) (Tropic.fork q6 5 (fun h => a) fun h => Tropic.Op.sub q6 b
                                                                                                     (min x b)))) (Tropic.fork q6 10 (Tropic.fork q6 8 (Tropic.fork q6 7 (fun h => min x b) fun h => max a (min x b)) (Tropic.fork q6 9
                                                                    (fun h => Tropic.Op.sub q6 (max a (min x b)) (min x b)) fun h => q14)) (Tropic.fork q6 12 (Tropic.fork q6 11 (fun h => max a q2) fun h => q15) (Tropic.fork q6 13 (fun h =>
                                                                    q2) fun h => q16))) }
                                                                  have q18 := Tropic.spot_intro q6 q17 3 (Tropic.Step.one q6) 19 rfl rfl
                                                                  have q21 := Tropic.checked q6 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))
                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                    (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))))) 19 rfl rfl
                                                                  have q25 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 q13 _ (Tropic.spot_intro q6 q17 4 q13 19 rfl rfl) a _
                                                                    (@Tropic.spot_intro q6 q17 5 a 19 rfl rfl) b _ (Tropic.spot_intro q6 q17 0 b 19 rfl rfl) (@Tropic.Op.subRow q6 b a)))
                                                                  have q29 := Tropic.spot_intro q6 q17 11 (max a q2) 19 rfl rfl
                                                                  have q30 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q17 14 q16 19 rfl rfl) _ _ (Tropic.spot_intro q6 q17 13 q2 19 rfl rfl) _ _ q29 (Tropic.Op.subRow q6 (max a q2) q2)
                                                                  have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 q14 _ (@Tropic.spot_intro q6 q17 10 q14 19 rfl rfl) a _
                                                                    (Tropic.spot_intro q6 q17 5 a 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 11 _ 19 rfl rfl) (@Tropic.Op.subRow q6 _ a))) _ q30
                                                                  have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 q15 _ (Tropic.spot_intro q6 q17 12 q15 19 rfl rfl) q2 _
                                                                    (@Tropic.spot_intro q6 q17 13 q2 19 rfl rfl) b _ (Tropic.spot_intro q6 q17 0 b 19 rfl rfl) (@Tropic.Op.subRow q6 b q2))) _ q31
                                                                  have q38 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q6 q17 _ (@Tropic.Lin.radd q6 q17 q15 _ (Tropic.spot_intro q6 q17 12 q15 19 rfl rfl) q2 _
                                                                    (Tropic.spot_intro q6 q17 13 q2 19 rfl rfl) b _ (Tropic.spot_intro q6 q17 0 b 19 rfl rfl) (@Tropic.Op.subRow q6 b q2)) _ (@Tropic.Lin.rzNeg q6 q17 _ q30)) _
                                                                    (@Tropic.Lin.rzPlus q6 q17 _ (@Tropic.Lin.radd q6 q17 q12 _ (@Tropic.spot_intro q6 q17 2 q12 19 rfl rfl) a _ (Tropic.spot_intro q6 q17 5 a 19 rfl rfl) _ _
                                                                    (@Tropic.spot_intro q6 q17 8 _ 19 rfl rfl) (@Tropic.Op.subRow q6 _ a)) _ (@Tropic.Lin.radd q6 q17 q3 _ (Tropic.spot_intro q6 q17 1 q3 19 rfl rfl) _ _
                                                                    (@Tropic.spot_intro q6 q17 8 _ 19 rfl rfl) _ _ q29 (@Tropic.Op.subRow q6 _ _)))
                                                                  have q46 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 q14 _ (@Tropic.spot_intro q6 q17 10 q14 19 rfl rfl) a _
                                                                    (Tropic.spot_intro q6 q17 5 a 19 rfl rfl) _ _ q29 (@Tropic.Op.subRow q6 _ a))) _ (@Tropic.Lin.rzPlus q6 q17 _ (@Tropic.Lin.radd q6 q17 q12 _
                                                                    (@Tropic.spot_intro q6 q17 2 q12 19 rfl rfl) a _ (Tropic.spot_intro q6 q17 5 a 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 8 _ 19 rfl rfl) (@Tropic.Op.subRow q6 _ a)) _
                                                                    (@Tropic.Lin.radd q6 q17 q3 _ (Tropic.spot_intro q6 q17 1 q3 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 8 _ 19 rfl rfl) _ _ q29 (@Tropic.Op.subRow q6 _ _)))
                                                                  have q50 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 q12 _ (Tropic.spot_intro q6 q17 2 q12 19 rfl rfl) a _
                                                                    (Tropic.spot_intro q6 q17 5 a 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 8 _ 19 rfl rfl) (@Tropic.Op.subRow q6 _ a))) _ (@Tropic.Lin.radd q6 q17 _ _
                                                                    (@Tropic.spot_intro q6 q17 9 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 7 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 8 _ 19 rfl rfl) (@Tropic.Op.subRow q6 _ _))
                                                                  have q51 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 6 _ 19 rfl rfl) _ _
                                                                    (@Tropic.spot_intro q6 q17 7 _ 19 rfl rfl) b _ (Tropic.spot_intro q6 q17 0 b 19 rfl rfl) (@Tropic.Op.subRow q6 b _))) _ q50
                                                                  have q58 := Tropic.spot_intro q6 q17 6 (Tropic.Op.sub q6 b (min x b)) 19 rfl rfl
                                                                  have q59 := Tropic.Lin.ofGood _ _ true q12 false _ _ q58 (Tropic.Op.minY q6 x b)
                                                                  have q60 := Tropic.spot_intro q6 q17 9 (Tropic.Op.sub q6 (max a (min x b)) (min x b)) 19 rfl rfl
                                                                  have q94 := Tropic.Lin.ofGood _ _ true q15 false _ _ (Tropic.spot_intro q6 q17 10 q14 19 rfl rfl) (Tropic.Op.maxX q6 a q2)
                                                                  have q117 := fun (q115 : Tropic.Good q6 true true q13) => Iff.mp (Tropic.Op.ltNot q6 a b) l (@Iff.mpr _ _ (@Tropic.Op.leSub q6 b a) q115)
                                                                  have q123 := fun (q121 : Tropic.Good q6 false false q13) => have q122 := (@Iff.mpr _ (Tropic.Good q6 true true q13) (Tropic.Op.leSub q6 b a)
                                                                    (Tropic.Step.of_zero _ _ true q121) :); (Iff.mp (Tropic.Op.ltNot q6 a b) l q122 :)
                                                                  have q129 := Tropic.Lin.ofGood _ _ true q14 false _ _ (Tropic.spot_intro q6 q17 12 q15 19 rfl rfl) (Tropic.Op.minY q6 y b)
                                                                  have q170 := Tropic.checked q6 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))))
                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                    (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) 19 rfl rfl
                                                                  have q172 := fun (q1 : ¬Scale.Mod G q3) => have q11 := (Tropic.Step.cmp_z q6 (Scale.v G) q3 (Tropic.Step.one q6) q1 :); have q23 := (fun (q4 : Tropic.Cmp q6 q7 q3 b) =>
                                                                    have q19 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 0 b 19 rfl rfl) _ _ q18 hb (Tropic.Step.cmp_link _ _ _ _ q4 q11) (Tropic.Mag.rootMark q6 (Scale.v G)) :);
                                                                    have q20 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 1 q3 19 rfl rfl) _ _ (Tropic.spot_intro q6 q17 0 b 19 rfl rfl) q4 q11 (Tropic.Mag.twoMark q6
                                                                    (Scale.v G)) :); have q22 := (Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ (Tropic.spot_intro q6 q17 1 q3 19 rfl rfl) q1 q10 _ (Tropic.Mag.plus _ _ _ _ q19 _ q20) q21 :);
                                                                    (Tropic.Mag.finish _ _ q22 :) :); have q40 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q17 0 b 19 rfl rfl) q23 :); have q109 := (fun
                                                                    (q27 : ¬Tropic.Good q6 false false a) => have q36 := (fun (q34 : Tropic.Cmp q6 q7 q3 a) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q6 q17 _ _ _ _ q18 q3 _
                                                                    (Tropic.spot_intro q6 q17 1 q3 19 rfl rfl) q1 q10 _ (@Tropic.Mag.plus q6 q17 _ _ (@Tropic.Mag.weak q6 q17 _ _ a _ (Tropic.spot_intro q6 q17 5 a 19 rfl rfl) _ _ q18 ha q27
                                                                    (Tropic.Mag.rootMark q6 (Scale.v G))) _ (@Tropic.Mag.weak q6 q17 _ q7 q3 _ (Tropic.spot_intro q6 q17 1 q3 19 rfl rfl) a _ (Tropic.spot_intro q6 q17 5 a 19 rfl rfl) q34 q11
                                                                    (Tropic.Mag.twoMark q6 (Scale.v G)))) (@Tropic.checked q6 q17 _ 19 rfl rfl)) :); have q39 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                                    (Tropic.spot_intro q6 q17 5 a 19 rfl rfl) q36 :); have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) q39 (Tropic.Pack.spot
                                                                    (Nat.pow 19 0)) q40 :); have q42 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q3 _ q38) _ q41 :); have q73 := (fun (q48 : Tropic.Cmp q6 q7 q3 q12) =>
                                                                    have q54 := (fun (q52 : Tropic.Cmp q6 q7 q12 a) => have q53 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 5 a 19 rfl rfl) _ _
                                                                    (Tropic.spot_intro q6 q17 1 q3 19 rfl rfl) q36 q27 _ (@Tropic.Mag.plus q6 q17 q7 _ (@Tropic.Mag.weak q6 q17 q7 q7 q3 _ (Tropic.spot_intro q6 q17 1 q3 19 rfl rfl) q12 _
                                                                    (Tropic.spot_intro q6 q17 2 q12 19 rfl rfl) q48 q11 (@Tropic.Mag.rootMark q6 q7)) _ (@Tropic.Mag.weak q6 q17 q7 q7 q12 _ (Tropic.spot_intro q6 q17 2 q12 19 rfl rfl) a _
                                                                    (Tropic.spot_intro q6 q17 5 a 19 rfl rfl) q52 (@Tropic.Step.cmp_link q6 q7 q3 q12 q48 q11) (@Tropic.Mag.rootMark q6 q7))) (@Tropic.checked q6 q17 _ 19 rfl rfl) :);
                                                                    (Tropic.Mag.finish _ _ q53 :) :); have q55 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q6 q17 5 a 19 rfl rfl) q54 :);
                                                                    have q56 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q51) (Tropic.Pack.spot (Nat.pow 19 5)) q55 :); have q61 := (Tropic.Op.maxComp q6 a (min x b)
                                                                    (Tropic.Step.cmp_link _ _ _ _ q48 q11) :); have q62 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q60 (Tropic.Step.of_zero _ _ true q61) :); have q63 := (Tropic.Lin.plus _ _ _ _
                                                                    (Tropic.Pack.spot (Nat.pow 19 6)) q59 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) q62 :); have q67 := (fun (q65 : Tropic.Good q6 true true q12) =>
                                                                    have q66 := (Tropic.Step.sign_zero _ _ (Tropic.Op.maxX q6 a (min x b)) q65 :); (Tropic.Step.cmp_link _ _ _ _ q48 q11 q66 :) :); have q69 := (fun
                                                                    (q49 : ¬Tropic.Promo q6 true q12 b) => have q57 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q17 0 b 19 rfl rfl) q49 :); have q64 := (Tropic.Lin.plus _ _ _ _
                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) q57 _ q63 :); (Tropic.Lin.finish q6 q17 true q12 true (Tropic.Pack.spot (Nat.pow 19 2))
                                                                    (Tropic.spot_intro q6 q17 2 q12 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                    (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))) (Tropic.Pack.plus
                                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))))) (Tropic.Pack.spot
                                                                    (Nat.pow 19 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.swap
                                                                    (Tropic.Pack.spot (Nat.pow 19 9)))))) (Tropic.Lin.plus _ _ _ _ _ q56 _ q64) 0 (@Tropic.checked q6 q17 _ 19 rfl rfl) q67 :) :); have q70 := (Tropic.Step.promo_cmp _ _ _ _
                                                                    (Classical.byContradiction q69) :); have q71 := (Tropic.Step.cmp_link _ q7 _ _ q70 (Tropic.Step.cmp_link _ _ _ _ q48 q11) :); have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                    (Tropic.spot_intro q6 q17 0 b 19 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 q3 19 rfl rfl) q23 q71 _ (@Tropic.Mag.plus q6 q17 q7 _ (@Tropic.Mag.weak q6 q17 q7 q7 q3 _
                                                                    (Tropic.spot_intro q6 q17 1 q3 19 rfl rfl) q12 _ (Tropic.spot_intro q6 q17 2 q12 19 rfl rfl) q48 q11 (@Tropic.Mag.rootMark q6 q7)) _ (@Tropic.Mag.weak q6 q17 q7 q7 q12 _
                                                                    (Tropic.spot_intro q6 q17 2 q12 19 rfl rfl) b _ (Tropic.spot_intro q6 q17 0 b 19 rfl rfl) q70 (Tropic.Step.cmp_link _ _ _ _ q48 q11) (@Tropic.Mag.rootMark q6 q7)))
                                                                    (@Tropic.checked q6 q17 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q72 :) :); have q74 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                                    (Tropic.spot_intro q6 q17 2 q12 19 rfl rfl) q73 :); have q78 := (fun (q45 : Tropic.Good q6 false false q14) => have q47 := (Tropic.Lin.ofGood _ _ _ q3 _ _ _
                                                                    (Tropic.spot_intro q6 q17 10 q14 19 rfl rfl) q45 :); have q75 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 10)) q47 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                    (Nat.pow 19 2))) q74 :); have q76 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q3 _ q46) _ q75 :); (Tropic.Lin.finish q6 q17 false q3 false (Tropic.Pack.spot
                                                                    (Nat.pow 19 1)) (Tropic.spot_intro q6 q17 1 q3 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                    (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                    (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                    (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11)))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                    (Nat.pow 19 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) q76 0 (@Tropic.checked q6 q17 _ 19 rfl rfl) q11 :) :); have q80 := (fun
                                                                    (q44 : Tropic.Cmp q6 q7 q3 q16) => Tropic.Step.cmp_link _ _ _ _ q44 q11 (Tropic.Op.maxComp q6 a q2 q78) :); have q81 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                    (Tropic.spot_intro q6 q17 14 q16 19 rfl rfl) q80 :); have q82 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 14)) q81 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                    (Nat.pow 19 2))) q74 :); have q85 := (fun (q37 : ¬Tropic.Cmp q6 q7 q3 q15) => have q43 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                                    (Tropic.spot_intro q6 q17 12 q15 19 rfl rfl) q37 :); have q83 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12))) q43 _ q82 :);
                                                                    (Tropic.Lin.finish q6 q17 false q3 false (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q6 q17 1 q3 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.Pack.spot (Nat.pow 19 13))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                    (Nat.pow 19 0)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 14)) (Tropic.Pack.spot (Nat.pow 19 13))) (Tropic.Pack.swap
                                                                    (Tropic.Pack.spot (Nat.pow 19 11)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 5)))
                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.spot (Nat.pow 19 8)))
                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.spot (Nat.pow 19 0))))
                                                                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 14)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                    (Nat.pow 19 2)))))) (Tropic.Lin.plus _ _ _ _ _ q42 _ q83) 0 (@Tropic.checked q6 q17 _ 19 rfl rfl) q11 :) :); have q86 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                    (Tropic.spot_intro q6 q17 1 q3 19 rfl rfl) _ _ (Tropic.spot_intro q6 q17 12 q15 19 rfl rfl) (Classical.byContradiction q85) q11 (Tropic.Mag.rootMark q6 q7) :);
                                                                    have q87 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q85) q11 :); have q90 := (fun (q33 : Tropic.Cmp q6 q7 q15 a) =>
                                                                    have q88 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 12 q15 19 rfl rfl) _ _ (Tropic.spot_intro q6 q17 5 a 19 rfl rfl) q33 q87 (Tropic.Mag.rootMark q6 q7) :);
                                                                    have q89 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 5 a 19 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 q3 19 rfl rfl) q36 q27 _
                                                                    (Tropic.Mag.plus _ _ _ _ q86 _ q88) (@Tropic.checked q6 q17 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q89 :) :); have q91 := (Tropic.Lin.ofSmall _ _ true _ false _ _
                                                                    (Tropic.spot_intro q6 q17 5 a 19 rfl rfl) q90 :); have q92 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q32) (Tropic.Pack.spot (Nat.pow 19 5)) q91 :);
                                                                    have q97 := (fun (q95 : Tropic.Cmp q6 q7 q15 q16) => Tropic.Step.cmp_link _ _ _ _ q95 q87 (Tropic.Op.maxComp q6 a q2 q78) :);
                                                                    have q98 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q17 14 q16 19 rfl rfl) q97 :); have q99 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                    (Nat.pow 19 10)) q94 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14))) q98 :); have q104 := (fun (q101 : Tropic.Good q6 true true q15) =>
                                                                    have q102 := (Tropic.Step.sign_zero _ _ (Tropic.Op.minY q6 y b) q101 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q85) q11 q102 :) :); have q106 := (fun
                                                                    (q28 : ¬Tropic.Promo q6 true q15 b) => have q93 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q17 0 b 19 rfl rfl) q28 :);
                                                                    have q100 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) q93 _ q99 :); (Tropic.Lin.finish q6 q17 true q15 true (Tropic.Pack.spot
                                                                    (Nat.pow 19 12)) (Tropic.spot_intro q6 q17 12 q15 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                    (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.Pack.spot (Nat.pow 19 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11)))))
                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 14)) (Tropic.Pack.spot (Nat.pow 19 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))))))
                                                                    (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10))
                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14)))))) (Tropic.Lin.plus _ _ _ _ _ q92 _ q100) 0 (@Tropic.checked q6 q17 _ 19 rfl rfl) q104 :) :);
                                                                    have q107 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q106) :); have q108 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 0 b 19 rfl rfl) _ _
                                                                    (Tropic.spot_intro q6 q17 1 q3 19 rfl rfl) q23 (Tropic.Step.cmp_link _ q7 _ _ q107 q87) _ (@Tropic.Mag.plus q6 q17 q7 _ q86 _ (@Tropic.Mag.weak q6 q17 q7 q7 q15 _
                                                                    (Tropic.spot_intro q6 q17 12 q15 19 rfl rfl) b _ (Tropic.spot_intro q6 q17 0 b 19 rfl rfl) q107 q87 (Tropic.Mag.rootMark q6 q7))) (@Tropic.checked q6 q17 _ 19 rfl rfl) :);
                                                                    (Tropic.Mag.finish _ _ q108 :) :); have q110 := (Tropic.Step.of_zero q6 a false (Classical.byContradiction q109) :); have q111 := (fun
                                                                    (q26 : Tropic.Promo q6 false q13 a) => Tropic.Step.promo_sign _ _ _ _ q26 q110 :); have q112 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                    (Tropic.spot_intro q6 q17 5 a 19 rfl rfl) q111 :); have q119 := (fun (q24 : ¬Tropic.Promo q6 true q13 b) => have q113 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                    (Tropic.spot_intro q6 q17 0 b 19 rfl rfl) q24 :); have q114 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 5)) q112 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                    (Nat.pow 19 0))) q113 :); (Tropic.Lin.finish q6 q17 true q13 true (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.spot_intro q6 q17 4 q13 19 rfl rfl) (Tropic.Pack.plus
                                                                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                    (Nat.pow 19 0))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))))) (Tropic.Lin.plus _ _ _ _ _ q25 _ q114) 0
                                                                    (@Tropic.checked q6 q17 _ 19 rfl rfl) q117 :) :); have q120 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q119) :);
                                                                    have q134 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q6 q17 5 a 19 rfl rfl) q110 :); have q135 := (Tropic.Lin.plus _ _ _ _ _
                                                                    (@Tropic.Lin.ofZero q6 q17 _ q14 _ q32) (Tropic.Pack.spot (Nat.pow 19 5)) q134 :); have q143 := (fun (q125 : Tropic.Cmp q6 q7 q3 q14) =>
                                                                    have q126 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 1 q3 19 rfl rfl) _ _ (Tropic.spot_intro q6 q17 10 q14 19 rfl rfl) q125 q11
                                                                    (Tropic.Mag.rootMark q6 q7) :); have q130 := (Tropic.Op.maxComp q6 a q2 (Tropic.Step.cmp_link _ _ _ _ q125 q11) :); have q131 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _
                                                                    (Tropic.spot_intro q6 q17 14 q16 19 rfl rfl) (Tropic.Step.of_zero _ _ true q130) :); have q132 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 12)) q129
                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14))) q131 :); have q138 := (fun (q136 : Tropic.Good q6 true true q14) => have q137 := (Tropic.Step.sign_zero _ _
                                                                    (Tropic.Op.maxX q6 a q2) q136 :); (Tropic.Step.cmp_link _ _ _ _ q125 q11 q137 :) :); have q140 := (fun (q127 : ¬Tropic.Cmp q6 q7 q14 b) =>
                                                                    have q128 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q17 0 b 19 rfl rfl) q127 :); have q133 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                    (Tropic.Pack.spot (Nat.pow 19 0))) q128 _ q132 :); (Tropic.Lin.finish q6 q17 true q14 true (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.spot_intro q6 q17 10 q14 19 rfl rfl)
                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.Pack.spot
                                                                    (Nat.pow 19 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                    (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                    (Nat.pow 19 14)) (Tropic.Pack.spot (Nat.pow 19 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11)))))) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.plus
                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14))))))
                                                                    (Tropic.Lin.plus _ _ _ _ _ q135 _ q133) 0 (@Tropic.checked q6 q17 _ 19 rfl rfl) q138 :) :); have q141 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                    (Tropic.spot_intro q6 q17 10 q14 19 rfl rfl) _ _ (Tropic.spot_intro q6 q17 0 b 19 rfl rfl) (Classical.byContradiction q140) (Tropic.Step.cmp_link _ _ _ _ q125 q11)
                                                                    (Tropic.Mag.rootMark q6 q7) :); have q142 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 0 b 19 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 q3 19 rfl rfl) q23
                                                                    (Tropic.Step.cmp_link _ q7 _ _ q120 q123) _ (Tropic.Mag.plus _ _ _ _ q126 _ q141) (@Tropic.checked q6 q17 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q142 :) :);
                                                                    have q144 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q17 10 q14 19 rfl rfl) q143 :); have q149 := (fun (q124 : ¬Tropic.Cmp q6 q7 q3 q12) =>
                                                                    have q145 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q17 2 q12 19 rfl rfl) q124 :); have q146 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                    (Nat.pow 19 10)) q144 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) q145 :); have q147 := (Tropic.Lin.plus _ _ _ _ _
                                                                    (Tropic.Lin.ofZero _ _ false q3 _ q46) _ q146 :); (Tropic.Lin.finish q6 q17 false q3 false (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q6 q17 1 q3 19 rfl rfl)
                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 5)))
                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot
                                                                    (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.spot
                                                                    (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                    (Nat.pow 19 2))))) q147 0 (@Tropic.checked q6 q17 _ 19 rfl rfl) q11 :) :); have q150 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 1 q3 19 rfl rfl) _ _
                                                                    (Tropic.spot_intro q6 q17 2 q12 19 rfl rfl) (Classical.byContradiction q149) q11 (Tropic.Mag.rootMark q6 q7) :); have q153 := (Tropic.Step.cmp_link _ _ _ _
                                                                    (Classical.byContradiction q149) q11 :); have q155 := (fun (q152 : Tropic.Cmp q6 q7 q12 a) => Tropic.Step.cmp_link _ _ _ _ q152 q153 (Classical.byContradiction q109) :);
                                                                    have q156 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q6 q17 5 a 19 rfl rfl) q155 :); have q157 := (Tropic.Lin.plus _ _ _ _ _
                                                                    (Tropic.Lin.ofZero _ _ true q12 _ q51) (Tropic.Pack.spot (Nat.pow 19 5)) q156 :); have q159 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp q6 a (min x b) q153) :);
                                                                    have q160 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 6)) q59 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))
                                                                    (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q60 q159) :); have q165 := (fun (q162 : Tropic.Good q6 true true q12) => have q163 := (Tropic.Step.sign_zero _ _ (Tropic.Op.maxX q6 a
                                                                    (min x b)) q162 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q149) q11 q163 :) :); have q167 := (fun (q151 : ¬Tropic.Promo q6 true q12 b) =>
                                                                    have q158 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q17 0 b 19 rfl rfl) q151 :); have q161 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                    (Nat.pow 19 0))) q158 _ q160 :); (Tropic.Lin.finish q6 q17 true q12 true (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.spot_intro q6 q17 2 q12 19 rfl rfl) (Tropic.Pack.plus
                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 7)))
                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2))
                                                                    (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9))
                                                                    (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))))) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                    (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))))))
                                                                    (Tropic.Lin.plus _ _ _ _ _ q157 _ q161) 0 (@Tropic.checked q6 q17 _ 19 rfl rfl) q165 :) :); have q168 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q167) :);
                                                                    have q169 := (Tropic.Mag.weak _ _ _ q7 _ _ (Tropic.spot_intro q6 q17 2 q12 19 rfl rfl) _ _ (Tropic.spot_intro q6 q17 0 b 19 rfl rfl) q168 q153
                                                                    (Tropic.Mag.rootMark q6 q7) :); have q171 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 0 b 19 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 q3 19 rfl rfl) q23
                                                                    (Tropic.Step.cmp_link _ q7 _ _ q120 q123) _ (Tropic.Mag.plus _ _ _ _ q150 _ q169) q170 :); (Tropic.Mag.finish _ _ q171 :)
                                                                  exact Classical.byContradiction q172)))
    C (fun x y i j k => by
      unfold Scale.res'
      rw [fix (i.trans j).le k,fix i.le (j.le.trans k),fix le_rfl hab,
        ← sub_add_sub_cancel y x a, Scale.res_add (by (set_option backward.isDefEq.respectTransparency false in
                                                       let q2 := y - x
                                                       have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                       let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                       have q7 := fun (q3 : Tropic.Good q5 false false (Tropic.Step.one q5)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                                       have q9 := Tropic.spot_intro q5 ({ base := 15, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q2) (Tropic.fork q5 2 (fun h => b)
                                                                                            fun h => x)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => y) fun h => Tropic.Op.sub q5 x a) (Tropic.fork q5 6 (fun h => a) fun h =>
                                                         Tropic.Op.sub q5 y b)) }) 5 (Tropic.Op.sub q5 x a) 15 rfl rfl
                                                       have q10 := Tropic.spot_intro q5 ({ base := 15, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q2) (Tropic.fork q5 2 (fun h => b)
                                                                                             fun h => x)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => y) fun h => Tropic.Op.sub q5 x a) (Tropic.fork q5 6 (fun h => a) fun h =>
                                                         Tropic.Op.sub q5 y b)) }) 6 a 15 rfl rfl
                                                       have q11 := Tropic.spot_intro q5 ({ base := 15, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q2) (Tropic.fork q5 2 (fun h => b)
                                                                                             fun h => x)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => y) fun h => Tropic.Op.sub q5 x a) (Tropic.fork q5 6 (fun h => a) fun h =>
                                                         Tropic.Op.sub q5 y b)) }) 3 x 15 rfl rfl
                                                       have q12 := Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 (Tropic.Op.subRow q5 x a)
                                                       have q13 := Tropic.spot_intro q5 ({ base := 15, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q2) (Tropic.fork q5 2 (fun h => b)
                                                                                             fun h => x)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => y) fun h => Tropic.Op.sub q5 x a) (Tropic.fork q5 6 (fun h => a) fun h =>
                                                         Tropic.Op.sub q5 y b)) }) 7 (Tropic.Op.sub q5 y b) 15 rfl rfl
                                                       have q14 := Tropic.spot_intro q5 ({ base := 15, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q2) (Tropic.fork q5 2 (fun h => b)
                                                                                             fun h => x)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => y) fun h => Tropic.Op.sub q5 x a) (Tropic.fork q5 6 (fun h => a) fun h =>
                                                         Tropic.Op.sub q5 y b)) }) 2 b 15 rfl rfl
                                                       have q15 := Tropic.spot_intro q5 ({ base := 15, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q2) (Tropic.fork q5 2 (fun h => b)
                                                                                             fun h => x)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => y) fun h => Tropic.Op.sub q5 x a) (Tropic.fork q5 6 (fun h => a) fun h =>
                                                         Tropic.Op.sub q5 y b)) }) 4 y 15 rfl rfl
                                                       have q16 := Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ q15 (Tropic.Op.subRow q5 y b)
                                                       have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q12) _ q16
                                                       have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ q2 _ (@Tropic.spot_intro q5 _ 1 q2 15 rfl rfl) x _ (@Tropic.spot_intro q5 _ 3 x 15 rfl rfl) y _
                                                         (@Tropic.spot_intro q5 _ 4 y 15 rfl rfl) (@Tropic.Op.subRow q5 y x))) _ q17
                                                       have q22 := fun (q20 : Tropic.Good q5 false false q2) => have q21 := (@Iff.mpr _ (Tropic.Good q5 true true q2) (Tropic.Op.leSub q5 y x) (Tropic.Step.of_zero q5 q2 true q20) :);
                                                         (Iff.mp (Tropic.Op.ltNot q5 x y) j q21 :)
                                                       let q23 := Tropic.Step.two q5
                                                       have q27 := Tropic.spot_intro q5 ({ base := 15, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q2) (Tropic.fork q5 2 (fun h => b)
                                                                                             fun h => x)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => y) fun h => Tropic.Op.sub q5 x a) (Tropic.fork q5 6 (fun h => a) fun h =>
                                                         Tropic.Op.sub q5 y b)) }) 0 (Tropic.Step.one q5) 15 rfl rfl
                                                       have q28 := Tropic.spot_intro q5 ({ base := 15, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q2) (Tropic.fork q5 2 (fun h => b)
                                                                                             fun h => x)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => y) fun h => Tropic.Op.sub q5 x a) (Tropic.fork q5 6 (fun h => a) fun h =>
                                                         Tropic.Op.sub q5 y b)) }) 1 q2 15 rfl rfl
                                                       have q29 := Tropic.checked q5 ({ base := 15, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q2) (Tropic.fork q5 2 (fun h => b)
                                                                                          fun h => x)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => y) fun h => Tropic.Op.sub q5 x a) (Tropic.fork q5 6 (fun h => a) fun h =>
                                                         Tropic.Op.sub q5 y b)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 15 1)))))) 15 rfl rfl
                                                       have q35 := fun (q33 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 x a)) => Iff.mp (Tropic.Op.ltNot q5 a x) i (@Iff.mpr _ _ (@Tropic.Op.leSub q5 x a)
                                                         (@Tropic.Step.sign_cover q5 _ q33))
                                                       have q36 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ q9 (Classical.byContradiction q35)
                                                       have q37 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 y b)) (Tropic.Op.leSub q5 y b) k
                                                       have q38 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 5)) q36 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q13 q37)
                                                       have q42 := fun (q40 : Tropic.Good q5 true true q2) => Iff.mp (Tropic.Op.ltNot q5 x y) j (@Iff.mpr _ _ (Tropic.Op.leSub q5 y x) q40)
                                                       have q48 := Tropic.checked q5 ({ base := 15, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q2) (Tropic.fork q5 2 (fun h => b)
                                                                                          fun h => x)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => y) fun h => Tropic.Op.sub q5 x a) (Tropic.fork q5 6 (fun h => a) fun h =>
                                                         Tropic.Op.sub q5 y b)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 15 1)))))) 15 rfl rfl
                                                       have q50 := fun (q1 : ¬Scale.Mod G q2) => have q31 := (fun (q19 : Tropic.Promo q5 false q2 a) => have q24 := (Tropic.Step.cmp_link _ q23 _ _ (Tropic.Step.promo_cmp _ _ _ _ q19) q22 :);
                                                         have q25 := (Tropic.Mag.weak _ _ _ _ _ _ q10 _ _ (@Tropic.spot_intro q5 _ 0 _ 15 rfl rfl) ha q24 (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q26 := (Tropic.Mag.plus _ _ _ _ q25 _
                                                         (@Tropic.Mag.weak q5 _ _ q23 q2 _ (@Tropic.spot_intro q5 _ 1 q2 15 rfl rfl) a _ q10 (Tropic.Step.promo_cmp _ _ _ _ q19) q22 (@Tropic.Mag.twoMark q5 _)) :);
                                                         have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ q27 _ _ q28 q1 q7 _ q26 q29 :); (Tropic.Mag.finish _ _ q30 :) :); have q32 := (Tropic.Lin.plus _ _ _ _ _
                                                         (Tropic.Lin.ofZero _ _ true q2 _ q18) (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q10 q31) :); have q44 := (fun (q8 : ¬Tropic.Promo q5 true q2 b) =>
                                                         have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (@Tropic.Lin.ofNotPromo q5 _ q2 _ b _ q14 q8) _ q38 :); (Tropic.Lin.finish q5
                                                         ({ base := 15, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q2) (Tropic.fork q5 2 (fun h => b) fun h => x)) (Tropic.fork q5 5
                                                         (Tropic.fork q5 4 (fun h => y) fun h => Tropic.Op.sub q5 x a) (Tropic.fork q5 6 (fun h => a) fun h => Tropic.Op.sub q5 y b)) }) true q2 true (Tropic.Pack.spot (Nat.pow 15 1))
                                                         (@Tropic.spot_intro q5 _ 1 q2 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1))
                                                         (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                         (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7))
                                                         (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))))) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 15 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))))) (Tropic.Lin.plus _ _ _ _ _ q32 _ q39) 0
                                                         (@Tropic.checked q5 _ _ 15 rfl rfl) q42 :) :); have q45 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q44) :); have q46 := (Tropic.Mag.weak _ _ _ _ _ _ q14 _ _ q27 hb
                                                         (Tropic.Step.cmp_link _ q23 _ _ q45 q22) (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q47 := (Tropic.Mag.plus _ _ _ _ q46 _ (@Tropic.Mag.weak q5 _ _ q23 q2 _ q28 b _ q14 q45 q22
                                                         (@Tropic.Mag.twoMark q5 _)) :); have q49 := (Tropic.Mag.forceOut _ _ _ _ _ _ q27 _ _ q28 q1 q7 _ q47 q48 :); (Tropic.Mag.finish _ _ q49 :)
                                                       exact Classical.byContradiction q50)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                  let q2 := x - a
                                                                                                  have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                  let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                                                  have q7 := fun (q3 : Tropic.Good q5 false false (Tropic.Step.one q5)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                                                                                  have q9 := Tropic.spot_intro q5 ({ base := 15, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5)
                                                                                                                                       fun h => q2) (Tropic.fork q5 2 (fun h => b) fun h => a)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => x)
                                                                                                    fun h => Tropic.Op.sub q5 y x) (Tropic.fork q5 6 (fun h => y) fun h => Tropic.Op.sub q5 y b)) }) 5 (Tropic.Op.sub q5 y x) 15 rfl rfl
                                                                                                  have q10 := Tropic.spot_intro q5 ({ base := 15, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5)
                                                                                                                                        fun h => q2) (Tropic.fork q5 2 (fun h => b) fun h => a)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h =>
                                                                                                    x) fun h => Tropic.Op.sub q5 y x) (Tropic.fork q5 6 (fun h => y) fun h => Tropic.Op.sub q5 y b)) }) 4 x 15 rfl rfl
                                                                                                  have q11 := Tropic.spot_intro q5 ({ base := 15, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5)
                                                                                                                                        fun h => q2) (Tropic.fork q5 2 (fun h => b) fun h => a)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h =>
                                                                                                    x) fun h => Tropic.Op.sub q5 y x) (Tropic.fork q5 6 (fun h => y) fun h => Tropic.Op.sub q5 y b)) }) 6 y 15 rfl rfl
                                                                                                  have q12 := Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 (Tropic.Op.subRow q5 y x)
                                                                                                  have q13 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q5 _ 7 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 2 b 15 rfl rfl) _ _ q11
                                                                                                    (Tropic.Op.subRow q5 y b)
                                                                                                  have q14 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q12) _ q13
                                                                                                  have q15 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ q2 _ (@Tropic.spot_intro q5 _ 1 q2 15 rfl rfl) a _
                                                                                                    (@Tropic.spot_intro q5 _ 3 a 15 rfl rfl) x _ (@Tropic.spot_intro q5 _ 4 x 15 rfl rfl) (@Tropic.Op.subRow q5 x a))) _ q14
                                                                                                  have q19 := fun (q17 : Tropic.Good q5 false false q2) => have q18 := (@Iff.mpr _ (Tropic.Good q5 true true q2) (Tropic.Op.leSub q5 x a)
                                                                                                    (Tropic.Step.of_zero q5 q2 true q17) :); (Iff.mp (Tropic.Op.ltNot q5 a x) i q18 :)
                                                                                                  let q20 := Tropic.Step.two q5
                                                                                                  have q22 := Tropic.spot_intro q5 ({ base := 15, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5)
                                                                                                                                        fun h => q2) (Tropic.fork q5 2 (fun h => b) fun h => a)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h =>
                                                                                                    x) fun h => Tropic.Op.sub q5 y x) (Tropic.fork q5 6 (fun h => y) fun h => Tropic.Op.sub q5 y b)) }) 3 a 15 rfl rfl
                                                                                                  have q23 := Tropic.spot_intro q5 ({ base := 15, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5)
                                                                                                                                        fun h => q2) (Tropic.fork q5 2 (fun h => b) fun h => a)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h =>
                                                                                                    x) fun h => Tropic.Op.sub q5 y x) (Tropic.fork q5 6 (fun h => y) fun h => Tropic.Op.sub q5 y b)) }) 0 (Tropic.Step.one q5) 15 rfl rfl
                                                                                                  have q26 := Tropic.spot_intro q5 ({ base := 15, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5)
                                                                                                                                        fun h => q2) (Tropic.fork q5 2 (fun h => b) fun h => a)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h =>
                                                                                                    x) fun h => Tropic.Op.sub q5 y x) (Tropic.fork q5 6 (fun h => y) fun h => Tropic.Op.sub q5 y b)) }) 1 q2 15 rfl rfl
                                                                                                  have q27 := Tropic.checked q5 ({ base := 15, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5)
                                                                                                                                     fun h => q2) (Tropic.fork q5 2 (fun h => b) fun h => a)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => x)
                                                                                                    fun h => Tropic.Op.sub q5 y x) (Tropic.fork q5 6 (fun h => y) fun h => Tropic.Op.sub q5 y b)) }) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                    (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                    (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3))
                                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))) 15 rfl rfl
                                                                                                  have q33 := fun (q31 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 y x)) => Iff.mp (Tropic.Op.ltNot q5 x y) j (@Iff.mpr _ _
                                                                                                    (@Tropic.Op.leSub q5 y x) (@Tropic.Step.sign_cover q5 _ q31))
                                                                                                  have q34 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ q9 (Classical.byContradiction q33)
                                                                                                  have q35 := Tropic.spot_intro q5 ({ base := 15, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5)
                                                                                                                                        fun h => q2) (Tropic.fork q5 2 (fun h => b) fun h => a)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h =>
                                                                                                    x) fun h => Tropic.Op.sub q5 y x) (Tropic.fork q5 6 (fun h => y) fun h => Tropic.Op.sub q5 y b)) }) 7 (Tropic.Op.sub q5 y b) 15 rfl rfl
                                                                                                  have q36 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 y b)) (Tropic.Op.leSub q5 y b) k
                                                                                                  have q37 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 5)) q34 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))
                                                                                                    (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q35 q36)
                                                                                                  have q41 := fun (q39 : Tropic.Good q5 true true q2) => Iff.mp (Tropic.Op.ltNot q5 a x) i (@Iff.mpr _ _ (Tropic.Op.leSub q5 x a) q39)
                                                                                                  have q45 := Tropic.spot_intro q5 ({ base := 15, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5)
                                                                                                                                        fun h => q2) (Tropic.fork q5 2 (fun h => b) fun h => a)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h =>
                                                                                                    x) fun h => Tropic.Op.sub q5 y x) (Tropic.fork q5 6 (fun h => y) fun h => Tropic.Op.sub q5 y b)) }) 2 b 15 rfl rfl
                                                                                                  have q48 := Tropic.checked q5 ({ base := 15, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5)
                                                                                                                                     fun h => q2) (Tropic.fork q5 2 (fun h => b) fun h => a)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => x)
                                                                                                    fun h => Tropic.Op.sub q5 y x) (Tropic.fork q5 6 (fun h => y) fun h => Tropic.Op.sub q5 y b)) }) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                    (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                    (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2))
                                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))) 15 rfl rfl
                                                                                                  have q50 := fun (q1 : ¬Scale.Mod G q2) => have q29 := (fun (q16 : Tropic.Promo q5 false q2 a) => have q21 := (Tropic.Step.cmp_link _ q20 _ _
                                                                                                    (Tropic.Step.promo_cmp _ _ _ _ q16) q19 :); have q24 := (Tropic.Mag.weak _ _ _ _ _ _ q22 _ _ q23 ha q21 (Tropic.Mag.rootMark q5
                                                                                                    (Scale.v G)) :); have q25 := (Tropic.Mag.plus _ _ _ _ q24 _ (@Tropic.Mag.weak q5 _ _ q20 q2 _
                                                                                                    (@Tropic.spot_intro q5 _ 1 q2 15 rfl rfl) a _ q22 (Tropic.Step.promo_cmp _ _ _ _ q16) q19 (@Tropic.Mag.twoMark q5 _)) :);
                                                                                                    have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ q23 _ _ q26 q1 q7 _ q25 q27 :); (Tropic.Mag.finish _ _ q28 :) :);
                                                                                                    have q30 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q2 _ q15) (Tropic.Pack.spot (Nat.pow 15 3))
                                                                                                    (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q22 q29) :); have q43 := (fun (q8 : ¬Tropic.Promo q5 true q2 b) => have q38 := (Tropic.Lin.plus _ _ _ _
                                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (@Tropic.Lin.ofNotPromo q5 _ q2 _ b _
                                                                                                    (@Tropic.spot_intro q5 _ 2 b 15 rfl rfl) q8) _ q37 :); (Tropic.Lin.finish q5
                                                                                                    ({ base := 15, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q2) (Tropic.fork q5 2
                                                                                                         (fun h => b) fun h => a)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => x) fun h => Tropic.Op.sub q5 y x) (Tropic.fork q5 6 (fun h =>
                                                                                                    y) fun h => Tropic.Op.sub q5 y b)) }) true q2 true (Tropic.Pack.spot (Nat.pow 15 1)) (@Tropic.spot_intro q5 _ 1 q2 15 rfl rfl)
                                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                    (Nat.pow 15 1)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.plus
                                                                                                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap
                                                                                                    (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot
                                                                                                    (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.plus
                                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                    (Nat.pow 15 7)))))) (Tropic.Lin.plus _ _ _ _ _ q30 _ q38) 0 (@Tropic.checked q5 _ _ 15 rfl rfl) q41 :) :);
                                                                                                    have q44 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q43) :); have q46 := (Tropic.Mag.weak _ _ _ _ _ _ q45 _ _ q23 hb
                                                                                                    (Tropic.Step.cmp_link _ q20 _ _ q44 q19) (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q47 := (Tropic.Mag.plus _ _ _ _ q46 _
                                                                                                    (@Tropic.Mag.weak q5 _ _ q20 q2 _ q26 b _ q45 q44 q19 (@Tropic.Mag.twoMark q5 _)) :);
                                                                                                    have q49 := (Tropic.Mag.forceOut _ _ _ _ _ _ q23 _ _ q26 q1 q7 _ q47 q48 :); (Tropic.Mag.finish _ _ q49 :)
                                                                                                  exact Classical.byContradiction q50)),mul_add]
      exact le_of_eq (by ring))
    (fun x y i j k => by
      unfold Scale.res'
      rw [fix (i.trans j.le) k,fix i (j.le.trans k)]
      linarith [step x y i j k])
  unfold Scale.res' at h
  rwa [fix hab le_rfl,fix le_rfl hab,sub_nonneg] at h

namespace Span
variable {z : Plates true} [Rooted z] (b : Span z)
variable {s t p k} (h : z.Pairing s t p k)
include h

set_option maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
/-- Integrate thickness increments for relative lens length. -/
theorem low_slope :
    b.amount * z.G.res ((s.t * p.log) * (t.mu / t.b)) ≤ b.angle s t p := by
  have sl := h.low
  have tl := h.high
  have hp := h.has
  let a := min s.t (z.n : ℝˢ)⁻¹
  have ax : 0 < a ∧ a ≤ s.t ∧ z.G.res (s.t-a) = z.G.res s.t := by
    refine ⟨?_, ?_, Scale.res_eq ?_⟩ <;> unfold a <;> (first
                                                       | (set_option backward.isDefEq.respectTransparency false in
                                                          let q2 : (Hy ℝ) := hnatCast z.n
                                                          let q3 := q2⁻¹
                                                          let q4 := min (Slot.t s) q3
                                                          have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                          let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                          let q9 := Tropic.Op.sub q7 (Slot.t s) q4
                                                          let q10 : (Tropic.Basis q7) := { base := 7, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q9) fun h => q4) (Tropic.fork q7 2 (fun h => Slot.t s) (Tropic.fork q7 3 (fun h =>
                                                            Tropic.Op.sub q7 q3 q4) fun h => q3)) }
                                                          have q14 := Tropic.Op.ltNot q7 (Tropic.Step.zero q7) (Slot.t s)
                                                          have q16 := fun (q13 : Tropic.Good q7 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q7 true true (Slot.t s)) q14 (Slot.t_pos s) (Tropic.Step.of_zero q7
                                                            (Slot.t s) true q13)
                                                          have q19 := Tropic.spot_intro q7 q10 3 (Tropic.Op.sub q7 q3 q4) 7 rfl rfl
                                                          have q25 := fun (q23 : Tropic.Good q7 true true q3) => @Iff.mp (q2 > 0) (¬Tropic.Good q7 true true q2) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q2) (@And.left _ _
                                                            (@Settings.on_n _)) (@Iff.mp _ _ (@Tropic.Step.inv_good q7 q2 q3 rfl _ _) q23)
                                                          have q32 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q10 0 q9 7 rfl rfl) _ _ (Tropic.spot_intro q7 q10 1 q4 7 rfl rfl) _ _ (Tropic.spot_intro q7 q10 2 (Slot.t s) 7 rfl rfl)
                                                            (Tropic.Op.subRow q7 (Slot.t s) q4)
                                                          have q35 := fun (q1 : ¬0 < q4) => have q8 := (fun (q5 : ¬Tropic.Good q7 true true q4) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q7 _ q4) q5) :); have q11 := (Tropic.Lin.ofGood _ _ _
                                                            (Slot.t s) _ _ _ (Tropic.spot_intro q7 q10 1 q4 7 rfl rfl) (Classical.byContradiction q8) :); have q18 := (Tropic.Lin.ofGood _ _ _ q3 _ _ _
                                                            (Tropic.spot_intro q7 q10 1 q4 7 rfl rfl) (Classical.byContradiction q8) :); have q27 := (fun (q17 : ¬Tropic.Good q7 false false q9) => have q20 := (Tropic.Step.of_zero _ _ true
                                                            (Tropic.Op.minComp q7 (Slot.t s) q3 q17) :); have q21 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) q18 (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 7 3))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q19 q20) :); have q22 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q10 _ q3 _ (@Tropic.Lin.radd q7 q10 _ _
                                                            (@Tropic.spot_intro q7 q10 3 _ 7 rfl rfl) q4 _ (Tropic.spot_intro q7 q10 1 q4 7 rfl rfl) q3 _ (Tropic.spot_intro q7 q10 4 q3 7 rfl rfl) (@Tropic.Op.subRow q7 q3 q4))) _ q21 :);
                                                            (Tropic.Lin.finish q7 q10 true q3 true (Tropic.Pack.spot (Nat.pow 7 4)) (Tropic.spot_intro q7 q10 4 q3 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                            (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q22 0 (@Tropic.checked q7 q10 _ 7 rfl rfl) q25 :) :); have q29 := (fun (q12 : Tropic.Cmp q7
                                                            (Tropic.Step.two q7) (Slot.t s) q9) => Tropic.Step.cmp_link _ _ _ _ q12 q16 (Classical.byContradiction q27) :); have q30 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                            (Tropic.spot_intro q7 q10 0 q9 7 rfl rfl) q29 :); have q31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) q11 (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 7 0))) q30 :); have q33 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true (Slot.t s) _ q32) _ q31 :);
                                                            (Tropic.Lin.finish q7 q10 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 7 2)) (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))) q33 0 (@Tropic.checked q7 q10 _ 7 rfl rfl) (@Iff.mp _ _ q14 (Slot.t_pos s)) :)
                                                          exact Classical.byContradiction q35)
                                                       | (set_option backward.isDefEq.respectTransparency false in
                                                          let q2 := min (Slot.t s) (hnatCast z.n)⁻¹
                                                          have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                          let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                          let q5 := Tropic.Op.sub q4 q2 (Slot.t s)
                                                          have q6 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (Slot.t s) q2) fun h => q2) (Tropic.fork q4 2 (fun h => Slot.t s)
                                                            fun h => q5) }) 0 (Tropic.Op.sub q4 (Slot.t s) q2) 9 rfl rfl
                                                          have q7 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (Slot.t s) q2) fun h => q2) (Tropic.fork q4 2 (fun h => Slot.t s)
                                                            fun h => q5) }) 1 q2 9 rfl rfl
                                                          have q8 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (Slot.t s) q2) fun h => q2) (Tropic.fork q4 2 (fun h => Slot.t s)
                                                            fun h => q5) }) 2 (Slot.t s) 9 rfl rfl
                                                          have q9 := Tropic.Lin.radd _ _ _ _ q6 _ _ q7 _ _ q8 (Tropic.Op.subRow q4 (Slot.t s) q2)
                                                          have q10 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 _ q5 _ (@Tropic.spot_intro q4 _ 3 q5 9 rfl rfl) _ _ q8 q2 _ q7 (@Tropic.Op.subRow q4 q2 _))
                                                          have q11 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q9) _ q10
                                                          have q12 := Tropic.Lin.ofGood _ _ true q5 false _ _ q6 (@Tropic.Op.minX q4 _ _)
                                                          have q13 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q11) (Tropic.Pack.spot (Nat.pow 9 0)) q12
                                                          have q17 := fun (q1 : ¬q2 ≤ Slot.t s) => have q15 := (fun (q14 : Tropic.Good q4 true true q5) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q2 _) q14) :);
                                                            (Tropic.Lin.finish q4 ({ base := 9, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (Slot.t s) q2) fun h => q2) (Tropic.fork q4 2 (fun h => Slot.t s) fun h =>
                                                               q5) }) true q5 true (Tropic.Pack.spot (Nat.pow 9 3)) (@Tropic.spot_intro _ _ 3 _ 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))))) (Tropic.Pack.spot
                                                               (Nat.pow 9 0))) q13 0 (@Tropic.checked q4 _ _ 9 rfl rfl) q15 :)
                                                          exact Classical.byContradiction q17)
                                                       | (set_option backward.isDefEq.respectTransparency false in
                                                          let q2 := z.toParams
                                                          let q3 := q2.toSettings
                                                          let q4 := q3.G
                                                          let q5 := Scale.v q4
                                                          let q6 : (NSA.Obj.El (fixed ℝ)) := (hnatCast q3.n)⁻¹
                                                          let q7 := min (Slot.t s) q6
                                                          let q8 := Slot.t s - q7
                                                          let q9 := Scale.R.val (Scale.res q4 (Slot.t s))
                                                          have q11 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                          let q12 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q11 }
                                                          let q13 := Tropic.Step.one q12
                                                          let q15 := Slot.t s - q9
                                                          let q17 := Tropic.Step.two q12
                                                          let q18 := q8 - q9
                                                          let q19 := Params.slotCap q2
                                                          let q20 := Params.floorWide q2
                                                          let q21 : (Tropic.Basis q12) := { base := 29, env := Tropic.fork q12 11 (Tropic.fork q12 5 (Tropic.fork q12 2 (Tropic.fork q12 0 (fun h => q13) (Tropic.fork q12 1 (fun h => Slot.t s)
                                                                                              fun h => Tropic.Step.cost q12 q19)) (Tropic.fork q12 3 (fun h => q19) (Tropic.fork q12 4 (fun h => q20) fun h => Tropic.Step.cost q12 q20)))
                                                                                              (Tropic.fork q12 8 (Tropic.fork q12 6 (fun h => Scale.v (Params.d q2)) (Tropic.fork q12 7 (fun h => Tropic.Step.cost q12 (Scale.v (Params.d q2)))
                                                                                              fun h => q3.bar)) (Tropic.fork q12 9 (fun h => Scale.v q3.h) (Tropic.fork q12 10 (fun h => Tropic.Step.cost q12 (Scale.v q3.h)) fun h => q5))))
                                                                                              (Tropic.fork q12 17 (Tropic.fork q12 14 (Tropic.fork q12 12 (fun h => Tropic.Step.cost q12 q5) (Tropic.fork q12 13 (fun h => q15) fun h => q18))
                                                            (Tropic.fork q12 15 (fun h => Tropic.Op.sub q12 (Slot.t s) q7) (Tropic.fork q12 16 (fun h => q7) fun h => Tropic.Op.sub q12 q6 q7))) (Tropic.fork q12 20 (Tropic.fork q12 18
                                                            (fun h => q6) (Tropic.fork q12 19 (fun h => q9) fun h => hnatCast q3.T ^ 4)) (Tropic.fork q12 21 (fun h => hnatCast q3.n) (Tropic.fork q12 22 (fun h => hnatCast q3.T) fun h =>
                                                            Tropic.Op.sub q12 (Slot.t s) q19)))) }
                                                          have q22 := Tropic.spot_intro q12 q21 15 (Tropic.Op.sub q12 (Slot.t s) q7) 29 rfl rfl
                                                          have q23 := Tropic.spot_intro q12 q21 1 (Slot.t s) 29 rfl rfl
                                                          have q24 := Tropic.Lin.radd _ _ _ _ q22 _ _ (Tropic.spot_intro q12 q21 16 q7 29 rfl rfl) _ _ q23 (Tropic.Op.subRow q12 (Slot.t s) q7)
                                                          have q25 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q12 q21 _ _ (@Tropic.spot_intro q12 q21 17 _ 29 rfl rfl) q7 _ (Tropic.spot_intro q12 q21 16 q7 29 rfl rfl) q6 _
                                                            (@Tropic.spot_intro q12 q21 18 q6 29 rfl rfl) (@Tropic.Op.subRow q12 q6 q7))
                                                          have q26 := Tropic.Lin.ofZero _ _ true (Slot.t s) _ (Tropic.Lin.rzPlus _ _ _ q24 _ q25)
                                                          let q29 := Scale.v q3.sharp
                                                          have q30 := @Iff.mp _ (¬Tropic.Cmp q12 q29 (hnatCast q3.T) q13) (@Iff.refl _) (@And.left _ _ (@Settings.bounds q3))
                                                          have q32 := fun (q28 : (Tropic.Good q12 false false (hnatCast q3.T ^ 4) :)) => have q31 := (@Iff.mp (Tropic.Good q12 false false (hnatCast q3.T ^ 4) :) (Tropic.Good q12 false false
                                                            (hnatCast q3.T)) (@Tropic.Step.pow_zero_link q12 _ _ 3 rfl) q28 :); (Tropic.Step.cmp_z _ _ _ _ q30 q31 :)
                                                          have q33 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q12 q21 0 q13 29 rfl rfl)
                                                          have q34 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q29 _ q33) 5
                                                          have q35 := @Iff.mp _ (¬Tropic.Cmp q12 q29 (hnatCast q3.n) (hnatCast q3.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q3))
                                                          have q36 := Tropic.Mag.ofInv _ _ _ _ (@Tropic.spot_intro q12 q21 21 _ 29 rfl rfl) _ _ (Tropic.spot_intro q12 q21 18 q6 29 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q35)
                                                          have q37 := Tropic.Mag.ofUnit _ _ q29 _ (Tropic.Mag.negUnit _ _ _ q36)
                                                          have q40 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                          have q41 := @Iff.mp _ (¬Tropic.Cmp q12 (Scale.v (Params.d q2)) q3.bar q13) (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))
                                                          have q42 := Tropic.Step.cmp_link q12 (Scale.v q3.r) q3.bar q13 (And.left q40) (Tropic.Step.cmp_z _ _ _ _ q41)
                                                          have q43 := Tropic.Mag.ofUnit _ _ q29 _ (Tropic.Mag.negUnit _ _ _ q33)
                                                          have q45 := Tropic.Mag.ofUnit _ _ q17 _ (Tropic.Mag.negUnit _ _ _ q33)
                                                          have q46 := @Iff.mp _ (¬Tropic.Cmp q12 (Scale.v q3.h) q5 q13) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q40))
                                                          have q47 := Tropic.Step.cmp_link _ q17 _ _ (Tropic.Step.cost_lb q12 q5) (Tropic.Step.cmp_z _ _ _ _ q46)
                                                          have q53 := @Iff.mp _ (¬Tropic.Cmp q12 q17 q5 q13) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q3))
                                                          have q54 := Tropic.checked q12 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus
                                                            (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.swap
                                                            (Tropic.Pack.spot (Nat.pow 29 11))))))) 29 rfl rfl
                                                          have q56 := fun (q44 : Tropic.Cmp q12 q17 (Tropic.Step.cost q12 q5) q13) => have q48 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q12 q21 12 _ 29 rfl rfl) _ _
                                                            (Tropic.spot_intro q12 q21 0 q13 29 rfl rfl) q44 q47 (Tropic.Mag.rootMark q12 q17) :); have q49 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q12 q21 12 _ 29 rfl rfl) _
                                                            (Tropic.Mag.plus _ _ _ _ q45 _ q48) (@Tropic.checked q12 q21 _ 29 rfl rfl) :); have q50 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q12 q21 12 _ 29 rfl rfl) q49 :);
                                                            have q51 := (Tropic.Mag.plus _ _ _ _ q50 _ (@Tropic.Mag.weak q12 q21 q17 q17 q5 _ (Tropic.spot_intro q12 q21 11 q5 29 rfl rfl) _ _ (@Tropic.spot_intro q12 q21 12 _ 29 rfl rfl)
                                                            (Tropic.Step.cost_lb q12 q5) (Tropic.Step.cmp_z _ _ _ _ q46) (Tropic.Mag.rootMark q12 q17)) :); have q52 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q17 _ q33) _ q51 :);
                                                            have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q21 0 q13 29 rfl rfl) _ _ (Tropic.spot_intro q12 q21 11 q5 29 rfl rfl) q53 q42 _ q52 q54 :);
                                                            (Tropic.Mag.finish _ _ q55 :)
                                                          have q57 := Tropic.Mag.weak _ _ _ q17 _ _ (@Tropic.spot_intro q12 q21 12 _ 29 rfl rfl) _ _ (Tropic.spot_intro q12 q21 11 q5 29 rfl rfl) (Tropic.Step.cost_ub _ _ q56) q47
                                                            (Tropic.Mag.twoMark q12 q29)
                                                          have q58 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q21 11 q5 29 rfl rfl) _ _ (Tropic.spot_intro q12 q21 0 q13 29 rfl rfl) (@And.right _ _ (@Settings.on_sharp q3))
                                                            (Tropic.Step.cmp_z _ _ _ _ q46) (Tropic.Mag.rootMark q12 q29)
                                                          have q59 := Tropic.Mag.plus _ _ _ _ q43 _ (Tropic.Mag.plus _ _ _ _ q57 _ q58)
                                                          have q60 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q12 q21 12 _ 29 rfl rfl) _ q59 (@Tropic.checked q12 q21 _ 29 rfl rfl)
                                                          have q63 := Tropic.Mag.ofUnit _ _ q29 _ (@Tropic.Mag.negUnit q12 q21 _ (@Tropic.Mag.ofPow q12 q21 _ _ (@Tropic.spot_intro q12 q21 22 _ 29 rfl rfl) _ _
                                                            (@Tropic.spot_intro q12 q21 20 _ 29 rfl rfl) 4 rfl (@Tropic.Step.cmp_z q12 q29 _ q13 q30)))
                                                          have q64 := Tropic.Mag.plus _ _ _ _ q63 _ (@Tropic.Mag.times q12 q21 q29 _ (@Tropic.Mag.strong q12 q21 q29 q29 q13 _ (Tropic.spot_intro q12 q21 0 q13 29 rfl rfl) _ _
                                                            (@Tropic.spot_intro q12 q21 22 _ 29 rfl rfl) q30 q42) 4)
                                                          have q66 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q12 q21 q18 _ (Tropic.spot_intro q12 q21 14 q18 29 rfl rfl) q9 _ (@Tropic.spot_intro q12 q21 19 q9 29 rfl rfl) _ _ q22
                                                            (@Tropic.Op.subRow q12 _ q9)) _ (@Tropic.Lin.rzNeg q12 q21 _ (@Tropic.Lin.radd q12 q21 q15 _ (@Tropic.spot_intro q12 q21 13 q15 29 rfl rfl) q9 _
                                                            (@Tropic.spot_intro q12 q21 19 q9 29 rfl rfl) _ _ q23 (@Tropic.Op.subRow q12 _ q9)))
                                                          have q89 := Tropic.Op.ltNot q12 (Tropic.Step.zero q12) (Slot.t s)
                                                          have q91 := fun (q88 : Tropic.Good q12 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q12 true true (Slot.t s)) q89 (Slot.t_pos s) (Tropic.Step.of_zero q12
                                                            (Slot.t s) true q88)
                                                          have q99 := Tropic.Lin.ofGood _ _ true (Slot.t s) false _ _ (@Tropic.spot_intro q12 q21 17 _ 29 rfl rfl) (Tropic.Op.minY q12 (Slot.t s) q6)
                                                          have q108 := Tropic.Mag.rootMark q12 (Tropic.Mag.join q12 (Tropic.Mag.join q12 (Tropic.Mag.join q12 (Tropic.Mag.join q12 (Tropic.Mag.join q12 q5 q19) q20) (Scale.v (Params.d q2)))
                                                            (Scale.v q3.r)) (Scale.v q3.h))
                                                          have q109 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q108)
                                                          have q110 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q109)
                                                          have q111 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q12 q21 2 _ 29 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q110)
                                                          have q112 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q21 _ _ q33) _ q111
                                                          let q113 := Scale.v q3.u
                                                          have q114 := @Iff.mp _ (¬Tropic.Cmp q12 q113 q19 q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                          have q115 := Tropic.spot_intro q12 q21 2 (Tropic.Step.cost q12 q19) 29 rfl rfl
                                                          have q116 := Tropic.Mag.twoMark q12 (Tropic.Mag.join q12 (Tropic.Mag.join q12 (Tropic.Mag.join q12 (Tropic.Mag.join q12 (Tropic.Mag.join q12 q5 q19) q20) (Scale.v (Params.d q2)))
                                                            (Scale.v q3.r)) (Scale.v q3.h))
                                                          have q117 := Tropic.Mag.weak _ _ _ q17 _ _ (Tropic.spot_intro q12 q21 3 q19 29 rfl rfl) _ _ q115 (Tropic.Step.cost_lb q12 q19) (Tropic.Step.cmp_z _ _ _ _ q114) q116
                                                          have q120 := Tropic.spot_intro q12 q21 23 (Tropic.Op.sub q12 (Slot.t s) q19) 29 rfl rfl
                                                          have q121 := @Iff.mp _ (Tropic.Good q12 true true (Tropic.Op.sub q12 (Slot.t s) q19)) (Tropic.Op.leSub q12 (Slot.t s) q19) (@And.right _ _ (@And.right _ _ sl))
                                                          have q122 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ q120 q121
                                                          have q126 := fun (q118 : ¬Tropic.Cmp q12 q17 (Slot.t s) q19) => have q119 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q21 3 q19 29 rfl rfl) q118 :);
                                                            have q123 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) q119 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 23))) q122 :);
                                                            have q124 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q21 _ _ _ (@Tropic.Lin.radd q12 q21 _ _ (@Tropic.spot_intro q12 q21 23 _ 29 rfl rfl) q19 _
                                                            (Tropic.spot_intro q12 q21 3 q19 29 rfl rfl) _ _ q23 (@Tropic.Op.subRow q12 _ q19))) _ q123 :);
                                                            (Tropic.Lin.finish q12 q21 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 29 1)) q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 23))
                                                               (Tropic.Pack.spot (Nat.pow 29 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 29 23))))) q124 0 (@Tropic.checked q12 q21 _ 29 rfl rfl) (@Iff.mp _ _ q89 (Slot.t_pos s)) :)
                                                          have q127 := Tropic.Mag.weak _ _ _ _ _ _ q23 _ _ (Tropic.spot_intro q12 q21 3 q19 29 rfl rfl) (Classical.byContradiction q126) q91 q116
                                                          have q128 := Tropic.Mag.plus _ _ _ _ q112 _ (Tropic.Mag.plus _ _ _ _ q117 _ q127)
                                                          have q130 := @Iff.mp _ (¬Tropic.Cmp q12 q19 q20 q13) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                          have q131 := @Iff.mp _ (¬Tropic.Cmp q12 q113 q20 q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                          have q132 := Tropic.Mag.weak _ _ _ q17 _ _ (Tropic.spot_intro q12 q21 4 q20 29 rfl rfl) _ _ (@Tropic.spot_intro q12 q21 5 _ 29 rfl rfl) (Tropic.Step.cost_lb q12 q20)
                                                            (Tropic.Step.cmp_z _ _ _ _ q131) q116
                                                          have q133 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q12 q21 _ q20 _ (@Tropic.spot_intro q12 q21 5 _ 29 rfl rfl) (@Tropic.Mag.rightMark q12 _ _ q20
                                                            (Tropic.Mag.leftMark _ _ _ _ q109))) _ q132
                                                          have q134 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q21 _ _ q33) _ q133
                                                          have q135 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q21 0 q13 29 rfl rfl) _ _ (Tropic.spot_intro q12 q21 4 q20 29 rfl rfl) q130 q42 _ q134
                                                            (@Tropic.checked q12 q21 _ 29 rfl rfl)
                                                          have q136 := @Iff.mp _ (¬Tropic.Cmp q12 q20 (Scale.v (Params.d q2)) q13) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                          have q137 := @Iff.mp _ (¬Tropic.Cmp q12 q113 (Scale.v (Params.d q2)) q13) (@Iff.refl _) (@And.left _ _ (@Params.gaps_d q2))
                                                          have q138 := Tropic.Mag.weak _ _ _ q17 _ _ (@Tropic.spot_intro q12 q21 6 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q12 q21 7 _ 29 rfl rfl) (@Tropic.Step.cost_lb q12 _)
                                                            (Tropic.Step.cmp_z _ _ _ _ q137) q116
                                                          have q139 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q12 q21 _ _ _ (@Tropic.spot_intro q12 q21 7 _ 29 rfl rfl) (@Tropic.Mag.rightMark q12 _ _ _ q109)) _ q138
                                                          have q140 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q21 _ _ q33) _ q139
                                                          have q141 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q21 0 q13 29 rfl rfl) _ _ (@Tropic.spot_intro q12 q21 6 _ 29 rfl rfl) q136 q42 _ q140
                                                            (@Tropic.checked q12 q21 _ 29 rfl rfl)
                                                          have q144 := @Iff.mp _ (¬Tropic.Cmp q12 (Scale.v q3.r) (Scale.v q3.h) q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q40))
                                                          have q145 := Tropic.Mag.weak _ _ _ q17 _ _ (@Tropic.spot_intro q12 q21 9 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q12 q21 10 _ 29 rfl rfl) (@Tropic.Step.cost_lb q12 _)
                                                            (Tropic.Step.cmp_z _ _ _ _ q144) q116
                                                          have q146 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q12 q21 _ _ _ (@Tropic.spot_intro q12 q21 10 _ 29 rfl rfl) (@Tropic.Mag.rightMark q12 _ _ _ q108)) _ q145
                                                          have q147 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q21 _ _ q33) _ q146
                                                          have q148 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q21 0 q13 29 rfl rfl) _ _ (@Tropic.spot_intro q12 q21 9 _ 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                                            (@And.right _ _ q40))) q42 _ q147 (@Tropic.checked q12 q21 _ 29 rfl rfl)
                                                          have q149 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q21 _ _ q33) _ (@Tropic.Mag.plus q12 q21 _ _ (@Tropic.Mag.marked q12 q21 _ q5 _
                                                            (@Tropic.spot_intro q12 q21 12 _ 29 rfl rfl) (@Tropic.Mag.leftMark q12 _ q5 q19 q110)) _ (@Tropic.Mag.weak q12 q21 _ q17 q5 _ (Tropic.spot_intro q12 q21 11 q5 29 rfl rfl) _ _
                                                            (@Tropic.spot_intro q12 q21 12 _ 29 rfl rfl) (Tropic.Step.cost_lb q12 q5) (Tropic.Step.cmp_z _ _ _ _ q46) q116))
                                                          have q150 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q21 0 q13 29 rfl rfl) _ _ (Tropic.spot_intro q12 q21 11 q5 29 rfl rfl) q46 q42 _ q149 q54
                                                          have q152 := fun (q1 : ¬AlmostEq q5 q8 q9) => have q39 := (fun (q38 : ¬Tropic.Cmp q12 q5 q13 q18) => q1 (@Iff.mpr _ _ (@Iff.refl _) q38) :); have q61 := (Tropic.Mag.weak _ _ _ _ _ _
                                                            (Tropic.spot_intro q12 q21 0 q13 29 rfl rfl) _ _ (Tropic.spot_intro q12 q21 14 q18 29 rfl rfl) (Classical.byContradiction q39) q42 q60 :);
                                                            have q62 := (Tropic.Mag.plus _ _ _ _ q34 _ (Tropic.Mag.plus _ _ _ _ q37 _ q61) :); have q70 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q39) q42 :);
                                                            have q75 := (fun (q69 : Tropic.Cmp q12 q17 q18 q6) => have q71 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q21 14 q18 29 rfl rfl) _ _
                                                            (Tropic.spot_intro q12 q21 18 q6 29 rfl rfl) q69 q70 (Tropic.Mag.twoMark q12 q29) :); have q72 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q12 q21 q29 _
                                                            (@Tropic.Mag.strong q12 q21 q29 q29 q13 _ (Tropic.spot_intro q12 q21 0 q13 29 rfl rfl) _ _ (@Tropic.spot_intro q12 q21 22 _ 29 rfl rfl) q30 q42) 4) _ q71 :);
                                                            have q73 := (Tropic.Mag.plus _ _ _ _ q62 _ (Tropic.Mag.plus _ _ _ _ q63 _ q72) :); have q74 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q12 q21 20 _ 29 rfl rfl) _ _
                                                            (@Tropic.spot_intro q12 q21 21 _ 29 rfl rfl) q35 q32 _ q73 (@Tropic.checked q12 q21 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q74 :) :);
                                                            have q76 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q12 q21 18 q6 29 rfl rfl) q75 :); have q77 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q21 _ q18 _
                                                            (@Tropic.Lin.rzPlus q12 q21 _ (Tropic.Lin.rzPlus _ _ _ q24 _ q25) _ q66)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 18))) q76 :); have q102 := (fun
                                                            (q16 : ¬Tropic.Cmp q12 q17 q18 q15) => have q78 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q12 q21 13 q15 29 rfl rfl) q16 :); have q82 := (fun
                                                            (q68 : ¬Tropic.Good q12 false false (Tropic.Op.sub q12 (Slot.t s) q7)) => have q79 := (Tropic.Lin.ofGood _ _ false q18 false _ _ (@Tropic.spot_intro q12 q21 17 _ 29 rfl rfl)
                                                            (Tropic.Op.minComp q12 (Slot.t s) q6 q68) :); have q80 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 17)) q79 (Tropic.Pack.spot (Nat.pow 29 13)) q78 :);
                                                            (Tropic.Lin.finish q12 q21 false q18 false (Tropic.Pack.spot (Nat.pow 29 14)) (Tropic.spot_intro q12 q21 14 q18 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 15)) (Tropic.Pack.spot (Nat.pow 29 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1))))
                                                            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 17)) (Tropic.Pack.spot (Nat.pow 29 16))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 29 18)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 14)) (Tropic.Pack.spot (Nat.pow 29 19))) (Tropic.Pack.swap
                                                            (Tropic.Pack.spot (Nat.pow 29 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 13)) (Tropic.Pack.spot (Nat.pow 29 19))) (Tropic.Pack.swap
                                                            (Tropic.Pack.spot (Nat.pow 29 1))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 18)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 17)) (Tropic.Pack.spot
                                                            (Nat.pow 29 13)))) (Tropic.Lin.plus _ _ _ _ _ q77 _ q80) 0 (@Tropic.checked q12 q21 _ 29 rfl rfl) q70 :) :); have q83 := (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q22
                                                            (Classical.byContradiction q82) :); have q84 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 15)) q83 (Tropic.Pack.spot (Nat.pow 29 13)) q78 :); have q86 := (fun
                                                            (q65 : ¬Tropic.Cmp q12 q17 q18 (Slot.t s)) => have q67 := (Tropic.Lin.plus q12 q21 false q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                            (Nat.pow 29 14)) (Tropic.Pack.spot (Nat.pow 29 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                            (Nat.pow 29 13)) (Tropic.Pack.spot (Nat.pow 29 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))))) (Tropic.Lin.ofZero _ _ false q18 _ q66) (Tropic.Pack.swap
                                                            (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q23 q65) :); (Tropic.Lin.finish q12 q21 false q18 false (Tropic.Pack.spot (Nat.pow 29 14))
                                                            (Tropic.spot_intro q12 q21 14 q18 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 14))
                                                            (Tropic.Pack.spot (Nat.pow 29 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 13))
                                                            (Tropic.Pack.spot (Nat.pow 29 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus
                                                            (Tropic.Pack.spot (Nat.pow 29 15)) (Tropic.Pack.spot (Nat.pow 29 13)))) (Tropic.Lin.plus _ _ _ _ _ q67 _ q84) 0 (@Tropic.checked q12 q21 _ 29 rfl rfl) q70 :) :);
                                                            have q87 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q21 14 q18 29 rfl rfl) _ _ q23 (Classical.byContradiction q86) q70 (Tropic.Mag.twoMark q12 q29) :); have q95 := (fun
                                                            (q27 : Tropic.Cmp q12 q17 (Slot.t s) q6) => have q92 := (Tropic.Mag.weak _ _ _ _ _ _ q23 _ _ (Tropic.spot_intro q12 q21 18 q6 29 rfl rfl) q27 q91 (Tropic.Mag.twoMark q12 q29) :);
                                                            have q93 := (Tropic.Mag.plus _ _ _ _ q64 _ (Tropic.Mag.plus _ _ _ _ q87 _ q92) :); have q94 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q12 q21 20 _ 29 rfl rfl) _ _
                                                            (@Tropic.spot_intro q12 q21 21 _ 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.bounds q3))) q32 _ (Tropic.Mag.plus _ _ _ _ q62 _ q93)
                                                            (@Tropic.checked q12 q21 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q94 :) :); have q96 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                            (Tropic.spot_intro q12 q21 18 q6 29 rfl rfl) q95 :); have q97 := (Tropic.Lin.plus _ _ _ _ _ q26 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 18))) q96 :);
                                                            have q98 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q82) :); have q100 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 15)))
                                                            (Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ q22 q98) (Tropic.Pack.spot (Nat.pow 29 17)) q99 :); (Tropic.Lin.finish q12 q21 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 29 1))
                                                            (@Tropic.spot_intro q12 _ 1 _ 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 15))
                                                            (Tropic.Pack.spot (Nat.pow 29 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 17))
                                                            (Tropic.Pack.spot (Nat.pow 29 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 18)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 18)))) (Tropic.Pack.plus
                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 15))) (Tropic.Pack.spot (Nat.pow 29 17)))) (Tropic.Lin.plus _ _ _ _ _ q97 _ q100) 0 (@Tropic.checked q12 q21 _ 29 rfl rfl)
                                                            (@Iff.mp _ _ q89 (Slot.t_pos s)) :) :); have q103 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q102) q70 :); have q105 := (fun (q14 : ¬Tropic.Cmp q12 q5 q13 q15) =>
                                                            have q104 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q12 _ 13 q15 29 rfl rfl) _ _ (@Tropic.spot_intro q12 _ 0 q13 29 rfl rfl) q14 q103 _ (@Tropic.Mag.plus q12 q21 q5 _
                                                            (@Tropic.Mag.weak q12 q21 q5 q5 q13 _ (Tropic.spot_intro q12 q21 0 q13 29 rfl rfl) q18 _ (Tropic.spot_intro q12 q21 14 q18 29 rfl rfl) (Classical.byContradiction q39) q42
                                                            (@Tropic.Mag.rootMark q12 q5)) _ (@Tropic.Mag.weak q12 q21 q5 q17 q18 _ (Tropic.spot_intro q12 q21 14 q18 29 rfl rfl) q15 _ (Tropic.spot_intro q12 q21 13 q15 29 rfl rfl)
                                                            (Classical.byContradiction q102) q70 (@Tropic.Mag.twoMark q12 q5))) (@Tropic.checked q12 q21 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q104 :) :); have q107 := (fun
                                                            (q10 : Tropic.Cmp q12 q5 (Slot.t s) q13) => @Iff.mp _ (¬Tropic.Cmp q12 q5 q13 q15) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx q4 _) q10)
                                                            (Classical.byContradiction q105) :); have q129 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 29 rfl rfl) _ _
                                                            (@Tropic.spot_intro _ _ 1 _ 29 rfl rfl) q107 q42 _ q128 (@Tropic.checked q12 q21 _ 29 rfl rfl) :); have q142 := (Tropic.Mag.joinOut _ _ _ _
                                                            (Tropic.Mag.joinOut _ _ _ _ q129 q135) q141 :); have q143 := (Tropic.Mag.joinOut _ _ _ _ q142 (@Tropic.Mag.forceOut q12 q21 _ _ q13 _
                                                            (Tropic.spot_intro q12 q21 0 q13 29 rfl rfl) _ _ (@Tropic.spot_intro q12 q21 8 _ 29 rfl rfl) q41 q42 _ (@Tropic.Mag.weak q12 q21 _ _ _ _
                                                            (@Tropic.spot_intro q12 q21 8 _ 29 rfl rfl) q13 _ (Tropic.spot_intro q12 q21 0 q13 29 rfl rfl) (And.left q40) (Tropic.Step.cmp_z _ _ _ _ q41) (@Tropic.Mag.rightMark q12 _ _ _
                                                            (Tropic.Mag.leftMark _ _ _ _ q108))) (@Tropic.checked q12 q21 _ 29 rfl rfl)) :); have q151 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q143 q148) q150 :);
                                                            (Tropic.Mag.finish _ _ q151 :)
                                                          exact Classical.byContradiction q152))
  let g (x : ℝˢ) := Slot.mk s.I (max a x) (lt_max_of_lt_left ax.1) s.b_le
  have gi x : (g x).I = s.I := by simp [g]
  have gt {x} (i : a ≤ x) : (g x).t = x := by simp [g,i]
  have ge : g s.t = s := Slot.ext (gi _) (gt ax.2.1)
  have gl : Monotone g := by
    intro x y le
    rw [Slot.le_def, HB.subset,gi,gi]
    unfold g; rw [Slot.t_mk,Slot.t_mk]
    exact ⟨⟨le_rfl,le_rfl⟩, max_le_max le_rfl le⟩
  have pair {x} (i : x ≤ s.t) : z.Pairing (g x) t p k :=
    ⟨sl.mono ((gl i).trans ge.le), tl,hp,h.pos,
     by unfold Slot.a; rw [gi]; exact h.left,
     by unfold Slot.b; rw [gi]; exact h.right⟩
  let d := p.log * (t.mu / t.b)
  let c := t.ell * p.log / t.b
  have md : z.G.Mod d := by unfold d; (set_option backward.isDefEq.respectTransparency false in
                                       let q2 := z.toParams
                                       let q3 := q2.toSettings
                                       let q4 := q3.G
                                       let q5 := Slot.mu t / Slot.b t
                                       let q6 := HPrime.log p * q5
                                       have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                       let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                       let q9 := HB.b (Slot.I t)
                                       let q10 := HB.a (Slot.I t)
                                       have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                       let q12 := Tropic.Op.sub q8 q9 (2 * Slot.a t)
                                       let q13 := Tropic.Step.one q8
                                       let q14 := HB.ell (Slot.I t)
                                       let q15 := (Slot.a t)⁻¹
                                       let q16 := Params.slotCap q2
                                       let q17 := Params.floorWide q2
                                       let q18 := Scale.v (Params.d q2)
                                       let q19 := Scale.v q4
                                       let q20 : (Tropic.Basis q8) := { base := 35, env := Tropic.fork q8 13 (Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => Tropic.Op.sub q8 q9 q10) (Tropic.fork q8 1 (fun h => q10) fun h =>
                                                                          q9)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => 2 * Slot.a t) fun h => q12) (Tropic.fork q8 5 (fun h => q13) fun h => q6))) (Tropic.fork q8 9 (Tropic.fork q8 7
                                                                          (fun h => Slot.t t) (Tropic.fork q8 8 (fun h => q14) fun h => Slot.t t * Slot.ell t)) (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => Tropic.Op.inv q8 q9) fun h =>
                                                                          q5) (Tropic.fork q8 12 (fun h => HPrime.log p) fun h => q15)))) (Tropic.fork q8 20 (Tropic.fork q8 16 (Tropic.fork q8 14 (fun h => Tropic.Step.cost q8 q16)
                                         (Tropic.fork q8 15 (fun h => q16) fun h => q17)) (Tropic.fork q8 18 (Tropic.fork q8 17 (fun h => Tropic.Step.cost q8 q17) fun h => q18) (Tropic.fork q8 19 (fun h => Tropic.Step.cost q8 q18) fun h =>
                                         q3.bar))) (Tropic.fork q8 23 (Tropic.fork q8 21 (fun h => Scale.v q3.h) (Tropic.fork q8 22 (fun h => Tropic.Step.cost q8 (Scale.v q3.h)) fun h => q19)) (Tropic.fork q8 25 (Tropic.fork q8 24 (fun h =>
                                         Tropic.Step.cost q8 q19) fun h => Tropic.Op.sub q8 (Slot.t t) q16) (Tropic.fork q8 26 (fun h => Tropic.Op.sub q8 q13 q14) fun h => Tropic.Op.sub q8 q15 q16)))) }
                                       have q21 := Tropic.spot_intro q8 q20 0 (Tropic.Op.sub q8 q9 q10) 35 rfl rfl
                                       have q22 := Tropic.Lin.radd _ _ _ _ q21 _ _ (Tropic.spot_intro q8 q20 1 q10 35 rfl rfl) _ _ (Tropic.spot_intro q8 q20 2 q9 35 rfl rfl) (Tropic.Op.subRow q8 q9 q10)
                                       have q23 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q22) 2
                                       have q24 := Tropic.spot_intro q8 q20 3 (2 * Slot.a t) 35 rfl rfl
                                       have q25 := Tropic.Op.scaleMul q8 2 q10 (2 * Slot.a t) 1 2 rfl (Tropic.Op.castRow q8 2)
                                       have q26 := Tropic.Lin.rscale _ _ _ _ q24 _ _ (Tropic.spot_intro q8 q20 1 q10 35 rfl rfl) _ _ q25
                                       have q27 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q20 4 q12 35 rfl rfl) _ _ q24 _ _ (Tropic.spot_intro q8 q20 2 q9 35 rfl rfl) (Tropic.Op.subRow q8 q9 (2 * Slot.a t))
                                       have q28 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q26) _ q27
                                       have q29 := Tropic.Lin.ofZero _ _ true q12 _ (Tropic.Lin.rzPlus _ _ _ q23 _ q28)
                                       have q31 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                       have q32 := @Iff.mp _ (¬Tropic.Cmp q8 q18 q3.bar q13) (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))
                                       let q33 := Scale.v q3.r
                                       have q34 := Tropic.Step.cmp_link q8 q33 q3.bar q13 (And.left q31) (Tropic.Step.cmp_z _ _ _ _ q32)
                                       have q35 := Tropic.spot_intro q8 q20 9 (Slot.t t * Slot.ell t) 35 rfl rfl
                                       let q37 := Tropic.Step.zero q8
                                       have q39 := fun (q36 : Tropic.Good q8 false false (Slot.t t)) => @Iff.mp (0 < Slot.t t) (¬Tropic.Good q8 true true (Slot.t t)) (Tropic.Op.ltNot q8 q37 (Slot.t t)) (Slot.t_pos t) (Tropic.Step.of_zero q8
                                         (Slot.t t) true q36)
                                       have q42 := fun (q40 : Tropic.Good q8 false false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q8 true true q14) (Tropic.Op.ltNot q8 q37 q14) (HB.ell_pos (Slot.I t)) (Tropic.Step.of_zero q8 q14 true q40)
                                       have q43 := Tropic.Step.prod_nz q8 (Slot.t t) q14 (Slot.t t * Slot.ell t) rfl q39 q42
                                       have q44 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q20 7 (Slot.t t) 35 rfl rfl) _ _ (Tropic.spot_intro q8 q20 8 q14 35 rfl rfl) _ _ q35 rfl q43
                                       let q45 := Scale.v q3.u
                                       let q46 := Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q19 q16) q17) q18) q33) (Scale.v q3.h)) q45
                                       have q47 := Tropic.spot_intro q8 q20 10 (Tropic.Op.inv q8 q9) 35 rfl rfl
                                       have q49 := Tropic.Step.inv_good q8 q9 (Tropic.Op.inv q8 q9) rfl false false
                                       have q66 := fun (q62 : Tropic.Good q8 false false q10) => have q63 := (Iff.mpr (Tropic.Step.inv_good q8 q10 q15 rfl false false) q62 :); have q64 := (Iff.mp
                                         (Tropic.Step.inv_good q8 q10 q15 rfl true true) (Tropic.Step.of_zero q8 q15 true q63) :); (@Iff.mp (0 < q10) (¬Tropic.Good q8 true true q10) (Tropic.Op.ltNot q8 q37 q10) (HB.a_pos (Slot.I t)) q64 :)
                                       have q67 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q8 q20 1 q10 35 rfl rfl) _ _ (Tropic.spot_intro q8 q20 13 q15 35 rfl rfl) rfl q66
                                       have q68 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q8 q46 _ _ (@Tropic.Mag.leftMark q8 q46 _ q45 (@Tropic.Mag.rootMark q8 q46)))
                                       have q69 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q68)
                                       have q70 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q20 14 _ 35 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q69)
                                       have q71 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q46 _ q67) _ (Tropic.Mag.times _ _ _ _ q70 2)
                                       have q73 := @Iff.mp _ (¬Tropic.Cmp q8 q45 q16 q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                       let q74 := Tropic.Step.two q8
                                       have q75 := Tropic.Mag.weak _ _ _ q74 _ _ (Tropic.spot_intro q8 q20 15 q16 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 14 _ 35 rfl rfl) (Tropic.Step.cost_lb q8 q16) (Tropic.Step.cmp_z _ _ _ _ q73)
                                         (Tropic.Mag.twoMark q8 q46)
                                       have q76 := Tropic.spot_intro q8 q20 12 (HPrime.log p) 35 rfl rfl
                                       have q83 := Tropic.spot_intro q8 q20 25 (Tropic.Op.sub q8 (Slot.t t) q16) 35 rfl rfl
                                       have q84 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 (Slot.t t) q16)) (Tropic.Op.leSub q8 (Slot.t t) q16) (@And.right _ _ (@And.right _ _ tl))
                                       have q88 := fun (q81 : ¬Tropic.Promo q8 true (Slot.t t) q16) => have q82 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q20 15 q16 35 rfl rfl) q81 :); have q85 := (Tropic.Lin.plus _ _ _ _
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15))) q82 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 25))) (Tropic.Lin.ofGood _ _ _ (Slot.t t) _ _ _ q83 q84) :);
                                         have q86 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q20 _ _ _ (@Tropic.Lin.radd q8 q20 _ _ (@Tropic.spot_intro q8 q20 25 _ 35 rfl rfl) q16 _ (Tropic.spot_intro q8 q20 15 q16 35 rfl rfl) _ _
                                         (Tropic.spot_intro q8 q20 7 (Slot.t t) 35 rfl rfl) (@Tropic.Op.subRow q8 _ q16))) _ q85 :);
                                         (Tropic.Lin.finish q8 q20 true (Slot.t t) true (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.spot_intro q8 q20 7 (Slot.t t) 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.spot (Nat.pow 35 25)) (Tropic.Pack.spot (Nat.pow 35 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15)))
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 25))))) q86 0 (@Tropic.checked q8 q20 _ 35 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q8 q37 (Slot.t t)) (Slot.t_pos t)) :)
                                       have q89 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q88)
                                       have q90 := Tropic.Mag.weak _ _ _ q74 _ _ (Tropic.spot_intro q8 q20 7 (Slot.t t) 35 rfl rfl) _ _ (Tropic.spot_intro q8 q20 15 q16 35 rfl rfl) q89 q39 (Tropic.Mag.twoMark q8 q46)
                                       have q93 := Tropic.Lin.ofZero _ _ true q14 _ (@Tropic.Lin.rzNeg q8 q20 _ (@Tropic.Lin.radd q8 q20 _ _ (@Tropic.spot_intro q8 q20 26 _ 35 rfl rfl) q14 _ (Tropic.spot_intro q8 q20 8 q14 35 rfl rfl) q13 _
                                         (Tropic.spot_intro q8 q20 5 q13 35 rfl rfl) (@Tropic.Op.subRow q8 q13 q14)))
                                       have q97 := fun (q95 : ¬Tropic.Good q8 true false (Tropic.Op.sub q8 q13 q14)) => @Iff.mp (q14 < 1) _ (Tropic.Op.ltNot q8 q14 q13) (Slot.ell_lt t) (@Iff.mpr _ _ (@Tropic.Op.leSub q8 q13 q14)
                                         (@Tropic.Step.sign_cover q8 _ q95))
                                       have q98 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q8 q20 26 _ 35 rfl rfl) (Classical.byContradiction q97)
                                       have q101 := fun (q92 : ¬Tropic.Cmp q8 q74 q14 q13) => have q94 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q20 5 q13 35 rfl rfl) q92 :); have q99 := (Tropic.Lin.plus _ _ _ _
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5))) q94 (Tropic.Pack.spot (Nat.pow 35 26)) q98 :);
                                         (Tropic.Lin.finish q8 q20 true q14 true (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.spot_intro q8 q20 8 q14 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.spot (Nat.pow 35 26)) (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5)))
                                            (Tropic.Pack.spot (Nat.pow 35 26)))) (Tropic.Lin.plus _ _ _ _ _ q93 _ q99) 0 (@Tropic.checked q8 q20 _ 35 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q8 q37 q14) (HB.ell_pos (Slot.I t))) :)
                                       have q102 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q20 8 q14 35 rfl rfl) _ _ (Tropic.spot_intro q8 q20 5 q13 35 rfl rfl) (Classical.byContradiction q101) q42 (Tropic.Mag.twoMark q8 q46)
                                       have q110 := Tropic.spot_intro q8 q20 27 (Tropic.Op.sub q8 q15 q16) 35 rfl rfl
                                       have q111 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 q15 q16)) (Tropic.Op.leSub q8 q15 q16) (@And.left _ _ (@And.right _ _ tl))
                                       have q116 := fun (q114 : Tropic.Good q8 true true q15) => @Iff.mp (0 < q10) (¬Tropic.Good q8 true true q10) (Tropic.Op.ltNot q8 q37 q10) (HB.a_pos (Slot.I t)) (@Iff.mp _ _
                                         (Tropic.Step.inv_good q8 q10 q15 rfl true true) q114)
                                       have q118 := fun (q108 : ¬Tropic.Cmp q8 q74 q15 q16) => have q109 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q20 15 q16 35 rfl rfl) q108 :); have q112 := (Tropic.Lin.plus _ _ _ _
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15))) q109 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 27))) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q110 q111) :);
                                         have q113 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q20 _ q15 _ (@Tropic.Lin.radd q8 q20 _ _ (@Tropic.spot_intro q8 q20 27 _ 35 rfl rfl) q16 _
                                         (Tropic.spot_intro q8 q20 15 q16 35 rfl rfl) q15 _ (Tropic.spot_intro q8 q20 13 q15 35 rfl rfl) (@Tropic.Op.subRow q8 q15 q16))) _ q112 :);
                                         (Tropic.Lin.finish q8 q20 true q15 true (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.spot_intro q8 q20 13 q15 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                            (Nat.pow 35 27)) (Tropic.Pack.spot (Nat.pow 35 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15)))
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 27))))) q113 0 (@Tropic.checked q8 q20 _ 35 rfl rfl) q116 :)
                                       have q121 := fun (q119 : Tropic.Good q8 false false q15) => @Iff.mp (0 < q10) (¬Tropic.Good q8 true true q10) (Tropic.Op.ltNot q8 q37 q10) (HB.a_pos (Slot.I t)) (@Iff.mp _ _
                                         (Tropic.Step.inv_good q8 q10 q15 rfl true true) (@Tropic.Step.of_zero q8 q15 _ q119))
                                       have q122 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q20 13 q15 35 rfl rfl) _ _ (Tropic.spot_intro q8 q20 15 q16 35 rfl rfl) (Classical.byContradiction q118) q121 (Tropic.Mag.twoMark q8 q46)
                                       have q127 := @Iff.mp _ (¬Tropic.Cmp q8 q16 q17 q13) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                       have q128 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q20 5 q13 35 rfl rfl)
                                       have q129 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q20 17 _ 35 rfl rfl) (@Tropic.Mag.rightMark q8 q46 _ q17 (Tropic.Mag.leftMark _ _ _ _ q68))
                                       have q130 := @Iff.mp _ (¬Tropic.Cmp q8 q45 q17 q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                       have q131 := Tropic.Mag.weak _ _ _ q74 _ _ (Tropic.spot_intro q8 q20 16 q17 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 17 _ 35 rfl rfl) (Tropic.Step.cost_lb q8 q17) (Tropic.Step.cmp_z _ _ _ _ q130)
                                         (Tropic.Mag.twoMark q8 q46)
                                       have q132 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q46 _ q128) _ (Tropic.Mag.plus _ _ _ _ q129 _ q131)
                                       have q133 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q20 5 q13 35 rfl rfl) _ _ (Tropic.spot_intro q8 q20 16 q17 35 rfl rfl) q127 q34 _ q132 (@Tropic.checked q8 q20 _ 35 rfl rfl)
                                       have q134 := @Iff.mp _ (¬Tropic.Cmp q8 q17 q18 q13) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                       have q135 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q20 19 _ 35 rfl rfl) (@Tropic.Mag.rightMark q8 q46 _ q18 q68)
                                       have q136 := @Iff.mp _ (¬Tropic.Cmp q8 q45 q18 q13) (@Iff.refl _) (@And.left _ _ (@Params.gaps_d q2))
                                       have q137 := Tropic.Mag.weak _ _ _ q74 _ _ (Tropic.spot_intro q8 q20 18 q18 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 19 _ 35 rfl rfl) (Tropic.Step.cost_lb q8 q18) (Tropic.Step.cmp_z _ _ _ _ q136)
                                         (Tropic.Mag.twoMark q8 q46)
                                       have q138 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q46 _ q128) _ (Tropic.Mag.plus _ _ _ _ q135 _ q137)
                                       have q139 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q20 5 q13 35 rfl rfl) _ _ (Tropic.spot_intro q8 q20 18 q18 35 rfl rfl) q134 q34 _ q138 (@Tropic.checked q8 q20 _ 35 rfl rfl)
                                       have q141 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q8 q46 _ _ (@Tropic.Mag.leftMark q8 q46 _ q45 (@Tropic.Mag.rootMark q8 q46)))
                                       have q142 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q8 q20 20 _ 35 rfl rfl) _ _ (Tropic.spot_intro q8 q20 5 q13 35 rfl rfl) (And.left q31) (Tropic.Step.cmp_z _ _ _ _ q32) q141
                                       have q143 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q20 5 q13 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 20 _ 35 rfl rfl) q32 q34 _ q142 (@Tropic.checked q8 q20 _ 35 rfl rfl)
                                       have q144 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q20 22 _ 35 rfl rfl) (@Tropic.Mag.rightMark q8 q46 _ _ (@Tropic.Mag.leftMark q8 q46 _ q45 (@Tropic.Mag.rootMark q8 q46)))
                                       have q145 := @Iff.mp _ (¬Tropic.Cmp q8 q33 (Scale.v q3.h) q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q31))
                                       have q146 := Tropic.Mag.weak _ _ _ q74 _ _ (@Tropic.spot_intro q8 q20 21 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 22 _ 35 rfl rfl) (@Tropic.Step.cost_lb q8 _) (Tropic.Step.cmp_z _ _ _ _ q145)
                                         (Tropic.Mag.twoMark q8 q46)
                                       have q147 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q46 _ q128) _ (Tropic.Mag.plus _ _ _ _ q144 _ q146)
                                       have q148 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q20 5 q13 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 21 _ 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                         (@And.right _ _ q31))) q34 _ q147 (@Tropic.checked q8 q20 _ 35 rfl rfl)
                                       have q150 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q20 24 _ 35 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q69)
                                       have q151 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q3.h) q19 q13) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q31))
                                       have q152 := Tropic.Mag.weak _ _ _ q74 _ _ (Tropic.spot_intro q8 q20 23 q19 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 24 _ 35 rfl rfl) (Tropic.Step.cost_lb q8 q19) (Tropic.Step.cmp_z _ _ _ _ q151)
                                         (Tropic.Mag.twoMark q8 q46)
                                       have q153 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q46 _ q128) _ (Tropic.Mag.plus _ _ _ _ q150 _ q152)
                                       have q154 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q20 5 q13 35 rfl rfl) _ _ (Tropic.spot_intro q8 q20 23 q19 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                         (@And.right _ _ q31))) q34 _ q153 (@Tropic.checked q8 q20 _ 35 rfl rfl)
                                       have q174 := fun (q172 : ¬Tropic.Good q8 true false (Tropic.Op.sub q8 q9 q10)) => Iff.mp (Tropic.Op.ltNot q8 q10 q9) (HB.lt (Slot.I t)) (@Iff.mpr _ _ (@Tropic.Op.leSub q8 q9 q10)
                                         (@Tropic.Step.sign_cover q8 _ q172))
                                       have q175 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ q21 (Classical.byContradiction q174)
                                       have q176 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 0)) q175 2
                                       have q183 := fun (q1 : ¬Scale.Mod q4 q6) => have q52 := (fun (q48 : Tropic.Good q8 false false q9) => have q50 := (Tropic.Step.prod_right _ (Slot.t t * Slot.ell t) _ q5 (Tropic.Op.divRow q8
                                         (Slot.t t * Slot.ell t) q9) (Iff.mpr q49 q48) :); have q51 := (Tropic.Step.prod_right q8 (HPrime.log p) q5 q6 rfl q50 :); (Tropic.Step.cmp_z q8 q19 q6 q13 q1 q51 :) :);
                                         have q53 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q8 q20 2 q9 35 rfl rfl) _ _ q47 rfl q52 :); have q54 := (Tropic.Mag.ofUnit _ _ q46 _ (Tropic.Mag.negUnit _ _ _ q53) :);
                                         have q55 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q46 _ q44) _ q54 :); have q56 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q20 _ _ (@Tropic.Mag.negUnit q8 q20 _
                                         (@Tropic.Mag.ofOne q8 q20 _ (Tropic.spot_intro q8 q20 5 q13 35 rfl rfl)))) _ q55 :); have q59 := (fun (q57 : Tropic.Good q8 false false q5) => have q58 := (Tropic.Step.prod_right q8
                                         (HPrime.log p) q5 q6 rfl q57 :); (Tropic.Step.cmp_z q8 q19 q6 q13 q1 q58 :) :); have q60 := (Tropic.Mag.ofMul _ _ _ _ q35 _ _ q47 _ _ (Tropic.spot_intro q8 q20 11 q5 35 rfl rfl) (Tropic.Op.divRow q8
                                         (Slot.t t * Slot.ell t) q9) q59 :); have q61 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q46 _ q60) _ (@Tropic.Mag.ofUnit q8 q20 q46 _ (@Tropic.Mag.ofMul q8 q20 _ _
                                         (@Tropic.spot_intro q8 q20 12 _ 35 rfl rfl) q5 _ (Tropic.spot_intro q8 q20 11 q5 35 rfl rfl) q6 _ (Tropic.spot_intro q8 q20 6 q6 35 rfl rfl) rfl (@Tropic.Step.cmp_z q8 q19 q6 q13 q1))) :);
                                         have q72 := (Tropic.Mag.plus _ _ _ _ q56 _ (Tropic.Mag.plus _ _ _ _ q61 _ q71) :); have q79 := (fun (q77 : Tropic.Good q8 false false (HPrime.log p)) => have q78 := (Tropic.Step.prod_left q8
                                         (HPrime.log p) q5 q6 rfl q77 :); (Tropic.Step.cmp_z q8 q19 q6 q13 q1 q78 :) :); have q80 := (Tropic.Mag.weak _ _ _ _ _ _ q76 _ _ (Tropic.spot_intro q8 q20 5 q13 35 rfl rfl) (@Tropic.Op.impApp _ _
                                         (@Settings.on_p q3 p) hp) q79 (@Tropic.Mag.rightMark q8 q46 _ q45 (@Tropic.Mag.rootMark q8 q46)) :); have q91 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q75 2) _
                                         (Tropic.Mag.plus _ _ _ _ q80 _ q90) :); have q105 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q20 q46 _ (@Tropic.Mag.ofMul q8 q20 _ _ q76 q5 _ (Tropic.spot_intro q8 q20 11 q5 35 rfl rfl) q6 _
                                         (Tropic.spot_intro q8 q20 6 q6 35 rfl rfl) rfl (@Tropic.Step.cmp_z q8 q19 q6 q13 q1))) _ (Tropic.Mag.ofUnit _ _ q46 _ q67) :); have q106 := (Tropic.Mag.plus _ _ _ _
                                         (Tropic.Mag.ofUnit _ _ q46 _ q60) _ q105 :); have q156 := (fun (q104 : Tropic.Promo q8 true q10 q9) => have q107 := (Tropic.Mag.weak _ _ _ q74 _ _ (Tropic.spot_intro q8 q20 1 q10 35 rfl rfl) _ _
                                         (Tropic.spot_intro q8 q20 2 q9 35 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q104) q66 (Tropic.Mag.twoMark q8 q46) :); have q123 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q20 q46 _ q90 _ q102) _
                                         (Tropic.Mag.plus _ _ _ _ q107 _ q122) :); have q124 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q20 q46 _ (Tropic.Mag.times _ _ _ _ q70 2) _ (@Tropic.Mag.plus q8 q20 q46 _
                                         (Tropic.Mag.times _ _ _ _ q75 2) _ q80)) _ q123 :); have q125 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q56 _ q106) _ q124 :); have q126 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                         (Tropic.spot_intro q8 q20 5 q13 35 rfl rfl) _ _ (Tropic.spot_intro q8 q20 6 q6 35 rfl rfl) q1 q34 _ q125 (@Tropic.checked q8 q20 _ 35 rfl rfl) :); have q140 := (Tropic.Mag.joinOut _ _ _ _
                                         (Tropic.Mag.joinOut _ _ _ _ q126 q133) q139 :); have q149 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q140 q143) q148 :); have q155 := (Tropic.Mag.joinOut _ _ _ _
                                         (Tropic.Mag.joinOut _ _ _ _ q149 q154) (@Tropic.Mag.forceOut q8 q20 q46 q45 q13 _ (Tropic.spot_intro q8 q20 5 q13 35 rfl rfl) q16 _ (Tropic.spot_intro q8 q20 15 q16 35 rfl rfl) q73 q34 _
                                         (@Tropic.Mag.plus q8 q20 q46 _ (Tropic.Mag.ofUnit _ _ q46 _ q128) _ (@Tropic.Mag.plus q8 q20 q46 _ q70 _ q75)) (@Tropic.checked q8 q20 _ 35 rfl rfl)) :); (Tropic.Mag.finish _ _ q155 :) :);
                                         have q157 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q20 2 q9 35 rfl rfl) q156 :); have q162 := (fun (q103 : ¬Tropic.Cmp q8 q74 q10 q12) =>
                                         have q158 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q8 q20 4 q12 35 rfl rfl) q103 :); have q159 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 35 2))) q157 (Tropic.Pack.spot (Nat.pow 35 4)) q158 :); have q160 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q20 _ q10 _ (@Tropic.Lin.rzPlus q8 q20 _ q26 _
                                         (@Tropic.Lin.rzNeg q8 q20 _ q27))) _ q159 :); (Tropic.Lin.finish q8 q20 true q10 true (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.spot_intro q8 q20 1 q10 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 1)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus
                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 35 2))) (Tropic.Pack.spot (Nat.pow 35 4)))) q160 1 (@Tropic.checked q8 q20 _ 35 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q8 q37 q10) (HB.a_pos (Slot.I t))) :) :);
                                         have q163 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q20 1 q10 35 rfl rfl) _ _ (Tropic.spot_intro q8 q20 4 q12 35 rfl rfl) (Classical.byContradiction q162) q66
                                         (Tropic.Mag.twoMark q8 q46) :); have q170 := (fun (q30 : Tropic.Promo q8 true q12 q9) => have q164 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q102 _ q163) _
                                         (@Tropic.Mag.plus q8 q20 q46 _ q122 _ (@Tropic.Mag.weak q8 q20 q46 q74 q12 _ (Tropic.spot_intro q8 q20 4 q12 35 rfl rfl) q9 _ (Tropic.spot_intro q8 q20 2 q9 35 rfl rfl)
                                         (@Tropic.Step.promo_cmp q8 q12 q9 _ q30) (@Tropic.Step.cmp_link q8 q74 q10 q12 (Classical.byContradiction q162) q66) (Tropic.Mag.twoMark q8 q46))) :); have q165 := (Tropic.Mag.plus _ _ _ _ q72 _
                                         (Tropic.Mag.plus _ _ _ _ q91 _ q164) :); have q166 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q20 5 q13 35 rfl rfl) _ _ (Tropic.spot_intro q8 q20 6 q6 35 rfl rfl) q1 q34 _ q165
                                         (@Tropic.checked q8 q20 _ 35 rfl rfl) :); have q167 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q166 q133) q139 :); have q168 := (Tropic.Mag.joinOut _ _ _ _
                                         (Tropic.Mag.joinOut _ _ _ _ q167 q143) q148 :); have q169 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q168 q154) (@Tropic.Mag.forceOut q8 q20 q46 q45 q13 _
                                         (Tropic.spot_intro q8 q20 5 q13 35 rfl rfl) q16 _ (Tropic.spot_intro q8 q20 15 q16 35 rfl rfl) q73 q34 _ (@Tropic.Mag.plus q8 q20 q46 _ (Tropic.Mag.ofUnit _ _ q46 _ q128) _
                                         (@Tropic.Mag.plus q8 q20 q46 _ q70 _ q75)) (@Tropic.checked q8 q20 _ 35 rfl rfl)) :); (Tropic.Mag.finish _ _ q169 :) :); have q171 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                         (Tropic.spot_intro q8 q20 2 q9 35 rfl rfl) q170 :); have q177 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))) q171 _ q176 :); have q181 := (fun
                                         (q178 : Tropic.Good q8 true false q12) => have q179 := (Tropic.Step.sign_zero _ _ q178 (@Iff.mp _ _ (@Tropic.Op.leSub q8 q9 _) (@Params.b_le t)) :); (Tropic.Step.cmp_link _ _ _ _
                                         (Classical.byContradiction q162) q66 q179 :) :); (Tropic.Lin.finish q8 q20 true q12 false (Tropic.Pack.spot (Nat.pow 35 4)) (@Tropic.spot_intro _ _ 4 _ 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                             (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.spot (Nat.pow 35 1)))
                                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                                                                             (Tropic.Pack.spot (Nat.pow 35 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 1)) 2)))) (Tropic.Pack.plus
                                                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))))
                                                                                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 0)) 2)))
                                                                                             (Tropic.Lin.plus _ _ _ _ _ q29 _ q177) 0 (@Tropic.checked q8 q20 _ 35 rfl rfl) q181 :)
                                       exact Classical.byContradiction q183)
  have mc : z.G.Mod c := by unfold c; (set_option backward.isDefEq.respectTransparency false in
                                       let q2 := z.toParams
                                       let q3 := q2.toSettings
                                       let q4 := q3.G
                                       let q5 := Slot.ell t * HPrime.log p
                                       let q6 := q5 / Slot.b t
                                       have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                       let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                       let q9 := HB.b (Slot.I t)
                                       let q10 := HB.a (Slot.I t)
                                       have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                       let q12 := Tropic.Op.sub q8 q9 (2 * Slot.a t)
                                       let q13 := Tropic.Step.one q8
                                       let q14 := HB.ell (Slot.I t)
                                       let q15 := Tropic.Op.inv q8 q9
                                       let q16 := (Slot.a t)⁻¹
                                       let q17 := Params.slotCap q2
                                       let q18 := Params.floorWide q2
                                       let q19 := Scale.v (Params.d q2)
                                       let q20 := Scale.v q4
                                       let q21 : (Tropic.Basis q8) := { base := 27, env := Tropic.fork q8 11 (Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => Tropic.Op.sub q8 q9 q10) (Tropic.fork q8 1 (fun h => q10) fun h =>
                                                                          q9)) (Tropic.fork q8 3 (fun h => 2 * Slot.a t) (Tropic.fork q8 4 (fun h => q12) fun h => q13))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => q6) (Tropic.fork q8 7
                                                                          (fun h => q14) fun h => HPrime.log p)) (Tropic.fork q8 9 (fun h => q5) (Tropic.fork q8 10 (fun h => q15) fun h => q16)))) (Tropic.fork q8 17 (Tropic.fork q8 14
                                         (Tropic.fork q8 12 (fun h => Tropic.Step.cost q8 q17) (Tropic.fork q8 13 (fun h => q17) fun h => q18)) (Tropic.fork q8 15 (fun h => Tropic.Step.cost q8 q18) (Tropic.fork q8 16 (fun h => q19) fun h =>
                                         Tropic.Step.cost q8 q19))) (Tropic.fork q8 20 (Tropic.fork q8 18 (fun h => q3.bar) (Tropic.fork q8 19 (fun h => Scale.v q3.h) fun h => Tropic.Step.cost q8 (Scale.v q3.h))) (Tropic.fork q8 22
                                         (Tropic.fork q8 21 (fun h => q20) fun h => Tropic.Step.cost q8 q20) (Tropic.fork q8 23 (fun h => Tropic.Op.sub q8 q13 q14) fun h => Tropic.Op.sub q8 q16 q17)))) }
                                       have q22 := Tropic.spot_intro q8 q21 0 (Tropic.Op.sub q8 q9 q10) 27 rfl rfl
                                       have q23 := Tropic.Lin.radd _ _ _ _ q22 _ _ (Tropic.spot_intro q8 q21 1 q10 27 rfl rfl) _ _ (Tropic.spot_intro q8 q21 2 q9 27 rfl rfl) (Tropic.Op.subRow q8 q9 q10)
                                       have q24 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q23) 2
                                       have q25 := Tropic.spot_intro q8 q21 3 (2 * Slot.a t) 27 rfl rfl
                                       have q26 := Tropic.Op.scaleMul q8 2 q10 (2 * Slot.a t) 1 2 rfl (Tropic.Op.castRow q8 2)
                                       have q27 := Tropic.Lin.rscale _ _ _ _ q25 _ _ (Tropic.spot_intro q8 q21 1 q10 27 rfl rfl) _ _ q26
                                       have q28 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q21 4 q12 27 rfl rfl) _ _ q25 _ _ (Tropic.spot_intro q8 q21 2 q9 27 rfl rfl) (Tropic.Op.subRow q8 q9 (2 * Slot.a t))
                                       have q29 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q27) _ q28
                                       have q30 := Tropic.Lin.ofZero _ _ true q12 _ (Tropic.Lin.rzPlus _ _ _ q24 _ q29)
                                       have q32 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                       have q33 := @Iff.mp _ (¬Tropic.Cmp q8 q19 q3.bar q13) (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))
                                       let q34 := Scale.v q3.r
                                       have q35 := Tropic.Step.cmp_link q8 q34 q3.bar q13 (And.left q32) (Tropic.Step.cmp_z _ _ _ _ q33)
                                       have q36 := Tropic.spot_intro q8 q21 8 (HPrime.log p) 27 rfl rfl
                                       let q41 := Scale.v q3.u
                                       let q42 := Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q20 q17) q18) q19) q34) (Scale.v q3.h)) q41
                                       let q52 := Tropic.Step.zero q8
                                       have q56 := fun (q51 : Tropic.Good q8 false false q10) => have q53 := (Iff.mpr (Tropic.Step.inv_good q8 q10 q16 rfl false false) q51 :); have q54 := (Iff.mp
                                         (Tropic.Step.inv_good q8 q10 q16 rfl true true) (Tropic.Step.of_zero q8 q16 true q53) :); (@Iff.mp (0 < q10) (¬Tropic.Good q8 true true q10) (Tropic.Op.ltNot q8 q52 q10) (HB.a_pos (Slot.I t)) q54 :)
                                       have q57 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q8 q21 1 q10 27 rfl rfl) _ _ (Tropic.spot_intro q8 q21 11 q16 27 rfl rfl) rfl q56
                                       have q58 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q8 q42 _ _ (@Tropic.Mag.leftMark q8 q42 _ q41 (@Tropic.Mag.rootMark q8 q42)))
                                       have q59 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q58)
                                       have q60 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q21 12 _ 27 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q59)
                                       have q61 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q42 _ q57) _ q60
                                       have q63 := @Iff.mp _ (¬Tropic.Cmp q8 q41 q17 q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                       let q64 := Tropic.Step.two q8
                                       have q65 := Tropic.Mag.weak _ _ _ q64 _ _ (Tropic.spot_intro q8 q21 13 q17 27 rfl rfl) _ _ (@Tropic.spot_intro q8 q21 12 _ 27 rfl rfl) (Tropic.Step.cost_lb q8 q17) (Tropic.Step.cmp_z _ _ _ _ q63)
                                         (Tropic.Mag.twoMark q8 q42)
                                       have q72 := Tropic.Lin.ofZero _ _ true q14 _ (@Tropic.Lin.rzNeg q8 q21 _ (@Tropic.Lin.radd q8 q21 _ _ (@Tropic.spot_intro q8 q21 23 _ 27 rfl rfl) q14 _ (Tropic.spot_intro q8 q21 7 q14 27 rfl rfl) q13 _
                                         (Tropic.spot_intro q8 q21 5 q13 27 rfl rfl) (@Tropic.Op.subRow q8 q13 q14)))
                                       have q76 := fun (q74 : ¬Tropic.Good q8 true false (Tropic.Op.sub q8 q13 q14)) => @Iff.mp (q14 < 1) _ (Tropic.Op.ltNot q8 q14 q13) (Slot.ell_lt t) (@Iff.mpr _ _ (@Tropic.Op.leSub q8 q13 q14)
                                         (@Tropic.Step.sign_cover q8 _ q74))
                                       have q77 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q8 q21 23 _ 27 rfl rfl) (Classical.byContradiction q76)
                                       have q80 := fun (q71 : ¬Tropic.Cmp q8 q64 q14 q13) => have q73 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q21 5 q13 27 rfl rfl) q71 :); have q78 := (Tropic.Lin.plus _ _ _ _
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))) q73 (Tropic.Pack.spot (Nat.pow 27 23)) q77 :);
                                         (Tropic.Lin.finish q8 q21 true q14 true (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.spot_intro q8 q21 7 q14 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.spot (Nat.pow 27 23)) (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))
                                            (Tropic.Pack.spot (Nat.pow 27 23)))) (Tropic.Lin.plus _ _ _ _ _ q72 _ q78) 0 (@Tropic.checked q8 q21 _ 27 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q8 q52 q14) (@HB.ell_pos _)) :)
                                       have q83 := fun (q81 : Tropic.Good q8 false false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q8 true true q14) (Tropic.Op.ltNot q8 q52 q14) (HB.ell_pos (Slot.I t)) (Tropic.Step.of_zero q8 q14 true q81)
                                       have q84 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q21 7 q14 27 rfl rfl) _ _ (Tropic.spot_intro q8 q21 5 q13 27 rfl rfl) (Classical.byContradiction q80) q83 (Tropic.Mag.twoMark q8 q42)
                                       have q88 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q21 5 q13 27 rfl rfl)
                                       have q89 := Tropic.Mag.ofUnit _ _ q42 _ (Tropic.Mag.negUnit _ _ _ q88)
                                       have q96 := Tropic.spot_intro q8 q21 24 (Tropic.Op.sub q8 q16 q17) 27 rfl rfl
                                       have q97 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 q16 q17)) (Tropic.Op.leSub q8 q16 q17) (@And.left _ _ (@And.right _ _ tl))
                                       have q102 := fun (q100 : Tropic.Good q8 true true q16) => @Iff.mp (0 < q10) (¬Tropic.Good q8 true true q10) (Tropic.Op.ltNot q8 q52 q10) (HB.a_pos (Slot.I t)) (@Iff.mp _ _
                                         (Tropic.Step.inv_good q8 q10 q16 rfl true true) q100)
                                       have q104 := fun (q94 : ¬Tropic.Cmp q8 q64 q16 q17) => have q95 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q21 13 q17 27 rfl rfl) q94 :); have q98 := (Tropic.Lin.plus _ _ _ _
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13))) q95 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 24))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q96 q97) :); have q99 := (Tropic.Lin.plus _ _ _ _ _
                                         (@Tropic.Lin.ofZero q8 q21 _ q16 _ (@Tropic.Lin.radd q8 q21 _ _ (@Tropic.spot_intro q8 q21 24 _ 27 rfl rfl) q17 _ (Tropic.spot_intro q8 q21 13 q17 27 rfl rfl) q16 _
                                         (Tropic.spot_intro q8 q21 11 q16 27 rfl rfl) (@Tropic.Op.subRow q8 q16 q17))) _ q98 :);
                                         (Tropic.Lin.finish q8 q21 true q16 true (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.spot_intro q8 q21 11 q16 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                            (Nat.pow 27 24)) (Tropic.Pack.spot (Nat.pow 27 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13)))
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 24))))) q99 0 (@Tropic.checked q8 q21 _ 27 rfl rfl) q102 :)
                                       have q107 := fun (q105 : Tropic.Good q8 false false q16) => @Iff.mp (0 < q10) (¬Tropic.Good q8 true true q10) (Tropic.Op.ltNot q8 q52 q10) (HB.a_pos (Slot.I t)) (@Iff.mp _ _
                                         (Tropic.Step.inv_good q8 q10 q16 rfl true true) (@Tropic.Step.of_zero q8 q16 _ q105))
                                       have q108 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q21 11 q16 27 rfl rfl) _ _ (Tropic.spot_intro q8 q21 13 q17 27 rfl rfl) (Classical.byContradiction q104) q107 (Tropic.Mag.twoMark q8 q42)
                                       have q112 := @Iff.mp _ (¬Tropic.Cmp q8 q17 q18 q13) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                       have q113 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q21 15 _ 27 rfl rfl) (@Tropic.Mag.rightMark q8 q42 _ q18 (Tropic.Mag.leftMark _ _ _ _ q58))
                                       have q114 := @Iff.mp _ (¬Tropic.Cmp q8 q41 q18 q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                       have q115 := Tropic.Mag.weak _ _ _ q64 _ _ (Tropic.spot_intro q8 q21 14 q18 27 rfl rfl) _ _ (@Tropic.spot_intro q8 q21 15 _ 27 rfl rfl) (Tropic.Step.cost_lb q8 q18) (Tropic.Step.cmp_z _ _ _ _ q114)
                                         (Tropic.Mag.twoMark q8 q42)
                                       have q116 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q42 _ q88) _ (Tropic.Mag.plus _ _ _ _ q113 _ q115)
                                       have q117 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q21 5 q13 27 rfl rfl) _ _ (Tropic.spot_intro q8 q21 14 q18 27 rfl rfl) q112 q35 _ q116 (@Tropic.checked q8 q21 _ 27 rfl rfl)
                                       have q118 := @Iff.mp _ (¬Tropic.Cmp q8 q18 q19 q13) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                       have q119 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q21 17 _ 27 rfl rfl) (@Tropic.Mag.rightMark q8 q42 _ q19 q58)
                                       have q120 := @Iff.mp _ (¬Tropic.Cmp q8 q41 q19 q13) (@Iff.refl _) (@And.left _ _ (@Params.gaps_d q2))
                                       have q121 := Tropic.Mag.weak _ _ _ q64 _ _ (Tropic.spot_intro q8 q21 16 q19 27 rfl rfl) _ _ (@Tropic.spot_intro q8 q21 17 _ 27 rfl rfl) (Tropic.Step.cost_lb q8 q19) (Tropic.Step.cmp_z _ _ _ _ q120)
                                         (Tropic.Mag.twoMark q8 q42)
                                       have q122 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q42 _ q88) _ (Tropic.Mag.plus _ _ _ _ q119 _ q121)
                                       have q123 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q21 5 q13 27 rfl rfl) _ _ (Tropic.spot_intro q8 q21 16 q19 27 rfl rfl) q118 q35 _ q122 (@Tropic.checked q8 q21 _ 27 rfl rfl)
                                       have q125 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q8 q42 _ _ (@Tropic.Mag.leftMark q8 q42 _ q41 (@Tropic.Mag.rootMark q8 q42)))
                                       have q126 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q8 q21 18 _ 27 rfl rfl) _ _ (Tropic.spot_intro q8 q21 5 q13 27 rfl rfl) (And.left q32) (Tropic.Step.cmp_z _ _ _ _ q33) q125
                                       have q127 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q21 5 q13 27 rfl rfl) _ _ (@Tropic.spot_intro q8 q21 18 _ 27 rfl rfl) q33 q35 _ q126 (@Tropic.checked q8 q21 _ 27 rfl rfl)
                                       have q128 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q21 20 _ 27 rfl rfl) (@Tropic.Mag.rightMark q8 q42 _ _ (@Tropic.Mag.leftMark q8 q42 _ q41 (@Tropic.Mag.rootMark q8 q42)))
                                       have q129 := @Iff.mp _ (¬Tropic.Cmp q8 q34 (Scale.v q3.h) q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q32))
                                       have q130 := Tropic.Mag.weak _ _ _ q64 _ _ (@Tropic.spot_intro q8 q21 19 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q8 q21 20 _ 27 rfl rfl) (@Tropic.Step.cost_lb q8 _) (Tropic.Step.cmp_z _ _ _ _ q129)
                                         (Tropic.Mag.twoMark q8 q42)
                                       have q131 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q42 _ q88) _ (Tropic.Mag.plus _ _ _ _ q128 _ q130)
                                       have q132 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q21 5 q13 27 rfl rfl) _ _ (@Tropic.spot_intro q8 q21 19 _ 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                         (@And.right _ _ q32))) q35 _ q131 (@Tropic.checked q8 q21 _ 27 rfl rfl)
                                       have q134 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q21 22 _ 27 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q59)
                                       have q135 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q3.h) q20 q13) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q32))
                                       have q136 := Tropic.Mag.weak _ _ _ q64 _ _ (Tropic.spot_intro q8 q21 21 q20 27 rfl rfl) _ _ (@Tropic.spot_intro q8 q21 22 _ 27 rfl rfl) (Tropic.Step.cost_lb q8 q20) (Tropic.Step.cmp_z _ _ _ _ q135)
                                         (Tropic.Mag.twoMark q8 q42)
                                       have q137 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q42 _ q88) _ (Tropic.Mag.plus _ _ _ _ q134 _ q136)
                                       have q138 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q21 5 q13 27 rfl rfl) _ _ (Tropic.spot_intro q8 q21 21 q20 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                         (@And.right _ _ q32))) q35 _ q137 (@Tropic.checked q8 q21 _ 27 rfl rfl)
                                       have q158 := fun (q156 : ¬Tropic.Good q8 true false (Tropic.Op.sub q8 q9 q10)) => Iff.mp (Tropic.Op.ltNot q8 q10 q9) (HB.lt (Slot.I t)) (@Iff.mpr _ _ (@Tropic.Op.leSub q8 q9 q10)
                                         (@Tropic.Step.sign_cover q8 _ q156))
                                       have q159 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ q22 (Classical.byContradiction q158)
                                       have q160 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 0)) q159 2
                                       have q167 := fun (q1 : ¬Scale.Mod q4 q6) => have q39 := (fun (q37 : Tropic.Good q8 false false q5) => have q38 := (Tropic.Step.prod_left q8 q5 q15 q6 (Tropic.Op.divRow q8 q5 q9) q37 :);
                                         (Tropic.Step.cmp_z q8 q20 q6 q13 q1 q38 :) :); have q40 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q21 7 q14 27 rfl rfl) _ _ q36 _ _ (Tropic.spot_intro q8 q21 9 q5 27 rfl rfl) rfl q39 :);
                                         have q46 := (fun (q43 : Tropic.Good q8 false false q9) => have q44 := (Iff.mpr (Tropic.Step.inv_good q8 q9 q15 rfl false false) q43 :); have q45 := (Tropic.Step.prod_right _ q5 _ q6
                                         (Tropic.Op.divRow q8 q5 q9) q44 :); (Tropic.Step.cmp_z q8 q20 q6 q13 q1 q45 :) :); have q47 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q8 q21 2 q9 27 rfl rfl) _ _
                                         (Tropic.spot_intro q8 q21 10 q15 27 rfl rfl) rfl q46 :); have q48 := (Tropic.Mag.ofUnit _ _ q42 _ (Tropic.Mag.negUnit _ _ _ q47) :); have q49 := (Tropic.Mag.plus _ _ _ _
                                         (Tropic.Mag.ofUnit _ _ q42 _ q40) _ q48 :); have q50 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q21 _ _ (@Tropic.Mag.negUnit q8 q21 _ (@Tropic.Mag.ofOne q8 q21 _
                                         (Tropic.spot_intro q8 q21 5 q13 27 rfl rfl)))) _ q49 :); have q62 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q21 q42 _ (@Tropic.Mag.ofMul q8 q21 q5 _
                                         (Tropic.spot_intro q8 q21 9 q5 27 rfl rfl) q15 _ (Tropic.spot_intro q8 q21 10 q15 27 rfl rfl) q6 _ (Tropic.spot_intro q8 q21 6 q6 27 rfl rfl) (Tropic.Op.divRow q8 q5 q9)
                                         (@Tropic.Step.cmp_z q8 q20 q6 q13 q1))) _ q61 :); have q69 := (fun (q66 : Tropic.Good q8 false false (HPrime.log p)) => have q67 := (Tropic.Step.prod_right q8 q14 (HPrime.log p) q5 rfl q66 :);
                                         have q68 := (Tropic.Step.prod_left q8 q5 q15 q6 (Tropic.Op.divRow q8 q5 q9) q67 :); (Tropic.Step.cmp_z q8 q20 q6 q13 q1 q68 :) :); have q70 := (Tropic.Mag.weak _ _ _ _ _ _ q36 _ _
                                         (Tropic.spot_intro q8 q21 5 q13 27 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q3 p) hp) q69 (@Tropic.Mag.rightMark q8 q42 _ q41 (@Tropic.Mag.rootMark q8 q42)) :);
                                         have q85 := (Tropic.Mag.plus _ _ _ _ q65 _ (Tropic.Mag.plus _ _ _ _ q70 _ q84) :); have q90 := (Tropic.Mag.plus _ _ _ _ q89 _ (Tropic.Mag.ofUnit _ _ q42 _ q40) :);
                                         have q91 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q21 q42 _ (@Tropic.Mag.ofMul q8 q21 q5 _ (Tropic.spot_intro q8 q21 9 q5 27 rfl rfl) q15 _ (Tropic.spot_intro q8 q21 10 q15 27 rfl rfl) q6 _
                                         (Tropic.spot_intro q8 q21 6 q6 27 rfl rfl) (Tropic.Op.divRow q8 q5 q9) (@Tropic.Step.cmp_z q8 q20 q6 q13 q1))) _ (Tropic.Mag.ofUnit _ _ q42 _ q57) :); have q92 := (Tropic.Mag.plus _ _ _ _ q90 _
                                         (Tropic.Mag.plus _ _ _ _ q48 _ q91) :); have q140 := (fun (q87 : Tropic.Promo q8 true q10 q9) => have q93 := (Tropic.Mag.weak _ _ _ q64 _ _ (Tropic.spot_intro q8 q21 1 q10 27 rfl rfl) _ _
                                         (Tropic.spot_intro q8 q21 2 q9 27 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q87) q56 (Tropic.Mag.twoMark q8 q42) :); have q109 := (Tropic.Mag.plus _ _ _ _ q84 _ (Tropic.Mag.plus _ _ _ _ q93 _ q108) :);
                                         have q110 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q21 q42 _ q60 _ (@Tropic.Mag.plus q8 q21 q42 _ q65 _ q70)) _ q109 :); have q111 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                         (Tropic.spot_intro q8 q21 5 q13 27 rfl rfl) _ _ (Tropic.spot_intro q8 q21 6 q6 27 rfl rfl) q1 q35 _ (Tropic.Mag.plus _ _ _ _ q92 _ q110) (@Tropic.checked q8 q21 _ 27 rfl rfl) :);
                                         have q124 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q111 q117) q123 :); have q133 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q124 q127) q132 :);
                                         have q139 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q133 q138) (@Tropic.Mag.forceOut q8 q21 q42 q41 q13 _ (Tropic.spot_intro q8 q21 5 q13 27 rfl rfl) q17 _
                                         (Tropic.spot_intro q8 q21 13 q17 27 rfl rfl) q63 q35 _ (@Tropic.Mag.plus q8 q21 q42 _ (Tropic.Mag.ofUnit _ _ q42 _ q88) _ (@Tropic.Mag.plus q8 q21 q42 _ q60 _ q65))
                                         (@Tropic.checked q8 q21 _ 27 rfl rfl)) :); (Tropic.Mag.finish _ _ q139 :) :); have q141 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q21 2 q9 27 rfl rfl) q140 :); have q146 := (fun
                                         (q86 : ¬Tropic.Cmp q8 q64 q10 q12) => have q142 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q8 q21 4 q12 27 rfl rfl) q86 :); have q143 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                         (Tropic.Pack.spot (Nat.pow 27 2))) q141 (Tropic.Pack.spot (Nat.pow 27 4)) q142 :); have q144 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q21 _ q10 _ (@Tropic.Lin.rzPlus q8 q21 _ q27 _
                                         (@Tropic.Lin.rzNeg q8 q21 _ q28))) _ q143 :); (Tropic.Lin.finish q8 q21 true q10 true (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.spot_intro q8 q21 1 q10 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 1)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus
                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 27 2))) (Tropic.Pack.spot (Nat.pow 27 4)))) q144 1 (@Tropic.checked q8 q21 _ 27 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q8 q52 q10) (HB.a_pos (Slot.I t))) :) :);
                                         have q147 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q21 1 q10 27 rfl rfl) _ _ (Tropic.spot_intro q8 q21 4 q12 27 rfl rfl) (Classical.byContradiction q146) q56
                                         (Tropic.Mag.twoMark q8 q42) :); have q154 := (fun (q31 : Tropic.Promo q8 true q12 q9) => have q148 := (Tropic.Mag.plus _ _ _ _ q147 _ (@Tropic.Mag.plus q8 q21 q42 _ q108 _
                                         (@Tropic.Mag.weak q8 q21 q42 q64 q12 _ (Tropic.spot_intro q8 q21 4 q12 27 rfl rfl) q9 _ (Tropic.spot_intro q8 q21 2 q9 27 rfl rfl) (@Tropic.Step.promo_cmp q8 q12 q9 _ q31)
                                         (@Tropic.Step.cmp_link q8 q64 q10 q12 (Classical.byContradiction q146) q56) (Tropic.Mag.twoMark q8 q42))) :); have q149 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q50 _ q62) _
                                         (Tropic.Mag.plus _ _ _ _ q85 _ q148) :); have q150 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q21 5 q13 27 rfl rfl) _ _ (Tropic.spot_intro q8 q21 6 q6 27 rfl rfl) q1 q35 _ q149
                                         (@Tropic.checked q8 q21 _ 27 rfl rfl) :); have q151 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q150 q117) q123 :); have q152 := (Tropic.Mag.joinOut _ _ _ _
                                         (Tropic.Mag.joinOut _ _ _ _ q151 q127) q132 :); have q153 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q152 q138) (@Tropic.Mag.forceOut q8 q21 q42 q41 q13 _
                                         (Tropic.spot_intro q8 q21 5 q13 27 rfl rfl) q17 _ (Tropic.spot_intro q8 q21 13 q17 27 rfl rfl) q63 q35 _ (@Tropic.Mag.plus q8 q21 q42 _ (Tropic.Mag.ofUnit _ _ q42 _ q88) _
                                         (@Tropic.Mag.plus q8 q21 q42 _ q60 _ q65)) (@Tropic.checked q8 q21 _ 27 rfl rfl)) :); (Tropic.Mag.finish _ _ q153 :) :); have q155 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                         (Tropic.spot_intro q8 q21 2 q9 27 rfl rfl) q154 :); have q161 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))) q155 _ q160 :); have q165 := (fun
                                         (q162 : Tropic.Good q8 true false q12) => have q163 := (Tropic.Step.sign_zero _ _ q162 (@Iff.mp _ _ (@Tropic.Op.leSub q8 q9 _) (@Params.b_le t)) :); (Tropic.Step.cmp_link _ _ _ _
                                         (Classical.byContradiction q146) q56 q163 :) :); (Tropic.Lin.finish q8 q21 true q12 false (Tropic.Pack.spot (Nat.pow 27 4)) (@Tropic.spot_intro _ _ 4 _ 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                             (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 1)))
                                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                                                                             (Tropic.Pack.spot (Nat.pow 27 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 1)) 2)))) (Tropic.Pack.plus
                                                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))))
                                                                                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 0)) 2)))
                                                                                             (Tropic.Lin.plus _ _ _ _ _ q30 _ q161) 0 (@Tropic.checked q8 q21 _ 27 rfl rfl) q165 :)
                                       exact Classical.byContradiction q167)
  have w := slope_interval (hf := by exact fun (I : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (Arr ↑J ↑I)) (x : NSA.Obj.El ↑J → NSA.Obj.El (fixed ℝ)) (a_1 : Plot x) => Plot.app (Plot.app (Plot.app (legal_angle b J)
                                       (Transfer.Prog.plot_read { ρ : { ρ : (_ : (_ : PUnit.{1}) × Band) × ℝ // 0 < ρ.2 } // ρ.1.1.2.b ≤ ↑2 * ρ.1.1.2.a } (fun
                                       (ρ : { ρ : { ρ : (_ : (_ : PUnit.{1}) × Band) × ℝ // 0 < ρ.2 } // ρ.1.1.2.b ≤ ↑2 * ρ.1.1.2.a }) => Stamp) (fun
                                       (ρ : { ρ : { ρ : (_ : (_ : PUnit.{1}) × Band) × ℝ // 0 < ρ.2 } // ρ.1.1.2.b ≤ ↑2 * ρ.1.1.2.a }) => { toBand := ρ.1.1.1.2, t := ρ.1.1.2, t_pos := Slot.mk._proof_1 ρ, b_le := Slot.mk._proof_2 ρ })
                                       (Transfer.Prog.plot_assumeProof { ρ : (_ : (_ : PUnit.{1}) × Band) × ℝ // 0 < ρ.2 } (fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × Band) × ℝ // 0 < ρ.2 }) => ρ.1.1.2.b ≤ ↑2 * ρ.1.1.2.a)
                                       (Transfer.Prog.plot_assumeProof ((_ : (_ : PUnit.{1}) × Band) × ℝ) (fun (ρ : (_ : (_ : PUnit.{1}) × Band) × ℝ) => 0 < ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Band) (fun
                                       (ρ : (_ : PUnit.{1}) × Band) => ℝ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Band) (fixed Band) Transfer.Prog.empty (Slot.I s)) J) (Transfer.Prog.plot_read
                                       ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ℝ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => max ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun
                                       (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ) (fixed ℝ) Transfer.Prog.empty a) J) a_1))))))) (legal_auto t J)) (legal_auto p J)) (by 
                               (set_option backward.isDefEq.respectTransparency false in
                                let q2 := z.toParams
                                let q3 := q2.toSettings
                                have q4 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                let q7 := Tropic.Step.one q6
                                have q8 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v (Params.d q2)) q3.bar q7) (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))
                                have q9 := Tropic.Step.cmp_link q6 (Scale.v q3.r) q3.bar q7 (And.left q4) (Tropic.Step.cmp_z _ _ _ _ q8)
                                let q10 := Params.slotCap q2
                                let q11 := Params.floorWide q2
                                have q12 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v q3.G) q10) q11) (Scale.v (Params.d q2))) (Scale.v q3.r))
                                  (Scale.v q3.h))
                                have q13 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q12)
                                have q14 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q13)
                                have q15 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => a) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q10)
                                                                      fun h => q10)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q11) fun h => Tropic.Step.cost q6 q11) (Tropic.fork q6 6 (fun h => Scale.v (Params.d q2)) fun h =>
                                                                      Tropic.Step.cost q6 (Scale.v (Params.d q2))))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => q3.bar) fun h => Scale.v q3.h) (Tropic.fork q6 10
                                  (fun h => Tropic.Step.cost q6 (Scale.v q3.h)) fun h => Scale.v q3.G)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q3.G)) fun h => Tropic.Op.sub q6 (Slot.t s) q10)
                                  (Tropic.fork q6 14 (fun h => Slot.t s) fun h => Tropic.Op.sub q6 a (Slot.t s)))) }) 2 (Tropic.Step.cost q6 q10) 11 rfl rfl
                                have q16 := Tropic.Mag.marked _ _ _ _ _ q15 (Tropic.Mag.rightMark _ _ _ _ q14)
                                have q17 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 q7 11 rfl rfl))) _ q16
                                let q18 := Scale.v q3.u
                                have q19 := @Iff.mp _ (¬Tropic.Cmp q6 q18 q10 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                let q20 := Tropic.Step.two q6
                                have q21 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => a) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q10)
                                                                      fun h => q10)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q11) fun h => Tropic.Step.cost q6 q11) (Tropic.fork q6 6 (fun h => Scale.v (Params.d q2)) fun h =>
                                                                      Tropic.Step.cost q6 (Scale.v (Params.d q2))))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => q3.bar) fun h => Scale.v q3.h) (Tropic.fork q6 10
                                  (fun h => Tropic.Step.cost q6 (Scale.v q3.h)) fun h => Scale.v q3.G)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q3.G)) fun h => Tropic.Op.sub q6 (Slot.t s) q10)
                                  (Tropic.fork q6 14 (fun h => Slot.t s) fun h => Tropic.Op.sub q6 a (Slot.t s)))) }) 3 q10 11 rfl rfl
                                have q22 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v q3.G) q10) q11) (Scale.v (Params.d q2))) (Scale.v q3.r))
                                  (Scale.v q3.h))
                                have q23 := Tropic.Mag.weak _ _ _ q20 _ _ q21 _ _ q15 (Tropic.Step.cost_lb q6 q10) (Tropic.Step.cmp_z _ _ _ _ q19) q22
                                have q25 := Tropic.Lin.ofZero _ _ true a _ (@Tropic.Lin.rzPlus q6 _ _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 13 _ 11 rfl rfl) q10 _ q21 _ _ (@Tropic.spot_intro q6 _ 14 _ 11 rfl rfl)
                                  (@Tropic.Op.subRow q6 _ q10)) _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 15 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 14 _ 11 rfl rfl) a _ (@Tropic.spot_intro q6 _ 1 a 11 rfl rfl)
                                  (@Tropic.Op.subRow q6 a _)))
                                have q27 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => a) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q10)
                                                                      fun h => q10)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q11) fun h => Tropic.Step.cost q6 q11) (Tropic.fork q6 6 (fun h => Scale.v (Params.d q2)) fun h =>
                                                                      Tropic.Step.cost q6 (Scale.v (Params.d q2))))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => q3.bar) fun h => Scale.v q3.h) (Tropic.fork q6 10
                                  (fun h => Tropic.Step.cost q6 (Scale.v q3.h)) fun h => Scale.v q3.G)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q3.G)) fun h => Tropic.Op.sub q6 (Slot.t s) q10)
                                  (Tropic.fork q6 14 (fun h => Slot.t s) fun h => Tropic.Op.sub q6 a (Slot.t s)))) }) 13 (Tropic.Op.sub q6 (Slot.t s) q10) 11 rfl rfl
                                have q28 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Slot.t s) q10)) (Tropic.Op.leSub q6 (Slot.t s) q10) (@And.right _ _ (@And.right _ _ sl))
                                have q29 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => a) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q10)
                                                                      fun h => q10)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q11) fun h => Tropic.Step.cost q6 q11) (Tropic.fork q6 6 (fun h => Scale.v (Params.d q2)) fun h =>
                                                                      Tropic.Step.cost q6 (Scale.v (Params.d q2))))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => q3.bar) fun h => Scale.v q3.h) (Tropic.fork q6 10
                                  (fun h => Tropic.Step.cost q6 (Scale.v q3.h)) fun h => Scale.v q3.G)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q3.G)) fun h => Tropic.Op.sub q6 (Slot.t s) q10)
                                  (Tropic.fork q6 14 (fun h => Slot.t s) fun h => Tropic.Op.sub q6 a (Slot.t s)))) }) 15 (Tropic.Op.sub q6 a (Slot.t s)) 11 rfl rfl
                                have q30 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 a (Slot.t s))) (Tropic.Op.leSub q6 a (Slot.t s)) (@And.left _ _ (@And.right _ _ ax))
                                have q31 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 13))) (Tropic.Lin.ofGood _ _ _ a _ _ _ q27 q28) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 15)))
                                  (Tropic.Lin.ofGood _ _ _ a _ _ _ q29 q30)
                                have q33 := fun (q24 : ¬Tropic.Promo q6 true a q10) => have q26 := (Tropic.Lin.plus _ _ _ _ _ q25 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (@Tropic.Lin.ofNotPromo q6 _ a _ q10 _ q21 q24) :);
                                  (Tropic.Lin.finish q6 ({ base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => a) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q10) fun h =>
                                                             q10)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q11) fun h => Tropic.Step.cost q6 q11) (Tropic.fork q6 6 (fun h => Scale.v (Params.d q2)) fun h => Tropic.Step.cost q6 (Scale.v
                                                             (Params.d q2))))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => q3.bar) fun h => Scale.v q3.h) (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q3.h))
                                     fun h => Scale.v q3.G)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q3.G)) fun h => Tropic.Op.sub q6 (Slot.t s) q10) (Tropic.fork q6 14 (fun h => Slot.t s) fun h =>
                                     Tropic.Op.sub q6 a (Slot.t s)))) }) true a true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q6 _ 1 a 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 13)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                     (Nat.pow 11 15)) (Tropic.Pack.spot (Nat.pow 11 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 11 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 15))))) (Tropic.Lin.plus _ _ _ _ _ q26 _ q31) 0 (@Tropic.checked q6 _ _ 11 rfl rfl) (@Iff.mp _ _
                                  (@Tropic.Op.ltNot q6 _ a) (@And.left _ _ ax)) :)
                                have q34 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q33)
                                have q37 := fun (q35 : Tropic.Good q6 false false a) => @Iff.mp (0 < a) (¬Tropic.Good q6 true true a) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) a) (@And.left _ _ ax) (Tropic.Step.of_zero q6 a true q35)
                                have q38 := Tropic.Mag.weak _ _ _ q20 _ _ (@Tropic.spot_intro q6 _ 1 a 11 rfl rfl) _ _ q21 q34 q37 q22
                                have q39 := Tropic.Mag.plus _ _ _ _ q17 _ (Tropic.Mag.plus _ _ _ _ q23 _ q38)
                                have q40 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => a) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q10)
                                                                      fun h => q10)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q11) fun h => Tropic.Step.cost q6 q11) (Tropic.fork q6 6 (fun h => Scale.v (Params.d q2)) fun h =>
                                                                      Tropic.Step.cost q6 (Scale.v (Params.d q2))))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => q3.bar) fun h => Scale.v q3.h) (Tropic.fork q6 10
                                  (fun h => Tropic.Step.cost q6 (Scale.v q3.h)) fun h => Scale.v q3.G)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q3.G)) fun h => Tropic.Op.sub q6 (Slot.t s) q10)
                                  (Tropic.fork q6 14 (fun h => Slot.t s) fun h => Tropic.Op.sub q6 a (Slot.t s)))) }) 0 q7 11 rfl rfl
                                have q41 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => a) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q10)
                                                                      fun h => q10)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q11) fun h => Tropic.Step.cost q6 q11) (Tropic.fork q6 6 (fun h => Scale.v (Params.d q2)) fun h =>
                                                                      Tropic.Step.cost q6 (Scale.v (Params.d q2))))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => q3.bar) fun h => Scale.v q3.h) (Tropic.fork q6 10
                                  (fun h => Tropic.Step.cost q6 (Scale.v q3.h)) fun h => Scale.v q3.G)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q3.G)) fun h => Tropic.Op.sub q6 (Slot.t s) q10)
                                  (Tropic.fork q6 14 (fun h => Slot.t s) fun h => Tropic.Op.sub q6 a (Slot.t s)))) }) 1 a 11 rfl rfl
                                have q42 := Tropic.checked q6 ({ base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => a) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q10)
                                                                   fun h => q10)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q11) fun h => Tropic.Step.cost q6 q11) (Tropic.fork q6 6 (fun h => Scale.v (Params.d q2)) fun h =>
                                                                   Tropic.Step.cost q6 (Scale.v (Params.d q2))))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => q3.bar) fun h => Scale.v q3.h) (Tropic.fork q6 10 (fun h =>
                                  Tropic.Step.cost q6 (Scale.v q3.h)) fun h => Scale.v q3.G)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q3.G)) fun h => Tropic.Op.sub q6 (Slot.t s) q10) (Tropic.fork q6 14
                                  (fun h => Slot.t s) fun h => Tropic.Op.sub q6 a (Slot.t s)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus
                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap
                                  (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))))) 11 rfl rfl
                                have q44 := @Iff.mp _ (¬Tropic.Cmp q6 q10 q11 q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                have q45 := @Iff.mp _ (¬Tropic.Cmp q6 q18 q11 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                have q46 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => a) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q10)
                                                                      fun h => q10)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q11) fun h => Tropic.Step.cost q6 q11) (Tropic.fork q6 6 (fun h => Scale.v (Params.d q2)) fun h =>
                                                                      Tropic.Step.cost q6 (Scale.v (Params.d q2))))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => q3.bar) fun h => Scale.v q3.h) (Tropic.fork q6 10
                                  (fun h => Tropic.Step.cost q6 (Scale.v q3.h)) fun h => Scale.v q3.G)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q3.G)) fun h => Tropic.Op.sub q6 (Slot.t s) q10)
                                  (Tropic.fork q6 14 (fun h => Slot.t s) fun h => Tropic.Op.sub q6 a (Slot.t s)))) }) 4 q11 11 rfl rfl
                                have q47 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => a) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q10)
                                                                      fun h => q10)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q11) fun h => Tropic.Step.cost q6 q11) (Tropic.fork q6 6 (fun h => Scale.v (Params.d q2)) fun h =>
                                                                      Tropic.Step.cost q6 (Scale.v (Params.d q2))))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => q3.bar) fun h => Scale.v q3.h) (Tropic.fork q6 10
                                  (fun h => Tropic.Step.cost q6 (Scale.v q3.h)) fun h => Scale.v q3.G)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q3.G)) fun h => Tropic.Op.sub q6 (Slot.t s) q10)
                                  (Tropic.fork q6 14 (fun h => Slot.t s) fun h => Tropic.Op.sub q6 a (Slot.t s)))) }) 5 (Tropic.Step.cost q6 q11) 11 rfl rfl
                                have q48 := Tropic.Mag.weak _ _ _ q20 _ _ q46 _ _ q47 (Tropic.Step.cost_lb q6 q11) (Tropic.Step.cmp_z _ _ _ _ q45) q22
                                have q49 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ q11 _ (@Tropic.spot_intro q6 _ 5 _ 11 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ q11 (Tropic.Mag.leftMark _ _ _ _ q13))) _ q48
                                have q50 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q40)) _ q49
                                have q51 := Tropic.Mag.forceOut _ _ _ _ _ _ q40 _ _ (@Tropic.spot_intro q6 _ 4 q11 11 rfl rfl) q44 q9 _ q50 (@Tropic.checked q6 _ _ 11 rfl rfl)
                                have q52 := @Iff.mp _ (¬Tropic.Cmp q6 q11 (Scale.v (Params.d q2)) q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                have q53 := @Iff.mp _ (¬Tropic.Cmp q6 q18 (Scale.v (Params.d q2)) q7) (@Iff.refl _) (@And.left _ _ (@Params.gaps_d q2))
                                have q54 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => a) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q10)
                                                                      fun h => q10)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q11) fun h => Tropic.Step.cost q6 q11) (Tropic.fork q6 6 (fun h => Scale.v (Params.d q2)) fun h =>
                                                                      Tropic.Step.cost q6 (Scale.v (Params.d q2))))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => q3.bar) fun h => Scale.v q3.h) (Tropic.fork q6 10
                                  (fun h => Tropic.Step.cost q6 (Scale.v q3.h)) fun h => Scale.v q3.G)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q3.G)) fun h => Tropic.Op.sub q6 (Slot.t s) q10)
                                  (Tropic.fork q6 14 (fun h => Slot.t s) fun h => Tropic.Op.sub q6 a (Slot.t s)))) }) 6 (Scale.v (Params.d q2)) 11 rfl rfl
                                have q55 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => a) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q10)
                                                                      fun h => q10)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q11) fun h => Tropic.Step.cost q6 q11) (Tropic.fork q6 6 (fun h => Scale.v (Params.d q2)) fun h =>
                                                                      Tropic.Step.cost q6 (Scale.v (Params.d q2))))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => q3.bar) fun h => Scale.v q3.h) (Tropic.fork q6 10
                                  (fun h => Tropic.Step.cost q6 (Scale.v q3.h)) fun h => Scale.v q3.G)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q3.G)) fun h => Tropic.Op.sub q6 (Slot.t s) q10)
                                  (Tropic.fork q6 14 (fun h => Slot.t s) fun h => Tropic.Op.sub q6 a (Slot.t s)))) }) 7 (Tropic.Step.cost q6 (Scale.v (Params.d q2))) 11 rfl rfl
                                have q56 := Tropic.Mag.weak _ _ _ q20 _ _ q54 _ _ q55 (Tropic.Step.cost_lb q6 (Scale.v (Params.d q2))) (Tropic.Step.cmp_z _ _ _ _ q53) q22
                                have q57 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ _ _ (@Tropic.spot_intro q6 _ 7 _ 11 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ _ q13)) _ q56
                                have q58 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q40)) _ q57
                                have q59 := Tropic.Mag.forceOut _ _ _ _ _ _ q40 _ _ (@Tropic.spot_intro q6 _ 6 _ 11 rfl rfl) q52 q9 _ q58 (@Tropic.checked q6 _ _ 11 rfl rfl)
                                have q62 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q3.r) (Scale.v q3.h) q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q4))
                                have q63 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => a) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q10)
                                                                      fun h => q10)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q11) fun h => Tropic.Step.cost q6 q11) (Tropic.fork q6 6 (fun h => Scale.v (Params.d q2)) fun h =>
                                                                      Tropic.Step.cost q6 (Scale.v (Params.d q2))))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => q3.bar) fun h => Scale.v q3.h) (Tropic.fork q6 10
                                  (fun h => Tropic.Step.cost q6 (Scale.v q3.h)) fun h => Scale.v q3.G)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q3.G)) fun h => Tropic.Op.sub q6 (Slot.t s) q10)
                                  (Tropic.fork q6 14 (fun h => Slot.t s) fun h => Tropic.Op.sub q6 a (Slot.t s)))) }) 9 (Scale.v q3.h) 11 rfl rfl
                                have q64 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => a) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q10)
                                                                      fun h => q10)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q11) fun h => Tropic.Step.cost q6 q11) (Tropic.fork q6 6 (fun h => Scale.v (Params.d q2)) fun h =>
                                                                      Tropic.Step.cost q6 (Scale.v (Params.d q2))))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => q3.bar) fun h => Scale.v q3.h) (Tropic.fork q6 10
                                  (fun h => Tropic.Step.cost q6 (Scale.v q3.h)) fun h => Scale.v q3.G)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q3.G)) fun h => Tropic.Op.sub q6 (Slot.t s) q10)
                                  (Tropic.fork q6 14 (fun h => Slot.t s) fun h => Tropic.Op.sub q6 a (Slot.t s)))) }) 10 (Tropic.Step.cost q6 (Scale.v q3.h)) 11 rfl rfl
                                have q65 := Tropic.Mag.weak _ _ _ q20 _ _ q63 _ _ q64 (Tropic.Step.cost_lb q6 (Scale.v q3.h)) (Tropic.Step.cmp_z _ _ _ _ q62) q22
                                have q66 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ _ _ (@Tropic.spot_intro q6 _ 10 _ 11 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ _ q12)) _ q65
                                have q67 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q40)) _ q66
                                have q68 := Tropic.Mag.forceOut _ _ _ _ _ _ q40 _ _ (@Tropic.spot_intro q6 _ 9 _ 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ q4))) q9 _ q67 (@Tropic.checked q6 _ _ 11 rfl rfl)
                                have q69 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q3.h) (Scale.v q3.G) q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q4))
                                have q70 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => a) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q10)
                                                                      fun h => q10)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q11) fun h => Tropic.Step.cost q6 q11) (Tropic.fork q6 6 (fun h => Scale.v (Params.d q2)) fun h =>
                                                                      Tropic.Step.cost q6 (Scale.v (Params.d q2))))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => q3.bar) fun h => Scale.v q3.h) (Tropic.fork q6 10
                                  (fun h => Tropic.Step.cost q6 (Scale.v q3.h)) fun h => Scale.v q3.G)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q3.G)) fun h => Tropic.Op.sub q6 (Slot.t s) q10)
                                  (Tropic.fork q6 14 (fun h => Slot.t s) fun h => Tropic.Op.sub q6 a (Slot.t s)))) }) 11 (Scale.v q3.G) 11 rfl rfl
                                have q71 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => a) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q10)
                                                                      fun h => q10)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q11) fun h => Tropic.Step.cost q6 q11) (Tropic.fork q6 6 (fun h => Scale.v (Params.d q2)) fun h =>
                                                                      Tropic.Step.cost q6 (Scale.v (Params.d q2))))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => q3.bar) fun h => Scale.v q3.h) (Tropic.fork q6 10
                                  (fun h => Tropic.Step.cost q6 (Scale.v q3.h)) fun h => Scale.v q3.G)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q3.G)) fun h => Tropic.Op.sub q6 (Slot.t s) q10)
                                  (Tropic.fork q6 14 (fun h => Slot.t s) fun h => Tropic.Op.sub q6 a (Slot.t s)))) }) 12 (Tropic.Step.cost q6 (Scale.v q3.G)) 11 rfl rfl
                                have q72 := Tropic.Mag.weak _ _ _ q20 _ _ q70 _ _ q71 (Tropic.Step.cost_lb q6 (Scale.v q3.G)) (Tropic.Step.cmp_z _ _ _ _ q69) q22
                                have q73 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ _ _ (@Tropic.spot_intro q6 _ 12 _ 11 rfl rfl) (@Tropic.Mag.leftMark q6 _ _ q10 q14)) _ q72
                                have q74 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q40)) _ q73
                                have q75 := Tropic.Mag.forceOut _ _ _ _ _ _ q40 _ _ (@Tropic.spot_intro q6 _ 11 _ 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@And.right _ _ q4))) q9 _ q74 (@Tropic.checked q6 _ _ 11 rfl rfl)
                                have q77 := fun (q1 : ¬Scale.Mod q3.G a) => have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ q40 _ _ q41 q1 q9 _ q39 q42 :); have q60 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q43 q51) q59 :);
                                  have q61 := (Tropic.Mag.joinOut _ _ _ _ q60 (@Tropic.Mag.forceOut q6 _ _ _ q7 _ q40 _ _ (@Tropic.spot_intro q6 _ 8 _ 11 rfl rfl) q8 q9 _ (@Tropic.Mag.weak q6 _ _ _ _ _
                                  (@Tropic.spot_intro q6 _ 8 _ 11 rfl rfl) q7 _ q40 (And.left q4) (Tropic.Step.cmp_z _ _ _ _ q8) (@Tropic.Mag.rightMark q6 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q12))) (@Tropic.checked q6 _ _ 11 rfl rfl)) :);
                                  have q76 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q61 q68) q75 :); (Tropic.Mag.finish _ _ q76 :)
                                exact Classical.byContradiction q77)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                           let q2 := z.toParams
                                                                           let q3 := q2.toSettings
                                                                           have q4 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                           have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                           let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                           let q7 := Tropic.Step.one q6
                                                                           have q8 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v (Params.d q2)) q3.bar q7) (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))
                                                                           have q9 := Tropic.Step.cmp_link q6 (Scale.v q3.r) q3.bar q7 (And.left q4) (Tropic.Step.cmp_z _ _ _ _ q8)
                                                                           let q10 := Params.slotCap q2
                                                                           let q11 := Params.floorWide q2
                                                                           have q12 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v q3.G) q10) q11)
                                                                             (Scale.v (Params.d q2))) (Scale.v q3.r)) (Scale.v q3.h))
                                                                           have q13 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q12)
                                                                           have q14 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q13)
                                                                           have q15 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Slot.t s)
                                                                                                                 fun h => Tropic.Step.cost q6 q10)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q10) fun h => q11) (Tropic.fork q6 5 (fun h =>
                                                                                                                 Tropic.Step.cost q6 q11) fun h => Scale.v (Params.d q2)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6
                                                                             (Scale.v (Params.d q2))) (Tropic.fork q6 8 (fun h => q3.bar) fun h => Scale.v q3.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6
                                                                             (Scale.v q3.h)) fun h => Scale.v q3.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q3.G)) fun h => Tropic.Op.sub q6 (Slot.t s) q10))) }) 2
                                                                             (Tropic.Step.cost q6 q10) 9 rfl rfl
                                                                           have q16 := Tropic.Mag.marked _ _ _ _ _ q15 (Tropic.Mag.rightMark _ _ _ _ q14)
                                                                           have q17 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 q7 9 rfl rfl))) _ q16
                                                                           let q18 := Scale.v q3.u
                                                                           have q19 := @Iff.mp _ (¬Tropic.Cmp q6 q18 q10 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                                           let q20 := Tropic.Step.two q6
                                                                           have q21 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Slot.t s)
                                                                                                                 fun h => Tropic.Step.cost q6 q10)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q10) fun h => q11) (Tropic.fork q6 5 (fun h =>
                                                                                                                 Tropic.Step.cost q6 q11) fun h => Scale.v (Params.d q2)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6
                                                                             (Scale.v (Params.d q2))) (Tropic.fork q6 8 (fun h => q3.bar) fun h => Scale.v q3.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6
                                                                             (Scale.v q3.h)) fun h => Scale.v q3.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q3.G)) fun h => Tropic.Op.sub q6
                                                                             (Slot.t s) q10))) }) 3 q10 9 rfl rfl
                                                                           have q22 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v q3.G) q10) q11)
                                                                             (Scale.v (Params.d q2))) (Scale.v q3.r)) (Scale.v q3.h))
                                                                           have q23 := Tropic.Mag.weak _ _ _ q20 _ _ q21 _ _ q15 (Tropic.Step.cost_lb q6 q10) (Tropic.Step.cmp_z _ _ _ _ q19) q22
                                                                           have q25 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Slot.t s)
                                                                                                                 fun h => Tropic.Step.cost q6 q10)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q10) fun h => q11) (Tropic.fork q6 5 (fun h =>
                                                                                                                 Tropic.Step.cost q6 q11) fun h => Scale.v (Params.d q2)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6
                                                                             (Scale.v (Params.d q2))) (Tropic.fork q6 8 (fun h => q3.bar) fun h => Scale.v q3.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6
                                                                             (Scale.v q3.h)) fun h => Scale.v q3.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q3.G)) fun h => Tropic.Op.sub q6 (Slot.t s) q10))) }) 13
                                                                             (Tropic.Op.sub q6 (Slot.t s) q10) 9 rfl rfl
                                                                           have q26 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Slot.t s) q10)) (Tropic.Op.leSub q6 (Slot.t s) q10) (@And.right _ _ (@And.right _ _ sl))
                                                                           have q30 := fun (q24 : ¬Tropic.Promo q6 true (Slot.t s) q10) => have q27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))
                                                                             (@Tropic.Lin.ofNotPromo q6 _ _ _ q10 _ q21 q24) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 13))) (Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ q25 q26) :);
                                                                             have q28 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 _ _ _ _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 13 _ 9 rfl rfl) q10 _ q21 _ _
                                                                             (@Tropic.spot_intro q6 _ 1 _ 9 rfl rfl) (@Tropic.Op.subRow q6 _ q10))) _ q27 :);
                                                                             (Tropic.Lin.finish q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Slot.t s) fun h =>
                                                                                                        Tropic.Step.cost q6 q10)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q10) fun h => q11) (Tropic.fork q6 5 (fun h =>
                                                                                                        Tropic.Step.cost q6 q11) fun h => Scale.v (Params.d q2)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (Scale.v
                                                                                (Params.d q2))) (Tropic.fork q6 8 (fun h => q3.bar) fun h => Scale.v q3.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q3.h))
                                                                                fun h => Scale.v q3.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q3.G)) fun h => Tropic.Op.sub q6 (Slot.t s) q10))) }) true (Slot.t s) true
                                                                                (Tropic.Pack.spot (Nat.pow 9 1)) (@Tropic.spot_intro q6 _ 1 _ 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 13))
                                                                                (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))
                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 13))))) q28 0 (@Tropic.checked q6 _ _ 9 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 _ _) (@Slot.t_pos s)) :)
                                                                           have q31 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q30)
                                                                           have q33 := Tropic.Op.ltNot q6 (Tropic.Step.zero q6) (Slot.t s)
                                                                           have q35 := fun (q32 : Tropic.Good q6 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q6 true true (Slot.t s)) q33 (Slot.t_pos s)
                                                                             (Tropic.Step.of_zero q6 (Slot.t s) true q32)
                                                                           have q36 := Tropic.Mag.weak _ _ _ q20 _ _ (@Tropic.spot_intro q6 _ 1 _ 9 rfl rfl) _ _ q21 q31 q35 q22
                                                                           have q37 := Tropic.Mag.plus _ _ _ _ q17 _ (Tropic.Mag.plus _ _ _ _ q23 _ q36)
                                                                           have q38 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Slot.t s)
                                                                                                                 fun h => Tropic.Step.cost q6 q10)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q10) fun h => q11) (Tropic.fork q6 5 (fun h =>
                                                                                                                 Tropic.Step.cost q6 q11) fun h => Scale.v (Params.d q2)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6
                                                                             (Scale.v (Params.d q2))) (Tropic.fork q6 8 (fun h => q3.bar) fun h => Scale.v q3.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6
                                                                             (Scale.v q3.h)) fun h => Scale.v q3.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q3.G)) fun h => Tropic.Op.sub q6
                                                                             (Slot.t s) q10))) }) 0 q7 9 rfl rfl
                                                                           have q39 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Slot.t s)
                                                                                                                 fun h => Tropic.Step.cost q6 q10)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q10) fun h => q11) (Tropic.fork q6 5 (fun h =>
                                                                                                                 Tropic.Step.cost q6 q11) fun h => Scale.v (Params.d q2)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6
                                                                             (Scale.v (Params.d q2))) (Tropic.fork q6 8 (fun h => q3.bar) fun h => Scale.v q3.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6
                                                                             (Scale.v q3.h)) fun h => Scale.v q3.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q3.G)) fun h => Tropic.Op.sub q6 (Slot.t s) q10))) }) 1
                                                                             (Slot.t s) 9 rfl rfl
                                                                           have q40 := Tropic.checked q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Slot.t s) fun h =>
                                                                                                              Tropic.Step.cost q6 q10)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q10) fun h => q11) (Tropic.fork q6 5 (fun h =>
                                                                                                              Tropic.Step.cost q6 q11) fun h => Scale.v (Params.d q2)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6
                                                                             (Scale.v (Params.d q2))) (Tropic.fork q6 8 (fun h => q3.bar) fun h => Scale.v q3.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6
                                                                             (Scale.v q3.h)) fun h => Scale.v q3.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q3.G)) fun h => Tropic.Op.sub q6 (Slot.t s) q10))) })
                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                             (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2))
                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                             (Nat.pow 9 1))))))) 9 rfl rfl
                                                                           have q42 := @Iff.mp _ (¬Tropic.Cmp q6 q10 q11 q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                                           have q43 := @Iff.mp _ (¬Tropic.Cmp q6 q18 q11 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                                           have q44 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Slot.t s)
                                                                                                                 fun h => Tropic.Step.cost q6 q10)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q10) fun h => q11) (Tropic.fork q6 5 (fun h =>
                                                                                                                 Tropic.Step.cost q6 q11) fun h => Scale.v (Params.d q2)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6
                                                                             (Scale.v (Params.d q2))) (Tropic.fork q6 8 (fun h => q3.bar) fun h => Scale.v q3.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6
                                                                             (Scale.v q3.h)) fun h => Scale.v q3.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q3.G)) fun h => Tropic.Op.sub q6
                                                                             (Slot.t s) q10))) }) 4 q11 9 rfl rfl
                                                                           have q45 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Slot.t s)
                                                                                                                 fun h => Tropic.Step.cost q6 q10)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q10) fun h => q11) (Tropic.fork q6 5 (fun h =>
                                                                                                                 Tropic.Step.cost q6 q11) fun h => Scale.v (Params.d q2)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6
                                                                             (Scale.v (Params.d q2))) (Tropic.fork q6 8 (fun h => q3.bar) fun h => Scale.v q3.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6
                                                                             (Scale.v q3.h)) fun h => Scale.v q3.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q3.G)) fun h => Tropic.Op.sub q6 (Slot.t s) q10))) }) 5
                                                                             (Tropic.Step.cost q6 q11) 9 rfl rfl
                                                                           have q46 := Tropic.Mag.weak _ _ _ q20 _ _ q44 _ _ q45 (Tropic.Step.cost_lb q6 q11) (Tropic.Step.cmp_z _ _ _ _ q43) q22
                                                                           have q47 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ q11 _ (@Tropic.spot_intro q6 _ 5 _ 9 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ q11
                                                                             (Tropic.Mag.leftMark _ _ _ _ q13))) _ q46
                                                                           have q48 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q38)) _ q47
                                                                           have q49 := Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ (@Tropic.spot_intro q6 _ 4 q11 9 rfl rfl) q42 q9 _ q48 (@Tropic.checked q6 _ _ 9 rfl rfl)
                                                                           have q50 := @Iff.mp _ (¬Tropic.Cmp q6 q11 (Scale.v (Params.d q2)) q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                                           have q51 := @Iff.mp _ (¬Tropic.Cmp q6 q18 (Scale.v (Params.d q2)) q7) (@Iff.refl _) (@And.left _ _ (@Params.gaps_d q2))
                                                                           have q52 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Slot.t s)
                                                                                                                 fun h => Tropic.Step.cost q6 q10)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q10) fun h => q11) (Tropic.fork q6 5 (fun h =>
                                                                                                                 Tropic.Step.cost q6 q11) fun h => Scale.v (Params.d q2)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6
                                                                             (Scale.v (Params.d q2))) (Tropic.fork q6 8 (fun h => q3.bar) fun h => Scale.v q3.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6
                                                                             (Scale.v q3.h)) fun h => Scale.v q3.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q3.G)) fun h => Tropic.Op.sub q6 (Slot.t s) q10))) }) 6 (Scale.v
                                                                             (Params.d q2)) 9 rfl rfl
                                                                           have q53 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Slot.t s)
                                                                                                                 fun h => Tropic.Step.cost q6 q10)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q10) fun h => q11) (Tropic.fork q6 5 (fun h =>
                                                                                                                 Tropic.Step.cost q6 q11) fun h => Scale.v (Params.d q2)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6
                                                                             (Scale.v (Params.d q2))) (Tropic.fork q6 8 (fun h => q3.bar) fun h => Scale.v q3.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6
                                                                             (Scale.v q3.h)) fun h => Scale.v q3.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q3.G)) fun h => Tropic.Op.sub q6 (Slot.t s) q10))) }) 7
                                                                             (Tropic.Step.cost q6 (Scale.v (Params.d q2))) 9 rfl rfl
                                                                           have q54 := Tropic.Mag.weak _ _ _ q20 _ _ q52 _ _ q53 (Tropic.Step.cost_lb q6 (Scale.v (Params.d q2))) (Tropic.Step.cmp_z _ _ _ _ q51) q22
                                                                           have q55 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ _ _ (@Tropic.spot_intro q6 _ 7 _ 9 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ _ q13)) _ q54
                                                                           have q56 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q38)) _ q55
                                                                           have q57 := Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ (@Tropic.spot_intro q6 _ 6 _ 9 rfl rfl) q50 q9 _ q56 (@Tropic.checked q6 _ _ 9 rfl rfl)
                                                                           have q60 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q3.r) (Scale.v q3.h) q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q4))
                                                                           have q61 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Slot.t s)
                                                                                                                 fun h => Tropic.Step.cost q6 q10)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q10) fun h => q11) (Tropic.fork q6 5 (fun h =>
                                                                                                                 Tropic.Step.cost q6 q11) fun h => Scale.v (Params.d q2)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6
                                                                             (Scale.v (Params.d q2))) (Tropic.fork q6 8 (fun h => q3.bar) fun h => Scale.v q3.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6
                                                                             (Scale.v q3.h)) fun h => Scale.v q3.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q3.G)) fun h => Tropic.Op.sub q6 (Slot.t s) q10))) }) 9
                                                                             (Scale.v q3.h) 9 rfl rfl
                                                                           have q62 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Slot.t s)
                                                                                                                 fun h => Tropic.Step.cost q6 q10)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q10) fun h => q11) (Tropic.fork q6 5 (fun h =>
                                                                                                                 Tropic.Step.cost q6 q11) fun h => Scale.v (Params.d q2)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6
                                                                             (Scale.v (Params.d q2))) (Tropic.fork q6 8 (fun h => q3.bar) fun h => Scale.v q3.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6
                                                                             (Scale.v q3.h)) fun h => Scale.v q3.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q3.G)) fun h => Tropic.Op.sub q6 (Slot.t s) q10))) }) 10
                                                                             (Tropic.Step.cost q6 (Scale.v q3.h)) 9 rfl rfl
                                                                           have q63 := Tropic.Mag.weak _ _ _ q20 _ _ q61 _ _ q62 (Tropic.Step.cost_lb q6 (Scale.v q3.h)) (Tropic.Step.cmp_z _ _ _ _ q60) q22
                                                                           have q64 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ _ _ (@Tropic.spot_intro q6 _ 10 _ 9 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ _ q12)) _ q63
                                                                           have q65 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q38)) _ q64
                                                                           have q66 := Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ (@Tropic.spot_intro q6 _ 9 _ 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ q4))) q9 _ q65
                                                                             (@Tropic.checked q6 _ _ 9 rfl rfl)
                                                                           have q67 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q3.h) (Scale.v q3.G) q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q4))
                                                                           have q68 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Slot.t s)
                                                                                                                 fun h => Tropic.Step.cost q6 q10)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q10) fun h => q11) (Tropic.fork q6 5 (fun h =>
                                                                                                                 Tropic.Step.cost q6 q11) fun h => Scale.v (Params.d q2)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6
                                                                             (Scale.v (Params.d q2))) (Tropic.fork q6 8 (fun h => q3.bar) fun h => Scale.v q3.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6
                                                                             (Scale.v q3.h)) fun h => Scale.v q3.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q3.G)) fun h => Tropic.Op.sub q6 (Slot.t s) q10))) }) 11
                                                                             (Scale.v q3.G) 9 rfl rfl
                                                                           have q69 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Slot.t s)
                                                                                                                 fun h => Tropic.Step.cost q6 q10)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q10) fun h => q11) (Tropic.fork q6 5 (fun h =>
                                                                                                                 Tropic.Step.cost q6 q11) fun h => Scale.v (Params.d q2)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6
                                                                             (Scale.v (Params.d q2))) (Tropic.fork q6 8 (fun h => q3.bar) fun h => Scale.v q3.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6
                                                                             (Scale.v q3.h)) fun h => Scale.v q3.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q3.G)) fun h => Tropic.Op.sub q6 (Slot.t s) q10))) }) 12
                                                                             (Tropic.Step.cost q6 (Scale.v q3.G)) 9 rfl rfl
                                                                           have q70 := Tropic.Mag.weak _ _ _ q20 _ _ q68 _ _ q69 (Tropic.Step.cost_lb q6 (Scale.v q3.G)) (Tropic.Step.cmp_z _ _ _ _ q67) q22
                                                                           have q71 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ _ _ (@Tropic.spot_intro q6 _ 12 _ 9 rfl rfl) (@Tropic.Mag.leftMark q6 _ _ q10 q14)) _ q70
                                                                           have q72 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q38)) _ q71
                                                                           have q73 := Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ (@Tropic.spot_intro q6 _ 11 _ 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                                             (@And.right _ _ q4))) q9 _ q72 (@Tropic.checked q6 _ _ 9 rfl rfl)
                                                                           have q75 := fun (q1 : ¬Scale.Mod q3.G (Slot.t s)) => have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ q39 q1 q9 _ q37 q40 :);
                                                                             have q58 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q41 q49) q57 :); have q59 := (Tropic.Mag.joinOut _ _ _ _ q58
                                                                             (@Tropic.Mag.forceOut q6 _ _ _ q7 _ q38 _ _ (@Tropic.spot_intro q6 _ 8 _ 9 rfl rfl) q8 q9 _ (@Tropic.Mag.weak q6 _ _ _ _ _
                                                                             (@Tropic.spot_intro q6 _ 8 _ 9 rfl rfl) q7 _ q38 (And.left q4) (Tropic.Step.cmp_z _ _ _ _ q8) (@Tropic.Mag.rightMark q6 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q12)))
                                                                             (@Tropic.checked q6 _ _ 9 rfl rfl)) :); have q74 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q59 q66) q73 :); (Tropic.Mag.finish _ _ q74 :)
                                                                           exact Classical.byContradiction q75)) ax.2.1
    (fun x => b.angle (g x) t p) (b.amount * z.G.res d) (b.amount * z.G.res c)
    (fun x y i j l => by
      apply le_trans _ (b.layer_gap (pair l) (gl j.le)
        ((gi x).trans (gi y).symm) (pair (j.le.trans l)))
      apply le_of_eq
      rw [gt i,gt (i.trans j.le),mul_assoc,mul_assoc b.amount,mul_assoc b.amount,← mul_sub]
      congr 1
      rw [← Scale.res_mul md (by (set_option backward.isDefEq.respectTransparency false in
                                  let q2 := z.toParams
                                  let q3 := q2.toSettings
                                  let q4 := y - x
                                  have q5 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                  have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                  let q8 := Tropic.Step.one q7
                                  have q9 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v (Params.d q2)) q3.bar q8) (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))
                                  have q10 := Tropic.Step.cmp_link q7 (Scale.v q3.r) q3.bar q8 (And.left q5) (Tropic.Step.cmp_z _ _ _ _ q9)
                                  let q11 := Params.slotCap q2
                                  let q12 := Params.floorWide q2
                                  have q13 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Scale.v q3.G) q11) q12) (Scale.v (Params.d q2))) (Scale.v q3.r))
                                    (Scale.v q3.h))
                                  have q14 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q13)
                                  have q15 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q14)
                                  have q16 := Tropic.spot_intro q7 ({ base := 19, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q4) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q11)
                                                                        (Tropic.fork q7 3 (fun h => q11) fun h => q12))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => Tropic.Step.cost q7 q12) fun h => Scale.v (Params.d q2))
                                                                        (Tropic.fork q7 7 (fun h => Tropic.Step.cost q7 (Scale.v (Params.d q2))) (Tropic.fork q7 8 (fun h => q3.bar) fun h => Scale.v q3.h)))) (Tropic.fork q7 14
                                    (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 (Scale.v q3.h)) fun h => Scale.v q3.G) (Tropic.fork q7 12 (fun h => Tropic.Step.cost q7 (Scale.v q3.G)) (Tropic.fork q7 13 (fun h => x)
                                    fun h => y))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => Tropic.Op.sub q7 (Slot.t s) q11) fun h => Slot.t s) (Tropic.fork q7 17 (fun h => Tropic.Op.sub q7 a x) (Tropic.fork q7 18 (fun h => a)
                                    fun h => Tropic.Op.sub q7 y (Slot.t s))))) }) 2 (Tropic.Step.cost q7 q11) 19 rfl rfl
                                  have q17 := Tropic.Mag.marked _ _ _ _ _ q16 (Tropic.Mag.rightMark _ _ _ _ q15)
                                  have q18 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ (@Tropic.spot_intro q7 _ 0 q8 19 rfl rfl))) _ q17
                                  let q19 := Scale.v q3.u
                                  have q20 := @Iff.mp _ (¬Tropic.Cmp q7 q19 q11 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                  let q21 := Tropic.Step.two q7
                                  have q22 := Tropic.spot_intro q7 ({ base := 19, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q4) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q11)
                                                                        (Tropic.fork q7 3 (fun h => q11) fun h => q12))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => Tropic.Step.cost q7 q12) fun h => Scale.v (Params.d q2))
                                                                        (Tropic.fork q7 7 (fun h => Tropic.Step.cost q7 (Scale.v (Params.d q2))) (Tropic.fork q7 8 (fun h => q3.bar) fun h => Scale.v q3.h)))) (Tropic.fork q7 14
                                    (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 (Scale.v q3.h)) fun h => Scale.v q3.G) (Tropic.fork q7 12 (fun h => Tropic.Step.cost q7 (Scale.v q3.G)) (Tropic.fork q7 13 (fun h => x)
                                    fun h => y))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => Tropic.Op.sub q7 (Slot.t s) q11) fun h => Slot.t s) (Tropic.fork q7 17 (fun h => Tropic.Op.sub q7 a x) (Tropic.fork q7 18 (fun h => a)
                                    fun h => Tropic.Op.sub q7 y (Slot.t s))))) }) 3 q11 19 rfl rfl
                                  have q23 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Scale.v q3.G) q11) q12) (Scale.v (Params.d q2))) (Scale.v q3.r))
                                    (Scale.v q3.h))
                                  have q24 := Tropic.Mag.weak _ _ _ q21 _ _ q22 _ _ q16 (Tropic.Step.cost_lb q7 q11) (Tropic.Step.cmp_z _ _ _ _ q20) q23
                                  have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 _ _ (@Tropic.Lin.radd q7 _ q4 _ (@Tropic.spot_intro q7 _ 1 q4 19 rfl rfl) x _ (@Tropic.spot_intro q7 _ 13 x 19 rfl rfl) y _
                                    (@Tropic.spot_intro q7 _ 14 y 19 rfl rfl) (@Tropic.Op.subRow q7 y x))) _ (@Tropic.Lin.radd q7 _ _ _ (@Tropic.spot_intro q7 _ 15 _ 19 rfl rfl) q11 _ q22 _ _ (@Tropic.spot_intro q7 _ 16 _ 19 rfl rfl)
                                    (@Tropic.Op.subRow q7 _ q11))
                                  have q27 := Tropic.Lin.rzPlus _ _ _ q26 _ (@Tropic.Lin.rzPlus q7 _ _ (@Tropic.Lin.radd q7 _ _ _ (@Tropic.spot_intro q7 _ 17 _ 19 rfl rfl) x _ (@Tropic.spot_intro q7 _ 13 x 19 rfl rfl) a _
                                    (@Tropic.spot_intro q7 _ 18 a 19 rfl rfl) (@Tropic.Op.subRow q7 a x)) _ (@Tropic.Lin.radd q7 _ _ _ (@Tropic.spot_intro q7 _ 19 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 16 _ 19 rfl rfl) y _
                                    (@Tropic.spot_intro q7 _ 14 y 19 rfl rfl) (@Tropic.Op.subRow q7 y _)))
                                  have q28 := Tropic.spot_intro q7 ({ base := 19, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q4) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q11)
                                                                        (Tropic.fork q7 3 (fun h => q11) fun h => q12))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => Tropic.Step.cost q7 q12) fun h => Scale.v (Params.d q2))
                                                                        (Tropic.fork q7 7 (fun h => Tropic.Step.cost q7 (Scale.v (Params.d q2))) (Tropic.fork q7 8 (fun h => q3.bar) fun h => Scale.v q3.h)))) (Tropic.fork q7 14
                                    (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 (Scale.v q3.h)) fun h => Scale.v q3.G) (Tropic.fork q7 12 (fun h => Tropic.Step.cost q7 (Scale.v q3.G)) (Tropic.fork q7 13 (fun h => x)
                                    fun h => y))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => Tropic.Op.sub q7 (Slot.t s) q11) fun h => Slot.t s) (Tropic.fork q7 17 (fun h => Tropic.Op.sub q7 a x) (Tropic.fork q7 18 (fun h => a)
                                    fun h => Tropic.Op.sub q7 y (Slot.t s))))) }) 15 (Tropic.Op.sub q7 (Slot.t s) q11) 19 rfl rfl
                                  have q29 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (Slot.t s) q11)) (Tropic.Op.leSub q7 (Slot.t s) q11) (@And.right _ _ (@And.right _ _ sl))
                                  have q34 := fun (q32 : ¬Tropic.Good q7 true false a) => @Iff.mp (0 < a) (¬Tropic.Good q7 true true a) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) a) (@And.left _ _ ax) (Tropic.Step.sign_cover _ _ q32)
                                  have q35 := Tropic.spot_intro q7 ({ base := 19, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q4) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q11)
                                                                        (Tropic.fork q7 3 (fun h => q11) fun h => q12))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => Tropic.Step.cost q7 q12) fun h => Scale.v (Params.d q2))
                                                                        (Tropic.fork q7 7 (fun h => Tropic.Step.cost q7 (Scale.v (Params.d q2))) (Tropic.fork q7 8 (fun h => q3.bar) fun h => Scale.v q3.h)))) (Tropic.fork q7 14
                                    (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 (Scale.v q3.h)) fun h => Scale.v q3.G) (Tropic.fork q7 12 (fun h => Tropic.Step.cost q7 (Scale.v q3.G)) (Tropic.fork q7 13 (fun h => x)
                                    fun h => y))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => Tropic.Op.sub q7 (Slot.t s) q11) fun h => Slot.t s) (Tropic.fork q7 17 (fun h => Tropic.Op.sub q7 a x) (Tropic.fork q7 18 (fun h => a)
                                    fun h => Tropic.Op.sub q7 y (Slot.t s))))) }) 18 a 19 rfl rfl
                                  have q36 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ q35 (Classical.byContradiction q34)
                                  have q37 := Tropic.spot_intro q7 ({ base := 19, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q4) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q11)
                                                                        (Tropic.fork q7 3 (fun h => q11) fun h => q12))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => Tropic.Step.cost q7 q12) fun h => Scale.v (Params.d q2))
                                                                        (Tropic.fork q7 7 (fun h => Tropic.Step.cost q7 (Scale.v (Params.d q2))) (Tropic.fork q7 8 (fun h => q3.bar) fun h => Scale.v q3.h)))) (Tropic.fork q7 14
                                    (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 (Scale.v q3.h)) fun h => Scale.v q3.G) (Tropic.fork q7 12 (fun h => Tropic.Step.cost q7 (Scale.v q3.G)) (Tropic.fork q7 13 (fun h => x)
                                    fun h => y))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => Tropic.Op.sub q7 (Slot.t s) q11) fun h => Slot.t s) (Tropic.fork q7 17 (fun h => Tropic.Op.sub q7 a x) (Tropic.fork q7 18 (fun h => a)
                                    fun h => Tropic.Op.sub q7 y (Slot.t s))))) }) 17 (Tropic.Op.sub q7 a x) 19 rfl rfl
                                  have q38 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 a x)) (Tropic.Op.leSub q7 a x) i
                                  have q39 := Tropic.spot_intro q7 ({ base := 19, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q4) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q11)
                                                                        (Tropic.fork q7 3 (fun h => q11) fun h => q12))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => Tropic.Step.cost q7 q12) fun h => Scale.v (Params.d q2))
                                                                        (Tropic.fork q7 7 (fun h => Tropic.Step.cost q7 (Scale.v (Params.d q2))) (Tropic.fork q7 8 (fun h => q3.bar) fun h => Scale.v q3.h)))) (Tropic.fork q7 14
                                    (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 (Scale.v q3.h)) fun h => Scale.v q3.G) (Tropic.fork q7 12 (fun h => Tropic.Step.cost q7 (Scale.v q3.G)) (Tropic.fork q7 13 (fun h => x)
                                    fun h => y))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => Tropic.Op.sub q7 (Slot.t s) q11) fun h => Slot.t s) (Tropic.fork q7 17 (fun h => Tropic.Op.sub q7 a x) (Tropic.fork q7 18 (fun h => a)
                                    fun h => Tropic.Op.sub q7 y (Slot.t s))))) }) 19 (Tropic.Op.sub q7 y (Slot.t s)) 19 rfl rfl
                                  have q40 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 y (Slot.t s))) (Tropic.Op.leSub q7 y (Slot.t s)) l
                                  have q41 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 17))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q37 q38) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 19)))
                                    (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q39 q40)
                                  have q42 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 18)) q36 _ q41
                                  have q45 := fun (q43 : Tropic.Good q7 true true q4) => Iff.mp (Tropic.Op.ltNot q7 x y) j (@Iff.mpr _ _ (@Tropic.Op.leSub q7 y x) q43)
                                  have q47 := fun (q25 : ¬Tropic.Promo q7 true q4 q11) => have q30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) (@Tropic.Lin.ofNotPromo q7 _ q4 _ q11 _ q22 q25)
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 15))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q28 q29) :); have q31 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q27) _ q30 :);
                                    (Tropic.Lin.finish q7 ({ base := 19, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q4) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q11)
                                                               (Tropic.fork q7 3 (fun h => q11) fun h => q12))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => Tropic.Step.cost q7 q12) fun h => Scale.v (Params.d q2)) (Tropic.fork q7 7
                                                               (fun h => Tropic.Step.cost q7 (Scale.v (Params.d q2))) (Tropic.fork q7 8 (fun h => q3.bar) fun h => Scale.v q3.h)))) (Tropic.fork q7 14 (Tropic.fork q7 11 (Tropic.fork q7 10
                                       (fun h => Tropic.Step.cost q7 (Scale.v q3.h)) fun h => Scale.v q3.G) (Tropic.fork q7 12 (fun h => Tropic.Step.cost q7 (Scale.v q3.G)) (Tropic.fork q7 13 (fun h => x) fun h => y))) (Tropic.fork q7 16
                                       (Tropic.fork q7 15 (fun h => Tropic.Op.sub q7 (Slot.t s) q11) fun h => Slot.t s) (Tropic.fork q7 17 (fun h => Tropic.Op.sub q7 a x) (Tropic.fork q7 18 (fun h => a) fun h => Tropic.Op.sub q7 y
                                       (Slot.t s))))) }) true q4 true (Tropic.Pack.spot (Nat.pow 19 1)) (@Tropic.spot_intro q7 _ 1 q4 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.spot (Nat.pow 19 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                       (Tropic.Pack.spot (Nat.pow 19 15)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 16))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                       (Nat.pow 19 17)) (Tropic.Pack.spot (Nat.pow 19 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 18)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 19)) (Tropic.Pack.spot
                                       (Nat.pow 19 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 15)))))
                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 18)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 19))))))
                                       (Tropic.Lin.plus _ _ _ _ _ q31 _ q42) 0 (@Tropic.checked q7 _ _ 19 rfl rfl) q45 :)
                                  have q48 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q47)
                                  have q51 := fun (q49 : Tropic.Good q7 false false q4) => have q50 := (@Iff.mpr _ (Tropic.Good q7 true true q4) (Tropic.Op.leSub q7 y x) (Tropic.Step.of_zero q7 q4 true q49) :);
                                    (Iff.mp (Tropic.Op.ltNot q7 x y) j q50 :)
                                  have q52 := Tropic.Mag.weak _ _ _ q21 _ _ (@Tropic.spot_intro q7 _ 1 q4 19 rfl rfl) _ _ q22 q48 q51 q23
                                  have q53 := Tropic.Mag.plus _ _ _ _ q18 _ (Tropic.Mag.plus _ _ _ _ q24 _ q52)
                                  have q54 := Tropic.spot_intro q7 ({ base := 19, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q4) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q11)
                                                                        (Tropic.fork q7 3 (fun h => q11) fun h => q12))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => Tropic.Step.cost q7 q12) fun h => Scale.v (Params.d q2))
                                                                        (Tropic.fork q7 7 (fun h => Tropic.Step.cost q7 (Scale.v (Params.d q2))) (Tropic.fork q7 8 (fun h => q3.bar) fun h => Scale.v q3.h)))) (Tropic.fork q7 14
                                    (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 (Scale.v q3.h)) fun h => Scale.v q3.G) (Tropic.fork q7 12 (fun h => Tropic.Step.cost q7 (Scale.v q3.G)) (Tropic.fork q7 13 (fun h => x)
                                    fun h => y))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => Tropic.Op.sub q7 (Slot.t s) q11) fun h => Slot.t s) (Tropic.fork q7 17 (fun h => Tropic.Op.sub q7 a x) (Tropic.fork q7 18 (fun h => a)
                                    fun h => Tropic.Op.sub q7 y (Slot.t s))))) }) 0 q8 19 rfl rfl
                                  have q55 := Tropic.spot_intro q7 ({ base := 19, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q4) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q11)
                                                                        (Tropic.fork q7 3 (fun h => q11) fun h => q12))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => Tropic.Step.cost q7 q12) fun h => Scale.v (Params.d q2))
                                                                        (Tropic.fork q7 7 (fun h => Tropic.Step.cost q7 (Scale.v (Params.d q2))) (Tropic.fork q7 8 (fun h => q3.bar) fun h => Scale.v q3.h)))) (Tropic.fork q7 14
                                    (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 (Scale.v q3.h)) fun h => Scale.v q3.G) (Tropic.fork q7 12 (fun h => Tropic.Step.cost q7 (Scale.v q3.G)) (Tropic.fork q7 13 (fun h => x)
                                    fun h => y))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => Tropic.Op.sub q7 (Slot.t s) q11) fun h => Slot.t s) (Tropic.fork q7 17 (fun h => Tropic.Op.sub q7 a x) (Tropic.fork q7 18 (fun h => a)
                                    fun h => Tropic.Op.sub q7 y (Slot.t s))))) }) 1 q4 19 rfl rfl
                                  have q56 := Tropic.checked q7 ({ base := 19, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q4) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q11)
                                                                     (Tropic.fork q7 3 (fun h => q11) fun h => q12))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => Tropic.Step.cost q7 q12) fun h => Scale.v (Params.d q2)) (Tropic.fork q7 7
                                                                     (fun h => Tropic.Step.cost q7 (Scale.v (Params.d q2))) (Tropic.fork q7 8 (fun h => q3.bar) fun h => Scale.v q3.h)))) (Tropic.fork q7 14 (Tropic.fork q7 11
                                    (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 (Scale.v q3.h)) fun h => Scale.v q3.G) (Tropic.fork q7 12 (fun h => Tropic.Step.cost q7 (Scale.v q3.G)) (Tropic.fork q7 13 (fun h => x) fun h => y)))
                                    (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => Tropic.Op.sub q7 (Slot.t s) q11) fun h => Slot.t s) (Tropic.fork q7 17 (fun h => Tropic.Op.sub q7 a x) (Tropic.fork q7 18 (fun h => a) fun h =>
                                    Tropic.Op.sub q7 y (Slot.t s))))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 19 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))))) 19 rfl rfl
                                  have q58 := @Iff.mp _ (¬Tropic.Cmp q7 q11 q12 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                  have q59 := @Iff.mp _ (¬Tropic.Cmp q7 q19 q12 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                  have q60 := Tropic.spot_intro q7 ({ base := 19, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q4) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q11)
                                                                        (Tropic.fork q7 3 (fun h => q11) fun h => q12))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => Tropic.Step.cost q7 q12) fun h => Scale.v (Params.d q2))
                                                                        (Tropic.fork q7 7 (fun h => Tropic.Step.cost q7 (Scale.v (Params.d q2))) (Tropic.fork q7 8 (fun h => q3.bar) fun h => Scale.v q3.h)))) (Tropic.fork q7 14
                                    (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 (Scale.v q3.h)) fun h => Scale.v q3.G) (Tropic.fork q7 12 (fun h => Tropic.Step.cost q7 (Scale.v q3.G)) (Tropic.fork q7 13 (fun h => x)
                                    fun h => y))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => Tropic.Op.sub q7 (Slot.t s) q11) fun h => Slot.t s) (Tropic.fork q7 17 (fun h => Tropic.Op.sub q7 a x) (Tropic.fork q7 18 (fun h => a)
                                    fun h => Tropic.Op.sub q7 y (Slot.t s))))) }) 4 q12 19 rfl rfl
                                  have q61 := Tropic.spot_intro q7 ({ base := 19, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q4) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q11)
                                                                        (Tropic.fork q7 3 (fun h => q11) fun h => q12))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => Tropic.Step.cost q7 q12) fun h => Scale.v (Params.d q2))
                                                                        (Tropic.fork q7 7 (fun h => Tropic.Step.cost q7 (Scale.v (Params.d q2))) (Tropic.fork q7 8 (fun h => q3.bar) fun h => Scale.v q3.h)))) (Tropic.fork q7 14
                                    (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 (Scale.v q3.h)) fun h => Scale.v q3.G) (Tropic.fork q7 12 (fun h => Tropic.Step.cost q7 (Scale.v q3.G)) (Tropic.fork q7 13 (fun h => x)
                                    fun h => y))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => Tropic.Op.sub q7 (Slot.t s) q11) fun h => Slot.t s) (Tropic.fork q7 17 (fun h => Tropic.Op.sub q7 a x) (Tropic.fork q7 18 (fun h => a)
                                    fun h => Tropic.Op.sub q7 y (Slot.t s))))) }) 5 (Tropic.Step.cost q7 q12) 19 rfl rfl
                                  have q62 := Tropic.Mag.weak _ _ _ q21 _ _ q60 _ _ q61 (Tropic.Step.cost_lb q7 q12) (Tropic.Step.cmp_z _ _ _ _ q59) q23
                                  have q63 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 _ _ q12 _ (@Tropic.spot_intro q7 _ 5 _ 19 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ q12 (Tropic.Mag.leftMark _ _ _ _ q14))) _ q62
                                  have q64 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q54)) _ q63
                                  have q65 := Tropic.Mag.forceOut _ _ _ _ _ _ q54 _ _ (@Tropic.spot_intro q7 _ 4 q12 19 rfl rfl) q58 q10 _ q64 (@Tropic.checked q7 _ _ 19 rfl rfl)
                                  have q66 := @Iff.mp _ (¬Tropic.Cmp q7 q12 (Scale.v (Params.d q2)) q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                  have q67 := @Iff.mp _ (¬Tropic.Cmp q7 q19 (Scale.v (Params.d q2)) q8) (@Iff.refl _) (@And.left _ _ (@Params.gaps_d q2))
                                  have q68 := Tropic.spot_intro q7 ({ base := 19, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q4) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q11)
                                                                        (Tropic.fork q7 3 (fun h => q11) fun h => q12))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => Tropic.Step.cost q7 q12) fun h => Scale.v (Params.d q2))
                                                                        (Tropic.fork q7 7 (fun h => Tropic.Step.cost q7 (Scale.v (Params.d q2))) (Tropic.fork q7 8 (fun h => q3.bar) fun h => Scale.v q3.h)))) (Tropic.fork q7 14
                                    (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 (Scale.v q3.h)) fun h => Scale.v q3.G) (Tropic.fork q7 12 (fun h => Tropic.Step.cost q7 (Scale.v q3.G)) (Tropic.fork q7 13 (fun h => x)
                                    fun h => y))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => Tropic.Op.sub q7 (Slot.t s) q11) fun h => Slot.t s) (Tropic.fork q7 17 (fun h => Tropic.Op.sub q7 a x) (Tropic.fork q7 18 (fun h => a)
                                    fun h => Tropic.Op.sub q7 y (Slot.t s))))) }) 6 (Scale.v (Params.d q2)) 19 rfl rfl
                                  have q69 := Tropic.spot_intro q7 ({ base := 19, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q4) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q11)
                                                                        (Tropic.fork q7 3 (fun h => q11) fun h => q12))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => Tropic.Step.cost q7 q12) fun h => Scale.v (Params.d q2))
                                                                        (Tropic.fork q7 7 (fun h => Tropic.Step.cost q7 (Scale.v (Params.d q2))) (Tropic.fork q7 8 (fun h => q3.bar) fun h => Scale.v q3.h)))) (Tropic.fork q7 14
                                    (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 (Scale.v q3.h)) fun h => Scale.v q3.G) (Tropic.fork q7 12 (fun h => Tropic.Step.cost q7 (Scale.v q3.G)) (Tropic.fork q7 13 (fun h => x)
                                    fun h => y))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => Tropic.Op.sub q7 (Slot.t s) q11) fun h => Slot.t s) (Tropic.fork q7 17 (fun h => Tropic.Op.sub q7 a x) (Tropic.fork q7 18 (fun h => a)
                                    fun h => Tropic.Op.sub q7 y (Slot.t s))))) }) 7 (Tropic.Step.cost q7 (Scale.v (Params.d q2))) 19 rfl rfl
                                  have q70 := Tropic.Mag.weak _ _ _ q21 _ _ q68 _ _ q69 (Tropic.Step.cost_lb q7 (Scale.v (Params.d q2))) (Tropic.Step.cmp_z _ _ _ _ q67) q23
                                  have q71 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 _ _ _ _ (@Tropic.spot_intro q7 _ 7 _ 19 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ _ q14)) _ q70
                                  have q72 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q54)) _ q71
                                  have q73 := Tropic.Mag.forceOut _ _ _ _ _ _ q54 _ _ (@Tropic.spot_intro q7 _ 6 _ 19 rfl rfl) q66 q10 _ q72 (@Tropic.checked q7 _ _ 19 rfl rfl)
                                  have q76 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q3.r) (Scale.v q3.h) q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q5))
                                  have q77 := Tropic.spot_intro q7 ({ base := 19, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q4) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q11)
                                                                        (Tropic.fork q7 3 (fun h => q11) fun h => q12))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => Tropic.Step.cost q7 q12) fun h => Scale.v (Params.d q2))
                                                                        (Tropic.fork q7 7 (fun h => Tropic.Step.cost q7 (Scale.v (Params.d q2))) (Tropic.fork q7 8 (fun h => q3.bar) fun h => Scale.v q3.h)))) (Tropic.fork q7 14
                                    (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 (Scale.v q3.h)) fun h => Scale.v q3.G) (Tropic.fork q7 12 (fun h => Tropic.Step.cost q7 (Scale.v q3.G)) (Tropic.fork q7 13 (fun h => x)
                                    fun h => y))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => Tropic.Op.sub q7 (Slot.t s) q11) fun h => Slot.t s) (Tropic.fork q7 17 (fun h => Tropic.Op.sub q7 a x) (Tropic.fork q7 18 (fun h => a)
                                    fun h => Tropic.Op.sub q7 y (Slot.t s))))) }) 9 (Scale.v q3.h) 19 rfl rfl
                                  have q78 := Tropic.spot_intro q7 ({ base := 19, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q4) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q11)
                                                                        (Tropic.fork q7 3 (fun h => q11) fun h => q12))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => Tropic.Step.cost q7 q12) fun h => Scale.v (Params.d q2))
                                                                        (Tropic.fork q7 7 (fun h => Tropic.Step.cost q7 (Scale.v (Params.d q2))) (Tropic.fork q7 8 (fun h => q3.bar) fun h => Scale.v q3.h)))) (Tropic.fork q7 14
                                    (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 (Scale.v q3.h)) fun h => Scale.v q3.G) (Tropic.fork q7 12 (fun h => Tropic.Step.cost q7 (Scale.v q3.G)) (Tropic.fork q7 13 (fun h => x)
                                    fun h => y))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => Tropic.Op.sub q7 (Slot.t s) q11) fun h => Slot.t s) (Tropic.fork q7 17 (fun h => Tropic.Op.sub q7 a x) (Tropic.fork q7 18 (fun h => a)
                                    fun h => Tropic.Op.sub q7 y (Slot.t s))))) }) 10 (Tropic.Step.cost q7 (Scale.v q3.h)) 19 rfl rfl
                                  have q79 := Tropic.Mag.weak _ _ _ q21 _ _ q77 _ _ q78 (Tropic.Step.cost_lb q7 (Scale.v q3.h)) (Tropic.Step.cmp_z _ _ _ _ q76) q23
                                  have q80 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 _ _ _ _ (@Tropic.spot_intro q7 _ 10 _ 19 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ _ q13)) _ q79
                                  have q81 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q54)) _ q80
                                  have q82 := Tropic.Mag.forceOut _ _ _ _ _ _ q54 _ _ (@Tropic.spot_intro q7 _ 9 _ 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ q5))) q10 _ q81 (@Tropic.checked q7 _ _ 19 rfl rfl)
                                  have q83 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q3.h) (Scale.v q3.G) q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q5))
                                  have q84 := Tropic.spot_intro q7 ({ base := 19, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q4) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q11)
                                                                        (Tropic.fork q7 3 (fun h => q11) fun h => q12))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => Tropic.Step.cost q7 q12) fun h => Scale.v (Params.d q2))
                                                                        (Tropic.fork q7 7 (fun h => Tropic.Step.cost q7 (Scale.v (Params.d q2))) (Tropic.fork q7 8 (fun h => q3.bar) fun h => Scale.v q3.h)))) (Tropic.fork q7 14
                                    (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 (Scale.v q3.h)) fun h => Scale.v q3.G) (Tropic.fork q7 12 (fun h => Tropic.Step.cost q7 (Scale.v q3.G)) (Tropic.fork q7 13 (fun h => x)
                                    fun h => y))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => Tropic.Op.sub q7 (Slot.t s) q11) fun h => Slot.t s) (Tropic.fork q7 17 (fun h => Tropic.Op.sub q7 a x) (Tropic.fork q7 18 (fun h => a)
                                    fun h => Tropic.Op.sub q7 y (Slot.t s))))) }) 11 (Scale.v q3.G) 19 rfl rfl
                                  have q85 := Tropic.spot_intro q7 ({ base := 19, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q4) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q11)
                                                                        (Tropic.fork q7 3 (fun h => q11) fun h => q12))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => Tropic.Step.cost q7 q12) fun h => Scale.v (Params.d q2))
                                                                        (Tropic.fork q7 7 (fun h => Tropic.Step.cost q7 (Scale.v (Params.d q2))) (Tropic.fork q7 8 (fun h => q3.bar) fun h => Scale.v q3.h)))) (Tropic.fork q7 14
                                    (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 (Scale.v q3.h)) fun h => Scale.v q3.G) (Tropic.fork q7 12 (fun h => Tropic.Step.cost q7 (Scale.v q3.G)) (Tropic.fork q7 13 (fun h => x)
                                    fun h => y))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => Tropic.Op.sub q7 (Slot.t s) q11) fun h => Slot.t s) (Tropic.fork q7 17 (fun h => Tropic.Op.sub q7 a x) (Tropic.fork q7 18 (fun h => a)
                                    fun h => Tropic.Op.sub q7 y (Slot.t s))))) }) 12 (Tropic.Step.cost q7 (Scale.v q3.G)) 19 rfl rfl
                                  have q86 := Tropic.Mag.weak _ _ _ q21 _ _ q84 _ _ q85 (Tropic.Step.cost_lb q7 (Scale.v q3.G)) (Tropic.Step.cmp_z _ _ _ _ q83) q23
                                  have q87 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 _ _ _ _ (@Tropic.spot_intro q7 _ 12 _ 19 rfl rfl) (@Tropic.Mag.leftMark q7 _ _ q11 q15)) _ q86
                                  have q88 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q54)) _ q87
                                  have q89 := Tropic.Mag.forceOut _ _ _ _ _ _ q54 _ _ (@Tropic.spot_intro q7 _ 11 _ 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@And.right _ _ q5))) q10 _ q88 (@Tropic.checked q7 _ _ 19 rfl rfl)
                                  have q91 := fun (q1 : ¬Scale.Mod q3.G q4) => have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _ q54 _ _ q55 q1 q10 _ q53 q56 :); have q74 := (Tropic.Mag.joinOut _ _ _ _
                                    (Tropic.Mag.joinOut _ _ _ _ q57 q65) q73 :); have q75 := (Tropic.Mag.joinOut _ _ _ _ q74 (@Tropic.Mag.forceOut q7 _ _ _ q8 _ q54 _ _ (@Tropic.spot_intro q7 _ 8 _ 19 rfl rfl) q9 q10 _
                                    (@Tropic.Mag.weak q7 _ _ _ _ _ (@Tropic.spot_intro q7 _ 8 _ 19 rfl rfl) q8 _ q54 (And.left q5) (Tropic.Step.cmp_z _ _ _ _ q9) (@Tropic.Mag.rightMark q7 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q13)))
                                    (@Tropic.checked q7 _ _ 19 rfl rfl)) :); have q90 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q75 q82) q89 :); (Tropic.Mag.finish _ _ q90 :)
                                  exact Classical.byContradiction q91)),← Scale.res_mul mc (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                let q2 := z.toParams
                                                                                                let q3 := q2.toSettings
                                                                                                let q4 := q3.G
                                                                                                let q5 := y - x
                                                                                                have q6 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                                                have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                                                                                let q9 := Scale.v (Params.d q2)
                                                                                                let q10 := Tropic.Step.one q8
                                                                                                have q11 := @Iff.mp _ (¬Tropic.Cmp q8 q9 q3.bar q10) (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))
                                                                                                let q12 := Scale.v q3.r
                                                                                                have q13 := Tropic.Step.cmp_link q8 q12 q3.bar q10 (And.left q6) (Tropic.Step.cmp_z _ _ _ _ q11)
                                                                                                have q16 := fun (q14 : Tropic.Good q8 false false q5) => have q15 := (@Iff.mpr _ (Tropic.Good q8 true true q5) (Tropic.Op.leSub q8 y x)
                                                                                                  (Tropic.Step.of_zero q8 q5 true q14) :); (Iff.mp (Tropic.Op.ltNot q8 x y) j q15 :)
                                                                                                let q17 := Params.slotCap q2
                                                                                                let q18 := Params.floorWide q2
                                                                                                have q19 := Tropic.spot_intro q8 (({ base := 19, env := Tropic.fork q8 9 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10)
                                                                                                                                       fun h => q5 ^ 2) (Tropic.fork q8 2 (fun h => q5) (Tropic.fork q8 3 (fun h => Tropic.Step.cost q8 q17)
                                                                                                                                       fun h => q17))) (Tropic.fork q8 6 (Tropic.fork q8 5 (fun h => q18) fun h => Tropic.Step.cost q8 q18)
                                                                                                                                       (Tropic.fork q8 7 (fun h => q9) (Tropic.fork q8 8 (fun h => Tropic.Step.cost q8 q9) fun h => q3.bar))))
                                                                                                                                       (Tropic.fork q8 14 (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => Scale.v q3.h) fun h =>
                                                                                                  Tropic.Step.cost q8 (Scale.v q3.h)) (Tropic.fork q8 12 (fun h => Scale.v q4) (Tropic.fork q8 13 (fun h => Tropic.Step.cost q8 (Scale.v q4))
                                                                                                  fun h => x))) (Tropic.fork q8 17 (Tropic.fork q8 15 (fun h => y) (Tropic.fork q8 16 (fun h => Tropic.Op.sub q8 (Slot.t s) q17) fun h =>
                                                                                                  Slot.t s)) (Tropic.fork q8 18 (fun h => Tropic.Op.sub q8 a x) (Tropic.fork q8 19 (fun h => a) fun h => Tropic.Op.sub q8 y
                                                                                                  (Slot.t s))))) } : (Tropic.Basis q8)) :) 2 q5 19 rfl rfl
                                                                                                have q20 := Tropic.spot_intro q8 (({ base := 19, env := Tropic.fork q8 9 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10)
                                                                                                                                       fun h => q5 ^ 2) (Tropic.fork q8 2 (fun h => q5) (Tropic.fork q8 3 (fun h => Tropic.Step.cost q8 q17)
                                                                                                                                       fun h => q17))) (Tropic.fork q8 6 (Tropic.fork q8 5 (fun h => q18) fun h => Tropic.Step.cost q8 q18)
                                                                                                                                       (Tropic.fork q8 7 (fun h => q9) (Tropic.fork q8 8 (fun h => Tropic.Step.cost q8 q9) fun h => q3.bar))))
                                                                                                                                       (Tropic.fork q8 14 (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => Scale.v q3.h) fun h =>
                                                                                                  Tropic.Step.cost q8 (Scale.v q3.h)) (Tropic.fork q8 12 (fun h => Scale.v q4) (Tropic.fork q8 13 (fun h => Tropic.Step.cost q8 (Scale.v q4))
                                                                                                  fun h => x))) (Tropic.fork q8 17 (Tropic.fork q8 15 (fun h => y) (Tropic.fork q8 16 (fun h => Tropic.Op.sub q8 (Slot.t s) q17) fun h =>
                                                                                                  Slot.t s)) (Tropic.fork q8 18 (fun h => Tropic.Op.sub q8 a x) (Tropic.fork q8 19 (fun h => a) fun h => Tropic.Op.sub q8 y
                                                                                                  (Slot.t s))))) } : (Tropic.Basis q8)) :) 1 (q5 ^ 2 :) 19 rfl rfl
                                                                                                have q21 := Tropic.Mag.ofPow _ _ _ _ q19 _ _ q20 _ (@Eq.refl (NSA.Obj.El (fixed ℝ)) (q5 ^ 2 :)) q16
                                                                                                have q22 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8
                                                                                                  (Scale.v q4) q17) q18) q9) q12) (Scale.v q3.h)) _ q21
                                                                                                have q23 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _ (@Tropic.spot_intro q8 _ 0 q10 19 rfl rfl))) _ q22
                                                                                                have q24 := Tropic.Mag.rootMark q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8
                                                                                                  (Scale.v q4) q17) q18) q9) q12) (Scale.v q3.h))
                                                                                                have q25 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q24)
                                                                                                have q26 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q25)
                                                                                                have q27 := Tropic.spot_intro q8 (({ base := 19, env := Tropic.fork q8 9 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10)
                                                                                                                                       fun h => q5 ^ 2) (Tropic.fork q8 2 (fun h => q5) (Tropic.fork q8 3 (fun h => Tropic.Step.cost q8 q17)
                                                                                                                                       fun h => q17))) (Tropic.fork q8 6 (Tropic.fork q8 5 (fun h => q18) fun h => Tropic.Step.cost q8 q18)
                                                                                                                                       (Tropic.fork q8 7 (fun h => q9) (Tropic.fork q8 8 (fun h => Tropic.Step.cost q8 q9) fun h => q3.bar))))
                                                                                                                                       (Tropic.fork q8 14 (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => Scale.v q3.h) fun h =>
                                                                                                  Tropic.Step.cost q8 (Scale.v q3.h)) (Tropic.fork q8 12 (fun h => Scale.v q4) (Tropic.fork q8 13 (fun h => Tropic.Step.cost q8 (Scale.v q4))
                                                                                                  fun h => x))) (Tropic.fork q8 17 (Tropic.fork q8 15 (fun h => y) (Tropic.fork q8 16 (fun h => Tropic.Op.sub q8 (Slot.t s) q17) fun h =>
                                                                                                  Slot.t s)) (Tropic.fork q8 18 (fun h => Tropic.Op.sub q8 a x) (Tropic.fork q8 19 (fun h => a) fun h => Tropic.Op.sub q8 y
                                                                                                  (Slot.t s))))) } : (Tropic.Basis q8)) :) 3 (Tropic.Step.cost q8 q17) 19 rfl rfl
                                                                                                have q28 := Tropic.Mag.marked _ _ _ _ _ q27 (Tropic.Mag.rightMark _ _ _ _ q26)
                                                                                                let q29 := Scale.v q3.u
                                                                                                have q30 := @Iff.mp _ (¬Tropic.Cmp q8 q29 q17 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                                                                let q31 := Tropic.Step.two q8
                                                                                                have q32 := Tropic.spot_intro q8 (({ base := 19, env := Tropic.fork q8 9 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10)
                                                                                                                                       fun h => q5 ^ 2) (Tropic.fork q8 2 (fun h => q5) (Tropic.fork q8 3 (fun h => Tropic.Step.cost q8 q17)
                                                                                                                                       fun h => q17))) (Tropic.fork q8 6 (Tropic.fork q8 5 (fun h => q18) fun h => Tropic.Step.cost q8 q18)
                                                                                                                                       (Tropic.fork q8 7 (fun h => q9) (Tropic.fork q8 8 (fun h => Tropic.Step.cost q8 q9) fun h => q3.bar))))
                                                                                                                                       (Tropic.fork q8 14 (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => Scale.v q3.h) fun h =>
                                                                                                  Tropic.Step.cost q8 (Scale.v q3.h)) (Tropic.fork q8 12 (fun h => Scale.v q4) (Tropic.fork q8 13 (fun h => Tropic.Step.cost q8 (Scale.v q4))
                                                                                                  fun h => x))) (Tropic.fork q8 17 (Tropic.fork q8 15 (fun h => y) (Tropic.fork q8 16 (fun h => Tropic.Op.sub q8 (Slot.t s) q17) fun h =>
                                                                                                  Slot.t s)) (Tropic.fork q8 18 (fun h => Tropic.Op.sub q8 a x) (Tropic.fork q8 19 (fun h => a) fun h => Tropic.Op.sub q8 y
                                                                                                  (Slot.t s))))) } : (Tropic.Basis q8)) :) 4 q17 19 rfl rfl
                                                                                                have q33 := Tropic.Mag.twoMark q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8
                                                                                                  (Scale.v q4) q17) q18) q9) q12) (Scale.v q3.h))
                                                                                                have q34 := Tropic.Mag.weak _ _ _ q31 _ _ q32 _ _ q27 (Tropic.Step.cost_lb q8 q17) (Tropic.Step.cmp_z _ _ _ _ q30) q33
                                                                                                have q36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 _ _ (@Tropic.Lin.radd q8 _ q5 _ q19 x _ (@Tropic.spot_intro q8 _ 14 x 19 rfl rfl) y _
                                                                                                  (@Tropic.spot_intro q8 _ 15 y 19 rfl rfl) (@Tropic.Op.subRow q8 y x))) _ (@Tropic.Lin.radd q8 _ _ _
                                                                                                  (@Tropic.spot_intro q8 _ 16 _ 19 rfl rfl) q17 _ q32 _ _ (@Tropic.spot_intro q8 _ 17 _ 19 rfl rfl) (@Tropic.Op.subRow q8 _ q17))
                                                                                                have q37 := Tropic.Lin.rzPlus _ _ _ q36 _ (@Tropic.Lin.rzPlus q8 _ _ (@Tropic.Lin.radd q8 _ _ _ (@Tropic.spot_intro q8 _ 18 _ 19 rfl rfl) x _
                                                                                                  (@Tropic.spot_intro q8 _ 14 x 19 rfl rfl) a _ (@Tropic.spot_intro q8 _ 19 a 19 rfl rfl) (@Tropic.Op.subRow q8 a x)) _
                                                                                                  (@Tropic.Lin.radd q8 _ _ _ (@Tropic.spot_intro q8 _ 20 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q8 _ 17 _ 19 rfl rfl) y _
                                                                                                  (@Tropic.spot_intro q8 _ 15 y 19 rfl rfl) (@Tropic.Op.subRow q8 y _)))
                                                                                                have q38 := Tropic.spot_intro q8 (({ base := 19, env := Tropic.fork q8 9 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10)
                                                                                                                                       fun h => q5 ^ 2) (Tropic.fork q8 2 (fun h => q5) (Tropic.fork q8 3 (fun h => Tropic.Step.cost q8 q17)
                                                                                                                                       fun h => q17))) (Tropic.fork q8 6 (Tropic.fork q8 5 (fun h => q18) fun h => Tropic.Step.cost q8 q18)
                                                                                                                                       (Tropic.fork q8 7 (fun h => q9) (Tropic.fork q8 8 (fun h => Tropic.Step.cost q8 q9) fun h => q3.bar))))
                                                                                                                                       (Tropic.fork q8 14 (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => Scale.v q3.h) fun h =>
                                                                                                  Tropic.Step.cost q8 (Scale.v q3.h)) (Tropic.fork q8 12 (fun h => Scale.v q4) (Tropic.fork q8 13 (fun h => Tropic.Step.cost q8 (Scale.v q4))
                                                                                                  fun h => x))) (Tropic.fork q8 17 (Tropic.fork q8 15 (fun h => y) (Tropic.fork q8 16 (fun h => Tropic.Op.sub q8 (Slot.t s) q17) fun h =>
                                                                                                  Slot.t s)) (Tropic.fork q8 18 (fun h => Tropic.Op.sub q8 a x) (Tropic.fork q8 19 (fun h => a) fun h => Tropic.Op.sub q8 y
                                                                                                  (Slot.t s))))) } : (Tropic.Basis q8)) :) 16 (Tropic.Op.sub q8 (Slot.t s) q17) 19 rfl rfl
                                                                                                have q39 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 (Slot.t s) q17)) (Tropic.Op.leSub q8 (Slot.t s) q17) (@And.right _ _
                                                                                                  (@And.right _ _ sl))
                                                                                                have q44 := fun (q42 : ¬Tropic.Good q8 true false a) => @Iff.mp (0 < a) (¬Tropic.Good q8 true true a) (Tropic.Op.ltNot q8
                                                                                                  (Tropic.Step.zero q8) a) (@And.left _ _ ax) (Tropic.Step.sign_cover _ _ q42)
                                                                                                have q45 := Tropic.spot_intro q8 (({ base := 19, env := Tropic.fork q8 9 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10)
                                                                                                                                       fun h => q5 ^ 2) (Tropic.fork q8 2 (fun h => q5) (Tropic.fork q8 3 (fun h => Tropic.Step.cost q8 q17)
                                                                                                                                       fun h => q17))) (Tropic.fork q8 6 (Tropic.fork q8 5 (fun h => q18) fun h => Tropic.Step.cost q8 q18)
                                                                                                                                       (Tropic.fork q8 7 (fun h => q9) (Tropic.fork q8 8 (fun h => Tropic.Step.cost q8 q9) fun h => q3.bar))))
                                                                                                                                       (Tropic.fork q8 14 (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => Scale.v q3.h) fun h =>
                                                                                                  Tropic.Step.cost q8 (Scale.v q3.h)) (Tropic.fork q8 12 (fun h => Scale.v q4) (Tropic.fork q8 13 (fun h => Tropic.Step.cost q8 (Scale.v q4))
                                                                                                  fun h => x))) (Tropic.fork q8 17 (Tropic.fork q8 15 (fun h => y) (Tropic.fork q8 16 (fun h => Tropic.Op.sub q8 (Slot.t s) q17) fun h =>
                                                                                                  Slot.t s)) (Tropic.fork q8 18 (fun h => Tropic.Op.sub q8 a x) (Tropic.fork q8 19 (fun h => a) fun h => Tropic.Op.sub q8 y
                                                                                                  (Slot.t s))))) } : (Tropic.Basis q8)) :) 19 a 19 rfl rfl
                                                                                                have q46 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ q45 (Classical.byContradiction q44)
                                                                                                have q47 := Tropic.spot_intro q8 (({ base := 19, env := Tropic.fork q8 9 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10)
                                                                                                                                       fun h => q5 ^ 2) (Tropic.fork q8 2 (fun h => q5) (Tropic.fork q8 3 (fun h => Tropic.Step.cost q8 q17)
                                                                                                                                       fun h => q17))) (Tropic.fork q8 6 (Tropic.fork q8 5 (fun h => q18) fun h => Tropic.Step.cost q8 q18)
                                                                                                                                       (Tropic.fork q8 7 (fun h => q9) (Tropic.fork q8 8 (fun h => Tropic.Step.cost q8 q9) fun h => q3.bar))))
                                                                                                                                       (Tropic.fork q8 14 (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => Scale.v q3.h) fun h =>
                                                                                                  Tropic.Step.cost q8 (Scale.v q3.h)) (Tropic.fork q8 12 (fun h => Scale.v q4) (Tropic.fork q8 13 (fun h => Tropic.Step.cost q8 (Scale.v q4))
                                                                                                  fun h => x))) (Tropic.fork q8 17 (Tropic.fork q8 15 (fun h => y) (Tropic.fork q8 16 (fun h => Tropic.Op.sub q8 (Slot.t s) q17) fun h =>
                                                                                                  Slot.t s)) (Tropic.fork q8 18 (fun h => Tropic.Op.sub q8 a x) (Tropic.fork q8 19 (fun h => a) fun h => Tropic.Op.sub q8 y
                                                                                                  (Slot.t s))))) } : (Tropic.Basis q8)) :) 18 (Tropic.Op.sub q8 a x) 19 rfl rfl
                                                                                                have q48 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 a x)) (Tropic.Op.leSub q8 a x) i
                                                                                                have q49 := Tropic.spot_intro q8 (({ base := 19, env := Tropic.fork q8 9 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10)
                                                                                                                                       fun h => q5 ^ 2) (Tropic.fork q8 2 (fun h => q5) (Tropic.fork q8 3 (fun h => Tropic.Step.cost q8 q17)
                                                                                                                                       fun h => q17))) (Tropic.fork q8 6 (Tropic.fork q8 5 (fun h => q18) fun h => Tropic.Step.cost q8 q18)
                                                                                                                                       (Tropic.fork q8 7 (fun h => q9) (Tropic.fork q8 8 (fun h => Tropic.Step.cost q8 q9) fun h => q3.bar))))
                                                                                                                                       (Tropic.fork q8 14 (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => Scale.v q3.h) fun h =>
                                                                                                  Tropic.Step.cost q8 (Scale.v q3.h)) (Tropic.fork q8 12 (fun h => Scale.v q4) (Tropic.fork q8 13 (fun h => Tropic.Step.cost q8 (Scale.v q4))
                                                                                                  fun h => x))) (Tropic.fork q8 17 (Tropic.fork q8 15 (fun h => y) (Tropic.fork q8 16 (fun h => Tropic.Op.sub q8 (Slot.t s) q17) fun h =>
                                                                                                  Slot.t s)) (Tropic.fork q8 18 (fun h => Tropic.Op.sub q8 a x) (Tropic.fork q8 19 (fun h => a) fun h => Tropic.Op.sub q8 y
                                                                                                  (Slot.t s))))) } : (Tropic.Basis q8)) :) 20 (Tropic.Op.sub q8 y (Slot.t s)) 19 rfl rfl
                                                                                                have q50 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 y (Slot.t s))) (Tropic.Op.leSub q8 y (Slot.t s)) l
                                                                                                have q51 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 18))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q47 q48)
                                                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 20))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q49 q50)
                                                                                                have q52 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 19)) q46 _ q51
                                                                                                have q55 := fun (q53 : Tropic.Good q8 true true q5) => Iff.mp (Tropic.Op.ltNot q8 x y) j (@Iff.mpr _ _ (Tropic.Op.leSub q8 y x) q53)
                                                                                                have q57 := fun (q35 : ¬Tropic.Promo q8 true q5 q17) => have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                  (Nat.pow 19 4))) (@Tropic.Lin.ofNotPromo q8 _ q5 _ q17 _ q32 q35) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 16)))
                                                                                                  (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q38 q39) :); have q41 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q37) _ q40 :);
                                                                                                  (Tropic.Lin.finish q8 (({ base := 19, env := Tropic.fork q8 9 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10) fun h =>
                                                                                                                              q5 ^ 2) (Tropic.fork q8 2 (fun h => q5) (Tropic.fork q8 3 (fun h => Tropic.Step.cost q8 q17) fun h => q17)))
                                                                                                                              (Tropic.fork q8 6 (Tropic.fork q8 5 (fun h => q18) fun h => Tropic.Step.cost q8 q18) (Tropic.fork q8 7 (fun h =>
                                                                                                                              q9) (Tropic.fork q8 8 (fun h => Tropic.Step.cost q8 q9) fun h => q3.bar)))) (Tropic.fork q8 14 (Tropic.fork q8 11
                                                                                                     (Tropic.fork q8 10 (fun h => Scale.v q3.h) fun h => Tropic.Step.cost q8 (Scale.v q3.h)) (Tropic.fork q8 12 (fun h => Scale.v q4)
                                                                                                     (Tropic.fork q8 13 (fun h => Tropic.Step.cost q8 (Scale.v q4)) fun h => x))) (Tropic.fork q8 17 (Tropic.fork q8 15 (fun h => y)
                                                                                                     (Tropic.fork q8 16 (fun h => Tropic.Op.sub q8 (Slot.t s) q17) fun h => Slot.t s)) (Tropic.fork q8 18 (fun h => Tropic.Op.sub q8 a x)
                                                                                                     (Tropic.fork q8 19 (fun h => a) fun h => Tropic.Op.sub q8 y (Slot.t s))))) } : (Tropic.Basis q8)) :) true q5 true (Tropic.Pack.spot
                                                                                                     (Nat.pow 19 2)) q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 14))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                     (Nat.pow 19 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 16)) (Tropic.Pack.spot (Nat.pow 19 4)))
                                                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                     (Nat.pow 19 18)) (Tropic.Pack.spot (Nat.pow 19 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 19)))) (Tropic.Pack.plus
                                                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 20)) (Tropic.Pack.spot (Nat.pow 19 17))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                     (Nat.pow 19 15)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                     (Nat.pow 19 16))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 19)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                     (Nat.pow 19 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 20)))))) (Tropic.Lin.plus _ _ _ _ _ q41 _ q52) 0
                                                                                                     (@Tropic.checked q8 _ _ 19 rfl rfl) q55 :)
                                                                                                have q58 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q57)
                                                                                                have q59 := Tropic.Mag.weak _ _ _ q31 _ _ q19 _ _ q32 q58 q16 q33
                                                                                                have q60 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q34 2) _ (Tropic.Mag.times _ _ _ _ q59 2)
                                                                                                have q61 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q28 2) _ q60
                                                                                                have q62 := Tropic.spot_intro q8 (({ base := 19, env := Tropic.fork q8 9 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10)
                                                                                                                                       fun h => q5 ^ 2) (Tropic.fork q8 2 (fun h => q5) (Tropic.fork q8 3 (fun h => Tropic.Step.cost q8 q17)
                                                                                                                                       fun h => q17))) (Tropic.fork q8 6 (Tropic.fork q8 5 (fun h => q18) fun h => Tropic.Step.cost q8 q18)
                                                                                                                                       (Tropic.fork q8 7 (fun h => q9) (Tropic.fork q8 8 (fun h => Tropic.Step.cost q8 q9) fun h => q3.bar))))
                                                                                                                                       (Tropic.fork q8 14 (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => Scale.v q3.h) fun h =>
                                                                                                  Tropic.Step.cost q8 (Scale.v q3.h)) (Tropic.fork q8 12 (fun h => Scale.v q4) (Tropic.fork q8 13 (fun h => Tropic.Step.cost q8 (Scale.v q4))
                                                                                                  fun h => x))) (Tropic.fork q8 17 (Tropic.fork q8 15 (fun h => y) (Tropic.fork q8 16 (fun h => Tropic.Op.sub q8 (Slot.t s) q17) fun h =>
                                                                                                  Slot.t s)) (Tropic.fork q8 18 (fun h => Tropic.Op.sub q8 a x) (Tropic.fork q8 19 (fun h => a) fun h => Tropic.Op.sub q8 y
                                                                                                  (Slot.t s))))) } : (Tropic.Basis q8)) :) 0 q10 19 rfl rfl
                                                                                                have q63 := Tropic.checked q8 (({ base := 19, env := Tropic.fork q8 9 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10)
                                                                                                                                    fun h => q5 ^ 2) (Tropic.fork q8 2 (fun h => q5) (Tropic.fork q8 3 (fun h => Tropic.Step.cost q8 q17)
                                                                                                                                    fun h => q17))) (Tropic.fork q8 6 (Tropic.fork q8 5 (fun h => q18) fun h => Tropic.Step.cost q8 q18)
                                                                                                                                    (Tropic.fork q8 7 (fun h => q9) (Tropic.fork q8 8 (fun h => Tropic.Step.cost q8 q9) fun h => q3.bar))))
                                                                                                                                    (Tropic.fork q8 14 (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => Scale.v q3.h) fun h =>
                                                                                                  Tropic.Step.cost q8 (Scale.v q3.h)) (Tropic.fork q8 12 (fun h => Scale.v q4) (Tropic.fork q8 13 (fun h => Tropic.Step.cost q8 (Scale.v q4))
                                                                                                  fun h => x))) (Tropic.fork q8 17 (Tropic.fork q8 15 (fun h => y) (Tropic.fork q8 16 (fun h => Tropic.Op.sub q8 (Slot.t s) q17) fun h =>
                                                                                                  Slot.t s)) (Tropic.fork q8 18 (fun h => Tropic.Op.sub q8 a x) (Tropic.fork q8 19 (fun h => a) fun h => Tropic.Op.sub q8 y
                                                                                                  (Slot.t s))))) } : (Tropic.Basis q8)) :) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap
                                                                                                  (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.plus (Tropic.Pack.times
                                                                                                  (Tropic.Pack.spot (Nat.pow 19 2)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))) (Tropic.Pack.plus (Tropic.Pack.times
                                                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                  (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                  (Nat.pow 19 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) 2))))) 19 rfl rfl
                                                                                                have q65 := @Iff.mp _ (¬Tropic.Cmp q8 q17 q18 q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                                                                have q66 := @Iff.mp _ (¬Tropic.Cmp q8 q29 q18 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                                                                have q67 := Tropic.spot_intro q8 (({ base := 19, env := Tropic.fork q8 9 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10)
                                                                                                                                       fun h => q5 ^ 2) (Tropic.fork q8 2 (fun h => q5) (Tropic.fork q8 3 (fun h => Tropic.Step.cost q8 q17)
                                                                                                                                       fun h => q17))) (Tropic.fork q8 6 (Tropic.fork q8 5 (fun h => q18) fun h => Tropic.Step.cost q8 q18)
                                                                                                                                       (Tropic.fork q8 7 (fun h => q9) (Tropic.fork q8 8 (fun h => Tropic.Step.cost q8 q9) fun h => q3.bar))))
                                                                                                                                       (Tropic.fork q8 14 (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => Scale.v q3.h) fun h =>
                                                                                                  Tropic.Step.cost q8 (Scale.v q3.h)) (Tropic.fork q8 12 (fun h => Scale.v q4) (Tropic.fork q8 13 (fun h => Tropic.Step.cost q8 (Scale.v q4))
                                                                                                  fun h => x))) (Tropic.fork q8 17 (Tropic.fork q8 15 (fun h => y) (Tropic.fork q8 16 (fun h => Tropic.Op.sub q8 (Slot.t s) q17) fun h =>
                                                                                                  Slot.t s)) (Tropic.fork q8 18 (fun h => Tropic.Op.sub q8 a x) (Tropic.fork q8 19 (fun h => a) fun h => Tropic.Op.sub q8 y
                                                                                                  (Slot.t s))))) } : (Tropic.Basis q8)) :) 5 q18 19 rfl rfl
                                                                                                have q68 := Tropic.spot_intro q8 (({ base := 19, env := Tropic.fork q8 9 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10)
                                                                                                                                       fun h => q5 ^ 2) (Tropic.fork q8 2 (fun h => q5) (Tropic.fork q8 3 (fun h => Tropic.Step.cost q8 q17)
                                                                                                                                       fun h => q17))) (Tropic.fork q8 6 (Tropic.fork q8 5 (fun h => q18) fun h => Tropic.Step.cost q8 q18)
                                                                                                                                       (Tropic.fork q8 7 (fun h => q9) (Tropic.fork q8 8 (fun h => Tropic.Step.cost q8 q9) fun h => q3.bar))))
                                                                                                                                       (Tropic.fork q8 14 (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => Scale.v q3.h) fun h =>
                                                                                                  Tropic.Step.cost q8 (Scale.v q3.h)) (Tropic.fork q8 12 (fun h => Scale.v q4) (Tropic.fork q8 13 (fun h => Tropic.Step.cost q8 (Scale.v q4))
                                                                                                  fun h => x))) (Tropic.fork q8 17 (Tropic.fork q8 15 (fun h => y) (Tropic.fork q8 16 (fun h => Tropic.Op.sub q8 (Slot.t s) q17) fun h =>
                                                                                                  Slot.t s)) (Tropic.fork q8 18 (fun h => Tropic.Op.sub q8 a x) (Tropic.fork q8 19 (fun h => a) fun h => Tropic.Op.sub q8 y
                                                                                                  (Slot.t s))))) } : (Tropic.Basis q8)) :) 6 (Tropic.Step.cost q8 q18) 19 rfl rfl
                                                                                                have q69 := Tropic.Mag.weak _ _ _ q31 _ _ q67 _ _ q68 (Tropic.Step.cost_lb q8 q18) (Tropic.Step.cmp_z _ _ _ _ q66) q33
                                                                                                have q70 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 _ _ q18 _ (@Tropic.spot_intro q8 _ 6 _ 19 rfl rfl) (@Tropic.Mag.rightMark q8 _ _ q18
                                                                                                  (Tropic.Mag.leftMark _ _ _ _ q25))) _ q69
                                                                                                have q71 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _ q62)) _ q70
                                                                                                have q72 := Tropic.Mag.forceOut _ _ _ _ _ _ q62 _ _ (@Tropic.spot_intro q8 _ 5 q18 19 rfl rfl) q65 q13 _ q71 (@Tropic.checked q8 _ _ 19 rfl rfl)
                                                                                                have q73 := @Iff.mp _ (¬Tropic.Cmp q8 q18 q9 q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                                                                have q74 := @Iff.mp _ (¬Tropic.Cmp q8 q29 q9 q10) (@Iff.refl _) (@And.left _ _ (@Params.gaps_d q2))
                                                                                                have q75 := Tropic.spot_intro q8 (({ base := 19, env := Tropic.fork q8 9 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10)
                                                                                                                                       fun h => q5 ^ 2) (Tropic.fork q8 2 (fun h => q5) (Tropic.fork q8 3 (fun h => Tropic.Step.cost q8 q17)
                                                                                                                                       fun h => q17))) (Tropic.fork q8 6 (Tropic.fork q8 5 (fun h => q18) fun h => Tropic.Step.cost q8 q18)
                                                                                                                                       (Tropic.fork q8 7 (fun h => q9) (Tropic.fork q8 8 (fun h => Tropic.Step.cost q8 q9) fun h => q3.bar))))
                                                                                                                                       (Tropic.fork q8 14 (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => Scale.v q3.h) fun h =>
                                                                                                  Tropic.Step.cost q8 (Scale.v q3.h)) (Tropic.fork q8 12 (fun h => Scale.v q4) (Tropic.fork q8 13 (fun h => Tropic.Step.cost q8 (Scale.v q4))
                                                                                                  fun h => x))) (Tropic.fork q8 17 (Tropic.fork q8 15 (fun h => y) (Tropic.fork q8 16 (fun h => Tropic.Op.sub q8 (Slot.t s) q17) fun h =>
                                                                                                  Slot.t s)) (Tropic.fork q8 18 (fun h => Tropic.Op.sub q8 a x) (Tropic.fork q8 19 (fun h => a) fun h => Tropic.Op.sub q8 y
                                                                                                  (Slot.t s))))) } : (Tropic.Basis q8)) :) 7 q9 19 rfl rfl
                                                                                                have q76 := Tropic.spot_intro q8 (({ base := 19, env := Tropic.fork q8 9 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10)
                                                                                                                                       fun h => q5 ^ 2) (Tropic.fork q8 2 (fun h => q5) (Tropic.fork q8 3 (fun h => Tropic.Step.cost q8 q17)
                                                                                                                                       fun h => q17))) (Tropic.fork q8 6 (Tropic.fork q8 5 (fun h => q18) fun h => Tropic.Step.cost q8 q18)
                                                                                                                                       (Tropic.fork q8 7 (fun h => q9) (Tropic.fork q8 8 (fun h => Tropic.Step.cost q8 q9) fun h => q3.bar))))
                                                                                                                                       (Tropic.fork q8 14 (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => Scale.v q3.h) fun h =>
                                                                                                  Tropic.Step.cost q8 (Scale.v q3.h)) (Tropic.fork q8 12 (fun h => Scale.v q4) (Tropic.fork q8 13 (fun h => Tropic.Step.cost q8 (Scale.v q4))
                                                                                                  fun h => x))) (Tropic.fork q8 17 (Tropic.fork q8 15 (fun h => y) (Tropic.fork q8 16 (fun h => Tropic.Op.sub q8 (Slot.t s) q17) fun h =>
                                                                                                  Slot.t s)) (Tropic.fork q8 18 (fun h => Tropic.Op.sub q8 a x) (Tropic.fork q8 19 (fun h => a) fun h => Tropic.Op.sub q8 y
                                                                                                  (Slot.t s))))) } : (Tropic.Basis q8)) :) 8 (Tropic.Step.cost q8 q9) 19 rfl rfl
                                                                                                have q77 := Tropic.Mag.weak _ _ _ q31 _ _ q75 _ _ q76 (Tropic.Step.cost_lb q8 q9) (Tropic.Step.cmp_z _ _ _ _ q74) q33
                                                                                                have q78 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 _ _ q9 _ (@Tropic.spot_intro q8 _ 8 _ 19 rfl rfl)
                                                                                                  (@Tropic.Mag.rightMark q8 _ _ q9 q25)) _ q77
                                                                                                have q79 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _ q62)) _ q78
                                                                                                have q80 := Tropic.Mag.forceOut _ _ _ _ _ _ q62 _ _ (@Tropic.spot_intro q8 _ 7 q9 19 rfl rfl) q73 q13 _ q79 (@Tropic.checked q8 _ _ 19 rfl rfl)
                                                                                                have q83 := @Iff.mp _ (¬Tropic.Cmp q8 q12 (Scale.v q3.h) q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q6))
                                                                                                have q84 := Tropic.spot_intro q8 (({ base := 19, env := Tropic.fork q8 9 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10)
                                                                                                                                       fun h => q5 ^ 2) (Tropic.fork q8 2 (fun h => q5) (Tropic.fork q8 3 (fun h => Tropic.Step.cost q8 q17)
                                                                                                                                       fun h => q17))) (Tropic.fork q8 6 (Tropic.fork q8 5 (fun h => q18) fun h => Tropic.Step.cost q8 q18)
                                                                                                                                       (Tropic.fork q8 7 (fun h => q9) (Tropic.fork q8 8 (fun h => Tropic.Step.cost q8 q9) fun h => q3.bar))))
                                                                                                                                       (Tropic.fork q8 14 (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => Scale.v q3.h) fun h =>
                                                                                                  Tropic.Step.cost q8 (Scale.v q3.h)) (Tropic.fork q8 12 (fun h => Scale.v q4) (Tropic.fork q8 13 (fun h => Tropic.Step.cost q8 (Scale.v q4))
                                                                                                  fun h => x))) (Tropic.fork q8 17 (Tropic.fork q8 15 (fun h => y) (Tropic.fork q8 16 (fun h => Tropic.Op.sub q8 (Slot.t s) q17) fun h =>
                                                                                                  Slot.t s)) (Tropic.fork q8 18 (fun h => Tropic.Op.sub q8 a x) (Tropic.fork q8 19 (fun h => a) fun h => Tropic.Op.sub q8 y
                                                                                                  (Slot.t s))))) } : (Tropic.Basis q8)) :) 10 (Scale.v q3.h) 19 rfl rfl
                                                                                                have q85 := Tropic.spot_intro q8 (({ base := 19, env := Tropic.fork q8 9 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10)
                                                                                                                                       fun h => q5 ^ 2) (Tropic.fork q8 2 (fun h => q5) (Tropic.fork q8 3 (fun h => Tropic.Step.cost q8 q17)
                                                                                                                                       fun h => q17))) (Tropic.fork q8 6 (Tropic.fork q8 5 (fun h => q18) fun h => Tropic.Step.cost q8 q18)
                                                                                                                                       (Tropic.fork q8 7 (fun h => q9) (Tropic.fork q8 8 (fun h => Tropic.Step.cost q8 q9) fun h => q3.bar))))
                                                                                                                                       (Tropic.fork q8 14 (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => Scale.v q3.h) fun h =>
                                                                                                  Tropic.Step.cost q8 (Scale.v q3.h)) (Tropic.fork q8 12 (fun h => Scale.v q4) (Tropic.fork q8 13 (fun h => Tropic.Step.cost q8 (Scale.v q4))
                                                                                                  fun h => x))) (Tropic.fork q8 17 (Tropic.fork q8 15 (fun h => y) (Tropic.fork q8 16 (fun h => Tropic.Op.sub q8 (Slot.t s) q17) fun h =>
                                                                                                  Slot.t s)) (Tropic.fork q8 18 (fun h => Tropic.Op.sub q8 a x) (Tropic.fork q8 19 (fun h => a) fun h => Tropic.Op.sub q8 y
                                                                                                  (Slot.t s))))) } : (Tropic.Basis q8)) :) 11 (Tropic.Step.cost q8 (Scale.v q3.h)) 19 rfl rfl
                                                                                                have q86 := Tropic.Mag.weak _ _ _ q31 _ _ q84 _ _ q85 (Tropic.Step.cost_lb q8 (Scale.v q3.h)) (Tropic.Step.cmp_z _ _ _ _ q83) q33
                                                                                                have q87 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 _ _ _ _ (@Tropic.spot_intro q8 _ 11 _ 19 rfl rfl)
                                                                                                  (@Tropic.Mag.rightMark q8 _ _ _ q24)) _ q86
                                                                                                have q88 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _ q62)) _ q87
                                                                                                have q89 := Tropic.Mag.forceOut _ _ _ _ _ _ q62 _ _ (@Tropic.spot_intro q8 _ 10 _ 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                                                                                  (@And.right _ _ q6))) q13 _ q88 (@Tropic.checked q8 _ _ 19 rfl rfl)
                                                                                                have q90 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q3.h) (Scale.v q4) q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q6))
                                                                                                have q91 := Tropic.spot_intro q8 (({ base := 19, env := Tropic.fork q8 9 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10)
                                                                                                                                       fun h => q5 ^ 2) (Tropic.fork q8 2 (fun h => q5) (Tropic.fork q8 3 (fun h => Tropic.Step.cost q8 q17)
                                                                                                                                       fun h => q17))) (Tropic.fork q8 6 (Tropic.fork q8 5 (fun h => q18) fun h => Tropic.Step.cost q8 q18)
                                                                                                                                       (Tropic.fork q8 7 (fun h => q9) (Tropic.fork q8 8 (fun h => Tropic.Step.cost q8 q9) fun h => q3.bar))))
                                                                                                                                       (Tropic.fork q8 14 (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => Scale.v q3.h) fun h =>
                                                                                                  Tropic.Step.cost q8 (Scale.v q3.h)) (Tropic.fork q8 12 (fun h => Scale.v q4) (Tropic.fork q8 13 (fun h => Tropic.Step.cost q8 (Scale.v q4))
                                                                                                  fun h => x))) (Tropic.fork q8 17 (Tropic.fork q8 15 (fun h => y) (Tropic.fork q8 16 (fun h => Tropic.Op.sub q8 (Slot.t s) q17) fun h =>
                                                                                                  Slot.t s)) (Tropic.fork q8 18 (fun h => Tropic.Op.sub q8 a x) (Tropic.fork q8 19 (fun h => a) fun h => Tropic.Op.sub q8 y
                                                                                                  (Slot.t s))))) } : (Tropic.Basis q8)) :) 12 (Scale.v q4) 19 rfl rfl
                                                                                                have q92 := Tropic.spot_intro q8 (({ base := 19, env := Tropic.fork q8 9 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10)
                                                                                                                                       fun h => q5 ^ 2) (Tropic.fork q8 2 (fun h => q5) (Tropic.fork q8 3 (fun h => Tropic.Step.cost q8 q17)
                                                                                                                                       fun h => q17))) (Tropic.fork q8 6 (Tropic.fork q8 5 (fun h => q18) fun h => Tropic.Step.cost q8 q18)
                                                                                                                                       (Tropic.fork q8 7 (fun h => q9) (Tropic.fork q8 8 (fun h => Tropic.Step.cost q8 q9) fun h => q3.bar))))
                                                                                                                                       (Tropic.fork q8 14 (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => Scale.v q3.h) fun h =>
                                                                                                  Tropic.Step.cost q8 (Scale.v q3.h)) (Tropic.fork q8 12 (fun h => Scale.v q4) (Tropic.fork q8 13 (fun h => Tropic.Step.cost q8 (Scale.v q4))
                                                                                                  fun h => x))) (Tropic.fork q8 17 (Tropic.fork q8 15 (fun h => y) (Tropic.fork q8 16 (fun h => Tropic.Op.sub q8 (Slot.t s) q17) fun h =>
                                                                                                  Slot.t s)) (Tropic.fork q8 18 (fun h => Tropic.Op.sub q8 a x) (Tropic.fork q8 19 (fun h => a) fun h => Tropic.Op.sub q8 y
                                                                                                  (Slot.t s))))) } : (Tropic.Basis q8)) :) 13 (Tropic.Step.cost q8 (Scale.v q4)) 19 rfl rfl
                                                                                                have q93 := Tropic.Mag.weak _ _ _ q31 _ _ q91 _ _ q92 (Tropic.Step.cost_lb q8 (Scale.v q4)) (Tropic.Step.cmp_z _ _ _ _ q90) q33
                                                                                                have q94 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 _ _ _ _ (@Tropic.spot_intro q8 _ 13 _ 19 rfl rfl)
                                                                                                  (@Tropic.Mag.leftMark q8 _ _ q17 q26)) _ q93
                                                                                                have q95 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _ q62)) _ q94
                                                                                                have q96 := Tropic.Mag.forceOut _ _ _ _ _ _ q62 _ _ (@Tropic.spot_intro q8 _ 12 _ 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                                                                  (@And.right _ _ q6))) q13 _ q95 (@Tropic.checked q8 _ _ 19 rfl rfl)
                                                                                                have q98 := fun (q1 : (¬Scale.Mod q4 (q5 ^ 2) :)) => have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _ q62 _ _ q20 q1 q13 _
                                                                                                  (Tropic.Mag.plus _ _ _ _ q23 _ q61) q63 :); have q81 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q64 q72) q80 :);
                                                                                                  have q82 := (Tropic.Mag.joinOut _ _ _ _ q81 (@Tropic.Mag.forceOut q8 _ _ q9 q10 _ q62 _ _ (@Tropic.spot_intro q8 _ 9 _ 19 rfl rfl) q11 q13 _
                                                                                                  (@Tropic.Mag.weak q8 _ _ q12 _ _ (@Tropic.spot_intro q8 _ 9 _ 19 rfl rfl) q10 _ q62 (And.left q6) (Tropic.Step.cmp_z _ _ _ _ q11)
                                                                                                  (@Tropic.Mag.rightMark q8 _ _ q12 (Tropic.Mag.leftMark _ _ _ _ q24))) (@Tropic.checked q8 _ _ 19 rfl rfl)) :);
                                                                                                  have q97 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q82 q89) q96 :); (Tropic.Mag.finish _ _ q97 :)
                                                                                                exact Classical.byContradiction q98)),
        ← Scale.res_sub (by (set_option backward.isDefEq.respectTransparency false in
                             let q2 := z.toParams
                             let q3 := q2.toSettings
                             let q4 := q3.G
                             let q5 := y - x
                             have q6 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                             have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                             let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                             let q9 := Tropic.Step.one q8
                             have q10 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v (Params.d q2)) q3.bar q9) (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))
                             have q11 := Tropic.Step.cmp_link q8 (Scale.v q3.r) q3.bar q9 (And.left q6) (Tropic.Step.cmp_z _ _ _ _ q10)
                             let q15 := Params.slotCap q2
                             let q16 := Params.floorWide q2
                             have q17 := Tropic.Mag.rootMark q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Scale.v q4) q15) q16) (Scale.v (Params.d q2))) (Scale.v q3.r))
                               (Scale.v q3.h))
                             have q18 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q17)
                             have q19 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q18)
                             have q20 := Tropic.spot_intro q8 ({ base := 19, env := Tropic.fork q8 10 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => d * q5) (Tropic.fork q8 2 (fun h => d) (Tropic.fork q8 3
                                                                   (fun h => q5) fun h => Tropic.Step.cost q8 q15))) (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q15) (Tropic.fork q8 6 (fun h => q16) fun h => Tropic.Step.cost q8 q16))
                                                                   (Tropic.fork q8 8 (fun h => Scale.v (Params.d q2)) (Tropic.fork q8 9 (fun h => Tropic.Step.cost q8 (Scale.v (Params.d q2))) fun h => q3.bar)))) (Tropic.fork q8 15
                               (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => Scale.v q3.h) fun h => Tropic.Step.cost q8 (Scale.v q3.h)) (Tropic.fork q8 13 (fun h => Scale.v q4) (Tropic.fork q8 14 (fun h => Tropic.Step.cost q8
                               (Scale.v q4)) fun h => x))) (Tropic.fork q8 18 (Tropic.fork q8 16 (fun h => y) (Tropic.fork q8 17 (fun h => Tropic.Op.sub q8 (Slot.t s) q15) fun h => Slot.t s)) (Tropic.fork q8 19 (fun h =>
                               Tropic.Op.sub q8 a x) (Tropic.fork q8 20 (fun h => a) fun h => Tropic.Op.sub q8 y (Slot.t s))))) }) 2 d 19 rfl rfl
                             have q21 := Tropic.spot_intro q8 ({ base := 19, env := Tropic.fork q8 10 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => d * q5) (Tropic.fork q8 2 (fun h => d) (Tropic.fork q8 3
                                                                   (fun h => q5) fun h => Tropic.Step.cost q8 q15))) (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q15) (Tropic.fork q8 6 (fun h => q16) fun h => Tropic.Step.cost q8 q16))
                                                                   (Tropic.fork q8 8 (fun h => Scale.v (Params.d q2)) (Tropic.fork q8 9 (fun h => Tropic.Step.cost q8 (Scale.v (Params.d q2))) fun h => q3.bar)))) (Tropic.fork q8 15
                               (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => Scale.v q3.h) fun h => Tropic.Step.cost q8 (Scale.v q3.h)) (Tropic.fork q8 13 (fun h => Scale.v q4) (Tropic.fork q8 14 (fun h => Tropic.Step.cost q8
                               (Scale.v q4)) fun h => x))) (Tropic.fork q8 18 (Tropic.fork q8 16 (fun h => y) (Tropic.fork q8 17 (fun h => Tropic.Op.sub q8 (Slot.t s) q15) fun h => Slot.t s)) (Tropic.fork q8 19 (fun h =>
                               Tropic.Op.sub q8 a x) (Tropic.fork q8 20 (fun h => a) fun h => Tropic.Op.sub q8 y (Slot.t s))))) }) 0 q9 19 rfl rfl
                             let q24 := Scale.v q3.u
                             have q25 := @Iff.mp _ (¬Tropic.Cmp q8 q24 q15 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                             let q26 := Tropic.Step.two q8
                             have q27 := Tropic.spot_intro q8 ({ base := 19, env := Tropic.fork q8 10 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => d * q5) (Tropic.fork q8 2 (fun h => d) (Tropic.fork q8 3
                                                                   (fun h => q5) fun h => Tropic.Step.cost q8 q15))) (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q15) (Tropic.fork q8 6 (fun h => q16) fun h => Tropic.Step.cost q8 q16))
                                                                   (Tropic.fork q8 8 (fun h => Scale.v (Params.d q2)) (Tropic.fork q8 9 (fun h => Tropic.Step.cost q8 (Scale.v (Params.d q2))) fun h => q3.bar)))) (Tropic.fork q8 15
                               (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => Scale.v q3.h) fun h => Tropic.Step.cost q8 (Scale.v q3.h)) (Tropic.fork q8 13 (fun h => Scale.v q4) (Tropic.fork q8 14 (fun h => Tropic.Step.cost q8
                               (Scale.v q4)) fun h => x))) (Tropic.fork q8 18 (Tropic.fork q8 16 (fun h => y) (Tropic.fork q8 17 (fun h => Tropic.Op.sub q8 (Slot.t s) q15) fun h => Slot.t s)) (Tropic.fork q8 19 (fun h =>
                               Tropic.Op.sub q8 a x) (Tropic.fork q8 20 (fun h => a) fun h => Tropic.Op.sub q8 y (Slot.t s))))) }) 5 q15 19 rfl rfl
                             have q28 := Tropic.spot_intro q8 ({ base := 19, env := Tropic.fork q8 10 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => d * q5) (Tropic.fork q8 2 (fun h => d) (Tropic.fork q8 3
                                                                   (fun h => q5) fun h => Tropic.Step.cost q8 q15))) (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q15) (Tropic.fork q8 6 (fun h => q16) fun h => Tropic.Step.cost q8 q16))
                                                                   (Tropic.fork q8 8 (fun h => Scale.v (Params.d q2)) (Tropic.fork q8 9 (fun h => Tropic.Step.cost q8 (Scale.v (Params.d q2))) fun h => q3.bar)))) (Tropic.fork q8 15
                               (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => Scale.v q3.h) fun h => Tropic.Step.cost q8 (Scale.v q3.h)) (Tropic.fork q8 13 (fun h => Scale.v q4) (Tropic.fork q8 14 (fun h => Tropic.Step.cost q8
                               (Scale.v q4)) fun h => x))) (Tropic.fork q8 18 (Tropic.fork q8 16 (fun h => y) (Tropic.fork q8 17 (fun h => Tropic.Op.sub q8 (Slot.t s) q15) fun h => Slot.t s)) (Tropic.fork q8 19 (fun h =>
                               Tropic.Op.sub q8 a x) (Tropic.fork q8 20 (fun h => a) fun h => Tropic.Op.sub q8 y (Slot.t s))))) }) 4 (Tropic.Step.cost q8 q15) 19 rfl rfl
                             have q29 := Tropic.Mag.twoMark q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Scale.v q4) q15) q16) (Scale.v (Params.d q2))) (Scale.v q3.r))
                               (Scale.v q3.h))
                             have q30 := Tropic.Mag.weak _ _ _ q26 _ _ q27 _ _ q28 (Tropic.Step.cost_lb q8 q15) (Tropic.Step.cmp_z _ _ _ _ q25) q29
                             have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 _ _ (@Tropic.Lin.radd q8 _ q5 _ (@Tropic.spot_intro q8 _ 3 q5 19 rfl rfl) x _ (@Tropic.spot_intro q8 _ 15 x 19 rfl rfl) y _
                               (@Tropic.spot_intro q8 _ 16 y 19 rfl rfl) (@Tropic.Op.subRow q8 y x))) _ (@Tropic.Lin.radd q8 _ _ _ (@Tropic.spot_intro q8 _ 17 _ 19 rfl rfl) q15 _ q27 _ _ (@Tropic.spot_intro q8 _ 18 _ 19 rfl rfl)
                               (@Tropic.Op.subRow q8 _ q15))
                             have q33 := Tropic.Lin.rzPlus _ _ _ q32 _ (@Tropic.Lin.rzPlus q8 _ _ (@Tropic.Lin.radd q8 _ _ _ (@Tropic.spot_intro q8 _ 19 _ 19 rfl rfl) x _ (@Tropic.spot_intro q8 _ 15 x 19 rfl rfl) a _
                               (@Tropic.spot_intro q8 _ 20 a 19 rfl rfl) (@Tropic.Op.subRow q8 a x)) _ (@Tropic.Lin.radd q8 _ _ _ (@Tropic.spot_intro q8 _ 21 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q8 _ 18 _ 19 rfl rfl) y _
                               (@Tropic.spot_intro q8 _ 16 y 19 rfl rfl) (@Tropic.Op.subRow q8 y _)))
                             have q34 := Tropic.spot_intro q8 ({ base := 19, env := Tropic.fork q8 10 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => d * q5) (Tropic.fork q8 2 (fun h => d) (Tropic.fork q8 3
                                                                   (fun h => q5) fun h => Tropic.Step.cost q8 q15))) (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q15) (Tropic.fork q8 6 (fun h => q16) fun h => Tropic.Step.cost q8 q16))
                                                                   (Tropic.fork q8 8 (fun h => Scale.v (Params.d q2)) (Tropic.fork q8 9 (fun h => Tropic.Step.cost q8 (Scale.v (Params.d q2))) fun h => q3.bar)))) (Tropic.fork q8 15
                               (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => Scale.v q3.h) fun h => Tropic.Step.cost q8 (Scale.v q3.h)) (Tropic.fork q8 13 (fun h => Scale.v q4) (Tropic.fork q8 14 (fun h => Tropic.Step.cost q8
                               (Scale.v q4)) fun h => x))) (Tropic.fork q8 18 (Tropic.fork q8 16 (fun h => y) (Tropic.fork q8 17 (fun h => Tropic.Op.sub q8 (Slot.t s) q15) fun h => Slot.t s)) (Tropic.fork q8 19 (fun h =>
                               Tropic.Op.sub q8 a x) (Tropic.fork q8 20 (fun h => a) fun h => Tropic.Op.sub q8 y (Slot.t s))))) }) 17 (Tropic.Op.sub q8 (Slot.t s) q15) 19 rfl rfl
                             have q35 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 (Slot.t s) q15)) (Tropic.Op.leSub q8 (Slot.t s) q15) (@And.right _ _ (@And.right _ _ sl))
                             have q40 := fun (q38 : ¬Tropic.Good q8 true false a) => @Iff.mp (0 < a) (¬Tropic.Good q8 true true a) (Tropic.Op.ltNot q8 (Tropic.Step.zero q8) a) (@And.left _ _ ax) (Tropic.Step.sign_cover _ _ q38)
                             have q41 := Tropic.spot_intro q8 ({ base := 19, env := Tropic.fork q8 10 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => d * q5) (Tropic.fork q8 2 (fun h => d) (Tropic.fork q8 3
                                                                   (fun h => q5) fun h => Tropic.Step.cost q8 q15))) (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q15) (Tropic.fork q8 6 (fun h => q16) fun h => Tropic.Step.cost q8 q16))
                                                                   (Tropic.fork q8 8 (fun h => Scale.v (Params.d q2)) (Tropic.fork q8 9 (fun h => Tropic.Step.cost q8 (Scale.v (Params.d q2))) fun h => q3.bar)))) (Tropic.fork q8 15
                               (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => Scale.v q3.h) fun h => Tropic.Step.cost q8 (Scale.v q3.h)) (Tropic.fork q8 13 (fun h => Scale.v q4) (Tropic.fork q8 14 (fun h => Tropic.Step.cost q8
                               (Scale.v q4)) fun h => x))) (Tropic.fork q8 18 (Tropic.fork q8 16 (fun h => y) (Tropic.fork q8 17 (fun h => Tropic.Op.sub q8 (Slot.t s) q15) fun h => Slot.t s)) (Tropic.fork q8 19 (fun h =>
                               Tropic.Op.sub q8 a x) (Tropic.fork q8 20 (fun h => a) fun h => Tropic.Op.sub q8 y (Slot.t s))))) }) 20 a 19 rfl rfl
                             have q42 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ q41 (Classical.byContradiction q40)
                             have q43 := Tropic.spot_intro q8 ({ base := 19, env := Tropic.fork q8 10 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => d * q5) (Tropic.fork q8 2 (fun h => d) (Tropic.fork q8 3
                                                                   (fun h => q5) fun h => Tropic.Step.cost q8 q15))) (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q15) (Tropic.fork q8 6 (fun h => q16) fun h => Tropic.Step.cost q8 q16))
                                                                   (Tropic.fork q8 8 (fun h => Scale.v (Params.d q2)) (Tropic.fork q8 9 (fun h => Tropic.Step.cost q8 (Scale.v (Params.d q2))) fun h => q3.bar)))) (Tropic.fork q8 15
                               (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => Scale.v q3.h) fun h => Tropic.Step.cost q8 (Scale.v q3.h)) (Tropic.fork q8 13 (fun h => Scale.v q4) (Tropic.fork q8 14 (fun h => Tropic.Step.cost q8
                               (Scale.v q4)) fun h => x))) (Tropic.fork q8 18 (Tropic.fork q8 16 (fun h => y) (Tropic.fork q8 17 (fun h => Tropic.Op.sub q8 (Slot.t s) q15) fun h => Slot.t s)) (Tropic.fork q8 19 (fun h =>
                               Tropic.Op.sub q8 a x) (Tropic.fork q8 20 (fun h => a) fun h => Tropic.Op.sub q8 y (Slot.t s))))) }) 19 (Tropic.Op.sub q8 a x) 19 rfl rfl
                             have q44 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 a x)) (Tropic.Op.leSub q8 a x) i
                             have q45 := Tropic.spot_intro q8 ({ base := 19, env := Tropic.fork q8 10 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => d * q5) (Tropic.fork q8 2 (fun h => d) (Tropic.fork q8 3
                                                                   (fun h => q5) fun h => Tropic.Step.cost q8 q15))) (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q15) (Tropic.fork q8 6 (fun h => q16) fun h => Tropic.Step.cost q8 q16))
                                                                   (Tropic.fork q8 8 (fun h => Scale.v (Params.d q2)) (Tropic.fork q8 9 (fun h => Tropic.Step.cost q8 (Scale.v (Params.d q2))) fun h => q3.bar)))) (Tropic.fork q8 15
                               (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => Scale.v q3.h) fun h => Tropic.Step.cost q8 (Scale.v q3.h)) (Tropic.fork q8 13 (fun h => Scale.v q4) (Tropic.fork q8 14 (fun h => Tropic.Step.cost q8
                               (Scale.v q4)) fun h => x))) (Tropic.fork q8 18 (Tropic.fork q8 16 (fun h => y) (Tropic.fork q8 17 (fun h => Tropic.Op.sub q8 (Slot.t s) q15) fun h => Slot.t s)) (Tropic.fork q8 19 (fun h =>
                               Tropic.Op.sub q8 a x) (Tropic.fork q8 20 (fun h => a) fun h => Tropic.Op.sub q8 y (Slot.t s))))) }) 21 (Tropic.Op.sub q8 y (Slot.t s)) 19 rfl rfl
                             have q46 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 y (Slot.t s))) (Tropic.Op.leSub q8 y (Slot.t s)) l
                             have q47 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 19))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q43 q44) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 21)))
                               (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q45 q46)
                             have q48 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 20)) q42 _ q47
                             have q51 := fun (q49 : Tropic.Good q8 true true q5) => Iff.mp (Tropic.Op.ltNot q8 x y) j (@Iff.mpr _ _ (@Tropic.Op.leSub q8 y x) q49)
                             have q53 := fun (q31 : ¬Tropic.Promo q8 true q5 q15) => have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) (@Tropic.Lin.ofNotPromo q8 _ q5 _ q15 _ q27 q31)
                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 17))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q34 q35) :); have q37 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q33) _ q36 :);
                               (Tropic.Lin.finish q8 ({ base := 19, env := Tropic.fork q8 10 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => d * q5) (Tropic.fork q8 2 (fun h => d) (Tropic.fork q8 3 (fun h => q5)
                                                          fun h => Tropic.Step.cost q8 q15))) (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q15) (Tropic.fork q8 6 (fun h => q16) fun h => Tropic.Step.cost q8 q16)) (Tropic.fork q8 8 (fun h =>
                                                          Scale.v (Params.d q2)) (Tropic.fork q8 9 (fun h => Tropic.Step.cost q8 (Scale.v (Params.d q2))) fun h => q3.bar)))) (Tropic.fork q8 15 (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h =>
                                  Scale.v q3.h) fun h => Tropic.Step.cost q8 (Scale.v q3.h)) (Tropic.fork q8 13 (fun h => Scale.v q4) (Tropic.fork q8 14 (fun h => Tropic.Step.cost q8 (Scale.v q4)) fun h => x))) (Tropic.fork q8 18
                                  (Tropic.fork q8 16 (fun h => y) (Tropic.fork q8 17 (fun h => Tropic.Op.sub q8 (Slot.t s) q15) fun h => Slot.t s)) (Tropic.fork q8 19 (fun h => Tropic.Op.sub q8 a x) (Tropic.fork q8 20 (fun h => a) fun h =>
                                  Tropic.Op.sub q8 y (Slot.t s))))) }) true q5 true (Tropic.Pack.spot (Nat.pow 19 3)) (@Tropic.spot_intro q8 _ 3 q5 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 16))))) (Tropic.Pack.plus
                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 17)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 18))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                  (Tropic.Pack.spot (Nat.pow 19 19)) (Tropic.Pack.spot (Nat.pow 19 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 20)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 21))
                                  (Tropic.Pack.spot (Nat.pow 19 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 16)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                  (Nat.pow 19 17))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 20)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 21))))))
                                  (Tropic.Lin.plus _ _ _ _ _ q37 _ q48) 0 (@Tropic.checked q8 _ _ 19 rfl rfl) q51 :)
                             have q54 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q53)
                             have q57 := fun (q55 : Tropic.Good q8 false false q5) => have q56 := (@Iff.mpr _ (Tropic.Good q8 true true q5) (Tropic.Op.leSub q8 y x) (Tropic.Step.of_zero q8 q5 true q55) :);
                               (Iff.mp (Tropic.Op.ltNot q8 x y) j q56 :)
                             have q58 := Tropic.Mag.weak _ _ _ q26 _ _ (@Tropic.spot_intro q8 _ 3 q5 19 rfl rfl) _ _ q27 q54 q57 q29
                             have q59 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 _ _ q15 _ (@Tropic.spot_intro q8 _ 4 _ 19 rfl rfl) (@Tropic.Mag.rightMark q8 _ _ q15 q19)) _ (Tropic.Mag.plus _ _ _ _ q30 _ q58)
                             have q61 := Tropic.spot_intro q8 ({ base := 19, env := Tropic.fork q8 10 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => d * q5) (Tropic.fork q8 2 (fun h => d) (Tropic.fork q8 3
                                                                   (fun h => q5) fun h => Tropic.Step.cost q8 q15))) (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q15) (Tropic.fork q8 6 (fun h => q16) fun h => Tropic.Step.cost q8 q16))
                                                                   (Tropic.fork q8 8 (fun h => Scale.v (Params.d q2)) (Tropic.fork q8 9 (fun h => Tropic.Step.cost q8 (Scale.v (Params.d q2))) fun h => q3.bar)))) (Tropic.fork q8 15
                               (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => Scale.v q3.h) fun h => Tropic.Step.cost q8 (Scale.v q3.h)) (Tropic.fork q8 13 (fun h => Scale.v q4) (Tropic.fork q8 14 (fun h => Tropic.Step.cost q8
                               (Scale.v q4)) fun h => x))) (Tropic.fork q8 18 (Tropic.fork q8 16 (fun h => y) (Tropic.fork q8 17 (fun h => Tropic.Op.sub q8 (Slot.t s) q15) fun h => Slot.t s)) (Tropic.fork q8 19 (fun h =>
                               Tropic.Op.sub q8 a x) (Tropic.fork q8 20 (fun h => a) fun h => Tropic.Op.sub q8 y (Slot.t s))))) }) 1 (d * q5) 19 rfl rfl
                             have q62 := Tropic.checked q8 ({ base := 19, env := Tropic.fork q8 10 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => d * q5) (Tropic.fork q8 2 (fun h => d) (Tropic.fork q8 3
                                                                (fun h => q5) fun h => Tropic.Step.cost q8 q15))) (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q15) (Tropic.fork q8 6 (fun h => q16) fun h => Tropic.Step.cost q8 q16))
                                                                (Tropic.fork q8 8 (fun h => Scale.v (Params.d q2)) (Tropic.fork q8 9 (fun h => Tropic.Step.cost q8 (Scale.v (Params.d q2))) fun h => q3.bar)))) (Tropic.fork q8 15
                               (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => Scale.v q3.h) fun h => Tropic.Step.cost q8 (Scale.v q3.h)) (Tropic.fork q8 13 (fun h => Scale.v q4) (Tropic.fork q8 14 (fun h => Tropic.Step.cost q8
                               (Scale.v q4)) fun h => x))) (Tropic.fork q8 18 (Tropic.fork q8 16 (fun h => y) (Tropic.fork q8 17 (fun h => Tropic.Op.sub q8 (Slot.t s) q15) fun h => Slot.t s)) (Tropic.fork q8 19 (fun h =>
                               Tropic.Op.sub q8 a x) (Tropic.fork q8 20 (fun h => a) fun h => Tropic.Op.sub q8 y (Slot.t s))))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))
                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.swap
                               (Tropic.Pack.spot (Nat.pow 19 3)))))))) 19 rfl rfl
                             have q64 := @Iff.mp _ (¬Tropic.Cmp q8 q15 q16 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                             have q65 := @Iff.mp _ (¬Tropic.Cmp q8 q24 q16 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                             have q66 := Tropic.spot_intro q8 ({ base := 19, env := Tropic.fork q8 10 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => d * q5) (Tropic.fork q8 2 (fun h => d) (Tropic.fork q8 3
                                                                   (fun h => q5) fun h => Tropic.Step.cost q8 q15))) (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q15) (Tropic.fork q8 6 (fun h => q16) fun h => Tropic.Step.cost q8 q16))
                                                                   (Tropic.fork q8 8 (fun h => Scale.v (Params.d q2)) (Tropic.fork q8 9 (fun h => Tropic.Step.cost q8 (Scale.v (Params.d q2))) fun h => q3.bar)))) (Tropic.fork q8 15
                               (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => Scale.v q3.h) fun h => Tropic.Step.cost q8 (Scale.v q3.h)) (Tropic.fork q8 13 (fun h => Scale.v q4) (Tropic.fork q8 14 (fun h => Tropic.Step.cost q8
                               (Scale.v q4)) fun h => x))) (Tropic.fork q8 18 (Tropic.fork q8 16 (fun h => y) (Tropic.fork q8 17 (fun h => Tropic.Op.sub q8 (Slot.t s) q15) fun h => Slot.t s)) (Tropic.fork q8 19 (fun h =>
                               Tropic.Op.sub q8 a x) (Tropic.fork q8 20 (fun h => a) fun h => Tropic.Op.sub q8 y (Slot.t s))))) }) 6 q16 19 rfl rfl
                             have q67 := Tropic.spot_intro q8 ({ base := 19, env := Tropic.fork q8 10 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => d * q5) (Tropic.fork q8 2 (fun h => d) (Tropic.fork q8 3
                                                                   (fun h => q5) fun h => Tropic.Step.cost q8 q15))) (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q15) (Tropic.fork q8 6 (fun h => q16) fun h => Tropic.Step.cost q8 q16))
                                                                   (Tropic.fork q8 8 (fun h => Scale.v (Params.d q2)) (Tropic.fork q8 9 (fun h => Tropic.Step.cost q8 (Scale.v (Params.d q2))) fun h => q3.bar)))) (Tropic.fork q8 15
                               (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => Scale.v q3.h) fun h => Tropic.Step.cost q8 (Scale.v q3.h)) (Tropic.fork q8 13 (fun h => Scale.v q4) (Tropic.fork q8 14 (fun h => Tropic.Step.cost q8
                               (Scale.v q4)) fun h => x))) (Tropic.fork q8 18 (Tropic.fork q8 16 (fun h => y) (Tropic.fork q8 17 (fun h => Tropic.Op.sub q8 (Slot.t s) q15) fun h => Slot.t s)) (Tropic.fork q8 19 (fun h =>
                               Tropic.Op.sub q8 a x) (Tropic.fork q8 20 (fun h => a) fun h => Tropic.Op.sub q8 y (Slot.t s))))) }) 7 (Tropic.Step.cost q8 q16) 19 rfl rfl
                             have q68 := Tropic.Mag.weak _ _ _ q26 _ _ q66 _ _ q67 (Tropic.Step.cost_lb q8 q16) (Tropic.Step.cmp_z _ _ _ _ q65) q29
                             have q69 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 _ _ q16 _ (@Tropic.spot_intro q8 _ 7 _ 19 rfl rfl) (@Tropic.Mag.rightMark q8 _ _ q16 (Tropic.Mag.leftMark _ _ _ _ q18))) _ q68
                             have q70 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _ q21)) _ q69
                             have q71 := Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _ (@Tropic.spot_intro q8 _ 6 q16 19 rfl rfl) q64 q11 _ q70 (@Tropic.checked q8 _ _ 19 rfl rfl)
                             have q72 := @Iff.mp _ (¬Tropic.Cmp q8 q16 (Scale.v (Params.d q2)) q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                             have q73 := @Iff.mp _ (¬Tropic.Cmp q8 q24 (Scale.v (Params.d q2)) q9) (@Iff.refl _) (@And.left _ _ (@Params.gaps_d q2))
                             have q74 := Tropic.spot_intro q8 ({ base := 19, env := Tropic.fork q8 10 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => d * q5) (Tropic.fork q8 2 (fun h => d) (Tropic.fork q8 3
                                                                   (fun h => q5) fun h => Tropic.Step.cost q8 q15))) (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q15) (Tropic.fork q8 6 (fun h => q16) fun h => Tropic.Step.cost q8 q16))
                                                                   (Tropic.fork q8 8 (fun h => Scale.v (Params.d q2)) (Tropic.fork q8 9 (fun h => Tropic.Step.cost q8 (Scale.v (Params.d q2))) fun h => q3.bar)))) (Tropic.fork q8 15
                               (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => Scale.v q3.h) fun h => Tropic.Step.cost q8 (Scale.v q3.h)) (Tropic.fork q8 13 (fun h => Scale.v q4) (Tropic.fork q8 14 (fun h => Tropic.Step.cost q8
                               (Scale.v q4)) fun h => x))) (Tropic.fork q8 18 (Tropic.fork q8 16 (fun h => y) (Tropic.fork q8 17 (fun h => Tropic.Op.sub q8 (Slot.t s) q15) fun h => Slot.t s)) (Tropic.fork q8 19 (fun h =>
                               Tropic.Op.sub q8 a x) (Tropic.fork q8 20 (fun h => a) fun h => Tropic.Op.sub q8 y (Slot.t s))))) }) 8 (Scale.v (Params.d q2)) 19 rfl rfl
                             have q75 := Tropic.spot_intro q8 ({ base := 19, env := Tropic.fork q8 10 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => d * q5) (Tropic.fork q8 2 (fun h => d) (Tropic.fork q8 3
                                                                   (fun h => q5) fun h => Tropic.Step.cost q8 q15))) (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q15) (Tropic.fork q8 6 (fun h => q16) fun h => Tropic.Step.cost q8 q16))
                                                                   (Tropic.fork q8 8 (fun h => Scale.v (Params.d q2)) (Tropic.fork q8 9 (fun h => Tropic.Step.cost q8 (Scale.v (Params.d q2))) fun h => q3.bar)))) (Tropic.fork q8 15
                               (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => Scale.v q3.h) fun h => Tropic.Step.cost q8 (Scale.v q3.h)) (Tropic.fork q8 13 (fun h => Scale.v q4) (Tropic.fork q8 14 (fun h => Tropic.Step.cost q8
                               (Scale.v q4)) fun h => x))) (Tropic.fork q8 18 (Tropic.fork q8 16 (fun h => y) (Tropic.fork q8 17 (fun h => Tropic.Op.sub q8 (Slot.t s) q15) fun h => Slot.t s)) (Tropic.fork q8 19 (fun h =>
                               Tropic.Op.sub q8 a x) (Tropic.fork q8 20 (fun h => a) fun h => Tropic.Op.sub q8 y (Slot.t s))))) }) 9 (Tropic.Step.cost q8 (Scale.v (Params.d q2))) 19 rfl rfl
                             have q76 := Tropic.Mag.weak _ _ _ q26 _ _ q74 _ _ q75 (Tropic.Step.cost_lb q8 (Scale.v (Params.d q2))) (Tropic.Step.cmp_z _ _ _ _ q73) q29
                             have q77 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 _ _ _ _ (@Tropic.spot_intro q8 _ 9 _ 19 rfl rfl) (@Tropic.Mag.rightMark q8 _ _ _ q18)) _ q76
                             have q78 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _ q21)) _ q77
                             have q79 := Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _ (@Tropic.spot_intro q8 _ 8 _ 19 rfl rfl) q72 q11 _ q78 (@Tropic.checked q8 _ _ 19 rfl rfl)
                             have q82 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q3.r) (Scale.v q3.h) q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q6))
                             have q83 := Tropic.spot_intro q8 ({ base := 19, env := Tropic.fork q8 10 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => d * q5) (Tropic.fork q8 2 (fun h => d) (Tropic.fork q8 3
                                                                   (fun h => q5) fun h => Tropic.Step.cost q8 q15))) (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q15) (Tropic.fork q8 6 (fun h => q16) fun h => Tropic.Step.cost q8 q16))
                                                                   (Tropic.fork q8 8 (fun h => Scale.v (Params.d q2)) (Tropic.fork q8 9 (fun h => Tropic.Step.cost q8 (Scale.v (Params.d q2))) fun h => q3.bar)))) (Tropic.fork q8 15
                               (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => Scale.v q3.h) fun h => Tropic.Step.cost q8 (Scale.v q3.h)) (Tropic.fork q8 13 (fun h => Scale.v q4) (Tropic.fork q8 14 (fun h => Tropic.Step.cost q8
                               (Scale.v q4)) fun h => x))) (Tropic.fork q8 18 (Tropic.fork q8 16 (fun h => y) (Tropic.fork q8 17 (fun h => Tropic.Op.sub q8 (Slot.t s) q15) fun h => Slot.t s)) (Tropic.fork q8 19 (fun h =>
                               Tropic.Op.sub q8 a x) (Tropic.fork q8 20 (fun h => a) fun h => Tropic.Op.sub q8 y (Slot.t s))))) }) 11 (Scale.v q3.h) 19 rfl rfl
                             have q84 := Tropic.spot_intro q8 ({ base := 19, env := Tropic.fork q8 10 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => d * q5) (Tropic.fork q8 2 (fun h => d) (Tropic.fork q8 3
                                                                   (fun h => q5) fun h => Tropic.Step.cost q8 q15))) (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q15) (Tropic.fork q8 6 (fun h => q16) fun h => Tropic.Step.cost q8 q16))
                                                                   (Tropic.fork q8 8 (fun h => Scale.v (Params.d q2)) (Tropic.fork q8 9 (fun h => Tropic.Step.cost q8 (Scale.v (Params.d q2))) fun h => q3.bar)))) (Tropic.fork q8 15
                               (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => Scale.v q3.h) fun h => Tropic.Step.cost q8 (Scale.v q3.h)) (Tropic.fork q8 13 (fun h => Scale.v q4) (Tropic.fork q8 14 (fun h => Tropic.Step.cost q8
                               (Scale.v q4)) fun h => x))) (Tropic.fork q8 18 (Tropic.fork q8 16 (fun h => y) (Tropic.fork q8 17 (fun h => Tropic.Op.sub q8 (Slot.t s) q15) fun h => Slot.t s)) (Tropic.fork q8 19 (fun h =>
                               Tropic.Op.sub q8 a x) (Tropic.fork q8 20 (fun h => a) fun h => Tropic.Op.sub q8 y (Slot.t s))))) }) 12 (Tropic.Step.cost q8 (Scale.v q3.h)) 19 rfl rfl
                             have q85 := Tropic.Mag.weak _ _ _ q26 _ _ q83 _ _ q84 (Tropic.Step.cost_lb q8 (Scale.v q3.h)) (Tropic.Step.cmp_z _ _ _ _ q82) q29
                             have q86 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 _ _ _ _ (@Tropic.spot_intro q8 _ 12 _ 19 rfl rfl) (@Tropic.Mag.rightMark q8 _ _ _ q17)) _ q85
                             have q87 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _ q21)) _ q86
                             have q88 := Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _ (@Tropic.spot_intro q8 _ 11 _ 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ q6))) q11 _ q87 (@Tropic.checked q8 _ _ 19 rfl rfl)
                             have q89 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q3.h) (Scale.v q4) q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q6))
                             have q90 := Tropic.spot_intro q8 ({ base := 19, env := Tropic.fork q8 10 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => d * q5) (Tropic.fork q8 2 (fun h => d) (Tropic.fork q8 3
                                                                   (fun h => q5) fun h => Tropic.Step.cost q8 q15))) (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q15) (Tropic.fork q8 6 (fun h => q16) fun h => Tropic.Step.cost q8 q16))
                                                                   (Tropic.fork q8 8 (fun h => Scale.v (Params.d q2)) (Tropic.fork q8 9 (fun h => Tropic.Step.cost q8 (Scale.v (Params.d q2))) fun h => q3.bar)))) (Tropic.fork q8 15
                               (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => Scale.v q3.h) fun h => Tropic.Step.cost q8 (Scale.v q3.h)) (Tropic.fork q8 13 (fun h => Scale.v q4) (Tropic.fork q8 14 (fun h => Tropic.Step.cost q8
                               (Scale.v q4)) fun h => x))) (Tropic.fork q8 18 (Tropic.fork q8 16 (fun h => y) (Tropic.fork q8 17 (fun h => Tropic.Op.sub q8 (Slot.t s) q15) fun h => Slot.t s)) (Tropic.fork q8 19 (fun h =>
                               Tropic.Op.sub q8 a x) (Tropic.fork q8 20 (fun h => a) fun h => Tropic.Op.sub q8 y (Slot.t s))))) }) 13 (Scale.v q4) 19 rfl rfl
                             have q91 := Tropic.spot_intro q8 ({ base := 19, env := Tropic.fork q8 10 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => d * q5) (Tropic.fork q8 2 (fun h => d) (Tropic.fork q8 3
                                                                   (fun h => q5) fun h => Tropic.Step.cost q8 q15))) (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q15) (Tropic.fork q8 6 (fun h => q16) fun h => Tropic.Step.cost q8 q16))
                                                                   (Tropic.fork q8 8 (fun h => Scale.v (Params.d q2)) (Tropic.fork q8 9 (fun h => Tropic.Step.cost q8 (Scale.v (Params.d q2))) fun h => q3.bar)))) (Tropic.fork q8 15
                               (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => Scale.v q3.h) fun h => Tropic.Step.cost q8 (Scale.v q3.h)) (Tropic.fork q8 13 (fun h => Scale.v q4) (Tropic.fork q8 14 (fun h => Tropic.Step.cost q8
                               (Scale.v q4)) fun h => x))) (Tropic.fork q8 18 (Tropic.fork q8 16 (fun h => y) (Tropic.fork q8 17 (fun h => Tropic.Op.sub q8 (Slot.t s) q15) fun h => Slot.t s)) (Tropic.fork q8 19 (fun h =>
                               Tropic.Op.sub q8 a x) (Tropic.fork q8 20 (fun h => a) fun h => Tropic.Op.sub q8 y (Slot.t s))))) }) 14 (Tropic.Step.cost q8 (Scale.v q4)) 19 rfl rfl
                             have q92 := Tropic.Mag.weak _ _ _ q26 _ _ q90 _ _ q91 (Tropic.Step.cost_lb q8 (Scale.v q4)) (Tropic.Step.cmp_z _ _ _ _ q89) q29
                             have q93 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 _ _ _ _ (@Tropic.spot_intro q8 _ 14 _ 19 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q19)) _ q92
                             have q94 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _ q21)) _ q93
                             have q95 := Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _ (@Tropic.spot_intro q8 _ 13 _ 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@And.right _ _ q6))) q11 _ q94 (@Tropic.checked q8 _ _ 19 rfl rfl)
                             have q97 := fun (q1 : ¬Scale.Mod q4 (d * q5)) => have q14 := (fun (q12 : Tropic.Good q8 false false d) => Tropic.Step.cmp_z q8 (Scale.v q4) (d * q5) q9 q1 (Tropic.Step.prod_left q8 d q5 (d * q5) rfl q12) :);
                               have q22 := (Tropic.Mag.weak _ _ _ _ _ _ q20 _ _ q21 md q14 (Tropic.Mag.leftMark _ _ _ _ q19) :); have q23 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8
                               (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Scale.v q4) q15) q16) (Scale.v (Params.d q2))) (Scale.v q3.r)) (Scale.v q3.h)) _ (@Tropic.Mag.ofMul q8 _ d _ q20 q5 _ (@Tropic.spot_intro q8 _ 3 q5 19 rfl rfl) _ _
                               (@Tropic.spot_intro q8 _ 1 _ 19 rfl rfl) rfl (@Tropic.Step.cmp_z q8 _ _ q9 q1)) :); have q60 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q23 _ q22) _ q59 :);
                               have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _ q61 q1 q11 _ q60 q62 :); have q80 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q63 q71) q79 :); have q81 := (Tropic.Mag.joinOut _ _ _ _ q80
                               (@Tropic.Mag.forceOut q8 _ _ _ q9 _ q21 _ _ (@Tropic.spot_intro q8 _ 10 _ 19 rfl rfl) q10 q11 _ (@Tropic.Mag.weak q8 _ _ _ _ _ (@Tropic.spot_intro q8 _ 10 _ 19 rfl rfl) q9 _ q21 (And.left q6)
                               (Tropic.Step.cmp_z _ _ _ _ q10) (@Tropic.Mag.rightMark q8 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q17))) (@Tropic.checked q8 _ _ 19 rfl rfl)) :); have q96 := (Tropic.Mag.joinOut _ _ _ _
                               (Tropic.Mag.joinOut _ _ _ _ q81 q88) q95 :); (Tropic.Mag.finish _ _ q96 :)
                             exact Classical.byContradiction q97)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                        let q2 := z.toParams
                                                                        let q3 := q2.toSettings
                                                                        let q4 := q3.G
                                                                        let q5 := y - x
                                                                        let q6 := c * q5 ^ 2
                                                                        have q7 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                        have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                        let q9 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                                                                        let q10 := Scale.v (Params.d q2)
                                                                        let q11 := Tropic.Step.one q9
                                                                        have q12 := @Iff.mp _ (¬Tropic.Cmp q9 q10 q3.bar q11) (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))
                                                                        let q13 := Scale.v q3.r
                                                                        have q14 := Tropic.Step.cmp_link q9 q13 q3.bar q11 (And.left q7) (Tropic.Step.cmp_z _ _ _ _ q12)
                                                                        have q17 := fun (q15 : Tropic.Good q9 false false q5) => have q16 := (@Iff.mpr _ (Tropic.Good q9 true true q5) (Tropic.Op.leSub q9 y x)
                                                                          (Tropic.Step.of_zero q9 q5 true q15) :); (Iff.mp (Tropic.Op.ltNot q9 x y) j q16 :)
                                                                        let q18 := Params.slotCap q2
                                                                        let q19 := Params.floorWide q2
                                                                        let q20 := Scale.v q4
                                                                        have q21 := Tropic.spot_intro q9 (({ base := 21, env := Tropic.fork q9 10 (Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q11) fun h => q6)
                                                                                                               (Tropic.fork q9 2 (fun h => q5) (Tropic.fork q9 3 (fun h => q5 ^ 2) fun h => c))) (Tropic.fork q9 7 (Tropic.fork q9 5 (fun h =>
                                                                                                               Tropic.Step.cost q9 q18) (Tropic.fork q9 6 (fun h => q18) fun h => q19)) (Tropic.fork q9 8 (fun h => Tropic.Step.cost q9 q19)
                                                                                                               (Tropic.fork q9 9 (fun h => q10) fun h => Tropic.Step.cost q9 q10)))) (Tropic.fork q9 16 (Tropic.fork q9 13 (Tropic.fork q9 11
                                                                          (fun h => q3.bar) (Tropic.fork q9 12 (fun h => Scale.v q3.h) fun h => Tropic.Step.cost q9 (Scale.v q3.h))) (Tropic.fork q9 14 (fun h => q20) (Tropic.fork q9 15
                                                                          (fun h => Tropic.Step.cost q9 q20) fun h => x))) (Tropic.fork q9 19 (Tropic.fork q9 17 (fun h => y) (Tropic.fork q9 18 (fun h => Tropic.Op.sub q9 (Slot.t s) q18)
                                                                          fun h => Slot.t s)) (Tropic.fork q9 20 (fun h => Tropic.Op.sub q9 a x) (Tropic.fork q9 21 (fun h => a) fun h => Tropic.Op.sub q9 y
                                                                          (Slot.t s))))) } : (Tropic.Basis q9)) :) 2 q5 21 rfl rfl
                                                                        have q22 := Tropic.spot_intro q9 (({ base := 21, env := Tropic.fork q9 10 (Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q11) fun h => q6)
                                                                                                               (Tropic.fork q9 2 (fun h => q5) (Tropic.fork q9 3 (fun h => q5 ^ 2) fun h => c))) (Tropic.fork q9 7 (Tropic.fork q9 5 (fun h =>
                                                                                                               Tropic.Step.cost q9 q18) (Tropic.fork q9 6 (fun h => q18) fun h => q19)) (Tropic.fork q9 8 (fun h => Tropic.Step.cost q9 q19)
                                                                                                               (Tropic.fork q9 9 (fun h => q10) fun h => Tropic.Step.cost q9 q10)))) (Tropic.fork q9 16 (Tropic.fork q9 13 (Tropic.fork q9 11
                                                                          (fun h => q3.bar) (Tropic.fork q9 12 (fun h => Scale.v q3.h) fun h => Tropic.Step.cost q9 (Scale.v q3.h))) (Tropic.fork q9 14 (fun h => q20) (Tropic.fork q9 15
                                                                          (fun h => Tropic.Step.cost q9 q20) fun h => x))) (Tropic.fork q9 19 (Tropic.fork q9 17 (fun h => y) (Tropic.fork q9 18 (fun h => Tropic.Op.sub q9 (Slot.t s) q18)
                                                                          fun h => Slot.t s)) (Tropic.fork q9 20 (fun h => Tropic.Op.sub q9 a x) (Tropic.fork q9 21 (fun h => a) fun h => Tropic.Op.sub q9 y
                                                                          (Slot.t s))))) } : (Tropic.Basis q9)) :) 3 (q5 ^ 2 :) 21 rfl rfl
                                                                        have q23 := Tropic.Mag.ofPow _ _ _ _ q21 _ _ q22 _ (@Eq.refl (NSA.Obj.El (fixed ℝ)) (q5 ^ 2 :)) q17
                                                                        have q24 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 q20 q18) q19) q10) q13)
                                                                          (Scale.v q3.h)) _ q23
                                                                        have q28 := Tropic.Mag.rootMark q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 q20 q18) q19) q10) q13)
                                                                          (Scale.v q3.h))
                                                                        have q29 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q28)
                                                                        have q30 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q29)
                                                                        have q31 := Tropic.spot_intro q9 (({ base := 21, env := Tropic.fork q9 10 (Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q11) fun h => q6)
                                                                                                               (Tropic.fork q9 2 (fun h => q5) (Tropic.fork q9 3 (fun h => q5 ^ 2) fun h => c))) (Tropic.fork q9 7 (Tropic.fork q9 5 (fun h =>
                                                                                                               Tropic.Step.cost q9 q18) (Tropic.fork q9 6 (fun h => q18) fun h => q19)) (Tropic.fork q9 8 (fun h => Tropic.Step.cost q9 q19)
                                                                                                               (Tropic.fork q9 9 (fun h => q10) fun h => Tropic.Step.cost q9 q10)))) (Tropic.fork q9 16 (Tropic.fork q9 13 (Tropic.fork q9 11
                                                                          (fun h => q3.bar) (Tropic.fork q9 12 (fun h => Scale.v q3.h) fun h => Tropic.Step.cost q9 (Scale.v q3.h))) (Tropic.fork q9 14 (fun h => q20) (Tropic.fork q9 15
                                                                          (fun h => Tropic.Step.cost q9 q20) fun h => x))) (Tropic.fork q9 19 (Tropic.fork q9 17 (fun h => y) (Tropic.fork q9 18 (fun h => Tropic.Op.sub q9 (Slot.t s) q18)
                                                                          fun h => Slot.t s)) (Tropic.fork q9 20 (fun h => Tropic.Op.sub q9 a x) (Tropic.fork q9 21 (fun h => a) fun h => Tropic.Op.sub q9 y
                                                                          (Slot.t s))))) } : (Tropic.Basis q9)) :) 4 c 21 rfl rfl
                                                                        have q32 := Tropic.spot_intro q9 (({ base := 21, env := Tropic.fork q9 10 (Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q11) fun h => q6)
                                                                                                               (Tropic.fork q9 2 (fun h => q5) (Tropic.fork q9 3 (fun h => q5 ^ 2) fun h => c))) (Tropic.fork q9 7 (Tropic.fork q9 5 (fun h =>
                                                                                                               Tropic.Step.cost q9 q18) (Tropic.fork q9 6 (fun h => q18) fun h => q19)) (Tropic.fork q9 8 (fun h => Tropic.Step.cost q9 q19)
                                                                                                               (Tropic.fork q9 9 (fun h => q10) fun h => Tropic.Step.cost q9 q10)))) (Tropic.fork q9 16 (Tropic.fork q9 13 (Tropic.fork q9 11
                                                                          (fun h => q3.bar) (Tropic.fork q9 12 (fun h => Scale.v q3.h) fun h => Tropic.Step.cost q9 (Scale.v q3.h))) (Tropic.fork q9 14 (fun h => q20) (Tropic.fork q9 15
                                                                          (fun h => Tropic.Step.cost q9 q20) fun h => x))) (Tropic.fork q9 19 (Tropic.fork q9 17 (fun h => y) (Tropic.fork q9 18 (fun h => Tropic.Op.sub q9 (Slot.t s) q18)
                                                                          fun h => Slot.t s)) (Tropic.fork q9 20 (fun h => Tropic.Op.sub q9 a x) (Tropic.fork q9 21 (fun h => a) fun h => Tropic.Op.sub q9 y
                                                                          (Slot.t s))))) } : (Tropic.Basis q9)) :) 0 q11 21 rfl rfl
                                                                        let q35 := Scale.v q3.u
                                                                        have q36 := @Iff.mp _ (¬Tropic.Cmp q9 q35 q18 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                                        let q37 := Tropic.Step.two q9
                                                                        have q38 := Tropic.spot_intro q9 (({ base := 21, env := Tropic.fork q9 10 (Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q11) fun h => q6)
                                                                                                               (Tropic.fork q9 2 (fun h => q5) (Tropic.fork q9 3 (fun h => q5 ^ 2) fun h => c))) (Tropic.fork q9 7 (Tropic.fork q9 5 (fun h =>
                                                                                                               Tropic.Step.cost q9 q18) (Tropic.fork q9 6 (fun h => q18) fun h => q19)) (Tropic.fork q9 8 (fun h => Tropic.Step.cost q9 q19)
                                                                                                               (Tropic.fork q9 9 (fun h => q10) fun h => Tropic.Step.cost q9 q10)))) (Tropic.fork q9 16 (Tropic.fork q9 13 (Tropic.fork q9 11
                                                                          (fun h => q3.bar) (Tropic.fork q9 12 (fun h => Scale.v q3.h) fun h => Tropic.Step.cost q9 (Scale.v q3.h))) (Tropic.fork q9 14 (fun h => q20) (Tropic.fork q9 15
                                                                          (fun h => Tropic.Step.cost q9 q20) fun h => x))) (Tropic.fork q9 19 (Tropic.fork q9 17 (fun h => y) (Tropic.fork q9 18 (fun h => Tropic.Op.sub q9 (Slot.t s) q18)
                                                                          fun h => Slot.t s)) (Tropic.fork q9 20 (fun h => Tropic.Op.sub q9 a x) (Tropic.fork q9 21 (fun h => a) fun h => Tropic.Op.sub q9 y
                                                                          (Slot.t s))))) } : (Tropic.Basis q9)) :) 6 q18 21 rfl rfl
                                                                        have q39 := Tropic.spot_intro q9 (({ base := 21, env := Tropic.fork q9 10 (Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q11) fun h => q6)
                                                                                                               (Tropic.fork q9 2 (fun h => q5) (Tropic.fork q9 3 (fun h => q5 ^ 2) fun h => c))) (Tropic.fork q9 7 (Tropic.fork q9 5 (fun h =>
                                                                                                               Tropic.Step.cost q9 q18) (Tropic.fork q9 6 (fun h => q18) fun h => q19)) (Tropic.fork q9 8 (fun h => Tropic.Step.cost q9 q19)
                                                                                                               (Tropic.fork q9 9 (fun h => q10) fun h => Tropic.Step.cost q9 q10)))) (Tropic.fork q9 16 (Tropic.fork q9 13 (Tropic.fork q9 11
                                                                          (fun h => q3.bar) (Tropic.fork q9 12 (fun h => Scale.v q3.h) fun h => Tropic.Step.cost q9 (Scale.v q3.h))) (Tropic.fork q9 14 (fun h => q20) (Tropic.fork q9 15
                                                                          (fun h => Tropic.Step.cost q9 q20) fun h => x))) (Tropic.fork q9 19 (Tropic.fork q9 17 (fun h => y) (Tropic.fork q9 18 (fun h => Tropic.Op.sub q9 (Slot.t s) q18)
                                                                          fun h => Slot.t s)) (Tropic.fork q9 20 (fun h => Tropic.Op.sub q9 a x) (Tropic.fork q9 21 (fun h => a) fun h => Tropic.Op.sub q9 y
                                                                          (Slot.t s))))) } : (Tropic.Basis q9)) :) 5 (Tropic.Step.cost q9 q18) 21 rfl rfl
                                                                        have q40 := Tropic.Mag.twoMark q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 q20 q18) q19) q10) q13)
                                                                          (Scale.v q3.h))
                                                                        have q41 := Tropic.Mag.weak _ _ _ q37 _ _ q38 _ _ q39 (Tropic.Step.cost_lb q9 q18) (Tropic.Step.cmp_z _ _ _ _ q36) q40
                                                                        have q43 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 _ _ (@Tropic.Lin.radd q9 _ q5 _ q21 x _ (@Tropic.spot_intro q9 _ 16 x 21 rfl rfl) y _
                                                                          (@Tropic.spot_intro q9 _ 17 y 21 rfl rfl) (@Tropic.Op.subRow q9 y x))) _ (@Tropic.Lin.radd q9 _ _ _ (@Tropic.spot_intro q9 _ 18 _ 21 rfl rfl) q18 _ q38 _ _
                                                                          (@Tropic.spot_intro q9 _ 19 _ 21 rfl rfl) (@Tropic.Op.subRow q9 _ q18))
                                                                        have q44 := Tropic.Lin.rzPlus _ _ _ q43 _ (@Tropic.Lin.rzPlus q9 _ _ (@Tropic.Lin.radd q9 _ _ _ (@Tropic.spot_intro q9 _ 20 _ 21 rfl rfl) x _
                                                                          (@Tropic.spot_intro q9 _ 16 x 21 rfl rfl) a _ (@Tropic.spot_intro q9 _ 21 a 21 rfl rfl) (@Tropic.Op.subRow q9 a x)) _ (@Tropic.Lin.radd q9 _ _ _
                                                                          (@Tropic.spot_intro q9 _ 22 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q9 _ 19 _ 21 rfl rfl) y _ (@Tropic.spot_intro q9 _ 17 y 21 rfl rfl) (@Tropic.Op.subRow q9 y _)))
                                                                        have q45 := Tropic.spot_intro q9 (({ base := 21, env := Tropic.fork q9 10 (Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q11) fun h => q6)
                                                                                                               (Tropic.fork q9 2 (fun h => q5) (Tropic.fork q9 3 (fun h => q5 ^ 2) fun h => c))) (Tropic.fork q9 7 (Tropic.fork q9 5 (fun h =>
                                                                                                               Tropic.Step.cost q9 q18) (Tropic.fork q9 6 (fun h => q18) fun h => q19)) (Tropic.fork q9 8 (fun h => Tropic.Step.cost q9 q19)
                                                                                                               (Tropic.fork q9 9 (fun h => q10) fun h => Tropic.Step.cost q9 q10)))) (Tropic.fork q9 16 (Tropic.fork q9 13 (Tropic.fork q9 11
                                                                          (fun h => q3.bar) (Tropic.fork q9 12 (fun h => Scale.v q3.h) fun h => Tropic.Step.cost q9 (Scale.v q3.h))) (Tropic.fork q9 14 (fun h => q20) (Tropic.fork q9 15
                                                                          (fun h => Tropic.Step.cost q9 q20) fun h => x))) (Tropic.fork q9 19 (Tropic.fork q9 17 (fun h => y) (Tropic.fork q9 18 (fun h => Tropic.Op.sub q9 (Slot.t s) q18)
                                                                          fun h => Slot.t s)) (Tropic.fork q9 20 (fun h => Tropic.Op.sub q9 a x) (Tropic.fork q9 21 (fun h => a) fun h => Tropic.Op.sub q9 y
                                                                          (Slot.t s))))) } : (Tropic.Basis q9)) :) 18 (Tropic.Op.sub q9 (Slot.t s) q18) 21 rfl rfl
                                                                        have q46 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 (Slot.t s) q18)) (Tropic.Op.leSub q9 (Slot.t s) q18) (@And.right _ _ (@And.right _ _ sl))
                                                                        have q51 := fun (q49 : ¬Tropic.Good q9 true false a) => @Iff.mp (0 < a) (¬Tropic.Good q9 true true a) (Tropic.Op.ltNot q9 (Tropic.Step.zero q9) a) (@And.left _ _ ax)
                                                                          (Tropic.Step.sign_cover _ _ q49)
                                                                        have q52 := Tropic.spot_intro q9 (({ base := 21, env := Tropic.fork q9 10 (Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q11) fun h => q6)
                                                                                                               (Tropic.fork q9 2 (fun h => q5) (Tropic.fork q9 3 (fun h => q5 ^ 2) fun h => c))) (Tropic.fork q9 7 (Tropic.fork q9 5 (fun h =>
                                                                                                               Tropic.Step.cost q9 q18) (Tropic.fork q9 6 (fun h => q18) fun h => q19)) (Tropic.fork q9 8 (fun h => Tropic.Step.cost q9 q19)
                                                                                                               (Tropic.fork q9 9 (fun h => q10) fun h => Tropic.Step.cost q9 q10)))) (Tropic.fork q9 16 (Tropic.fork q9 13 (Tropic.fork q9 11
                                                                          (fun h => q3.bar) (Tropic.fork q9 12 (fun h => Scale.v q3.h) fun h => Tropic.Step.cost q9 (Scale.v q3.h))) (Tropic.fork q9 14 (fun h => q20) (Tropic.fork q9 15
                                                                          (fun h => Tropic.Step.cost q9 q20) fun h => x))) (Tropic.fork q9 19 (Tropic.fork q9 17 (fun h => y) (Tropic.fork q9 18 (fun h => Tropic.Op.sub q9 (Slot.t s) q18)
                                                                          fun h => Slot.t s)) (Tropic.fork q9 20 (fun h => Tropic.Op.sub q9 a x) (Tropic.fork q9 21 (fun h => a) fun h => Tropic.Op.sub q9 y
                                                                          (Slot.t s))))) } : (Tropic.Basis q9)) :) 21 a 21 rfl rfl
                                                                        have q53 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ q52 (Classical.byContradiction q51)
                                                                        have q54 := Tropic.spot_intro q9 (({ base := 21, env := Tropic.fork q9 10 (Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q11) fun h => q6)
                                                                                                               (Tropic.fork q9 2 (fun h => q5) (Tropic.fork q9 3 (fun h => q5 ^ 2) fun h => c))) (Tropic.fork q9 7 (Tropic.fork q9 5 (fun h =>
                                                                                                               Tropic.Step.cost q9 q18) (Tropic.fork q9 6 (fun h => q18) fun h => q19)) (Tropic.fork q9 8 (fun h => Tropic.Step.cost q9 q19)
                                                                                                               (Tropic.fork q9 9 (fun h => q10) fun h => Tropic.Step.cost q9 q10)))) (Tropic.fork q9 16 (Tropic.fork q9 13 (Tropic.fork q9 11
                                                                          (fun h => q3.bar) (Tropic.fork q9 12 (fun h => Scale.v q3.h) fun h => Tropic.Step.cost q9 (Scale.v q3.h))) (Tropic.fork q9 14 (fun h => q20) (Tropic.fork q9 15
                                                                          (fun h => Tropic.Step.cost q9 q20) fun h => x))) (Tropic.fork q9 19 (Tropic.fork q9 17 (fun h => y) (Tropic.fork q9 18 (fun h => Tropic.Op.sub q9 (Slot.t s) q18)
                                                                          fun h => Slot.t s)) (Tropic.fork q9 20 (fun h => Tropic.Op.sub q9 a x) (Tropic.fork q9 21 (fun h => a) fun h => Tropic.Op.sub q9 y
                                                                          (Slot.t s))))) } : (Tropic.Basis q9)) :) 20 (Tropic.Op.sub q9 a x) 21 rfl rfl
                                                                        have q55 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 a x)) (Tropic.Op.leSub q9 a x) i
                                                                        have q56 := Tropic.spot_intro q9 (({ base := 21, env := Tropic.fork q9 10 (Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q11) fun h => q6)
                                                                                                               (Tropic.fork q9 2 (fun h => q5) (Tropic.fork q9 3 (fun h => q5 ^ 2) fun h => c))) (Tropic.fork q9 7 (Tropic.fork q9 5 (fun h =>
                                                                                                               Tropic.Step.cost q9 q18) (Tropic.fork q9 6 (fun h => q18) fun h => q19)) (Tropic.fork q9 8 (fun h => Tropic.Step.cost q9 q19)
                                                                                                               (Tropic.fork q9 9 (fun h => q10) fun h => Tropic.Step.cost q9 q10)))) (Tropic.fork q9 16 (Tropic.fork q9 13 (Tropic.fork q9 11
                                                                          (fun h => q3.bar) (Tropic.fork q9 12 (fun h => Scale.v q3.h) fun h => Tropic.Step.cost q9 (Scale.v q3.h))) (Tropic.fork q9 14 (fun h => q20) (Tropic.fork q9 15
                                                                          (fun h => Tropic.Step.cost q9 q20) fun h => x))) (Tropic.fork q9 19 (Tropic.fork q9 17 (fun h => y) (Tropic.fork q9 18 (fun h => Tropic.Op.sub q9 (Slot.t s) q18)
                                                                          fun h => Slot.t s)) (Tropic.fork q9 20 (fun h => Tropic.Op.sub q9 a x) (Tropic.fork q9 21 (fun h => a) fun h => Tropic.Op.sub q9 y
                                                                          (Slot.t s))))) } : (Tropic.Basis q9)) :) 22 (Tropic.Op.sub q9 y (Slot.t s)) 21 rfl rfl
                                                                        have q57 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 y (Slot.t s))) (Tropic.Op.leSub q9 y (Slot.t s)) l
                                                                        have q58 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 20))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q54 q55) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                          (Nat.pow 21 22))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q56 q57)
                                                                        have q59 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 21)) q53 _ q58
                                                                        have q62 := fun (q60 : Tropic.Good q9 true true q5) => Iff.mp (Tropic.Op.ltNot q9 x y) j (@Iff.mpr _ _ (Tropic.Op.leSub q9 y x) q60)
                                                                        have q64 := fun (q42 : ¬Tropic.Promo q9 true q5 q18) => have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))
                                                                          (@Tropic.Lin.ofNotPromo q9 _ q5 _ q18 _ q38 q42) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 18))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q45 q46) :);
                                                                          have q48 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q44) _ q47 :);
                                                                          (Tropic.Lin.finish q9 (({ base := 21, env := Tropic.fork q9 10 (Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q11) fun h => q6) (Tropic.fork q9 2
                                                                                                      (fun h => q5) (Tropic.fork q9 3 (fun h => q5 ^ 2) fun h => c))) (Tropic.fork q9 7 (Tropic.fork q9 5 (fun h => Tropic.Step.cost q9 q18)
                                                                                                      (Tropic.fork q9 6 (fun h => q18) fun h => q19)) (Tropic.fork q9 8 (fun h => Tropic.Step.cost q9 q19) (Tropic.fork q9 9 (fun h => q10)
                                                                                                      fun h => Tropic.Step.cost q9 q10)))) (Tropic.fork q9 16 (Tropic.fork q9 13 (Tropic.fork q9 11 (fun h => q3.bar) (Tropic.fork q9 12
                                                                             (fun h => Scale.v q3.h) fun h => Tropic.Step.cost q9 (Scale.v q3.h))) (Tropic.fork q9 14 (fun h => q20) (Tropic.fork q9 15 (fun h => Tropic.Step.cost q9 q20)
                                                                             fun h => x))) (Tropic.fork q9 19 (Tropic.fork q9 17 (fun h => y) (Tropic.fork q9 18 (fun h => Tropic.Op.sub q9 (Slot.t s) q18) fun h => Slot.t s))
                                                                             (Tropic.fork q9 20 (fun h => Tropic.Op.sub q9 a x) (Tropic.fork q9 21 (fun h => a) fun h => Tropic.Op.sub q9 y
                                                                             (Slot.t s))))) } : (Tropic.Basis q9)) :) true q5 true (Tropic.Pack.spot (Nat.pow 21 2)) q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 16))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                             (Nat.pow 21 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 18)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                             (Nat.pow 21 19))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 20)) (Tropic.Pack.spot (Nat.pow 21 16))) (Tropic.Pack.swap
                                                                             (Tropic.Pack.spot (Nat.pow 21 21)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 22)) (Tropic.Pack.spot (Nat.pow 21 19))) (Tropic.Pack.swap
                                                                             (Tropic.Pack.spot (Nat.pow 21 17)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                             (Nat.pow 21 18))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 21)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 20))) (Tropic.Pack.swap
                                                                             (Tropic.Pack.spot (Nat.pow 21 22)))))) (Tropic.Lin.plus _ _ _ _ _ q48 _ q59) 0 (@Tropic.checked q9 _ _ 21 rfl rfl) q62 :)
                                                                        have q65 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q64)
                                                                        have q66 := Tropic.Mag.weak _ _ _ q37 _ _ q21 _ _ q38 q65 q17 q40
                                                                        have q67 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q41 2) _ (Tropic.Mag.times _ _ _ _ q66 2)
                                                                        have q68 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q9 _ _ _ (@Tropic.Mag.marked q9 _ _ q18 _ (@Tropic.spot_intro q9 _ 5 _ 21 rfl rfl)
                                                                          (@Tropic.Mag.rightMark q9 _ q20 q18 q30)) 2) _ q67
                                                                        have q70 := Tropic.spot_intro q9 (({ base := 21, env := Tropic.fork q9 10 (Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q11) fun h => q6)
                                                                                                               (Tropic.fork q9 2 (fun h => q5) (Tropic.fork q9 3 (fun h => q5 ^ 2) fun h => c))) (Tropic.fork q9 7 (Tropic.fork q9 5 (fun h =>
                                                                                                               Tropic.Step.cost q9 q18) (Tropic.fork q9 6 (fun h => q18) fun h => q19)) (Tropic.fork q9 8 (fun h => Tropic.Step.cost q9 q19)
                                                                                                               (Tropic.fork q9 9 (fun h => q10) fun h => Tropic.Step.cost q9 q10)))) (Tropic.fork q9 16 (Tropic.fork q9 13 (Tropic.fork q9 11
                                                                          (fun h => q3.bar) (Tropic.fork q9 12 (fun h => Scale.v q3.h) fun h => Tropic.Step.cost q9 (Scale.v q3.h))) (Tropic.fork q9 14 (fun h => q20) (Tropic.fork q9 15
                                                                          (fun h => Tropic.Step.cost q9 q20) fun h => x))) (Tropic.fork q9 19 (Tropic.fork q9 17 (fun h => y) (Tropic.fork q9 18 (fun h => Tropic.Op.sub q9 (Slot.t s) q18)
                                                                          fun h => Slot.t s)) (Tropic.fork q9 20 (fun h => Tropic.Op.sub q9 a x) (Tropic.fork q9 21 (fun h => a) fun h => Tropic.Op.sub q9 y
                                                                          (Slot.t s))))) } : (Tropic.Basis q9)) :) 1 q6 21 rfl rfl
                                                                        have q71 := Tropic.checked q9 (({ base := 21, env := Tropic.fork q9 10 (Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q11) fun h => q6)
                                                                                                            (Tropic.fork q9 2 (fun h => q5) (Tropic.fork q9 3 (fun h => q5 ^ 2) fun h => c))) (Tropic.fork q9 7 (Tropic.fork q9 5 (fun h =>
                                                                                                            Tropic.Step.cost q9 q18) (Tropic.fork q9 6 (fun h => q18) fun h => q19)) (Tropic.fork q9 8 (fun h => Tropic.Step.cost q9 q19)
                                                                                                            (Tropic.fork q9 9 (fun h => q10) fun h => Tropic.Step.cost q9 q10)))) (Tropic.fork q9 16 (Tropic.fork q9 13 (Tropic.fork q9 11
                                                                          (fun h => q3.bar) (Tropic.fork q9 12 (fun h => Scale.v q3.h) fun h => Tropic.Step.cost q9 (Scale.v q3.h))) (Tropic.fork q9 14 (fun h => q20) (Tropic.fork q9 15
                                                                          (fun h => Tropic.Step.cost q9 q20) fun h => x))) (Tropic.fork q9 19 (Tropic.fork q9 17 (fun h => y) (Tropic.fork q9 18 (fun h => Tropic.Op.sub q9 (Slot.t s) q18)
                                                                          fun h => Slot.t s)) (Tropic.fork q9 20 (fun h => Tropic.Op.sub q9 a x) (Tropic.fork q9 21 (fun h => a) fun h => Tropic.Op.sub q9 y
                                                                          (Slot.t s))))) } : (Tropic.Basis q9)) :) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))))
                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 2)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))))
                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                          (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))))) (Tropic.Pack.plus (Tropic.Pack.times
                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.swap
                                                                          (Tropic.Pack.spot (Nat.pow 21 6)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                          (Nat.pow 21 2)))) 2))))) 21 rfl rfl
                                                                        have q73 := @Iff.mp _ (¬Tropic.Cmp q9 q18 q19 q11) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                                        have q74 := @Iff.mp _ (¬Tropic.Cmp q9 q35 q19 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                                        have q75 := Tropic.spot_intro q9 (({ base := 21, env := Tropic.fork q9 10 (Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q11) fun h => q6)
                                                                                                               (Tropic.fork q9 2 (fun h => q5) (Tropic.fork q9 3 (fun h => q5 ^ 2) fun h => c))) (Tropic.fork q9 7 (Tropic.fork q9 5 (fun h =>
                                                                                                               Tropic.Step.cost q9 q18) (Tropic.fork q9 6 (fun h => q18) fun h => q19)) (Tropic.fork q9 8 (fun h => Tropic.Step.cost q9 q19)
                                                                                                               (Tropic.fork q9 9 (fun h => q10) fun h => Tropic.Step.cost q9 q10)))) (Tropic.fork q9 16 (Tropic.fork q9 13 (Tropic.fork q9 11
                                                                          (fun h => q3.bar) (Tropic.fork q9 12 (fun h => Scale.v q3.h) fun h => Tropic.Step.cost q9 (Scale.v q3.h))) (Tropic.fork q9 14 (fun h => q20) (Tropic.fork q9 15
                                                                          (fun h => Tropic.Step.cost q9 q20) fun h => x))) (Tropic.fork q9 19 (Tropic.fork q9 17 (fun h => y) (Tropic.fork q9 18 (fun h => Tropic.Op.sub q9 (Slot.t s) q18)
                                                                          fun h => Slot.t s)) (Tropic.fork q9 20 (fun h => Tropic.Op.sub q9 a x) (Tropic.fork q9 21 (fun h => a) fun h => Tropic.Op.sub q9 y
                                                                          (Slot.t s))))) } : (Tropic.Basis q9)) :) 7 q19 21 rfl rfl
                                                                        have q76 := Tropic.spot_intro q9 (({ base := 21, env := Tropic.fork q9 10 (Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q11) fun h => q6)
                                                                                                               (Tropic.fork q9 2 (fun h => q5) (Tropic.fork q9 3 (fun h => q5 ^ 2) fun h => c))) (Tropic.fork q9 7 (Tropic.fork q9 5 (fun h =>
                                                                                                               Tropic.Step.cost q9 q18) (Tropic.fork q9 6 (fun h => q18) fun h => q19)) (Tropic.fork q9 8 (fun h => Tropic.Step.cost q9 q19)
                                                                                                               (Tropic.fork q9 9 (fun h => q10) fun h => Tropic.Step.cost q9 q10)))) (Tropic.fork q9 16 (Tropic.fork q9 13 (Tropic.fork q9 11
                                                                          (fun h => q3.bar) (Tropic.fork q9 12 (fun h => Scale.v q3.h) fun h => Tropic.Step.cost q9 (Scale.v q3.h))) (Tropic.fork q9 14 (fun h => q20) (Tropic.fork q9 15
                                                                          (fun h => Tropic.Step.cost q9 q20) fun h => x))) (Tropic.fork q9 19 (Tropic.fork q9 17 (fun h => y) (Tropic.fork q9 18 (fun h => Tropic.Op.sub q9 (Slot.t s) q18)
                                                                          fun h => Slot.t s)) (Tropic.fork q9 20 (fun h => Tropic.Op.sub q9 a x) (Tropic.fork q9 21 (fun h => a) fun h => Tropic.Op.sub q9 y
                                                                          (Slot.t s))))) } : (Tropic.Basis q9)) :) 8 (Tropic.Step.cost q9 q19) 21 rfl rfl
                                                                        have q77 := Tropic.Mag.weak _ _ _ q37 _ _ q75 _ _ q76 (Tropic.Step.cost_lb q9 q19) (Tropic.Step.cmp_z _ _ _ _ q74) q40
                                                                        have q78 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q9 _ _ q19 _ (@Tropic.spot_intro q9 _ 8 _ 21 rfl rfl) (@Tropic.Mag.rightMark q9 _ _ q19
                                                                          (Tropic.Mag.leftMark _ _ _ _ q29))) _ q77
                                                                        have q79 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ _ _ (@Tropic.Mag.ofOne q9 _ _ q32)) _ q78
                                                                        have q80 := Tropic.Mag.forceOut _ _ _ _ _ _ q32 _ _ (@Tropic.spot_intro q9 _ 7 q19 21 rfl rfl) q73 q14 _ q79 (@Tropic.checked q9 _ _ 21 rfl rfl)
                                                                        have q81 := @Iff.mp _ (¬Tropic.Cmp q9 q19 q10 q11) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                                        have q82 := @Iff.mp _ (¬Tropic.Cmp q9 q35 q10 q11) (@Iff.refl _) (@And.left _ _ (@Params.gaps_d q2))
                                                                        have q83 := Tropic.spot_intro q9 (({ base := 21, env := Tropic.fork q9 10 (Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q11) fun h => q6)
                                                                                                               (Tropic.fork q9 2 (fun h => q5) (Tropic.fork q9 3 (fun h => q5 ^ 2) fun h => c))) (Tropic.fork q9 7 (Tropic.fork q9 5 (fun h =>
                                                                                                               Tropic.Step.cost q9 q18) (Tropic.fork q9 6 (fun h => q18) fun h => q19)) (Tropic.fork q9 8 (fun h => Tropic.Step.cost q9 q19)
                                                                                                               (Tropic.fork q9 9 (fun h => q10) fun h => Tropic.Step.cost q9 q10)))) (Tropic.fork q9 16 (Tropic.fork q9 13 (Tropic.fork q9 11
                                                                          (fun h => q3.bar) (Tropic.fork q9 12 (fun h => Scale.v q3.h) fun h => Tropic.Step.cost q9 (Scale.v q3.h))) (Tropic.fork q9 14 (fun h => q20) (Tropic.fork q9 15
                                                                          (fun h => Tropic.Step.cost q9 q20) fun h => x))) (Tropic.fork q9 19 (Tropic.fork q9 17 (fun h => y) (Tropic.fork q9 18 (fun h => Tropic.Op.sub q9 (Slot.t s) q18)
                                                                          fun h => Slot.t s)) (Tropic.fork q9 20 (fun h => Tropic.Op.sub q9 a x) (Tropic.fork q9 21 (fun h => a) fun h => Tropic.Op.sub q9 y
                                                                          (Slot.t s))))) } : (Tropic.Basis q9)) :) 9 q10 21 rfl rfl
                                                                        have q84 := Tropic.spot_intro q9 (({ base := 21, env := Tropic.fork q9 10 (Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q11) fun h => q6)
                                                                                                               (Tropic.fork q9 2 (fun h => q5) (Tropic.fork q9 3 (fun h => q5 ^ 2) fun h => c))) (Tropic.fork q9 7 (Tropic.fork q9 5 (fun h =>
                                                                                                               Tropic.Step.cost q9 q18) (Tropic.fork q9 6 (fun h => q18) fun h => q19)) (Tropic.fork q9 8 (fun h => Tropic.Step.cost q9 q19)
                                                                                                               (Tropic.fork q9 9 (fun h => q10) fun h => Tropic.Step.cost q9 q10)))) (Tropic.fork q9 16 (Tropic.fork q9 13 (Tropic.fork q9 11
                                                                          (fun h => q3.bar) (Tropic.fork q9 12 (fun h => Scale.v q3.h) fun h => Tropic.Step.cost q9 (Scale.v q3.h))) (Tropic.fork q9 14 (fun h => q20) (Tropic.fork q9 15
                                                                          (fun h => Tropic.Step.cost q9 q20) fun h => x))) (Tropic.fork q9 19 (Tropic.fork q9 17 (fun h => y) (Tropic.fork q9 18 (fun h => Tropic.Op.sub q9 (Slot.t s) q18)
                                                                          fun h => Slot.t s)) (Tropic.fork q9 20 (fun h => Tropic.Op.sub q9 a x) (Tropic.fork q9 21 (fun h => a) fun h => Tropic.Op.sub q9 y
                                                                          (Slot.t s))))) } : (Tropic.Basis q9)) :) 10 (Tropic.Step.cost q9 q10) 21 rfl rfl
                                                                        have q85 := Tropic.Mag.weak _ _ _ q37 _ _ q83 _ _ q84 (Tropic.Step.cost_lb q9 q10) (Tropic.Step.cmp_z _ _ _ _ q82) q40
                                                                        have q86 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q9 _ _ q10 _ (@Tropic.spot_intro q9 _ 10 _ 21 rfl rfl) (@Tropic.Mag.rightMark q9 _ _ q10 q29)) _ q85
                                                                        have q87 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ _ _ (@Tropic.Mag.ofOne q9 _ _ q32)) _ q86
                                                                        have q88 := Tropic.Mag.forceOut _ _ _ _ _ _ q32 _ _ (@Tropic.spot_intro q9 _ 9 q10 21 rfl rfl) q81 q14 _ q87 (@Tropic.checked q9 _ _ 21 rfl rfl)
                                                                        have q91 := @Iff.mp _ (¬Tropic.Cmp q9 q13 (Scale.v q3.h) q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q7))
                                                                        have q92 := Tropic.spot_intro q9 (({ base := 21, env := Tropic.fork q9 10 (Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q11) fun h => q6)
                                                                                                               (Tropic.fork q9 2 (fun h => q5) (Tropic.fork q9 3 (fun h => q5 ^ 2) fun h => c))) (Tropic.fork q9 7 (Tropic.fork q9 5 (fun h =>
                                                                                                               Tropic.Step.cost q9 q18) (Tropic.fork q9 6 (fun h => q18) fun h => q19)) (Tropic.fork q9 8 (fun h => Tropic.Step.cost q9 q19)
                                                                                                               (Tropic.fork q9 9 (fun h => q10) fun h => Tropic.Step.cost q9 q10)))) (Tropic.fork q9 16 (Tropic.fork q9 13 (Tropic.fork q9 11
                                                                          (fun h => q3.bar) (Tropic.fork q9 12 (fun h => Scale.v q3.h) fun h => Tropic.Step.cost q9 (Scale.v q3.h))) (Tropic.fork q9 14 (fun h => q20) (Tropic.fork q9 15
                                                                          (fun h => Tropic.Step.cost q9 q20) fun h => x))) (Tropic.fork q9 19 (Tropic.fork q9 17 (fun h => y) (Tropic.fork q9 18 (fun h => Tropic.Op.sub q9 (Slot.t s) q18)
                                                                          fun h => Slot.t s)) (Tropic.fork q9 20 (fun h => Tropic.Op.sub q9 a x) (Tropic.fork q9 21 (fun h => a) fun h => Tropic.Op.sub q9 y
                                                                          (Slot.t s))))) } : (Tropic.Basis q9)) :) 12 (Scale.v q3.h) 21 rfl rfl
                                                                        have q93 := Tropic.spot_intro q9 (({ base := 21, env := Tropic.fork q9 10 (Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q11) fun h => q6)
                                                                                                               (Tropic.fork q9 2 (fun h => q5) (Tropic.fork q9 3 (fun h => q5 ^ 2) fun h => c))) (Tropic.fork q9 7 (Tropic.fork q9 5 (fun h =>
                                                                                                               Tropic.Step.cost q9 q18) (Tropic.fork q9 6 (fun h => q18) fun h => q19)) (Tropic.fork q9 8 (fun h => Tropic.Step.cost q9 q19)
                                                                                                               (Tropic.fork q9 9 (fun h => q10) fun h => Tropic.Step.cost q9 q10)))) (Tropic.fork q9 16 (Tropic.fork q9 13 (Tropic.fork q9 11
                                                                          (fun h => q3.bar) (Tropic.fork q9 12 (fun h => Scale.v q3.h) fun h => Tropic.Step.cost q9 (Scale.v q3.h))) (Tropic.fork q9 14 (fun h => q20) (Tropic.fork q9 15
                                                                          (fun h => Tropic.Step.cost q9 q20) fun h => x))) (Tropic.fork q9 19 (Tropic.fork q9 17 (fun h => y) (Tropic.fork q9 18 (fun h => Tropic.Op.sub q9 (Slot.t s) q18)
                                                                          fun h => Slot.t s)) (Tropic.fork q9 20 (fun h => Tropic.Op.sub q9 a x) (Tropic.fork q9 21 (fun h => a) fun h => Tropic.Op.sub q9 y
                                                                          (Slot.t s))))) } : (Tropic.Basis q9)) :) 13 (Tropic.Step.cost q9 (Scale.v q3.h)) 21 rfl rfl
                                                                        have q94 := Tropic.Mag.weak _ _ _ q37 _ _ q92 _ _ q93 (Tropic.Step.cost_lb q9 (Scale.v q3.h)) (Tropic.Step.cmp_z _ _ _ _ q91) q40
                                                                        have q95 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q9 _ _ _ _ (@Tropic.spot_intro q9 _ 13 _ 21 rfl rfl) (@Tropic.Mag.rightMark q9 _ _ _ q28)) _ q94
                                                                        have q96 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ _ _ (@Tropic.Mag.ofOne q9 _ _ q32)) _ q95
                                                                        have q97 := Tropic.Mag.forceOut _ _ _ _ _ _ q32 _ _ (@Tropic.spot_intro q9 _ 12 _ 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ q7))) q14 _ q96
                                                                          (@Tropic.checked q9 _ _ 21 rfl rfl)
                                                                        have q98 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v q3.h) q20 q11) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q7))
                                                                        have q99 := Tropic.spot_intro q9 (({ base := 21, env := Tropic.fork q9 10 (Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q11) fun h => q6)
                                                                                                               (Tropic.fork q9 2 (fun h => q5) (Tropic.fork q9 3 (fun h => q5 ^ 2) fun h => c))) (Tropic.fork q9 7 (Tropic.fork q9 5 (fun h =>
                                                                                                               Tropic.Step.cost q9 q18) (Tropic.fork q9 6 (fun h => q18) fun h => q19)) (Tropic.fork q9 8 (fun h => Tropic.Step.cost q9 q19)
                                                                                                               (Tropic.fork q9 9 (fun h => q10) fun h => Tropic.Step.cost q9 q10)))) (Tropic.fork q9 16 (Tropic.fork q9 13 (Tropic.fork q9 11
                                                                          (fun h => q3.bar) (Tropic.fork q9 12 (fun h => Scale.v q3.h) fun h => Tropic.Step.cost q9 (Scale.v q3.h))) (Tropic.fork q9 14 (fun h => q20) (Tropic.fork q9 15
                                                                          (fun h => Tropic.Step.cost q9 q20) fun h => x))) (Tropic.fork q9 19 (Tropic.fork q9 17 (fun h => y) (Tropic.fork q9 18 (fun h => Tropic.Op.sub q9 (Slot.t s) q18)
                                                                          fun h => Slot.t s)) (Tropic.fork q9 20 (fun h => Tropic.Op.sub q9 a x) (Tropic.fork q9 21 (fun h => a) fun h => Tropic.Op.sub q9 y
                                                                          (Slot.t s))))) } : (Tropic.Basis q9)) :) 14 q20 21 rfl rfl
                                                                        have q100 := Tropic.spot_intro q9 (({ base := 21, env := Tropic.fork q9 10 (Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q11) fun h => q6)
                                                                                                                (Tropic.fork q9 2 (fun h => q5) (Tropic.fork q9 3 (fun h => q5 ^ 2) fun h => c))) (Tropic.fork q9 7 (Tropic.fork q9 5 (fun h =>
                                                                                                                Tropic.Step.cost q9 q18) (Tropic.fork q9 6 (fun h => q18) fun h => q19)) (Tropic.fork q9 8 (fun h => Tropic.Step.cost q9 q19)
                                                                                                                (Tropic.fork q9 9 (fun h => q10) fun h => Tropic.Step.cost q9 q10)))) (Tropic.fork q9 16 (Tropic.fork q9 13 (Tropic.fork q9 11
                                                                          (fun h => q3.bar) (Tropic.fork q9 12 (fun h => Scale.v q3.h) fun h => Tropic.Step.cost q9 (Scale.v q3.h))) (Tropic.fork q9 14 (fun h => q20) (Tropic.fork q9 15
                                                                          (fun h => Tropic.Step.cost q9 q20) fun h => x))) (Tropic.fork q9 19 (Tropic.fork q9 17 (fun h => y) (Tropic.fork q9 18 (fun h => Tropic.Op.sub q9 (Slot.t s) q18)
                                                                          fun h => Slot.t s)) (Tropic.fork q9 20 (fun h => Tropic.Op.sub q9 a x) (Tropic.fork q9 21 (fun h => a) fun h => Tropic.Op.sub q9 y
                                                                          (Slot.t s))))) } : (Tropic.Basis q9)) :) 15 (Tropic.Step.cost q9 q20) 21 rfl rfl
                                                                        have q101 := Tropic.Mag.weak _ _ _ q37 _ _ q99 _ _ q100 (Tropic.Step.cost_lb q9 q20) (Tropic.Step.cmp_z _ _ _ _ q98) q40
                                                                        have q102 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q9 _ _ q20 _ (@Tropic.spot_intro q9 _ 15 _ 21 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q30)) _ q101
                                                                        have q103 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ _ _ (@Tropic.Mag.ofOne q9 _ _ q32)) _ q102
                                                                        have q104 := Tropic.Mag.forceOut _ _ _ _ _ _ q32 _ _ (@Tropic.spot_intro q9 _ 14 q20 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                                          (@And.right _ _ q7))) q14 _ q103 (@Tropic.checked q9 _ _ 21 rfl rfl)
                                                                        have q106 := fun (q1 : ¬Scale.Mod q4 q6) => have q27 := (fun (q25 : Tropic.Good q9 false false c) => Tropic.Step.cmp_z q9 q20 q6 q11 q1 (Tropic.Step.prod_left q9 c
                                                                          (q5 ^ 2 :) q6 rfl q25) :); have q33 := (Tropic.Mag.weak _ _ _ _ _ _ q31 _ _ q32 mc q27 (Tropic.Mag.leftMark _ _ _ _ q30) :); have q34 := (Tropic.Mag.plus _ _ _ _
                                                                          (@Tropic.Mag.ofUnit q9 _ _ _ (@Tropic.Mag.ofMul q9 _ c _ (@Tropic.spot_intro q9 _ 4 c 21 rfl rfl) _ _ q22 q6 _ (@Tropic.spot_intro q9 _ 1 q6 21 rfl rfl) rfl
                                                                          (@Tropic.Step.cmp_z q9 q20 q6 q11 q1))) _ q33 :); have q69 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q24 _ q34) _ q68 :);
                                                                          have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _ q32 _ _ q70 q1 q14 _ q69 q71 :); have q89 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q72 q80) q88 :);
                                                                          have q90 := (Tropic.Mag.joinOut _ _ _ _ q89 (@Tropic.Mag.forceOut q9 _ _ q10 q11 _ q32 _ _ (@Tropic.spot_intro q9 _ 11 _ 21 rfl rfl) q12 q14 _
                                                                          (@Tropic.Mag.weak q9 _ _ q13 _ _ (@Tropic.spot_intro q9 _ 11 _ 21 rfl rfl) q11 _ q32 (And.left q7) (Tropic.Step.cmp_z _ _ _ _ q12) (@Tropic.Mag.rightMark q9 _ _ q13
                                                                          (Tropic.Mag.leftMark _ _ _ _ q28))) (@Tropic.checked q9 _ _ 21 rfl rfl)) :); have q105 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q90 q97) q104 :);
                                                                          (Tropic.Mag.finish _ _ q105 :)
                                                                        exact Classical.byContradiction q106)),
        ← Scale.res_mul (by (set_option backward.isDefEq.respectTransparency false in
                             let q2 := z.toParams
                             let q3 := q2.toSettings
                             let q4 := q3.G
                             let q5 := Slot.t t - (y - x)
                             let q6 := q5 * HPrime.log p / Slot.b t
                             have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                             let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                             let q9 := Params.slotCap q2
                             let q10 := Tropic.Op.sub q8 (Slot.t s) q9
                             let q11 := Tropic.Op.sub q8 a x
                             let q12 := Tropic.Op.sub q8 y (Slot.t s)
                             let q13 := Tropic.Step.one q8
                             let q14 := HB.b (Slot.I t)
                             let q15 := HB.a (Slot.I t)
                             let q16 := (Slot.a t)⁻¹
                             let q17 := Tropic.Op.sub q8 q14 q15
                             let q18 := Params.floorWide q2
                             let q19 := Scale.v (Params.d q2)
                             let q20 := Scale.v q4
                             let q21 := Tropic.Op.sub q8 (Slot.t t) q9
                             have q22 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                             let q23 := Tropic.Op.sub q8 q14 (2 * Slot.a t)
                             let q24 : (Tropic.Basis q8) := { base := 31, env := Tropic.fork q8 16 (Tropic.fork q8 7 (Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => y - x) fun h => x) (Tropic.fork q8 2 (fun h => y) fun h =>
                                                                q10)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q9) fun h => Slot.t s) (Tropic.fork q8 6 (fun h => q11) fun h => a))) (Tropic.fork q8 11 (Tropic.fork q8 9 (Tropic.fork q8 8
                                                                (fun h => q12) fun h => q13) (Tropic.fork q8 10 (fun h => q6) fun h => q5)) (Tropic.fork q8 13 (Tropic.fork q8 12 (fun h => HPrime.log p) fun h => q5 * HPrime.log p)
                                                                (Tropic.fork q8 14 (fun h => q14) (Tropic.fork q8 15 (fun h => Tropic.Op.inv q8 q14) fun h => q15))))) (Tropic.fork q8 24 (Tropic.fork q8 20 (Tropic.fork q8 18
                               (Tropic.fork q8 17 (fun h => q16) fun h => Tropic.Step.cost q8 q9) (Tropic.fork q8 19 (fun h => q17) fun h => q18)) (Tropic.fork q8 22 (Tropic.fork q8 21 (fun h => Tropic.Step.cost q8 q18) fun h => q19)
                               (Tropic.fork q8 23 (fun h => Tropic.Step.cost q8 q19) fun h => q3.bar))) (Tropic.fork q8 28 (Tropic.fork q8 26 (Tropic.fork q8 25 (fun h => Scale.v q3.h) fun h => Tropic.Step.cost q8 (Scale.v q3.h))
                               (Tropic.fork q8 27 (fun h => q20) fun h => Tropic.Step.cost q8 q20)) (Tropic.fork q8 30 (Tropic.fork q8 29 (fun h => Slot.t t) fun h => q21) (Tropic.fork q8 31 (fun h => Tropic.Op.sub q8 q16 q9)
                               (Tropic.fork q8 32 (fun h => 2 * Slot.a t) fun h => q23))))) }
                             have q25 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q24 0 (y - x) 31 rfl rfl) _ _ (Tropic.spot_intro q8 q24 1 x 31 rfl rfl) _ _ (Tropic.spot_intro q8 q24 2 y 31 rfl rfl) (Tropic.Op.subRow q8 y x)
                             have q26 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q24 3 q10 31 rfl rfl) _ _ (Tropic.spot_intro q8 q24 4 q9 31 rfl rfl) _ _ (Tropic.spot_intro q8 q24 5 (Slot.t s) 31 rfl rfl) (Tropic.Op.subRow q8
                               (Slot.t s) q9)
                             have q27 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q25) _ q26
                             have q28 := Tropic.Lin.rzPlus _ _ _ q27 _ (@Tropic.Lin.rzPlus q8 q24 _ (@Tropic.Lin.radd q8 q24 q11 _ (@Tropic.spot_intro q8 q24 6 q11 31 rfl rfl) x _ (Tropic.spot_intro q8 q24 1 x 31 rfl rfl) a _
                               (@Tropic.spot_intro q8 q24 7 a 31 rfl rfl) (@Tropic.Op.subRow q8 a x)) _ (@Tropic.Lin.radd q8 q24 q12 _ (@Tropic.spot_intro q8 q24 8 q12 31 rfl rfl) _ _ (Tropic.spot_intro q8 q24 5 (Slot.t s) 31 rfl rfl) y _
                               (Tropic.spot_intro q8 q24 2 y 31 rfl rfl) (@Tropic.Op.subRow q8 y _)))
                             have q31 := fun (q29 : ¬Tropic.Good q8 true false (y - x)) => Iff.mp (Tropic.Op.ltNot q8 x y) j (@Iff.mpr _ _ (@Tropic.Op.leSub q8 y x) (@Tropic.Step.sign_cover q8 _ q29))
                             have q32 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q8 q24 0 (y - x) 31 rfl rfl) (Classical.byContradiction q31)
                             let q34 := Tropic.Step.two q8
                             have q35 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                             have q36 := @Iff.mp _ (¬Tropic.Cmp q8 q19 q3.bar q13) (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))
                             let q37 := Scale.v q3.r
                             have q38 := Tropic.Step.cmp_link q8 q37 q3.bar q13 (And.left q35) (Tropic.Step.cmp_z _ _ _ _ q36)
                             have q39 := Tropic.spot_intro q8 q24 12 (HPrime.log p) 31 rfl rfl
                             let q44 := Scale.v q3.u
                             let q45 := Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q20 q9) q18) q19) q37) (Scale.v q3.h)) q44
                             have q46 := Tropic.spot_intro q8 q24 15 (Tropic.Op.inv q8 q14) 31 rfl rfl
                             have q48 := Tropic.Step.inv_good q8 q14 (Tropic.Op.inv q8 q14) rfl false false
                             let q56 := Tropic.Step.zero q8
                             have q60 := fun (q55 : Tropic.Good q8 false false q15) => have q57 := (Iff.mpr (Tropic.Step.inv_good q8 q15 q16 rfl false false) q55 :); have q58 := (Iff.mp (Tropic.Step.inv_good q8 q15 q16 rfl true true)
                               (Tropic.Step.of_zero q8 q16 true q57) :); (@Iff.mp (0 < q15) (¬Tropic.Good q8 true true q15) (Tropic.Op.ltNot q8 q56 q15) (HB.a_pos (Slot.I t)) q58 :)
                             have q61 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q8 q24 16 q15 31 rfl rfl) _ _ (Tropic.spot_intro q8 q24 17 q16 31 rfl rfl) rfl q60
                             have q62 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q8 q45 _ _ (@Tropic.Mag.leftMark q8 q45 _ q44 (@Tropic.Mag.rootMark q8 q45)))
                             have q63 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q62)
                             have q64 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q24 18 _ 31 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q63)
                             have q65 := @Iff.mp _ (¬Tropic.Cmp q8 q44 q9 q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                             have q66 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q8 q24 4 q9 31 rfl rfl) _ _ (@Tropic.spot_intro q8 q24 18 _ 31 rfl rfl) (Tropic.Step.cost_lb q8 q9) (Tropic.Step.cmp_z _ _ _ _ q65)
                               (Tropic.Mag.twoMark q8 q45)
                             have q67 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q64 2) _ (Tropic.Mag.times _ _ _ _ q66 2)
                             have q68 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q45 _ q61) _ q67
                             have q74 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q24 _ (@Tropic.Lin.radd q8 q24 q5 _ (Tropic.spot_intro q8 q24 11 q5 31 rfl rfl) _ _ (Tropic.spot_intro q8 q24 0 (y - x) 31 rfl rfl) _ _
                               (@Tropic.spot_intro q8 q24 29 _ 31 rfl rfl) (@Tropic.Op.subRow q8 _ _))) _ (@Tropic.Lin.rzNeg q8 q24 _ q26)
                             have q75 := Tropic.spot_intro q8 q24 29 (Slot.t t) 31 rfl rfl
                             have q76 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q24 30 q21 31 rfl rfl) _ _ (Tropic.spot_intro q8 q24 4 q9 31 rfl rfl) _ _ q75 (Tropic.Op.subRow q8 (Slot.t t) q9)
                             have q77 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q24 _ (@Tropic.Lin.radd q8 q24 q11 _ (@Tropic.spot_intro q8 q24 6 q11 31 rfl rfl) x _ (Tropic.spot_intro q8 q24 1 x 31 rfl rfl) a _
                               (@Tropic.spot_intro q8 q24 7 a 31 rfl rfl) (@Tropic.Op.subRow q8 a x))) _ (@Tropic.Lin.rzNeg q8 q24 _ (@Tropic.Lin.radd q8 q24 q12 _ (Tropic.spot_intro q8 q24 8 q12 31 rfl rfl) _ _ (Tropic.spot_intro q8 q24 5
                               (Slot.t s) 31 rfl rfl) y _ (Tropic.spot_intro q8 q24 2 y 31 rfl rfl) (@Tropic.Op.subRow q8 y _)))
                             have q78 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q25 _ q74) _ (Tropic.Lin.rzPlus _ _ _ q76 _ q77)
                             have q85 := Tropic.spot_intro q8 q24 32 (2 * Slot.a t) 31 rfl rfl
                             have q86 := Tropic.Op.scaleMul q8 2 q15 (2 * Slot.a t) 1 2 rfl (Tropic.Op.castRow q8 2)
                             have q87 := Tropic.Lin.rscale _ _ _ _ q85 _ _ (Tropic.spot_intro q8 q24 16 q15 31 rfl rfl) _ _ q86
                             have q88 := Tropic.Lin.rzPlus _ _ _ q87 _ (@Tropic.Lin.rzNeg q8 q24 _ (@Tropic.Lin.radd q8 q24 q23 _ (Tropic.spot_intro q8 q24 33 q23 31 rfl rfl) _ _ q85 q14 _ (Tropic.spot_intro q8 q24 14 q14 31 rfl rfl)
                               (@Tropic.Op.subRow q8 q14 _)))
                             have q90 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q45 _ q61) _ (Tropic.Mag.times _ _ _ _ q64 2)
                             have q97 := fun (q95 : ¬Tropic.Good q8 true false a) => @Iff.mp (0 < a) (¬Tropic.Good q8 true true a) (Tropic.Op.ltNot q8 q56 a) (@And.left _ _ ax) (Tropic.Step.sign_cover _ _ q95)
                             have q98 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q8 q24 7 a 31 rfl rfl) (Classical.byContradiction q97)
                             have q99 := @Iff.mp _ (Tropic.Good q8 true true q11) (Tropic.Op.leSub q8 a x) i
                             have q100 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q8 q24 6 q11 31 rfl rfl) q99
                             have q101 := @Iff.mp _ (Tropic.Good q8 true true q12) (Tropic.Op.leSub q8 y (Slot.t s)) l
                             have q102 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q8 q24 8 q12 31 rfl rfl) q101
                             have q103 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))) q100 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))) q102
                             have q104 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 7)) q98 _ q103
                             have q105 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q8 q24 0 (y - x) 31 rfl rfl) (Classical.byContradiction q31)
                             have q117 := Tropic.spot_intro q8 q24 31 (Tropic.Op.sub q8 q16 q9) 31 rfl rfl
                             have q118 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 q16 q9)) (Tropic.Op.leSub q8 q16 q9) (@And.left _ _ (@And.right _ _ tl))
                             have q123 := fun (q121 : Tropic.Good q8 true true q16) => @Iff.mp (0 < q15) (¬Tropic.Good q8 true true q15) (Tropic.Op.ltNot q8 q56 q15) (HB.a_pos (Slot.I t)) (@Iff.mp _ _
                               (Tropic.Step.inv_good q8 q15 q16 rfl true true) q121)
                             have q125 := fun (q115 : ¬Tropic.Cmp q8 q34 q16 q9) => have q116 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q24 4 q9 31 rfl rfl) q115 :); have q119 := (Tropic.Lin.plus _ _ _ _
                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))) q116 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 31))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q117 q118) :); have q120 := (Tropic.Lin.plus _ _ _ _ _
                               (@Tropic.Lin.ofZero q8 q24 _ q16 _ (@Tropic.Lin.radd q8 q24 _ _ (@Tropic.spot_intro q8 q24 31 _ 31 rfl rfl) q9 _ (Tropic.spot_intro q8 q24 4 q9 31 rfl rfl) q16 _ (Tropic.spot_intro q8 q24 17 q16 31 rfl rfl)
                               (@Tropic.Op.subRow q8 q16 q9))) _ q119 :); (Tropic.Lin.finish q8 q24 true q16 true (Tropic.Pack.spot (Nat.pow 31 17)) (Tropic.spot_intro q8 q24 17 q16 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 31)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 17)))) (Tropic.Pack.plus
                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 31))))) q120 0 (@Tropic.checked q8 q24 _ 31 rfl rfl) q123 :)
                             have q128 := fun (q126 : Tropic.Good q8 false false q16) => @Iff.mp (0 < q15) (¬Tropic.Good q8 true true q15) (Tropic.Op.ltNot q8 q56 q15) (HB.a_pos (Slot.I t)) (@Iff.mp _ _
                               (Tropic.Step.inv_good q8 q15 q16 rfl true true) (@Tropic.Step.of_zero q8 q16 _ q126))
                             have q129 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q24 17 q16 31 rfl rfl) _ _ (Tropic.spot_intro q8 q24 4 q9 31 rfl rfl) (Classical.byContradiction q125) q128 (Tropic.Mag.twoMark q8 q45)
                             have q133 := @Iff.mp _ (¬Tropic.Cmp q8 q9 q18 q13) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                             have q134 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q24 9 q13 31 rfl rfl)
                             have q135 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q24 21 _ 31 rfl rfl) (@Tropic.Mag.rightMark q8 q45 _ q18 (Tropic.Mag.leftMark _ _ _ _ q62))
                             have q136 := @Iff.mp _ (¬Tropic.Cmp q8 q44 q18 q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                             have q137 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q8 q24 20 q18 31 rfl rfl) _ _ (@Tropic.spot_intro q8 q24 21 _ 31 rfl rfl) (Tropic.Step.cost_lb q8 q18) (Tropic.Step.cmp_z _ _ _ _ q136)
                               (Tropic.Mag.twoMark q8 q45)
                             have q138 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q45 _ q134) _ (Tropic.Mag.plus _ _ _ _ q135 _ q137)
                             have q139 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q24 9 q13 31 rfl rfl) _ _ (Tropic.spot_intro q8 q24 20 q18 31 rfl rfl) q133 q38 _ q138 (@Tropic.checked q8 q24 _ 31 rfl rfl)
                             have q140 := @Iff.mp _ (¬Tropic.Cmp q8 q18 q19 q13) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                             have q141 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q24 23 _ 31 rfl rfl) (@Tropic.Mag.rightMark q8 q45 _ q19 q62)
                             have q142 := @Iff.mp _ (¬Tropic.Cmp q8 q44 q19 q13) (@Iff.refl _) (@And.left _ _ (@Params.gaps_d q2))
                             have q143 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q8 q24 22 q19 31 rfl rfl) _ _ (@Tropic.spot_intro q8 q24 23 _ 31 rfl rfl) (Tropic.Step.cost_lb q8 q19) (Tropic.Step.cmp_z _ _ _ _ q142)
                               (Tropic.Mag.twoMark q8 q45)
                             have q144 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q45 _ q134) _ (Tropic.Mag.plus _ _ _ _ q141 _ q143)
                             have q145 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q24 9 q13 31 rfl rfl) _ _ (Tropic.spot_intro q8 q24 22 q19 31 rfl rfl) q140 q38 _ q144 (@Tropic.checked q8 q24 _ 31 rfl rfl)
                             have q147 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q8 q45 _ _ (@Tropic.Mag.leftMark q8 q45 _ q44 (@Tropic.Mag.rootMark q8 q45)))
                             have q148 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q8 q24 24 _ 31 rfl rfl) _ _ (Tropic.spot_intro q8 q24 9 q13 31 rfl rfl) (And.left q35) (Tropic.Step.cmp_z _ _ _ _ q36) q147
                             have q149 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q24 9 q13 31 rfl rfl) _ _ (@Tropic.spot_intro q8 q24 24 _ 31 rfl rfl) q36 q38 _ q148 (@Tropic.checked q8 q24 _ 31 rfl rfl)
                             have q150 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q24 26 _ 31 rfl rfl) (@Tropic.Mag.rightMark q8 q45 _ _ (@Tropic.Mag.leftMark q8 q45 _ q44 (@Tropic.Mag.rootMark q8 q45)))
                             have q151 := @Iff.mp _ (¬Tropic.Cmp q8 q37 (Scale.v q3.h) q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q35))
                             have q152 := Tropic.Mag.weak _ _ _ q34 _ _ (@Tropic.spot_intro q8 q24 25 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q8 q24 26 _ 31 rfl rfl) (@Tropic.Step.cost_lb q8 _) (Tropic.Step.cmp_z _ _ _ _ q151)
                               (Tropic.Mag.twoMark q8 q45)
                             have q153 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q45 _ q134) _ (Tropic.Mag.plus _ _ _ _ q150 _ q152)
                             have q154 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q24 9 q13 31 rfl rfl) _ _ (@Tropic.spot_intro q8 q24 25 _ 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                               (@And.right _ _ q35))) q38 _ q153 (@Tropic.checked q8 q24 _ 31 rfl rfl)
                             have q156 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q24 28 _ 31 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q63)
                             have q157 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q3.h) q20 q13) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q35))
                             have q158 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q8 q24 27 q20 31 rfl rfl) _ _ (@Tropic.spot_intro q8 q24 28 _ 31 rfl rfl) (Tropic.Step.cost_lb q8 q20) (Tropic.Step.cmp_z _ _ _ _ q157)
                               (Tropic.Mag.twoMark q8 q45)
                             have q159 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q45 _ q134) _ (Tropic.Mag.plus _ _ _ _ q156 _ q158)
                             have q160 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q24 9 q13 31 rfl rfl) _ _ (Tropic.spot_intro q8 q24 27 q20 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                               (@And.right _ _ q35))) q38 _ q159 (@Tropic.checked q8 q24 _ 31 rfl rfl)
                             have q172 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q8 q24 _ (@Tropic.Lin.radd q8 q24 q17 _ (@Tropic.spot_intro q8 q24 19 q17 31 rfl rfl) q15 _ (Tropic.spot_intro q8 q24 16 q15 31 rfl rfl) q14 _
                               (Tropic.spot_intro q8 q24 14 q14 31 rfl rfl) (@Tropic.Op.subRow q8 q14 q15))) 2
                             have q173 := Tropic.Lin.rzPlus _ _ _ q172 _ (@Tropic.Lin.rzPlus q8 q24 _ (@Tropic.Lin.rzNeg q8 q24 _ q87) _ (@Tropic.Lin.radd q8 q24 q23 _ (Tropic.spot_intro q8 q24 33 q23 31 rfl rfl) _ _ q85 q14 _
                               (Tropic.spot_intro q8 q24 14 q14 31 rfl rfl) (@Tropic.Op.subRow q8 q14 _)))
                             have q177 := fun (q175 : ¬Tropic.Good q8 true false q17) => Iff.mp (Tropic.Op.ltNot q8 q15 q14) (HB.lt (Slot.I t)) (@Iff.mpr _ _ (@Tropic.Op.leSub q8 q14 q15) (@Tropic.Step.sign_cover q8 q17 q175))
                             have q178 := Tropic.Lin.ofGood _ _ _ q23 _ _ _ (Tropic.spot_intro q8 q24 19 q17 31 rfl rfl) (Classical.byContradiction q177)
                             have q179 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 19)) q178 2
                             have q202 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzPlus q8 q24 _ (@Tropic.Lin.radd q8 q24 q17 _ (Tropic.spot_intro q8 q24 19 q17 31 rfl rfl) q15 _ (Tropic.spot_intro q8 q24 16 q15 31 rfl rfl) q14 _
                               (Tropic.spot_intro q8 q24 14 q14 31 rfl rfl) (@Tropic.Op.subRow q8 q14 q15)) _ q88)
                             have q206 := @Iff.mp _ (Tropic.Good q8 true true q23) (Tropic.Op.leSub q8 q14 (2 * Slot.a t)) (Params.b_le t)
                             have q207 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q8 q24 33 q23 31 rfl rfl) q206
                             have q212 := fun (q210 : Tropic.Good q8 true true q17) => Iff.mp (Tropic.Op.ltNot q8 q15 q14) (HB.lt (Slot.I t)) (@Iff.mpr _ _ (@Tropic.Op.leSub q8 q14 q15) q210)
                             have q214 := fun (q204 : ¬Tropic.Promo q8 true q17 q14) => have q205 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q24 14 q14 31 rfl rfl) q204 :); have q208 := (Tropic.Lin.plus _ _ _ _
                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))) q205 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 33))) q207 :); have q209 := (Tropic.Lin.plus _ _ _ _ _
                               (@Tropic.Lin.ofZero q8 q24 _ q17 _ q173) _ q208 :); (Tropic.Lin.finish q8 q24 true q17 true (Tropic.Pack.spot (Nat.pow 31 19)) (Tropic.spot_intro q8 q24 19 q17 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                      (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 19)) (Tropic.Pack.spot (Nat.pow 31 16)))
                                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                                      (Nat.pow 31 32)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 16)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                      (Nat.pow 31 33)) (Tropic.Pack.spot (Nat.pow 31 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14)))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                      (Tropic.Pack.spot (Nat.pow 31 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 33))))) q209 1 (@Tropic.checked q8 q24 _ 31 rfl rfl) q212 :)
                             have q215 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q214)
                             have q219 := fun (q216 : Tropic.Good q8 false false q17) => have q217 := (@Iff.mpr _ (Tropic.Good q8 true true q17) (Tropic.Op.leSub q8 q14 q15) (Tropic.Step.of_zero _ _ true q216) :);
                               (Iff.mp (Tropic.Op.ltNot q8 q15 q14) (HB.lt (Slot.I t)) q217 :)
                             have q220 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q8 q24 19 q17 31 rfl rfl) _ _ (Tropic.spot_intro q8 q24 14 q14 31 rfl rfl) q215 q219 (Tropic.Mag.twoMark q8 q45)
                             have q224 := fun (q222 : ¬Tropic.Good q8 true false (Slot.t t)) => @Iff.mp (0 < Slot.t t) (¬Tropic.Good q8 true true (Slot.t t)) (Tropic.Op.ltNot q8 q56 (Slot.t t)) (Slot.t_pos t)
                               (Tropic.Step.sign_cover _ _ q222)
                             have q225 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ q75 (Classical.byContradiction q224)
                             have q276 := @Iff.mp _ (Tropic.Good q8 true true q10) (Tropic.Op.leSub q8 (Slot.t s) q9) (@And.right _ _ (@And.right _ _ sl))
                             have q277 := Tropic.Lin.ofGood _ _ _ a _ _ _ (Tropic.spot_intro q8 q24 3 q10 31 rfl rfl) q276
                             have q278 := Tropic.Lin.ofGood _ _ _ a _ _ _ (Tropic.spot_intro q8 q24 6 q11 31 rfl rfl) q99
                             have q279 := Tropic.Lin.ofGood _ _ _ a _ _ _ (Tropic.spot_intro q8 q24 8 q12 31 rfl rfl) q101
                             have q280 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))) q278 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))) q279
                             have q281 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))) q277 _ q280
                             have q282 := Tropic.Lin.ofGood _ _ _ a _ _ _ (Tropic.spot_intro q8 q24 0 (y - x) 31 rfl rfl) (Classical.byContradiction q31)
                             have q287 := fun (q275 : ¬Tropic.Cmp q8 q34 a q9) => have q283 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q24 4 q9 31 rfl rfl) q275 :); have q284 := (Tropic.Lin.plus _ _ _ _
                               (Tropic.Pack.spot (Nat.pow 31 0)) q282 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))) q283 :); have q285 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q24 _ a _ q28) _ q284 :);
                               (Tropic.Lin.finish q8 q24 true a true (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.spot_intro q8 q24 7 a 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                  (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                  (Nat.pow 31 6)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Pack.spot
                                  (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))) (Tropic.Pack.plus
                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))))))
                                  (Tropic.Lin.plus _ _ _ _ _ q285 _ q281) 0 (@Tropic.checked q8 q24 _ 31 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q8 q56 a) (@And.left _ _ ax)) :)
                             have q290 := fun (q288 : Tropic.Good q8 false false a) => @Iff.mp (0 < a) (¬Tropic.Good q8 true true a) (Tropic.Op.ltNot q8 q56 a) (@And.left _ _ ax) (Tropic.Step.of_zero q8 a true q288)
                             have q291 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q24 7 a 31 rfl rfl) _ _ (Tropic.spot_intro q8 q24 4 q9 31 rfl rfl) (Classical.byContradiction q287) q290 (Tropic.Mag.twoMark q8 q45)
                             have q330 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q8 q24 0 (y - x) 31 rfl rfl) (Classical.byContradiction q31)
                             have q334 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q8 q24 3 q10 31 rfl rfl) q276
                             have q335 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q8 q24 7 a 31 rfl rfl) (Classical.byContradiction q97)
                             have q336 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q8 q24 8 q12 31 rfl rfl) q101
                             have q337 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 7)) q335 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))) q336
                             have q338 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))) q334 _ q337
                             have q421 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q8 q24 3 q10 31 rfl rfl) q276
                             have q422 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q8 q24 7 a 31 rfl rfl) (Classical.byContradiction q97)
                             have q423 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q8 q24 6 q11 31 rfl rfl) q99
                             have q424 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 7)) q422 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))) q423
                             have q425 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))) q421 _ q424
                             have q430 := fun (q1 : ¬Scale.Mod q4 q6) => have q42 := (fun (q40 : Tropic.Good q8 false false (q5 * HPrime.log p)) => Tropic.Step.cmp_z q8 q20 q6 q13 q1 (@Tropic.Step.prod_left q8 _ _ q6
                               (@Tropic.Op.divRow q8 _ q14) q40) :); have q43 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q24 11 q5 31 rfl rfl) _ _ q39 _ _ (@Tropic.spot_intro q8 q24 13 _ 31 rfl rfl) rfl q42 :); have q50 := (fun
                               (q47 : Tropic.Good q8 false false q14) => have q49 := (Tropic.Step.prod_right _ (q5 * HPrime.log p) _ q6 (Tropic.Op.divRow q8 (q5 * HPrime.log p) q14) (Iff.mpr q48 q47) :);
                               (Tropic.Step.cmp_z q8 q20 q6 q13 q1 q49 :) :); have q51 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q8 q24 14 q14 31 rfl rfl) _ _ q46 rfl q50 :); have q52 := (Tropic.Mag.ofUnit _ _ q45 _
                               (Tropic.Mag.negUnit _ _ _ q51) :); have q53 := (Tropic.Mag.plus _ _ _ _ q52 _ (@Tropic.Mag.ofUnit q8 q24 q45 _ (@Tropic.Mag.ofMul q8 q24 _ _ (@Tropic.spot_intro q8 q24 13 _ 31 rfl rfl) _ _ q46 q6 _
                               (Tropic.spot_intro q8 q24 10 q6 31 rfl rfl) (Tropic.Op.divRow q8 (q5 * HPrime.log p) q14) (@Tropic.Step.cmp_z q8 q20 q6 q13 q1))) :); have q54 := (Tropic.Mag.plus _ _ _ _
                               (Tropic.Mag.ofUnit _ _ q45 _ q43) _ q53 :); have q71 := (fun (q69 : Tropic.Good q8 false false (HPrime.log p)) => Tropic.Step.cmp_z q8 q20 q6 q13 q1 (@Tropic.Step.prod_left q8 _ _ q6 (Tropic.Op.divRow q8
                               (q5 * HPrime.log p) q14) (@Tropic.Step.prod_right q8 q5 _ _ rfl q69)) :); have q72 := (Tropic.Mag.weak _ _ _ _ _ _ q39 _ _ (Tropic.spot_intro q8 q24 9 q13 31 rfl rfl) (@Tropic.Op.impApp _ _
                               (@Settings.on_p q3 p) hp) q71 (@Tropic.Mag.rightMark q8 q45 _ q44 (@Tropic.Mag.rootMark q8 q45)) :); have q82 := (fun (q80 : Tropic.Good q8 false false q5) => Tropic.Step.cmp_z q8 q20 q6 q13 q1
                               (@Tropic.Step.prod_left q8 _ _ q6 (Tropic.Op.divRow q8 (q5 * HPrime.log p) q14) (@Tropic.Step.prod_left q8 q5 _ _ rfl q80)) :); have q91 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q24 q45 _
                               (@Tropic.Mag.ofMul q8 q24 _ _ (@Tropic.spot_intro q8 q24 13 _ 31 rfl rfl) _ _ q46 q6 _ (Tropic.spot_intro q8 q24 10 q6 31 rfl rfl) (Tropic.Op.divRow q8 (q5 * HPrime.log p) q14)
                               (@Tropic.Step.cmp_z q8 q20 q6 q13 q1))) _ q90 :); have q92 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q24 q45 _ (Tropic.Mag.ofUnit _ _ q45 _ q43) _ q52) _ q91 :); have q197 := (fun
                               (q79 : Tropic.Cmp q8 q34 q5 q10) => have q83 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q24 11 q5 31 rfl rfl) _ _ (Tropic.spot_intro q8 q24 3 q10 31 rfl rfl) q79 q82 (Tropic.Mag.twoMark q8 q45) :);
                               have q111 := (fun (q109 : Tropic.Good q8 true false q10) => have q110 := (Tropic.Step.sign_zero _ _ q109 (@Iff.mp _ _ (@Tropic.Op.leSub q8 _ q9) (@And.right _ _ (@And.right _ _ sl))) :);
                               (Tropic.Step.cmp_link _ _ _ _ q79 q82 q110 :) :); have q113 := (fun (q94 : ¬Tropic.Cmp q8 q34 q10 q9) => have q106 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q24 4 q9 31 rfl rfl) q94 :);
                               have q107 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 0)) q105 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))) q106 :); have q108 := (Tropic.Lin.plus _ _ _ _ _
                               (@Tropic.Lin.ofZero q8 q24 _ q10 _ q28) _ q107 :); (Tropic.Lin.finish q8 q24 true q10 false (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.spot_intro q8 q24 3 q10 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))))) (Tropic.Pack.plus
                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7)))) (Tropic.Pack.plus (Tropic.Pack.plus
                               (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.swap
                               (Tropic.Pack.spot (Nat.pow 31 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 31 8)))))) (Tropic.Lin.plus _ _ _ _ _ q108 _ q104) 0 (@Tropic.checked q8 q24 _ 31 rfl rfl) q111 :) :); have q114 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q24 3 q10 31 rfl rfl) _ _
                               (Tropic.spot_intro q8 q24 4 q9 31 rfl rfl) (Classical.byContradiction q113) (Tropic.Step.cmp_link _ _ _ _ q79 q82) (Tropic.Mag.twoMark q8 q45) :); have q162 := (fun (q89 : Tropic.Promo q8 true q15 q14) =>
                               have q93 := (Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q8 q24 16 q15 31 rfl rfl) _ _ (Tropic.spot_intro q8 q24 14 q14 31 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q89) q60 (Tropic.Mag.twoMark q8 q45) :);
                               have q130 := (Tropic.Mag.plus _ _ _ _ q93 _ (Tropic.Mag.plus _ _ _ _ q114 _ q129) :); have q131 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q24 q45 _ (Tropic.Mag.times _ _ _ _ q66 2) _
                               (@Tropic.Mag.plus q8 q24 q45 _ q72 _ q83)) _ q130 :); have q132 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q24 9 q13 31 rfl rfl) _ _ (Tropic.spot_intro q8 q24 10 q6 31 rfl rfl) q1 q38 _
                               (Tropic.Mag.plus _ _ _ _ q92 _ q131) (@Tropic.checked q8 q24 _ 31 rfl rfl) :); have q146 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q132 q139) q145 :); have q155 := (Tropic.Mag.joinOut _ _ _ _
                               (Tropic.Mag.joinOut _ _ _ _ q146 q149) q154 :); have q161 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q155 q160) (@Tropic.Mag.forceOut q8 q24 q45 q44 q13 _
                               (Tropic.spot_intro q8 q24 9 q13 31 rfl rfl) q9 _ (Tropic.spot_intro q8 q24 4 q9 31 rfl rfl) q65 q38 _ (@Tropic.Mag.plus q8 q24 q45 _ (Tropic.Mag.ofUnit _ _ q45 _ q134) _
                               (@Tropic.Mag.plus q8 q24 q45 _ q64 _ q66)) (@Tropic.checked q8 q24 _ 31 rfl rfl)) :); (Tropic.Mag.finish _ _ q161 :) :); have q163 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                               (Tropic.spot_intro q8 q24 14 q14 31 rfl rfl) q162 :); have q168 := (fun (q84 : ¬Tropic.Cmp q8 q34 q15 q23) => have q164 := (Tropic.Lin.ofSmall _ _ true _ false _ _
                               (Tropic.spot_intro q8 q24 33 q23 31 rfl rfl) q84 :); have q165 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))) q163 (Tropic.Pack.spot (Nat.pow 31 33)) q164 :);
                               have q166 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q88) _ q165 :); (Tropic.Lin.finish q8 q24 true q15 true (Tropic.Pack.spot (Nat.pow 31 16)) (Tropic.spot_intro q8 q24 16 q15 31 rfl rfl)
                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 32)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 16)) 2))) (Tropic.Pack.swap
                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 33)) (Tropic.Pack.spot (Nat.pow 31 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14)))))) (Tropic.Pack.plus (Tropic.Pack.swap
                               (Tropic.Pack.spot (Nat.pow 31 14))) (Tropic.Pack.spot (Nat.pow 31 33)))) q166 1 (@Tropic.checked q8 q24 _ 31 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q8 q56 q15) (HB.a_pos (Slot.I t))) :) :);
                               have q169 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q24 16 q15 31 rfl rfl) _ _ (Tropic.spot_intro q8 q24 33 q23 31 rfl rfl) (Classical.byContradiction q168) q60 (Tropic.Mag.twoMark q8 q45) :);
                               have q170 := (Tropic.Mag.plus _ _ _ _ q72 _ (Tropic.Mag.plus _ _ _ _ q83 _ q169) :); have q185 := (fun (q182 : Tropic.Good q8 true false q23) => have q183 := (Tropic.Step.sign_zero _ _ q182 (@Iff.mp _ _
                               (@Tropic.Op.leSub q8 q14 _) (@Params.b_le t)) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q168) q60 q183 :) :); have q187 := (fun (q171 : ¬Tropic.Promo q8 true q23 q14) =>
                               have q174 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q24 14 q14 31 rfl rfl) q171 :); have q180 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))) q174 _ q179 :);
                               have q181 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q23 _ q173) _ q180 :); (Tropic.Lin.finish q8 q24 true q23 false (Tropic.Pack.spot (Nat.pow 31 33))
                               (Tropic.spot_intro q8 q24 33 q23 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 19)) (Tropic.Pack.spot
                               (Nat.pow 31 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 32)) 1) (Tropic.Pack.swap
                               (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 16)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 33)) (Tropic.Pack.spot (Nat.pow 31 32))) (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 31 14)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 19)) 2))) q181 0 (@Tropic.checked q8 q24 _ 31 rfl rfl) q185 :) :);
                               have q188 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q187) :); have q189 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q168) q60 :); have q190 := (Tropic.Mag.weak _ _ _ q34 _ _
                               (Tropic.spot_intro q8 q24 33 q23 31 rfl rfl) _ _ (Tropic.spot_intro q8 q24 14 q14 31 rfl rfl) q188 q189 (Tropic.Mag.twoMark q8 q45) :); have q191 := (Tropic.Mag.plus _ _ _ _ q114 _
                               (Tropic.Mag.plus _ _ _ _ q129 _ q190) :); have q192 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q54 _ q68) _ (Tropic.Mag.plus _ _ _ _ q170 _ q191) :); have q193 := (Tropic.Mag.forceOut _ _ _ _ _ _
                               (Tropic.spot_intro q8 q24 9 q13 31 rfl rfl) _ _ (Tropic.spot_intro q8 q24 10 q6 31 rfl rfl) q1 q38 _ q192 (@Tropic.checked q8 q24 _ 31 rfl rfl) :); have q194 := (Tropic.Mag.joinOut _ _ _ _
                               (Tropic.Mag.joinOut _ _ _ _ q193 q139) q145 :); have q195 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q194 q149) q154 :); have q196 := (Tropic.Mag.joinOut _ _ _ _
                               (Tropic.Mag.joinOut _ _ _ _ q195 q160) (@Tropic.Mag.forceOut q8 q24 q45 q44 q13 _ (Tropic.spot_intro q8 q24 9 q13 31 rfl rfl) q9 _ (Tropic.spot_intro q8 q24 4 q9 31 rfl rfl) q65 q38 _
                               (@Tropic.Mag.plus q8 q24 q45 _ (Tropic.Mag.ofUnit _ _ q45 _ q134) _ (@Tropic.Mag.plus q8 q24 q45 _ q64 _ q66)) (@Tropic.checked q8 q24 _ 31 rfl rfl)) :); (Tropic.Mag.finish _ _ q196 :) :);
                               have q198 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q24 3 q10 31 rfl rfl) q197 :); have q266 := (fun (q199 : Tropic.Cmp q8 q34 q5 q21) => have q200 := (Tropic.Mag.weak _ _ _ _ _ _
                               (Tropic.spot_intro q8 q24 11 q5 31 rfl rfl) _ _ (Tropic.spot_intro q8 q24 30 q21 31 rfl rfl) q199 q82 (Tropic.Mag.twoMark q8 q45) :); have q231 := (fun (q229 : Tropic.Good q8 true false q21) =>
                               have q230 := (Tropic.Step.sign_zero _ _ q229 (@Iff.mp _ _ (@Tropic.Op.leSub q8 _ q9) (@And.right _ _ (@And.right _ _ tl))) :); (Tropic.Step.cmp_link _ _ _ _ q199 q82 q230 :) :); have q233 := (fun
                               (q221 : ¬Tropic.Cmp q8 q34 q21 q9) => have q226 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q24 4 q9 31 rfl rfl) q221 :); have q227 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                               (Nat.pow 31 29)) q225 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))) q226 :); have q228 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q24 _ q21 _ q76) _ q227 :);
                               (Tropic.Lin.finish q8 q24 true q21 false (Tropic.Pack.spot (Nat.pow 31 30)) (Tropic.spot_intro q8 q24 30 q21 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 30))
                               (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 29)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 29)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))) q228 0
                               (@Tropic.checked q8 q24 _ 31 rfl rfl) q231 :) :); have q234 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q24 30 q21 31 rfl rfl) _ _ (Tropic.spot_intro q8 q24 4 q9 31 rfl rfl)
                               (Classical.byContradiction q233) (Tropic.Step.cmp_link _ _ _ _ q199 q82) (Tropic.Mag.twoMark q8 q45) :); have q243 := (fun (q203 : Tropic.Cmp q8 q34 q15 q17) => have q235 := (Tropic.Mag.weak _ _ _ _ _ _
                               (Tropic.spot_intro q8 q24 16 q15 31 rfl rfl) _ _ (Tropic.spot_intro q8 q24 19 q17 31 rfl rfl) q203 q60 (Tropic.Mag.twoMark q8 q45) :); have q236 := (Tropic.Mag.plus _ _ _ _ q220 _
                               (Tropic.Mag.plus _ _ _ _ q234 _ q235) :); have q237 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q24 q45 _ q72 _ (@Tropic.Mag.plus q8 q24 q45 _ q200 _ q129)) _ q236 :);
                               have q238 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q54 _ q68) _ q237 :); have q239 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q24 9 q13 31 rfl rfl) _ _
                               (Tropic.spot_intro q8 q24 10 q6 31 rfl rfl) q1 q38 _ q238 (@Tropic.checked q8 q24 _ 31 rfl rfl) :); have q240 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q239 q139) q145 :);
                               have q241 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q240 q149) q154 :); have q242 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q241 q160)
                               (@Tropic.Mag.forceOut q8 q24 q45 q44 q13 _ (Tropic.spot_intro q8 q24 9 q13 31 rfl rfl) q9 _ (Tropic.spot_intro q8 q24 4 q9 31 rfl rfl) q65 q38 _ (@Tropic.Mag.plus q8 q24 q45 _
                               (Tropic.Mag.ofUnit _ _ q45 _ q134) _ (@Tropic.Mag.plus q8 q24 q45 _ q64 _ q66)) (@Tropic.checked q8 q24 _ 31 rfl rfl)) :); (Tropic.Mag.finish _ _ q242 :) :);
                               have q244 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q24 19 q17 31 rfl rfl) q243 :); have q248 := (fun (q201 : ¬Tropic.Cmp q8 q34 q15 q23) =>
                               have q245 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q8 q24 33 q23 31 rfl rfl) q201 :); have q246 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 19))) q244
                               (Tropic.Pack.spot (Nat.pow 31 33)) q245 :); (Tropic.Lin.finish q8 q24 true q15 true (Tropic.Pack.spot (Nat.pow 31 16)) (Tropic.spot_intro q8 q24 16 q15 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 19)) (Tropic.Pack.spot (Nat.pow 31 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14)))) (Tropic.Pack.plus (Tropic.Pack.plus
                               (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 32)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 16)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                               (Nat.pow 31 33)) (Tropic.Pack.spot (Nat.pow 31 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 19))) (Tropic.Pack.spot
                               (Nat.pow 31 33)))) (Tropic.Lin.plus _ _ _ _ _ q202 _ q246) 0 (@Tropic.checked q8 q24 _ 31 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q8 q56 q15) (HB.a_pos (Slot.I t))) :) :);
                               have q249 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q24 16 q15 31 rfl rfl) _ _ (Tropic.spot_intro q8 q24 33 q23 31 rfl rfl) (Classical.byContradiction q248) q60 (Tropic.Mag.twoMark q8 q45) :);
                               have q250 := (Tropic.Mag.plus _ _ _ _ q72 _ (Tropic.Mag.plus _ _ _ _ q200 _ q249) :); have q254 := (fun (q252 : Tropic.Good q8 true false q23) => Tropic.Step.cmp_link _ _ _ _
                               (Classical.byContradiction q248) q60 (Tropic.Step.sign_zero _ _ q252 q206) :); have q256 := (fun (q251 : ¬Tropic.Promo q8 true q23 q14) => Tropic.Lin.finish q8 q24 true q23 false (Tropic.Pack.spot
                               (Nat.pow 31 33)) (Tropic.spot_intro q8 q24 33 q23 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 19))
                               (Tropic.Pack.spot (Nat.pow 31 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 32)) 1)
                               (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 16)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 33)) (Tropic.Pack.spot (Nat.pow 31 32))) (Tropic.Pack.swap
                               (Tropic.Pack.spot (Nat.pow 31 14)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 19)) 2))) (@Tropic.Lin.plus q8 q24 _ q23 _
                               (Tropic.Lin.ofZero _ _ true q23 _ q173) _ (@Tropic.Lin.plus q8 q24 _ q23 _ (@Tropic.Lin.ofNotPromo q8 q24 q23 _ q14 _ (Tropic.spot_intro q8 q24 14 q14 31 rfl rfl) q251) _ q179)) 0
                               (@Tropic.checked q8 q24 _ 31 rfl rfl) q254 :); have q257 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q256) :); have q258 := (Tropic.Step.cmp_link _ _ _ _
                               (Classical.byContradiction q248) q60 :); have q259 := (Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q8 q24 33 q23 31 rfl rfl) _ _ (Tropic.spot_intro q8 q24 14 q14 31 rfl rfl) q257 q258
                               (Tropic.Mag.twoMark q8 q45) :); have q260 := (Tropic.Mag.plus _ _ _ _ q129 _ (Tropic.Mag.plus _ _ _ _ q259 _ q234) :); have q261 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q54 _ q68) _
                               (Tropic.Mag.plus _ _ _ _ q250 _ q260) :); have q262 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q24 9 q13 31 rfl rfl) _ _ (Tropic.spot_intro q8 q24 10 q6 31 rfl rfl) q1 q38 _ q261
                               (@Tropic.checked q8 q24 _ 31 rfl rfl) :); have q263 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q262 q139) q145 :); have q264 := (Tropic.Mag.joinOut _ _ _ _
                               (Tropic.Mag.joinOut _ _ _ _ q263 q149) q154 :); have q265 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q264 q160) (@Tropic.Mag.forceOut q8 q24 q45 q44 q13 _
                               (Tropic.spot_intro q8 q24 9 q13 31 rfl rfl) q9 _ (Tropic.spot_intro q8 q24 4 q9 31 rfl rfl) q65 q38 _ (@Tropic.Mag.plus q8 q24 q45 _ (Tropic.Mag.ofUnit _ _ q45 _ q134) _
                               (@Tropic.Mag.plus q8 q24 q45 _ q64 _ q66)) (@Tropic.checked q8 q24 _ 31 rfl rfl)) :); (Tropic.Mag.finish _ _ q265 :) :); have q267 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                               (Tropic.spot_intro q8 q24 30 q21 31 rfl rfl) q266 :); have q268 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 3)) q198 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 30))) q267 :);
                               have q269 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q5 _ q78) _ q268 :); have q322 := (fun (q270 : Tropic.Cmp q8 q34 q5 a) => have q271 := (Tropic.Mag.weak _ _ _ _ _ _
                               (Tropic.spot_intro q8 q24 11 q5 31 rfl rfl) _ _ (Tropic.spot_intro q8 q24 7 a 31 rfl rfl) q270 q82 (Tropic.Mag.twoMark q8 q45) :); have q299 := (fun (q273 : Tropic.Cmp q8 q34 q15 q17) =>
                               have q274 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q24 16 q15 31 rfl rfl) _ _ (Tropic.spot_intro q8 q24 19 q17 31 rfl rfl) q273 q60 (Tropic.Mag.twoMark q8 q45) :);
                               have q292 := (Tropic.Mag.plus _ _ _ _ q220 _ (Tropic.Mag.plus _ _ _ _ q274 _ q291) :); have q293 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q24 q45 _ q72 _
                               (@Tropic.Mag.plus q8 q24 q45 _ q271 _ q129)) _ q292 :); have q294 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q54 _ q68) _ q293 :); have q295 := (Tropic.Mag.forceOut _ _ _ _ _ _
                               (Tropic.spot_intro q8 q24 9 q13 31 rfl rfl) _ _ (Tropic.spot_intro q8 q24 10 q6 31 rfl rfl) q1 q38 _ q294 (@Tropic.checked q8 q24 _ 31 rfl rfl) :); have q296 := (Tropic.Mag.joinOut _ _ _ _
                               (Tropic.Mag.joinOut _ _ _ _ q295 q139) q145 :); have q297 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q296 q149) q154 :); have q298 := (Tropic.Mag.joinOut _ _ _ _
                               (Tropic.Mag.joinOut _ _ _ _ q297 q160) (@Tropic.Mag.forceOut q8 q24 q45 q44 q13 _ (Tropic.spot_intro q8 q24 9 q13 31 rfl rfl) q9 _ (Tropic.spot_intro q8 q24 4 q9 31 rfl rfl) q65 q38 _
                               (@Tropic.Mag.plus q8 q24 q45 _ (Tropic.Mag.ofUnit _ _ q45 _ q134) _ (@Tropic.Mag.plus q8 q24 q45 _ q64 _ q66)) (@Tropic.checked q8 q24 _ 31 rfl rfl)) :); (Tropic.Mag.finish _ _ q298 :) :);
                               have q300 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q24 19 q17 31 rfl rfl) q299 :); have q304 := (fun (q272 : ¬Tropic.Cmp q8 q34 q15 q23) =>
                               have q301 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q8 q24 33 q23 31 rfl rfl) q272 :); have q302 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 19))) q300
                               (Tropic.Pack.spot (Nat.pow 31 33)) q301 :); (Tropic.Lin.finish q8 q24 true q15 true (Tropic.Pack.spot (Nat.pow 31 16)) (Tropic.spot_intro q8 q24 16 q15 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 19)) (Tropic.Pack.spot (Nat.pow 31 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14)))) (Tropic.Pack.plus (Tropic.Pack.plus
                               (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 32)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 16)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                               (Nat.pow 31 33)) (Tropic.Pack.spot (Nat.pow 31 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 19))) (Tropic.Pack.spot
                               (Nat.pow 31 33)))) (Tropic.Lin.plus _ _ _ _ _ q202 _ q302) 0 (@Tropic.checked q8 q24 _ 31 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q8 q56 q15) (HB.a_pos (Slot.I t))) :) :);
                               have q305 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q24 16 q15 31 rfl rfl) _ _ (Tropic.spot_intro q8 q24 33 q23 31 rfl rfl) (Classical.byContradiction q304) q60 (Tropic.Mag.twoMark q8 q45) :);
                               have q306 := (Tropic.Mag.plus _ _ _ _ q72 _ (Tropic.Mag.plus _ _ _ _ q271 _ q305) :); have q310 := (fun (q308 : Tropic.Good q8 true false q23) => Tropic.Step.cmp_link _ _ _ _
                               (Classical.byContradiction q304) q60 (Tropic.Step.sign_zero _ _ q308 q206) :); have q312 := (fun (q307 : ¬Tropic.Promo q8 true q23 q14) => Tropic.Lin.finish q8 q24 true q23 false (Tropic.Pack.spot
                               (Nat.pow 31 33)) (Tropic.spot_intro q8 q24 33 q23 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 19))
                               (Tropic.Pack.spot (Nat.pow 31 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 32)) 1)
                               (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 16)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 33)) (Tropic.Pack.spot (Nat.pow 31 32))) (Tropic.Pack.swap
                               (Tropic.Pack.spot (Nat.pow 31 14)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 19)) 2))) (@Tropic.Lin.plus q8 q24 _ q23 _
                               (Tropic.Lin.ofZero _ _ true q23 _ q173) _ (@Tropic.Lin.plus q8 q24 _ q23 _ (@Tropic.Lin.ofNotPromo q8 q24 q23 _ q14 _ (Tropic.spot_intro q8 q24 14 q14 31 rfl rfl) q307) _ q179)) 0
                               (@Tropic.checked q8 q24 _ 31 rfl rfl) q310 :); have q313 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q312) :); have q314 := (Tropic.Step.cmp_link _ _ _ _
                               (Classical.byContradiction q304) q60 :); have q315 := (Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q8 q24 33 q23 31 rfl rfl) _ _ (Tropic.spot_intro q8 q24 14 q14 31 rfl rfl) q313 q314
                               (Tropic.Mag.twoMark q8 q45) :); have q316 := (Tropic.Mag.plus _ _ _ _ q129 _ (Tropic.Mag.plus _ _ _ _ q315 _ q291) :); have q317 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q54 _ q68) _
                               (Tropic.Mag.plus _ _ _ _ q306 _ q316) :); have q318 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q24 9 q13 31 rfl rfl) _ _ (Tropic.spot_intro q8 q24 10 q6 31 rfl rfl) q1 q38 _ q317
                               (@Tropic.checked q8 q24 _ 31 rfl rfl) :); have q319 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q318 q139) q145 :); have q320 := (Tropic.Mag.joinOut _ _ _ _
                               (Tropic.Mag.joinOut _ _ _ _ q319 q149) q154 :); have q321 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q320 q160) (@Tropic.Mag.forceOut q8 q24 q45 q44 q13 _
                               (Tropic.spot_intro q8 q24 9 q13 31 rfl rfl) q9 _ (Tropic.spot_intro q8 q24 4 q9 31 rfl rfl) q65 q38 _ (@Tropic.Mag.plus q8 q24 q45 _ (Tropic.Mag.ofUnit _ _ q45 _ q134) _
                               (@Tropic.Mag.plus q8 q24 q45 _ q64 _ q66)) (@Tropic.checked q8 q24 _ 31 rfl rfl)) :); (Tropic.Mag.finish _ _ q321 :) :); have q323 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                               (Tropic.spot_intro q8 q24 7 a 31 rfl rfl) q322 :); have q375 := (fun (q324 : Tropic.Cmp q8 q34 q5 q11) => have q325 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q24 11 q5 31 rfl rfl) _ _
                               (Tropic.spot_intro q8 q24 6 q11 31 rfl rfl) q324 q82 (Tropic.Mag.twoMark q8 q45) :); have q341 := (fun (q339 : Tropic.Good q8 true false q11) => Tropic.Step.cmp_link _ _ _ _ q324 q82
                               (Tropic.Step.sign_zero _ _ q339 q99) :); have q343 := (fun (q329 : ¬Tropic.Cmp q8 q34 q11 q9) => have q331 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q24 4 q9 31 rfl rfl) q329 :);
                               have q332 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 0)) q330 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))) q331 :); have q333 := (Tropic.Lin.plus _ _ _ _ _
                               (@Tropic.Lin.ofZero q8 q24 _ q11 _ q28) _ q332 :); (Tropic.Lin.finish q8 q24 true q11 false (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.spot_intro q8 q24 6 q11 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))))) (Tropic.Pack.plus
                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7)))) (Tropic.Pack.plus (Tropic.Pack.plus
                               (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.swap
                               (Tropic.Pack.spot (Nat.pow 31 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 31 8)))))) (Tropic.Lin.plus _ _ _ _ _ q333 _ q338) 0 (@Tropic.checked q8 q24 _ 31 rfl rfl) q341 :) :); have q344 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q24 6 q11 31 rfl rfl) _ _
                               (Tropic.spot_intro q8 q24 4 q9 31 rfl rfl) (Classical.byContradiction q343) (Tropic.Step.cmp_link _ _ _ _ q324 q82) (Tropic.Mag.twoMark q8 q45) :); have q352 := (fun (q327 : Tropic.Cmp q8 q34 q15 q17) =>
                               have q328 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q24 16 q15 31 rfl rfl) _ _ (Tropic.spot_intro q8 q24 19 q17 31 rfl rfl) q327 q60 (Tropic.Mag.twoMark q8 q45) :);
                               have q345 := (Tropic.Mag.plus _ _ _ _ q220 _ (Tropic.Mag.plus _ _ _ _ q328 _ q344) :); have q346 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q24 q45 _ q72 _
                               (@Tropic.Mag.plus q8 q24 q45 _ q325 _ q129)) _ q345 :); have q347 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q54 _ q68) _ q346 :); have q348 := (Tropic.Mag.forceOut _ _ _ _ _ _
                               (Tropic.spot_intro q8 q24 9 q13 31 rfl rfl) _ _ (Tropic.spot_intro q8 q24 10 q6 31 rfl rfl) q1 q38 _ q347 (@Tropic.checked q8 q24 _ 31 rfl rfl) :); have q349 := (Tropic.Mag.joinOut _ _ _ _
                               (Tropic.Mag.joinOut _ _ _ _ q348 q139) q145 :); have q350 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q349 q149) q154 :); have q351 := (Tropic.Mag.joinOut _ _ _ _
                               (Tropic.Mag.joinOut _ _ _ _ q350 q160) (@Tropic.Mag.forceOut q8 q24 q45 q44 q13 _ (Tropic.spot_intro q8 q24 9 q13 31 rfl rfl) q9 _ (Tropic.spot_intro q8 q24 4 q9 31 rfl rfl) q65 q38 _
                               (@Tropic.Mag.plus q8 q24 q45 _ (Tropic.Mag.ofUnit _ _ q45 _ q134) _ (@Tropic.Mag.plus q8 q24 q45 _ q64 _ q66)) (@Tropic.checked q8 q24 _ 31 rfl rfl)) :); (Tropic.Mag.finish _ _ q351 :) :);
                               have q353 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q24 19 q17 31 rfl rfl) q352 :); have q357 := (fun (q326 : ¬Tropic.Cmp q8 q34 q15 q23) =>
                               have q354 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q8 q24 33 q23 31 rfl rfl) q326 :); have q355 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 19))) q353
                               (Tropic.Pack.spot (Nat.pow 31 33)) q354 :); (Tropic.Lin.finish q8 q24 true q15 true (Tropic.Pack.spot (Nat.pow 31 16)) (Tropic.spot_intro q8 q24 16 q15 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 19)) (Tropic.Pack.spot (Nat.pow 31 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14)))) (Tropic.Pack.plus (Tropic.Pack.plus
                               (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 32)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 16)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                               (Nat.pow 31 33)) (Tropic.Pack.spot (Nat.pow 31 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 19))) (Tropic.Pack.spot
                               (Nat.pow 31 33)))) (Tropic.Lin.plus _ _ _ _ _ q202 _ q355) 0 (@Tropic.checked q8 q24 _ 31 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q8 q56 q15) (HB.a_pos (Slot.I t))) :) :);
                               have q358 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q24 16 q15 31 rfl rfl) _ _ (Tropic.spot_intro q8 q24 33 q23 31 rfl rfl) (Classical.byContradiction q357) q60 (Tropic.Mag.twoMark q8 q45) :);
                               have q359 := (Tropic.Mag.plus _ _ _ _ q72 _ (Tropic.Mag.plus _ _ _ _ q325 _ q358) :); have q363 := (fun (q361 : Tropic.Good q8 true false q23) => Tropic.Step.cmp_link _ _ _ _
                               (Classical.byContradiction q357) q60 (Tropic.Step.sign_zero _ _ q361 q206) :); have q365 := (fun (q360 : ¬Tropic.Promo q8 true q23 q14) => Tropic.Lin.finish q8 q24 true q23 false (Tropic.Pack.spot
                               (Nat.pow 31 33)) (Tropic.spot_intro q8 q24 33 q23 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 19))
                               (Tropic.Pack.spot (Nat.pow 31 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 32)) 1)
                               (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 16)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 33)) (Tropic.Pack.spot (Nat.pow 31 32))) (Tropic.Pack.swap
                               (Tropic.Pack.spot (Nat.pow 31 14)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 19)) 2))) (@Tropic.Lin.plus q8 q24 _ q23 _
                               (Tropic.Lin.ofZero _ _ true q23 _ q173) _ (@Tropic.Lin.plus q8 q24 _ q23 _ (@Tropic.Lin.ofNotPromo q8 q24 q23 _ q14 _ (Tropic.spot_intro q8 q24 14 q14 31 rfl rfl) q360) _ q179)) 0
                               (@Tropic.checked q8 q24 _ 31 rfl rfl) q363 :); have q366 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q365) :); have q367 := (Tropic.Step.cmp_link _ _ _ _
                               (Classical.byContradiction q357) q60 :); have q368 := (Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q8 q24 33 q23 31 rfl rfl) _ _ (Tropic.spot_intro q8 q24 14 q14 31 rfl rfl) q366 q367
                               (Tropic.Mag.twoMark q8 q45) :); have q369 := (Tropic.Mag.plus _ _ _ _ q129 _ (Tropic.Mag.plus _ _ _ _ q368 _ q344) :); have q370 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q54 _ q68) _
                               (Tropic.Mag.plus _ _ _ _ q359 _ q369) :); have q371 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q24 9 q13 31 rfl rfl) _ _ (Tropic.spot_intro q8 q24 10 q6 31 rfl rfl) q1 q38 _ q370
                               (@Tropic.checked q8 q24 _ 31 rfl rfl) :); have q372 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q371 q139) q145 :); have q373 := (Tropic.Mag.joinOut _ _ _ _
                               (Tropic.Mag.joinOut _ _ _ _ q372 q149) q154 :); have q374 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q373 q160) (@Tropic.Mag.forceOut q8 q24 q45 q44 q13 _
                               (Tropic.spot_intro q8 q24 9 q13 31 rfl rfl) q9 _ (Tropic.spot_intro q8 q24 4 q9 31 rfl rfl) q65 q38 _ (@Tropic.Mag.plus q8 q24 q45 _ (Tropic.Mag.ofUnit _ _ q45 _ q134) _
                               (@Tropic.Mag.plus q8 q24 q45 _ q64 _ q66)) (@Tropic.checked q8 q24 _ 31 rfl rfl)) :); (Tropic.Mag.finish _ _ q374 :) :); have q376 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                               (Tropic.spot_intro q8 q24 6 q11 31 rfl rfl) q375 :); have q381 := (fun (q73 : ¬Tropic.Cmp q8 q34 q5 q12) => have q377 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                               (Tropic.spot_intro q8 q24 8 q12 31 rfl rfl) q73 :); have q378 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 6)) q376 (Tropic.Pack.spot (Nat.pow 31 8)) q377 :); have q379 := (Tropic.Lin.plus _ _ _ _
                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))) q323 _ q378 :); (Tropic.Lin.finish q8 q24 false q5 true (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.spot_intro q8 q24 11 q5 31 rfl rfl) (Tropic.Pack.plus
                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 31 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.Pack.spot (Nat.pow 31 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 31 29))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5)))))))
                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 30)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 29)))) (Tropic.Pack.plus
                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))))) (Tropic.Pack.swap
                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))))))) (Tropic.Pack.plus (Tropic.Pack.spot
                               (Nat.pow 31 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 30))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 6))
                               (Tropic.Pack.spot (Nat.pow 31 8))))) (Tropic.Lin.plus _ _ _ _ _ q269 _ q379) 0 (@Tropic.checked q8 q24 _ 31 rfl rfl) q82 :) :); have q382 := (Tropic.Mag.weak _ _ _ _ _ _
                               (Tropic.spot_intro q8 q24 11 q5 31 rfl rfl) _ _ (Tropic.spot_intro q8 q24 8 q12 31 rfl rfl) (Classical.byContradiction q381) q82 (Tropic.Mag.twoMark q8 q45) :); have q409 := (Tropic.Step.cmp_link _ _ _ _
                               (Classical.byContradiction q381) q82 :); have q417 := (fun (q33 : Tropic.Cmp q8 q34 q12 q9) => have q392 := (fun (q384 : Tropic.Cmp q8 q34 q15 q17) => have q385 := (Tropic.Mag.plus _ _ _ _ q220 _
                               (@Tropic.Mag.plus q8 q24 q45 _ (@Tropic.Mag.weak q8 q24 q45 q34 q15 _ (Tropic.spot_intro q8 q24 16 q15 31 rfl rfl) q17 _ (Tropic.spot_intro q8 q24 19 q17 31 rfl rfl) q384 q60 (Tropic.Mag.twoMark q8 q45)) _
                               (@Tropic.Mag.weak q8 q24 q45 q34 q12 _ (Tropic.spot_intro q8 q24 8 q12 31 rfl rfl) q9 _ (Tropic.spot_intro q8 q24 4 q9 31 rfl rfl) q33 (@Tropic.Step.cmp_link q8 q34 q5 q12 (Classical.byContradiction q381) q82)
                               (Tropic.Mag.twoMark q8 q45))) :); have q386 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q24 q45 _ q72 _ (@Tropic.Mag.plus q8 q24 q45 _ q382 _ q129)) _ q385 :); have q387 := (Tropic.Mag.plus _ _ _ _
                               (Tropic.Mag.plus _ _ _ _ q54 _ q68) _ q386 :); have q388 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q24 9 q13 31 rfl rfl) _ _ (Tropic.spot_intro q8 q24 10 q6 31 rfl rfl) q1 q38 _ q387
                               (@Tropic.checked q8 q24 _ 31 rfl rfl) :); have q389 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q388 q139) q145 :); have q390 := (Tropic.Mag.joinOut _ _ _ _
                               (Tropic.Mag.joinOut _ _ _ _ q389 q149) q154 :); have q391 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q390 q160) (@Tropic.Mag.forceOut q8 q24 q45 q44 q13 _
                               (Tropic.spot_intro q8 q24 9 q13 31 rfl rfl) q9 _ (Tropic.spot_intro q8 q24 4 q9 31 rfl rfl) q65 q38 _ (@Tropic.Mag.plus q8 q24 q45 _ (Tropic.Mag.ofUnit _ _ q45 _ q134) _
                               (@Tropic.Mag.plus q8 q24 q45 _ q64 _ q66)) (@Tropic.checked q8 q24 _ 31 rfl rfl)) :); (Tropic.Mag.finish _ _ q391 :) :); have q393 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                               (Tropic.spot_intro q8 q24 19 q17 31 rfl rfl) q392 :); have q397 := (fun (q383 : ¬Tropic.Cmp q8 q34 q15 q23) => have q394 := (Tropic.Lin.ofSmall _ _ true _ false _ _
                               (Tropic.spot_intro q8 q24 33 q23 31 rfl rfl) q383 :); have q395 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 19))) q393 (Tropic.Pack.spot (Nat.pow 31 33)) q394 :);
                               (Tropic.Lin.finish q8 q24 true q15 true (Tropic.Pack.spot (Nat.pow 31 16)) (Tropic.spot_intro q8 q24 16 q15 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                               (Nat.pow 31 19)) (Tropic.Pack.spot (Nat.pow 31 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 32)) 1)
                               (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 16)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 33)) (Tropic.Pack.spot (Nat.pow 31 32)))
                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 19))) (Tropic.Pack.spot (Nat.pow 31 33)))) (Tropic.Lin.plus _ _ _ _ _ q202 _ q395) 0
                               (@Tropic.checked q8 q24 _ 31 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q8 q56 q15) (HB.a_pos (Slot.I t))) :) :); have q398 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q24 16 q15 31 rfl rfl) _ _
                               (Tropic.spot_intro q8 q24 33 q23 31 rfl rfl) (Classical.byContradiction q397) q60 (Tropic.Mag.twoMark q8 q45) :); have q399 := (Tropic.Mag.plus _ _ _ _ q72 _ (Tropic.Mag.plus _ _ _ _ q382 _ q398) :);
                               have q403 := (fun (q401 : Tropic.Good q8 true false q23) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q397) q60 (Tropic.Step.sign_zero _ _ q401 q206) :); have q405 := (fun
                               (q400 : ¬Tropic.Promo q8 true q23 q14) => Tropic.Lin.finish q8 q24 true q23 false (Tropic.Pack.spot (Nat.pow 31 33)) (Tropic.spot_intro q8 q24 33 q23 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                               (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 19)) (Tropic.Pack.spot (Nat.pow 31 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))))) 2)
                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 32)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 16)) 2)))) (Tropic.Pack.plus
                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 33)) (Tropic.Pack.spot (Nat.pow 31 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 31 14))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 19)) 2))) (@Tropic.Lin.plus q8 q24 _ q23 _ (Tropic.Lin.ofZero _ _ true q23 _ q173) _ (@Tropic.Lin.plus q8 q24 _ q23 _
                               (@Tropic.Lin.ofNotPromo q8 q24 q23 _ q14 _ (Tropic.spot_intro q8 q24 14 q14 31 rfl rfl) q400) _ q179)) 0 (@Tropic.checked q8 q24 _ 31 rfl rfl) q403 :); have q406 := (Tropic.Step.promo_cmp _ _ _ _
                               (Classical.byContradiction q405) :); have q407 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q397) q60 :); have q408 := (Tropic.Mag.weak _ _ _ q34 _ _
                               (Tropic.spot_intro q8 q24 33 q23 31 rfl rfl) _ _ (Tropic.spot_intro q8 q24 14 q14 31 rfl rfl) q406 q407 (Tropic.Mag.twoMark q8 q45) :); have q410 := (Tropic.Mag.weak _ _ _ _ _ _
                               (Tropic.spot_intro q8 q24 8 q12 31 rfl rfl) _ _ (Tropic.spot_intro q8 q24 4 q9 31 rfl rfl) q33 q409 (Tropic.Mag.twoMark q8 q45) :); have q411 := (Tropic.Mag.plus _ _ _ _ q129 _
                               (Tropic.Mag.plus _ _ _ _ q408 _ q410) :); have q412 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q54 _ q68) _ (Tropic.Mag.plus _ _ _ _ q399 _ q411) :); have q413 := (Tropic.Mag.forceOut _ _ _ _ _ _
                               (Tropic.spot_intro q8 q24 9 q13 31 rfl rfl) _ _ (Tropic.spot_intro q8 q24 10 q6 31 rfl rfl) q1 q38 _ q412 (@Tropic.checked q8 q24 _ 31 rfl rfl) :); have q414 := (Tropic.Mag.joinOut _ _ _ _
                               (Tropic.Mag.joinOut _ _ _ _ q413 q139) q145 :); have q415 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q414 q149) q154 :); have q416 := (Tropic.Mag.joinOut _ _ _ _
                               (Tropic.Mag.joinOut _ _ _ _ q415 q160) (@Tropic.Mag.forceOut q8 q24 q45 q44 q13 _ (Tropic.spot_intro q8 q24 9 q13 31 rfl rfl) q9 _ (Tropic.spot_intro q8 q24 4 q9 31 rfl rfl) q65 q38 _
                               (@Tropic.Mag.plus q8 q24 q45 _ (Tropic.Mag.ofUnit _ _ q45 _ q134) _ (@Tropic.Mag.plus q8 q24 q45 _ q64 _ q66)) (@Tropic.checked q8 q24 _ 31 rfl rfl)) :); (Tropic.Mag.finish _ _ q416 :) :);
                               have q418 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q24 4 q9 31 rfl rfl) q417 :); have q419 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 0)) q32 (Tropic.Pack.swap
                               (Tropic.Pack.spot (Nat.pow 31 4))) q418 :); have q420 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q28) _ q419 :); have q428 := (fun (q426 : Tropic.Good q8 true false q12) =>
                               Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q381) q82 (Tropic.Step.sign_zero _ _ q426 q101) :);
                               (Tropic.Lin.finish q8 q24 true q12 false (Tropic.Pack.spot (Nat.pow 31 8)) (@Tropic.spot_intro _ _ 8 _ 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                  (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                  (Nat.pow 31 6)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Pack.spot
                                  (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))) (Tropic.Pack.plus
                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))))) (Tropic.Lin.plus _ _ _ _ _ q420 _ q425) 0
                                  (@Tropic.checked q8 q24 _ 31 rfl rfl) q428 :)
                             exact Classical.byContradiction q430)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                         let q2 := z.toParams
                                                                         let q3 := q2.toSettings
                                                                         let q4 := q3.G
                                                                         let q5 := y - x
                                                                         have q6 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                         have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                         let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                                                         let q9 := Scale.v (Params.d q2)
                                                                         let q10 := Tropic.Step.one q8
                                                                         have q11 := @Iff.mp _ (¬Tropic.Cmp q8 q9 q3.bar q10) (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))
                                                                         let q12 := Scale.v q3.r
                                                                         have q13 := Tropic.Step.cmp_link q8 q12 q3.bar q10 (And.left q6) (Tropic.Step.cmp_z _ _ _ _ q11)
                                                                         have q16 := fun (q14 : Tropic.Good q8 false false q5) => have q15 := (@Iff.mpr _ (Tropic.Good q8 true true q5) (Tropic.Op.leSub q8 y x)
                                                                           (Tropic.Step.of_zero q8 q5 true q14) :); (Iff.mp (Tropic.Op.ltNot q8 x y) j q15 :)
                                                                         let q18 := HB.ell (Slot.I t)
                                                                         let q19 := Tropic.Step.zero q8
                                                                         have q21 := fun (q17 : Tropic.Good q8 false false q18) => @Iff.mp (0 < q18) (¬Tropic.Good q8 true true q18) (Tropic.Op.ltNot q8 q19 q18) (HB.ell_pos (Slot.I t))
                                                                           (Tropic.Step.of_zero q8 q18 true q17)
                                                                         have q22 := Tropic.Step.prod_nz q8 q5 q18 (q5 * Slot.ell t) rfl q16 q21
                                                                         let q23 := Params.slotCap q2
                                                                         let q24 := Params.floorWide q2
                                                                         let q25 : (Tropic.Basis q8) := { base := 19, env := Tropic.fork q8 10 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10) fun h => q5 * Slot.ell t)
                                                                                                            (Tropic.fork q8 2 (fun h => q5) (Tropic.fork q8 3 (fun h => q18) fun h => Tropic.Step.cost q8 q23))) (Tropic.fork q8 7
                                                                                                            (Tropic.fork q8 5 (fun h => q23) (Tropic.fork q8 6 (fun h => q24) fun h => Tropic.Step.cost q8 q24)) (Tropic.fork q8 8 (fun h => q9)
                                                                                                            (Tropic.fork q8 9 (fun h => Tropic.Step.cost q8 q9) fun h => q3.bar)))) (Tropic.fork q8 16 (Tropic.fork q8 13 (Tropic.fork q8 11
                                                                           (fun h => Scale.v q3.h) (Tropic.fork q8 12 (fun h => Tropic.Step.cost q8 (Scale.v q3.h)) fun h => Scale.v q4)) (Tropic.fork q8 14 (fun h => Tropic.Step.cost q8
                                                                           (Scale.v q4)) (Tropic.fork q8 15 (fun h => x) fun h => y))) (Tropic.fork q8 19 (Tropic.fork q8 17 (fun h => Tropic.Op.sub q8 (Slot.t s) q23) (Tropic.fork q8 18
                                                                           (fun h => Slot.t s) fun h => Tropic.Op.sub q8 a x)) (Tropic.fork q8 20 (fun h => a) (Tropic.fork q8 21 (fun h => Tropic.Op.sub q8 y (Slot.t s)) fun h =>
                                                                           Tropic.Op.sub q8 q10 q18)))) }
                                                                         have q26 := Tropic.spot_intro q8 q25 1 (q5 * Slot.ell t) 19 rfl rfl
                                                                         have q27 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (q5 * Slot.ell t)
                                                                         have q28 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q25 2 q5 19 rfl rfl) _ _ (Tropic.spot_intro q8 q25 3 q18 19 rfl rfl) _ _ q26 q27 q22
                                                                         have q29 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Scale.v q4) q23) q24) q9) q12)
                                                                           (Scale.v q3.h)) _ q28
                                                                         have q30 := Tropic.Mag.rootMark q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Scale.v q4) q23) q24) q9) q12)
                                                                           (Scale.v q3.h))
                                                                         have q31 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q30)
                                                                         have q32 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q31)
                                                                         have q33 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q25 4 _ 19 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q32)
                                                                         let q34 := Scale.v q3.u
                                                                         have q35 := @Iff.mp _ (¬Tropic.Cmp q8 q34 q23 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                                         let q36 := Tropic.Step.two q8
                                                                         have q37 := Tropic.spot_intro q8 q25 4 (Tropic.Step.cost q8 q23) 19 rfl rfl
                                                                         have q38 := Tropic.Mag.twoMark q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Scale.v q4) q23) q24) q9) q12)
                                                                           (Scale.v q3.h))
                                                                         have q39 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q8 q25 5 q23 19 rfl rfl) _ _ q37 (Tropic.Step.cost_lb q8 q23) (Tropic.Step.cmp_z _ _ _ _ q35) q38
                                                                         have q41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q25 _ (@Tropic.Lin.radd q8 q25 q5 _ (Tropic.spot_intro q8 q25 2 q5 19 rfl rfl) x _
                                                                           (@Tropic.spot_intro q8 q25 15 x 19 rfl rfl) y _ (@Tropic.spot_intro q8 q25 16 y 19 rfl rfl) (@Tropic.Op.subRow q8 y x))) _ (@Tropic.Lin.radd q8 q25 _ _
                                                                           (@Tropic.spot_intro q8 q25 17 _ 19 rfl rfl) q23 _ (Tropic.spot_intro q8 q25 5 q23 19 rfl rfl) _ _ (@Tropic.spot_intro q8 q25 18 _ 19 rfl rfl)
                                                                           (@Tropic.Op.subRow q8 _ q23))
                                                                         have q42 := Tropic.Lin.rzPlus _ _ _ q41 _ (@Tropic.Lin.rzPlus q8 q25 _ (@Tropic.Lin.radd q8 q25 _ _ (@Tropic.spot_intro q8 q25 19 _ 19 rfl rfl) x _
                                                                           (@Tropic.spot_intro q8 q25 15 x 19 rfl rfl) a _ (@Tropic.spot_intro q8 q25 20 a 19 rfl rfl) (@Tropic.Op.subRow q8 a x)) _ (@Tropic.Lin.radd q8 q25 _ _
                                                                           (@Tropic.spot_intro q8 q25 21 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q8 q25 18 _ 19 rfl rfl) y _ (@Tropic.spot_intro q8 q25 16 y 19 rfl rfl)
                                                                           (@Tropic.Op.subRow q8 y _)))
                                                                         have q44 := Tropic.spot_intro q8 q25 17 (Tropic.Op.sub q8 (Slot.t s) q23) 19 rfl rfl
                                                                         have q45 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 (Slot.t s) q23)) (Tropic.Op.leSub q8 (Slot.t s) q23) (@And.right _ _ (@And.right _ _ sl))
                                                                         have q50 := fun (q48 : ¬Tropic.Good q8 true false a) => @Iff.mp (0 < a) (¬Tropic.Good q8 true true a) (Tropic.Op.ltNot q8 q19 a) (@And.left _ _ ax)
                                                                           (Tropic.Step.sign_cover _ _ q48)
                                                                         have q51 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (Tropic.spot_intro q8 q25 20 a 19 rfl rfl) (Classical.byContradiction q50)
                                                                         have q52 := Tropic.spot_intro q8 q25 19 (Tropic.Op.sub q8 a x) 19 rfl rfl
                                                                         have q53 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 a x)) (Tropic.Op.leSub q8 a x) i
                                                                         have q54 := Tropic.spot_intro q8 q25 21 (Tropic.Op.sub q8 y (Slot.t s)) 19 rfl rfl
                                                                         have q55 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 y (Slot.t s))) (Tropic.Op.leSub q8 y (Slot.t s)) l
                                                                         have q56 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 19))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q52 q53) (Tropic.Pack.swap
                                                                           (Tropic.Pack.spot (Nat.pow 19 21))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q54 q55)
                                                                         have q57 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 20)) q51 _ q56
                                                                         have q60 := fun (q58 : Tropic.Good q8 true true q5) => Iff.mp (Tropic.Op.ltNot q8 x y) j (@Iff.mpr _ _ (Tropic.Op.leSub q8 y x) q58)
                                                                         have q62 := fun (q40 : ¬Tropic.Promo q8 true q5 q23) => have q43 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q25 5 q23 19 rfl rfl) q40 :);
                                                                           have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) q43 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 17)))
                                                                           (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q44 q45) :); have q47 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q42) _ q46 :);
                                                                           (Tropic.Lin.finish q8 q25 true q5 true (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.spot_intro q8 q25 2 q5 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 15)))
                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 16))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 17)) (Tropic.Pack.spot (Nat.pow 19 5)))
                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 18))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 19)) (Tropic.Pack.spot
                                                                              (Nat.pow 19 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 20)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 21)) (Tropic.Pack.spot
                                                                              (Nat.pow 19 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 16)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))
                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 17))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 20)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                              (Nat.pow 19 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 21)))))) (Tropic.Lin.plus _ _ _ _ _ q47 _ q57) 0 (@Tropic.checked q8 q25 _ 19 rfl rfl) q60 :)
                                                                         have q63 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q62)
                                                                         have q64 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q8 q25 2 q5 19 rfl rfl) _ _ (Tropic.spot_intro q8 q25 5 q23 19 rfl rfl) q63 q16 q38
                                                                         have q66 := Tropic.Lin.ofZero _ _ true q18 _ (@Tropic.Lin.rzNeg q8 q25 _ (@Tropic.Lin.radd q8 q25 _ _ (@Tropic.spot_intro q8 q25 22 _ 19 rfl rfl) q18 _
                                                                           (Tropic.spot_intro q8 q25 3 q18 19 rfl rfl) q10 _ (Tropic.spot_intro q8 q25 0 q10 19 rfl rfl) (@Tropic.Op.subRow q8 q10 q18)))
                                                                         have q70 := fun (q68 : ¬Tropic.Good q8 true false (Tropic.Op.sub q8 q10 q18)) => @Iff.mp (q18 < 1) _ (Tropic.Op.ltNot q8 q18 q10) (Slot.ell_lt t) (@Iff.mpr _ _
                                                                           (@Tropic.Op.leSub q8 q10 q18) (@Tropic.Step.sign_cover q8 _ q68))
                                                                         have q71 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro q8 q25 22 _ 19 rfl rfl) (Classical.byContradiction q70)
                                                                         have q74 := fun (q65 : ¬Tropic.Cmp q8 q36 q18 q10) => have q67 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q25 0 q10 19 rfl rfl) q65 :);
                                                                           have q72 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) q67 (Tropic.Pack.spot (Nat.pow 19 22)) q71 :);
                                                                           (Tropic.Lin.finish q8 q25 true q18 true (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.spot_intro q8 q25 3 q18 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 22)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))))
                                                                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.spot (Nat.pow 19 22)))) (Tropic.Lin.plus _ _ _ _ _ q66 _ q72) 0
                                                                              (@Tropic.checked q8 q25 _ 19 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q8 q19 q18) (HB.ell_pos (Slot.I t))) :)
                                                                         have q75 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q25 3 q18 19 rfl rfl) _ _ (Tropic.spot_intro q8 q25 0 q10 19 rfl rfl)
                                                                           (Classical.byContradiction q74) q21 q38
                                                                         have q76 := Tropic.Mag.plus _ _ _ _ q39 _ (Tropic.Mag.plus _ _ _ _ q64 _ q75)
                                                                         have q77 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q29 _ q33) _ q76
                                                                         have q78 := Tropic.checked q8 q25 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))))
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap
                                                                           (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4))
                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                           (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))))))) 19 rfl rfl
                                                                         have q80 := @Iff.mp _ (¬Tropic.Cmp q8 q23 q24 q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                                         have q81 := @Iff.mp _ (¬Tropic.Cmp q8 q34 q24 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                                         have q82 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q8 q25 6 q24 19 rfl rfl) _ _ (@Tropic.spot_intro q8 q25 7 _ 19 rfl rfl) (Tropic.Step.cost_lb q8 q24)
                                                                           (Tropic.Step.cmp_z _ _ _ _ q81) q38
                                                                         have q83 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 q25 _ q24 _ (@Tropic.spot_intro q8 q25 7 _ 19 rfl rfl) (@Tropic.Mag.rightMark q8 _ _ q24
                                                                           (Tropic.Mag.leftMark _ _ _ _ q31))) _ q82
                                                                         have q84 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q25 _ _ (@Tropic.Mag.ofOne q8 q25 _ (Tropic.spot_intro q8 q25 0 q10 19 rfl rfl))) _ q83
                                                                         have q85 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q25 0 q10 19 rfl rfl) _ _ (Tropic.spot_intro q8 q25 6 q24 19 rfl rfl) q80 q13 _ q84
                                                                           (@Tropic.checked q8 q25 _ 19 rfl rfl)
                                                                         have q86 := @Iff.mp _ (¬Tropic.Cmp q8 q24 q9 q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                                         have q87 := @Iff.mp _ (¬Tropic.Cmp q8 q34 q9 q10) (@Iff.refl _) (@And.left _ _ (@Params.gaps_d q2))
                                                                         have q88 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q8 q25 8 q9 19 rfl rfl) _ _ (@Tropic.spot_intro q8 q25 9 _ 19 rfl rfl) (Tropic.Step.cost_lb q8 q9)
                                                                           (Tropic.Step.cmp_z _ _ _ _ q87) q38
                                                                         have q89 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 q25 _ q9 _ (@Tropic.spot_intro q8 q25 9 _ 19 rfl rfl) (@Tropic.Mag.rightMark q8 _ _ q9 q31)) _ q88
                                                                         have q90 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q25 _ _ (@Tropic.Mag.ofOne q8 q25 _ (Tropic.spot_intro q8 q25 0 q10 19 rfl rfl))) _ q89
                                                                         have q91 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q25 0 q10 19 rfl rfl) _ _ (Tropic.spot_intro q8 q25 8 q9 19 rfl rfl) q86 q13 _ q90
                                                                           (@Tropic.checked q8 q25 _ 19 rfl rfl)
                                                                         have q94 := @Iff.mp _ (¬Tropic.Cmp q8 q12 (Scale.v q3.h) q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q6))
                                                                         have q95 := Tropic.Mag.weak _ _ _ q36 _ _ (@Tropic.spot_intro q8 q25 11 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q8 q25 12 _ 19 rfl rfl) (@Tropic.Step.cost_lb q8 _)
                                                                           (Tropic.Step.cmp_z _ _ _ _ q94) q38
                                                                         have q96 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 q25 _ _ _ (@Tropic.spot_intro q8 q25 12 _ 19 rfl rfl) (@Tropic.Mag.rightMark q8 _ _ _ q30)) _ q95
                                                                         have q97 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q25 _ _ (@Tropic.Mag.ofOne q8 q25 _ (Tropic.spot_intro q8 q25 0 q10 19 rfl rfl))) _ q96
                                                                         have q98 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q25 0 q10 19 rfl rfl) _ _ (@Tropic.spot_intro q8 q25 11 _ 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                           (@And.left _ _ (@And.right _ _ q6))) q13 _ q97 (@Tropic.checked q8 q25 _ 19 rfl rfl)
                                                                         have q99 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q3.h) (Scale.v q4) q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q6))
                                                                         have q100 := Tropic.Mag.weak _ _ _ q36 _ _ (@Tropic.spot_intro q8 q25 13 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q8 q25 14 _ 19 rfl rfl) (@Tropic.Step.cost_lb q8 _)
                                                                           (Tropic.Step.cmp_z _ _ _ _ q99) q38
                                                                         have q101 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 q25 _ _ _ (@Tropic.spot_intro q8 q25 14 _ 19 rfl rfl) (@Tropic.Mag.leftMark q8 _ _ q23 q32)) _ q100
                                                                         have q102 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q25 _ _ (@Tropic.Mag.ofOne q8 q25 _ (Tropic.spot_intro q8 q25 0 q10 19 rfl rfl))) _ q101
                                                                         have q103 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q25 0 q10 19 rfl rfl) _ _ (@Tropic.spot_intro q8 q25 13 _ 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                           (@And.right _ _ (@And.right _ _ q6))) q13 _ q102 (@Tropic.checked q8 q25 _ 19 rfl rfl)
                                                                         have q105 := fun (q1 : ¬Scale.Mod q4 (q5 * Slot.ell t)) => have q79 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                           (Tropic.spot_intro q8 q25 0 q10 19 rfl rfl) _ _ q26 q1 q13 _ q77 q78 :); have q92 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q79 q85) q91 :);
                                                                           have q93 := (Tropic.Mag.joinOut _ _ _ _ q92 (@Tropic.Mag.forceOut q8 q25 _ q9 q10 _ (Tropic.spot_intro q8 q25 0 q10 19 rfl rfl) _ _
                                                                           (@Tropic.spot_intro q8 q25 10 _ 19 rfl rfl) q11 q13 _ (@Tropic.Mag.weak q8 q25 _ q12 _ _ (@Tropic.spot_intro q8 q25 10 _ 19 rfl rfl) q10 _
                                                                           (Tropic.spot_intro q8 q25 0 q10 19 rfl rfl) (And.left q6) (Tropic.Step.cmp_z _ _ _ _ q11) (@Tropic.Mag.rightMark q8 _ _ q12 (Tropic.Mag.leftMark _ _ _ _ q30)))
                                                                           (@Tropic.checked q8 q25 _ 19 rfl rfl)) :); have q104 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q93 q98) q103 :); (Tropic.Mag.finish _ _ q104 :)
                                                                         exact Classical.byContradiction q105))]
      congr 1
      unfold d c Slot.mu; ring)
  rw [ax.2.2,ge,mul_assoc,← Scale.res_mul md (by (set_option backward.isDefEq.respectTransparency false in
                                                  let q2 := z.toParams
                                                  let q3 := q2.toSettings
                                                  have q4 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                  have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                  let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                  let q7 := Tropic.Step.one q6
                                                  have q8 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v (Params.d q2)) q3.bar q7) (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))
                                                  have q9 := Tropic.Step.cmp_link q6 (Scale.v q3.r) q3.bar q7 (And.left q4) (Tropic.Step.cmp_z _ _ _ _ q8)
                                                  let q10 := Params.slotCap q2
                                                  let q11 := Params.floorWide q2
                                                  have q12 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v q3.G) q10) q11) (Scale.v (Params.d q2)))
                                                    (Scale.v q3.r)) (Scale.v q3.h))
                                                  have q13 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q12)
                                                  have q14 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q13)
                                                  have q15 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Slot.t s) fun h =>
                                                                                        Tropic.Step.cost q6 q10)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q10) fun h => q11) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 q11) fun h =>
                                                                                        Scale.v (Params.d q2)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (Scale.v (Params.d q2))) (Tropic.fork q6 8 (fun h => q3.bar)
                                                    fun h => Scale.v q3.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q3.h)) fun h => Scale.v q3.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6
                                                    (Scale.v q3.G)) fun h => Tropic.Op.sub q6 (Slot.t s) q10))) }) 2 (Tropic.Step.cost q6 q10) 9 rfl rfl
                                                  have q16 := Tropic.Mag.marked _ _ _ _ _ q15 (Tropic.Mag.rightMark _ _ _ _ q14)
                                                  have q17 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 q7 9 rfl rfl))) _ q16
                                                  let q18 := Scale.v q3.u
                                                  have q19 := @Iff.mp _ (¬Tropic.Cmp q6 q18 q10 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                  let q20 := Tropic.Step.two q6
                                                  have q21 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Slot.t s) fun h =>
                                                                                        Tropic.Step.cost q6 q10)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q10) fun h => q11) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 q11) fun h =>
                                                                                        Scale.v (Params.d q2)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (Scale.v (Params.d q2))) (Tropic.fork q6 8 (fun h => q3.bar)
                                                    fun h => Scale.v q3.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q3.h)) fun h => Scale.v q3.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6
                                                    (Scale.v q3.G)) fun h => Tropic.Op.sub q6 (Slot.t s) q10))) }) 3 q10 9 rfl rfl
                                                  have q22 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v q3.G) q10) q11) (Scale.v (Params.d q2)))
                                                    (Scale.v q3.r)) (Scale.v q3.h))
                                                  have q23 := Tropic.Mag.weak _ _ _ q20 _ _ q21 _ _ q15 (Tropic.Step.cost_lb q6 q10) (Tropic.Step.cmp_z _ _ _ _ q19) q22
                                                  have q25 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Slot.t s) fun h =>
                                                                                        Tropic.Step.cost q6 q10)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q10) fun h => q11) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 q11) fun h =>
                                                                                        Scale.v (Params.d q2)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (Scale.v (Params.d q2))) (Tropic.fork q6 8 (fun h => q3.bar)
                                                    fun h => Scale.v q3.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q3.h)) fun h => Scale.v q3.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6
                                                    (Scale.v q3.G)) fun h => Tropic.Op.sub q6 (Slot.t s) q10))) }) 13 (Tropic.Op.sub q6 (Slot.t s) q10) 9 rfl rfl
                                                  have q26 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Slot.t s) q10)) (Tropic.Op.leSub q6 (Slot.t s) q10) (@And.right _ _ (@And.right _ _ sl))
                                                  have q30 := fun (q24 : ¬Tropic.Promo q6 true (Slot.t s) q10) => have q27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))
                                                    (@Tropic.Lin.ofNotPromo q6 _ _ _ q10 _ q21 q24) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 13))) (Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ q25 q26) :);
                                                    have q28 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 _ _ _ _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 13 _ 9 rfl rfl) q10 _ q21 _ _
                                                    (@Tropic.spot_intro q6 _ 1 _ 9 rfl rfl) (@Tropic.Op.subRow q6 _ q10))) _ q27 :);
                                                    (Tropic.Lin.finish q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Slot.t s) fun h => Tropic.Step.cost q6 q10))
                                                                               (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q10) fun h => q11) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 q11) fun h => Scale.v (Params.d q2))))
                                                                               (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (Scale.v (Params.d q2))) (Tropic.fork q6 8 (fun h => q3.bar) fun h => Scale.v q3.h))
                                                       (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q3.h)) fun h => Scale.v q3.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q3.G)) fun h =>
                                                       Tropic.Op.sub q6 (Slot.t s) q10))) }) true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 9 1)) (@Tropic.spot_intro q6 _ 1 _ 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 9 13)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 13))))) q28 0 (@Tropic.checked q6 _ _ 9 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 _ _) (@Slot.t_pos s)) :)
                                                  have q31 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q30)
                                                  have q33 := Tropic.Op.ltNot q6 (Tropic.Step.zero q6) (Slot.t s)
                                                  have q35 := fun (q32 : Tropic.Good q6 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q6 true true (Slot.t s)) q33 (Slot.t_pos s) (Tropic.Step.of_zero q6 (Slot.t s) true q32)
                                                  have q36 := Tropic.Mag.weak _ _ _ q20 _ _ (@Tropic.spot_intro q6 _ 1 _ 9 rfl rfl) _ _ q21 q31 q35 q22
                                                  have q37 := Tropic.Mag.plus _ _ _ _ q17 _ (Tropic.Mag.plus _ _ _ _ q23 _ q36)
                                                  have q38 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Slot.t s) fun h =>
                                                                                        Tropic.Step.cost q6 q10)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q10) fun h => q11) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 q11) fun h =>
                                                                                        Scale.v (Params.d q2)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (Scale.v (Params.d q2))) (Tropic.fork q6 8 (fun h => q3.bar)
                                                    fun h => Scale.v q3.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q3.h)) fun h => Scale.v q3.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6
                                                    (Scale.v q3.G)) fun h => Tropic.Op.sub q6 (Slot.t s) q10))) }) 0 q7 9 rfl rfl
                                                  have q39 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Slot.t s) fun h =>
                                                                                        Tropic.Step.cost q6 q10)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q10) fun h => q11) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 q11) fun h =>
                                                                                        Scale.v (Params.d q2)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (Scale.v (Params.d q2))) (Tropic.fork q6 8 (fun h => q3.bar)
                                                    fun h => Scale.v q3.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q3.h)) fun h => Scale.v q3.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6
                                                    (Scale.v q3.G)) fun h => Tropic.Op.sub q6 (Slot.t s) q10))) }) 1 (Slot.t s) 9 rfl rfl
                                                  have q40 := Tropic.checked q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Slot.t s) fun h => Tropic.Step.cost q6 q10))
                                                                                     (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q10) fun h => q11) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 q11) fun h => Scale.v (Params.d q2))))
                                                                                     (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (Scale.v (Params.d q2))) (Tropic.fork q6 8 (fun h => q3.bar) fun h => Scale.v q3.h))
                                                    (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q3.h)) fun h => Scale.v q3.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q3.G)) fun h =>
                                                    Tropic.Op.sub q6 (Slot.t s) q10))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2))
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                                                  have q42 := @Iff.mp _ (¬Tropic.Cmp q6 q10 q11 q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                  have q43 := @Iff.mp _ (¬Tropic.Cmp q6 q18 q11 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                  have q44 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Slot.t s) fun h =>
                                                                                        Tropic.Step.cost q6 q10)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q10) fun h => q11) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 q11) fun h =>
                                                                                        Scale.v (Params.d q2)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (Scale.v (Params.d q2))) (Tropic.fork q6 8 (fun h => q3.bar)
                                                    fun h => Scale.v q3.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q3.h)) fun h => Scale.v q3.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6
                                                    (Scale.v q3.G)) fun h => Tropic.Op.sub q6 (Slot.t s) q10))) }) 4 q11 9 rfl rfl
                                                  have q45 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Slot.t s) fun h =>
                                                                                        Tropic.Step.cost q6 q10)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q10) fun h => q11) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 q11) fun h =>
                                                                                        Scale.v (Params.d q2)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (Scale.v (Params.d q2))) (Tropic.fork q6 8 (fun h => q3.bar)
                                                    fun h => Scale.v q3.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q3.h)) fun h => Scale.v q3.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6
                                                    (Scale.v q3.G)) fun h => Tropic.Op.sub q6 (Slot.t s) q10))) }) 5 (Tropic.Step.cost q6 q11) 9 rfl rfl
                                                  have q46 := Tropic.Mag.weak _ _ _ q20 _ _ q44 _ _ q45 (Tropic.Step.cost_lb q6 q11) (Tropic.Step.cmp_z _ _ _ _ q43) q22
                                                  have q47 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ q11 _ (@Tropic.spot_intro q6 _ 5 _ 9 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ q11 (Tropic.Mag.leftMark _ _ _ _ q13))) _ q46
                                                  have q48 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q38)) _ q47
                                                  have q49 := Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ (@Tropic.spot_intro q6 _ 4 q11 9 rfl rfl) q42 q9 _ q48 (@Tropic.checked q6 _ _ 9 rfl rfl)
                                                  have q50 := @Iff.mp _ (¬Tropic.Cmp q6 q11 (Scale.v (Params.d q2)) q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                  have q51 := @Iff.mp _ (¬Tropic.Cmp q6 q18 (Scale.v (Params.d q2)) q7) (@Iff.refl _) (@And.left _ _ (@Params.gaps_d q2))
                                                  have q52 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Slot.t s) fun h =>
                                                                                        Tropic.Step.cost q6 q10)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q10) fun h => q11) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 q11) fun h =>
                                                                                        Scale.v (Params.d q2)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (Scale.v (Params.d q2))) (Tropic.fork q6 8 (fun h => q3.bar)
                                                    fun h => Scale.v q3.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q3.h)) fun h => Scale.v q3.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6
                                                    (Scale.v q3.G)) fun h => Tropic.Op.sub q6 (Slot.t s) q10))) }) 6 (Scale.v (Params.d q2)) 9 rfl rfl
                                                  have q53 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Slot.t s) fun h =>
                                                                                        Tropic.Step.cost q6 q10)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q10) fun h => q11) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 q11) fun h =>
                                                                                        Scale.v (Params.d q2)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (Scale.v (Params.d q2))) (Tropic.fork q6 8 (fun h => q3.bar)
                                                    fun h => Scale.v q3.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q3.h)) fun h => Scale.v q3.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6
                                                    (Scale.v q3.G)) fun h => Tropic.Op.sub q6 (Slot.t s) q10))) }) 7 (Tropic.Step.cost q6 (Scale.v (Params.d q2))) 9 rfl rfl
                                                  have q54 := Tropic.Mag.weak _ _ _ q20 _ _ q52 _ _ q53 (Tropic.Step.cost_lb q6 (Scale.v (Params.d q2))) (Tropic.Step.cmp_z _ _ _ _ q51) q22
                                                  have q55 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ _ _ (@Tropic.spot_intro q6 _ 7 _ 9 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ _ q13)) _ q54
                                                  have q56 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q38)) _ q55
                                                  have q57 := Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ (@Tropic.spot_intro q6 _ 6 _ 9 rfl rfl) q50 q9 _ q56 (@Tropic.checked q6 _ _ 9 rfl rfl)
                                                  have q60 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q3.r) (Scale.v q3.h) q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q4))
                                                  have q61 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Slot.t s) fun h =>
                                                                                        Tropic.Step.cost q6 q10)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q10) fun h => q11) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 q11) fun h =>
                                                                                        Scale.v (Params.d q2)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (Scale.v (Params.d q2))) (Tropic.fork q6 8 (fun h => q3.bar)
                                                    fun h => Scale.v q3.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q3.h)) fun h => Scale.v q3.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6
                                                    (Scale.v q3.G)) fun h => Tropic.Op.sub q6 (Slot.t s) q10))) }) 9 (Scale.v q3.h) 9 rfl rfl
                                                  have q62 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Slot.t s) fun h =>
                                                                                        Tropic.Step.cost q6 q10)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q10) fun h => q11) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 q11) fun h =>
                                                                                        Scale.v (Params.d q2)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (Scale.v (Params.d q2))) (Tropic.fork q6 8 (fun h => q3.bar)
                                                    fun h => Scale.v q3.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q3.h)) fun h => Scale.v q3.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6
                                                    (Scale.v q3.G)) fun h => Tropic.Op.sub q6 (Slot.t s) q10))) }) 10 (Tropic.Step.cost q6 (Scale.v q3.h)) 9 rfl rfl
                                                  have q63 := Tropic.Mag.weak _ _ _ q20 _ _ q61 _ _ q62 (Tropic.Step.cost_lb q6 (Scale.v q3.h)) (Tropic.Step.cmp_z _ _ _ _ q60) q22
                                                  have q64 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ _ _ (@Tropic.spot_intro q6 _ 10 _ 9 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ _ q12)) _ q63
                                                  have q65 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q38)) _ q64
                                                  have q66 := Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ (@Tropic.spot_intro q6 _ 9 _ 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ q4))) q9 _ q65
                                                    (@Tropic.checked q6 _ _ 9 rfl rfl)
                                                  have q67 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q3.h) (Scale.v q3.G) q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q4))
                                                  have q68 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Slot.t s) fun h =>
                                                                                        Tropic.Step.cost q6 q10)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q10) fun h => q11) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 q11) fun h =>
                                                                                        Scale.v (Params.d q2)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (Scale.v (Params.d q2))) (Tropic.fork q6 8 (fun h => q3.bar)
                                                    fun h => Scale.v q3.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q3.h)) fun h => Scale.v q3.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6
                                                    (Scale.v q3.G)) fun h => Tropic.Op.sub q6 (Slot.t s) q10))) }) 11 (Scale.v q3.G) 9 rfl rfl
                                                  have q69 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Slot.t s) fun h =>
                                                                                        Tropic.Step.cost q6 q10)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q10) fun h => q11) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 q11) fun h =>
                                                                                        Scale.v (Params.d q2)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (Scale.v (Params.d q2))) (Tropic.fork q6 8 (fun h => q3.bar)
                                                    fun h => Scale.v q3.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q3.h)) fun h => Scale.v q3.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6
                                                    (Scale.v q3.G)) fun h => Tropic.Op.sub q6 (Slot.t s) q10))) }) 12 (Tropic.Step.cost q6 (Scale.v q3.G)) 9 rfl rfl
                                                  have q70 := Tropic.Mag.weak _ _ _ q20 _ _ q68 _ _ q69 (Tropic.Step.cost_lb q6 (Scale.v q3.G)) (Tropic.Step.cmp_z _ _ _ _ q67) q22
                                                  have q71 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ _ _ (@Tropic.spot_intro q6 _ 12 _ 9 rfl rfl) (@Tropic.Mag.leftMark q6 _ _ q10 q14)) _ q70
                                                  have q72 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q38)) _ q71
                                                  have q73 := Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ (@Tropic.spot_intro q6 _ 11 _ 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@And.right _ _ q4))) q9 _ q72
                                                    (@Tropic.checked q6 _ _ 9 rfl rfl)
                                                  have q75 := fun (q1 : ¬Scale.Mod q3.G (Slot.t s)) => have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ q39 q1 q9 _ q37 q40 :); have q58 := (Tropic.Mag.joinOut _ _ _ _
                                                    (Tropic.Mag.joinOut _ _ _ _ q41 q49) q57 :); have q59 := (Tropic.Mag.joinOut _ _ _ _ q58 (@Tropic.Mag.forceOut q6 _ _ _ q7 _ q38 _ _ (@Tropic.spot_intro q6 _ 8 _ 9 rfl rfl) q8 q9 _
                                                    (@Tropic.Mag.weak q6 _ _ _ _ _ (@Tropic.spot_intro q6 _ 8 _ 9 rfl rfl) q7 _ q38 (And.left q4) (Tropic.Step.cmp_z _ _ _ _ q8) (@Tropic.Mag.rightMark q6 _ _ _
                                                    (Tropic.Mag.leftMark _ _ _ _ q12))) (@Tropic.checked q6 _ _ 9 rfl rfl)) :); have q74 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q59 q66) q73 :);
                                                    (Tropic.Mag.finish _ _ q74 :)
                                                  exact Classical.byContradiction q75))] at w
  rw [show s.t*p.log*(t.mu/t.b)=d*s.t by unfold d; ring]
  exact le_trans w (sub_le_self _ (sub_nonneg.mpr
    (Obj.Sub.leak_mono_left (z.knot_mono b.le ..) _)))

end Span

end OAI.NumberTheory.RankCircuits.Square
