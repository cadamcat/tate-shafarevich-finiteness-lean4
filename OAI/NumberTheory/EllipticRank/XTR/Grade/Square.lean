-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Grade.See
public import OAI.NumberTheory.EllipticRank.XTR.Cube
public import OAI.NumberTheory.EllipticRank.XTR.Stage

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

namespace Flag

variable (X Y : V.Flag)

theorem excess_nonneg (r : G.R) : 0 ≤ X.excess Y r := add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem mid_norm :
    (X.mid Y).norm^2 = (X.norm^2 + Y.norm^2) / 2 - X.d Y^2 / 4 := by
  unfold mid; (suffices q0 : ∀ (x : NSA.Obj.El (fixed ℝ)), ∀ (y : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x) → (Scale.Mod G y) → @Eq (NSA.Obj.El (fixed ℝ)) (@HPow.hPow (NSA.Obj.El (fixed ℝ)) ℕ (NSA.Obj.El (fixed ℝ)) _ (@HMul.hMul (NSA.Obj.El
                 (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@max (NSA.Obj.El (fixed ℝ)) _ (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ 1 (@OfNat.ofNat (NSA.Obj.El (fixed ℝ)) (nat_lit 2)
                 (@instOfNatAtLeastTwo (NSA.Obj.El (fixed ℝ)) (nat_lit 2) _ mid._proof_2))) 0) (x + y)) 2) ((x ^ 2 + y ^ 2) / 2 - (x - y) ^ 2 / 4) from (by
                  set_option backward.isDefEq.respectTransparency false in
                  have q1 := Stage.Eval.add (@Stage.Eval.x G κ C V X Y (stageOf X Y)) (@Stage.Eval.y G κ C V X Y (stageOf X Y))
                  have q2 := Stage.Eval.norm (Stage.Eval.scale q1 _ (@mid._proof_1 G))
                  have q3 := Stage.Eval.d (@Stage.Eval.x G κ C V X Y (stageOf X Y)) (@Stage.Eval.y G κ C V X Y (stageOf X Y))
                  have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                  have q5 := Stage.Eval.norm (@Stage.Eval.x G κ C V X Y (stageOf X Y))
                  have q6 := Stage.Eval.norm (@Stage.Eval.y G κ C V X Y (stageOf X Y))
                  have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                  have q8 := @Stage.Val.div _ _ _ _ _ _ _ _ 2 _ (Stage.Val.add q5 q6)
                  have q9 := Stage.Val.sub q8 (@Stage.Val.div _ _ _ _ _ _ _ _ 4 _ q3)
                  have q10 := @id (∀ (x : NSA.Obj.El (fixed ℝ)), ∀ (y : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x) → (Scale.Mod G y) → @Eq (NSA.Obj.El (fixed ℝ)) ((max (1 / 2) 0 * (x + y)) ^ 2) (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El
                    (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (x ^ 2 + y ^ 2) (@Scale.R.val G 2)) (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ))
                    (NSA.Obj.El (fixed ℝ)) _ ((x - y) ^ 2) (@Scale.R.val G 4))) :) q0
                  exact Stage.finish _ (Stage.eq q2 q9) q10))
  intros
  norm_num; ring

theorem sq_huber (c : ℝˢ) (m : G.Mod c) (r : G.R) :
    X.norm^2 - Y.norm^2 ≤
      2*G.res' c m*(X.tr-Y.tr) + 2*r*X.d₁ Y + X.excess (V.const c m) r := by
  unfold excess; (suffices q0 : ∀ (x y : NSA.Obj.El
                    (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → x ^ 2 - y ^ 2 ≤ 2 * c * (x - y) + 2 * Scale.R.val r * |x - y| + (max (x + -Scale.R.val r - c) 0 ^ 2 + max (c + -Scale.R.val r - x) 0 ^ 2) from (by
                     set_option backward.isDefEq.respectTransparency false in
                     have q1 := Stage.Eval.norm (@Stage.Eval.x G κ C V X Y (stageOf X Y))
                     have q2 := Stage.Eval.norm (@Stage.Eval.y G κ C V X Y (stageOf X Y))
                     have q3 := Stage.Eval.tr (@Stage.Eval.x G κ C V X Y (stageOf X Y))
                     have q4 := Stage.Eval.tr (@Stage.Eval.y G κ C V X Y (stageOf X Y))
                     have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                     have q6 := Stage.Scalar.mul (@Stage.scalar_default G 2) (Stage.scalar_rep _ m)
                     have q7 := Stage.Eval.d₁ (@Stage.Eval.x G κ C V X Y (stageOf X Y)) (@Stage.Eval.y G κ C V X Y (stageOf X Y))
                     have q8 := Stage.Scalar.mul (@Stage.scalar_default G 2) (@Stage.scalar_default G r)
                     have q9 := Stage.Val.add (Stage.Val.mul_l (Stage.Val.sub q3 q4) q6) (Stage.Val.mul_l q7 q8)
                     have q10 := Stage.Val.add q9 (@Stage.Val.add G κ C V X Y _ _ _ _ _ (@Stage.Eval.tail G κ C V X Y _ X _ _ _ (@Stage.Eval.x G κ C V X Y (stageOf X Y)) (@Stage.Eval.const G κ C V X Y _ c m) _ _ (@Stage.Scalar.neg G r _
                       (@Stage.scalar_default G r))) (@Stage.Eval.tail G κ C V X Y _ _ X _ _ (@Stage.Eval.const G κ C V X Y _ c m) (@Stage.Eval.x G κ C V X Y (stageOf X Y)) _ _ (@Stage.Scalar.neg G r _ (@Stage.scalar_default G r))))
                     have q11 := @id (∀ (x : NSA.Obj.El (fixed ℝ)), ∀ (y : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x) → (Scale.Mod G y) → @LE.le (NSA.Obj.El (fixed ℝ)) _ (x ^ 2 - y ^ 2) (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ))
                       (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HMul.hMul (NSA.Obj.El
                       (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) c) (x - y)) (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HMul.hMul (NSA.Obj.El (fixed ℝ))
                       (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) (Scale.R.val r)) (|x - y|))) (max (x + -Scale.R.val r - c) 0 ^ 2 + max (c + -Scale.R.val r - x) 0 ^ 2)) :) q0
                     exact Stage.finish _ (Stage.le (Stage.Val.sub q1 q2) q10) q11))
  intro x y _ _

  let p := max (x + -r.val - c) 0
  let q := max (c + -r.val - x) 0
  rcases le_total y x with g|g
  · rw [abs_of_nonneg (sub_nonneg.mpr g)]
    linarith only [sq_nonneg (x - y - p),
      mul_le_mul_of_nonneg_right (show x + -r.val - c ≤ p from le_max_left ..)
        (sub_nonneg.mpr g), sq_nonneg q]
  · rw [abs_of_nonpos (sub_nonpos.mpr g)]
    linarith only [sq_nonneg (y - x - q),
      mul_le_mul_of_nonneg_right (show c + -r.val - x ≤ q from le_max_left ..)
        (sub_nonneg.mpr g), sq_nonneg p]

private theorem jens (a b c : ℝˢ) (e : c=(a+b)/2) :
    max c 0^2 ≤ (max a 0^2 + max b 0^2)/2 := by
  have h : max c 0 ≤ (max a 0 + max b 0)/2 := by (set_option backward.isDefEq.respectTransparency false in
                                                  have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                  let q3 := (max a 0 + max b 0) / 2
                                                  have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                  let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                  let q6 := Tropic.Op.sub q5 (max c 0) q3
                                                  let q7 := Tropic.Step.zero q5
                                                  let q8 : (Tropic.Basis q5) := { base := 45, env := Tropic.fork q5 8 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 (max c 0) c) fun h => c)
                                                                                    (Tropic.fork q5 2 (fun h => max c 0) fun h => Tropic.Op.sub q5 (max a 0) a)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => a) fun h => max a 0)
                                                                                    (Tropic.fork q5 6 (fun h => Tropic.Op.sub q5 (max b 0) b) (Tropic.fork q5 7 (fun h => b) fun h => max b 0)))) (Tropic.fork q5 13 (Tropic.fork q5 10
                                                    (Tropic.fork q5 9 (fun h => max a 0 + max b 0) fun h => q3) (Tropic.fork q5 11 (fun h => q6) (Tropic.fork q5 12 (fun h => a + b) fun h => (a + b) / 2))) (Tropic.fork q5 15
                                                    (Tropic.fork q5 14 (fun h => Tropic.Op.sub q5 c ((a + b) / 2)) fun h => Tropic.Op.sub q5 (max c 0) q7) (Tropic.fork q5 16 (fun h => q7) (Tropic.fork q5 17 (fun h => Tropic.Op.sub q5
                                                    (max a 0) q7) fun h => Tropic.Op.sub q5 (max b 0) q7)))) }
                                                  have q9 := Tropic.spot_intro q5 q8 0 (Tropic.Op.sub q5 (max c 0) c) 45 rfl rfl
                                                  have q10 := Tropic.Lin.radd _ _ _ _ q9 _ _ (Tropic.spot_intro q5 q8 1 c 45 rfl rfl) _ _ (Tropic.spot_intro q5 q8 2 (max c 0) 45 rfl rfl) (Tropic.Op.subRow q5 (max c 0) c)
                                                  have q11 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q5 q8 _ _ (@Tropic.spot_intro q5 q8 3 _ 45 rfl rfl) a _ (@Tropic.spot_intro q5 q8 4 a 45 rfl rfl) _ _
                                                    (@Tropic.spot_intro q5 q8 5 _ 45 rfl rfl) (@Tropic.Op.subRow q5 _ a))
                                                  have q12 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q10 2) _ q11
                                                  have q13 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q8 _ (@Tropic.Lin.radd q5 q8 _ _ (@Tropic.spot_intro q5 q8 6 _ 45 rfl rfl) b _ (@Tropic.spot_intro q5 q8 7 b 45 rfl rfl) _ _
                                                    (@Tropic.spot_intro q5 q8 8 _ 45 rfl rfl) (@Tropic.Op.subRow q5 _ b))) _ (@Tropic.Lin.rzNeg q5 q8 _ (@Tropic.Lin.radd q5 q8 _ _ (@Tropic.spot_intro q5 q8 5 _ 45 rfl rfl) _ _
                                                    (@Tropic.spot_intro q5 q8 8 _ 45 rfl rfl) _ _ (@Tropic.spot_intro q5 q8 9 _ 45 rfl rfl) rfl))
                                                  have q14 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q8 10 q3 45 rfl rfl) _ _ (@Tropic.spot_intro q5 q8 9 _ 45 rfl rfl) _ _ (@Tropic.Op.scaleMul q5 _ _ q3 2 1
                                                    (@Tropic.Op.flipMul q5 _ _ q3 (@Tropic.Op.divRow q5 _ _)) (@Tropic.Op.scaleInv q5 _ 0 1 (@Tropic.Op.castRow q5 2)))
                                                  have q15 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q5 q8 _ (@Tropic.Lin.radd q5 q8 q6 _ (@Tropic.spot_intro q5 q8 11 q6 45 rfl rfl) q3 _ (Tropic.spot_intro q5 q8 10 q3 45 rfl rfl) _ _
                                                    (Tropic.spot_intro q5 q8 2 (max c 0) 45 rfl rfl) (@Tropic.Op.subRow q5 _ q3))) 2
                                                  have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q8 4 a 45 rfl rfl) _ _ (Tropic.spot_intro q5 q8 7 b 45 rfl rfl) _ _ (Tropic.spot_intro q5 q8 12 (a + b) 45 rfl rfl) rfl
                                                  have q17 := Tropic.spot_intro q5 q8 13 ((a + b) / 2) 45 rfl rfl
                                                  have q18 := Tropic.Op.flipMul q5 (a + b) (Tropic.Op.inv q5 2) ((a + b) / 2) (Tropic.Op.divRow q5 (a + b) 2)
                                                  have q19 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q5 2)
                                                  have q20 := Tropic.Lin.rscale _ _ _ _ q17 _ _ (Tropic.spot_intro q5 q8 12 (a + b) 45 rfl rfl) _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q18 q19)
                                                  have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q20) _ (@Tropic.Lin.rzTimes q5 q8 _ (@Tropic.Lin.radd q5 q8 _ _ (@Tropic.spot_intro q5 q8 14 _ 45 rfl rfl) _ _ q17 c _
                                                    (Tropic.spot_intro q5 q8 1 c 45 rfl rfl) (@Tropic.Op.subRow q5 c _)) 2)
                                                  have q22 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q14 _ q15) _ (Tropic.Lin.rzPlus _ _ _ q16 _ q21)
                                                  have q23 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q12 _ q13) _ q22
                                                  have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q8 _ (@Tropic.Lin.radd q5 q8 _ _ (@Tropic.spot_intro q5 q8 17 _ 45 rfl rfl) q7 _ (@Tropic.spot_intro q5 q8 16 q7 45 rfl rfl) _ _
                                                    (@Tropic.spot_intro q5 q8 5 _ 45 rfl rfl) (@Tropic.Op.subRow q5 _ q7))) _ (@Tropic.Lin.rzNeg q5 q8 _ (@Tropic.Lin.radd q5 q8 _ _ (@Tropic.spot_intro q5 q8 18 _ 45 rfl rfl) q7 _
                                                    (@Tropic.spot_intro q5 q8 16 q7 45 rfl rfl) _ _ (@Tropic.spot_intro q5 q8 8 _ 45 rfl rfl) (@Tropic.Op.subRow q5 _ q7)))
                                                  have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q5 q8 _ (@Tropic.Lin.radd q5 q8 _ _ (@Tropic.spot_intro q5 q8 15 _ 45 rfl rfl) q7 _ (@Tropic.spot_intro q5 q8 16 q7 45 rfl rfl) _ _
                                                    (Tropic.spot_intro q5 q8 2 (max c 0) 45 rfl rfl) (@Tropic.Op.subRow q5 _ q7)) 2) _ q26
                                                  have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q8 _ (@Tropic.Lin.radd q5 q8 _ _ (@Tropic.spot_intro q5 q8 5 _ 45 rfl rfl) _ _ (@Tropic.spot_intro q5 q8 8 _ 45 rfl rfl) _ _
                                                    (@Tropic.spot_intro q5 q8 9 _ 45 rfl rfl) rfl)) _ (Tropic.Lin.rzPlus _ _ _ q14 _ q15)
                                                  have q29 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q27 _ q28)
                                                  have q32 := Tropic.Lin.ofGood _ _ true q6 false _ _ (@Tropic.spot_intro q5 q8 17 _ 45 rfl rfl) (Tropic.Op.maxY q5 a q7)
                                                  have q33 := Tropic.Lin.ofGood _ _ true q6 false _ _ (@Tropic.spot_intro q5 q8 18 _ 45 rfl rfl) (Tropic.Op.maxY q5 b q7)
                                                  have q34 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 17)) q32 (Tropic.Pack.spot (Nat.pow 45 18)) q33
                                                  have q48 := Tropic.spot_intro q5 q8 14 (Tropic.Op.sub q5 c ((a + b) / 2)) 45 rfl rfl
                                                  have q49 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 c _) e)
                                                  have q50 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q48 q49) 2
                                                  have q51 := Tropic.Lin.ofGood _ _ true q6 false _ _ (@Tropic.spot_intro q5 q8 6 _ 45 rfl rfl) (Tropic.Op.maxX q5 b q7)
                                                  have q52 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 6)) q51 _ q50
                                                  have q53 := Tropic.Lin.ofGood _ _ true q6 false _ _ (@Tropic.spot_intro q5 q8 3 _ 45 rfl rfl) (Tropic.Op.maxX q5 a q7)
                                                  have q54 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 3)) q53 _ q52
                                                  have q56 := fun (q1 : ¬max c 0 ≤ q3) => have q37 := (fun (q36 : Tropic.Good q5 true true q6) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 _ q3) q36) :); have q39 := (fun (q25 : ¬Tropic.Cmp q5
                                                    (Tropic.Step.two q5) q6 (Tropic.Op.sub q5 (max c 0) q7)) => have q30 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q5 q8 15 _ 45 rfl rfl) q25 :);
                                                    have q31 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15))) q30 2 :); have q35 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q29 _ q31) _ q34 :);
                                                    (Tropic.Lin.finish q5 q8 true q6 true (Tropic.Pack.spot (Nat.pow 45 11)) (Tropic.spot_intro q5 q8 11 q6 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 15)) (Tropic.Pack.spot (Nat.pow 45 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 2)))) 2)
                                                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 17)) (Tropic.Pack.spot (Nat.pow 45 16))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 45 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.Pack.spot (Nat.pow 45 16))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 45 8))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 5)) (Tropic.Pack.spot (Nat.pow 45 8))) (Tropic.Pack.swap
                                                    (Tropic.Pack.spot (Nat.pow 45 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 10)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                    (Nat.pow 45 9)) 1))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 11)) (Tropic.Pack.spot (Nat.pow 45 10))) (Tropic.Pack.swap
                                                    (Tropic.Pack.spot (Nat.pow 45 2))))) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 17))
                                                    (Tropic.Pack.spot (Nat.pow 45 18)))) q35 1 (@Tropic.checked q5 q8 _ 45 rfl rfl) q37 :) :); have q42 := (fun (q40 : Tropic.Good q5 false false q6) => have q41 := (@Iff.mpr _
                                                    (Tropic.Good q5 true true q6) (Tropic.Op.leSub q5 (max c 0) q3) (Tropic.Step.of_zero _ _ true q40) :); (q1 q41 :) :); have q44 := (fun (q24 : ¬Tropic.Good q5 false false (Tropic.Op.sub q5
                                                    (max c 0) c)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q39) q42 (Tropic.Op.maxComp q5 c q7 q24) :); have q45 := (Tropic.Step.of_zero _ _ true
                                                    (Classical.byContradiction q44) :); have q46 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 0))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q9 q45) 2 :);
                                                    have q47 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q23) _ q46 :);
                                                    (Tropic.Lin.finish q5 q8 true q6 true (Tropic.Pack.spot (Nat.pow 45 11)) (@Tropic.spot_intro _ _ 11 _ 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 0)) (Tropic.Pack.spot (Nat.pow 45 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 45 2)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 3)) (Tropic.Pack.spot (Nat.pow 45 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 45 5)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 6)) (Tropic.Pack.spot (Nat.pow 45 7))) (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 45 8))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 5)) (Tropic.Pack.spot (Nat.pow 45 8))) (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 45 9))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 10)) 2) (Tropic.Pack.swap
                                                       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 9)) 1))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 11)) (Tropic.Pack.spot
                                                       (Nat.pow 45 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 2))))) 2)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 4)) (Tropic.Pack.spot
                                                       (Nat.pow 45 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 13)) 2)
                                                       (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 12)) 1)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.Pack.spot
                                                       (Nat.pow 45 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 1)))) 2))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 0))) 2)) (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 45 3)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 6)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 14))) 2))))
                                                       (Tropic.Lin.plus _ _ _ _ _ q47 _ q54) 1 (@Tropic.checked q5 q8 _ 45 rfl rfl) q37 :)
                                                  exact Classical.byContradiction q56)
  linarith only [sq_nonneg (max a 0 - max b 0),pow_le_pow_left₀ (le_max_right ..) h 2]

theorem excess_mid (c : ℝˢ) (m : G.Mod c) (r : G.R) :
    (X.mid Y).excess (V.const c m) r ≤
      (X.excess (V.const c m) r + Y.excess (V.const c m) r) / 2 := by
  unfold mid excess; (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → max (max (1 / 2) 0 * (x + y) + -Scale.R.val r - c) 0 ^ 2 + max (c + -Scale.R.val r - max (1 / 2) 0 * (x + y)) 0 ^ 2 ≤ (max
                        (x + -Scale.R.val r - c) 0 ^ 2 + max (c + -Scale.R.val r - x) 0 ^ 2 + (max (y + -Scale.R.val r - c) 0 ^ 2 + max (c + -Scale.R.val r - y) 0 ^ 2)) / 2 from (by
                         set_option backward.isDefEq.respectTransparency false in
                         have q1 := Stage.Eval.add (@Stage.Eval.x G κ C V X Y (stageOf X Y)) (@Stage.Eval.y G κ C V X Y (stageOf X Y))
                         have q2 := Stage.Eval.tail (Stage.Eval.scale q1 _ (@mid._proof_1 G)) (@Stage.Eval.const _ κ C V X Y (stageOf X Y) _ m) (Stage.Scalar.neg (@Stage.scalar_default G r))
                         have q3 := Stage.Val.add q2 (@Stage.Eval.tail G κ C V X Y _ _ _ _ _ (@Stage.Eval.const _ κ C V X Y (stageOf X Y) _ m) (Stage.Eval.scale q1 _ (@mid._proof_1 G)) _ _ (Stage.Scalar.neg (@Stage.scalar_default G r)))
                         have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                         have q5 := @Stage.Val.div _ _ _ _ _ _ _ _ 2 _ (@Stage.Val.add G κ C V X Y _ _ _ _ _ (@Stage.Val.add G κ C V X Y _ _ _ _ _ (@Stage.Eval.tail G κ C V X Y _ X _ _ _ (@Stage.Eval.x G κ C V X Y (stageOf X Y))
                           (@Stage.Eval.const _ κ C V X Y (stageOf X Y) _ m) _ _ (Stage.Scalar.neg (@Stage.scalar_default G r))) (@Stage.Eval.tail G κ C V X Y _ _ X _ _ (@Stage.Eval.const _ κ C V X Y (stageOf X Y) _ m)
                           (@Stage.Eval.x G κ C V X Y (stageOf X Y)) _ _ (Stage.Scalar.neg (@Stage.scalar_default G r)))) (@Stage.Val.add G κ C V X Y _ _ _ _ _ (@Stage.Eval.tail G κ C V X Y _ Y _ _ _ (@Stage.Eval.y G κ C V X Y
                           (stageOf X Y)) (@Stage.Eval.const _ κ C V X Y (stageOf X Y) _ m) _ _ (Stage.Scalar.neg (@Stage.scalar_default G r))) (@Stage.Eval.tail G κ C V X Y _ _ Y _ _ (@Stage.Eval.const _ κ C V X Y (stageOf X Y) _ m)
                           (@Stage.Eval.y G κ C V X Y (stageOf X Y)) _ _ (Stage.Scalar.neg (@Stage.scalar_default G r)))))
                         have q6 := @id (∀ (x : NSA.Obj.El (fixed ℝ)), ∀ (y : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x) → (Scale.Mod G y) → @LE.le (NSA.Obj.El (fixed ℝ)) _ (max (max (1 / 2) 0 * (x + y) + -Scale.R.val r - c) 0 ^ 2 + max
                           (c + -Scale.R.val r - max (1 / 2) 0 * (x + y)) 0 ^ 2) (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (max (x + -Scale.R.val r - c) 0 ^ 2 + max
                           (c + -Scale.R.val r - x) 0 ^ 2 + (max (y + -Scale.R.val r - c) 0 ^ 2 + max (c + -Scale.R.val r - y) 0 ^ 2)) (@Scale.R.val G 2)) :) q0
                         exact Stage.finish _ (Stage.le q3 q5) q6))
  intro x y _ _
  rw [add_add_add_comm, add_div]
  apply add_le_add <;> apply jens <;> norm_num <;> ring

end Flag

namespace Sector
variable (s : V.Sector) (X Y : V.Flag)

def gain := ((s.see X).mid (s.see Y)).norm^2 - (s.see (X.mid Y)).norm^2
theorem legal_gain : Legal (@gain G κ C) := by unfold gain; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Scale.legal_sub J_3) (Plot.app
                                                 (Scale.legal_pow 2 J_3) (Plot.app (Plot.app (Flag.legal_norm J_3) (Plot.app (Plot.app (legal_obj J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app
                                                 (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
                                                 (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.app (Plot.app (Flag.legal_mid J_3) (Plot.app (Plot.app (legal_obj J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app
                                                 (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app
                                                 (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.app (Plot.app (legal_see J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app
                                                 (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app
                                                 (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app
                                                 (Plot.app (Plot.app (legal_see J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
                                                 (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) ‹Plot x_3›))))) (Plot.app
  (Scale.legal_pow 2 J_3) (Plot.app (Plot.app (Flag.legal_norm J_3) (Plot.app (Plot.app (legal_obj J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
  (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.app (Plot.app (legal_see J_3) (Plot.app
  (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3)
  (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.app (Plot.app (Flag.legal_mid J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
  (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) ‹Plot x_3›))))

def charge (c : ℝˢ) (m : G.Mod c) (r : G.R) := (s.see X).excess (s.obj.const c m) r
theorem legal_charge : Legal (@charge G κ C) := by unfold charge; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => plot_fun
                                                     fun J_5 r_4 x_5 a => Plot.app (Plot.app (Plot.app (Plot.app (Flag.legal_excess J_5) (Plot.app (Plot.app (legal_obj J_5) (Plot.app (Plot.asLegal ‹Plot x› J_5) (Plot.app
                                                     (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5)
                                                     (plot_id J_5)))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app
                                                     (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (Plot.app (Plot.app (Plot.app (legal_see J_5) (Plot.app (Plot.asLegal ‹Plot x› J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app
                                                     (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (Plot.app
                                                     (Plot.asLegal ‹Plot x_1› J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5)
                                                     (plot_id J_5))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5)
                                                     (plot_id J_5))))))) (Plot.app (Plot.app (Plot.app (legal_const J_5) (Plot.app (Plot.app (legal_obj J_5) (Plot.app (Plot.asLegal ‹Plot x› J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app
                                                     (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (Plot.app
                                                     (Plot.asLegal ‹Plot x_1› J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5)
                                                     (plot_id J_5)))))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))) (plot_proof fun i => x_4
                                                     (ieval r_4 i)))) ‹Plot x_5›

theorem gain_bound (c : ℝˢ) (m : G.Mod c) {r : G.R} (h : 0 ≤ r) :
    s.gain X Y ≤
      2 * G.res' c m * (X.fat Y s.lo - X.fat Y s.hi) +
      2 * r * (X.fat Y s.hi + X.fat Y s.lo) +
      (s.charge X c m r + s.charge Y c m r) / 2 := by
  refine (Flag.sq_huber _ _ c m r).trans ?_
  rw [← neg_sub _ ((s.see X).mid _).tr, tr_mid_see, neg_sub]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (d₁_see_mid ..) (by positivity))) (Flag.excess_mid ..)

end Sector
end OAI.NumberTheory.RankCircuits.HX.Obj
