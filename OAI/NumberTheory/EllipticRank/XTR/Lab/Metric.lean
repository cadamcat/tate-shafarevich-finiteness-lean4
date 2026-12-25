-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import Mathlib.Algebra.QuadraticDiscriminant
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Ray

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Lab
open NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {E : Lab C}

theorem cs_of_quad {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {a b c : K} (h : ∀ t, 2*t*a ≤ (t*t)*b + c) :
    a^2 ≤ b*c := by
  have q : discrim b (-(2*a)) c ≤ 0 := discrim_le_zero (fun t => by linarith only [h t])
  unfold discrim at q; linarith

namespace Ray

variable (X Y Z W : E.Ray)

theorem pair_comm : X.pair Y = Y.pair X := by (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Flag.pair (X.val w) (Y.val w) = Flag.pair (Y.val w) (X.val w) from (by
                                                  set_option backward.isDefEq.respectTransparency false in
                                                  exact Stat.same (@stat_pair G κ C E X Y) (@stat_pair G κ C E Y X) (id q0))); intro; exact Flag.pair_comm ..

@[simp] theorem pair_zero : X.pair 0 = 0 := by (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Flag.pair (X.val w) 0 = 0 from (by
                                                   set_option backward.isDefEq.respectTransparency false in
                                                   exact Stat.same (@stat_pair G κ C E X 0) (@stat_zero G κ C E) (id q0))); intro; exact Flag.pair_zero ..
@[simp] theorem zero_pair : (0:E.Ray).pair X = 0 := by rw [pair_comm,pair_zero]

theorem pair_super : X.pair Z + Y.pair Z ≤ (X + Y).pair Z := by
  (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Flag.pair (X.val w) (Z.val w) + Flag.pair (Y.val w) (Z.val w) ≤ Flag.pair (X.val w + Y.val w) (Z.val w) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := Stat.add (@stat_pair G κ C E X Z) (@stat_pair G κ C E Y Z)
      exact Stat.le q1 (@stat_pair G κ C E (X + Y) Z) (id q0))); intro; exact Flag.pair_superadd ..

theorem sum_pair : (X + Y).pair Y = X.pair Y + Y.energy := by
  (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Flag.pair (X.val w + Y.val w) (Y.val w) = Flag.pair (X.val w) (Y.val w) + Flag.pair (Y.val w) (Y.val w) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := Stat.add (@stat_pair G κ C E X Y) (@stat_energy G κ C E Y)
      exact Stat.same (@stat_pair G κ C E (X + Y) Y) q1 (id q0))); intro w; (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → (x + y) * y = x * y + y * y from (by
                                                                                set_option backward.isDefEq.respectTransparency false in
                                                                                have q1 := @Stage.Eval.x G κ C (E.V w) (X.val w) (Y.val w) (stageOf (X.val w) (Y.val w))
                                                                                have q2 := @Stage.Eval.y G κ C (E.V w) (X.val w) (Y.val w) (stageOf (X.val w) (Y.val w))
                                                                                have q3 := Stage.Val.add (Stage.Eval.pair q1 q2) (Stage.Eval.pair q2 q2)
                                                                                have q4 := Stage.eq (Stage.Eval.pair (Stage.Eval.add q1 q2) q2) q3
                                                                                exact Stage.finish _ q4 q0)); intros; ring

theorem d2_formula : X.d2 Y = X.energy + Y.energy - 2 * X.pair Y := by
  (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Flag.d (X.val w) (Y.val w) ^ 2 = Flag.pair (X.val w) (X.val w) + Flag.pair (Y.val w) (Y.val w) - 2 * Flag.pair (X.val w) (Y.val w) from (by
      set_option backward.isDefEq.respectTransparency false in
      exact Stat.same (@stat_d2 G κ C E X Y) (@Stat.sub G κ C E _ _ _ _ (@Stat.add G κ C E _ _ _ _ (@stat_energy G κ C E X) (@stat_energy G κ C E Y)) (@Stat.mul G κ C E _ _ (@stat_pair G κ C E X Y) _))
        (id q0))); intro; exact Flag.d_sq_pair ..

theorem energy_add : (X + Y).energy = X.energy + Y.energy + 2 * X.pair Y := by
  (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Flag.pair (X.val w + Y.val w) (X.val w + Y.val w) = Flag.pair (X.val w) (X.val w) + Flag.pair (Y.val w) (Y.val w) + 2 * Flag.pair (X.val w) (Y.val w) from (by
      set_option backward.isDefEq.respectTransparency false in
      exact Stat.same (@stat_energy G κ C E (X + Y)) (@Stat.add G κ C E _ _ _ _ (@Stat.add G κ C E _ _ _ _ (@stat_energy G κ C E X) (@stat_energy G κ C E Y)) (@Stat.mul G κ C E _ _ (@stat_pair G κ C E X Y) _)) (id q0))); intro w; 
                    (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → (x + y) * (x + y) = x * x + y * y + 2 * (x * y) from (by
                        set_option backward.isDefEq.respectTransparency false in
                        have q1 := @Stage.Eval.x G κ C (E.V w) (X.val w) (Y.val w) (stageOf (X.val w) (Y.val w))
                        have q2 := @Stage.Eval.y G κ C (E.V w) (X.val w) (Y.val w) (stageOf (X.val w) (Y.val w))
                        have q3 := Stage.Eval.pair (Stage.Eval.add q1 q2) (Stage.Eval.add q1 q2)
                        have q4 := Stage.Val.add (Stage.Eval.pair q1 q1) (Stage.Eval.pair q2 q2)
                        have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                        have q6 := Stage.Val.mul_l (Stage.Eval.pair q1 q2) (@Stage.scalar_default G 2)
                        have q7 := @id (∀ (x : NSA.Obj.El (fixed ℝ)), ∀ (y : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x) → (Scale.Mod G y) → @Eq (NSA.Obj.El (fixed ℝ)) ((x + y) * (x + y)) (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ))
                          (NSA.Obj.El (fixed ℝ)) _ (x * x + y * y) (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) (x * y)))) q0
                        exact Stage.finish _ (Stage.eq q3 (Stage.Val.add q4 q6)) q7)); intros; ring

theorem d2_comm : X.d2 Y = Y.d2 X := by rw [d2_formula,d2_formula,pair_comm]; ring
@[simp] theorem energy_zero : (0:E.Ray).energy = 0 := pair_zero _
@[simp] theorem d2_zero : X.d2 0 = X.energy := by simp [d2_formula]
@[simp] theorem zero_d2 : (0:E.Ray).d2 X = X.energy := by rw [d2_comm,d2_zero]
@[simp] theorem d2_self : X.d2 X = 0 := by rw [d2_formula,energy]; ring

theorem d2_nonneg : 0 ≤ X.d2 Y := by (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), 0 ≤ Flag.d (X.val w) (Y.val w) ^ 2 from (by
                                         set_option backward.isDefEq.respectTransparency false in
                                         exact Stat.le (@stat_zero G κ C E) (@stat_d2 G κ C E X Y) (id q0))); intro; exact sq_nonneg _
theorem energy_nonneg : 0 ≤ X.energy := X.d2_zero ▸ (X.d2_nonneg 0)

theorem quad_cs :
    (X.pair Z + Y.pair W - X.pair W - Y.pair Z)^2 ≤ X.d2 Y * Z.d2 W := by
  apply cs_of_quad
  intro t
  (suffices qqq0 : ∀ (w : NSA.Obj.El E.Ω), 2 * t * (Flag.pair (X.val w) (Z.val w) + Flag.pair (Y.val w) (W.val w) - Flag.pair (X.val w) (W.val w) - Flag.pair (Y.val w) (Z.val w)) ≤ t * t * Flag.d (X.val w) (Y.val w) ^ 2 + Flag.d (Z.val w)
     (W.val w) ^ 2 from (by
      set_option backward.isDefEq.respectTransparency false in
      have qq1 := Stat.sub (@Stat.sub G κ C E _ _ _ _ (@Stat.add G κ C E _ _ _ _ (@stat_pair G κ C E X Z) (@stat_pair G κ C E Y W)) (@stat_pair G κ C E X W)) (@stat_pair G κ C E Y Z)
      have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      exact Stat.le (Stat.mul qq1 (2 * t)) (@Stat.add G κ C E _ _ _ _ (@Stat.mul G κ C E _ _ (@stat_d2 G κ C E X Y) _) (@stat_d2 G κ C E Z W)) (id qqq0)))
  intro w
  have h := (X w).pair_diff_cs (Y w) (Z w) (W w)
  have k := (Y w).pair_diff_cs (X w) (Z w) (W w)
  rw [Flag.d_comm (Y w)] at k
  rcases le_total 0 t with hp|hp
  · nlinarith only [mul_le_mul_of_nonneg_left h hp,
      sq_nonneg (t*(X w).d (Y w) - (Z w).d (W w))]
  · nlinarith only [mul_le_mul_of_nonneg_left k (neg_nonneg.mpr hp),
      sq_nonneg (t*(X w).d (Y w) + (Z w).d (W w))]

theorem pair_diff : (X.pair Z - Y.pair Z)^2 ≤ X.d2 Y * Z.energy := by
  simpa using X.quad_cs Y Z 0

theorem pair_diff' : (X.pair Y - X.pair Z)^2 ≤ X.energy * Y.d2 Z := by
  rw [X.pair_comm,X.pair_comm,mul_comm]; exact Y.pair_diff Z X

theorem cs : X.pair Y ^ 2 ≤ X.energy * Y.energy := by simpa using X.pair_diff 0 Y

theorem plus_comm : X + Y = Y + X := by (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), X.val w + Y.val w = Y.val w + X.val w from (by
                                            set_option backward.isDefEq.respectTransparency false in
                                            exact @pilot_eq G κ C E (X + Y) (Y + X) (id q0))); intro; exact Flag.plus_comm ..
@[simp] theorem plus_zero : X + 0 = X := by (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), X.val w + 0 = X.val w from (by
                                                set_option backward.isDefEq.respectTransparency false in
                                                exact @pilot_eq G κ C E (X + 0) X (id q0))); intro w; (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → x + 0 = x from (by
                                                                                                          set_option backward.isDefEq.respectTransparency false in
                                                                                                          let q1 := X.val w
                                                                                                          have q2 := @Stage.Eval.x G κ C (E.V w) q1 q1 (stageOf q1 q1)
                                                                                                          have q3 := @Stage.Eval.zero G κ C (E.V w) q1 q1 (stageOf q1 q1)
                                                                                                          have q4 := Stage.Two.goal (Stage.Eval.eq_iff (Stage.Eval.add q2 q3) q2)
                                                                                                          exact Stage.finish _ q4 q0)); simp
@[simp] theorem zero_plus : 0 + X = X := by rw [plus_comm,plus_zero]

theorem triangle : X.d2 Z ≤ 2*(X.d2 Y + Y.d2 Z) := by
  (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Flag.d (X.val w) (Z.val w) ^ 2 ≤ 2 * (Flag.d (X.val w) (Y.val w) ^ 2 + Flag.d (Y.val w) (Z.val w) ^ 2) from (by
      set_option backward.isDefEq.respectTransparency false in
      exact Stat.le (@stat_d2 G κ C E X Z) (@Stat.mul G κ C E _ _ (@Stat.add G κ C E _ _ _ _ (@stat_d2 G κ C E X Y) (@stat_d2 G κ C E Y Z)) _) (id q0))); intro w
  refine le_trans (pow_le_pow_left₀ ((X w).d_nonneg (Z w)) ((X w).d_triangle (Y w) (Z w)) _) ?_
  linarith only [sq_nonneg ((X w).d (Y w) - (Y w).d (Z w))]

theorem d2_bound : X.d2 Y ≤ 2*(X.energy + Y.energy) := by simpa using X.triangle 0 Y

theorem add_d2 : (X + Z).d2 (Y + W) ≤ 2*(X.d2 Y + Z.d2 W) := by
  (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Flag.d (X.val w + Z.val w) (Y.val w + W.val w) ^ 2 ≤ 2 * (Flag.d (X.val w) (Y.val w) ^ 2 + Flag.d (Z.val w) (W.val w) ^ 2) from (by
      set_option backward.isDefEq.respectTransparency false in
      exact Stat.le (@stat_d2 G κ C E (X + Z) (Y + W)) (@Stat.mul G κ C E _ _ (@Stat.add G κ C E _ _ _ _ (@stat_d2 G κ C E X Y) (@stat_d2 G κ C E Z W)) _) (id q0))); intro w
  refine le_trans (pow_le_pow_left₀ (Flag.d_nonneg ..) ((X w).d_add (Y w) (Z w) (W w)) _) ?_
  linarith only [sq_nonneg ((X w).d (Y w) - (Z w).d (W w))]

theorem ep_add : (X + Y).energy ≤ 2*(X.energy + Y.energy) := by
  simpa using X.add_d2 0 Y 0

theorem tr_sq : X.tr^2 ≤ X.energy := by
  rw [← mul_one X.energy]
  apply cs_of_quad
  intro t; (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), 2 * t * Flag.tr (X.val w) ≤ t * t * Flag.pair (X.val w) (X.val w) + dim (E.V w) from (by
               set_option backward.isDefEq.respectTransparency false in
               have q1 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
               exact Stat.le (Stat.mul (@stat_tr G κ C E X) (2 * t)) (@Stat.add G κ C E _ _ _ _ (@Stat.mul G κ C E _ _ (@stat_energy G κ C E X) _) (@stat_one G κ C E)) (id q0))); intro w; 
                             (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → 2 * Scale.R.val t * x ≤ Scale.R.val t * Scale.R.val t * (x * x) + 1 from (by
                                 set_option backward.isDefEq.respectTransparency false in
                                 have q1 := @Stage.Eval.x G κ C (E.V w) (X.val w) (X.val w) (stageOf (X.val w) (X.val w))
                                 have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                 have q3 := Stage.Scalar.mul (@Stage.scalar_default G 2) (@Stage.scalar_default G t)
                                 have q4 := Stage.le (Stage.Val.mul_l (Stage.Eval.tr q1) q3) (@Stage.Val.add G κ C _ _ _ _ _ _ _ _ (@Stage.Val.mul_l G κ C _ _ _ _ _ _ _ _ (@Stage.Eval.pair G κ C _ _ _ _ _ _ _ _ q1 q1)
                                   (@Stage.Scalar.mul G t t _ _ (@Stage.scalar_default G t) (@Stage.scalar_default G t))) (@Stage.dim G κ C _ _ _ _))
                                 have q5 := @id (∀ (x : NSA.Obj.El (fixed ℝ)), ∀ (y : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x) → (Scale.Mod G y) → @LE.le (NSA.Obj.El (fixed ℝ)) _ (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ))
                                   (NSA.Obj.El (fixed ℝ)) _ (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) (Scale.R.val t)) x) (Scale.R.val t * Scale.R.val t * (x * x) + 1)) q0
                                 exact Stage.finish _ q4 q5))
  intro x y _ _
  linarith only [sq_nonneg (t.val*x-1)]

theorem tr_diff : (X.tr - Y.tr)^2 ≤ X.d2 Y := by
  rw [← mul_one (X.d2 Y)]
  apply cs_of_quad
  intro t; (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), 2 * t * (Flag.tr (X.val w) - Flag.tr (Y.val w)) ≤ t * t * Flag.d (X.val w) (Y.val w) ^ 2 + dim (E.V w) from (by
               set_option backward.isDefEq.respectTransparency false in
               exact Stat.le (@Stat.mul G κ C E _ _ (@Stat.sub G κ C E _ _ _ _ (@stat_tr G κ C E X) (@stat_tr G κ C E Y)) _) (@Stat.add G κ C E _ _ _ _ (@Stat.mul G κ C E _ _ (@stat_d2 G κ C E X Y) _) (@stat_one G κ C E))
                 (id q0))); intro w; 
                             (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → 2 * Scale.R.val t * (x - y) ≤ Scale.R.val t * Scale.R.val t * (x - y) ^ 2 + 1 from (by
                                 set_option backward.isDefEq.respectTransparency false in
                                 have q1 := @Stage.Eval.x G κ C (E.V w) (X.val w) (Y.val w) (stageOf (X.val w) (Y.val w))
                                 have q2 := @Stage.Eval.y G κ C (E.V w) (X.val w) (Y.val w) (stageOf (X.val w) (Y.val w))
                                 have q3 := Stage.Val.sub (Stage.Eval.tr q1) (Stage.Eval.tr q2)
                                 have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                 have q5 := Stage.Scalar.mul (@Stage.scalar_default G 2) (@Stage.scalar_default G t)
                                 have q6 := Stage.le (Stage.Val.mul_l q3 q5) (@Stage.Val.add G κ C _ _ _ _ _ _ _ _ (@Stage.Val.mul_l G κ C _ _ _ _ _ _ _ _ (@Stage.Eval.d G κ C _ _ _ _ _ _ _ _ q1 q2) (@Stage.Scalar.mul G t t _ _
                                   (@Stage.scalar_default G t) (@Stage.scalar_default G t))) (@Stage.dim G κ C _ _ _ _))
                                 have q7 := @id (∀ (x : NSA.Obj.El (fixed ℝ)), ∀ (y : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x) → (Scale.Mod G y) → @LE.le (NSA.Obj.El (fixed ℝ)) _ (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ))
                                   (NSA.Obj.El (fixed ℝ)) _ (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) (Scale.R.val t)) (x - y))
                                   (Scale.R.val t * Scale.R.val t * (x - y) ^ 2 + 1)) q0
                                 exact Stage.finish _ q6 q7))
  intro x y _ _
  linarith only [sq_nonneg (t.val*(x-y)-1)]

@[simp] theorem tr_add : (X + Y).tr = X.tr + Y.tr := by (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Flag.tr (X.val w + Y.val w) = Flag.tr (X.val w) + Flag.tr (Y.val w) from (by
                                                            set_option backward.isDefEq.respectTransparency false in
                                                            have q1 := Stat.add (@stat_tr G κ C E X) (@stat_tr G κ C E Y)
                                                            exact Stat.same (@stat_tr G κ C E (X + Y)) q1 (id q0))); intro; exact Flag.tr_add ..

@[simp] theorem tr_zero : (0:E.Ray).tr = 0 := by
  have := tr_add (0:E.Ray) 0; simpa using this

theorem sharp :
    (X + Y).d2 Z ≤
      X.energy + Y.energy + Z.energy + 2 * X.pair Y - 2 * X.pair Z - 2 * Y.pair Z := by
  rw [d2_formula,energy_add]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := energy X + energy Y
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q4 := 2 * pair X Y
   let q5 := q2 + q4
   let q6 := q5 + energy Z
   let q7 := pair (X + Y) Z
   let q8 := 2 * q7
   let q9 := q6 - q8
   let q10 := q2 + energy Z + q4
   let q11 := 2 * pair X Z
   let q12 := q10 - q11
   let q13 := 2 * pair Y Z
   let q14 := q12 - q13
   have q15 := @Scale.instIsStrictOrderedRingR G
   let q16 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q15 }
   let q17 := Tropic.Op.sub q16 q9 q14
   let q18 := Tropic.Op.sub q16 (pair X Z + pair Y Z) q7
   let q19 : (Tropic.Basis q16) := { base := 49, env := Tropic.fork q16 8 (Tropic.fork q16 3 (Tropic.fork q16 1 (Tropic.fork q16 0 (fun h => q2) fun h => q4) (Tropic.fork q16 2 (fun h => q5) fun h => energy Z)) (Tropic.fork q16 5
                                       (Tropic.fork q16 4 (fun h => q6) fun h => q8) (Tropic.fork q16 6 (fun h => q7) (Tropic.fork q16 7 (fun h => q9) fun h => q2 + energy Z)))) (Tropic.fork q16 13 (Tropic.fork q16 10 (Tropic.fork q16 9
     (fun h => q10) fun h => q11) (Tropic.fork q16 11 (fun h => pair X Z) (Tropic.fork q16 12 (fun h => q12) fun h => q13))) (Tropic.fork q16 15 (Tropic.fork q16 14 (fun h => pair Y Z) fun h => q14) (Tropic.fork q16 16 (fun h => q17)
     (Tropic.fork q16 17 (fun h => pair X Z + pair Y Z) fun h => q18)))) }
   have q20 := Tropic.spot_intro q16 q19 3 (energy Z) 49 rfl rfl
   have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q16 q19 2 q5 49 rfl rfl) _ _ q20 _ _ (Tropic.spot_intro q16 q19 4 q6 49 rfl rfl) (@Eq.refl (Scale.R G) q6)
   have q22 := Tropic.Op.scaleMul q16 2 q7 q8 1 2 rfl (Tropic.Op.castRow q16 2)
   have q23 := Tropic.Lin.rscale q16 q19 q8 (Tropic.Pack.spot (Nat.pow 49 5)) (Tropic.spot_intro q16 q19 5 q8 49 rfl rfl) q7 (Tropic.Pack.spot (Nat.pow 49 6)) (Tropic.spot_intro q16 q19 6 q7 49 rfl rfl) 1 2 q22
   have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q16 q19 0 q2 49 rfl rfl) _ _ (Tropic.spot_intro q16 q19 1 q4 49 rfl rfl) _ _ (Tropic.spot_intro q16 q19 2 q5 49 rfl rfl) rfl
   have q25 := Tropic.Lin.rzPlus _ _ _ q24 _ (Tropic.Lin.rzPlus _ _ _ q21 _ q23)
   have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q16 q19 _ (@Tropic.Lin.radd q16 q19 q2 _ (Tropic.spot_intro q16 q19 0 q2 49 rfl rfl) _ _ q20 _ _ (@Tropic.spot_intro q16 q19 8 _ 49 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q16 q19 _
     (@Tropic.Lin.radd q16 q19 _ _ (@Tropic.spot_intro q16 q19 8 _ 49 rfl rfl) q4 _ (Tropic.spot_intro q16 q19 1 q4 49 rfl rfl) q10 _ (@Tropic.spot_intro q16 q19 9 q10 49 rfl rfl) rfl))
   have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q16 q19 _ (@Tropic.Lin.radd q16 q19 q9 _ (@Tropic.spot_intro q16 q19 7 q9 49 rfl rfl) q8 _ (Tropic.spot_intro q16 q19 5 q8 49 rfl rfl) q6 _
     (Tropic.spot_intro q16 q19 4 q6 49 rfl rfl) (@Tropic.Op.subRow q16 q6 q8))) _ q26
   have q28 := Tropic.Lin.radd q16 q19 q12 (Tropic.Pack.spot (Nat.pow 49 12)) (Tropic.spot_intro q16 q19 12 q12 49 rfl rfl) q11 (Tropic.Pack.spot (Nat.pow 49 10)) (Tropic.spot_intro q16 q19 10 q11 49 rfl rfl) q10 (Tropic.Pack.spot
     (Nat.pow 49 9)) (Tropic.spot_intro q16 q19 9 q10 49 rfl rfl) (Tropic.Op.subRow q16 q10 q11)
   have q29 := Tropic.spot_intro q16 q19 14 (pair Y Z) 49 rfl rfl
   have q30 := Tropic.Op.scaleMul q16 2 (pair Y Z) q13 1 2 rfl (Tropic.Op.castRow q16 2)
   have q31 := Tropic.Lin.rscale q16 q19 q13 (Tropic.Pack.spot (Nat.pow 49 13)) (Tropic.spot_intro q16 q19 13 q13 49 rfl rfl) (pair Y Z) (Tropic.Pack.spot (Nat.pow 49 14)) q29 1 2 q30
   have q32 := Tropic.Lin.rzNeg q16 q19 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 49 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 49 14)) 2))) q31
   have q33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q16 q19 _ (@Tropic.Lin.rscale q16 q19 q11 _ (@Tropic.spot_intro q16 q19 10 q11 49 rfl rfl) _ _ (@Tropic.spot_intro q16 q19 11 _ 49 rfl rfl) 1 2
     (@Tropic.Op.scaleMul q16 _ _ q11 1 2 rfl (Tropic.Op.castRow q16 2)))) _ (Tropic.Lin.rzPlus _ _ _ q28 _ q32)
   have q34 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q16 q19 15 q14 49 rfl rfl) _ _ (Tropic.spot_intro q16 q19 13 q13 49 rfl rfl) _ _ (Tropic.spot_intro q16 q19 12 q12 49 rfl rfl) (Tropic.Op.subRow q16 q12 q13)
   have q35 := Tropic.Lin.rzPlus _ _ _ q34 _ (@Tropic.Lin.rzNeg q16 q19 _ (@Tropic.Lin.radd q16 q19 q17 _ (@Tropic.spot_intro q16 q19 16 q17 49 rfl rfl) q14 _ (Tropic.spot_intro q16 q19 15 q14 49 rfl rfl) q9 _
     (@Tropic.spot_intro q16 q19 7 q9 49 rfl rfl) (@Tropic.Op.subRow q16 q9 q14)))
   have q36 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q16 q19 _ (@Tropic.Lin.radd q16 q19 _ _ (@Tropic.spot_intro q16 q19 11 _ 49 rfl rfl) _ _ q29 _ _ (@Tropic.spot_intro q16 q19 17 _ 49 rfl rfl) rfl)) 2
   have q37 := Tropic.Lin.rzPlus _ _ _ q36 _ (@Tropic.Lin.rzTimes q16 q19 _ (@Tropic.Lin.radd q16 q19 q18 _ (@Tropic.spot_intro q16 q19 18 q18 49 rfl rfl) q7 _ (Tropic.spot_intro q16 q19 6 q7 49 rfl rfl) _ _
     (@Tropic.spot_intro q16 q19 17 _ 49 rfl rfl) (@Tropic.Op.subRow q16 _ q7)) 2)
   have q38 := Tropic.Lin.rzPlus _ _ _ q33 _ (Tropic.Lin.rzPlus _ _ _ q35 _ q37)
   have q39 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q25 _ q27) _ q38
   have q40 := @Iff.mp _ (Tropic.Good q16 true true q18) (Tropic.Op.leSub q16 (pair X Z + pair Y Z) q7) (@pair_super G κ C E X Y Z)
   have q41 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q16 q19 18 q18 49 rfl rfl) q40
   have q42 := Tropic.Lin.times q16 q19 true q17 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 18))) q41 2
   have q43 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q17 _ q39) _ q42
   have q48 := fun (q1 : ¬q9 ≤ q14) => have q46 := (fun (q44 : Tropic.Good q16 true true q17) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q16 q9 q14) q44) :);
     (Tropic.Lin.finish q16 q19 true q17 true (Tropic.Pack.spot (Nat.pow 49 16)) (@Tropic.spot_intro _ _ 16 _ 49 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 49 0)) (Tropic.Pack.spot (Nat.pow 49 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 2)) (Tropic.Pack.spot
        (Nat.pow 49 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 4)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 49 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 49 6)) 2)))))
        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 7)) (Tropic.Pack.spot (Nat.pow 49 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 4))))) (Tropic.Pack.plus (Tropic.Pack.swap
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 0)) (Tropic.Pack.spot (Nat.pow 49 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 8))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 49 8)) (Tropic.Pack.spot (Nat.pow 49 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 9)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
        (Nat.pow 49 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 49 11)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 12)) (Tropic.Pack.spot (Nat.pow 49 10)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 49 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 49 14)) 2))))))
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 15)) (Tropic.Pack.spot (Nat.pow 49 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 12)))) (Tropic.Pack.swap
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 16)) (Tropic.Pack.spot (Nat.pow 49 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 7)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 11)) (Tropic.Pack.spot (Nat.pow 49 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 17))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 49 18)) (Tropic.Pack.spot (Nat.pow 49 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 17)))) 2))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 18))) 2)) q43 0
        (@Tropic.checked q16 q19 _ 49 rfl rfl) q46 :)
   exact Classical.byContradiction q48)

theorem sharp_self :
    (X + Y).d2 Z ≤
      Z.d2 X + Y.energy + 2*(X.pair Y - Z.pair Y) := by
  rw [Z.d2_formula,Z.pair_comm X,Z.pair_comm Y]
  linarith only [X.sharp Y Z]

def Near (p : G.R) (X Y : E.Ray) := X.d2 Y ≺ₐ[p] 1
def Mild (p : G.R) (X : E.Ray) := X.energy ≼ₐ[p] 1

end Ray
scoped notation:50 a " ≈ᵣ[" p "] " b:50 => Ray.Near p a b
namespace Ray

variable {X Y Z W : E.Ray} {p q : G.R}

@[refl] theorem Near.refl (X : E.Ray) : X ≈ᵣ[p] X := by (set_option backward.isDefEq.respectTransparency false in
                                                         have q3 := @Scale.instIsStrictOrderedRingR G
                                                         let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
                                                         let q5 := Tropic.Step.one q4
                                                         have q11 := fun (q1 : ¬Near p X X) => have q7 := (fun (q6 : ¬Tropic.Cmp q4 p q5 (d2 X X)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q6) :); have q9 := (fun
                                                           (q2 : ¬Tropic.Good q4 false false q5) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q7) q2 (@d2_self G κ C E X) :); have q10 := (Tropic.Step.of_zero _ _ true
                                                           (Classical.byContradiction q9) :); (Tropic.Step.pos_one _ q10 :)
                                                         exact Classical.byContradiction q11)

@[symm] theorem Near.symm (h : X ≈ᵣ[p] Y) : Y ≈ᵣ[p] X := by (set_option backward.isDefEq.respectTransparency false in
                                                             have q3 := @Scale.instIsStrictOrderedRingR G
                                                             let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
                                                             let q5 := d2 Y X
                                                             let q6 := Tropic.Step.one q4
                                                             let q7 : (Tropic.Basis q4) := { base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => d2 X Y) fun h => q6) (Tropic.fork q4 2 (fun h => q5) fun h => Tropic.Op.sub q4
                                                               (d2 X Y) q5) }
                                                             have q8 := Tropic.spot_intro q4 q7 3 (Tropic.Op.sub q4 (d2 X Y) q5) 7 rfl rfl
                                                             have q9 := Tropic.Lin.radd _ _ _ _ q8 _ _ (Tropic.spot_intro q4 q7 2 q5 7 rfl rfl) _ _ (Tropic.spot_intro q4 q7 0 (d2 X Y) 7 rfl rfl) (Tropic.Op.subRow q4 (d2 X Y) q5)
                                                             have q10 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzNeg _ _ _ q9)
                                                             have q12 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ q5) (@d2_comm G κ C E X Y))
                                                             have q13 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ q8 q12
                                                             have q18 := @Iff.mp _ (¬Tropic.Cmp q4 p q6 (d2 X Y)) (Iff.refl (¬Grow p 1 (d2 X Y))) h
                                                             have q28 := Tropic.checked q4 q7 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus
                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
                                                             have q30 := fun (q1 : ¬Near p Y X) => have q17 := (fun (q16 : ¬Tropic.Cmp q4 p q6 q5) => q1 (@Iff.mpr _ _ (@Iff.refl _) q16) :); have q21 := (fun
                                                               (q15 : Tropic.Good q4 true true q5) => have q19 := (Tropic.Step.sign_zero q4 q5 (@d2_nonneg G κ C E Y X) q15 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q17)
                                                               (Tropic.Step.cmp_z _ _ _ _ q18) q19 :) :); have q23 := (fun (q2 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) q5 (d2 X Y)) => have q11 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                               (Tropic.spot_intro q4 q7 0 (d2 X Y) 7 rfl rfl) q2 :); have q14 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) q11 (Tropic.Pack.spot
                                                               (Nat.pow 7 3)) q13 :); (Tropic.Lin.finish q4 q7 true q5 true (Tropic.Pack.spot (Nat.pow 7 2)) (@Tropic.spot_intro q4 _ 2 q5 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))) (Tropic.Pack.plus
                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Lin.plus _ _ _ _ _ q10 _ q14) 0 (@Tropic.checked q4 q7 _ 7 rfl rfl) q21 :) :);
                                                               have q24 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q17) (Tropic.Step.cmp_z _ _ _ _ q18) :); have q25 := (Tropic.Step.cmp_link _ _ _ _
                                                               (Classical.byContradiction q23) q24 :); have q26 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q7 1 q6 7 rfl rfl) _ _ (Tropic.spot_intro q4 q7 2 q5 7 rfl rfl)
                                                               (Classical.byContradiction q17) (Tropic.Step.cmp_z _ _ _ _ q18) (Tropic.Mag.rootMark q4 p) :); have q27 := (Tropic.Mag.weak _ _ _ _ _ _
                                                               (Tropic.spot_intro q4 q7 2 q5 7 rfl rfl) _ _ (Tropic.spot_intro q4 q7 0 (d2 X Y) 7 rfl rfl) (Classical.byContradiction q23) q24 (Tropic.Mag.twoMark q4 p) :);
                                                               have q29 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q7 0 (d2 X Y) 7 rfl rfl) _ _ (Tropic.spot_intro q4 q7 1 q6 7 rfl rfl) q18 q25 _
                                                               (Tropic.Mag.plus _ _ _ _ q26 _ q27) q28 :); (Tropic.Mag.finish _ _ q29 :)
                                                             exact Classical.byContradiction q30)

theorem Near.trans (h : X ≈ᵣ[p] Y) (k : Y ≈ᵣ[p] Z) : X ≈ᵣ[p] Z := by
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @Scale.instIsStrictOrderedRingR G
   let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
   let q5 := Tropic.Step.two q4
   let q6 := d2 X Z
   let q7 := Tropic.Step.one q4
   let q8 := d2 X Y + d2 Y Z
   have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q10 := 2 * q8
   let q11 := Tropic.Op.sub q4 q6 q10
   let q12 : (Tropic.Basis q4) := { base := 19, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => d2 Y Z) (Tropic.fork q4 1 (fun h => q7) fun h => q6)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => d2 X Y) fun h => q8) (Tropic.fork q4 5
     (fun h => q10) fun h => q11)) }
   have q13 := Tropic.Op.scaleMul q4 2 q8 q10 1 2 rfl (Tropic.Op.castRow q4 2)
   have q14 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q4 q12 5 q10 19 rfl rfl) _ _ (Tropic.spot_intro q4 q12 4 q8 19 rfl rfl) _ _ q13
   have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q12 6 q11 19 rfl rfl) _ _ (Tropic.spot_intro q4 q12 5 q10 19 rfl rfl) _ _ (Tropic.spot_intro q4 q12 2 q6 19 rfl rfl) (Tropic.Op.subRow q4 q6 q10)
   have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ q15
   have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q4 _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 3 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 0 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 4 _ 19 rfl rfl) rfl) 2) _ q16
   have q21 := @Iff.mp _ (¬Tropic.Cmp q4 p q7 (d2 Y Z)) (Iff.refl (¬Grow p 1 (d2 Y Z))) k
   have q23 := @Iff.mp _ (¬Tropic.Cmp q4 p q7 (d2 X Y)) (Iff.refl (¬Grow p 1 (d2 X Y))) h
   have q26 := Tropic.checked q4 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) 19 rfl rfl
   have q31 := Tropic.Lin.ofZero _ _ true q6 _ q17
   have q34 := @Iff.mp _ (Tropic.Good q4 true true q11) (Tropic.Op.leSub q4 q6 q10) (@triangle G κ C E X Y Z)
   have q35 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q4 q12 6 q11 19 rfl rfl) q34
   have q46 := Tropic.checked q4 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) 19 rfl rfl
   have q48 := fun (q1 : ¬Near p X Z) => have q20 := (fun (q19 : ¬Tropic.Cmp q4 p q7 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q19) :); have q22 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q20)
     (Tropic.Step.cmp_z _ _ _ _ q21) :); have q24 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q12 1 q7 19 rfl rfl) _ _ (Tropic.spot_intro q4 q12 2 q6 19 rfl rfl) (Classical.byContradiction q20) (Tropic.Step.cmp_z _ _ _ _ q21)
     (Tropic.Mag.rootMark q4 p) :); have q28 := (fun (q18 : Tropic.Cmp q4 q5 q6 (d2 X Y)) => have q25 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q12 2 q6 19 rfl rfl) _ _ (Tropic.spot_intro q4 q12 3 (d2 X Y) 19 rfl rfl) q18 q22
     (Tropic.Mag.twoMark q4 p) :); have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q12 3 (d2 X Y) 19 rfl rfl) _ _ (Tropic.spot_intro q4 q12 1 q7 19 rfl rfl) q23 (Tropic.Step.cmp_link _ _ _ _ q18 q22) _
     (Tropic.Mag.plus _ _ _ _ q24 _ q25) q26 :); (Tropic.Mag.finish _ _ q27 :) :); have q29 := (Tropic.Lin.ofSmall q4 q12 true q6 true (d2 X Y) (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.spot_intro q4 q12 3 (d2 X Y) 19 rfl rfl) q28 :);
     have q30 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) q29 2 :); have q41 := (fun (q38 : Tropic.Good q4 true true q6) => have q39 := (Tropic.Step.sign_zero q4 q6 (@d2_nonneg G κ C E X Z) q38 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q20) (Tropic.Step.cmp_z _ _ _ _ q21) q39 :) :); have q43 := (fun (q2 : ¬Tropic.Cmp q4 q5 q6 (d2 Y Z)) => have q32 := (Tropic.Lin.ofSmall q4 q12 true q6 true (d2 Y Z)
     (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.spot_intro q4 q12 0 (d2 Y Z) 19 rfl rfl) q2 :); have q33 := (Tropic.Lin.times q4 q12 true q6 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) q32 2 :);
     have q36 := (Tropic.Lin.plus _ _ _ _ _ q33 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) q35 :); have q37 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q31 _ q30) _ q36 :); (Tropic.Lin.finish q4 q12 true q6 true
     (Tropic.Pack.spot (Nat.pow 19 2)) (@Tropic.spot_intro q4 _ 2 q6 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3))
     (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 5)) 1) (Tropic.Pack.swap
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 4)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))))
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))) q37 0
     (@Tropic.checked q4 q12 _ 19 rfl rfl) q41 :) :); have q44 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q43) q22 :); have q45 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q12 2 q6 19 rfl rfl) _ _
     (Tropic.spot_intro q4 q12 0 (d2 Y Z) 19 rfl rfl) (Classical.byContradiction q43) q22 (Tropic.Mag.twoMark q4 p) :); have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q12 0 (d2 Y Z) 19 rfl rfl) _ _
     (Tropic.spot_intro q4 q12 1 q7 19 rfl rfl) q21 q44 _ (Tropic.Mag.plus _ _ _ _ q24 _ q45) q46 :); (Tropic.Mag.finish _ _ q47 :)
   exact Classical.byContradiction q48)

instance : Trans (Near (E := E) p) (Near p) (Near p) := ⟨Near.trans⟩

theorem Near.mono (h : X ≈ᵣ[p] Y) (g : q ≼ₐ[p] 1) : X ≈ᵣ[q] Y := by (set_option backward.isDefEq.respectTransparency false in
                                                                     have qq3 := @Scale.instIsStrictOrderedRingR G
                                                                     let qq4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := qq3 }
                                                                     let qq5 := Tropic.Step.one qq4
                                                                     have qq7 := @Iff.mp _ (¬Tropic.Cmp qq4 p qq5 (d2 X Y)) (Iff.refl (¬Grow p 1 (d2 X Y))) h
                                                                     let qq9 := Tropic.Step.cost qq4 q
                                                                     have qq10 := Tropic.spot_intro qq4 ({ base := 7, env := Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq9) fun h => qq5) (Tropic.fork qq4 2 (fun h => q) fun h =>
                                                                       d2 X Y) }) 1 qq5 7 rfl rfl
                                                                     have qq11 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ qq10)
                                                                     let qq13 := Tropic.Step.two qq4
                                                                     have qq16 := fun (qq14 : Tropic.Good qq4 false false qq9) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq14)
                                                                     have qq18 := Tropic.Mag.ofUnit qq4 ({ base := 7, env := Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq9) fun h => qq5) (Tropic.fork qq4 2 (fun h => q) fun h =>
                                                                       d2 X Y) }) p (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) qq11
                                                                     have qq23 := Tropic.spot_intro qq4 ({ base := 7, env := Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq9) fun h => qq5) (Tropic.fork qq4 2 (fun h => q) fun h =>
                                                                       d2 X Y) }) 0 qq9 7 rfl rfl
                                                                     have qq24 := Tropic.spot_intro qq4 ({ base := 7, env := Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq9) fun h => qq5) (Tropic.fork qq4 2 (fun h => q) fun h =>
                                                                       d2 X Y) }) 2 q 7 rfl rfl
                                                                     have qq28 := Tropic.spot_intro qq4 ({ base := 7, env := Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq9) fun h => qq5) (Tropic.fork qq4 2 (fun h => q) fun h =>
                                                                       d2 X Y) }) 3 (d2 X Y) 7 rfl rfl
                                                                     have qq30 := Tropic.checked qq4 ({ base := 7, env := Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq9) fun h => qq5) (Tropic.fork qq4 2 (fun h => q) fun h => d2 X Y) })
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                       (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
                                                                     have qq32 := fun (qq1 : ¬Near q X Y) => have qq6 := (fun (qq2 : ¬Tropic.Cmp qq4 q qq5 (d2 X Y)) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq2) :);
                                                                       have qq8 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq6) (Tropic.Step.cmp_z _ _ _ _ qq7) :); have qq22 := (fun (qq12 : Tropic.Cmp qq4 qq13 qq9 qq5) =>
                                                                       have qq17 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq4 _ 0 qq9 7 rfl rfl) _ _ qq10 qq12 qq16 (Tropic.Mag.twoMark qq4 p) :);
                                                                       have qq19 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq4 _ 0 qq9 7 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq18 _ qq17) (@Tropic.checked qq4 _ _ 7 rfl rfl) :);
                                                                       have qq20 := (Tropic.Mag.weak _ _ _ _ _ _ qq10 _ _ (@Tropic.spot_intro qq4 _ 3 _ 7 rfl rfl) (Classical.byContradiction qq6) (Tropic.Step.cmp_z _ _ _ _ qq7) qq19 :);
                                                                       have qq21 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq4 _ 3 _ 7 rfl rfl) _ _ qq10 qq7 qq8 _ qq20 (@Tropic.checked qq4 _ _ 7 rfl rfl) :);
                                                                       (Tropic.Mag.finish _ _ qq21 :) :); have qq25 := (Tropic.Mag.weak _ _ _ qq13 _ _ qq23 _ _ qq24 (Tropic.Step.cost_ub _ _ qq22) qq16 (Tropic.Mag.twoMark qq4 p) :);
                                                                       have qq26 := (Tropic.Mag.plus _ _ _ _ qq25 _ (@Tropic.Mag.weak qq4 _ p p q _ qq24 qq5 _ qq10 g (@Tropic.Step.cmp_link qq4 qq13 qq9 q (Tropic.Step.cost_ub _ _ qq22) qq16)
                                                                       (@Tropic.Mag.rootMark qq4 p)) :); have qq27 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq4 _ 0 _ 7 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq18 _ qq26)
                                                                       (@Tropic.checked qq4 _ _ 7 rfl rfl) :); have qq29 := (Tropic.Mag.weak _ _ _ _ _ _ qq10 _ _ qq28 (Classical.byContradiction qq6) (Tropic.Step.cmp_z _ _ _ _ qq7) qq27 :);
                                                                       have qq31 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq28 _ _ qq10 qq7 qq8 _ qq29 qq30 :); (Tropic.Mag.finish _ _ qq31 :)
                                                                     exact Classical.byContradiction qq32)

theorem Near.add (h : X ≈ᵣ[p] Y) (k : Z ≈ᵣ[p] W) : X + Z ≈ᵣ[p] Y + W := by
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @Scale.instIsStrictOrderedRingR G
   let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
   let q5 := Tropic.Step.two q4
   let q6 := d2 (X + Z) (Y + W)
   let q7 := Tropic.Step.one q4
   let q8 := d2 X Y + d2 Z W
   have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q10 := 2 * q8
   let q11 := Tropic.Op.sub q4 q6 q10
   let q12 : (Tropic.Basis q4) := { base := 19, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => d2 Z W) (Tropic.fork q4 1 (fun h => q7) fun h => q6)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => d2 X Y) fun h => q8) (Tropic.fork q4 5
     (fun h => q10) fun h => q11)) }
   have q13 := Tropic.Op.scaleMul q4 2 q8 q10 1 2 rfl (Tropic.Op.castRow q4 2)
   have q14 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q4 q12 5 q10 19 rfl rfl) _ _ (Tropic.spot_intro q4 q12 4 q8 19 rfl rfl) _ _ q13
   have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q12 6 q11 19 rfl rfl) _ _ (Tropic.spot_intro q4 q12 5 q10 19 rfl rfl) _ _ (Tropic.spot_intro q4 q12 2 q6 19 rfl rfl) (Tropic.Op.subRow q4 q6 q10)
   have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ q15
   have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q4 _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 3 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 0 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 4 _ 19 rfl rfl) rfl) 2) _ q16
   have q21 := @Iff.mp _ (¬Tropic.Cmp q4 p q7 (d2 Z W)) (Iff.refl (¬Grow p 1 (d2 Z W))) k
   have q23 := @Iff.mp _ (¬Tropic.Cmp q4 p q7 (d2 X Y)) (Iff.refl (¬Grow p 1 (d2 X Y))) h
   have q26 := Tropic.checked q4 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) 19 rfl rfl
   have q31 := Tropic.Lin.ofZero _ _ true q6 _ q17
   have q34 := @Iff.mp _ (Tropic.Good q4 true true q11) (Tropic.Op.leSub q4 q6 q10) (@add_d2 G κ C E X Y Z W)
   have q35 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q4 q12 6 q11 19 rfl rfl) q34
   have q46 := Tropic.checked q4 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) 19 rfl rfl
   have q48 := fun (q1 : ¬Near p (X + Z) (Y + W)) => have q20 := (fun (q19 : ¬Tropic.Cmp q4 p q7 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q19) :); have q22 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q20)
     (Tropic.Step.cmp_z _ _ _ _ q21) :); have q24 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q12 1 q7 19 rfl rfl) _ _ (Tropic.spot_intro q4 q12 2 q6 19 rfl rfl) (Classical.byContradiction q20) (Tropic.Step.cmp_z _ _ _ _ q21)
     (Tropic.Mag.rootMark q4 p) :); have q28 := (fun (q18 : Tropic.Cmp q4 q5 q6 (d2 X Y)) => have q25 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q12 2 q6 19 rfl rfl) _ _ (Tropic.spot_intro q4 q12 3 (d2 X Y) 19 rfl rfl) q18 q22
     (Tropic.Mag.twoMark q4 p) :); have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q12 3 (d2 X Y) 19 rfl rfl) _ _ (Tropic.spot_intro q4 q12 1 q7 19 rfl rfl) q23 (Tropic.Step.cmp_link _ _ _ _ q18 q22) _
     (Tropic.Mag.plus _ _ _ _ q24 _ q25) q26 :); (Tropic.Mag.finish _ _ q27 :) :); have q29 := (Tropic.Lin.ofSmall q4 q12 true q6 true (d2 X Y) (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.spot_intro q4 q12 3 (d2 X Y) 19 rfl rfl) q28 :);
     have q30 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) q29 2 :); have q41 := (fun (q38 : Tropic.Good q4 true true q6) => have q39 := (Tropic.Step.sign_zero q4 q6 (@d2_nonneg G κ C E (X + Z)
     (Y + W)) q38 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q20) (Tropic.Step.cmp_z _ _ _ _ q21) q39 :) :); have q43 := (fun (q2 : ¬Tropic.Cmp q4 q5 q6 (d2 Z W)) => have q32 := (Tropic.Lin.ofSmall q4 q12 true q6 true
     (d2 Z W) (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.spot_intro q4 q12 0 (d2 Z W) 19 rfl rfl) q2 :); have q33 := (Tropic.Lin.times q4 q12 true q6 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) q32 2 :);
     have q36 := (Tropic.Lin.plus _ _ _ _ _ q33 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) q35 :); have q37 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q31 _ q30) _ q36 :); (Tropic.Lin.finish q4 q12 true q6 true
     (Tropic.Pack.spot (Nat.pow 19 2)) (@Tropic.spot_intro q4 _ 2 q6 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3))
     (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 5)) 1) (Tropic.Pack.swap
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 4)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))))
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))) q37 0
     (@Tropic.checked q4 q12 _ 19 rfl rfl) q41 :) :); have q44 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q43) q22 :); have q45 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q12 2 q6 19 rfl rfl) _ _
     (Tropic.spot_intro q4 q12 0 (d2 Z W) 19 rfl rfl) (Classical.byContradiction q43) q22 (Tropic.Mag.twoMark q4 p) :); have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q12 0 (d2 Z W) 19 rfl rfl) _ _
     (Tropic.spot_intro q4 q12 1 q7 19 rfl rfl) q21 q44 _ (Tropic.Mag.plus _ _ _ _ q24 _ q45) q46 :); (Tropic.Mag.finish _ _ q47 :)
   exact Classical.byContradiction q48)

theorem near_zero : X ≈ᵣ[p] 0 ↔ X.energy ≺ₐ[p] 1 := by rw [Near,d2_zero]
theorem Mild.zero : (0:E.Ray).Mild p := by (set_option backward.isDefEq.respectTransparency false in
                                            have q3 := @Scale.instIsStrictOrderedRingR G
                                            let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
                                            have q6 := fun (q2 : @Not (@Tropic.Cmp q4 p (@energy G κ C E 0) (Tropic.Step.one q4))) => Tropic.Step.cmp_z _ _ _ _ q2 (@energy_zero G κ C E)
                                            have q7 := fun (q1 : @Not (@Mild G κ C E p 0)) => q1 (Classical.byContradiction q6)
                                            exact Classical.byContradiction q7)

theorem Mild.add (h : X.Mild p) (k : Y.Mild p) : (X + Y).Mild p := by
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @Scale.instIsStrictOrderedRingR G
   let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
   let q5 := Tropic.Step.one q4
   have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
   let q9 := Tropic.Step.two q4
   let q10 := energy (X + Y)
   let q11 := energy X + energy Y
   have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q13 := 2 * q11
   let q14 := Tropic.Op.sub q4 q10 q13
   let q15 : (Tropic.Basis q4) := { base := 19, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q10) fun h => energy Y)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => energy X) fun h => q11)
     (Tropic.fork q4 5 (fun h => q13) fun h => q14)) }
   have q16 := Tropic.Op.scaleMul q4 2 q11 q13 1 2 rfl (Tropic.Op.castRow q4 2)
   have q17 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q4 q15 5 q13 19 rfl rfl) _ _ (Tropic.spot_intro q4 q15 4 q11 19 rfl rfl) _ _ q16
   have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q15 6 q14 19 rfl rfl) _ _ (Tropic.spot_intro q4 q15 5 q13 19 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q10 19 rfl rfl) (Tropic.Op.subRow q4 q10 q13)
   have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q17) _ q18
   have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q4 _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 3 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 2 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 4 _ 19 rfl rfl) rfl) 2) _ q19
   have q30 := Tropic.Lin.ofZero _ _ true q10 _ q20
   have q33 := @Iff.mp _ (Tropic.Good q4 true true q14) (Tropic.Op.leSub q4 q10 q13) (@ep_add G κ C E X Y)
   have q34 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q4 q15 6 q14 19 rfl rfl) q33
   have q45 := Tropic.checked q4 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))))) 19 rfl rfl
   have q47 := fun (q1 : ¬Mild p (X + Y)) => have q27 := (fun (q21 : Tropic.Cmp q4 q9 q10 (energy X)) => have q22 := (Tropic.Step.cmp_link _ _ _ _ q21 (Tropic.Step.cmp_z q4 p q10 q5 q1) :); have q23 := (Tropic.Mag.weak q4 q15 p p (energy X)
     (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.spot_intro q4 q15 3 (energy X) 19 rfl rfl) q5 (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.spot_intro q4 q15 0 q5 19 rfl rfl) h q22 (Tropic.Mag.rootMark q4 p) :);
     have q24 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 1 q10 19 rfl rfl) _ _ (Tropic.spot_intro q4 q15 3 (energy X) 19 rfl rfl) q21 (Tropic.Step.cmp_z q4 p q10 q5 q1) (Tropic.Mag.twoMark q4 p) :);
     have q25 := (Tropic.Mag.plus q4 q15 p (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))) q23 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 1)))) q24 :); have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q5 19 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q10 19 rfl rfl) q1 q7 _ q25 (@Tropic.checked q4 q15 _ 19 rfl rfl) :);
     (Tropic.Mag.finish _ _ q26 :) :); have q28 := (Tropic.Lin.ofSmall q4 q15 true q10 true (energy X) (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.spot_intro q4 q15 3 (energy X) 19 rfl rfl) q27 :); have q29 := (Tropic.Lin.times _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) q28 2 :); have q39 := (fun (q37 : Tropic.Good q4 true true q10) => have q38 := (Tropic.Step.sign_zero q4 q10 (@energy_nonneg G κ C E (X + Y)) q37 :);
     (Tropic.Step.cmp_z q4 p q10 q5 q1 q38 :) :); have q41 := (fun (q8 : ¬Tropic.Cmp q4 q9 q10 (energy Y)) => have q31 := (Tropic.Lin.ofSmall q4 q15 true q10 true (energy Y) (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.spot_intro q4 q15 2
     (energy Y) 19 rfl rfl) q8 :); have q32 := (Tropic.Lin.times q4 q15 true q10 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) q31 2 :); have q35 := (Tropic.Lin.plus _ _ _ _ _ q32 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 6))) q34 :); have q36 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q30 _ q29) _ q35 :); (Tropic.Lin.finish q4 q15 true q10 true (Tropic.Pack.spot (Nat.pow 19 1)) (@Tropic.spot_intro q4 _ 1 q10 19 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))) 2)
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 4)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) 2)) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))) q36 0 (@Tropic.checked q4 q15 _ 19 rfl rfl) q39 :) :); have q42 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q41) (Tropic.Step.cmp_z q4 p q10 q5 q1) :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 2 (energy Y) 19 rfl rfl) _ _ (Tropic.spot_intro q4 q15 0 q5 19 rfl rfl) k q42
     (Tropic.Mag.rootMark q4 p) :); have q44 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 1 q10 19 rfl rfl) _ _ (Tropic.spot_intro q4 q15 2 (energy Y) 19 rfl rfl) (Classical.byContradiction q41)
     (Tropic.Step.cmp_z q4 p q10 q5 q1) (Tropic.Mag.twoMark q4 p) :); have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q5 19 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q10 19 rfl rfl) q1 q7 _
     (Tropic.Mag.plus _ _ _ _ q43 _ q44) q45 :); (Tropic.Mag.finish _ _ q46 :)
   exact Classical.byContradiction q47)

theorem Mild.pair (h : X.Mild p) (k : Y.Mild p) : X.pair Y ≼ₐ[p] 1 := by
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @Scale.instIsStrictOrderedRingR G
   let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
   let q5 := Tropic.Step.one q4
   have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
   let q10 := Ray.pair X Y ^ 2
   let q11 := energy X * energy Y
   let q12 := Tropic.Op.sub q4 q10 q11
   let q13 : (Tropic.Basis q4) := { base := 17, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => Ray.pair X Y) fun h => energy X)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => energy Y) fun h => q10)
     (Tropic.fork q4 5 (fun h => q11) fun h => q12)) }
   have q15 := @Iff.mp _ (Tropic.Good q4 true true q12) (Tropic.Op.leSub q4 q10 q11) (@cs G κ C E X Y)
   have q16 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q4 q13 6 q12 17 rfl rfl) q15
   have q36 := Tropic.spot_intro q4 q13 1 (Ray.pair X Y) 17 rfl rfl
   have q45 := Tropic.checked q4 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 1)) 2) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 17 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))))))) 17 rfl rfl
   have q47 := fun (q1 : ¬Grow p (Ray.pair X Y) 1) => have q21 := (fun (q19 : Tropic.Good q4 true true q10) => Tropic.Step.cmp_z q4 p (Ray.pair X Y) q5 q1 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 _ q10 1 rfl)
     (@Tropic.Step.sign_zero q4 q10 (@Tropic.Step.pow_even q4 _ q10 1 rfl) q19)) :); have q23 := (fun (q9 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) q10 q11) => have q14 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q4 q13 5 q11 17 rfl rfl) q9 :); have q17 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) q14 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))) q16 :);
     have q18 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 _ _ q10 _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 6 _ 17 rfl rfl) q11 _ (@Tropic.spot_intro q4 _ 5 q11 17 rfl rfl) q10 _
     (@Tropic.spot_intro q4 _ 4 q10 17 rfl rfl) (@Tropic.Op.subRow q4 q10 q11))) _ q17 :); (Tropic.Lin.finish q4 q13 true q10 true (Tropic.Pack.spot (Nat.pow 17 4)) (@Tropic.spot_intro q4 _ 4 q10 17 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))) q18 0 (@Tropic.checked q4 q13 _ 17 rfl rfl) q21 :) :); have q26 := (fun (q24 : Tropic.Good q4 false false q10) => Tropic.Step.cmp_z q4 p (Ray.pair X Y) q5 q1 (@Iff.mp _ _
     (@Tropic.Step.pow_zero_link q4 _ q10 1 rfl) q24) :); have q29 := (fun (q8 : Tropic.Good q4 false false (energy X)) => have q27 := (Tropic.Step.prod_left q4 (energy X) (energy Y) q11 rfl q8 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q23) q26 q27 :) :); have q30 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 2 (energy X) 17 rfl rfl) _ _ (Tropic.spot_intro q4 q13 0 q5 17 rfl rfl) h q29 (Tropic.Mag.rootMark q4 p) :);
     have q34 := (fun (q31 : Tropic.Good q4 false false (energy Y)) => have q32 := (Tropic.Step.prod_right q4 (energy X) (energy Y) q11 rfl q31 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q23) q26 q32 :) :);
     have q35 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 3 (energy Y) 17 rfl rfl) _ _ (Tropic.spot_intro q4 q13 0 q5 17 rfl rfl) k q34 (Tropic.Mag.rootMark q4 p) :); have q37 := (Tropic.Mag.strong _ _ p _ _ _
     (Tropic.spot_intro q4 q13 0 q5 17 rfl rfl) _ _ q36 q1 q7 :); have q38 := (Tropic.Mag.plus _ _ _ _ q37 _ (Tropic.Mag.plus _ _ _ _ q30 _ q35) :); have q39 := (Tropic.Mag.ofPow _ _ _ _ q36 _ _ (Tropic.spot_intro q4 q13 4 q10 17 rfl rfl) _
     (@Eq.refl (Scale.R G) q10) (Tropic.Step.cmp_z q4 p (Ray.pair X Y) q5 q1) :); have q40 := (Tropic.Mag.negUnit q4 q13 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 1)) 2) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 4)))) q39 :); have q41 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 4 q10 17 rfl rfl) _ _ (Tropic.spot_intro q4 q13 5 q11 17 rfl rfl) (Classical.byContradiction q23) q26 (Tropic.Mag.twoMark q4 p) :);
     have q42 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q13 p _ (@Tropic.Mag.ofMul q4 q13 _ _ (Tropic.spot_intro q4 q13 2 (energy X) 17 rfl rfl) _ _ (Tropic.spot_intro q4 q13 3 (energy Y) 17 rfl rfl) q11 _
     (Tropic.spot_intro q4 q13 5 q11 17 rfl rfl) rfl (@Tropic.Step.cmp_link q4 _ q10 q11 (Classical.byContradiction q23) q26))) _ q41 :); have q43 := (Tropic.Mag.ofUnit q4 q13 p (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 17 1)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) q40 :); have q44 := (Tropic.Mag.plus _ _ _ _ q38 _ (Tropic.Mag.plus _ _ _ _ q43 _ q42) :); have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q4 q13 0 q5 17 rfl rfl) _ _ q36 q1 q7 _ q44 q45 :); (Tropic.Mag.finish _ _ q46 :)
   exact Classical.byContradiction q47)

theorem Mild.near (h : X.Mild p) (k : X ≈ᵣ[p] Y) : Y.Mild p := by
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Scale.instIsStrictOrderedRingR G
   let q3 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 }
   let q4 := Tropic.Step.one q3
   have q5 := @Iff.mp _ (¬Tropic.Cmp q3 p q4 (d2 Y X)) (Iff.refl (¬Grow p 1 (d2 Y X))) (Near.symm k)
   let q7 := Tropic.Step.two q3
   let q8 := energy Y
   let q9 := d2 Y X + d2 X 0
   have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q11 := 2 * q9
   let q12 := Tropic.Op.sub q3 (d2 Y 0) q11
   let q13 := Tropic.Op.sub q3 (d2 Y 0) q8
   let q14 : (Tropic.Basis q3) := { base := 31, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => q8) (Tropic.fork q3 2 (fun h => d2 Y X) (Tropic.fork q3 3 (fun h => d2 X 0) fun h => q9))) (Tropic.fork q3 7
     (Tropic.fork q3 5 (fun h => q11) (Tropic.fork q3 6 (fun h => q12) fun h => d2 Y 0)) (Tropic.fork q3 8 (fun h => Tropic.Op.sub q3 (d2 X 0) (energy X)) (Tropic.fork q3 9 (fun h => energy X) fun h => q13))) }
   have q15 := Tropic.Op.scaleMul q3 2 q9 q11 1 2 rfl (Tropic.Op.castRow q3 2)
   have q16 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q3 q14 5 q11 31 rfl rfl) _ _ (Tropic.spot_intro q3 q14 4 q9 31 rfl rfl) _ _ q15
   have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q3 _ _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 2 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 3 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 4 _ 31 rfl rfl) rfl) 2) _
     (Tropic.Lin.rzNeg _ _ _ q16)
   have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q14 6 q12 31 rfl rfl) _ _ (Tropic.spot_intro q3 q14 5 q11 31 rfl rfl) _ _ (Tropic.spot_intro q3 q14 7 (d2 Y 0) 31 rfl rfl) (Tropic.Op.subRow q3 (d2 Y 0) q11)
   have q19 := Tropic.spot_intro q3 q14 8 (Tropic.Op.sub q3 (d2 X 0) (energy X)) 31 rfl rfl
   have q20 := Tropic.Lin.radd _ _ _ _ q19 _ _ (Tropic.spot_intro q3 q14 9 (energy X) 31 rfl rfl) _ _ (Tropic.spot_intro q3 q14 3 (d2 X 0) 31 rfl rfl) (Tropic.Op.subRow q3 (d2 X 0) (energy X))
   have q21 := Tropic.Lin.radd q3 q14 q13 (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.spot_intro q3 q14 10 q13 31 rfl rfl) q8 (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.spot_intro q3 q14 1 q8 31 rfl rfl) (d2 Y 0) (Tropic.Pack.spot
     (Nat.pow 31 7)) (Tropic.spot_intro q3 q14 7 (d2 Y 0) 31 rfl rfl) (Tropic.Op.subRow q3 (d2 Y 0) q8)
   have q22 := Tropic.Lin.rzNeg q3 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7)))) q21
   have q23 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q20 2) _ q22
   have q24 := Tropic.Lin.rzPlus _ _ _ q17 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q23)
   have q36 := Tropic.Lin.ofZero _ _ true q8 _ q24
   have q37 := @Iff.mp _ (Tropic.Good q3 true true q12) (Tropic.Op.leSub q3 (d2 Y 0) q11) (@triangle G κ C E Y X 0)
   have q38 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q3 q14 6 q12 31 rfl rfl) q37
   have q39 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q3 _ _) (@d2_zero G κ C E X))
   have q40 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q19 q39) 2
   have q41 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q3 _ q8) (@d2_zero G κ C E Y))
   have q42 := Tropic.Lin.ofGood q3 q14 true q8 false q13 (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.spot_intro q3 q14 10 q13 31 rfl rfl) q41
   have q43 := Tropic.Lin.plus _ _ _ _ _ q40 (Tropic.Pack.spot (Nat.pow 31 10)) q42
   have q44 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))) q38 _ q43
   have q54 := Tropic.checked q3 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))))) 31 rfl rfl
   have q56 := fun (q1 : ¬Mild p Y) => have q30 := (fun (q25 : Tropic.Cmp q3 q7 q8 (energy X)) => have q26 := (Tropic.Step.cmp_link _ _ _ _ q25 (Tropic.Step.cmp_z q3 p q8 q4 q1) :); have q27 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q3 q14 9 (energy X) 31 rfl rfl) _ _ (Tropic.spot_intro q3 q14 0 q4 31 rfl rfl) h q26 (Tropic.Mag.rootMark q3 p) :); have q28 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q14 1 q8 31 rfl rfl) _ _
     (Tropic.spot_intro q3 q14 9 (energy X) 31 rfl rfl) q25 (Tropic.Step.cmp_z q3 p q8 q4 q1) (Tropic.Mag.twoMark q3 p) :); have q29 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q14 0 q4 31 rfl rfl) _ _
     (Tropic.spot_intro q3 q14 1 q8 31 rfl rfl) q1 (Tropic.Step.cmp_z _ _ _ _ q5) _ (Tropic.Mag.plus _ _ _ _ q27 _ q28) (@Tropic.checked q3 q14 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q29 :) :);
     have q31 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q3 q14 9 (energy X) 31 rfl rfl) q30 :); have q32 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))) q31 2 :); have q48 := (fun
     (q46 : Tropic.Good q3 true true q8) => have q47 := (Tropic.Step.sign_zero q3 q8 (@energy_nonneg G κ C E Y) q46 :); (Tropic.Step.cmp_z q3 p q8 q4 q1 q47 :) :); have q50 := (fun (q6 : ¬Tropic.Cmp q3 q7 q8 (d2 Y X)) =>
     have q33 := (Tropic.Lin.ofSmall q3 q14 true q8 true (d2 Y X) (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.spot_intro q3 q14 2 (d2 Y X) 31 rfl rfl) q6 :); have q34 := (Tropic.Lin.times q3 q14 true q8 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 2))) q33 2 :); have q35 := (Tropic.Lin.plus q3 q14 true q8 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))) 2) q32 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))) 2) q34 :);
     have q45 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q36 _ q35) _ q44 :); (Tropic.Lin.finish q3 q14 true q8 true (Tropic.Pack.spot (Nat.pow 31 1)) (@Tropic.spot_intro q3 _ 1 q8 31 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4)))) 2)
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 4)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 8))
     (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 31 7)))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))) 2))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))) 2) (Tropic.Pack.spot (Nat.pow 31 10))))) q45 0
     (@Tropic.checked q3 q14 _ 31 rfl rfl) q48 :) :); have q51 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q50) (Tropic.Step.cmp_z q3 p q8 q4 q1) :); have q52 := (Tropic.Mag.strong _ _ p _ _ _ (Tropic.spot_intro q3 q14 2
     (d2 Y X) 31 rfl rfl) _ _ (Tropic.spot_intro q3 q14 0 q4 31 rfl rfl) q5 q51 :); have q53 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q14 1 q8 31 rfl rfl) _ _ (Tropic.spot_intro q3 q14 2 (d2 Y X) 31 rfl rfl)
     (Classical.byContradiction q50) (Tropic.Step.cmp_z q3 p q8 q4 q1) (Tropic.Mag.twoMark q3 p) :); have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q14 0 q4 31 rfl rfl) _ _ (Tropic.spot_intro q3 q14 1 q8 31 rfl rfl) q1
     (Tropic.Step.cmp_z _ _ _ _ q5) _ (Tropic.Mag.plus _ _ _ _ q52 _ q53) q54 :); (Tropic.Mag.finish _ _ q55 :)
   exact Classical.byContradiction q56)

theorem Near.pair_l (h : X ≈ᵣ[p] Y) (k : Z.Mild p) : X.pair Z =ₐ[p] Y.pair Z := by
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @Scale.instIsStrictOrderedRingR G
   let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
   let q6 := pair X Z - pair Y Z
   let q7 := q6 ^ 2
   let q8 := d2 X Y * energy Z
   let q9 := Tropic.Step.one q4
   let q10 := Tropic.Op.sub q4 q7 q8
   let q11 : (Tropic.Basis q4) := { base := 17, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => d2 X Y) (Tropic.fork q4 1 (fun h => q9) fun h => q6)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => energy Z) fun h => q7) (Tropic.fork q4 5
     (fun h => q8) fun h => q10)) }
   have q13 := @Iff.mp _ (Tropic.Good q4 true true q10) (Tropic.Op.leSub q4 q7 q8) (@pair_diff G κ C E X Y Z)
   have q14 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q4 q11 6 q10 17 rfl rfl) q13
   have q20 := @Iff.mp _ (¬Tropic.Cmp q4 p q9 (d2 X Y)) (Iff.refl (¬Grow p 1 (d2 X Y))) h
   have q45 := Tropic.checked q4 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 2)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot
     (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))))))) 17 rfl rfl
   have q47 := fun (q1 : ¬AlmostEq p (pair X Z) (pair Y Z)) => have q19 := (fun (q18 : ¬Tropic.Cmp q4 p q9 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q18) :); have q22 := (fun (q17 : Tropic.Good q4 true true q7) => Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q19) (Tropic.Step.cmp_z _ _ _ _ q20) (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 q6 q7 1 rfl) (@Tropic.Step.sign_zero q4 q7 (@Tropic.Step.pow_even q4 q6 q7 1 rfl) q17)) :); have q24 := (fun
     (q5 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) q7 q8) => have q12 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q11 5 q8 17 rfl rfl) q5 :); have q15 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 5))) q12 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))) q14 :); have q16 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 _ _ q7 _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 6 _ 17 rfl rfl) q8 _
     (@Tropic.spot_intro q4 _ 5 q8 17 rfl rfl) q7 _ (@Tropic.spot_intro q4 _ 4 q7 17 rfl rfl) (@Tropic.Op.subRow q4 q7 q8))) _ q15 :); (Tropic.Lin.finish q4 q11 true q7 true (Tropic.Pack.spot (Nat.pow 17 4))
     (@Tropic.spot_intro q4 _ 4 q7 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))) q16 0 (@Tropic.checked q4 q11 _ 17 rfl rfl) q22 :) :); have q27 := (fun
     (q25 : Tropic.Good q4 false false q7) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q19) (Tropic.Step.cmp_z _ _ _ _ q20) (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 q6 q7 1 rfl) q25) :); have q30 := (fun
     (q2 : Tropic.Good q4 false false (d2 X Y)) => have q28 := (Tropic.Step.prod_left q4 (d2 X Y) (energy Z) q8 rfl q2 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24) q27 q28 :) :); have q34 := (fun
     (q31 : Tropic.Good q4 false false (energy Z)) => have q32 := (Tropic.Step.prod_right q4 (d2 X Y) (energy Z) q8 rfl q31 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24) q27 q32 :) :);
     have q35 := (Tropic.Mag.weak q4 q11 p p (energy Z) (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.spot_intro q4 q11 3 (energy Z) 17 rfl rfl) q9 (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.spot_intro q4 q11 1 q9 17 rfl rfl) k q34
     (Tropic.Mag.rootMark q4 p) :); have q36 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 1 q9 17 rfl rfl) _ _ (Tropic.spot_intro q4 q11 2 q6 17 rfl rfl) (Classical.byContradiction q19) (Tropic.Step.cmp_z _ _ _ _ q20)
     (Tropic.Mag.rootMark q4 p) :); have q37 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q36 2) _ q35 :); have q38 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q19) (Tropic.Step.cmp_z _ _ _ _ q20) :);
     have q39 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q4 q11 2 q6 17 rfl rfl) _ _ (Tropic.spot_intro q4 q11 4 q7 17 rfl rfl) _ (@Eq.refl (Scale.R G) q7) q38 :); have q40 := (Tropic.Mag.negUnit q4 q11 (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 2)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))) q39 :); have q41 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 4 q7 17 rfl rfl) _ _
     (Tropic.spot_intro q4 q11 5 q8 17 rfl rfl) (Classical.byContradiction q24) q27 (Tropic.Mag.twoMark q4 p) :); have q42 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q11 p _ (@Tropic.Mag.ofMul q4 q11 _ _
     (@Tropic.spot_intro q4 q11 0 _ 17 rfl rfl) _ _ (Tropic.spot_intro q4 q11 3 (energy Z) 17 rfl rfl) q8 _ (Tropic.spot_intro q4 q11 5 q8 17 rfl rfl) rfl (@Tropic.Step.cmp_link q4 _ q7 q8 (Classical.byContradiction q24) q27))) _ q41 :);
     have q43 := (Tropic.Mag.ofUnit q4 q11 p (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 2)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) q40 :);
     have q44 := (Tropic.Mag.plus _ _ _ _ q37 _ (Tropic.Mag.plus _ _ _ _ q43 _ q42) :); have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q11 0 (d2 X Y) 17 rfl rfl) _ _
     (Tropic.spot_intro q4 q11 1 q9 17 rfl rfl) q20 q30 _ q44 q45 :); (Tropic.Mag.finish _ _ q46 :)
   exact Classical.byContradiction q47)

theorem Near.pair_r (h : X ≈ᵣ[p] Y) (k : Z.Mild p) : Z.pair X =ₐ[p] Z.pair Y := by
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @Scale.instIsStrictOrderedRingR G
   let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
   let q6 := pair Z X - pair Z Y
   let q7 := q6 ^ 2
   let q8 := energy Z * d2 X Y
   let q9 := Tropic.Step.one q4
   let q10 := Tropic.Op.sub q4 q7 q8
   let q11 : (Tropic.Basis q4) := { base := 17, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => d2 X Y) (Tropic.fork q4 1 (fun h => q9) fun h => q6)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => energy Z) fun h => q7) (Tropic.fork q4 5
     (fun h => q8) fun h => q10)) }
   have q13 := @Iff.mp _ (Tropic.Good q4 true true q10) (Tropic.Op.leSub q4 q7 q8) (@pair_diff' G κ C E Z X Y)
   have q14 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q4 q11 6 q10 17 rfl rfl) q13
   have q20 := @Iff.mp _ (¬Tropic.Cmp q4 p q9 (d2 X Y)) (Iff.refl (¬Grow p 1 (d2 X Y))) h
   have q45 := Tropic.checked q4 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 2)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot
     (Nat.pow 17 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))))))) 17 rfl rfl
   have q47 := fun (q1 : ¬AlmostEq p (pair Z X) (pair Z Y)) => have q19 := (fun (q18 : ¬Tropic.Cmp q4 p q9 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q18) :); have q22 := (fun (q17 : Tropic.Good q4 true true q7) => Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q19) (Tropic.Step.cmp_z _ _ _ _ q20) (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 q6 q7 1 rfl) (@Tropic.Step.sign_zero q4 q7 (@Tropic.Step.pow_even q4 q6 q7 1 rfl) q17)) :); have q24 := (fun
     (q5 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) q7 q8) => have q12 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q11 5 q8 17 rfl rfl) q5 :); have q15 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 5))) q12 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))) q14 :); have q16 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 _ _ q7 _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 6 _ 17 rfl rfl) q8 _
     (@Tropic.spot_intro q4 _ 5 q8 17 rfl rfl) q7 _ (@Tropic.spot_intro q4 _ 4 q7 17 rfl rfl) (@Tropic.Op.subRow q4 q7 q8))) _ q15 :); (Tropic.Lin.finish q4 q11 true q7 true (Tropic.Pack.spot (Nat.pow 17 4))
     (@Tropic.spot_intro q4 _ 4 q7 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))) q16 0 (@Tropic.checked q4 q11 _ 17 rfl rfl) q22 :) :); have q27 := (fun
     (q25 : Tropic.Good q4 false false q7) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q19) (Tropic.Step.cmp_z _ _ _ _ q20) (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 q6 q7 1 rfl) q25) :); have q30 := (fun
     (q2 : Tropic.Good q4 false false (d2 X Y)) => have q28 := (Tropic.Step.prod_right q4 (energy Z) (d2 X Y) q8 rfl q2 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24) q27 q28 :) :); have q34 := (fun
     (q31 : Tropic.Good q4 false false (energy Z)) => have q32 := (Tropic.Step.prod_left q4 (energy Z) (d2 X Y) q8 rfl q31 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24) q27 q32 :) :);
     have q35 := (Tropic.Mag.weak q4 q11 p p (energy Z) (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.spot_intro q4 q11 3 (energy Z) 17 rfl rfl) q9 (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.spot_intro q4 q11 1 q9 17 rfl rfl) k q34
     (Tropic.Mag.rootMark q4 p) :); have q36 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 1 q9 17 rfl rfl) _ _ (Tropic.spot_intro q4 q11 2 q6 17 rfl rfl) (Classical.byContradiction q19) (Tropic.Step.cmp_z _ _ _ _ q20)
     (Tropic.Mag.rootMark q4 p) :); have q37 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q36 2) _ q35 :); have q38 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q19) (Tropic.Step.cmp_z _ _ _ _ q20) :);
     have q39 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q4 q11 2 q6 17 rfl rfl) _ _ (Tropic.spot_intro q4 q11 4 q7 17 rfl rfl) _ (@Eq.refl (Scale.R G) q7) q38 :); have q40 := (Tropic.Mag.negUnit q4 q11 (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 2)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))) q39 :); have q41 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 4 q7 17 rfl rfl) _ _
     (Tropic.spot_intro q4 q11 5 q8 17 rfl rfl) (Classical.byContradiction q24) q27 (Tropic.Mag.twoMark q4 p) :); have q42 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q11 p _ (@Tropic.Mag.ofMul q4 q11 _ _ (Tropic.spot_intro q4 q11 3
     (energy Z) 17 rfl rfl) _ _ (@Tropic.spot_intro q4 q11 0 _ 17 rfl rfl) q8 _ (Tropic.spot_intro q4 q11 5 q8 17 rfl rfl) rfl (@Tropic.Step.cmp_link q4 _ q7 q8 (Classical.byContradiction q24) q27))) _ q41 :);
     have q43 := (Tropic.Mag.ofUnit q4 q11 p (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 2)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) q40 :);
     have q44 := (Tropic.Mag.plus _ _ _ _ q37 _ (Tropic.Mag.plus _ _ _ _ q43 _ q42) :); have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q11 0 (d2 X Y) 17 rfl rfl) _ _
     (Tropic.spot_intro q4 q11 1 q9 17 rfl rfl) q20 q30 _ q44 q45 :); (Tropic.Mag.finish _ _ q46 :)
   exact Classical.byContradiction q47)

theorem Near.pair (h : X ≈ᵣ[p] Y) (k : Z ≈ᵣ[p] W) (a : X.Mild p) (b : Z.Mild p) :
    X.pair Z =ₐ[p] Y.pair W :=
  (h.pair_l b).trans (k.pair_r (a.near h))

theorem Near.energy (h : X ≈ᵣ[p] Y) (a : X.Mild p) : X.energy =ₐ[p] Y.energy :=
  h.pair h a a

theorem Near.tr (h : X ≈ᵣ[p] Y) : X.tr =ₐ[p] Y.tr := by (set_option backward.isDefEq.respectTransparency false in
                                                         have q3 := @Scale.instIsStrictOrderedRingR G
                                                         let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
                                                         let q5 := (Ray.tr X - Ray.tr Y) ^ 2
                                                         let q6 := Tropic.Step.one q4
                                                         let q7 := Tropic.Op.sub q4 q5 (d2 X Y)
                                                         let q8 : (Tropic.Basis q4) := { base := 13, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => d2 X Y) fun h => q6) (Tropic.fork q4 2 (fun h => Ray.tr X - Ray.tr Y) (Tropic.fork q4 3
                                                           (fun h => q5) fun h => q7)) }
                                                         have q10 := @Iff.mp _ (Tropic.Good q4 true true q7) (Tropic.Op.leSub q4 q5 (d2 X Y)) (@tr_diff G κ C E X Y)
                                                         have q11 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (Tropic.spot_intro q4 q8 4 q7 13 rfl rfl) q10
                                                         have q17 := @Iff.mp _ (¬Tropic.Cmp q4 p q6 (d2 X Y)) (Iff.refl (¬Grow p 1 (d2 X Y))) h
                                                         have q26 := Tropic.Mag.ofOne q4 q8 (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.spot_intro q4 q8 1 q6 13 rfl rfl)
                                                         have q27 := Tropic.Mag.ofUnit q4 q8 p (Tropic.Pack.spot (Nat.pow 13 1)) q26
                                                         have q28 := Tropic.spot_intro q4 q8 2 (Ray.tr X - Ray.tr Y) 13 rfl rfl
                                                         have q37 := Tropic.checked q4 q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) 2))
                                                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 2)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))
                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))))) 13 rfl rfl
                                                         have q39 := fun (q1 : ¬AlmostEq p (Ray.tr X) (Ray.tr Y)) => have q16 := (fun (q15 : ¬Tropic.Cmp q4 p q6 (Ray.tr X - Ray.tr Y)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q15) :);
                                                           have q19 := (fun (q14 : Tropic.Good q4 true true q5) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q16) (Tropic.Step.cmp_z _ _ _ _ q17) (@Iff.mp _ _
                                                           (@Tropic.Step.pow_zero_link q4 _ q5 1 rfl) (@Tropic.Step.sign_zero q4 q5 (@Tropic.Step.pow_even q4 _ q5 1 rfl) q14)) :); have q21 := (fun (q2 : ¬Tropic.Cmp q4
                                                           (Tropic.Step.two q4) q5 (d2 X Y)) => have q9 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q8 0 (d2 X Y) 13 rfl rfl) q2 :); have q12 := (Tropic.Lin.plus _ _ _ _
                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q9 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) q11 :); have q13 := (Tropic.Lin.plus _ _ _ _ _
                                                           (@Tropic.Lin.ofZero q4 _ _ q5 _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 4 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 0 _ 13 rfl rfl) q5 _
                                                           (@Tropic.spot_intro q4 _ 3 q5 13 rfl rfl) (@Tropic.Op.subRow q4 q5 _))) _ q12 :); (Tropic.Lin.finish q4 q8 true q5 true (Tropic.Pack.spot (Nat.pow 13 3))
                                                           (@Tropic.spot_intro q4 _ 3 q5 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 0)))
                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 13 4))))) q13 0 (@Tropic.checked q4 q8 _ 13 rfl rfl) q19 :) :); have q24 := (fun (q22 : Tropic.Good q4 false false q5) => Tropic.Step.cmp_link _ _ _ _
                                                           (Classical.byContradiction q16) (Tropic.Step.cmp_z _ _ _ _ q17) (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 _ q5 1 rfl) q22) :); have q25 := (Tropic.Step.cmp_link _ _ _ _
                                                           (Classical.byContradiction q21) q24 :); have q29 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q8 1 q6 13 rfl rfl) _ _ q28 (Classical.byContradiction q16)
                                                           (Tropic.Step.cmp_z _ _ _ _ q17) (Tropic.Mag.rootMark q4 p) :); have q30 := (Tropic.Mag.plus _ _ _ _ q27 _ (Tropic.Mag.times _ _ _ _ q29 2) :);
                                                           have q31 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q16) (Tropic.Step.cmp_z _ _ _ _ q17) :); have q32 := (Tropic.Mag.ofPow _ _ _ _ q28 _ _
                                                           (Tropic.spot_intro q4 q8 3 q5 13 rfl rfl) _ (@Eq.refl (Scale.R G) q5) q31 :); have q33 := (Tropic.Mag.negUnit q4 q8 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                           (Nat.pow 13 2)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))) q32 :); have q34 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q8 3 q5 13 rfl rfl) _ _
                                                           (Tropic.spot_intro q4 q8 0 (d2 X Y) 13 rfl rfl) (Classical.byContradiction q21) q24 (Tropic.Mag.twoMark q4 p) :); have q35 := (Tropic.Mag.ofUnit q4 q8 p (Tropic.Pack.swap
                                                           (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 2)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) q33 :); have q36 := (Tropic.Mag.plus _ _ _ _ q30 _
                                                           (Tropic.Mag.plus _ _ _ _ q35 _ q34) :); have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q8 0 (d2 X Y) 13 rfl rfl) _ _
                                                           (Tropic.spot_intro q4 q8 1 q6 13 rfl rfl) q17 q25 _ q36 q37 :); (Tropic.Mag.finish _ _ q38 :)
                                                         exact Classical.byContradiction q39)

theorem Near.d2 (h : X ≈ᵣ[p] Y) (k : Z ≈ᵣ[p] W) (a : X.Mild p) (b : Z.Mild p) :
    X.d2 Z =ₐ[p] Y.d2 W := by
  rw [d2_formula,d2_formula]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Ray.energy X + Ray.energy Z
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q4 := 2 * Ray.pair X Z
   let q5 := q2 - q4
   let q6 := Ray.energy Y + Ray.energy W
   let q7 := 2 * Ray.pair Y W
   let q8 := q6 - q7
   have q10 := @Scale.instIsStrictOrderedRingR G
   let q11 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q10 }
   let q12 := Tropic.Step.two q11
   let q13 := q5 - q8
   let q14 := Ray.pair X Z - Ray.pair Y W
   let q15 := Tropic.Step.one q11
   let q16 := Ray.energy X - Ray.energy Y
   let q17 : (Tropic.Basis q11) := { base := 39, env := Tropic.fork q11 7 (Tropic.fork q11 3 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q14) fun h => q15) (Tropic.fork q11 2 (fun h => q13) fun h => Ray.energy X)) (Tropic.fork q11 5
                                       (Tropic.fork q11 4 (fun h => Ray.energy Z) fun h => q2) (Tropic.fork q11 6 (fun h => q4) fun h => Ray.pair X Z))) (Tropic.fork q11 11 (Tropic.fork q11 9 (Tropic.fork q11 8 (fun h => q5) fun h =>
     Ray.energy Y) (Tropic.fork q11 10 (fun h => Ray.energy W) fun h => q6)) (Tropic.fork q11 13 (Tropic.fork q11 12 (fun h => q7) fun h => Ray.pair Y W) (Tropic.fork q11 14 (fun h => q8) (Tropic.fork q11 15 (fun h => q16) fun h =>
     Ray.energy Z - Ray.energy W)))) }
   have q18 := Tropic.spot_intro q11 q17 3 (Ray.energy X) 39 rfl rfl
   have q19 := Tropic.spot_intro q11 q17 4 (Ray.energy Z) 39 rfl rfl
   have q20 := Tropic.Lin.radd _ _ _ _ q18 _ _ q19 _ _ (Tropic.spot_intro q11 q17 5 q2 39 rfl rfl) (@Eq.refl (Scale.R G) q2)
   have q21 := Tropic.spot_intro q11 q17 7 (Ray.pair X Z) 39 rfl rfl
   have q22 := Tropic.Op.scaleMul q11 2 (Ray.pair X Z) q4 1 2 rfl (Tropic.Op.castRow q11 2)
   have q23 := Tropic.Lin.rscale q11 q17 q4 (Tropic.Pack.spot (Nat.pow 39 6)) (Tropic.spot_intro q11 q17 6 q4 39 rfl rfl) (Ray.pair X Z) (Tropic.Pack.spot (Nat.pow 39 7)) q21 1 2 q22
   have q24 := Tropic.spot_intro q11 q17 9 (Ray.energy Y) 39 rfl rfl
   have q25 := Tropic.spot_intro q11 q17 10 (Ray.energy W) 39 rfl rfl
   have q26 := Tropic.Lin.radd _ _ _ _ q24 _ _ q25 _ _ (Tropic.spot_intro q11 q17 11 q6 39 rfl rfl) (@Eq.refl (Scale.R G) q6)
   have q27 := Tropic.Lin.rzNeg q11 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 9)) (Tropic.Pack.spot (Nat.pow 39 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 11)))) q26
   have q28 := Tropic.spot_intro q11 q17 13 (Ray.pair Y W) 39 rfl rfl
   have q29 := Tropic.Op.scaleMul q11 2 (Ray.pair Y W) q7 1 2 rfl (Tropic.Op.castRow q11 2)
   have q30 := Tropic.Lin.rscale q11 q17 q7 (Tropic.Pack.spot (Nat.pow 39 12)) (Tropic.spot_intro q11 q17 12 q7 39 rfl rfl) (Ray.pair Y W) (Tropic.Pack.spot (Nat.pow 39 13)) q28 1 2 q29
   have q31 := Tropic.Lin.rzNeg q11 q17 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 13)) 2))) q30
   have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q17 _ (@Tropic.Lin.radd q11 q17 q5 _ (@Tropic.spot_intro q11 q17 8 q5 39 rfl rfl) q4 _ (Tropic.spot_intro q11 q17 6 q4 39 rfl rfl) q2 _
     (Tropic.spot_intro q11 q17 5 q2 39 rfl rfl) (@Tropic.Op.subRow q11 q2 q4))) _ (Tropic.Lin.rzPlus _ _ _ q27 _ q31)
   have q33 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q20 _ q23) _ q32
   have q34 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q17 14 q8 39 rfl rfl) _ _ (Tropic.spot_intro q11 q17 12 q7 39 rfl rfl) _ _ (Tropic.spot_intro q11 q17 11 q6 39 rfl rfl) (Tropic.Op.subRow q11 q6 q7)
   have q35 := Tropic.Lin.rzPlus _ _ _ q34 _ (@Tropic.Lin.rzNeg q11 q17 _ (@Tropic.Lin.radd q11 q17 q13 _ (@Tropic.spot_intro q11 q17 2 q13 39 rfl rfl) q8 _ (Tropic.spot_intro q11 q17 14 q8 39 rfl rfl) q5 _
     (@Tropic.spot_intro q11 q17 8 q5 39 rfl rfl) (@Tropic.Op.subRow q11 q5 q8)))
   have q36 := Tropic.Op.subRow q11 (Ray.energy X) (Ray.energy Y)
   have q37 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q17 15 q16 39 rfl rfl) _ _ q24 _ _ q18 q36
   have q38 := Tropic.spot_intro q11 q17 16 (Ray.energy Z - Ray.energy W) 39 rfl rfl
   have q39 := Tropic.Op.subRow q11 (Ray.energy Z) (Ray.energy W)
   have q40 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q11 q17 _ (@Tropic.Lin.radd q11 q17 q14 _ (@Tropic.spot_intro q11 q17 0 q14 39 rfl rfl) _ _ q28 _ _ q21 (@Tropic.Op.subRow q11 _ _))) 2
   have q41 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q38 _ _ q25 _ _ q19 q39) _ q40
   have q42 := Tropic.Lin.rzPlus _ _ _ q35 _ (Tropic.Lin.rzPlus _ _ _ q37 _ q41)
   have q43 := Tropic.Lin.ofZero _ _ false q13 _ (Tropic.Lin.rzPlus _ _ _ q33 _ q42)
   have q47 := @Iff.mp _ (¬Tropic.Cmp q11 p q15 q14) (@Iff.refl _) (pair h k a b)
   have q49 := @Iff.mp _ (¬Tropic.Cmp q11 p q15 q16) (@Iff.refl _) (energy h a)
   have q52 := Tropic.checked q11 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2)))))) 39 rfl rfl
   have q68 := Tropic.checked q11 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2)))))) 39 rfl rfl
   have q70 := fun (q1 : ¬AlmostEq p q5 q8) => have q46 := (fun (q45 : ¬Tropic.Cmp q11 p q15 q13) => q1 (@Iff.mpr _ _ (@Iff.refl _) q45) :); have q48 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q46)
     (Tropic.Step.cmp_z _ _ _ _ q47) :); have q50 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q17 1 q15 39 rfl rfl) _ _ (Tropic.spot_intro q11 q17 2 q13 39 rfl rfl) (Classical.byContradiction q46) (Tropic.Step.cmp_z _ _ _ _ q47)
     (Tropic.Mag.rootMark q11 p) :); have q54 := (fun (q44 : Tropic.Cmp q11 q12 q13 q16) => have q51 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q17 2 q13 39 rfl rfl) _ _ (Tropic.spot_intro q11 q17 15 q16 39 rfl rfl) q44 q48
     (Tropic.Mag.twoMark q11 p) :); have q53 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q17 15 q16 39 rfl rfl) _ _ (Tropic.spot_intro q11 q17 1 q15 39 rfl rfl) q49 (Tropic.Step.cmp_link _ _ _ _ q44 q48) _
     (Tropic.Mag.plus _ _ _ _ q50 _ q51) q52 :); (Tropic.Mag.finish _ _ q53 :) :); have q55 := (Tropic.Lin.ofSmall q11 q17 false q13 true q16 (Tropic.Pack.spot (Nat.pow 39 15)) (Tropic.spot_intro q11 q17 15 q16 39 rfl rfl) q54 :);
     have q56 := (Tropic.Lin.plus _ _ _ _ _ q43 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 15))) q55 :); have q59 := (fun (q57 : Tropic.Cmp q11 q12 q13 (Ray.energy Z - Ray.energy W)) => Tropic.Mag.finish _ _
     (@Tropic.Mag.forceOut q11 q17 p p _ _ q38 q15 _ (Tropic.spot_intro q11 q17 1 q15 39 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@energy G κ C E Z W p k b)) (@Tropic.Step.cmp_link q11 q12 q13 _ q57 q48) _ (@Tropic.Mag.plus q11 q17 p _ q50 _
     (@Tropic.Mag.weak q11 q17 p q12 q13 _ (Tropic.spot_intro q11 q17 2 q13 39 rfl rfl) _ _ q38 q57 q48 (Tropic.Mag.twoMark q11 p))) (@Tropic.checked q11 q17 _ 39 rfl rfl)) :); have q60 := (Tropic.Lin.ofSmall q11 q17 false q13 true
     (Ray.energy Z - Ray.energy W) (Tropic.Pack.spot (Nat.pow 39 16)) q38 q59 :); have q65 := (fun (q9 : ¬Tropic.Cmp q11 q12 q13 q14) => have q61 := (Tropic.Lin.ofSmall q11 q17 false q13 false q14 (Tropic.Pack.spot (Nat.pow 39 0))
     (Tropic.spot_intro q11 q17 0 q14 39 rfl rfl) q9 :); have q62 := (Tropic.Lin.times q11 q17 false q13 (Tropic.Pack.spot (Nat.pow 39 0)) q61 2 :); have q63 := (Tropic.Lin.plus q11 q17 false q13 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 39 16))) q60 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 0)) 2) q62 :); (Tropic.Lin.finish q11 q17 false q13 true (Tropic.Pack.spot (Nat.pow 39 2)) (@Tropic.spot_intro q11 _ 2 q13 39 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 3)) (Tropic.Pack.spot (Nat.pow 39 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 5))))
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 7)) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 39 8)) (Tropic.Pack.spot (Nat.pow 39 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 9))
     (Tropic.Pack.spot (Nat.pow 39 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 11))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 39 13)) 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 14)) (Tropic.Pack.spot (Nat.pow 39 12))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 39 11)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.Pack.spot (Nat.pow 39 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 15)) (Tropic.Pack.spot (Nat.pow 39 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 16))
     (Tropic.Pack.spot (Nat.pow 39 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 4)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 0)) (Tropic.Pack.spot (Nat.pow 39 13)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7))))) 2))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 16))) (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 39 0)) 2))) (Tropic.Lin.plus _ _ _ _ _ q56 _ q63) 0 (@Tropic.checked q11 q17 _ 39 rfl rfl) q48 :) :); have q66 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q65) q48 :); have q67 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q11 q17 2 q13 39 rfl rfl) _ _ (Tropic.spot_intro q11 q17 0 q14 39 rfl rfl) (Classical.byContradiction q65) q48 (Tropic.Mag.twoMark q11 p) :); have q69 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q11 q17 0 q14 39 rfl rfl) _ _ (Tropic.spot_intro q11 q17 1 q15 39 rfl rfl) q47 q66 _ (Tropic.Mag.plus _ _ _ _ q50 _ q67) q68 :); (Tropic.Mag.finish _ _ q69 :)
   exact Classical.byContradiction q70)

variable (X Y) (a : ℝˢ) (m : G.Mod a)

@[simp] theorem scale_add : (X + Y).scale a m = X.scale a m + Y.scale a m := by
  (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Flag.scale (X.val w + Y.val w) a m = Flag.scale (X.val w) a m + Flag.scale (Y.val w) a m from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @id (∀ (w : NSA.Obj.El E.Ω), (scale (X + Y) a m).val w = (scale X a m + scale Y a m).val w) q0
      exact pilot_eq _ _ q1)); intro; exact Flag.scale_add ..

@[simp] theorem zero_scale : (0:E.Ray).scale a m = 0 := by
  (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), @Eq (Obj.Flag (E.V w)) (Flag.scale 0 a m) 0 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @id (∀ (w : NSA.Obj.El E.Ω), (scale 0 a m).val w = val 0 w) q0
      exact pilot_eq _ _ q1)); intro w
  exact Flag.zero_scale

theorem scale_pair : (X.scale a m).pair Y = max (G.res a) 0 * X.pair Y := by
  (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Flag.pair (Flag.scale (X.val w) a m) (Y.val w) = max (Scale.res G a) 0 * Flag.pair (X.val w) (Y.val w) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := Stat.mul (@stat_pair G κ C E X Y) (max (Scale.res G a) 0)
      have q2 := @id (∀ (w : NSA.Obj.El E.Ω), Flag.pair ((scale X a m).val w) (Y.val w) = max (Scale.res G a) 0 * Flag.pair (X.val w) (Y.val w)) q0
      exact Stat.same (@stat_pair G κ C E (scale X a m) Y) q1 q2)); intro; exact Flag.scale_pair ..

theorem scale_d2 :
    (X.scale a m).d2 (Y.scale a m) = max (G.res a) 0 ^ 2 * X.d2 Y := by
  (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Flag.d (Flag.scale (X.val w) a m) (Flag.scale (Y.val w) a m) ^ 2 = max (Scale.res G a) 0 ^ 2 * Flag.d (X.val w) (Y.val w) ^ 2 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @id (∀ (w : NSA.Obj.El E.Ω), Flag.d ((scale X a m).val w) ((scale Y a m).val w) ^ 2 = max (Scale.res G a) 0 ^ 2 * Flag.d (X.val w) (Y.val w) ^ 2) q0
      exact Stat.same (@stat_d2 G κ C E (scale X a m) (scale Y a m)) (@Stat.mul G κ C E _ _ (@stat_d2 G κ C E X Y) _) q1)); intro; rw [Flag.d_scale,mul_pow]

theorem scale_energy : (X.scale a m).energy = max (G.res a) 0 ^ 2 * X.energy := by
  simpa using X.scale_d2 0 a m

variable {X Y}

theorem Near.scale (h : X ≈ᵣ[p] Y) (b : G.res a ≼ₐ[p] 1) :
    X.scale a m ≈ᵣ[p] Y.scale a m := by (set_option backward.isDefEq.respectTransparency false in
                                         have q3 := @Scale.instIsStrictOrderedRingR G
                                         let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
                                         let q6 := Tropic.Step.two q4
                                         let q7 := Ray.d2 (Ray.scale X a m) (Ray.scale Y a m)
                                         let q8 := max (Scale.res G a) 0
                                         let q9 := Tropic.Step.zero q4
                                         let q10 := Tropic.Op.sub q4 q8 q9
                                         let q11 : (Tropic.Basis q4) := { base := 27, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Ray.d2 X Y) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q7)
                                                                            (Tropic.fork q4 3 (fun h => Scale.res G a) fun h => q8))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => q8 ^ 2) (Tropic.fork q4 6 (fun h => q8 ^ 2 * Ray.d2 X Y)
                                           fun h => q10)) (Tropic.fork q4 8 (fun h => Tropic.Op.sub q4 q7 (q8 ^ 2 * Ray.d2 X Y)) (Tropic.fork q4 9 (fun h => Tropic.Op.sub q4 q8 (Scale.res G a)) fun h => q9))) }
                                         have q12 := Tropic.spot_intro q4 q11 8 (Tropic.Op.sub q4 q7 (q8 ^ 2 * Ray.d2 X Y)) 27 rfl rfl
                                         have q13 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q7 _) (@scale_d2 G κ C E X Y a m))
                                         have q15 := Tropic.Lin.ofGood q4 q11 true q7 true (Tropic.Op.sub q4 q7 (q8 ^ 2 * Ray.d2 X Y)) (Tropic.Pack.spot (Nat.pow 27 8)) q12 q13
                                         have q21 := @Iff.mp _ (¬Tropic.Cmp q4 p (Tropic.Step.one q4) (Ray.d2 X Y)) (Iff.refl (¬Grow p 1 (Ray.d2 X Y))) h
                                         have q22 := @d2_nonneg G κ C E (Ray.scale X a m) (Ray.scale Y a m)
                                         have q30 := Tropic.spot_intro q4 q11 1 (Tropic.Step.one q4) 27 rfl rfl
                                         have q31 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q30)
                                         have q32 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ p _ q31) 2
                                         have q34 := Tropic.spot_intro q4 q11 3 (Scale.res G a) 27 rfl rfl
                                         have q36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q11 _ _ (@Tropic.spot_intro q4 q11 9 _ 27 rfl rfl) _ _ q34 q8 _ (@Tropic.spot_intro q4 q11 4 q8 27 rfl rfl) (@Tropic.Op.subRow q4 q8 _)) _
                                           (@Tropic.Lin.rzNeg q4 q11 _ (@Tropic.Lin.radd q4 q11 q10 _ (Tropic.spot_intro q4 q11 7 q10 27 rfl rfl) q9 _ (@Tropic.spot_intro q4 q11 10 q9 27 rfl rfl) q8 _
                                           (@Tropic.spot_intro q4 q11 4 q8 27 rfl rfl) (@Tropic.Op.subRow q4 q8 q9)))
                                         have q37 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) q9)
                                         have q38 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q4 q11 10 q9 27 rfl rfl) q37
                                         have q39 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q36) (Tropic.Pack.spot (Nat.pow 27 10)) q38
                                         have q42 := Tropic.Lin.ofZero _ _ false q8 _ (@Tropic.Lin.rzNeg q4 q11 _ (@Tropic.Lin.radd q4 q11 q10 _ (Tropic.spot_intro q4 q11 7 q10 27 rfl rfl) q9 _
                                           (Tropic.spot_intro q4 q11 10 q9 27 rfl rfl) q8 _ (Tropic.spot_intro q4 q11 4 q8 27 rfl rfl) (@Tropic.Op.subRow q4 q8 q9)))
                                         have q43 := Tropic.Lin.ofGood _ _ false q8 false _ _ (Tropic.spot_intro q4 q11 10 q9 27 rfl rfl) rfl
                                         have q70 := Tropic.spot_intro q4 q11 0 (Ray.d2 X Y) 27 rfl rfl
                                         have q71 := Tropic.checked q4 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 27 1))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3)))) 2) (Tropic.Pack.plus
                                           (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 4)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.swap
                                           (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))) 2)
                                           (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7)))) 2))))) 27 rfl rfl
                                         have q73 := fun (q1 : ¬Near p (Ray.scale X a m) (Ray.scale Y a m)) => have q20 := (fun (q19 : ¬Tropic.Cmp q4 p (Tropic.Step.one q4) q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q19) :); have q24 := (fun
                                           (q18 : Tropic.Good q4 true true q7) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q20) (Tropic.Step.cmp_z _ _ _ _ q21) (Tropic.Step.sign_zero q4 q7 q22 q18) :); have q26 := (fun
                                           (q5 : ¬Tropic.Cmp q4 q6 q7 (q8 ^ 2 * Ray.d2 X Y)) => have q14 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q4 q11 6 _ 27 rfl rfl) q5 :); have q16 := (Tropic.Lin.plus _ _ _ _
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))) q14 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))) q15 :); have q17 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 _ _ q7 _
                                           (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 8 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 6 _ 27 rfl rfl) q7 _ (@Tropic.spot_intro q4 _ 2 q7 27 rfl rfl)
                                           (@Tropic.Op.subRow q4 q7 _))) _ q16 :); (Tropic.Lin.finish q4 q11 true q7 true (Tropic.Pack.spot (Nat.pow 27 2)) (@Tropic.spot_intro q4 _ 2 q7 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))))) q17 0 (@Tropic.checked q4 q11 _ 27 rfl rfl) q24 :) :); have q27 := (Tropic.Step.cmp_link _ _ _ _
                                           (Classical.byContradiction q20) (Tropic.Step.cmp_z _ _ _ _ q21) :); have q29 := (fun (q2 : Tropic.Good q4 false false (Ray.d2 X Y)) => Tropic.Step.cmp_link _ _ _ _
                                           (Classical.byContradiction q26) q27 (@Tropic.Step.prod_right q4 _ _ _ rfl q2) :); have q33 := (Tropic.Mag.weak _ _ _ _ _ _ q30 _ _ (Tropic.spot_intro q4 q11 2 q7 27 rfl rfl)
                                           (Classical.byContradiction q20) (Tropic.Step.cmp_z _ _ _ _ q21) (Tropic.Mag.rootMark q4 p) :); have q48 := (fun (q46 : Tropic.Good q4 false false q8) => Tropic.Step.cmp_link _ _ _ _
                                           (Classical.byContradiction q26) q27 (@Tropic.Step.prod_left q4 _ _ _ rfl (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q4 q8 _ 1 rfl) q46)) :); have q50 := (fun (q41 : ¬Tropic.Cmp q4 q6 q8 q10) =>
                                           have q44 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q11 7 q10 27 rfl rfl) q41 :); have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 10)) q43
                                           (Tropic.Pack.spot (Nat.pow 27 7)) q44 :); (Tropic.Lin.finish q4 q11 false q8 false (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.spot_intro q4 q11 4 q8 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                           (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 7)))) (Tropic.Lin.plus _ _ _ _ _ q42 _ q45) 0 (@Tropic.checked q4 q11 _ 27 rfl rfl) q48 :) :); have q52 := (fun (q40 : ¬Tropic.Good q4 false false
                                           (Tropic.Op.sub q4 q8 (Scale.res G a))) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q50) q48 (Tropic.Op.maxComp q4 (Scale.res G a) q9 q40) :);
                                           have q53 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q52) :); have q54 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro q4 q11 9 _ 27 rfl rfl) q53 :); have q59 := (fun
                                           (q56 : Tropic.Good q4 true true q10) => have q57 := (Tropic.Step.sign_zero _ q10 (Tropic.Op.maxY q4 (Scale.res G a) q9) q56 :); (Tropic.Step.cmp_link _ _ _ _
                                           (Classical.byContradiction q50) q48 q57 :) :); have q61 := (fun (q35 : ¬Tropic.Promo q4 true q10 (Scale.res G a)) => have q55 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 27 3))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q34 q35) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) q54 :); (Tropic.Lin.finish q4 q11 true q10 true (Tropic.Pack.spot (Nat.pow 27 7))
                                           (Tropic.spot_intro q4 q11 7 q10 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot
                                           (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 10)))
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))))) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap
                                           (Tropic.Pack.spot (Nat.pow 27 9))))) (Tropic.Lin.plus _ _ _ _ _ q39 _ q55) 0 (@Tropic.checked q4 q11 _ 27 rfl rfl) q59 :) :); have q62 := (Tropic.Step.promo_cmp _ _ _ _
                                           (Classical.byContradiction q61) :); have q63 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q50) q48 :); have q64 := (Tropic.Mag.weak _ _ _ _ _ _ q34 _ _ q30 b
                                           (Tropic.Step.cmp_link _ q6 _ _ q62 q63) (Tropic.Mag.rootMark q4 p) :); have q65 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q64 2) _ (@Tropic.Mag.ofUnit q4 q11 p _
                                           (@Tropic.Mag.ofPow q4 q11 q8 _ (Tropic.spot_intro q4 q11 4 q8 27 rfl rfl) _ _ (@Tropic.spot_intro q4 q11 5 _ 27 rfl rfl) 2 rfl q48)) :); have q66 := (Tropic.Mag.plus _ _ _ _
                                           (Tropic.Mag.plus _ _ _ _ q32 _ q33) _ q65 :); have q67 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q11 p _ (@Tropic.Mag.ofMul q4 q11 _ _ (@Tropic.spot_intro q4 q11 5 _ 27 rfl rfl) _ _
                                           (@Tropic.spot_intro q4 q11 0 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q4 q11 6 _ 27 rfl rfl) rfl (@Tropic.Step.cmp_link q4 q6 q7 _ (Classical.byContradiction q26) q27))) _
                                           (@Tropic.Mag.weak q4 q11 p q6 q7 _ (Tropic.spot_intro q4 q11 2 q7 27 rfl rfl) _ _ (@Tropic.spot_intro q4 q11 6 _ 27 rfl rfl) (Classical.byContradiction q26) q27 (@Tropic.Mag.twoMark q4 p)) :);
                                           have q68 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q4 q11 p _ (@Tropic.Mag.weak q4 q11 p q6 q8 _ (Tropic.spot_intro q4 q11 4 q8 27 rfl rfl) q10 _ (Tropic.spot_intro q4 q11 7 q10 27 rfl rfl)
                                           (Classical.byContradiction q50) q48 (@Tropic.Mag.twoMark q4 p)) 2) _ (@Tropic.Mag.times q4 q11 p _ (@Tropic.Mag.weak q4 q11 p q6 q10 _ (Tropic.spot_intro q4 q11 7 q10 27 rfl rfl) _ _ q34 q62 q63
                                           (@Tropic.Mag.twoMark q4 p)) 2) :); have q69 := (Tropic.Mag.plus _ _ _ _ q66 _ (Tropic.Mag.plus _ _ _ _ q67 _ q68) :); have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _ q70 _ _ q30 q21 q29 _ q69 q71 :);
                                           (Tropic.Mag.finish _ _ q72 :)
                                         exact Classical.byContradiction q73)

theorem Mild.scale (h : X.Mild p) (b : G.res a ≼ₐ[p] 1) : (X.scale a m).Mild p := by
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @Scale.instIsStrictOrderedRingR G
   let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
   let q5 := Tropic.Step.one q4
   have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
   let q8 := energy (Ray.scale X a m)
   let q9 := max (Scale.res G a) 0
   let q10 := Tropic.Step.zero q4
   let q11 := Tropic.Op.sub q4 q9 q10
   let q12 : (Tropic.Basis q4) := { base := 27, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q8) (Tropic.fork q4 2 (fun h => energy X) (Tropic.fork q4 3 (fun h => Scale.res G a) fun h => q9)))
                                      (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => q9 ^ 2) (Tropic.fork q4 6 (fun h => q9 ^ 2 * energy X) fun h => q11)) (Tropic.fork q4 8 (fun h => Tropic.Op.sub q4 q8 (q9 ^ 2 * energy X)) (Tropic.fork q4 9
     (fun h => Tropic.Op.sub q4 q9 (Scale.res G a)) fun h => q10))) }
   have q13 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q12 0 q5 27 rfl rfl)
   have q14 := Tropic.Mag.ofUnit _ _ p _ (Tropic.Mag.negUnit _ _ _ q13)
   let q17 := Tropic.Step.two q4
   have q18 := Tropic.spot_intro q4 q12 8 (Tropic.Op.sub q4 q8 (q9 ^ 2 * energy X)) 27 rfl rfl
   have q19 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q8 _) (@scale_energy G κ C E X a m))
   have q21 := Tropic.Lin.ofGood q4 q12 true q8 true (Tropic.Op.sub q4 q8 (q9 ^ 2 * energy X)) (Tropic.Pack.spot (Nat.pow 27 8)) q18 q19
   have q33 := Tropic.spot_intro q4 q12 3 (Scale.res G a) 27 rfl rfl
   have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q12 _ _ (@Tropic.spot_intro q4 q12 9 _ 27 rfl rfl) _ _ q33 q9 _ (@Tropic.spot_intro q4 q12 4 q9 27 rfl rfl) (@Tropic.Op.subRow q4 q9 _)) _ (@Tropic.Lin.rzNeg q4 q12 _
     (@Tropic.Lin.radd q4 q12 q11 _ (Tropic.spot_intro q4 q12 7 q11 27 rfl rfl) q10 _ (@Tropic.spot_intro q4 q12 10 q10 27 rfl rfl) q9 _ (@Tropic.spot_intro q4 q12 4 q9 27 rfl rfl) (@Tropic.Op.subRow q4 q9 q10)))
   have q36 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) q10)
   have q37 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q4 q12 10 q10 27 rfl rfl) q36
   have q38 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q35) (Tropic.Pack.spot (Nat.pow 27 10)) q37
   have q41 := Tropic.Lin.ofZero _ _ false q9 _ (@Tropic.Lin.rzNeg q4 q12 _ (@Tropic.Lin.radd q4 q12 q11 _ (Tropic.spot_intro q4 q12 7 q11 27 rfl rfl) q10 _ (Tropic.spot_intro q4 q12 10 q10 27 rfl rfl) q9 _
     (Tropic.spot_intro q4 q12 4 q9 27 rfl rfl) (@Tropic.Op.subRow q4 q9 q10)))
   have q42 := Tropic.Lin.ofGood _ _ false q9 false _ _ (Tropic.spot_intro q4 q12 10 q10 27 rfl rfl) rfl
   have q68 := Tropic.checked q4 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 27 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 4)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))) 2) (Tropic.Pack.times
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7)))) 2))))) 27 rfl rfl
   have q70 := fun (q1 : ¬Mild p (Ray.scale X a m)) => have q26 := (fun (q24 : Tropic.Good q4 true true q8) => have q25 := (Tropic.Step.sign_zero q4 q8 (@energy_nonneg G κ C E (Ray.scale X a m)) q24 :);
     (Tropic.Step.cmp_z q4 p q8 q5 q1 q25 :) :); have q28 := (fun (q16 : ¬Tropic.Cmp q4 q17 q8 (q9 ^ 2 * energy X)) => have q20 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q4 q12 6 _ 27 rfl rfl) q16 :);
     have q22 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))) q20 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))) q21 :); have q23 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q12 _ q8 _
     (@Tropic.Lin.radd q4 q12 _ _ (@Tropic.spot_intro q4 q12 8 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q4 q12 6 _ 27 rfl rfl) q8 _ (Tropic.spot_intro q4 q12 1 q8 27 rfl rfl) (@Tropic.Op.subRow q4 q8 _))) _ q22 :);
     (Tropic.Lin.finish q4 q12 true q8 true (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.spot_intro q4 q12 1 q8 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot
     (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))))) q23 0
     (@Tropic.checked q4 q12 _ 27 rfl rfl) q26 :) :); have q30 := (fun (q15 : Tropic.Good q4 false false (energy X)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28) (Tropic.Step.cmp_z q4 p q8 q5 q1)
     (@Tropic.Step.prod_right q4 _ _ _ rfl q15) :); have q31 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q12 2 (energy X) 27 rfl rfl) _ _ (Tropic.spot_intro q4 q12 0 q5 27 rfl rfl) h q30 (Tropic.Mag.rootMark q4 p) :);
     have q32 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q14 2) _ q31 :); have q47 := (fun (q45 : Tropic.Good q4 false false q9) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28) (Tropic.Step.cmp_z q4 p q8 q5 q1)
     (@Tropic.Step.prod_left q4 _ _ _ rfl (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q4 q9 _ 1 rfl) q45)) :); have q49 := (fun (q40 : ¬Tropic.Cmp q4 q17 q9 q11) => have q43 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q4 q12 7 q11 27 rfl rfl) q40 :); have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 10)) q42 (Tropic.Pack.spot (Nat.pow 27 7)) q43 :); (Tropic.Lin.finish q4 q12 false q9 false (Tropic.Pack.spot
     (Nat.pow 27 4)) (Tropic.spot_intro q4 q12 4 q9 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 7)))) (Tropic.Lin.plus _ _ _ _ _ q41 _ q44) 0 (@Tropic.checked q4 q12 _ 27 rfl rfl) q47 :) :); have q51 := (fun
     (q39 : ¬Tropic.Good q4 false false (Tropic.Op.sub q4 q9 (Scale.res G a))) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q49) q47 (Tropic.Op.maxComp q4 (Scale.res G a) q10 q39) :); have q52 := (Tropic.Step.of_zero _ _ true
     (Classical.byContradiction q51) :); have q53 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _ (@Tropic.spot_intro q4 q12 9 _ 27 rfl rfl) q52 :); have q58 := (fun (q55 : Tropic.Good q4 true true q11) => have q56 := (Tropic.Step.sign_zero _ q11
     (Tropic.Op.maxY q4 (Scale.res G a) q10) q55 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q49) q47 q56 :) :); have q60 := (fun (q34 : ¬Tropic.Promo q4 true q11 (Scale.res G a)) => have q54 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q33 q34) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) q53 :); (Tropic.Lin.finish q4 q12 true q11 true (Tropic.Pack.spot (Nat.pow 27 7))
     (Tropic.spot_intro q4 q12 7 q11 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))))) (Tropic.Pack.spot
     (Nat.pow 27 10))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))))) (Tropic.Lin.plus _ _ _ _ _ q38 _ q54) 0 (@Tropic.checked q4 q12 _ 27 rfl rfl) q58 :) :);
     have q61 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q60) :); have q62 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q49) q47 :); have q63 := (Tropic.Mag.weak _ _ _ _ _ _ q33 _ _
     (Tropic.spot_intro q4 q12 0 q5 27 rfl rfl) b (Tropic.Step.cmp_link _ q17 _ _ q61 q62) (Tropic.Mag.rootMark q4 p) :); have q64 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q63 2) _ (@Tropic.Mag.ofUnit q4 q12 p _
     (@Tropic.Mag.ofPow q4 q12 q9 _ (Tropic.spot_intro q4 q12 4 q9 27 rfl rfl) _ _ (@Tropic.spot_intro q4 q12 5 _ 27 rfl rfl) 2 rfl q47)) :); have q65 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q12 p _ (@Tropic.Mag.ofMul q4 q12 _ _
     (@Tropic.spot_intro q4 q12 5 _ 27 rfl rfl) _ _ (Tropic.spot_intro q4 q12 2 (energy X) 27 rfl rfl) _ _ (@Tropic.spot_intro q4 q12 6 _ 27 rfl rfl) rfl (@Tropic.Step.cmp_link q4 q17 q8 _ (Classical.byContradiction q28)
     (Tropic.Step.cmp_z q4 p q8 q5 q1)))) _ (@Tropic.Mag.weak q4 q12 p q17 q8 _ (Tropic.spot_intro q4 q12 1 q8 27 rfl rfl) _ _ (@Tropic.spot_intro q4 q12 6 _ 27 rfl rfl) (Classical.byContradiction q28) (Tropic.Step.cmp_z q4 p q8 q5 q1)
     (@Tropic.Mag.twoMark q4 p)) :); have q66 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q4 q12 p _ (@Tropic.Mag.weak q4 q12 p q17 q9 _ (Tropic.spot_intro q4 q12 4 q9 27 rfl rfl) q11 _ (Tropic.spot_intro q4 q12 7 q11 27 rfl rfl)
     (Classical.byContradiction q49) q47 (@Tropic.Mag.twoMark q4 p)) 2) _ (@Tropic.Mag.times q4 q12 p _ (@Tropic.Mag.weak q4 q12 p q17 q11 _ (Tropic.spot_intro q4 q12 7 q11 27 rfl rfl) _ _ q33 q61 q62 (@Tropic.Mag.twoMark q4 p)) 2) :);
     have q67 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q32 _ q64) _ (Tropic.Mag.plus _ _ _ _ q65 _ q66) :); have q69 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q12 0 q5 27 rfl rfl) _ _
     (Tropic.spot_intro q4 q12 1 q8 27 rfl rfl) q1 q7 _ q67 q68 :); (Tropic.Mag.finish _ _ q69 :)
   exact Classical.byContradiction q70)

end Ray
