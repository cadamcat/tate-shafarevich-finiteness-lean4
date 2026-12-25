-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import OAI.NumberTheory.HeckeWeil.Money

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open Filter

/-- We let `t` get arbitrarily large; the explicit lower bound is
just to make routine absorptions of constants automatic. -/
structure Param where
  t : ℕ
  t_big : Real.exp 1e100 ≤ t


def large : Filter Param := comap Param.t atTop

namespace Param

def a : ℕ := 200
def A : ℕ := 2000
def C : ℕ := 20000000
def B : ℕ := 200000000

/-- To keep huge natural number powers opaque. -/
@[irreducible]
def pow2Aux : (n : ℕ) → { x : ℕ // x = 2 ^ n } := Classical.choice ⟨fun _ => ⟨_, rfl⟩⟩

def r (u : Param) : ℕ := pow2Aux u.t

theorem r_eq (u : Param) : u.r = 2 ^ u.t := (pow2Aux _).2

def X (u : Param) : ℝ := u.r

def P (u : Param) : ℝ := u.X ^ 100

def h (u : Param) : ℝ := Real.log u.X

def L (u : Param) : ℝ := u.h * 100

variable (u : Param)

theorem t_pos : 0 < u.t := by (set_option backward.isDefEq.respectTransparency false in
                               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                               have q3 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
                                 (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                 (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                               have q4 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q3
                               have q5 := HeckeWeil.Money.NormLemma.tr _ _ _ q4 (@HeckeWeil.Money.NormLemma.ti1' _)
                               have q6 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q5
                               have q7 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q6) (HeckeWeil.Money.NormLemma.rr (Nat.cast u.t))
                               have q8 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) (HeckeWeil.Money.Translate.yes _ _ q7 (t_big u))
                               have q9 := HeckeWeil.Money.Translate.n_lt _ _ _ _ HeckeWeil.Money.Translate.nzero (HeckeWeil.Money.NormLemma.rr (Nat.cast u.t))
                               have q11 := fun (q1 : ¬0 < u.t) => have q10 := (HeckeWeil.Money.refuteLt _ _ (HeckeWeil.Money.Translate.no _ _ q9 q1) :); (HeckeWeil.Money.badPair _ _ q8 q10 :)
                               exact Classical.byContradiction q11)

theorem r_pos : 0 < u.r := by rw [r_eq]; exact Nat.two_pow_pos _

instance : NeZero u.r := ⟨u.r_pos.ne'⟩

def D (u : Param) : ℕ := pow2Aux ((100 * B) * u.t)

theorem D_dyadic : u.D = 2 ^ ((100 * B) * u.t) := (pow2Aux _).2

/-- NB the RHS is a high power in ℕ; prefer `D_dyadic` or `D_real`
to avoid unification hazards. -/
theorem D_eq : u.D = u.r ^ (100 * B) := by
  rw [r_eq, ← pow_mul, D_dyadic]
  exact congrArg _ (Nat.mul_comm ..)

theorem D_real : (u.D : ℝ) = u.X ^ ((100 * B) : ℕ) := by
  rw [D_eq, Nat.cast_pow]
  rfl

theorem D_pos : 0 < u.D := by rw [D_dyadic]; exact Nat.two_pow_pos _

instance : NeZero u.D := ⟨u.D_pos.ne'⟩

def d (u : Param) : ℕ := pow2Aux (10000 * u.t)

theorem d_dyadic : u.d = 2 ^ (10000 * u.t) := (pow2Aux _).2

/-- NB the RHS is a high power in ℕ; prefer `d_dyadic` or `d_real`
to avoid unification hazards. -/
theorem d_eq : u.d = u.r ^ 10000 := by
  rw [r_eq, ← pow_mul, d_dyadic]
  exact congrArg _ (Nat.mul_comm ..)

theorem d_real : (u.d : ℝ) = u.X ^ (10000 : ℕ) := by
  rw [d_eq, Nat.cast_pow]
  rfl

theorem d_pos : 0 < u.d := by rw [d_dyadic]; exact Nat.two_pow_pos _

instance : NeZero u.d := ⟨u.d_pos.ne'⟩

def W (u : Param) : ℕ := pow2Aux (6000100 * u.t)

theorem W_dyadic : u.W = 2 ^ (6000100 * u.t) := (pow2Aux _).2

/-- NB the RHS is a high power in ℕ; prefer `W_dyadic` or `W_real`
to avoid unification hazards. -/
theorem W_eq : u.W = u.r ^ 6000100 := by
  rw [r_eq, ← pow_mul, W_dyadic]
  exact congrArg _ (Nat.mul_comm ..)

theorem W_real : (u.W : ℝ) = u.X ^ (6000100 : ℕ) := by
  rw [W_eq, Nat.cast_pow]
  rfl

theorem W_pos : 0 < u.W := by rw [W_dyadic]; exact Nat.two_pow_pos _

instance : NeZero u.W := ⟨u.W_pos.ne'⟩

abbrev Γ (u : Param) := ZMod u.D × ZMod u.D

abbrev Box (u : Param) := Fin u.d → Fin u.W

theorem card_Γ : Nat.card u.Γ = u.D ^ 2 := by
  rw [Γ, Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card, pow_two]

def g (u : Param) : ℝ := Real.log (Nat.card u.Γ)

theorem g_eq : u.g = (200 * (B : ℝ)) * u.h := by
  rw [g, card_Γ, Nat.cast_pow, D_real, Real.log_pow, Real.log_pow, h]
  push_cast
  ring

theorem X_pos : 0 < u.X := by unfold X; exact_mod_cast u.r_pos

theorem P_pos : 0 < u.P := pow_pos u.X_pos _

theorem h_pos : 0 < u.h := by (set_option backward.isDefEq.respectTransparency false in
                               let q2 : ℝ := Nat.cast u.t
                               have q3 := HeckeWeil.Money.NormLemma.ticomm q2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                               have q4 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                               have q5 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpLog _ _ _ q3 q4)
                               have q6 := HeckeWeil.Money.payLeaf 0 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q2)
                               have q7 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale (nat_lit 1) (Real.log (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0) ^ q2)) :) _ q6
                               have q8 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log (Nat.cast (r u)))) _ q7
                               have q9 := HeckeWeil.Money.payLeaf 1 1 (Real.log (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0) ^ q2) :)
                               have q10 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q2)) _ q9
                               have q11 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log (Nat.cast (r u)))) _ q10
                               have q13 := HeckeWeil.Money.DB.rpPos _ q2 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                               have q14 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q2)
                               have q15 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) q14
                               have q16 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) q15
                               have q17 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast (r u))) q16
                               have q18 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.Translate.yes _ _ q17 (r_eq u))
                               have q19 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ _ _ q10) (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 1 _)) (HeckeWeil.Money.DB.logPosLe _ _ q13 q18)
                               have q28 := fun (q20 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q21 : HeckeWeil.Money.scale 10000 (Real.log
                                 (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q23 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                 (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q20 :);
                                 have q24 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _)))
                                 (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) q21 :); have q27 := (fun (q22 : Real.log
                                 (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q25 := (HeckeWeil.Money.stepTL _ _ _ q24 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                                 (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q22) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q23 q25) :) :); (HeckeWeil.Money.refuteLe _ _ q27 :)
                               have q29 := HeckeWeil.Money.protectCut _ q28 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                               have q30 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                               have q31 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
                                 (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                 (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                               have q32 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q31
                               have q33 := HeckeWeil.Money.NormLemma.tr _ _ _ q32 (@HeckeWeil.Money.NormLemma.ti1' _)
                               have q34 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q33
                               have q35 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q34) (HeckeWeil.Money.NormLemma.rr q2)
                               have q36 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) (HeckeWeil.Money.Translate.yes _ _ q35 (t_big u))
                               have q37 := HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 1 _) q8 (HeckeWeil.Money.DB.mulPP _ _ q29 q36)
                               have q39 := fun (q1 : ¬0 < h u) => have q12 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q8 q11 q5) (@HeckeWeil.Money.payLe 1 _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ _ _
                                 (@HeckeWeil.Money.payLeaf 0 1 _)) (@HeckeWeil.Money.payZero 1 _) (@HeckeWeil.Money.refuteLt _ _ q1)) :); have q38 := (HeckeWeil.Money.stepLT _ _ _ q12 (HeckeWeil.Money.stepLT _ _ _ q19 q37) :);
                                 (HeckeWeil.Money.crash _ q38 :)
                               exact Classical.byContradiction q39)

theorem L_pos : 0 < u.L := mul_pos u.h_pos (by norm_num)

theorem g_pos : 0 < u.g := by (set_option backward.isDefEq.respectTransparency false in
                               let q2 := Real.log (Nat.cast (r u))
                               let q3 := HeckeWeil.Money.scale 0 q2
                               let q4 := HeckeWeil.Money.scale 1 (g u) + q3
                               let q5 := HeckeWeil.Money.NormLemma.qp 39999999999 0 * q2
                               let q6 := HeckeWeil.Money.scale 1 q5
                               let q7 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t
                               let q8 := Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.t))
                               let q9 := HeckeWeil.Money.scale (nat_lit 40000000000) q8
                               let q10 := HeckeWeil.Money.scale (nat_lit 40000000000) q7 + q9
                               let q11 := q6 + q10
                               let q12 := q4 + q11
                               let q13 := HeckeWeil.Money.scale 1 (g u) + HeckeWeil.Money.scale 40000000000 q2
                               have q14 := HeckeWeil.Money.payScale 1 40000000000 q12 (q13 + q11) q2 (@HeckeWeil.Money.payLeft 40000000000 _ _ _ _ (@HeckeWeil.Money.payRight 40000000000 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 40000000000 _)))
                               have q15 := HeckeWeil.Money.payScale 1 1 q12 (q4 + (HeckeWeil.Money.scale 2 q5 + q10)) q5 (@HeckeWeil.Money.payRight 1 q11 _ q4 q5 (@HeckeWeil.Money.payLeft 1 q6 _ q10 q5 (@HeckeWeil.Money.payLeaf 1 1 q5)))
                               have q16 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulScale 39999999999 0 q2)
                               have q17 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 199) (HeckeWeil.Money.NormLemma.qp_nat 199999999)
                               have q18 := HeckeWeil.Money.NormLemma.qp_mul 199 0 199999999 0 39999999999 0 rfl
                               have q19 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q17 q18) (HeckeWeil.Money.NormLemma.rr q2)
                               have q20 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 198)
                               have q21 := HeckeWeil.Money.Translate.r_eq _ (200 * Nat.cast B * h u) _ _ (HeckeWeil.Money.NormLemma.rr (g u)) q19
                               have q22 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.Translate.yes _ _ q21 (g_eq u))
                               have q23 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 q11 _ q4 q5 (@HeckeWeil.Money.payLeft 1 q6 _ q10 q5 (@HeckeWeil.Money.payLeaf 1 1 q5))) (@HeckeWeil.Money.payLeft 1 q4 _ q11 _
                                 (@HeckeWeil.Money.payLeft 1 _ _ q3 _ (@HeckeWeil.Money.payLeaf 1 1 _))) q22
                               have q24 := HeckeWeil.Money.payLeft _ _ _ q9 _ (HeckeWeil.Money.payLeaf 0 40000000000 q7)
                               let q25 := HeckeWeil.Money.scale 2 (g u) + q3
                               have q26 := HeckeWeil.Money.payRight _ _ _ q25 _ (HeckeWeil.Money.payRight _ _ _ q6 _ q24)
                               have q27 := HeckeWeil.Money.payLeaf 40000000000 40000000000 q8
                               let q28 := HeckeWeil.Money.scale 0 q7
                               have q29 := HeckeWeil.Money.payRight _ _ _ q6 _ (HeckeWeil.Money.payRight _ _ _ q28 _ q27)
                               have q30 := HeckeWeil.Money.NormLemma.ticomm (Nat.cast u.t) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                               have q31 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                               have q32 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpLog _ _ _ q30 q31)
                               have q33 := HeckeWeil.Money.payLe _ _ _ _ _ _ q26 (HeckeWeil.Money.payRight _ _ _ q25 _ q29) q32
                               have q34 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q14 q15 q16) (HeckeWeil.Money.stepLL _ _ _ q23 q33)
                               have q35 := HeckeWeil.Money.payLeft _ _ _ q3 _ (HeckeWeil.Money.payLeaf 1 1 (g u))
                               let q36 := q6 + (q28 + HeckeWeil.Money.scale (nat_lit 80000000000) q8)
                               have q38 := HeckeWeil.Money.DB.rpPos _ (Nat.cast u.t) (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                               have q39 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr (Nat.cast u.t))
                               have q40 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) q39
                               have q41 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) q40
                               have q42 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast (r u))) q41
                               have q43 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.Translate.yes _ _ q42 (r_eq u))
                               have q44 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 40000000000 _ q36 q4 q8 q29) (@HeckeWeil.Money.payLeft 40000000000 q4 q13 _ q2 (@HeckeWeil.Money.payRight 40000000000 q3 _ _ q2
                                 (@HeckeWeil.Money.payLeaf 0 40000000000 q2))) (HeckeWeil.Money.DB.logPosLe _ _ q38 q43)
                               have q53 := fun (q45 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q46 : HeckeWeil.Money.scale 10000 (Real.log
                                 (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q48 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                 (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q45 :);
                                 have q49 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _)))
                                 (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) q46 :); have q52 := (fun (q47 : Real.log
                                 (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q50 := (HeckeWeil.Money.stepTL _ _ _ q49 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                                 (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q47) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q48 q50) :) :); (HeckeWeil.Money.refuteLe _ _ q52 :)
                               have q54 := HeckeWeil.Money.protectCut _ q53 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                               have q55 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                               have q56 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
                                 (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                 (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                               have q57 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q56
                               have q58 := HeckeWeil.Money.NormLemma.tr _ _ _ q57 (@HeckeWeil.Money.NormLemma.ti1' _)
                               have q59 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q58
                               have q60 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q59) (HeckeWeil.Money.NormLemma.rr (Nat.cast u.t))
                               have q61 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) (HeckeWeil.Money.Translate.yes _ _ q60 (t_big u))
                               have q62 := HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 40000000000 _) (@HeckeWeil.Money.payRight 40000000000 _ q11 q13 q7 (HeckeWeil.Money.payRight _ _ _ q6 _ q24))
                                 (HeckeWeil.Money.DB.mulPP _ _ q54 q61)
                               have q65 := fun (q1 : ¬0 < g u) => have q37 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q36 _ q35) (HeckeWeil.Money.payZero 1 (q4 + q36)) (HeckeWeil.Money.refuteLt _ _ q1) :);
                                 have q63 := (HeckeWeil.Money.stepLT _ _ _ q37 (HeckeWeil.Money.stepLT _ _ _ q44 q62) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q34 q63) :)
                               exact Classical.byContradiction q65)

theorem tendsto_t : Tendsto t large atTop := tendsto_comap

theorem tendsto_r : Tendsto r large atTop := by
  rw [show r = (fun n : ℕ => 2 ^ n) ∘ t from funext r_eq]
  exact (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))).comp tendsto_t

theorem tendsto_X : Tendsto X large atTop := tendsto_natCast_atTop_atTop.comp tendsto_r

theorem tendsto_h : Tendsto h large atTop := Real.tendsto_log_atTop.comp tendsto_X

theorem tendsto_P : Tendsto P large atTop :=
  (tendsto_pow_atTop (by decide : 100 ≠ 0)).comp tendsto_X

theorem tendsto_L : Tendsto L large atTop :=
  tendsto_h.atTop_mul_const' (by norm_num)

end Param

variable {u : Param}

def IsEdge (e : Fin u.d → ℤ) : Prop := (∀ i, |e i| ≤ 1) ∧ e ≠ 0

def tag (q : Fin u.d → u.Γ) (e : Fin u.d → ℤ) (x : u.Box) (z : u.Γ) (b : Fin u.r) : u.Γ :=
  (∑ i, ((x i : ℤ) + b * e i) • q i) + z

def horiz (q : Fin u.d → u.Γ) (x : u.Box) : u.Γ := ∑ i, (x i : ℤ) • q i

end OAI.NumberTheory.ShaFiniteness
