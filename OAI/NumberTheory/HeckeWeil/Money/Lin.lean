-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.HeckeWeil.Money.Simplex
public import Mathlib.Data.Real.Basic

/-!
# Sparse Farkas proofs

A purse (binary tree) keeps a balance for each variable. We prove, for each
summand in an infeasibility certificate, that adding it to the purse
increases total balance. At least one increase is strict. The last purse
is by construction definitionally the first.
-/

@[expose] public section
namespace OAI.NumberTheory.HeckeWeil.Money
noncomputable section

def scale (k : ℕ) (x : ℝ) : ℝ := k * x

/-- Paying amount `x`, with weight `k`, can move the balance from `a` to `b`. -/
def Pay (k : ℕ) (a b x : ℝ) : Prop := b = a + scale k x

theorem payLeaf (m k : ℕ) (x : ℝ) : Pay k (scale m x) (scale (Nat.add m k) x) x := by
  change ↑(m + k) * x = (m : ℝ) * x + (k : ℝ) * x
  rw [Nat.cast_add, add_mul]

theorem payZero (k : ℕ) (a : ℝ) : Pay k a a 0 := by simp [Pay, scale]

theorem payLeft (k : ℕ) (a b c x : ℝ) (h : Pay k a b x) : Pay k (a + c) (b + c) x := by
  unfold Pay at *
  rw [h, add_right_comm]

theorem payRight (k : ℕ) (a b c x : ℝ) (h : Pay k a b x) : Pay k (c + a) (c + b) x := by
  unfold Pay at *
  rw [h, add_assoc]

theorem payPlus (k : ℕ) (a b c x y : ℝ) (h : Pay k a b x) (g : Pay k b c y) :
    Pay k a c (x + y) := by
  unfold Pay scale at *
  rw [g, h, mul_add, add_assoc]

theorem payNeg (k : ℕ) (a b x : ℝ) (h : Pay k b a x) : Pay k a b (-x) := by
  unfold Pay scale at *
  rw [h, mul_neg, add_neg_cancel_right]

theorem payScale (k l : ℕ) (a b x : ℝ) (h : Pay (Nat.mul k l) a b x) : Pay k a b (scale l x) := by
  change b = a + ↑(k * l) * x at h
  rw [Nat.cast_mul, mul_assoc] at h
  exact h

theorem payLe (k : ℕ) (a b c x y : ℝ) (h : Pay k b a x) (g : Pay k b c y) (p : x ≤ y) : a ≤ c := by
  unfold Pay scale at h g
  rw [h, g]
  exact add_le_add_right (mul_le_mul_of_nonneg_left p (Nat.cast_nonneg _)) _

theorem payLt (k : ℕ) (a b c x y : ℝ) (h : Pay k.succ b a x) (g : Pay k.succ b c y)
    (p : x < y) : a < c := by
  unfold Pay scale at h g
  rw [h, g]
  exact add_lt_add_right (mul_lt_mul_of_pos_left p (Nat.cast_pos.mpr (Nat.succ_pos _))) _

theorem stepLL (a b c : ℝ) : a ≤ b → b ≤ c → a ≤ c := le_trans
theorem stepLT (a b c : ℝ) : a ≤ b → b < c → a < c := lt_of_le_of_lt
theorem stepTL (a b c : ℝ) : a < b → b ≤ c → a < c := lt_of_lt_of_le
theorem stepTT (a b c : ℝ) : a < b → b < c → a < c := lt_trans

theorem weakenEq (x y : ℝ) : x = y → x ≤ y := le_of_eq
theorem flipEq (x y : ℝ) : x = y → y ≤ x := ge_of_eq
theorem crash (x : ℝ) : x < x → False := lt_irrefl x

end






























end OAI.NumberTheory.HeckeWeil.Money
