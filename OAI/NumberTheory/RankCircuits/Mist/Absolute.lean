-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.Mist.Rules
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.Algebra.Order.AbsoluteValue.Basic

/-! Mist trigger rules for `v x`, where `v` is an absolute value on a field. -/

public section

namespace OAI.NumberTheory.RankCircuits.Mist

variable {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (x y : K)

class Ultra : Prop where
  na : IsNonarchimedean v

namespace Abs

lemma basic : 0 ≤ v x ∧ (v x = 0 ↔ x = 0) :=
  ⟨v.nonneg _, v.eq_zero⟩
lemma zero : v 0 = 0 := map_zero _
lemma one : v 1 = 1 := map_one _
lemma neg : v (-x) = v x := v.map_neg _
lemma mul : v (x*y) = v x * v y := map_mul _ _ _
lemma div : v (x/y) = v x / v y := map_div₀ _ _ _
lemma inv : v x⁻¹ = (v x)⁻¹ := map_inv₀ _ _
lemma pow (n : ℕ) : v (x^n) = v x ^ n := map_pow _ _ _
lemma zpow (n : ℤ) : v (x^n) = v x ^ n := map_zpow₀ _ _ _

end Abs

namespace Ultra

variable [Ultra v]

lemma nat (n : ℕ) : v (n:K) ≤ 1 := na.apply_natCast_le_one
lemma int (n : ℤ) : v (n:K) ≤ 1 := na.apply_intCast_le_one
lemma num (n : ℕ) [Nat.AtLeastTwo n] : v (OfNat.ofNat n) ≤ 1 :=
  nat v n

lemma add :
    (v (x+y) ≤ v x ∨ v y = v (x+y)) ∧
    (v y ≤ v (x+y) ∨ v x = v y) ∧
    (v x ≤ v y ∨ v (x+y) = v x) := by
  rcases eq_or_ne (v x) (v y) with h | h
  · exact ⟨.inl ((na x y).trans (by rw [h]; exact max_le le_rfl le_rfl)),.inr h,.inl h.le⟩
  · rw [IsNonarchimedean.add_eq_max_of_ne' _ na (fun a => (v.map_neg a).symm) h]
    rcases le_total (v x) (v y) with e|e
    · rw [max_eq_right e]
      exact ⟨.inr rfl,.inl le_rfl,.inl e⟩
    · rw [max_eq_left e]
      exact ⟨.inl le_rfl,.inl e,.inr rfl⟩

lemma sub :
    (v (x-y) ≤ v x ∨ v y = v (x-y)) ∧
    (v y ≤ v (x-y) ∨ v x = v y) ∧
    (v x ≤ v y ∨ v (x-y) = v x) := by
  simpa only [sub_eq_add_neg,v.map_neg] using add v x (-y)

end Ultra
end OAI.NumberTheory.RankCircuits.Mist
