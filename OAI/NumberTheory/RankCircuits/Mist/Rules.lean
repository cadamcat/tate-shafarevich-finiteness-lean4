-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.Mist.Tactic

/-! A few trigger rules (casts, norms, variable powers). -/

public section

namespace OAI.NumberTheory.RankCircuits.Mist

open Real (log)

lemma powFacts (x : ℝ) (n : ℕ) :
    (x ^ n = 0 ↔ x = 0 ∧ n ≠ 0) ∧
    (0 ≤ x → 0 ≤ x^n) ∧
    (n = 0 → x^n = 1) ∧
    log (x ^ n) = n * log x :=
  ⟨pow_eq_zero_iff', fun h => pow_nonneg h _, by simp +contextual, Real.log_pow ..⟩

lemma normNonneg {E : Type*} [SeminormedAddCommGroup E] (x : E) : 0 ≤ ‖x‖ := norm_nonneg _

section Nat

variable (x y : ℕ)

lemma nnonneg : 0 ≤ (x : ℝ) := Nat.cast_nonneg _
lemma nadd : ((x+y : ℕ):ℝ) = x+y := Nat.cast_add _ _
lemma nmul : ((x*y : ℕ):ℝ) = x*y := Nat.cast_mul _ _
lemma npow : ((x^y : ℕ):ℝ) = (x:ℝ)^y := Nat.cast_pow _ _

end Nat

section Int

variable (x y : ℤ)

lemma inat (n : ℕ) : ((n:ℤ) : ℝ) = (n:ℝ) := Int.cast_natCast _
lemma inum (n : ℕ) : ((OfNat.ofNat n:ℤ) : ℝ) = (n:ℝ) := Int.cast_natCast _
lemma iadd : ((x+y : ℤ):ℝ) = x+y := Int.cast_add _ _
lemma imul : ((x*y : ℤ):ℝ) = x*y := Int.cast_mul _ _
lemma ipow (n : ℕ) : ((x^n : ℤ):ℝ) = (x:ℝ)^n := Int.cast_pow _ _
lemma ineg : ((-x : ℤ):ℝ) = -(x:ℝ) := Int.cast_neg _
lemma isub : ((x-y : ℤ):ℝ) = x-y := Int.cast_sub _ _

end Int

end OAI.NumberTheory.RankCircuits.Mist
