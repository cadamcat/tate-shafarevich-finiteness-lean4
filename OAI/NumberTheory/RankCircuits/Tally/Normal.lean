-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.RankCircuits.Tally.Core

/-!
# Local normalization of a summand

The default atomizer distributes products inside a sum into scalar linear
combinations of monomials; it doesn't aim at ring-normalization inside or
outside sums. This file implements just the polynomial expansion, producing
a rewrite over a fresh index variable (later closed up in `Atom`).
-/

public section
namespace OAI.NumberTheory.RankCircuits.Tally.Engine

namespace Rule

-- Product expansion rewrites as specialized to our common Field interface.
variable {K : Type*} [Field K]

theorem addL (x y z : K) : (x + y) * z = x * z + y * z := add_mul x y z
theorem addR (x y z : K) : z * (x + y) = z * x + z * y := mul_add z x y
theorem subL (x y z : K) : (x - y) * z = x * z - y * z := sub_mul x y z
theorem subR (x y z : K) : z * (x - y) = z * x - z * y := mul_sub z x y
theorem negL (x z : K) : (-x) * z = -(x * z) := neg_mul x z
theorem negR (x z : K) : z * (-x) = -(z * x) := mul_neg z x

theorem leftL (c x z : K) : (c * x) * z = c * (x * z) := mul_assoc c x z
theorem leftR (c x z : K) : z * (c * x) = c * (z * x) := mul_left_comm z c x
theorem rightL (c x z : K) : (x * c) * z = (x * z) * c := mul_right_comm x c z
theorem rightR (c x z : K) : z * (x * c) = (z * x) * c := (mul_assoc z x c).symm
theorem divL (c x z : K) : (x / c) * z = (x * z) / c := by
  simpa only [div_eq_mul_inv] using rightL c⁻¹ x z
theorem divR (c x z : K) : z * (x / c) = (z * x) / c := by
  simpa only [div_eq_mul_inv] using rightR c⁻¹ x z

theorem comm (x y : K) : x * y = y * x := mul_comm x y
theorem inverse (x y : K) : x / y = x * y⁻¹ := div_eq_mul_inv x y
theorem square (x : K) : x ^ 2 = x * x := pow_two x

end Rule

























end OAI.NumberTheory.RankCircuits.Tally.Engine
