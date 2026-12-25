-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.HeckeWeil.Money.Products

/-!
# Lifting

Transport linear rules by multiplication. Used for distributivity,
propagating equalities through products, and some nonlinear positivity.
-/

public section
namespace OAI.NumberTheory.HeckeWeil.Money.Lift

theorem plus (m a b x y : ℝ) (p : m * a = x) (q : m * b = y) : m * (a + b) = x + y := by
  rw [mul_add, p, q]

theorem neg (m a x : ℝ) (p : m * a = x) : m * (-a) = -x := by rw [mul_neg, p]

theorem times (m : ℝ) (k : ℕ) (a x : ℝ) (p : m * a = x) :
    m * (scale k a) = scale k x := by
  unfold scale
  rw [mul_left_comm, p]

section
variable (m a b x y : ℝ) (p : m * a = x) (q : m * b = y)
include p q

theorem equal : a = b → x = y := by subst x y; rintro rfl; rfl

theorem le : a ≤ b → 0 ≤ m → x ≤ y := by
  subst x y
  exact fun h hm => mul_le_mul_of_nonneg_left h hm

theorem le' : a ≤ b → m ≤ 0 → y ≤ x := by
  subst x y
  exact fun h hm => mul_le_mul_of_nonpos_left h hm

theorem lt : a < b → 0 < m → x < y := by
  subst x y
  exact fun h hm => mul_lt_mul_of_pos_left h hm

theorem lt' : a < b → m < 0 → y < x := by
  subst x y
  exact fun h hm => mul_lt_mul_of_neg_left h hm

end






end OAI.NumberTheory.HeckeWeil.Money.Lift
