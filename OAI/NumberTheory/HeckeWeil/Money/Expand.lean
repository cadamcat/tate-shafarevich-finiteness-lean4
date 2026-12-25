-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.HeckeWeil.Money.Lift

/-!
# Product expansion

A small bounded saturation under rewriting products by (possibly
conditional) equations. Each equation template has a "head" term.
When we see a monomial divisible by that head, we can multiply the
equation by the cofactor and add it to the theory for LP search.
Works uniformly with e.g. distributing `(x+y)*z`, canceling
in `x*a*a⁻¹` or expanding the log in `r*log (a*b)`.

We only track monomials up to proportionality this way. Because scalar
multiplications are handled separately in the LP, expanding one monomial
normally takes care of all proportional occurrences.
-/

public section
namespace OAI.NumberTheory.HeckeWeil.Money.Expand

theorem cancelP (x y : ℝ) (p : x * x⁻¹ = y) (h : 0 < x) : y = 1 := by
  rw [← p, mul_inv_cancel₀ h.ne']

theorem cancelN (x y : ℝ) (p : x * x⁻¹ = y) (h : x < 0) : y = 1 := by
  rw [← p, mul_inv_cancel₀ h.ne]

theorem imul (x y z : ℝ) (p : x⁻¹ * y⁻¹ = z) : (x * y)⁻¹ = z := by rw [← p, mul_inv]

theorem ipow (x : ℝ) (n : ℕ) (z : ℝ) (p : (x⁻¹) ^ n = z) : (x ^ n)⁻¹ = z :=
  (inv_pow _ _).symm.trans p

theorem pp (x : ℝ) (n : ℕ) (z : ℝ) (p : x ^ n * x = z) : x ^ n.succ = z :=
  (pow_succ x n).trans p














end OAI.NumberTheory.HeckeWeil.Money.Expand
