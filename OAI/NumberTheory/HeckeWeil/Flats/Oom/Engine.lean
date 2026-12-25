-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.HeckeWeil.Flats.Oom.Forward
public import OAI.NumberTheory.HeckeWeil.Flats.Oom.Template

/-!
# `oom`: Building the linear relaxation

Two levels L (log) and V (value) on nat expressions. Variables by syntax and level.
Start with some clauses to refute (like L x < L y, from the negation of a goal).
This creates "demands" for bounds (lower on L x, upper on L y). For each
demand add clauses:

* structural laws for the nat expression (using Arithmetic),
* comparison edges from hints (Rules and Peak).

Iterate to closure: new demands on the variables used in the new clauses (apart
from the demand variable), according to coefficient sign.

Special cases of note:

* Rules for L (clog x) based on syntax and hints on x.
  (For V (clog x) instead we can just go to L x.)
* `Binary` recognition gives improved lower bound on L of a quotient.

The clauses get passed to a solver (Forward and/or FM).
-/

public section

namespace OAI.NumberTheory.HeckeWeil.Flats.Oom

namespace C
local notation "c" => Nat.clog 2

theorem add (x y : ℕ) : c (x + y) ≤ max (c x) (c y) + 1 := by
  apply (Nat.clog_le_iff_le_pow (by decide)).2
  have a := (Nat.clog_le_iff_le_pow (by decide)).1 (le_max_left (c x) (c y))
  have b := (Nat.clog_le_iff_le_pow (by decide)).1 (le_max_right (c x) (c y))
  rw [pow_succ]
  omega

theorem addL (x y : ℕ) : c x ≤ c (x + y) := Nat.clog_monotone _ (by omega)
theorem addR (x y : ℕ) : c y ≤ c (x + y) := Nat.clog_monotone _ (by omega)

theorem mul (x y : ℕ) : c (x * y) ≤ c x + c y := by
  apply (Nat.clog_le_iff_le_pow (by decide)).2
  rw [pow_add]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) x) (Nat.le_pow_clog (by decide) y)

theorem pow (x y : ℕ) : c (x ^ y) ≤ c x * y := by
  apply (Nat.clog_le_iff_le_pow (by decide)).2
  rw [pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) x) _

theorem two (x : ℕ) : c (2 ^ x) = x := Nat.clog_pow _ _ (by decide)

theorem sub (x y : ℕ) : c (x - y) ≤ c x := Nat.clog_monotone _ (by omega)
theorem div (x y : ℕ) : c (x / y) ≤ c x := Nat.clog_monotone _ (Nat.div_le_self ..)

theorem mini (x y : ℕ) : c (min x y) = min (c x) (c y) :=
  (Nat.clog_monotone _).map_min
theorem maxi (x y : ℕ) : c (max x y) = max (c x) (c y) :=
  (Nat.clog_monotone _).map_max

theorem self (x : ℕ) : c x ≤ x :=
  (Nat.clog_le_iff_le_pow (by decide)).2 (Nat.lt_two_pow_self.le)

theorem num (x y : ℕ) (e : x = y) (n : ℕ)
    (a : decide (y ≤ 2 ^ n) = true)
    (b : ((n == 0) || decide (2 ^ (n - 1) < y)) = true) : c x = n := by
  subst x
  have := (Nat.clog_le_iff_le_pow (by decide)).2 (of_decide_eq_true a)
  have b : n = 0 ∨ 2 ^ (n - 1) < y := by simpa using b
  rw [← not_le, ← Nat.clog_le_iff_le_pow (by decide)] at b
  omega
end C

theorem expZero (x y : ℕ) (e : y = 0) : x ^ y = 1 := by rw [e, pow_zero]
theorem divZero (x y : ℕ) (e : y = 0) : x / y = 0 := by rw [e, Nat.div_zero]

theorem binary_zero (x : ℕ) (e : x = 0) : Binary x := .inl e

theorem binary_num (x y : ℕ) (e : x = y) (n : ℕ)
    (p : decide (y = 2 ^ n) = true) : Binary x :=
  .inr ⟨n, e.trans (of_decide_eq_true p)⟩

theorem binary_eq (x y : ℕ) (e : x = y) (b : Binary y) : Binary x := e ▸ b

open FM






-- Try to prove Binary recursively (allowing cycles of equations). Negative
-- cache here is only heuristic; e.g., success on x could enable y which previously
-- failed.

















-- Order variables dependencies-first. Especially, try to put core parameters
-- (demanded both ways, cf. anchor in FM) early.




end OAI.NumberTheory.HeckeWeil.Flats.Oom
