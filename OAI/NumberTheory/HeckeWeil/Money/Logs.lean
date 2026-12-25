-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.HeckeWeil.Money.Products
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Logs of rationals

For literal rational constants, try to enforce multiplicative dependencies.
E.g., if we use both 10 and 100, we want log 100 to be exactly 2 log 10.
We split numerators/denominators into factors using gcds (with cutoffs).
In addition we give bounds for log 2 and (for remaining leaves) enclose a
power between consecutive powers of 2.
-/

public section
namespace OAI.NumberTheory.HeckeWeil.Money
open NormLemma

theorem two_eq : qp 1 0 = 2 := by rw [qp_def]; norm_num

namespace LogConst

theorem lower :
    scale 6931 1 < scale 10000 (Real.log (qp 1 0)) := by
  rw [two_eq]; norm_num [scale]; linarith [Real.log_two_gt_d9]

theorem upper :
    scale 10000 (Real.log (qp 1 0)) < scale 6932 1 := by
  rw [two_eq]; norm_num [scale]; linarith [Real.log_two_lt_d9]

theorem ratLog (a b : ℕ) :
    Real.log (qp a b) = Real.log (qp a 0) + -Real.log (qp b 0) := by
  rw [← qp_nat, ← qp_nat, qp_def, Real.log_div (by positivity) (by positivity), sub_eq_add_neg]

theorem splitLog (n d k r : ℕ)
    (ok : (((cPow d.succ k).mul r.succ).beq n.succ) = true) :
    Real.log (qp n 0) = scale k (Real.log (qp d 0)) + Real.log (qp r 0) := by
  rw [cPow_eq] at ok
  have h : (n.succ : ℝ) = (d.succ : ℝ) ^ k * r.succ := by
    exact_mod_cast (Nat.eq_of_beq_eq_true ok).symm
  rw [← qp_nat, ← qp_nat, ← qp_nat, h, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  rfl

theorem powBound (a b i j : ℕ) (ok : ((cPow a.succ i).ble (cPow b.succ j)) = true) :
    scale i (Real.log (qp a 0)) ≤ scale j (Real.log (qp b 0)) := by
  rw [cPow_eq, cPow_eq] at ok
  rw [← qp_nat, ← qp_nat, scale, scale, ← Real.log_pow, ← Real.log_pow]
  apply Real.log_le_log (by positivity)
  exact_mod_cast (Nat.le_of_ble_eq_true ok)












end LogConst


end OAI.NumberTheory.HeckeWeil.Money
