-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.HeckeWeil.Money.Logs

/-!
# Bridges between value and log

A bridge says: if amounts are positive, a comparison between them implies
the corresponding comparison between log prices (equivalently we can
reason in the other direction). Amounts can be dyadically scaled.

Each `Violation` is directional: a debt and credit, both positive in
value, where (after some scaling):
* the credit pays off the debt in value but not in log; or
* pays with surplus in value but ties it in log (`strict`).

So a coherent model couldn't have this. We can cut it off by a very
sparse rule. In particular, violations can feature huge disparities in the
two logs, without a tangent being needed at such scales. For tangents,
we separately add some powers-of-two tangents, e.g. to capture some
exponential growth.
-/

public section
namespace OAI.NumberTheory.HeckeWeil.Money
open NormLemma

namespace Bridge

/-- A priced amount. p its sign test, x the amount, l the log price. -/
structure Rate (p : Prop) (x l : ℝ) : Prop where
  pos : p ↔ 0 < x
  price : 0 < x → Real.log x = l

theorem right (x : ℝ) : Rate (0 < x) x (Real.log x) :=
  ⟨.rfl, fun _ => rfl⟩

theorem left (x : ℝ) : Rate (x < 0) (-x) (Real.log x) :=
  ⟨neg_pos.symm, fun _ => Real.log_neg_eq_log _⟩

theorem dyadic_log (k : ℕ) :
    Real.log (2 ^ k) = scale k (Real.log (qp 1 0)) := by
  rw [two_eq]; exact Real.log_pow _ _

theorem dyadic_scale (k : ℕ) (x : ℝ) : scale (cPow 2 k) x = 2 ^ k * x := by
  simp [scale, cPow_eq]

theorem dyadic (p : Prop) (x l : ℝ) (h : Rate p x l) (k : ℕ) :
    Rate p (scale (cPow 2 k) x) (scale k (Real.log (qp 1 0)) + l) := by
  rw [dyadic_scale]
  have e := mul_pos_iff_of_pos_left (by positivity : (0 : ℝ) < 2 ^ k) (b := x)
  refine ⟨h.pos.trans e.symm, fun hx => ?_⟩
  rw [Real.log_mul (by positivity) (e.mp hx).ne', dyadic_log, h.price (e.mp hx)]

theorem cmpLe (p : Prop) (x l : ℝ) (h : Rate p x l)
    (q : Prop) (y m : ℝ) (g : Rate q y m) (hp : p) (e : x ≤ y) : l ≤ m := by
  have hx := h.pos.mp hp
  rw [← h.price hx, ← g.price (hx.trans_le e)]
  exact Real.log_le_log hx e

theorem cmpLt (p : Prop) (x l : ℝ) (h : Rate p x l)
    (q : Prop) (y m : ℝ) (g : Rate q y m) (hp : p) (e : x < y) : l < m := by
  have hx := h.pos.mp hp
  rw [← h.price hx, ← g.price (hx.trans e)]
  exact Real.log_lt_log hx e

theorem pay (p : Prop) (x l : ℝ) (h : Rate p x l)
    (q : Prop) (y m : ℝ) (g : Rate q y m) (hp : p) (e : x ≤ y) : q :=
  g.pos.mpr ((h.pos.mp hp).trans_le e)

theorem tangent (p : Prop) (x l : ℝ) (h : Rate p x l) (k : ℕ) (hp : p) :
    scale (cPow 2 k) (l + 1 + -scale k (Real.log (qp 1 0))) ≤ x := by
  have hx := h.pos.mp hp
  rw [dyadic_scale, ← dyadic_log, ← h.price hx]
  have hy : (0 : ℝ) < 2 ^ k := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne', le_sub_iff_add_le, le_div_iff₀ hy] at h
  linarith















end Bridge
end OAI.NumberTheory.HeckeWeil.Money
