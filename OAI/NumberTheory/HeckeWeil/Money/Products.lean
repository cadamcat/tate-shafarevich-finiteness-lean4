-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.HeckeWeil.Money.Linear

/-!
# Product and power rules

For a product:

* The full sign logic, including zero. Clauses are chosen to enable propagation.
* If result is positive or negative: an additive relation in log space.
  No need to branch on signs of the factors for this!
* Positive rational scaling (coefficient as left argument) is also a
  linear relation in value space.

Powers, square root, etc. are similar. For real powers (those not reduced
to literal natural powers): target nonnegative bases. Make use of the
actual `Real.log` of each quantity, to be able to apply rules such as
`rpLog` uniformly in the nonnegative case. A power with literal rational
exponent gives a linear equation in logs directly; otherwise we use
the generated exponent-times-log term.

For the interplay between value and log spaces, see `Bridge`.
-/

@[expose] public section
namespace OAI.NumberTheory.HeckeWeil.Money.DB
open NormLemma

theorem mulNN (x y : ℝ) : 0 ≤ x → 0 ≤ y → 0 ≤ x * y := mul_nonneg
theorem mulBB (x y : ℝ) : x ≤ 0 → y ≤ 0 → 0 ≤ x * y := mul_nonneg_of_nonpos_of_nonpos
theorem mulNB (x y : ℝ) : 0 ≤ x → y ≤ 0 → x * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
theorem mulBN (x y : ℝ) : x ≤ 0 → 0 ≤ y → x * y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg

theorem mulPP (x y : ℝ) : 0 < x → 0 < y → 0 < x * y := mul_pos
theorem mulMM (x y : ℝ) : x < 0 → y < 0 → 0 < x * y := mul_pos_of_neg_of_neg
theorem mulPM (x y : ℝ) : 0 < x → y < 0 → x * y < 0 := mul_neg_of_pos_of_neg
theorem mulMP (x y : ℝ) : x < 0 → 0 < y → x * y < 0 := mul_neg_of_neg_of_pos

theorem mulLogP (x y : ℝ) (p : 0 < x * y) :
    Real.log (x * y) = Real.log x + Real.log y :=
  Real.log_mul (left_ne_zero_of_mul p.ne') (right_ne_zero_of_mul p.ne')

theorem mulLogM (x y : ℝ) (p : x * y < 0) :
    Real.log (x * y) = Real.log x + Real.log y :=
  Real.log_mul (left_ne_zero_of_mul p.ne) (right_ne_zero_of_mul p.ne)

theorem square (x : ℝ) : 0 ≤ x * x := mul_self_nonneg _

/-- Same sign (including zero). Gives four clauses. -/
structure Same (x y : ℝ) : Prop where
  nn : 0 ≤ x → 0 ≤ y
  pos : 0 < x → 0 < y
  np : x ≤ 0 → y ≤ 0
  neg : x < 0 → y < 0

theorem scaleSame (a b : ℕ) (x : ℝ) : Same x (qp a b * x) := by
  have p := qp_pos a b
  exact ⟨mul_nonneg p.le, mul_pos p, mul_nonpos_of_nonneg_of_nonpos p.le, mul_neg_of_pos_of_neg p⟩

theorem mulScale (a b : ℕ) (x : ℝ) :
    scale b.succ (qp a b * x) = scale a.succ x := by
  unfold scale
  rw [← mul_assoc, qp_def, mul_div_cancel₀ _ (by positivity)]

theorem invSame (x : ℝ) : Same x x⁻¹ :=
  ⟨inv_nonneg.mpr, inv_pos.mpr, inv_nonpos.mpr, inv_neg''.mpr⟩

theorem oddSame (x : ℝ) (k : ℕ) : Same x (x ^ (k.add k).succ) := by
  have o : Odd (k.add k).succ := ⟨k, by change k + k + 1 = _; rw [two_mul]⟩
  exact ⟨fun h => pow_nonneg h _, fun h => pow_pos h _, o.pow_nonpos, o.pow_neg⟩

theorem evenNN (x : ℝ) (k : ℕ) : 0 ≤ x ^ (k.add k) :=
  (show Even (k.add k) from ⟨k, rfl⟩).pow_nonneg _

theorem evenPos (x : ℝ) (n : ℕ) (h : 0 < x) : 0 < x ^ n := pow_pos h _

theorem evenNeg (x : ℝ) (k : ℕ) (h : x < 0) : 0 < x ^ (k.add k) :=
  lt_of_le_of_ne (evenNN x k) (pow_ne_zero _ h.ne).symm

theorem powZero (x : ℝ) (k : ℕ) (h : 0 ≤ x) (g : x ≤ 0) : x ^ k.succ ≤ 0 := by
  rw [le_antisymm g h, zero_pow k.succ_ne_zero]

theorem powLog (x : ℝ) (n : ℕ) :
    Real.log (x ^ n) = scale n (Real.log x) := Real.log_pow _ _

/- Real powers. Treat nonnegative bases. -/

theorem rpNN (x y : ℝ) (h : 0 ≤ x) : 0 ≤ x ^ y := Real.rpow_nonneg h _
theorem rpPos (x y : ℝ) (h : 0 < x) : 0 < x ^ y := Real.rpow_pos_of_pos h _
theorem rpZero (x y : ℝ) (h : 0 ≤ y) (g : y ≤ 0) : x ^ y = 1 := by
  rw [le_antisymm g h, Real.rpow_zero]

theorem rpZeroPos (x y : ℝ) (p : 0 < y) (h : 0 ≤ x) (g : x ≤ 0) :
    x ^ y ≤ 0 := by rw [le_antisymm g h, Real.zero_rpow p.ne']

theorem rpZeroNeg (x y : ℝ) (p : y < 0) (h : 0 ≤ x) (g : x ≤ 0) :
    x ^ y ≤ 0 := by rw [le_antisymm g h, Real.zero_rpow p.ne]

private theorem log_rp (x y : ℝ) (h : 0 ≤ x) : Real.log (x ^ y) = y * Real.log x := by
  rcases eq_or_lt_of_le h with h | h
  · subst x
    by_cases hy : y = 0
    · simp [hy]
    · simp [Real.zero_rpow hy]
  · exact Real.log_rpow h _

theorem rpLog (x y z : ℝ) (e : y * Real.log x = z) (h : 0 ≤ x) : Real.log (x ^ y) = z :=
  (log_rp x y h).trans e

theorem rpQ (x : ℝ) (a b : ℕ) (h : 0 ≤ x) :
    scale b.succ (Real.log (x ^ qp a b)) = scale a.succ (Real.log x) := by
  rw [log_rp x _ h, mulScale]

theorem rpM (x : ℝ) (a b : ℕ) (h : 0 ≤ x) :
    scale b.succ (Real.log (x ^ (-qp a b))) = scale a.succ (-Real.log x) := by
  rw [log_rp x _ h, neg_mul, ← mul_neg, mulScale]

theorem sqrtP (x : ℝ) : 0 < x → 0 < √x := Real.sqrt_pos.mpr

theorem sqrtB (x : ℝ) (h : x ≤ 0) : √x ≤ 0 := by rw [Real.sqrt_eq_zero_of_nonpos h]

theorem sqrtLog (x : ℝ) (h : 0 ≤ x) : scale 2 (Real.log (√x)) = Real.log x := by
  rw [← powLog, Real.sq_sqrt h]

theorem logZero (x : ℝ) (h : 0 ≤ x) (g : x ≤ 0) : Real.log x = 0 := by
  rw [le_antisymm g h, Real.log_zero]











end OAI.NumberTheory.HeckeWeil.Money.DB
