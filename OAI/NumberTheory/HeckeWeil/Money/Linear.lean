-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.HeckeWeil.Money.Saturation

/-!
# Inputs to `money`; linear and piecewise-linear terms

Direct rule generation for the core linear fragment (`abs`, `max` with
piecewise definition by cases). Some rows such as the easy direction of
`max` and the basic controls on `floor` are worth adding eagerly as
unconditional LP constraints. We also provide some redundant rules
for propagation, especially to infer signs.
-/

public section
namespace OAI.NumberTheory.HeckeWeil.Money.DB

open NormLemma

theorem qVal (a b : ℕ) :
    scale b.succ (qp a b) = scale a.succ 1 := by
  unfold scale
  rw [qp_def, mul_one, mul_div_cancel₀ _ (by positivity)]

theorem onePos : (0 : ℝ) < 1 := zero_lt_one
theorem zeroNN : (0 : ℝ) ≤ 0 := le_rfl

theorem negLe (x : ℝ) : x ≤ 0 → 0 ≤ -x := neg_nonneg.mpr
theorem negLt (x : ℝ) : x < 0 → 0 < -x := neg_pos.mpr
theorem negGe (x : ℝ) : 0 ≤ x → -x ≤ 0 := neg_nonpos.mpr
theorem negGt (x : ℝ) : 0 < x → -x < 0 := neg_neg_of_pos

theorem addNN (x y : ℝ) : 0 ≤ x → 0 ≤ y → 0 ≤ x + y := add_nonneg
theorem addPN (x y : ℝ) : 0 < x → 0 ≤ y → 0 < x + y := add_pos_of_pos_of_nonneg
theorem addNP (x y : ℝ) : 0 ≤ x → 0 < y → 0 < x + y := add_pos_of_nonneg_of_pos

theorem absA (x : ℝ) : x ≤ |x| := le_abs_self _
theorem absB (x : ℝ) : -x ≤ |x| := neg_le_abs _
theorem absC (x : ℝ) : 0 ≤ |x| := abs_nonneg _
theorem absPos (x : ℝ) : 0 ≤ x → |x| = x := abs_of_nonneg
theorem absNeg (x : ℝ) : x ≤ 0 → |x| = -x := abs_of_nonpos

theorem maxA (x y : ℝ) : x ≤ max x y := le_max_left _ _
theorem maxB (x y : ℝ) : y ≤ max x y := le_max_right _ _
theorem maxL (x y : ℝ) : y ≤ x → max x y = x := max_eq_left
theorem maxR (x y : ℝ) : x ≤ y → max x y = y := max_eq_right

theorem floorA (x : ℝ) : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
theorem floorB (x : ℝ) : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
theorem floorNN (x : ℝ) : 0 ≤ x → 0 ≤ (⌊x⌋ : ℝ) := by
  intro h; exact_mod_cast Int.floor_nonneg.mpr h

theorem logPosLe (x y : ℝ) : 0 < x → x ≤ y → Real.log x ≤ Real.log y := Real.log_le_log
theorem logPosLt (x y : ℝ) : 0 < x → x < y → Real.log x < Real.log y := Real.log_lt_log














end OAI.NumberTheory.HeckeWeil.Money.DB
