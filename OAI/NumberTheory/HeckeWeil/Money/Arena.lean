-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.HeckeWeil.Money.Search
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Shared term graph with light normalization

Nodes denote reals. Smart constructors fold constants, sort short products,
normalize inverses and powers, and produce explicit equality proofs.

Not aiming for canonical forms. The goal is sharing and simplifying the work
of theory reasoning, while taking advantage of the structure of input
expressions (e.g. retaining a product of sums as such).
-/

@[expose] public section
namespace OAI.NumberTheory.HeckeWeil.Money

namespace NormLemma

noncomputable section

/-- Positive rational encoded by a pair (numerator − 1, denominator − 1).
The value `1` will occur frequently enough to merit definitional equality. -/
def qp (a b : ℕ) : ℝ :=
  match a, b with
  | 0, 0 => 1
  | _, _ => (a.succ : ℝ) / b.succ

theorem qp_def (a b : ℕ) : qp a b = (a.succ : ℝ) / b.succ := by
  unfold qp
  split
  · simp
  · rfl

theorem qp_pos (a b : ℕ) : 0 < qp a b := by rw [qp_def]; positivity

theorem qp_nat (a : ℕ) : (a.succ : ℝ) = qp a 0 := by rw [qp_def]; simp

theorem qp_add (a b c d p q : ℕ)
    (ok : (((a.succ.mul d.succ).add (c.succ.mul b.succ)).mul q.succ).beq
      ((b.succ.mul d.succ).mul p.succ) = true) :
    qp a b + qp c d = qp p q := by
  have h : (((a.succ : ℝ) * d.succ + (c.succ : ℝ) * b.succ) * q.succ) =
      (b.succ : ℝ) * d.succ * p.succ := by
    exact_mod_cast Nat.eq_of_beq_eq_true ok
  rw [qp_def, qp_def, qp_def, div_add_div _ _ (by positivity) (by positivity),
    div_eq_div_iff (by positivity) (by positivity)]
  linear_combination h

theorem qp_mul (a b c d p q : ℕ)
    (ok : ((a.succ.mul c.succ).mul q.succ).beq ((b.succ.mul d.succ).mul p.succ) = true) :
    qp a b * qp c d = qp p q := by
  rw [qp_def, qp_def, qp_def, div_mul_div_comm,
    div_eq_div_iff (by positivity) (by positivity), mul_comm (p.succ : ℝ)]
  exact_mod_cast Nat.eq_of_beq_eq_true ok

theorem qp_inv (a b : ℕ) : (qp a b)⁻¹ = qp b a := by rw [qp_def, qp_def, inv_div]

/-- Compute small-to-medium powers in chunks (avoid Meta exponent limit). -/
def cPowStep (a n h : ℕ) : ℕ := (h.pow 256).mul (a.pow (n.mod 256))

def cPow (a n : ℕ) : ℕ := cPowStep a n
  (cPowStep a (n.div 256) (a.pow ((n.div 256).div 256)))

theorem cPowStep_eq (a n : ℕ) : cPowStep a n (a ^ (n.div 256)) = a ^ n := by
  change (a ^ (n / 256)) ^ 256 * a ^ (n % 256) = _
  rw [← pow_mul, ← pow_add, Nat.mul_comm, Nat.div_add_mod]

theorem cPow_eq (a n : ℕ) : cPow a n = a ^ n := by
  change cPowStep a n (cPowStep a (n.div 256) (a ^ ((n.div 256).div 256))) = _
  rw [cPowStep_eq, cPowStep_eq]

theorem qp_pow (a b n p q : ℕ)
    (ok : ((cPow a.succ n).beq p.succ && (cPow b.succ n).beq q.succ) = true) :
    qp a b ^ n = qp p q := by
  rw [cPow_eq, cPow_eq] at ok
  have h := Bool.and_eq_true_iff.mp ok
  have ha : a.succ ^ n = p.succ := Nat.eq_of_beq_eq_true h.1
  have hb : b.succ ^ n = q.succ := Nat.eq_of_beq_eq_true h.2
  rw [qp_def, qp_def, div_pow, ← Nat.cast_pow, ← Nat.cast_pow, ha, hb]

theorem rr (x : ℝ) : x = x := rfl
theorem tr (x y z : ℝ) : x = y → y = z → x = z := Eq.trans
theorem co (f : ℝ → ℝ) (x y : ℝ) : x = y → f x = f y := congrArg f
theorem co₂ (f : ℝ → ℝ → ℝ) (x y a b : ℝ) : x = y → a = b → f x a = f y b :=
  congrArg₂ f

theorem ne0 : -(0 : ℝ) = 0 := neg_zero
theorem nene (x : ℝ) : - -x = x := neg_neg x
theorem pl0 (x : ℝ) : x + 0 = x := add_zero x
theorem pl0' (x : ℝ) : 0 + x = x := zero_add x
theorem plcomm (x y : ℝ) : x + y = y + x := add_comm x y
theorem plboth (x y z : ℝ) : x + y = z → -x + -y = -z := by rintro rfl; ring
theorem plsub (x y z : ℝ) : z + y = x → x + -y = z := by rintro rfl; ring
theorem plsub' (x y z : ℝ) : x + z = y → x + -y = -z := by rintro rfl; ring
theorem plcancel (x : ℝ) : x + -x = 0 := add_neg_cancel _

theorem ti0 (x : ℝ) : x * 0 = 0 := mul_zero x
theorem ti0' (x : ℝ) : 0 * x = 0 := zero_mul x
theorem ti1 (x : ℝ) : x * 1 = x := mul_one x
theorem ti1' (x : ℝ) : 1 * x = x := one_mul x
theorem ticomm (x y : ℝ) : x * y = y * x := mul_comm x y
theorem tineg (x y : ℝ) : -x * y = -(x * y) := neg_mul _ _
theorem tineg' (x y : ℝ) : x * (-y) = -(x * y) := mul_neg _ _
theorem tiass (x y z : ℝ) : x * y * z = x * (y * z) := mul_assoc _ _ _
theorem tiass' (x y z : ℝ) : x * (y * z) = x * y * z := (mul_assoc _ _ _).symm

theorem iv0 : (0 : ℝ)⁻¹ = 0 := inv_zero
theorem iviv (x : ℝ) : x⁻¹⁻¹ = x := inv_inv _
theorem ivneg (x : ℝ) : (-x)⁻¹ = -x⁻¹ := inv_neg

theorem rpnat (x : ℝ) (n : ℕ) : x ^ qp n 0 = x ^ n.succ := by
  rw [← qp_nat, Real.rpow_natCast]

theorem rpnat' (x : ℝ) (n : ℕ) : x ^ (-qp n 0) = (x ^ n.succ)⁻¹ := by
  rw [← qp_nat, Real.rpow_neg_eq_inv_rpow, Real.rpow_natCast, inv_pow]

theorem poone (n : ℕ) : (1 : ℝ) ^ n = 1 := one_pow _
theorem po1 (x : ℝ) : x ^ (1 : ℕ) = x := pow_one _
theorem po0 (n : ℕ) : (0 : ℝ) ^ n.succ = 0 := zero_pow (Nat.succ_ne_zero n)
theorem ponegeven (x : ℝ) (k : ℕ) : (-x) ^ (k.add k) = x ^ (k.add k) :=
  (show Even (k.add k) from ⟨k, rfl⟩).neg_pow _
theorem ponegodd (x : ℝ) (k : ℕ) : (-x) ^ ((k.add k).succ) = -(x ^ ((k.add k).succ)) := by
  rw [pow_succ, pow_succ, ponegeven, mul_neg]

end
end NormLemma















































end OAI.NumberTheory.HeckeWeil.Money
