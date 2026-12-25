-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.HeckeWeil.Flats.Oom
public import Mathlib.Data.Sign.Basic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.Flats

/-- Simultaneous small and divisible error criterion. -/
def Near (z : ℕ) (x y : ℚ) : Prop :=
  ∃ d : ℤ, |x - y - 2 ^ z * d| ≤ (2 : ℚ) ^ (-(z : ℤ))

/-- Integer coefficient of bounded bit length. -/
structure Coeff (n : ℕ) (x : ℚ) : Prop where
  whole : ∃ d : ℤ, x = d
  bound : |x| ≤ 2 ^ n

variable {ι : Type*} {m n : ℕ} {x y : ℚ}

lemma pow2_zmono {a b : ℤ} (h : a ≤ b) : (2 : ℚ) ^ a ≤ (2 : ℚ) ^ b :=
  zpow_right_mono₀ (by norm_num) h

lemma abs_sum_bits_int [Fintype ι] {a b : ℤ} {f : ι → ℚ} (h : ∀ i, |f i| ≤ 2 ^ a)
    (le : (Nat.clog 2 (Nat.card ι) : ℤ) + a ≤ b) : |∑ i, f i| ≤ 2 ^ b := by
  have hc : (Nat.card ι : ℚ) ≤ (2 : ℚ) ^ (Nat.clog 2 (Nat.card ι)) := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (Nat.card ι)
  apply (Finset.abs_sum_le_sum_abs ..).trans
  refine (Finset.sum_le_sum (fun i _ => h i)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  apply (mul_le_mul_of_nonneg_right hc (by positivity)).trans
  rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
  exact pow2_zmono le

theorem abs_sum_bits [Fintype ι] {f : ι → ℚ} (h : ∀ i, |f i| ≤ 2 ^ m)
    (hn : Nat.clog 2 (Nat.card ι) + m ≤ n) :
    |∑ i, f i| ≤ 2 ^ n := by
  simp only [← zpow_natCast] at *
  exact abs_sum_bits_int h (by omega)

namespace Coeff

theorem mono (h : Coeff m x) (hm : m ≤ n) : Coeff n x :=
  ⟨h.whole, h.bound.trans (by gcongr; norm_num)⟩

theorem zero : Coeff n 0 :=
  ⟨⟨0, by simp⟩, by simp⟩

theorem one : Coeff n 1 :=
  ⟨⟨1, by simp⟩, by rw [abs_one]; exact one_le_pow₀ (by norm_num)⟩

theorem neg (h : Coeff n x) : Coeff n (-x) := by
  obtain ⟨d, rfl⟩ := h.whole
  exact ⟨⟨-d, by simp⟩, by simpa using h.bound⟩

theorem sign (s : SignType) : Coeff 0 (s : ℚ) := by
  have h : Coeff 0 (-1) := one.neg
  rcases s.trichotomy with e | e | e <;> simp [e, zero, one, h]

theorem mul (h : Coeff m x) (g : Coeff n y) : Coeff (m + n) (x * y) := by
  constructor
  · obtain ⟨d, rfl⟩ := h.whole
    obtain ⟨e, rfl⟩ := g.whole
    exact ⟨d * e, by simp⟩
  · rw [abs_mul, pow_add]; gcongr
    · exact h.bound
    · exact g.bound

theorem prod [Fintype ι] {f : ι → ℚ} {b : ι → ℕ} (h : ∀ i, Coeff (b i) (f i)) :
    Coeff (∑ i, b i) (∏ i, f i) := by
  classical
  induction Finset.univ (α := ι) using Finset.induction_on with
  | empty => simp [one]
  | @insert _ _ hi ih => simp only [Finset.prod_insert hi, Finset.sum_insert hi]; exact (h _).mul ih

theorem prod_zero [Fintype ι] {f : ι → ℚ} (h : ∀ i, Coeff 0 (f i)) :
    Coeff 0 (∏ i, f i) := by
  simpa using prod (b := fun _ => 0) h

theorem sum [Fintype ι] {f : ι → ℚ} (h : ∀ i, Coeff m (f i))
    (hn : Nat.clog 2 (Nat.card ι) + m ≤ n) :
    Coeff n (∑ i, f i) := by
  constructor
  · choose d e using fun i => (h i).whole
    exact ⟨∑ i, d i, by simp [e]⟩
  · exact abs_sum_bits (fun i => (h i).bound) hn

end Coeff

namespace Near

theorem small (h : |x - y| ≤ (2 : ℚ) ^ (-(n : ℤ))) : Near n x y :=
  ⟨0, by simpa using h⟩

theorem divisible (h : ∃ d : ℤ, x - y = 2 ^ n * d) : Near n x y :=
  ⟨h.choose, by rw [sub_eq_zero.mpr h.choose_spec, abs_zero]; positivity⟩

@[refl] theorem refl (x : ℚ) : Near n x x :=
  small (by rw [sub_self, abs_zero]; positivity)

theorem symm (h : Near n x y) : Near n y x := by
  obtain ⟨d, hd⟩ := h
  use -d
  rw [Int.cast_neg, show y - x - 2 ^ n * -(d : ℚ) = -(x - y - 2 ^ n * d) by ring, abs_neg]
  exact hd

theorem add_right (h : Near n x y) (z : ℚ) : Near n (x + z) (y + z) := by
  unfold Near
  rw [add_sub_add_right_eq_sub]
  exact h

theorem add_left (h : Near n x y) (z : ℚ) : Near n (z + x) (z + y) := by
  rw [add_comm z x, add_comm z y]
  exact h.add_right _

private theorem factor (d : ℤ) {e : ℤ} (h : n ≤ e) :
    ∃ d' : ℤ, (2 : ℚ) ^ e * d = 2 ^ n * d' := by
  use 2 ^ (e - n).toNat * d
  push_cast
  rw [← mul_assoc, ← pow_add, ← zpow_natCast, show ((n + (e - n).toNat : ℕ) : ℤ) = e by omega]

theorem cert (d : ℤ) {e : ℤ} (h : n ≤ e)
    (lo : |x - y - (2 : ℚ) ^ e * d| ≤ (2 : ℚ) ^ (-(n : ℤ))) :
    Near n x y := by
  obtain ⟨d', h⟩ := factor d h
  exact ⟨d', by rwa [← h]⟩

theorem mono (h : Near m x y) (le : n ≤ m) : Near n x y := by
  obtain ⟨d, hd⟩ := h
  refine cert d (Int.ofNat_le.mpr le) ?_
  rw [zpow_natCast]; exact hd.trans (pow2_zmono (by omega))

theorem mul_coeff {a : ℚ} {k : ℕ} (h : Near m x y) (c : Coeff k a)
    (le : n + k ≤ m) : Near n (a * x) (a * y) := by
  obtain ⟨b, rfl⟩ := c.whole
  obtain ⟨d, hd⟩ := h
  refine cert (b * d) (e := m) (by omega) ?_
  rw [zpow_natCast, Int.cast_mul, mul_left_comm (2 ^ m : ℚ) (b : ℚ), ← mul_sub, ← mul_sub, abs_mul]
  refine (mul_le_mul c.bound hd (by positivity) (by positivity)).trans ?_
  rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
  exact pow2_zmono (by omega)

theorem shift (h : Near m x y) (i : ℤ) (le : n + i.natAbs ≤ m) :
    Near n (2 ^ i * x) (2 ^ i * y) := by
  obtain ⟨d, hd⟩ := h
  refine cert d (e := i + m) (by omega) ?_
  rw [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast, mul_assoc, ← mul_sub, ← mul_sub, abs_mul,
    abs_of_pos (by positivity : (0 : ℚ) < 2 ^ i)]
  apply (mul_le_mul_of_nonneg_left hd (by positivity)).trans
  rw [← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
  exact pow2_zmono (by omega)

theorem sum [Fintype ι] {f g : ι → ℚ} (h : ∀ i, Near m (f i) (g i))
    (le : n + Nat.clog 2 (Nat.card ι) ≤ m) :
    Near n (∑ i, f i) (∑ i, g i) := by
  choose d hd using h
  refine cert (∑ i, d i) (e := m) (by omega) ?_
  rw [zpow_natCast, Int.cast_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact abs_sum_bits_int hd (by omega)

theorem trans {z : ℚ} {r : ℕ} (h : Near m x y) (g : Near n y z)
    (le : r < min m n) : Near r x z := by
  let f : Bool → ℚ := fun | true => x | false => y
  let p : Bool → ℚ := fun | true => y | false => z
  have hs : Near r (∑ b, f b) (∑ b, p b) :=
    sum (m := min m n) (fun | true => h.mono (by omega) | false => g.mono (by omega)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                           let q3 := Oom.V (r + Nat.clog 2 (Nat.card Bool))
                                                                                           have q5 := fun (q2 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3 (Oom.dot (Int.ofNat 1) (Oom.V (Nat.clog 2
                                                                                             (Nat.card Bool))) (Oom.dot (Int.ofNat 1) (Oom.V r) Oom.dotZ))))) => Oom.Laws.V_add_up _ _ _ rfl (@Oom.Order.restore _ _ _ _
                                                                                             (@Oom.Order.ins _ q3 _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q2)
                                                                                           have q6 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                                                           have q7 := Oom.fuse_cancel _ _ _ _ _ _ q6 (Oom.V r) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                           have q8 := Oom.fuse_left _ _ _ _ _ _ q7 (Oom.V (Nat.clog 2 (Nat.card Bool))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                           have q9 := Oom.fuse_cancel _ _ _ _ _ _ q8 q3 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                           have q10 := Oom.fuse_both _ _ _ _ _ _ q9 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) rfl
                                                                                           have q11 := Oom.Laws.V_clog_up _ _ (@Eq.refl ℕ (Nat.clog 2 (Nat.card Bool)))
                                                                                           have q12 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                                                           have q13 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                           have q14 := Oom.fuse_both _ _ _ _ _ _ q13 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                                                           have q15 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ Oom.card_bool)
                                                                                           have q16 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                           have q17 := Oom.fuse_cancel _ _ _ _ _ _ q16 (Oom.L (Nat.card Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                           have q18 := Oom.fuse_both _ _ _ _ _ _ q17 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                           have q19 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.L 2) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                           have q20 := Oom.fuse_both _ _ _ _ _ _ q19 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                                                           have q21 := Oom.fuse_pos _ _ _ _ _ _ q20 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 2 rfl 1
                                                                                             (@Eq.refl Bool true)))
                                                                                           have q22 := Oom.fuse_neg _ _ _ _ _ _ q18 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q21
                                                                                           have q23 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card Bool)) (Oom.dot
                                                                                             (Int.ofNat 1) (Oom.L 2) Oom.dotZ)))) _ q15 q22
                                                                                           have q24 := Oom.fuse_pos _ _ _ _ _ _ q14 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q23)
                                                                                           have q25 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                           have q26 := Oom.fuse_cancel _ _ _ _ _ _ q25 (Oom.V (Nat.clog 2 (Nat.card Bool))) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                           have q27 := Oom.fuse_both _ _ _ _ _ _ q26 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) rfl
                                                                                           have q28 := Oom.fuse_neg _ _ _ _ _ _ q27 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true true q24
                                                                                           have q29 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2)
                                                                                           have q30 := Oom.fuse_cancel _ _ _ _ _ _ q29 (Oom.V (Nat.clog 2 (Nat.card Bool))) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                           have q31 := Oom.fuse_both _ _ _ _ _ _ q30 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 0) rfl
                                                                                           have q32 := Oom.fuse_neg _ _ _ _ _ _ q31 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false true (Oom.miss_neg false
                                                                                             (Int.negSucc 0) rfl)
                                                                                           have q33 := Oom.FM.Forward.lift2 (Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (Nat.clog 2 (Nat.card Bool)))
                                                                                             (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Bool)) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V
                                                                                             (Nat.clog 2 (Nat.card Bool))) Oom.dotZ))) _ q11 q28 q32
                                                                                           have q34 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.V (Nat.clog 2 (Nat.card Bool))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                           have q35 := Oom.fuse_both _ _ _ _ _ _ q34 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                                                                           have q36 := Oom.fuse_pos _ _ _ _ _ _ q35 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ Oom.miss_zero
                                                                                             (Oom.FM.Forward.toHolds _ _ q33)
                                                                                           have q37 := Oom.fuse_neg _ _ _ _ _ _ q10 rfl rfl rfl false true q36
                                                                                           have q38 := Oom.fuse_left _ _ _ _ _ _ q12 (Oom.V r) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                           have q39 := Oom.fuse_right _ _ _ _ _ _ q38 (Oom.V (min m n)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                           have q40 := Oom.fuse_cancel _ _ _ _ _ _ q39 q3 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                           have q41 := Oom.fuse_both _ _ _ _ _ _ q40 Oom.dotU (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                                           have q44 := fun (q42 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (min m n)) (Oom.dot (Int.negSucc 0)
                                                                                             (Oom.V r) Oom.dotZ)))) => Oom.Laws.V_lt _ _ le (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q42)
                                                                                           have q45 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.V r) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                           have q46 := Oom.fuse_cancel _ _ _ _ _ _ q45 (Oom.V (min m n)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                           have q47 := Oom.fuse_both _ _ _ _ _ _ q46 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                                                           have q48 := Oom.fuse_pos _ _ _ _ _ _ q47 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                             (Oom.FM.Forward.toHolds _ _ q44)
                                                                                           have q53 := fun (q1 : Nat.lt (min m n) (r + Nat.clog 2 (Nat.card Bool))) => have q51 := (fun (q49 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
                                                                                             (Oom.dot (Int.ofNat 1) q3 (Oom.dot (Int.negSucc 0) (Oom.V (min m n)) Oom.dotZ)))) => Oom.Laws.V_lt _ _ q1 (@Oom.Order.restore _ _ _ _
                                                                                             (@Oom.Order.step _ _ _ q3 _ _ rfl) q49) :); have q52 := (Oom.fuse_pos _ _ _ _ _ _ q41 rfl rfl rfl true _ q48 (Oom.FM.Forward.toHolds _ _ q51) :);
                                                                                             (Oom.FM.Forward.lift1 _ _ q5 q37 q52 :)
                                                                                           exact Nat.le_of_not_gt q53))
  simpa [f, p] using hs.add_right (-y)

/-- Dropping terms with large absolute exponent. -/
theorem far (i : ℤ) (c : Coeff m x) (le : n + m ≤ i.natAbs) :
    Near n (2 ^ i * x) 0 := by
  by_cases hi : i < 0
  · apply small
    rw [sub_zero, abs_mul, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ i)]
    apply (mul_le_mul_of_nonneg_left c.bound (by positivity)).trans
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
    exact pow2_zmono (by omega)
  · obtain ⟨d, rfl⟩ := c.whole
    exact divisible (by rw [sub_zero]; exact factor _ (by omega))

end Near
end OAI.NumberTheory.HeckeWeil.Flats
