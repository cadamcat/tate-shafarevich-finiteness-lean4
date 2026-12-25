-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.RankCircuits.Mist.Absolute
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.GCD.BigOperators

/-!
# Arithmetic for a large local orbit

The two arithmetic ingredients of the Eisenstein construction used in place of
forcing complete transitivity. At a fixed good prime, take a local system
`X_i^(n i) ≈ c`, with `c` a uniformizer. We can choose exponents near desired
multiples that are pairwise coprime and prime to the residue characteristic.
A solution whose coordinate absolute values match those exact powers must have
field degree at least the product.

Thus, once the patch can be prescribed and a solution lifted, even one such local
solution yields a Galois orbit of large size. This file is independent of the
ambient variety. For the univariate inspiration (forcing a large orbit using a
uniformizer), see `ShaFiniteness.Seed.Eisenstein`.
-/

@[expose] public section
namespace SAV.Inner

variable {ι : Type*} [Fintype ι]

section Coprime

private theorem primes_gt (B : ℕ) :
    ∃ r : ι → ℕ, Function.Injective r ∧ (∀ i, (r i).Prime) ∧ ∀ i, B < r i := by
  obtain ⟨t, ht⟩ := Countable.exists_injective_nat ι
  have h := Nat.nth_strictMono Nat.infinite_setOf_prime
  refine ⟨fun i => Nat.nth Nat.Prime (B + 1 + t i), fun i j hij => ?_,
    fun _ => Nat.nth_mem_of_infinite Nat.infinite_setOf_prime _, fun i => ?_⟩
  · exact ht (Nat.add_left_cancel (h.injective hij))
  · exact (show B < B + 1 + t i by omega).trans_le (h.id_le _)

/-- If a determinant has fixed size, a common factor of two linear values divides
that size, hence the input (chosen to contain all bounded factors). -/
private theorem det_dvd {b₁ b₂ r₁ r₂ B M d : ℕ}
    (hlt : r₂ * b₁ < r₁ * b₂) (hB : r₁ * b₂ ≤ B)
    (hM : B.factorial ∣ M) (h₁ : d ∣ b₁ * M + r₁) (h₂ : d ∣ b₂ * M + r₂) :
    d ∣ M := by
  have h := Nat.dvd_sub (dvd_mul_of_dvd_left h₁ b₂) (dvd_mul_of_dvd_left h₂ b₁)
  rw [add_mul, add_mul, show b₂ * M * b₁ = b₁ * M * b₂ by ac_rfl,
    Nat.add_sub_add_left] at h
  exact h.trans ((Nat.dvd_factorial (by omega) (by omega)).trans hM)

/-- Given positive integers `b i` and a prime `q`, one may choose pairwise coprime,
prime-to-`q` exponents just below `b i * L`, uniformly for large `L`. -/
theorem exponents (b : ι → ℕ) (hb : ∀ i, 0 < b i) (q : ℕ) (hq : q.Prime) :
    ∃ C : ℕ, ∀ L : ℕ, C ≤ L → ∃ n : ι → ℕ, (∀ i, 0 < n i) ∧
      (∀ i, ¬ q ∣ n i) ∧ Pairwise (fun i j => (n i).Coprime (n j)) ∧
      (∀ i, n i ≤ b i * L) ∧ ∀ i, b i * (L - C) ≤ n i := by
  -- Use linear polynomials with distinct prime offsets.
  let B := Finset.univ.sup b
  obtain ⟨r, rinj, rp, rbig⟩ := primes_gt (ι := ι) (max B q)
  let R := Finset.univ.sup r
  let T := max (R * B) q
  let D := T.factorial
  have hD : 0 < D := Nat.factorial_pos _
  have rb i : b i ≤ B := Finset.le_sup (Finset.mem_univ i)
  have rr i : r i ≤ R := Finset.le_sup (Finset.mem_univ i)
  have rT i j : r i * b j ≤ T :=
    (Nat.mul_le_mul (rr i) (rb j)).trans (le_max_left ..)
  refine ⟨R + D, fun L hL => ?_⟩
  -- Round to a multiple of D so pairwise determinants divide M.
  let M := D * ((L - R) / D)
  have hM : D ∣ M := dvd_mul_right ..
  have hadd : (L - R) % D + M = L - R := Nat.mod_add_div ..
  let n i := b i * M + r i
  have dr {d : ℕ} {i} (hd : d ∣ M) (hi : d ∣ n i) : d ∣ r i :=
    (Nat.dvd_add_right (dvd_mul_of_dvd_right hd _)).mp hi
  refine ⟨n, fun i => Nat.add_pos_right _ (rp i).pos, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have h : q ∣ M := (Nat.dvd_factorial hq.pos (le_max_right ..)).trans hM
    exact ((le_max_right ..).trans_lt (rbig i)).ne
      ((Nat.prime_dvd_prime_iff_eq hq (rp i)).mp (dr h hi))
  · intro i j hij
    have hc := (Nat.coprime_primes (rp i) (rp j)).mpr (rinj.ne hij)
    have hne : r i * b j ≠ r j * b i := by
      intro he
      have hd : r i ∣ r j * b i := he ▸ dvd_mul_right ..
      have hb' : b i < r i := (rb i).trans_lt ((le_max_left ..).trans_lt (rbig i))
      exact Nat.not_dvd_of_pos_of_lt (hb i) hb' (hc.dvd_of_dvd_mul_left hd)
    have hi := Nat.gcd_dvd_left (n i) (n j)
    have hj := Nat.gcd_dvd_right (n i) (n j)
    have h : (n i).gcd (n j) ∣ M := by
      rcases hne.lt_or_gt with h | h
      · exact det_dvd h (rT ..) hM hj hi
      · exact det_dvd h (rT ..) hM hi hj
    exact Nat.eq_one_of_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd (dr h hi) (dr h hj))
  · intro i
    calc
      n i ≤ b i * M + b i * R := Nat.add_le_add_left
        ((rr i).trans (Nat.le_mul_of_pos_left R (hb i))) _
      _ = b i * (M + R) := (mul_add ..).symm
      _ ≤ b i * L := Nat.mul_le_mul_left _ (by omega)
  · intro i
    have := Nat.mod_lt (L - R) hD
    exact (Nat.mul_le_mul_left _ (show L - (R + D) ≤ M by omega)).trans (Nat.le_add_right ..)

end Coprime

section Degree

variable {K H : Type*} [Field K] [Field H] [Algebra K H]

private theorem root_mul (v : AbsoluteValue H ℝ) {r : ℝ} (hr : r ≠ 0)
    {a b : ℕ} (h : a.Coprime b)
    {x y : H} (hx : v x ^ a = r) (hy : v y ^ b = r) :
    ∃ z : H, v z ^ (a * b) = r := by
  have pow_z (c : ℝ) (m n : ℕ) (s : ℤ) :
      (c ^ s) ^ (m * n) = (c ^ n) ^ ((m : ℤ) * s) := by
    rw [← zpow_natCast, ← zpow_mul, Nat.cast_mul,
        ← zpow_natCast c n, ← zpow_mul]
    congr 1
    ring
  refine ⟨y ^ a.gcdA b * x ^ a.gcdB b, ?_⟩
  rw [map_mul, map_zpow₀, map_zpow₀, mul_pow, pow_z, hy, mul_comm a b, pow_z,
    hx, ← zpow_add₀ hr, ← Nat.gcd_eq_gcd_ab, h.gcd_eq_one, Nat.cast_one, zpow_one]

/-- If `v z` has valuation with denominator `N` because its `N`th power
is an immediate predecessor of 1 over the base field, then the first
`N` powers of `z` are linearly independent: in any nontrivial linear
combination, the max magnitude cannot tie. -/
private theorem root_indep
    (v : AbsoluteValue H ℝ) (hna : IsNonarchimedean v)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (gap : ∀ c : K, v (algebraMap K H c) < 1 → v (algebraMap K H c) ≤ r)
    {z : H} {N : ℕ} (hz : v z ^ N = r) :
    LinearIndependent K (fun i : Fin N => z ^ i.val) := by
  rw [Fintype.linearIndependent_iff]
  intro a hs k
  by_contra hk
  have hN : N ≠ 0 := Nat.ne_zero_of_lt k.isLt
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_pow hN] at hz
    exact hr.ne hz
  have hvz := v.pos hz0
  have hvz' : v z < 1 := lt_of_not_ge fun h =>
    hr'.not_ge ((one_le_pow₀ h).trans_eq hz)
  let f i := a i • z ^ i.val
  change ∑ i, f i = 0 at hs
  have untied {i j : Fin N} (h : i < j) (hpos : 0 < v (f i)) : v (f i) ≠ v (f j) := by
    intro he
    have hval : v z ^ j.val < v z ^ i.val :=
      pow_lt_pow_right_of_lt_one₀ hvz hvz' h
    have hj : r < v z ^ j.val :=
      hz ▸ pow_lt_pow_right_of_lt_one₀ hvz hvz' j.isLt
    have hi : v z ^ i.val ≤ 1 := pow_le_one₀ hvz.le hvz'.le
    have := gap (a i / a j)
    rw [map_div₀] at this
    simp only [f, Algebra.smul_def, map_mul, map_pow] at hpos he
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3
     let q2 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit
     let q3 := algebraMap K H
     let q4 := DFunLike.coe v (DFunLike.coe q3 (a i) / DFunLike.coe q3 (a j))
     let q5 := Real.log q4
     let q6 := DFunLike.coe v z ^ i.val
     let q7 := Real.log q6
     let q8 := DFunLike.coe v z ^ j.val
     let q9 := Real.log q8
     let q10 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q7 q9
     let q11 := DFunLike.coe v (DFunLike.coe q3 (a i))
     let q12 := Real.log q11
     let q13 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit q11 q6
     let q14 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q12 q7) (Real.log q13)
     let q15 := DFunLike.coe v (DFunLike.coe q3 (a j))
     let q16 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit q15 q8
     let q17 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q15) q9) (Real.log q16)
     let q18 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q15
     let q19 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.div OAI.NumberTheory.RankCircuits.Mist.kit q11 q15
     let q20 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q12 (Real.log q18)) (Real.log q19)
     let q21 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q9 (Real.log r)
     let q22 := @OAI.NumberTheory.RankCircuits.Tropic.Basis.mk OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 43) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 10)
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 4) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 1)
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 0) (fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) q5) fun (h : Nat) => q5)
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 2) (fun (h : Nat) => Real.log q2) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 3) (fun
       (h : Nat) => q10) fun (h : Nat) => q9))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 7) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 5) (fun
       (h : Nat) => q7) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 6) (fun (h : Nat) => q12) fun (h : Nat) =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q12 q7)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 8) (fun (h : Nat) => q14)
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 9) (fun (h : Nat) => Real.log q13) fun (h : Nat) => Real.log q15))))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 16) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 13)
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 11) (fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q15) q9)
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 12) (fun (h : Nat) => q17) fun (h : Nat) => Real.log q16)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit
       (nat_lit 14) (fun (h : Nat) => Real.log q18) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 15) (fun (h : Nat) =>
       OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q12 (Real.log q18))))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 19) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 17) (fun (h : Nat) => q20)
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 18) (fun (h : Nat) => Real.log q19) fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q5
       (Real.log r))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 20) (fun (h : Nat) => Real.log r) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit
       (nat_lit 21) (fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q7 (Real.log q2)) fun (h : Nat) => q21)))))
     have q23 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q22 0 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) q5) 43 rfl rfl
     have q24 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q22 1 q5 43 rfl rfl
     have q25 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q22 2 (Real.log q2) 43 rfl rfl
     have q26 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) q5
     have q27 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q23 _ _ q24 _ _ q25 q26
     have q28 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q22 3 q10 43 rfl rfl
     have q29 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q22 4 q9 43 rfl rfl
     have q30 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q22 5 q7 43 rfl rfl
     have q31 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q7 q9
     have q32 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q28 _ _ q29 _ _ q30 q31
     have q33 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q32
     have q34 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q27 _ q33
     have q35 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q22 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q22 q12 _
       (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q22 6 q12 43 rfl rfl) q7 _ q30 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q22 7 _ 43 rfl rfl) rfl)) _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ q22 _
       (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q22 q14 _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q22 8 q14 43 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q22 9 _ 43 rfl rfl) _ _
       (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q22 7 _ 43 rfl rfl) (@OAI.NumberTheory.RankCircuits.Tropic.Op.subRow _ _ _)) _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q22 _ _
       (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q22 10 _ 43 rfl rfl) q9 _ q29 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q22 11 _ 43 rfl rfl) rfl))
     have q36 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q34 _ q35
     have q37 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q22 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.req _ q22 _ _
       (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q22 9 _ 43 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q22 13 _ 43 rfl rfl) (@OAI.NumberTheory.RankCircuits.Mist.Rule.eq_log q13 q16 he))) _
       (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q22 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q22 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q22 14 _ 43 rfl rfl) _ _
       (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q22 10 _ 43 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q22 15 _ 43 rfl rfl) (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv q15)))
     have q38 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q22 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q22 q17 _
       (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q22 12 q17 43 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q22 13 _ 43 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q22 11 _ 43 rfl rfl)
       (@OAI.NumberTheory.RankCircuits.Tropic.Op.subRow _ _ _))) _ q37
     have q39 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.req _ q22 q5 _ q24 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q22 18 _ 43 rfl rfl)
       (@OAI.NumberTheory.RankCircuits.Mist.Rule.eq_log q4 q19 (@OAI.NumberTheory.RankCircuits.Mist.Abs.div H _ v _ _)))
     have q40 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q22 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q22 q20 _
       (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q22 17 q20 43 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q22 18 _ 43 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q22 16 _ 43 rfl rfl)
       (@OAI.NumberTheory.RankCircuits.Tropic.Op.subRow _ _ _))) _ q39
     have q41 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q22 q12 _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q22 6 q12 43 rfl rfl) _ _
       (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q22 14 _ 43 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q22 16 _ 43 rfl rfl) rfl) _ q40
     have q42 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q38 _ q41
     have q43 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q36 _ q42
     have q44 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofZero _ _ true q10 _ q43
     have q45 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q22 15 (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) 43 rfl rfl
     have q46 := @Eq.refl ℝ (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)
     have q47 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero _ _ true q46
     have q48 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q10 _ _ _ q45 q47
     have q49 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) false Real.log_one
     have q50 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q10 _ _ _ q25 q49
     have q51 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 15))) q48 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
       (Nat.pow 43 2)) q50
     have q52 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q44 _ q51
     have q53 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q2 q4
     have q55 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q22 22 q21 43 rfl rfl
     have q56 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q7 (Real.log q2)
     have q57 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q22 21 _ 43 rfl rfl) _ _ q25 _ _ q30 q56
     have q58 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q22 20 (Real.log r) 43 rfl rfl
     have q59 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q9 (Real.log r)
     have q60 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q55 _ _ q58 _ _ q29 q59
     have q61 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q60
     have q62 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q57 _ q61
     have q63 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log r)
     have q64 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q22 19 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log r)) 43 rfl rfl
     have q65 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q64 _ _ q58 _ _ q24 q63
     have q66 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q65 _ q62
     have q67 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q22 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q22 q14 _
       (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q22 8 q14 43 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q22 9 _ 43 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q22 7 _ 43 rfl rfl)
       (@OAI.NumberTheory.RankCircuits.Tropic.Op.subRow _ _ _))) _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q22 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q22 _ _
       (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q22 10 _ 43 rfl rfl) q9 _ q29 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q22 11 _ 43 rfl rfl) rfl))
     have q68 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q22 q12 _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q22 6 q12 43 rfl rfl) q7 _ q30 _ _
       (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q22 7 _ 43 rfl rfl) rfl) _ q67
     have q69 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q66 _ q68
     have q70 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q22 q17 _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q22 12 q17 43 rfl rfl) _ _
       (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q22 13 _ 43 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q22 11 _ 43 rfl rfl) (@OAI.NumberTheory.RankCircuits.Tropic.Op.subRow _ _ _)) _
       (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ q22 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.req _ q22 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q22 9 _ 43 rfl rfl) _ _
       (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q22 13 _ 43 rfl rfl) (@OAI.NumberTheory.RankCircuits.Mist.Rule.eq_log q13 q16 he)) _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q22 _ _
       (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q22 14 _ 43 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q22 10 _ 43 rfl rfl) _ _ q45 (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv q15)))
     have q71 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q22 q20 _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q22 17 q20 43 rfl rfl) _ _
       (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q22 18 _ 43 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q22 16 _ 43 rfl rfl) (@OAI.NumberTheory.RankCircuits.Tropic.Op.subRow _ _ _)) _
       (@OAI.NumberTheory.RankCircuits.Tropic.Lin.req _ q22 q5 _ q24 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q22 18 _ 43 rfl rfl) (@OAI.NumberTheory.RankCircuits.Mist.Rule.eq_log q4 q19
       (@OAI.NumberTheory.RankCircuits.Mist.Abs.div H _ v _ _)))
     have q72 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q22 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q22 q12 _
       (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q22 6 q12 43 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q22 14 _ 43 rfl rfl) _ _
       (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q22 16 _ 43 rfl rfl) rfl)) _ q71
     have q73 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q70 _ q72
     have q74 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q69 _ q73
     have q75 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofZero _ _ true q21 _ q74
     have q76 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero _ _ false q46
     have q77 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q21 _ _ _ q45 q76
     have q78 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q75 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 15)) q77
     have q79 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) true Real.log_one
     have q80 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q21 _ _ _ q25 q79
     have q81 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q4 r
     have q82 := OAI.NumberTheory.RankCircuits.Tropic.Op.ltNot OAI.NumberTheory.RankCircuits.Mist.kit q4 q2
     have q86 := OAI.NumberTheory.RankCircuits.Tropic.Op.divRow OAI.NumberTheory.RankCircuits.Mist.kit q11 q15
     have q88 := OAI.NumberTheory.RankCircuits.Tropic.Op.ltNot OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) q13
     have q90 := OAI.NumberTheory.RankCircuits.Mist.powFacts (DFunLike.coe v z) i.val
     have q91 := @OAI.NumberTheory.RankCircuits.Mist.Abs.basic H qi2 v z
     have q92 := OAI.NumberTheory.RankCircuits.Tropic.Op.impApp _ _ (And.left (And.right q90)) (And.left q91)
     let q94 := q11 * q6
     have q96 := fun (q87 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q11) =>
       have q89 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q11 true q87 :); have q93 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign OAI.NumberTheory.RankCircuits.Mist.kit q11 q6 q13
       (@Eq.refl ℝ q13) true false q89 q92 :); (@Iff.mp (0 < q94) (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q13) q88 hpos q93 :)
     have q98 := OAI.NumberTheory.RankCircuits.Mist.Rule.eq_sign _ _ true he
     have q99 := OAI.NumberTheory.RankCircuits.Mist.powFacts (DFunLike.coe v z) j.val
     have q100 := OAI.NumberTheory.RankCircuits.Tropic.Op.impApp _ _ (And.left (And.right q99)) (And.left q91)
     have q101 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q15 q18 rfl true true
     have q106 := fun (q97 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q18) =>
       have q102 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q18 true q97 :);
       have q103 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign OAI.NumberTheory.RankCircuits.Mist.kit q15 q8 q16 (@Eq.refl ℝ q16) true false (Iff.mp q101 q102) q100 :); have q104 := (@Iff.mpr
       (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q13) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q16) q98 q103 :);
       (@Iff.mp (0 < q94) (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q13) q88 hpos q104 :)
     have q107 := @OAI.NumberTheory.RankCircuits.Mist.Abs.basic H qi2 v (DFunLike.coe q3 (a i))
     have q108 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q15 q18 rfl true false
     have q109 := Iff.mpr q108 (@And.left _ _ (@OAI.NumberTheory.RankCircuits.Mist.Abs.basic H _ v _))
     have q110 := OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign OAI.NumberTheory.RankCircuits.Mist.kit q11 q18 q19 q86 false false (And.left q107) q109
     have q111 := @OAI.NumberTheory.RankCircuits.Mist.Abs.div H qi2 v (DFunLike.coe q3 (a i)) (DFunLike.coe q3 (a j))
     have q112 := OAI.NumberTheory.RankCircuits.Mist.Rule.eq_sign _ _ true q111
     have q116 := fun (q85 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q4) => have q113 := (@Iff.mp
       (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q4) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q19) q112 q85 :);
       have q114 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q110 q113 :); (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q11 q18 q19 q86 q96 q106 q114 :)
     have q124 := fun (q121 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q6) =>
       have q122 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign OAI.NumberTheory.RankCircuits.Mist.kit q11 q6 q13 (@Eq.refl ℝ q13) false true (And.left q107) q121 :);
       (@Iff.mp (0 < q94) (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q13) q88 hpos q122 :)
     have q125 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q6 q2
     have q126 := @Iff.mp (q6 ≤ 1) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q6 q2)) q125 hi
     have q127 := OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q6 q2 false q126 q124
     have q128 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q21 true _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q22 21 _ 43 rfl rfl) q127
     have q129 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q22 8 q14 43 rfl rfl
     have q134 := fun (q130 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q6) =>
       have q131 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q6 true q130 :);
       have q132 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign OAI.NumberTheory.RankCircuits.Mist.kit q11 q6 q13 (@Eq.refl ℝ q13) false true (And.left q107) q131 :);
       (@Iff.mp (0 < q94) (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q13) q88 hpos q132 :)
     have q135 := OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q11 q6 q13 rfl q96 q134
     have q136 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q135
     have q137 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q14 false q136
     have q138 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q21 _ _ _ q129 q137
     have q139 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 21))) q128 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
       (Nat.pow 43 8)) q138
     have q140 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q22 12 q17 43 rfl rfl
     have q142 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q15 q18 rfl false false
     have q147 := fun (q141 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q15) =>
       have q143 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q18 true (Iff.mpr q142 q141) :);
       have q144 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign OAI.NumberTheory.RankCircuits.Mist.kit q15 q8 q16 (@Eq.refl ℝ q16) true false (Iff.mp q101 q143) q100 :); have q145 := (@Iff.mpr
       (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q13) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q16) q98 q144 :);
       (@Iff.mp (0 < q94) (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q13) q88 hpos q145 :)
     have q153 := fun (q148 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q8) =>
       have q149 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q8 true q148 :); have q150 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ q15 _ q16 rfl false _ (@And.left _ _
       (@OAI.NumberTheory.RankCircuits.Mist.Abs.basic H _ v _)) q149 :); have q151 := (@Iff.mpr (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q13)
       (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q16) q98 q150 :);
       (@Iff.mp (0 < q94) (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q13) q88 hpos q151 :)
     have q154 := OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q15 q8 q16 rfl q147 q153
     have q155 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q154
     have q156 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q17 true q155
     have q157 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q21 _ _ _ q140 q156
     have q158 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q22 17 q20 43 rfl rfl
     have q159 := OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q11 q18 q19 q86 q96 q106
     have q160 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ q86 q159
     have q161 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q20 true q160
     have q162 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q21 _ _ _ q158 q161
     have q163 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 12))) q157 (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 17))) q162
     have q164 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q139 _ q163
     have q167 := OAI.NumberTheory.RankCircuits.Tropic.Op.ltNot OAI.NumberTheory.RankCircuits.Mist.kit r q8
     have q168 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q8 r
     have q170 := fun (q166 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q8 r)) => have q169 := (@Iff.mpr _
       (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q8 r)) q168 q166 :); (Iff.mp q167 hj q169 :)
     have q171 := OAI.NumberTheory.RankCircuits.Tropic.Op.ltNot OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) r
     have q172 := @Iff.mp (0 < r) (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true r) q171 hr
     have q173 := OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_s q8 r false q170 q172
     have q175 := fun (q54 : ¬OAI.NumberTheory.RankCircuits.Tropic.Op.le OAI.NumberTheory.RankCircuits.Mist.kit q2 q4) => have q83 := (OAI.NumberTheory.RankCircuits.Tropic.Op.impApp _ _ this (@Iff.mpr (q4 < 1) _ q82 q54) :);
       have q84 := (@Iff.mp _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q4 r)) q81 q83 :);
       have q117 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q4 r false q84 q116 :); have q118 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q21 true _ _ q64 q117 :);
       have q119 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 2))) q80 (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 19))) q118 :); have q120 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q78 _ q119 :);
       have q165 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q120 _ q164 :);
       (OAI.NumberTheory.RankCircuits.Tropic.Lin.finish OAI.NumberTheory.RankCircuits.Mist.kit q22 true q21 true (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 22)) q55 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 19))
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 20))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 1)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 21)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 2)))
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 5)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 22)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 20))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 4))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 6)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 5))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
          (Nat.pow 43 7)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 8)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 9))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
          (Nat.pow 43 7))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 10))
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 4))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 11))))))))
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 12)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 13))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
          (Nat.pow 43 11)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 9)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 13)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 14))
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 10))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 15)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 6))
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 14))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 16))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 17)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 18)))
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 16)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 1))
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 18)))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 15)))
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 2))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 19))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 21))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 8))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 12))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 17)))))) q165 0
          (@OAI.NumberTheory.RankCircuits.Tropic.checked _ q22 _ 43 rfl rfl) q173 :)
     have q176 := @Iff.mp _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q2 q4)) q53
       (Classical.byContradiction q175)
     have q181 := fun (q177 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q2) => have q178 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q6 q2 true q126 q177 :);
       have q179 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign OAI.NumberTheory.RankCircuits.Mist.kit q11 q6 q13 rfl false true (And.left q107) q178 :);
       (@Iff.mp (0 < q94) (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q13) q88 hpos q179 :)
     have q182 := OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q2 q4 false q176 q181
     have q183 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q10 true _ _ q23 q182
     have q184 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q14 true q136
     have q185 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood OAI.NumberTheory.RankCircuits.Mist.kit q22 true q10 true q14 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 8)) q129 q184
     have q186 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus OAI.NumberTheory.RankCircuits.Mist.kit q22 true q10 (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 0))) q183
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 8))) q185
     have q187 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q17 false q155
     have q188 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood OAI.NumberTheory.RankCircuits.Mist.kit q22 true q10 false q17 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 12)) q140 q187
     have q189 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q20 false q160
     have q190 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q10 _ _ _ q158 q189
     have q191 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus OAI.NumberTheory.RankCircuits.Mist.kit q22 true q10 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 12)) q188 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
       (Nat.pow 43 17)) q190
     have q192 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q186 _ q191
     have q193 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q52 _ q192
     let q195 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q6 q8
     have q196 := OAI.NumberTheory.RankCircuits.Tropic.Op.ltNot OAI.NumberTheory.RankCircuits.Mist.kit q8 q6
     have q197 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q6 q8
     have q199 := fun (q194 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q195) => have q198 := (@Iff.mpr _
       (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q195) q197 q194 :); (Iff.mp q196 hval q198 :)
     have q204 := fun (q200 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q8) => have q201 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ q15 _ q16 rfl false _ (@And.left _ _
       (@OAI.NumberTheory.RankCircuits.Mist.Abs.basic H _ v _)) q200 :); have q202 := (@Iff.mpr (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q13)
       (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q16) q98 q201 :);
       (@Iff.mp (0 < q94) (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q13) q88 hpos q202 :)
     have q205 := OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_s q6 q8 false q199 q204
     have q206 := OAI.NumberTheory.RankCircuits.Tropic.Lin.finish OAI.NumberTheory.RankCircuits.Mist.kit q22 true q10 true (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 3))
       (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 3 _ 43 rfl rfl) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 0)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
       (Nat.pow 43 2)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 3))
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 4))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 5)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 6))
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 5))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 7))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 8)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 9)))
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 7)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 10)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 4))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
       (Nat.pow 43 11))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 12)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 13))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 11))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 9)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 13))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 14)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 10)))
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 15))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 6)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 14))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 16)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 17)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 18))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 16))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 1))
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 18))))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 15))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 2)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 0))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 8))))
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 12)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 17))))) q193 0
       (@OAI.NumberTheory.RankCircuits.Tropic.checked _ q22 _ 43 rfl rfl) q205
     exact Classical.byContradiction (fun (q1 : ¬False) => q206))
  obtain ⟨i, hi, himax⟩ :=
    Finset.univ.exists_max_image (fun i => v (f i)) ⟨k, Finset.mem_univ k⟩
  have hp : 0 < v (f i) :=
    (v.pos (smul_ne_zero hk (pow_ne_zero _ hz0))).trans_le (himax k (Finset.mem_univ k))
  suffices v (∑ j, f j) = v (f i) by
    rw [hs, map_zero] at this
    exact hp.ne this
  apply hna.apply_sum_eq_of_lt (fun a => (v.map_neg a).symm) hi
  intro j hj hji
  refine (himax j hj).lt_of_ne fun he => ?_
  rcases hji.lt_or_gt with h | h
  · exact untied h (he.symm ▸ hp) he
  · exact untied h hp he.symm

/-- If the absolute value `v c` is an immediate predecessor of 1 over the base
field, and becomes an `n i`-th power upstairs for every `i`, with pairwise coprime
exponents, the field degree is at least their product. -/
theorem degree_bound [FiniteDimensional K H]
    (v : AbsoluteValue H ℝ) (hna : IsNonarchimedean v)
    (c : H) (hc : 0 < v c) (hc' : v c < 1)
    (gap : ∀ a : K, v (algebraMap K H a) < 1 → v (algebraMap K H a) ≤ v c)
    (n : ι → ℕ) (h : Pairwise fun i j => (n i).Coprime (n j))
    (roots : ∀ i, ∃ y : H, v y ^ n i = v c) :
    ∏ i, n i ≤ Module.finrank K H := by
  have step (s : Finset ι) : ∃ z : H, v z ^ (∏ i ∈ s, n i) = v c := by
    classical
    induction s using Finset.induction_on with
    | empty => exact ⟨c, by simp⟩
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi]
      obtain ⟨z, hz⟩ := ih
      obtain ⟨y, hy⟩ := roots i
      exact root_mul v hc.ne'
        (Nat.Coprime.prod_right (fun j hj => h (ne_of_mem_of_not_mem hj hi).symm)) hy hz
  obtain ⟨z, hz⟩ := step Finset.univ
  simpa using (root_indep v hna hc hc' gap hz).fintype_card_le_finrank

end Degree
end SAV.Inner
