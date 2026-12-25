-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Tactic.Ring

/-!
# Monomial normalization in a commutative group with zero
-/

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.EC.Monomial

noncomputable section

variable {M : Type*} [CommGroupWithZero M]

open Classical in
def val : (M →₀ ℤ) →ₗ[ℤ] Additive Mˣ :=
  Finsupp.lift _ _ _ fun x ↦ if h : x ≠ 0 then Additive.ofMul (Units.mk0 x h) else 0

def Good (x : M) (c : M → ℤ) : Prop :=
  ∃ f : M →₀ ℤ, ↑f = c ∧ (x ≠ 0 → (val f).toMul.val = x)

lemma atom (x : M) : Good x (fun i ↦ Finsupp.single x 1 i) :=
  ⟨_, rfl, by intro h; simp [val, h]⟩

lemma one (_ : M) : Good (1 : M) (fun _ ↦ 0) :=
  ⟨0, rfl, by simp⟩

variable {x y : M} {c d : M → ℤ}

lemma mul (hx : Good x c) (hy : Good y d) : Good (x*y) (fun i ↦ c i + d i) := by
  obtain ⟨f, rfl, hf⟩ := hx
  obtain ⟨g, rfl, hg⟩ := hy
  refine ⟨f+g, rfl, fun h ↦ ?_⟩
  simp [hf (left_ne_zero_of_mul h), hg (right_ne_zero_of_mul h)]

lemma inv (hx : Good x c) : Good x⁻¹ (fun i ↦ - c i) := by
  obtain ⟨f, rfl, hf⟩ := hx
  exact ⟨-f, rfl, fun h ↦ by simp [hf (by simpa using h)]⟩

lemma div (hx : Good x c) (hy : Good y d) : Good (x/y) (fun i ↦ c i + - d i) := by
  rw [div_eq_mul_inv]
  exact mul hx (inv hy)

lemma int_pow (hx : Good x c) (n : ℤ) : Good (x ^ n) (fun i ↦ n * c i) := by
  obtain ⟨f, rfl, hf⟩ := hx
  refine ⟨n • f, ?_, fun h ↦ ?_⟩
  · funext; simp
  by_cases hn : n = 0
  · simp [hn]
  rw [Ne, zpow_eq_zero_iff hn] at h
  simp [hf h]

lemma nat_pow (hx : Good x c) (n : ℕ) : Good (x ^ n) (fun i ↦ (n : ℤ) * c i) := by
  rw [← zpow_natCast]
  exact int_pow hx _

lemma prove (hx : Good x c) (hy : Good y d) (h : ∀ i, c i = d i) (h0 : x = 0 ↔ y = 0) : x = y := by
  obtain ⟨f, rfl, hf⟩ := hx
  obtain ⟨g, rfl, hg⟩ := hy
  have : f = g := Finsupp.ext h
  subst g
  by_cases hz : x = 0
  · exact hz.trans (h0.mp hz).symm
  · exact (hf hz).symm.trans (hg (h0.not.mp hz))

lemma cancel {a b : M} (e : a = b) (h : x*b = y*a) (ha : a ≠ 0) : x = y :=
  mul_right_cancel₀ ha (by rwa [←e] at h)

end

lemma int_pow_eq_zero {M : Type*} [CommGroupWithZero M] {x : M} {n : ℤ} :
    x ^ n = 0 ↔ x = 0 ∧ n ≠ 0 := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [zpow_eq_zero_iff hn]; simp [hn]


end OAI.NumberTheory.RankCircuits.EC.Monomial

namespace OAI.NumberTheory.RankCircuits.EC






end OAI.NumberTheory.RankCircuits.EC
