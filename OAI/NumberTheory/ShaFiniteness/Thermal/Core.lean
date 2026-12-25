-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Base
public import Mathlib.Order.Interval.Basic
public import Mathlib.Tactic.LinearCombination

/-!
## Lattice and parameter notation for thermal packing
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Thermal


section Lattice

/-- Submodularity for real functions. -/
def Submod {L : Type*} [Lattice L] (f : L → ℝ) : Prop :=
  ∀ x y, f (x ⊓ y) + f (x ⊔ y) ≤ f x + f y

/-- Dual to `Submod`. -/
def Supermod {L : Type*} [Lattice L] (f : L → ℝ) : Prop :=
  ∀ x y, f x + f y ≤ f (x ⊓ y) + f (x ⊔ y)

/-- A nonempty closed interval. We use these for binning by the optimum test. -/
abbrev Seg (L : Type*) [LE L] := NonemptyInterval L

namespace Seg

variable {L : Type*} [Lattice L] (I : Seg L) {x y : L}

/-- Interval with given endpoint inequality. -/
@[simps!] def mk (h : x ≤ y) : Seg L := ⟨(x, y), h⟩

lemma fst_mem : I.fst ∈ I := ⟨le_rfl, I.fst_le_snd⟩
lemma snd_mem : I.snd ∈ I := ⟨I.fst_le_snd, le_rfl⟩
lemma mem_mono {J : Seg L} (h : J ≤ I) (hx : x ∈ J) : x ∈ I :=
  ⟨h.1.trans hx.1, hx.2.trans h.2⟩

lemma inf_mem (hx : x ∈ I) (hy : y ∈ I) : x ⊓ y ∈ I :=
  ⟨le_inf hx.1 hy.1, inf_le_of_left_le hx.2⟩
lemma sup_mem (hx : x ∈ I) (hy : y ∈ I) : x ⊔ y ∈ I :=
  ⟨le_sup_of_le_left hx.1, sup_le hx.2 hy.2⟩

/-- Left subinterval ending at x. -/
@[simps!] def left (h : x ∈ I) : Seg L := mk h.1

/-- Right subinterval starting at x. -/
@[simps!] def right (h : x ∈ I) : Seg L := mk h.2

lemma left_le (h : x ∈ I) : I.left h ≤ I := ⟨le_rfl, h.2⟩
lemma right_le (h : x ∈ I) : I.right h ≤ I := ⟨h.1, le_rfl⟩

/-- Restriction of a cut to a segment. -/
def res (x : L) : L := I.fst ⊔ (x ⊓ I.snd)

lemma res_mem (x : L) : I.res x ∈ I := ⟨le_sup_left, sup_le I.fst_le_snd inf_le_right⟩

lemma res_eq (h : x ∈ I) : I.res x = x := by simp [res, h.1, h.2]

lemma res_mono : Monotone I.res := fun _ _ h => sup_le_sup_left (inf_le_inf_right _ h) _

section
variable [BoundedOrder L]

lemma top_fst : (⊤ : Seg L).fst = ⊥ := rfl
lemma top_snd : (⊤ : Seg L).snd = ⊤ := rfl
lemma mem_top (x : L) : x ∈ (⊤ : Seg L) := ⟨bot_le, le_top⟩

@[simp] lemma res_bot : I.res ⊥ = I.fst := by simp [res]
@[simp] lemma res_top : I.res ⊤ = I.snd := by simp [res, I.fst_le_snd]

end

/-- Increment across a segment. -/
def d (f : L → ℝ) : ℝ := f I.snd - f I.fst

lemma d_nonneg {f : L → ℝ} (h : Monotone f) : 0 ≤ I.d f :=
  sub_nonneg.mpr (h I.fst_le_snd)

lemma d_split (h : x ∈ I) (f : L → ℝ) :
    (I.left h).d f + (I.right h).d f = I.d f := by simp [d]

end Seg

/-- Superadditive quantity on intervals. -/
structure Budget {L : Type*} [Lattice L] (cost : Seg L → ℝ) : Prop where
  nn (I) : 0 ≤ cost I
  split (I : Seg L) {x : L} (h : x ∈ I) : cost (I.left h) + cost (I.right h) ≤ cost I

lemma Budget.mono {L : Type*} [Lattice L] {cost : Seg L → ℝ}
    (b : Budget cost) : Monotone cost := by
  intro I J h
  have h₁ := J.mem_mono h I.snd_mem
  have h₂ : I.fst ∈ J.left h₁ := ⟨h.1, I.fst_le_snd⟩
  have left := le_of_add_le_of_nonneg_left (b.split J h₁) (b.nn _)
  exact (le_of_add_le_of_nonneg_right (b.split _ h₂) (b.nn _)).trans left

end Lattice

open scoped BigOperators

/-- Alphabet size. -/
def N (ι : Type*) [Fintype ι] : ℝ := Fintype.card ι

theorem N_pos (ι : Type*) [Fintype ι] [Nonempty ι] : 0 < N ι := by
  exact Nat.cast_pos.mpr Fintype.card_pos

section
variable {ι : Type*} [Fintype ι] {f g : ι → ℝ} {a : ℝ}

lemma avg_le (h : ∀ i, f i ≤ g i) : (𝔼 i, f i) ≤ 𝔼 i, g i :=
  Finset.expect_le_expect fun i _ => h i
lemma avg_nn (h : ∀ i, 0 ≤ f i) : 0 ≤ 𝔼 i, f i :=
  Finset.expect_nonneg fun i _ => h i
lemma avg_congr (h : ∀ i, f i = g i) : (𝔼 i, f i) = 𝔼 i, g i := by rw [funext h]
lemma N_mul_avg (f : ι → ℝ) : N ι * (𝔼 i, f i) = ∑ i, f i := by
  simp [N]
lemma single_le_avg (h : ∀ i, 0 ≤ f i) (i : ι) : f i ≤ N ι * (𝔼 i, f i) := by
  rw [N_mul_avg]
  exact Finset.single_le_sum (fun i _ => h i) (Finset.mem_univ i)

variable [Nonempty ι]

lemma avg_le_const (h : ∀ i, f i ≤ a) : (𝔼 i, f i) ≤ a :=
  Finset.expect_le Finset.univ_nonempty (fun i _ => h i)
lemma le_avg (h : ∀ i, a ≤ f i) : a ≤ 𝔼 i, f i :=
  Finset.le_expect Finset.univ_nonempty (fun i _ => h i)
end

section

variable (p : Param)

/-- Thermal exponents `ρ`, `θ` sum to one. -/
def θ : ℝ := 1 / p.P^80

def ρ : ℝ := 1 - θ p

/-- Scale relating margin and slope. -/
def K : ℝ := 1 / ρ p + 1 / θ p

/-- Probe cap. -/
def M : ℝ := p.P^2

/-- Slack parameter for near-extremality. -/
def δ : ℝ := 1 / p.P^1000

lemma ρ_add_θ : ρ p + θ p = 1 := sub_add_cancel _ _
lemma θ_pos : 0 < θ p := one_div_pos.mpr (pow_pos p.P_pos _)

lemma ρ_half : 1/2 < ρ p := by
  unfold ρ; rw [lt_sub_comm]; (set_option backward.isDefEq.respectTransparency false in
                               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                               have q3 := HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _)))
                                 (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) HeckeWeil.Money.LogConst.lower
                               have q4 := HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _)))
                                 (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) HeckeWeil.Money.LogConst.upper
                               have q5 := HeckeWeil.Money.payLeaf 69320000 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                               have q6 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48045692 1) _ q5
                               let q8 : ℝ := Nat.cast p.t
                               let q9 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q8
                               have q14 := fun (q7 : q9 ≤ 0) (q10 : 0 < q8) => have q13 := (fun (q11 : 0 < Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) => HeckeWeil.Money.absurdLt _ _ (HeckeWeil.Money.DB.mulPP _ _ q11 q10) q7 :);
                                 (HeckeWeil.Money.refuteLt _ _ q13 :)
                               let q16 : ℝ := Nat.cast (Param.r p)
                               let q17 := q16 ^ 100
                               let q18 := Real.log q17
                               let q19 := Real.log q16
                               let q20 := q17 ^ 80
                               let q21 := Real.log q20
                               let q22 := HeckeWeil.Money.scale 80 q18
                               let q23 := Real.log q20⁻¹
                               let q24 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q8)
                               let q25 := HeckeWeil.Money.scale 2048 q9
                               let q29 := Real.log q8
                               let q40 := HeckeWeil.Money.scale 200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000152504000 q9
                               let q41 := q40 + HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019063 (Real.log 1)
                               have q42 := HeckeWeil.Money.payLeaf 0 200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000152504000 q19
                               let q43 := HeckeWeil.Money.scale 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001525040 q18
                               have q44 := HeckeWeil.Money.payRight _ _ _ q41 _ (HeckeWeil.Money.payRight _ _ _ q43 _ q42)
                               have q45 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 1733
                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019063
                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q44
                               let q46 := HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019063 q21
                               let q47 := q46 + HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019063 q23
                               let q48 := HeckeWeil.Money.scale 200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000152504000 q24
                               let q49 := q48 + HeckeWeil.Money.scale 1733 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                               let q50 := HeckeWeil.Money.scale 1733 (Real.log q9)
                               let q51 := q50 + HeckeWeil.Money.scale 1733 q29
                               let q52 := q51 + (HeckeWeil.Money.scale 1733 (Real.log (Real.exp
                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019063
                                 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)))
                               let q53 := q47 + q49 + q52
                               let q54 := q43 + HeckeWeil.Money.scale 0 q19
                               let q55 := q41 + q54
                               let q56 := HeckeWeil.Money.scale 17330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 1733
                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019063
                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q55
                               let q57 := q41 + (q43 + HeckeWeil.Money.scale 200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000152504000 q19)
                               let q58 := HeckeWeil.Money.scale 17330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 1733
                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019063
                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q57 + q53
                               have q59 := HeckeWeil.Money.payScale 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001525040 100 (q56 + q53) q58 q19 (HeckeWeil.Money.payLeft _ _ _ q53 _ q45)
                               have q60 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 1733
                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019063
                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payRight 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001525040 q54 _ q41 q18
                                 (@HeckeWeil.Money.payLeft 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001525040 q43 _ _ q18
                                 (@HeckeWeil.Money.payLeaf 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001525040 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001525040 q18)))
                               have q62 := HeckeWeil.Money.payLeft _ _ _ q52 _ (@HeckeWeil.Money.payLeft 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019063 q47 _ q49 q21
                                 (@HeckeWeil.Money.payLeft 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019063 q46 _ _ q21
                                 (@HeckeWeil.Money.payLeaf 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019063 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019063 q21)))
                               have q64 := HeckeWeil.Money.payLeaf 0 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019063 q23
                               have q65 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038126 q21) _ q64
                               have q66 := HeckeWeil.Money.payLeft _ _ _ q52 _ (HeckeWeil.Money.payLeft _ _ _ q49 _ q65)
                               have q67 := HeckeWeil.Money.payLeaf 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019063 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019063 q21
                               let q68 := HeckeWeil.Money.scale 0 q23
                               have q69 := HeckeWeil.Money.payLeft _ _ _ q49 _ (HeckeWeil.Money.payLeft _ _ _ q68 _ q67)
                               have q70 := HeckeWeil.Money.payRight _ _ _ q56 _ (HeckeWeil.Money.payLeft _ _ _ q52 _ q69)
                               let q73 := q46 + q68
                               let q74 := q73 + q49
                               let q75 := q74 + q52
                               have q76 := HeckeWeil.Money.payLeaf 0 17330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                               have q77 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1733
                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019063
                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q76
                               have q78 := HeckeWeil.Money.payLeft _ _ _ q75 _ (HeckeWeil.Money.payLeft _ _ _ q55 _ q77)
                               let q79 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1733
                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019063
                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q55
                               let q80 := q79 + q75
                               have q81 := HeckeWeil.Money.payScale 1733 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q80 (q56 + q75) 1 q78
                               have q82 := HeckeWeil.Money.payLeaf 1733 1733 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                               have q83 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019063 (Real.log
                                 (HeckeWeil.Money.NormLemma.qp 1 0))) _ q82
                               have q84 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q83
                               have q85 := HeckeWeil.Money.payLeft _ _ _ q75 _ (HeckeWeil.Money.payLeft _ _ _ q55 _ q84)
                               have q86 := HeckeWeil.Money.payScale 1733 1 q80 (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 3466
                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019063
                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q55 + q75) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q85
                               have q88 := HeckeWeil.Money.payLeaf 1733 1733 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                               have q89 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019063 (Real.log
                                 (HeckeWeil.Money.NormLemma.qp 0 1))) _ q88
                               have q90 := HeckeWeil.Money.payRight _ _ _ q74 _ (HeckeWeil.Money.payRight _ _ _ q51 _ q89)
                               have q92 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1733
                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019063
                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payLeft 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019063 q41 _ q54 _
                                 (@HeckeWeil.Money.payRight 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019063 _ _ q40 _
                                 (@HeckeWeil.Money.payLeaf 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019063 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019063 _)))
                               let q93 := q74 + (q51 + (HeckeWeil.Money.scale 3466 (Real.log (Real.exp
                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019063
                                 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1))))
                               have q95 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1733
                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038126
                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payLeft 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019063 q41 _ q54 _
                                 (@HeckeWeil.Money.payRight 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019063 _ _ q40 _
                                 (@HeckeWeil.Money.payLeaf 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019063 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019063 _)))
                               have q96 := HeckeWeil.Money.payLeaf 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019063 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019063
                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                               have q97 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1733
                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q96
                               have q98 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q97
                               have q99 := HeckeWeil.Money.payLeft _ _ _ (q40 + HeckeWeil.Money.scale 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038126 (Real.log 1) + q54) _ q98
                               have q100 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q93 _ q99)
                               have q101 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q93 _ q95) q100
                               have q102 := HeckeWeil.Money.payLeaf 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019063 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019063
                                 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1))
                               have q103 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3466 (Real.log (Real.exp
                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q102
                               have q104 := HeckeWeil.Money.payRight _ _ _ q74 _ (HeckeWeil.Money.payRight _ _ _ q51 _ q103)
                               have q105 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1733
                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038126
                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q55) _ q104
                               have q108 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1733
                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038126
                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payLeft 200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000152504000 _ q41 q54 q9
                                 (@HeckeWeil.Money.payLeft 200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000152504000 _ q40 _ q9
                                 (@HeckeWeil.Money.payLeaf 0 200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000152504000 q9)))
                               let q109 := q51 + (HeckeWeil.Money.scale 3466 (Real.log (Real.exp
                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038126
                                 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)))
                               have q110 := HeckeWeil.Money.payLeft _ _ _ (q74 + q109) _ q108
                               have q111 := HeckeWeil.Money.payLeft _ _ _ q109 _ (@HeckeWeil.Money.payRight 200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000152504000 q49 _ q73 q24
                                 (@HeckeWeil.Money.payLeft 200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000152504000 q48 _ _ q24
                                 (@HeckeWeil.Money.payLeaf 200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000152504000 200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000152504000 q24)))
                               let q112 := HeckeWeil.Money.scale 0 q9
                               let q113 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1733
                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038126
                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (q112 + HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019063 (Real.log 1) + q54)
                               have q115 := HeckeWeil.Money.payLeaf 0 1733 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                               let q116 := HeckeWeil.Money.scale 400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000305008000 q24
                               have q117 := HeckeWeil.Money.payRight _ _ _ q73 _ (HeckeWeil.Money.payRight _ _ _ q116 _ q115)
                               have q118 := HeckeWeil.Money.payLeft _ _ _ (q50 + HeckeWeil.Money.scale 0 q29 + (HeckeWeil.Money.scale 3466 (Real.log (Real.exp
                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038126
                                 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)))) _ q117
                               have q119 := HeckeWeil.Money.payRight _ _ _ q50 _ (HeckeWeil.Money.payLeaf 0 1733 q29)
                               have q120 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3466 (Real.log (Real.exp
                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038126
                                 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1))) _ q119
                               have q121 := HeckeWeil.Money.payRight _ _ _ (q73 + (q116 + HeckeWeil.Money.scale 1733 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) _ q120
                               have q122 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q113 _ q118) (HeckeWeil.Money.payRight _ _ _ q113 _ q121)
                               let q123 := q116 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                               let q124 := q73 + q123
                               have q125 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q29) _ (HeckeWeil.Money.payLeaf 1733 1733 (Real.log q9))
                               have q126 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3466 (Real.log (Real.exp
                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038126
                                 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1))) _ q125
                               have q127 := HeckeWeil.Money.payRight _ _ _ q113 _ (HeckeWeil.Money.payRight _ _ _ q124 _ q126)
                               have q129 := HeckeWeil.Money.payLeft _ _ _ q123 _ (@HeckeWeil.Money.payRight 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019063 q68 _ q46 q23 q64)
                               let q130 := HeckeWeil.Money.scale 3466 (Real.log q9)
                               have q131 := HeckeWeil.Money.payLeft _ _ _ (q130 + HeckeWeil.Money.scale 0 q29 + (HeckeWeil.Money.scale 3466 (Real.log (Real.exp
                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019063
                                 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)))) _ q129
                               let q133 := q47 + q123
                               have q134 := HeckeWeil.Money.payRight _ _ _ q130 _ (HeckeWeil.Money.payLeaf 0 1733 q29)
                               have q135 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1733 (Real.log (Real.exp
                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019063
                                 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1))) _ q134
                               have q136 := HeckeWeil.Money.payRight _ _ _ q113 _ (HeckeWeil.Money.payRight _ _ _ q133 _ q135)
                               let q139 := q130 + HeckeWeil.Money.scale 1733 q29 + (HeckeWeil.Money.scale 1733 (Real.log (Real.exp
                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019063
                                 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)))
                               have q140 := HeckeWeil.Money.payLeft _ _ _ q139 _ (@HeckeWeil.Money.payRight 200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000152504000 _ q123 q47 q24
                                 (@HeckeWeil.Money.payLeft 200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000152504000 q48 q116 _ q24
                                 (@HeckeWeil.Money.payLeaf 200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000152504000 200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000152504000 q24)))
                               have q142 := HeckeWeil.Money.payLeaf 0 200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000152504000 q9
                               have q143 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019063 (Real.log 1)) _ q142
                               have q144 := HeckeWeil.Money.payLeft _ _ _ (q43 + HeckeWeil.Money.scale 200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000152504000 q19) _ q143
                               have q145 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1733
                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038126
                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q144
                               let q146 := q47 + (q48 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
                               let q147 := q146 + q139
                               have q149 := HeckeWeil.Money.payLeaf 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019063 19063 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                               have q150 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1733
                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q149
                               have q151 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q150
                               let q152 := q146 + q52
                               have q153 := HeckeWeil.Money.payLeft _ _ _ q152 _ (HeckeWeil.Money.payLeft _ _ _ q57 _ q151)
                               let q154 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1733
                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019063
                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q57
                               let q155 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1733
                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038126
                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q57
                               have q156 := HeckeWeil.Money.payScale 1733 11 (q154 + q152) (q155 + q152) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q153
                               have q157 := HeckeWeil.Money.payRight _ _ _ q155 _ (@HeckeWeil.Money.payRight 1733 q52 q139 q146 _ (@HeckeWeil.Money.payLeft 1733 q51 _ _ _ (@HeckeWeil.Money.payLeft 1733 q50 q130 _ _
                                 (HeckeWeil.Money.payLeaf 1733 1733 (Real.log q9)))))
                               have q158 := HeckeWeil.Money.payRight _ _ _ q154 _ (@HeckeWeil.Money.payLeft 1733 q146 _ q52 _ (@HeckeWeil.Money.payRight 1733 _ q49 q47 _ (@HeckeWeil.Money.payRight 1733 _ _ q48 _ q115)))
                               have q159 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                               have q162 := HeckeWeil.Money.payLeaf 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019063 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                               have q163 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1733
                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q162
                               have q164 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q163
                               have q165 := HeckeWeil.Money.payLeft _ _ _ q53 _ (HeckeWeil.Money.payLeft _ _ _ q57 _ q164)
                               let q166 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1733
                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019063
                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q57 + q53
                               have q167 := HeckeWeil.Money.payScale 2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 10000 q166 (q154 + q53) (Real.log
                                 (HeckeWeil.Money.NormLemma.qp 1 0)) q165
                               have q168 := HeckeWeil.Money.payScale 2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 6932 q166 q58 1
                                 (@HeckeWeil.Money.payLeft 17330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q53 _
                                 (@HeckeWeil.Money.payLeft 17330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q57 _ q77))
                               have q173 := fun (q15 : q18 = HeckeWeil.Money.scale 100 q19 → q21 = q22 → q23 = -q21 → Real.log 1 = 0 → Real.log (HeckeWeil.Money.NormLemma.qp 0 1) = Real.log 1 + -Real.log
                                 (HeckeWeil.Money.NormLemma.qp 1 0) → q24 = q9 → Real.log (HeckeWeil.Money.NormLemma.qp 0 1) ≤ q23 → q24 ≤ q19 → 0 < q9 → q25 ≤ Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (q26 : q24 ≤ q19) (q27 : q24 = q9)
                                 (q28 : Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q29) (q30 : Real.log
                                 (HeckeWeil.Money.NormLemma.qp 0 1) ≤ q23) (q31 : Real.log (HeckeWeil.Money.NormLemma.qp 0 1) = Real.log 1 + -Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (q32 : HeckeWeil.Money.scale 10000 (Real.log
                                 (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q33 : Real.log 1 = 0) (q34 : Real.log (Real.exp
                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                 (q35 : HeckeWeil.Money.scale 1
                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
                                 (q36 : q23 = -q21) (q37 : q21 = q22) (q38 : q18 = HeckeWeil.Money.scale 100 q19) => have q61 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q59 (HeckeWeil.Money.payLeft _ _ _ q53 _ q60)
                                 (HeckeWeil.Money.flipEq _ _ q38) :); have q63 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                 (@HeckeWeil.Money.payScale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019063 80 _ _ q18 (HeckeWeil.Money.payLeft _ _ _ q53 _ q60))
                                 (HeckeWeil.Money.payRight _ _ _ q56 _ q62) (HeckeWeil.Money.flipEq _ _ q37) :); have q71 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q56 _ q66) (HeckeWeil.Money.payNeg _ _ _ _ q70)
                                 (@HeckeWeil.Money.weakenEq q23 _ q36) :); have q72 := (HeckeWeil.Money.stepLL _ _ _ q61 (HeckeWeil.Money.stepLL _ _ _ q63 q71) :); have q87 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q81 q86
                                 (@HeckeWeil.Money.flipEq _ _ q35) :); have q91 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q85 (HeckeWeil.Money.payRight _ _ _ q79 _ q90) (@HeckeWeil.Money.flipEq _ _ q34) :);
                                 have q94 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019063 _)
                                 (HeckeWeil.Money.payLeft _ _ _ q93 _ q92) (HeckeWeil.Money.flipEq _ _ q33) :); have q106 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q101 q105 (@HeckeWeil.Money.flipEq _ _ q31) :);
                                 have q107 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q87 q91) (HeckeWeil.Money.stepLL _ _ _ q94 q106) :); have q114 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q110
                                 (HeckeWeil.Money.payRight _ _ _ q113 _ q111) (HeckeWeil.Money.flipEq _ _ q27) :); have q132 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                 (@HeckeWeil.Money.payRight 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019063 _ _ q113 _
                                 (@HeckeWeil.Money.payRight 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019063 _ _ q124 _
                                 (@HeckeWeil.Money.payRight 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019063 _ _ _ _ q103))) (HeckeWeil.Money.payRight _ _ _ q113 _ q131) q30 :);
                                 have q137 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1733 _ _ q113 _ (@HeckeWeil.Money.payRight 1733 _ _ _ _ (@HeckeWeil.Money.payRight 1733 _ _ _ _ q89))) q136 q28 :);
                                 have q141 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q113 _ q140)
                                 (@HeckeWeil.Money.payLeft 200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000152504000 q113 _ _ q19
                                 (@HeckeWeil.Money.payRight 200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000152504000 _ _ _ q19
                                 (@HeckeWeil.Money.payRight 200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000152504000 q54 _ _ q19 (HeckeWeil.Money.payRight _ _ _ q43 _ q42)))) q26 :);
                                 have q172 := (fun (q39 : 0 < q9) => have q128 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q122 q127 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.mulLogP _ q8 q39)) :);
                                 have q138 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q114 q128) (HeckeWeil.Money.stepLL _ _ _ q132 q137) :); have q148 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                 (@HeckeWeil.Money.payZero 200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000152504000 _) (HeckeWeil.Money.payLeft _ _ _ q147 _ q145) q39 :);
                                 have q160 := (HeckeWeil.Money.Bridge.cmpLe _ q25 _ (@HeckeWeil.Money.Bridge.dyadic _ q9 _ (@HeckeWeil.Money.Bridge.right q9) 11) _ _ _ q159 q39 (q15 q38 q37 q36 q33 q31 q27 q30 q26 q39) :);
                                 have q161 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q156 q157) q158 q160 :); have q169 := (HeckeWeil.Money.stepLT _ _ _ q161
                                 (HeckeWeil.Money.payLt _ _ _ _ _ _ q167 q168 q32) :); have q170 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q141 q148) q169 :); have q171 := (HeckeWeil.Money.stepLT _ _ _
                                 (HeckeWeil.Money.stepLL _ _ _ q72 q107) (HeckeWeil.Money.stepLT _ _ _ q138 q170) :); (HeckeWeil.Money.crash _ q171 :) :); (HeckeWeil.Money.refuteLt _ _ q172 :)
                               let q184 := HeckeWeil.Money.scale 8000 q9
                               let q185 := HeckeWeil.Money.scale 1 (Real.log 1) + q22
                               let q186 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q184 + q185
                               let q187 := HeckeWeil.Money.scale 8000 q24
                               let q188 := q187 + HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1))
                               let q189 := HeckeWeil.Money.scale 1 q23 + q188
                               let q190 := HeckeWeil.Money.scale 1 q21
                               have q191 := HeckeWeil.Money.payLeft _ _ _ q190 _ (HeckeWeil.Money.payLeaf 0 8000 q19)
                               have q192 := HeckeWeil.Money.payRight _ _ _ q186 _ (HeckeWeil.Money.payLeft _ _ _ q189 _ q191)
                               let q193 := HeckeWeil.Money.scale 0 q19 + q190
                               let q194 := q193 + q189
                               let q195 := HeckeWeil.Money.scale 8000 q19 + q190 + q189
                               let q196 := q186 + q195
                               have q197 := HeckeWeil.Money.payScale 80 100 (q186 + q194) q196 q19 q192
                               have q198 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 80 80 q18)
                               have q199 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q184) _ q198
                               have q201 := HeckeWeil.Money.payRight _ _ _ q186 _ (@HeckeWeil.Money.payLeft 1 q193 _ q189 q21 (@HeckeWeil.Money.payRight 1 q190 _ _ q21 (@HeckeWeil.Money.payLeaf 1 1 q21)))
                               have q203 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q19 + HeckeWeil.Money.scale 2 q21) _ (@HeckeWeil.Money.payLeft 1 q68 _ q188 q23 (@HeckeWeil.Money.payLeaf 0 1 q23))
                               have q204 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q19) _ (HeckeWeil.Money.payLeaf 1 1 q21)
                               have q205 := HeckeWeil.Money.payLeft _ _ _ (q68 + q188) _ q204
                               have q206 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q186 _ q205)
                               let q208 := q193 + (q68 + q188)
                               have q209 := HeckeWeil.Money.payLeft _ _ _ q22 _ (HeckeWeil.Money.payLeaf 1 1 (Real.log 1))
                               have q210 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q184) _ q209
                               have q212 := HeckeWeil.Money.payLeaf 1 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                               have q213 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2 (Real.log 1) + q22) _ (HeckeWeil.Money.payLeft _ _ _ q184 _ q212)
                               have q214 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q208 _ q213)
                               have q215 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ q208 _ (@HeckeWeil.Money.payRight 1 q185 _ _ _ q209)) q214
                               have q216 := HeckeWeil.Money.payRight _ _ _ q193 _ (@HeckeWeil.Money.payRight 1 q188 _ q68 _ (@HeckeWeil.Money.payRight 1 _ _ q187 _ (@HeckeWeil.Money.payLeaf 1 1 _)))
                               have q217 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q184 + q185) _ q216
                               have q221 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 8000 q9)
                               have q222 := HeckeWeil.Money.payLeft _ _ _ (q193 + (q68 + (q187 + HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1))))) _ (HeckeWeil.Money.payLeft _ _ _ q185 _ q221)
                               have q223 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1))) _ (HeckeWeil.Money.payLeaf 8000 8000 q24)
                               have q224 := HeckeWeil.Money.payRight _ _ _ q193 _ (HeckeWeil.Money.payRight _ _ _ q68 _ q223)
                               let q225 := HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q112 + q185
                               have q227 := HeckeWeil.Money.payLeaf 1 1 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1))
                               have q228 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16000 q24) _ q227
                               have q229 := HeckeWeil.Money.payRight _ _ _ q193 _ (HeckeWeil.Money.payRight _ _ _ q68 _ q228)
                               have q230 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 16000 q24 + HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1))) _ (HeckeWeil.Money.payLeaf 0 1 q23)
                               have q231 := HeckeWeil.Money.payRight _ _ _ q225 _ (HeckeWeil.Money.payRight _ _ _ q193 _ q230)
                               have q233 := HeckeWeil.Money.payRight _ _ _ q225 _ (@HeckeWeil.Money.payRight 8000 q189 _ q193 q24 (@HeckeWeil.Money.payRight 8000 q188 _ _ q24 (@HeckeWeil.Money.payLeft 8000 q187 _ _ q24
                                 (HeckeWeil.Money.payLeaf 8000 8000 q24))))
                               have q234 := HeckeWeil.Money.payRight _ _ _ q225 _ (HeckeWeil.Money.payLeft _ _ _ q189 _ q191)
                               have q235 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 5952 q9)
                               have q236 := HeckeWeil.Money.payLeft _ _ _ q195 _ (HeckeWeil.Money.payLeft _ _ _ q185 _ q235)
                               have q238 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 5952 2048 q9)
                               have q239 := HeckeWeil.Money.payLeft _ _ _ q195 _ (HeckeWeil.Money.payLeft _ _ _ q185 _ q238)
                               have q240 := HeckeWeil.Money.payScale 1 2048 (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 5952 q9 + q185 + q195) q196 q9 q239
                               have q246 := fun (q174 : q18 = HeckeWeil.Money.scale 100 q19) (q175 : q21 = q22) (q176 : q23 = -q21) (q177 : Real.log 1 = 0) (q178 : Real.log (HeckeWeil.Money.NormLemma.qp 0 1) = Real.log 1 + -Real.log
                                 (HeckeWeil.Money.NormLemma.qp 1 0)) (q179 : q24 = q9) (q180 : Real.log (HeckeWeil.Money.NormLemma.qp 0 1) ≤ q23) (q181 : q24 ≤ q19) (q182 : 0 < q9) => have q200 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q197
                                 (HeckeWeil.Money.payLeft _ _ _ q194 _ q199) (HeckeWeil.Money.flipEq _ _ q174) :); have q202 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 80 _ _ q18
                                 (HeckeWeil.Money.payLeft _ _ _ q194 _ q199)) q201 (HeckeWeil.Money.flipEq _ _ q175) :); have q207 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q186 _ q203) q206
                                 (@HeckeWeil.Money.weakenEq q23 _ q176) :); have q211 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 1 _) (HeckeWeil.Money.payLeft _ _ _ q208 _ q210) (HeckeWeil.Money.flipEq _ _ q177) :);
                                 have q218 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q215 q217 (@HeckeWeil.Money.flipEq _ _ q178) :); have q219 := (HeckeWeil.Money.stepLL _ _ _ q207 (HeckeWeil.Money.stepLL _ _ _ q211 q218) :);
                                 have q220 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q200 q202) q219 :); have q226 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q222 (HeckeWeil.Money.payRight _ _ _ q225 _ q224)
                                 (HeckeWeil.Money.flipEq _ _ q179) :); have q232 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q225 _ q229) q231 q180 :); have q237 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                 (@HeckeWeil.Money.payZero 5952 _) q236 q182 :); have q245 := (fun (q183 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) < q25) => have q241 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                 (@HeckeWeil.Money.payLeft 1 _ _ q195 _ (@HeckeWeil.Money.payLeft 1 _ _ q185 _ (@HeckeWeil.Money.payLeft 1 _ _ _ _ q212))) q240 q183 :); have q242 := (HeckeWeil.Money.stepLT _ _ _
                                 (HeckeWeil.Money.payLe _ _ _ _ _ _ q233 q234 q181) (HeckeWeil.Money.stepTT _ _ _ q237 q241) :); have q243 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q226 q232) q242 :);
                                 (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q220 q243) :) :); (HeckeWeil.Money.refuteLt _ _ q245 :)
                               have q247 := HeckeWeil.Money.DB.rpPos _ q8 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                               have q248 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q8)
                               have q249 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) p.t) q248
                               have q250 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 p.t) q249
                               have q251 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q16) q250
                               have q252 := HeckeWeil.Money.Translate.yes _ _ q251 (Param.r_eq p)
                               have q253 := HeckeWeil.Money.DB.logPosLe _ _ q247 (HeckeWeil.Money.flipEq _ _ q252)
                               have q254 := HeckeWeil.Money.NormLemma.ticomm q8 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                               have q255 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                               have q256 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                               have q257 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
                                 (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                 (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                               have q258 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q257
                               have q259 := HeckeWeil.Money.NormLemma.tr _ _ _ q258 (@HeckeWeil.Money.NormLemma.ti1' _)
                               have q260 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q259
                               have q261 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q260) (HeckeWeil.Money.NormLemma.rr q8)
                               have q262 := HeckeWeil.Money.Translate.yes _ _ q261 (Param.t_big p)
                               have q263 := HeckeWeil.Money.DB.logPosLe _ _ (@Real.exp_pos _) q262
                               have q264 := HeckeWeil.Money.Translate.rdiv 1 (Param.P p ^ 80)
                               have q265 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q16) (HeckeWeil.Money.NormLemma.qp_nat 99)
                               have q266 := HeckeWeil.Money.NormLemma.tr _ _ _ q265 (HeckeWeil.Money.NormLemma.rpnat q16 99)
                               have q267 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q16 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X p) 100) q266
                               have q268 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q267 (HeckeWeil.Money.NormLemma.qp_nat 79)
                               have q269 := HeckeWeil.Money.NormLemma.tr _ _ _ q268 (HeckeWeil.Money.NormLemma.rpnat q17 79)
                               have q270 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (Param.X p ^ OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 80)))) _ (HeckeWeil.Money.Translate.rpowN (Param.P p) 80) q269
                               have q271 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q270)
                               have q272 := HeckeWeil.Money.NormLemma.tr _ _ _ q271 (HeckeWeil.Money.NormLemma.ti1' (q20⁻¹))
                               have q273 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (HeckeWeil.Money.NormLemma.qp_nat 1)
                               have q274 := HeckeWeil.Money.NormLemma.tr _ _ _ q273 (HeckeWeil.Money.NormLemma.qp_inv 1 0)
                               have q275 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) q274
                               have q276 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 1)
                               have q277 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 2) (HeckeWeil.Money.NormLemma.tr _ _ _ q275 q276)
                               have q278 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q277)
                               have q279 := HeckeWeil.Money.NormLemma.plsub 1 _ _ (HeckeWeil.Money.NormLemma.qp_add 0 1 0 1 0 0 rfl)
                               have q280 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rsub 1 (1 / 2)) (HeckeWeil.Money.NormLemma.tr _ _ _ q278 q279)
                               have q281 := HeckeWeil.Money.Translate.r_lt (θ p) _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q264 q272) q280
                               have q284 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
                               have q289 := fun (q1 : ¬θ p < 1 - 1 / 2) => have q282 := (HeckeWeil.Money.refuteLt _ _ (HeckeWeil.Money.Translate.no _ _ q281 q1) :); have q283 := (HeckeWeil.Money.DB.logPosLe _ _
                                 (HeckeWeil.Money.NormLemma.qp_pos 0 1) q282 :); have q285 := (HeckeWeil.Money.protectCut _ q173 (HeckeWeil.Money.protectCut _ q246) q253 (HeckeWeil.Money.DB.rpLog _ _ _ q254 q255) q263 q283
                                 (HeckeWeil.Money.LogConst.ratLog 0 1) HeckeWeil.Money.LogConst.upper Real.log_one (@Real.log_exp _) q284 (Real.log_inv q20) (HeckeWeil.Money.DB.powLog q17 80) (HeckeWeil.Money.DB.powLog q16 100) :);
                                 have q286 := (HeckeWeil.Money.protectCut _ q14 q285 (@HeckeWeil.Money.stepTL _ _ q8 (@Real.exp_pos _) q262) :); have q287 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q6 (@HeckeWeil.Money.payZero 10000 _) q286 :);
                                 have q288 := (HeckeWeil.Money.stepTT _ _ _ q3 (HeckeWeil.Money.stepTL _ _ _ q4 q287) :); (HeckeWeil.Money.crash _ q288 :)
                               exact Classical.byContradiction q289)

lemma ρ_lt_one : ρ p < 1 := sub_lt_self _ (θ_pos p)

lemma ρ_pos : 0 < ρ p := lt_trans (by norm_num) (ρ_half p)

lemma K_eq : K p = 1 / (ρ p * θ p) := by
  unfold K
  have := θ_pos p
  have := ρ_pos p
  field_simp
  linear_combination ρ_add_θ p

lemma K_pos : 0 < K p := K_eq p ▸ one_div_pos.mpr (mul_pos (ρ_pos p) (θ_pos p))

lemma K_ρ : K p * ρ p = 1 / θ p := by
  rw [K_eq]
  field_simp [(ρ_pos p).ne']
lemma K_θ : K p * θ p = 1 / ρ p := by
  rw [K_eq]
  field_simp [(θ_pos p).ne']

lemma M_pos : 0 < M p := pow_pos p.P_pos _
lemma δ_pos : 0 < δ p := one_div_pos.mpr (pow_pos p.P_pos _)

end

end OAI.NumberTheory.ShaFiniteness.Thermal
