-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.MX.Dimension
public import OAI.NumberTheory.ShaAV.MX.Packing

/-!
# Layout of packet slots

We use all jets in our chosen shape, with replications as needed.
At the Fekete scale our packet is deep (threshold
`H` considerably exceeds the array parameter `j`), giving
sufficiently small weight buckets for the layout.
-/

@[expose] public section
noncomputable section

namespace SAV.MX.DynData

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Jets.Raw Filter

variable [NNData] {X : AV} (A : DynData X)

/-- Shape, including weight in degree units. -/
abbrev shape (l j : ℕ) : Shape where
  I := A.idx l j
  wt α := Finsupp.weight X.wt α.val / (X.e : ℝ)
  edge := (A.N l j + 1 : ℝ) / X.e

variable {l j : ℕ}

lemma shape_wt_nonneg (α : A.idx l j) : 0 ≤ (A.shape l j).wt α :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma shape_wt_lt (α : A.idx l j) : (A.shape l j).wt α < (A.shape l j).edge := by
  apply div_lt_div_of_pos_right _ (Nat.cast_pos.mpr X.e_pos)
  exact_mod_cast Nat.lt_succ_of_le α.property

lemma shape_edge_eq (hH : 1 ≤ A.H l j) :
    (A.shape l j).edge = A.H l j := by
  change (_ : ℝ)/_ = _
  rw [div_eq_iff (Nat.cast_pos.mpr X.e_pos).ne', mul_comm]
  exact_mod_cast Nat.sub_add_cancel (show 1 ≤ X.e * A.H l j from Nat.mul_pos X.e_pos hH)

private def bucket (l j : ℕ) (α : A.idx l j) : ℕ := ⌊(A.shape l j).wt α⌋₊

private lemma bucket_lt (α : A.idx l j) (k : ℕ) :
    A.bucket l j α < k ↔ Finsupp.weight X.wt α.val < X.e * k := by
  rw [bucket, Nat.floor_lt (A.shape_wt_nonneg α)]
  change (_ : ℝ) / X.e < _ ↔ _
  rw [div_lt_iff₀ (Nat.cast_pos.mpr X.e_pos), mul_comm]
  norm_cast

private lemma count_bucket {k : ℕ} (hk : k ≤ A.H l j) :
    Packing.count (A.bucket l j) k = X.e * (k + (X.g - 1)).choose X.g := by
  have hg := A.dim_pos
  by_cases h : k = 0
  · rw [h, Packing.count_zero, zero_add, Nat.choose_eq_zero_of_lt (by omega), mul_zero]
  have he := Nat.mul_pos X.e_pos (Nat.pos_of_ne_zero h)
  let e : {α // A.bucket l j α < k} ≃ Taylor.idx X.wt (X.e * k - 1) :=
    { toFun := fun x => ⟨x.1.val, by have := (A.bucket_lt _ _).mp x.2; omega⟩
      invFun := fun y => ⟨⟨y.val, y.property.trans (Nat.sub_le_sub_right
        (Nat.mul_le_mul_left _ hk) _)⟩, (A.bucket_lt _ _).mpr
        (y.property.trans_lt <| by omega)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Packing.count, Nat.card_congr e, show k + (X.g - 1) = k - 1 + X.g by omega]
  exact Taylor.card_idx_last hg X.e_pos (Nat.pos_of_ne_zero h)

private lemma bucket_bound (hH : 1 ≤ A.H l j)
    (hw : 2 * j * X.g ≤ A.H l j) (k : ℕ) :
    2 * j * Nat.card {x // A.bucket l j x = k} ≤ Nat.card (A.idx l j) := by
  have hend (α : A.idx l j) : A.bucket l j α < A.H l j := by
    rw [bucket, Nat.floor_lt (A.shape_wt_nonneg α), ← A.shape_edge_eq hH]
    exact A.shape_wt_lt α
  by_cases hk : k < A.H l j
  swap
  · letI : IsEmpty {x // A.bucket l j x = k} :=
      ⟨fun x => hk (x.2 ▸ hend x.1)⟩
    simp
  let r := X.g - 1
  have rg : r + 1 = X.g := Nat.sub_add_cancel A.dim_pos
  have hs := Packing.count_succ (A.bucket l j) k
  rw [A.count_bucket hk, A.count_bucket hk.le,
    show k + 1 + (X.g - 1) = k + r + 1 by omega] at hs
  have hcard : Nat.card {x // A.bucket l j x = k} = X.e * (k+r).choose r := by
    have hch := Nat.choose_succ_succ' (k+r) r
    rw [rg] at hch
    rw [hch, Nat.add_comm _ ((k+r).choose X.g), Nat.mul_add] at hs
    exact (Nat.add_left_cancel hs).symm
  let n := A.H l j - 1 + r
  have hn : n + 1 = A.H l j - 1 + X.g := by omega
  rw [hcard, Nat.card_eq_fintype_card, A.card_idx l j hH, ← hn,
    Nat.mul_left_comm (2*j) X.e]
  apply Nat.mul_le_mul_left
  apply Nat.le_of_mul_le_mul_left _ A.dim_pos
  rw [← Nat.mul_assoc, Nat.mul_comm X.g ((n + 1).choose X.g), ← rg,
    ← Nat.add_one_mul_choose_eq]
  exact Nat.mul_le_mul (by rw [rg, Nat.mul_comm X.g]; omega)
    (Nat.choose_mono _ (by omega))

private lemma idx_negligible (l : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ j in atTop, (Nat.card (A.idx l j) : ℝ) ≤
      ε * ((j : ℝ) * j^(A.u.dim+1)) := by
  let c := (X.e : ℝ) * A.rate l ^ X.g
  filter_upwards [A.card_idx_bound l,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (c/ε)),
    eventually_ge_atTop 1] with j hj hc hj1
  rw [Nat.card_eq_fintype_card, A.dim, pow_succ, ← mul_assoc ε]
  apply hj.trans
  exact mul_le_mul ((div_le_iff₀' he).mp hc)
    (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hj1))
    (by positivity) (by positivity)

/-- Slots fit by replication with compatible weight flag. -/
theorem fit (l : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ j in atTop, FitsPad A.u.dim j (A.shape l j).wt
      (A.shape l j).edge (2 ^ l = A.u.dF) ε := by
  filter_upwards [A.H_ge l, (A.tendsto_H l).eventually (eventually_ge_atTop 1),
    eventually_gt_atTop 0, A.idx_negligible l ε he] with j h hH hj hlow
  apply Packing.fitsPad (A.shape l j).wt (A.shape l j).edge _ _ hj hlow
  intro hf
  have hl : 2 ^ l ≠ A.u.D := hf.symm ▸ A.dF_lt.ne
  (suffices q0 : 2 * j * AV.g X ≤ H A l j → (∀ (x : (shape A l j).I), 0 ≤ (shape A l j).wt x ∧ ⌊(shape A l j).wt x⌋₊ < ⌊(shape A l j).edge⌋₊) ∧ ∀ (k : ℕ), 2 * j * Nat.card { x // ⌊(shape A l j).wt x⌋₊ = k } ≤ Nat.card (shape A l j).I from
     (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @congrArg _ Prop _ _ (fun _a => 2 * j * _a ≤ H A l j) (Eq.symm (@dim X A))
      have q3 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 20480000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 6 0))
      have q4 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 19 0))) _ q3
      have q5 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 4 0))) _ q4
      let q6 := rate A l
      let q7 := q6 * Nat.cast j
      let q8 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 6 9 * q7
      let q9 := Real.log q8
      let q10 := OAI.NumberTheory.HeckeWeil.Money.scale 20480000 q9
      let q11 := OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log q6) + q10
      let q12 : ℝ := Nat.cast A.u.dim
      let q13 := Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 19 0 * q12)
      let q14 := OAI.NumberTheory.HeckeWeil.Money.scale 20480000 q13
      let q15 := OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 6 9)) + q14
      let q16 := q11 + q15
      have q17 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q16 _ q5
      let q18 := OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log (Nat.cast j))
      let q19 := OAI.NumberTheory.HeckeWeil.Money.scale 398561640000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q18
      let q20 := OAI.NumberTheory.HeckeWeil.Money.scale 276214683308 1 + q19
      let q21 := q12 * Nat.cast j
      let q22 := Real.log q21
      let q23 := Real.log q12
      let q24 := OAI.NumberTheory.HeckeWeil.Money.scale 20480000 q22 + OAI.NumberTheory.HeckeWeil.Money.scale 20480000 q23
      let q25 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 * q21
      let q26 := Real.log q25
      let q27 := OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log q7)
      let q28 := q24 + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 q26 + q27)
      let q29 := q20 + q28
      have q30 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q29 _ q17
      have q31 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 20480000 20480000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0))
      have q32 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 4 0))) _ q31
      have q33 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 19 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 6 0))) _ q32
      have q34 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q16 _ q33
      have q35 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q29 _ q34
      have q36 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q35
      have q37 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q30 q36
      have q38 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 20480000 20480000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 6 9))
      have q39 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q14 _ q38
      have q40 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q11 _ q39
      have q41 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 19 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 6 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 4 0)))) _ q40
      have q42 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q29 _ q41
      have q43 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q37 q42 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.LogConst.ratLog 6 9))
      have q44 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 398520680000 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      have q45 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q18 _ q44
      have q46 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 276214683308 1) _ q45
      have q47 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q28 _ q46
      let q48 := q11 + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 6 9)) + q14)
      let q49 := q48 + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 19 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 6 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 4 0))))
      have q50 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q49 _ q47
      let q51 := OAI.NumberTheory.HeckeWeil.Money.scale 276214683308 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 398520680000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q18) + q28
      have q52 := OAI.NumberTheory.HeckeWeil.Money.payScale 20480000 2 (q51 + q49) (q29 + q49) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q50
      have q53 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 20480000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 4 0))
      have q54 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0))) _ q53
      have q55 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 19 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 6 0))) _ q54
      have q56 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q48 _ q55
      have q57 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q29 _ q56
      have q58 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q52 q57
      have q59 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 20480000 20480000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 19 0))
      have q60 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 6 0))) _ q59
      have q61 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 4 0))) _ q60
      have q62 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q48 _ q61
      have q63 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q51 _ q62
      have q64 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q58 q63 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 19 1 2 4 rfl))
      have q65 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 4 0))) _ q31
      have q66 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 19 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 6 0))) _ q65
      have q67 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q48 _ q66
      have q68 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q51 _ q67
      have q69 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0))) _ q53
      have q70 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 19 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 6 0))) _ q69
      have q71 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q48 _ q70
      have q72 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q51 _ q71
      let q73 := q48 + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 19 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 6 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 4 0))))
      have q74 := OAI.NumberTheory.HeckeWeil.Money.payScale 20480000 1 (q51 + (q48 + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 19 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0
        (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 6 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 4 0)))))) (q51 + q73) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 4 0)) q72
      have q75 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 398520680000 20480000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      have q76 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q18 _ q75
      have q77 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 276214683308 1) _ q76
      have q78 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q28 _ q77
      have q79 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q73 _ q78
      have q80 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q74 q79
      have q81 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q68 q80 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 9 4 1 1 rfl))
      have q82 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q64 q81
      have q83 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q43 q82
      have q84 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 276214683308 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 398541160000 (Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q18)) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 _ _ q24 q26 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 _ _ q27 q26
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 20480000 q26)))
      have q85 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q73 _ q84
      have q86 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 398541160000 20480000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      have q87 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q18 _ q86
      have q88 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 276214683308 1) _ q87
      let q89 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q26 + q27
      let q90 := q24 + q89
      have q91 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q90 _ q88
      have q92 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q73 _ q91
      have q93 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q20 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 q24 _ q89 q22 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 _ _ _ q22
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 20480000 20480000 q22)))
      have q94 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q73 _ q93
      have q95 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q92 q94
      let q96 : ℝ := Nat.cast (H A l j)
      have q97 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q96
      have q98 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ q97
      have q99 := OAI.NumberTheory.HeckeWeil.Money.Translate.nmul (2 * j) A.u.dim
      have q100 := OAI.NumberTheory.HeckeWeil.Money.Translate.nmul 2 j
      have q101 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1
      have q102 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast j)
      have q103 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q101 q102
      have q104 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q100 q103
      have q105 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q12
      have q106 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q104 q105
      have q107 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q106 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q25 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tiass _ _ q12)
        (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q21 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr _) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm _ q12)))
      have q108 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q99 q107
      have q109 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_le _ _ _ _ q108 q97
      have q116 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 20480000 q23
      let q117 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q22
      have q118 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q117 _ q116
      have q119 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q89 _ q118
      have q120 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q20 _ q119
      have q121 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q73 _ q120
      have q122 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 _ q73 _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 _ _ q48 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 _ _ _ _ q60))) q121
      have q123 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 20480000 20480000 q13
      have q124 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 6 9))) _ q123
      have q125 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q11 _ q124
      have q126 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 19 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 6 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 4 0)))) _ q125
      let q127 := q20 + (q117 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q23 + q89)
      have q128 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q127 _ q126
      have q129 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.r_le q6 _ q6 _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q6)
        (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q12 q12 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 19) q105)) (@And.right _ _ (@rate_bounds X A l))
      have q130 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@And.left _ _ (@rate_bounds X A l)) q129
      have q131 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q130
      have q132 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q122 q128 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q131)
      have q133 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 20480000 20480000 q22
      have q134 := OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 q22) q117 (OAI.NumberTheory.HeckeWeil.Money.scale 0 q23) q22 q133
      have q135 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q89 _ q134
      have q136 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q20 _ q135
      let q137 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q13
      let q138 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 6 9)) + q137
      let q139 := q11 + q138 + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 19 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 6 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 4 0))))
      have q140 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q139 _ q136
      have q141 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q139 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 _ q90 q20 q23 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 _ q24 q89 q23
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 _ _ _ q23 q116)))
      have q142 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 20480000 20480000 (Real.log (Nat.cast j))
      have q143 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 398561640000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q142
      have q144 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 276214683308 1) _ q143
      have q145 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q90 _ q144
      have q146 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q139 _ q145
      have q147 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q141 q146
      have q150 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 1 0 q21
      have q155 := fun (q148 : 0 < q25) => have q153 := (fun (q149 : q21 ≤ 0) => have q151 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np q150 q149 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q151 q148 :) :);
        (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q153 :)
      have q163 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 19 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 6 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 4 0)))) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 _ q11 q138 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 _ _ q10 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 20480000 _)))
      let q164 := q20 + q90
      have q165 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q164 _ q163
      have q166 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q165 q146
      have q167 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q20 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 q89 _ q24 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 q27 _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 20480000 20480000 _)))
      let q168 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log q6)
      let q169 := q168 + q10
      have q170 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q169 + q138 + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 19 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0
        (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 6 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000
        (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 4 0))))) _ q167
      have q178 := fun (q171 : 0 < q21) (q172 : 0 ≤ q12) => have q176 := (fun (q173 : @LE.le ℝ _ (Nat.cast j) 0) => have q174 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulNB _ _ q172 q173 :);
        (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q174 q171 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q176 :)
      have q179 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ q105
      have q184 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 19 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 6 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 4 0)))) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 _ q138 q169 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 _ _ q137 _ q38))
      have q185 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q164 _ q184
      have q186 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q185 q170
      have q187 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 20480000 20480000 q9
      have q188 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q168 _ q187
      let q189 := OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 6 9)) + q137
      have q190 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q189 _ q188
      have q191 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 19 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 6 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 4 0)))) _ q190
      have q192 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q164 _ q191
      have q193 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 6 9 q7
      let q197 := q168 + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q9 + q189
      let q198 := q197 + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 19 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 6 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 4 0))))
      have q199 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q198 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 276214683308 _ q20 q90 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 276214683308 _ _ q19 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 276214683308 _)))
      let q200 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q19 + q90 + q198
      let q201 := q164 + q198
      have q202 := OAI.NumberTheory.HeckeWeil.Money.payScale 39852068 6931 q200 q201 1 q199
      have q203 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 398561640000 398520680000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      have q204 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q18 _ q203
      have q205 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q204
      have q206 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q90 _ q205
      have q207 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q198 _ q206
      let q208 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 797082320000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q18) + q90 + q198
      have q209 := OAI.NumberTheory.HeckeWeil.Money.payScale 39852068 10000 q200 q208 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q207
      have q210 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q202 q209 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower
      have q213 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 398619130000 398463190000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      have q214 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q18 _ q213
      have q215 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q214
      have q216 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q90 _ q215
      have q217 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q198 _ q216
      let q218 := OAI.NumberTheory.HeckeWeil.Money.scale 398619130000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q18
      let q219 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q218 + q90 + q198
      have q220 := OAI.NumberTheory.HeckeWeil.Money.payScale 39846319 10000 q219 q208 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q217
      have q221 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 276214683308 1
      have q222 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q218 _ q221
      have q223 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q90 _ q222
      have q224 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q198 _ q223
      let q225 := OAI.NumberTheory.HeckeWeil.Money.scale 276214683308 1 + q218 + q90 + q198
      have q226 := OAI.NumberTheory.HeckeWeil.Money.payScale 39846319 6932 q219 q225 1 q224
      have q227 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q220 q226 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
      have q228 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 398561640000 57490000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      have q229 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q18 _ q228
      have q230 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 276214683308 1) _ q229
      have q231 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q90 _ q230
      have q232 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q198 _ q231
      have q233 := OAI.NumberTheory.HeckeWeil.Money.payScale 5000 11498 q201 q225 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q232
      have q234 := OAI.NumberTheory.HeckeWeil.Money.payScale 5000 4096 q201 (q164 + (q197 + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 19 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 6 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 4 0)))))) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 6 0))
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 q198 _ q164 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 _ _ q197 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 _ _ _ _ q4)))
      have q235 := OAI.NumberTheory.HeckeWeil.Money.LogConst.powBound 1 6 11498 4096 rfl
      have q236 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q233 q234 q235
      have q237 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q227 q236
      have q238 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q20 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 q89 _ q24 q26 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 _ _ q27 q26
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 20480000 q26)))
      have q239 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q169 + q189 + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 19 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 6 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 4 0))))) _ q238
      have q240 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q25
      have q246 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q8)
      have q247 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q96) _ q246
      let q248 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q25
      let q249 := OAI.NumberTheory.HeckeWeil.Money.scale 6932 1 + q248
      have q250 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q249 _ q247
      let q252 := OAI.NumberTheory.HeckeWeil.Money.scale 1 1 + q248
      let q253 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q96
      let q254 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q8
      let q255 := q253 + (q254 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
      let q256 := q252 + q255
      have q257 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 6931 q256 (q249 + q255) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ q249 _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ q248 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 6931 _)))
      have q258 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      have q259 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q254 _ q258
      have q260 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q253 _ q259
      have q261 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q252 _ q260
      have q262 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 10000 q256 (q252 + (q253 + (q254 + OAI.NumberTheory.HeckeWeil.Money.scale 20000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))) (Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q261
      have q265 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 6932 q256 (OAI.NumberTheory.HeckeWeil.Money.scale 6933 1 + q248 + q255) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6932 q252 _ q255 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6932 _ _ q248 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 6932 _)))
      have q267 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q255 q249 q96 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q253 _ q96
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q96))) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q249 _ q255 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q248 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 6932 1 _)))
      have q275 := fun (q241 : q8 ≤ q96) (q242 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
        (q243 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q244 : q96 + 1 ≤ q25) =>
        have q251 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q250 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q249 q96 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q96
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q96))) q241 :); have q263 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q257 q262 q242 :); have q264 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q251 q263 :);
        have q266 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q262 q265 q243 :); have q268 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q267 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q249 _ _ q25
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q248 _ _ q25 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q25))) q244 :); have q273 := (fun (q245 : q25 < q8) => have q269 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q249 _ _ q25 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q248 _ _ q25 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q25))) q250 q245 :);
        have q270 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q268 q269 :); have q271 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q266 q270 :); have q272 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q264 q271 :);
        (OAI.NumberTheory.HeckeWeil.Money.crash _ q272 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q273 :)
      have q276 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciT 7 1
      have q277 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
      have q278 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv (Nat.cast 7) (10 ^ 1)
      have q279 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 6
      have q280 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 1
      have q281 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9
      have q282 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
      have q283 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ 1 q281 q282
      have q284 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0) 0
      have q285 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.po1 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0)
      have q286 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr (@HPow.hPow ℝ ℝ ℝ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0) 1) _ _ q284 q285
      have q287 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q283 q286
      have q288 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q280 q287
      have q289 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q288
      have q290 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_inv 9 0
      have q291 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q289 q290
      have q292 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q279 q291
      have q293 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_mul 6 0 0 9 6 9 rfl
      have q294 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q292 q293
      have q295 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q278 q294
      have q296 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q276 q295
      have q297 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm (Nat.cast j) q6
      have q298 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q296 q297
      have q299 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q298 q97
      have q300 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q299 h
      have q304 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 6 9))) _ q123
      have q305 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q169 _ q304
      have q306 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 19 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 6 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 4 0)))) _ q305
      have q307 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q29 _ q306
      have q308 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 20480000 (Real.log q6)
      have q309 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q10 _ q308
      have q310 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q15 _ q309
      have q311 := OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 (q169 + q15) q16 (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 19 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 6 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 4 0)))) (Real.log q6) q310
      have q312 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q29 _ q311
      have q313 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.r_eq q6 _ q6 _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q6)
        (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q12 q12 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 19) q105)) (rate_coarse _ hl)
      have q314 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q130 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q313)
      have q315 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q307 q312 q314
      have q320 := fun (q2 : ¬2 * j * A.u.dim ≤ H A l j) => have q110 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q109 q2 :); have q111 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q110 :);
        have q112 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q98 q111 :); have q113 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q112 :); have q114 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q113 :);
        have q115 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q85 q95 q114 :); have q156 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q155 q112 :); have q157 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q156 :);
        have q158 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q157 :); have q159 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q140 q147 q158 :); have q160 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q132 q159 :);
        have q161 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q115 q160 :); have q162 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q83 q161 :); have q180 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q178 q156 q179 :);
        have q181 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ (@And.left _ _ (@rate_bounds X A l)) q180 :); have q182 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q181 :);
        have q183 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q166 q170 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q182) :); have q194 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q193 q181 :);
        have q195 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q194 :); have q196 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q186 q192 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q195) :);
        have q211 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q196 q210 :); have q212 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q183 q211 :);
        have q301 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q275 q300 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
        (@OAI.NumberTheory.HeckeWeil.Money.Translate.n_gap _ _ q96 q25 q97 q108 q111) :); have q302 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q8) _ _ _ q240 q194 q301 :);
        have q303 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 _ _ q164 q9 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 _ q197 _ q9 q190)) q239 q302 :);
        have q316 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q303 q315 :); have q317 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q237 q316 :); have q318 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q212 q317 :);
        have q319 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q162 q318 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q319 :)
      exact q0 (Eq.mpr (id q1) (Classical.byContradiction q320))); intro hw)
  refine ⟨fun x => ⟨A.shape_wt_nonneg x, ?_⟩, A.bucket_bound hH hw⟩
  rw [Nat.floor_lt (A.shape_wt_nonneg x), A.shape_edge_eq hH,
    Nat.floor_natCast, ← A.shape_edge_eq hH]
  exact A.shape_wt_lt x

end SAV.MX.DynData
