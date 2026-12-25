-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Growth
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.AbsMax

/-! Peeling zeros on dyadic disks. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Zeta


open Complex Metric Filter Set
open scoped Topology

variable (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]

def normxi (s : ℂ) := xi K s / pole K

abbrev Spectrum := Σ z : ℂ, Fin (analyticOrderNatAt (normxi K) z)

lemma pole_ne : (pole K : ℂ) ≠ 0 := by exact_mod_cast (pole_positive K).ne'

lemma normxi_entire : Differentiable ℂ (normxi K) :=
  (xi_entire K).div_const _

lemma normxi_zero : normxi K 0 = 1 := by
  rw [normxi, ← xi_symm, sub_zero, xi_one, div_self (pole_ne K)]

lemma order_cast (z : ℂ) :
    (analyticOrderNatAt (normxi K) z : ℕ∞) = analyticOrderAt (normxi K) z := by
  apply ENat.natCast_toNat
  intro h
  have h0 := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z
    (normxi_entire K).analyticAt).mp h
  have h1 := normxi_zero K
  rw [h0] at h1
  simp at h1

variable {K}

namespace Spectrum
variable (w : Spectrum K)
abbrev z := w.1

lemma root : xi K w.z = 0 := by
  have h : analyticOrderAt (normxi K) w.z ≠ 0 := by
    rw [← order_cast]
    exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) w.2.isLt).ne'
  have hz := (analyticOrderAt_ne_zero.mp h).2
  exact (div_eq_zero_iff.mp hz).resolve_right (pole_ne K)

lemma strip : w.z.re ∈ Ioo (0 : ℝ) 1 := zeros_strip K w.root

lemma ne : w.z ≠ 0 := fun e ↦ (by simpa [e] using w.strip.1)

def sheet (s : ℂ) := (s - w.z) / (-w.z)

omit [IsGalois ℚ K] in
lemma sheet_diff (s : ℂ) : HasDerivAt w.sheet (1 / -w.z) s :=
  ((hasDerivAt_id' s).sub_const w.z).div_const _

omit [IsGalois ℚ K] in
lemma sheet_entire : Differentiable ℂ w.sheet := fun s ↦ (w.sheet_diff s).differentiableAt

lemma sheet_nz {s : ℂ} (h : s ≠ w.z) : w.sheet s ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr h) (neg_ne_zero.mpr w.ne)

lemma sheet_order (s : ℂ) : analyticOrderAt w.sheet s = if s = w.z then 1 else 0 := by
  split
  · apply (w.sheet_entire.analyticAt s).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
    · simp [sheet, *]
    · rw [(w.sheet_diff s).deriv]
      exact div_ne_zero one_ne_zero (neg_ne_zero.mpr w.ne)
  · exact analyticOrderAt_eq_zero.mpr (.inr (w.sheet_nz ‹_›))

end Spectrum

def missing (S : Finset (Spectrum K)) (s : ℂ) : ℕ∞ :=
  ∑ n, if (⟨s,n⟩ : Spectrum K) ∈ S then 0 else 1

omit [IsGalois ℚ K] in
lemma missing_step {S : Finset (Spectrum K)} {w : Spectrum K}
    (h : w ∉ S) (s : ℂ) :
    missing S s = (if s = w.z then 1 else 0) + missing (insert w S) s := by
  have h1 : (if s = w.z then 1 else 0 : ℕ∞) = ∑ n, if (⟨s,n⟩ : Spectrum K) = w then 1 else 0 := by
    split
    · obtain ⟨z,n⟩ := w
      obtain rfl : s = z := ‹_›
      simp
    · symm; exact Finset.sum_eq_zero fun _ _ ↦ if_neg (fun e ↦ ‹¬ s = w.z› (congrArg Sigma.fst e))
  rw [h1, missing, missing, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases e : (⟨s,n⟩ : Spectrum K) = w <;> simp [e,h]

structure Residual (S : Finset (Spectrum K)) (g : ℂ → ℂ) : Prop where
  hd : Differentiable ℂ g
  factor (s) : normxi K s = (∏ w ∈ S, w.sheet s) * g s
  ord (s) : analyticOrderAt g s = missing S s

lemma peel (S : Finset (Spectrum K)) : ∃ g, Residual S g := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨normxi K, normxi_entire K, by simp, by simp [missing, order_cast]⟩
  | @insert w S hw ih =>
    obtain ⟨g,hg⟩ := ih
    have hz : g w.z = 0 := by
      apply apply_eq_zero_of_analyticOrderAt_ne_zero
      rw [hg.ord, missing_step hw]; simp
    let f (s) := -w.z * dslope g w.z s
    have hd : Differentiable ℂ f :=
      (differentiableOn_univ.mp ((differentiableOn_dslope univ_mem).mpr
        hg.hd.differentiableOn)).const_mul _
    have he : g = w.sheet * f := by
      funext s
      unfold f
      rw [Pi.mul_apply, Spectrum.sheet, ← mul_assoc, div_mul_cancel₀ _ (neg_ne_zero.mpr w.ne)]
      exact (show _ from (sub_smul_dslope g w.z s).trans (by rw [hz, sub_zero])).symm
    refine ⟨f, hd, fun s ↦ ?_, fun s ↦ ?_⟩
    · rw [hg.factor, Finset.prod_insert hw, he, Pi.mul_apply]; ac_rfl
    · have h := (hg.ord s).trans (missing_step hw s)
      rw [he, analyticOrderAt_mul (w.sheet_entire.analyticAt s) (hd.analyticAt s), w.sheet_order] at h
      split at h <;> simpa using h

variable {S : Finset (Spectrum K)} {g : ℂ → ℂ}

lemma Residual.zero (h : Residual S g) : g 0 = 1 := by
  rw [← normxi_zero K, h.factor, Finset.prod_eq_one, one_mul]
  intro w _
  rw [Spectrum.sheet, zero_sub, div_self (neg_ne_zero.mpr w.ne)]

variable (K)

lemma peel_bound : ∃ C : ℝ, 0 < C ∧ ∀ (j : ℕ) (S : Finset (Spectrum K)) (g : ℂ → ℂ),
    (∀ w ∈ S, ‖w.z‖ ≤ 2^j) → Residual S g →
    (S.card : ℝ) ≤ C * bill j ∧
      ∀ s, ‖s‖ ≤ 2^j → ‖g s‖ ≤ Real.exp (C * bill j) := by
  obtain ⟨A,hA,h⟩ := growth K
  let D := |Real.log (pole K)|
  let C := A+D
  have hp := pole_positive K
  have hD : 0 ≤ D := abs_nonneg _
  refine ⟨C, add_pos_of_pos_of_nonneg hA hD, fun j S g hS hg ↦ ?_⟩
  have hj := one_le_bill j
  have hx : 0 < (2 : ℝ)^j := by positivity
  have hnorm (z) (hz : ‖z‖ = 4 * 2^j) : ‖normxi K z‖ ≤ Real.exp (C * bill j) := by
    rw [normxi, norm_div, norm_real, Real.norm_of_nonneg hp.le, div_le_iff₀ hp]
    refine (h j z hz.le).trans ?_
    rw [← Real.exp_log hp, ← Real.exp_add, Real.exp_le_exp]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 _
     let q2 := Real.log (pole K)
     let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have q4 := And.left (And.right (@Cash.Rules.abs_rule ℝ q3 q2))
     let q5 := |q2|
     let q6 := Cash.Proof.pre q2 1 Cash.Proof.eps
     have q7 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 q2) q7
     let q9 := Cash.Proof.pre q5 1 Cash.Proof.eps
     let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
     let q11 := Cash.Proof.leaf ⟨0, 1, 0⟩ q6
     have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q5) q8 (@Cash.Proof.aj ℝ q3 q10 q11)
     have q13 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12 q4
     have q14 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q3) q14
     let q16 := Cash.Proof.pre (bill j) 1 Cash.Proof.eps
     have q17 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q16) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
     have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (bill j)) q15 q17
     have q19 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q18 hj
     have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q9) rfl
     have q21 := Cash.Proof.preL q5 _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q16)
     have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q21 rfl
     let q23 := Cash.Proof.pre q5 1 q16
     let q24 := Cash.Proof.leaf ⟨1, 0, 0⟩ q23
     have q25 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q9) q24
     have q26 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q6) rfl
     have q27 := Cash.Proof.preR (bill j) _ _ _ 1 (@Cash.Proof.epsR ℝ q3 q6)
     have q28 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q27 rfl
     let q29 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
     let q30 := Cash.Proof.pre (bill j) 1 q6
     have q31 := @Cash.Proof.ajs ℝ q3 q29 (Cash.Proof.leaf ⟨0, 1, 0⟩ q30)
     have q32 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q20 q22 q25) (Cash.Proof.mulR _ _ _ _ _ _ q26 q28 q31) (@Cash.Proof.aj ℝ _ _ _)
     have q33 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre A 1 Cash.Proof.eps)) q10
     have q34 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 A) (@Cash.Proof.normAtom ℝ q3 q5) q33
     have q35 := Cash.Proof.preL A _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q16)
     have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q35 rfl
     have q37 := Cash.Proof.mulL _ _ _ _ _ _ q22 q36 (@Cash.Proof.aj ℝ _ q24 _)
     have q38 := Cash.Proof.normMul _ _ _ _ _ q34 (@Cash.Proof.normAtom ℝ q3 (bill j)) q37
     have q39 := Cash.Proof.normAdd _ _ _ _ _ q38 (@Cash.Proof.normAtom ℝ q3 q2) (@Cash.Proof.left1 ℝ _ q24 _ q29 _ _ (@Cash.Proof.aj ℝ _ _ q29) (@Cash.Proof.aj ℝ _ q24 _))
     have q40 := @Cash.Proof.cLeaf ℝ q3 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q41 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre A 1 q16) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q42 := Cash.Proof.both _ _ _ _ _ _ _ q41 q7 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
     have q43 := Cash.Proof.both _ _ _ _ _ _ _ q40 q42 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
     have q44 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normMul ℝ _ A _ _ _ _ (@Cash.Proof.normAtom ℝ _ A) (@Cash.Proof.normAtom ℝ q3 (bill j)) (@Cash.Proof.mLeaf ℝ _ _ q16 _ _ _ _ (@Cash.Proof.preL ℝ _ A _ q16 q16 1
       (@Cash.Proof.epsL ℝ q3 q16)) rfl)) (Cash.Proof.normNeg _ _ _ q39 q43) (@Cash.Proof.right1 ℝ _ _ _ _ q11 _ (@Cash.Proof.right0 ℝ _ _ q11 _ _ q11 q41 (@Cash.Proof.azl ℝ _ q11)) (@Cash.Proof.aj ℝ _ _ q11))
     have q46 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q3 q23) (@Eq.refl Bool true)
     have q47 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q3 q6) rfl
     have q48 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 2, 0⟩ q23) (Cash.Proof.leaf ⟨0, 2, 0⟩ q6)
     have q50 := And.right (And.right (@Cash.Rules.abs_rule ℝ q3 q2))
     have q51 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q52 := @Cash.Proof.normSub ℝ _ q5 (-q2) q10 q29 (Cash.Proof.node q10 q29) (@Cash.Proof.normAtom ℝ q3 q5) (Cash.Proof.normNeg _ _ _ q8 q51) (@Cash.Proof.aj ℝ q3 q10 q29)
     have q53 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q52 (And.left q50)
     have q54 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q16)
     have q55 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) q19 (Cash.Proof.right0 _ _ _ _ _ q14 q54)
     have q56 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q27 rfl
     let q57 := Cash.Proof.leaf ⟨1, 0, 0⟩ q30
     have q58 := Cash.Proof.mulL _ _ _ _ _ _ q22 q56 (@Cash.Proof.aj ℝ q3 q24 q57)
     have q59 := Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q53 q55 q58
     have q60 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q59 q53 (@Cash.Proof.both ℝ _ q24 q57 q10 q29 _ _ _ (@Cash.Proof.aj ℝ _ q24 q10) (@Cash.Proof.aj ℝ _ q57 q29) (@Cash.Proof.aj ℝ _ _ _))
     have q61 := @Cash.Proof.aLeaf ℝ q3 q23 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q62 := Cash.Proof.leaf ⟨0, 1, 0⟩ q23
     have q63 := Cash.Proof.right0 _ _ _ _ _ q61 (@Cash.Proof.aj ℝ q3 q62 q10)
     have q64 := @Cash.Proof.aLeaf ℝ q3 q6 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q65 := Cash.Proof.node q57 q11
     have q66 := @Cash.Proof.right1 ℝ _ q57 q29 (Cash.Proof.leaf ⟨0, 2, 0⟩ q6) q11 q65 q64 (@Cash.Proof.aj ℝ q3 q57 q11)
     have q67 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q62 q10) q65
     have q70 := fun (q1 : ¬A * bill j ≤ C * bill j + q2) => have q45 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q44 (Cash.Proof.negLE _ _ _ q1) :); have q49 := (Cash.Proof.hmul _ _ _ _ _ q45 (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl)
       (Cash.Proof.mulL _ _ _ _ _ _ q46 q47 q48) :); have q68 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q49 q60 (Cash.Proof.both _ _ _ _ _ _ _ q63 q66 q67) :);
       have q69 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q13 q19 q32) q68 (@Cash.Proof.both ℝ _ _ _ _ q65 _ _ _ (@Cash.Proof.both ℝ _ q24 _ q62 q10 _ _ _ q40 (@Cash.Proof.cLeaf ℝ _ q9 _ _
       (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (@Cash.Proof.both ℝ _ _ q29 q57 q11 _ _ _ (@Cash.Proof.cLeaf ℝ _ q30 _ _ (@Eq.refl Bool true)) q7 (@Cash.Proof.azl ℝ q3 Cash.Proof.z))
       (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q69 :)
     exact Classical.byContradiction q70)
  have hb (s : ℂ) (hs : ‖s‖ ≤ 2^j) :
      ‖g s‖ ≤ Real.exp (C * bill j - S.card) := by
    refine norm_le_of_forall_mem_frontier_norm_le (U := ball 0 (4 * 2^j)) isBounded_ball
      hg.hd.diffContOnCl ?_ (subset_closure (mem_ball_zero_iff.mpr (by (set_option backward.isDefEq.respectTransparency false in
                                                                        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                                                        have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                        let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                        have q5 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre ‖s‖ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                        have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 ‖s‖) q5
                                                                        have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (2 ^ j)) q6 (@Cash.Proof.ajs ℝ _ _ _)
                                                                        have q8 := @Cash.Proof.certify _ q4 Cash.Proof.Kind.ge _ _ _ q7 hs
                                                                        have q9 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (2 ^ j) 1 Cash.Proof.eps) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                                                        have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normNat ℝ _ 4) (@Cash.Proof.normAtom ℝ q4 (2 ^ j))
                                                                          (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.epsL ℝ _ _) rfl)) q9
                                                                        have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 ‖s‖) q10 (@Cash.Proof.aj ℝ _ _ _)
                                                                        have q13 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (2 ^ j)) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                                          (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) hx
                                                                        have q14 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (2 ^ j) 1 Cash.Proof.eps)
                                                                        have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) q14 rfl
                                                                        have q16 := Cash.Proof.hmul _ _ _ _ _ q13 (@Cash.Proof.hpos ℝ q4 (⟨3, 0, 0⟩) rfl) q15
                                                                        have q17 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (2 ^ j) 1 Cash.Proof.eps) (⟨0, 4, 0⟩) (⟨3, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                        have q18 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre ‖s‖ 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (2 ^ j) 1 Cash.Proof.eps))
                                                                        have q21 := fun (q1 : ¬‖s‖ < 4 * 2 ^ j) => have q12 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q11 (Cash.Proof.negLT _ _ _ q1) :);
                                                                          have q19 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q12 q16 (Cash.Proof.left1 _ _ _ _ _ q17 q18) :);
                                                                          have q20 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q8 q19 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                                                          (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q20 :)
                                                                        exact Classical.byContradiction q21))))
    rw [frontier_ball _ (by positivity)]
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    rw [Real.exp_sub, le_div_iff₀' (Real.exp_pos _)]
    refine le_trans ?_ (hnorm z hz)
    rw [hg.factor, norm_mul, norm_prod]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [← mul_one (S.card : ℝ), Real.exp_nat_mul, ← Finset.prod_const]
    refine Finset.prod_le_prod (fun _ _ ↦ (Real.exp_pos _).le) fun w hw ↦ ?_
    refine Real.exp_one_lt_d9.le.trans ?_
    rw [Spectrum.sheet, norm_div, norm_neg, le_div_iff₀ (norm_pos_iff.mpr w.ne)]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 _
     let q2 := ‖z - Spectrum.z w‖
     let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have q4 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) hx
     let q5 := Cash.Proof.pre ‖Spectrum.z w‖ 1 Cash.Proof.eps
     have q6 := @Cash.Proof.cLeaf ℝ q3 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (‖Spectrum.z w‖)) q6
     let q8 := Cash.Proof.pre ‖z‖ 1 Cash.Proof.eps
     have q9 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
     have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 ‖z‖) q7 q9
     have q11 := @Cash.Proof.cLeaf ℝ q3 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q12 := @Cash.Proof.cLeaf ℝ q3 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q13 := Cash.Proof.both _ _ _ _ _ _ _ q11 q12 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
     have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q2) (Cash.Proof.normNeg _ _ _ q10 q13) (@Cash.Proof.ajs ℝ _ _ _)
     have q15 := @norm_sub_norm_le ℂ NonUnitalSeminormedRing.toSeminormedAddCommGroup z (Spectrum.z w)
     have q16 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q14 q15
     have q17 := @Cash.Proof.hpos ℝ q3 (⟨5000000000, 0, 1408590856⟩) rfl
     let q18 := Cash.Proof.pre q2 1 Cash.Proof.eps
     have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨5000000000, 0, 1408590856⟩) (⟨5000000000, 0, 1408590856⟩) (@Cash.Proof.epsR ℝ q3 q18) rfl
     have q20 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨5000000000, 0, 1408590856⟩) (⟨0, 5000000000, 1408590856⟩) (@Cash.Proof.epsR ℝ q3 q8) rfl
     have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨5000000000, 0, 1408590856⟩) (⟨5000000000, 0, 1408590856⟩) (@Cash.Proof.epsR ℝ q3 q5) rfl
     have q22 := Cash.Proof.mulL _ _ _ _ _ _ q20 q21 (@Cash.Proof.aj ℝ _ _ _)
     let q23 := Cash.Proof.leaf ⟨0, 5000000000, 1408590856⟩ q8
     have q24 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q23 (Cash.Proof.leaf ⟨5000000000, 0, 1408590856⟩ q5)) (Cash.Proof.leaf ⟨5000000000, 0, 1408590856⟩ q18)
     have q25 := Cash.Proof.hmul _ _ _ _ _ q16 q17 (Cash.Proof.mulL _ _ _ _ _ _ q22 q19 q24)
     have q26 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have q27 := @Cash.Rules.div_rule ℝ q3 (Nat.cast 27182818286) (10 ^ 10)
     have q28 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q3 10)
     have q29 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
     have q30 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
     have q31 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q28 q29) q30
     have q32 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
     have q33 := Cash.Proof.powSucc _ _ _ _ _ q31 (@Cash.Proof.normNat ℝ q3 10) q32
     have q34 := Cash.Proof.mLeaf _ _ _ (⟨100000, 0, 0⟩) (⟨100000, 0, 0⟩) (⟨10000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
     have q35 := Cash.Proof.mLeaf _ _ _ (⟨10000000000, 0, 0⟩) (⟨1, 0, 9999999999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
     have q36 := Cash.Proof.invConst _ _ _ (Cash.Proof.powDouble _ _ _ _ q33 q34) q35
     have q37 := Cash.Proof.mLeaf _ _ _ (⟨27182818286, 0, 0⟩) (⟨1, 0, 9999999999⟩) (⟨13591409143, 0, 4999999999⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
     have q38 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 27182818286) q36 q37
     have q39 := Eq.trans (@Cash.Rules.decimalNeg ℝ q3 27182818286 10) (Eq.trans q27 q38)
     have q40 := Cash.Proof.mLeaf _ _ _ (⟨13591409143, 0, 4999999999⟩) (⟨1, 0, 0⟩) (⟨13591409143, 0, 4999999999⟩) (@Cash.Proof.epsL ℝ q3 q5) rfl
     have q41 := Cash.Proof.normMul _ _ _ _ _ q39 (@Cash.Proof.normAtom ℝ q3 (‖Spectrum.z w‖)) q40
     have q42 := @Cash.Proof.cLeaf ℝ q3 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q43 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 q2) q42
     have q44 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨13591409143, 0, 4999999999⟩ q5) (Cash.Proof.leaf ⟨0, 1, 0⟩ q18)
     have q46 := Cash.Proof.mLeaf _ _ _ (⟨13591409143, 0, 4999999999⟩) (⟨5000000000, 0, 1408590856⟩) (⟨13591409143, 0, 1408590856⟩) (@Cash.Proof.epsR ℝ q3 q5) rfl
     have q47 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨5000000000, 0, 1408590856⟩) (⟨0, 5000000000, 1408590856⟩) (@Cash.Proof.epsR ℝ q3 q18) rfl
     have q48 := Cash.Proof.mulL _ _ _ _ _ _ q46 q47 (@Cash.Proof.aj ℝ _ _ _)
     have q49 := @Cash.Proof.cLeaf ℝ q3 q18 (⟨5000000000, 0, 1408590856⟩) (⟨0, 5000000000, 1408590856⟩) rfl
     have q50 := @Cash.Proof.aLeaf ℝ q3 q5 (⟨5000000000, 0, 1408590856⟩) (⟨13591409143, 0, 1408590856⟩) (⟨18591409143, 0, 1408590856⟩) rfl
     let q51 := Cash.Proof.leaf ⟨18591409143, 0, 1408590856⟩ q5
     have q52 := Cash.Proof.left1 _ _ _ _ _ q50 (@Cash.Proof.aj ℝ q3 q23 q51)
     have q53 := Cash.Proof.both _ _ _ _ _ _ _ q52 q49 (@Cash.Proof.azr ℝ q3 (Cash.Proof.node q23 q51))
     have q55 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) q7 (@Cash.Proof.ajs ℝ _ _ _)) (hS _ hw)
     have q56 := @Cash.Proof.hpos ℝ q3 (⟨18591409143, 0, 1408590856⟩) rfl
     have q57 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨18591409143, 0, 1408590856⟩) (⟨0, 18591409143, 1408590856⟩) (@Cash.Proof.epsR ℝ q3 q5) rfl
     have q58 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q59 : ℝ := Cash.Proof.pre (2 ^ j) 1 Cash.Proof.eps
     have q60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨18591409143, 0, 1408590856⟩) (⟨18591409143, 0, 1408590856⟩) (@Cash.Proof.epsR ℝ q3 q59) rfl
     have q61 := Cash.Proof.mulL _ _ _ _ _ _ q57 q60 (@Cash.Proof.aj ℝ _ _ _)
     have q62 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 ‖z‖) q11
     have q63 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q59) rfl
     have q64 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 4) (@Cash.Proof.normAtom ℝ q3 (2 ^ j)) q63
     have q65 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨4, 0, 0⟩ q59) (Cash.Proof.leaf ⟨0, 1, 0⟩ q8)
     have q66 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q64 q62 q65) hz
     have q67 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 5000000000, 1408590856⟩) (⟨5000000000, 0, 1408590856⟩) (@Cash.Proof.epsR ℝ q3 q8) rfl
     have q68 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨0, 5000000000, 1408590856⟩) (⟨0, 20000000000, 1408590856⟩) (@Cash.Proof.epsR ℝ q3 q59) rfl
     have q69 := Cash.Proof.mulL _ _ _ _ _ _ q67 q68 (@Cash.Proof.aj ℝ _ _ _)
     have q70 := @Cash.Proof.aLeaf ℝ q3 q59 (⟨18591409143, 0, 1408590856⟩) (⟨0, 20000000000, 1408590856⟩) (⟨0, 1, 0⟩) rfl
     let q71 := Cash.Proof.leaf ⟨0, 18591409143, 1408590856⟩ q5
     let q72 := Cash.Proof.leaf ⟨5000000000, 0, 1408590856⟩ q8
     have q73 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q72 q71) (Cash.Proof.leaf ⟨0, 1, 0⟩ q59)
     have q74 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q3 q71 q72) q70 q73
     have q75 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q55 q56 q61) (Cash.Proof.heqMul _ _ _ q66 q69) q74
     have q77 := @Cash.Proof.cLeaf ℝ q3 q59 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q79 := fun (q1 : ¬OfScientific.ofScientific 27182818286 true 10 * ‖Spectrum.z w‖ ≤ q2) => have q45 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q41 q43 q44) (@Cash.Proof.negLE ℝ _ _ q2 q1) :);
       have q54 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q25 (Cash.Proof.hmul _ _ _ _ _ q45 q17 q48) q53 :); have q76 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q54 q75
       (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ q23 q51 q72 q71 _ _ _ (@Cash.Proof.cLeaf ℝ _ q8 _ _ rfl) (@Cash.Proof.cLeaf ℝ _ q5 _ _ rfl) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (@Cash.Proof.azl ℝ _ _)) :);
       have q78 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q4 q76 q77 :); (Cash.Proof.hfalse q78 :)
     exact Classical.byContradiction q79)
  constructor
  · have h0 := hb 0 (by simp)
    rw [hg.zero, norm_one, Real.one_le_exp_iff] at h0
    exact sub_nonneg.mp h0
  · intro s hs
    exact (hb s hs).trans (Real.exp_le_exp.mpr (by (set_option backward.isDefEq.respectTransparency false in
                                                    rename_i qi1 qi2 _
                                                    let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                    have q3 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                      (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ q2 (Finset.card S))
                                                    have q4 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (bill j) 1 Cash.Proof.eps)
                                                    have q5 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL A _ _ _ 1 q4) rfl
                                                    have q6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (|Real.log (pole K)|) _ _ _ 1 q4) rfl
                                                    have q7 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |Real.log (pole K)| 1 (Cash.Proof.pre (bill j) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre A 1
                                                      (Cash.Proof.pre (bill j) 1 Cash.Proof.eps)))
                                                    have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ A _ _ _ _ (@Cash.Proof.normAtom ℝ _ A) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normAtom ℝ q2
                                                      (bill j)) (Cash.Proof.mulL _ _ _ _ _ _ q6 q5 q7)
                                                    have q9 := @Cash.Proof.normAtom ℝ q2 (Nat.cast (Finset.card S))
                                                    have q10 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast (Finset.card S)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q11 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre A 1 (Cash.Proof.pre (bill j) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast
                                                      (Finset.card S)) 1 Cash.Proof.eps))
                                                    have q12 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |Real.log (pole K)| 1 (Cash.Proof.pre (bill j) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩
                                                      (Cash.Proof.pre A 1 (Cash.Proof.pre (bill j) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast (Finset.card S)) 1 Cash.Proof.eps)))
                                                    have q13 := Cash.Proof.normSub _ _ _ _ _ q8 (Cash.Proof.normNeg _ _ _ q9 q10) (Cash.Proof.left1 _ _ _ _ _ q11 q12)
                                                    have q14 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre A 1 (Cash.Proof.pre (bill j) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q15 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre |Real.log (pole K)| 1 (Cash.Proof.pre (bill j) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q16 := Cash.Proof.both _ _ _ _ _ _ _ q15 q14 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                    have q17 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast (Finset.card S)) 1 Cash.Proof.eps))
                                                    have q18 := Cash.Proof.both _ _ _ _ _ _ _ q15 (Cash.Proof.left0 _ _ _ _ _ q14 q17) q17
                                                    have q19 := Cash.Proof.normSub _ _ _ _ _ q13 (Cash.Proof.normNeg _ _ _ q8 q16) q18
                                                    have q22 := fun (q1 : ¬C * bill j - Nat.cast (Finset.card S) ≤ C * bill j) => have q20 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q19 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                                                      (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q3 q20 q10) :)
                                                    exact Classical.byContradiction q22)))

lemma spectrum_finite (j : ℕ) : {w : Spectrum K | ‖w.z‖ ≤ 2^j}.Finite := by
  by_contra hinf
  obtain ⟨C,_,h⟩ := peel_bound K
  obtain ⟨n,hn⟩ := exists_nat_gt (C * bill j)
  obtain ⟨S,hS,rfl⟩ := Set.Infinite.exists_subset_card_eq hinf n
  obtain ⟨g,hg⟩ := peel S
  exact hn.not_ge (h j S g (fun _ hw ↦ hS hw) hg).1

def packet (j : ℕ) := (spectrum_finite K j).toFinset

variable {K}

@[simp] lemma mem_packet {j : ℕ} {w : Spectrum K} :
    w ∈ packet K j ↔ ‖w.z‖ ≤ 2^j := Finite.mem_toFinset _

lemma Residual.nz {j : ℕ} (h : Residual (packet K j) g) (s : ℂ) (hs : ‖s‖ ≤ 2^j) :
    g s ≠ 0 := by
  intro he
  have ho := analyticOrderAt_ne_zero.mpr ⟨h.hd.analyticAt s, he⟩
  rw [h.ord] at ho
  simp [missing, Spectrum.z, hs] at ho

variable (K)

lemma packet_mono : Monotone (packet K) := by
  intro i j h w hw
  exact mem_packet.mpr ((mem_packet.mp hw).trans (pow_le_pow_right₀ (by norm_num) h))

lemma packet_top : Tendsto (packet K) atTop atTop := by
  refine tendsto_atTop.mpr fun S ↦ ?_
  exact S.eventually_all.mpr fun w _ ↦ by
    simp only [mem_packet]
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).eventually (eventually_ge_atTop _)
lemma packet_card : ∃ C : ℝ, 0 < C ∧ ∀ j, ((packet K j).card : ℝ) ≤ C * bill j := by
  obtain ⟨C,hC,h⟩ := peel_bound K
  refine ⟨C,hC,fun j ↦ ?_⟩
  obtain ⟨g,hg⟩ := peel (packet K j)
  exact (h _ _ _ (fun _ hw ↦ mem_packet.mp hw) hg).1

lemma countable_spectrum : Countable (Spectrum K) := by
  have : (Set.univ : Set (Spectrum K)).Countable := by
    refine (Set.countable_iUnion (fun j ↦ (spectrum_finite K j).countable)).mono ?_
    intro w _
    obtain ⟨j,h⟩ := pow_unbounded_of_one_lt ‖w.z‖ (show (1 : ℝ) < 2 by norm_num)
    exact mem_iUnion.mpr ⟨j,h.le⟩
  exact Set.countable_univ_iff.mp this

end OAI.NumberTheory.RankCircuits.Zeta
