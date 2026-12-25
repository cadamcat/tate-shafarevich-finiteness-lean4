-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Charge
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! Mellin integral computation, exploiting pure gamma type for Galois fields. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Zeta

open Real Set MeasureTheory NumberField Module
open scoped ENNReal

variable (K : Type*) [Field K] [NumberField K]

open Classical in
/-- Gamma step: 2 for totally real, 1 for totally complex. -/
def k : ℕ := if ∃ w : InfinitePlace K, w.IsReal then 2 else 1

def d : ℝ := finrank ℚ K
def copies := Fintype.card (InfinitePlace K)
def C : ℝ := d K / 2 * (rdLog K - log (2*π / k K))

lemma d_pos : 0 < d K := deg_cast_pos K

lemma k_cases : k K = 1 ∨ k K = 2 := by unfold k; split <;> simp

lemma k_pos : 0 < (k K : ℝ) := by (set_option backward.isDefEq.respectTransparency false in
                                   rename_i qi1 qi2
                                   let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                   let q5 : ℝ := Cash.Proof.pre (Nat.cast (k K)) 1 Cash.Proof.eps
                                   have q6 := @Cash.Proof.cLeaf ℝ q3 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast (k K))) q6
                                   have q8 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
                                   have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 1) q7 q8
                                   have q10 := fun (q2 : k K = 1) => have q4 := (@Cash.Proof.sendCmp ℝ q3 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.eq (k K) 1 q2 :); (Cash.Proof.certify _ _ _ _ q9 q4 :)
                                   have q14 := fun (q11 : k K = 2) => have q12 := (@Cash.Proof.sendCmp ℝ q3 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.eq (k K) 2 q11 :);
                                     (Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normNat ℝ _ 2) q7 (@Cash.Proof.aj ℝ _ _ _)) q12 :)
                                   have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                   have q17 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q5) rfl
                                   have q18 := Cash.Proof.mulL _ _ _ _ _ _ q16 q17 (@Cash.Proof.aj ℝ _ _ _)
                                   have q20 := @Cash.Proof.cLeaf ℝ q3 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                   have q26 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) q25
                                   have q27 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                   have q28 := Cash.Proof.mulL _ _ _ _ _ _ q27 q17 (@Cash.Proof.aj ℝ _ _ _)
                                   have q29 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                   have q30 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5)
                                   have q35 := fun (q1 : @Not (@LT.lt ℝ _ 0 (Nat.cast (k K)))) => have q21 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normZero ℝ _) q7
                                     (@Cash.Proof.azl ℝ _ _)) (Cash.Proof.negLT _ _ _ q1) :); have q23 := (fun (q15 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                     ⟨0, 1, 0⟩ q5))) => have q19 := (Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (Cash.Proof.heqMul _ _ _ q15 q18) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                     (@Cash.Proof.azl ℝ _ _)) :); have q22 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q21 q19 q20 :); (Cash.Proof.hfalse q22 :) :); have q33 := (fun (q24 : Cash.Proof.Holds Cash.Proof.Kind.eq
                                     (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q5))) => have q31 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q26 (Cash.Proof.heqMul _ _ _ q24 q28)
                                     (Cash.Proof.right0 _ _ _ _ _ q29 q30) :); have q32 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q21 q31 q20 :); (Cash.Proof.hfalse q32 :) :); (Or.elim (Or.imp q10 q14 (@k_cases _ _ qi2)) q23 q33 :)
                                   exact Classical.byContradiction q35)

lemma k_rat : k ℚ = 2 := if_pos ⟨.mk (Rat.castHom _),
  InfinitePlace.isReal_mk_iff.mpr (ComplexEmbedding.isReal_iff.mpr (Subsingleton.elim ..))⟩

lemma k_complex [IsTotallyComplex K] : k K = 1 := by
  refine if_neg ?_
  rintro ⟨w,h⟩
  have : w.mult = 2 := IsTotallyComplex.mult_eq w
  exact (by decide : ¬ (1:ℕ) = 2) ((InfinitePlace.mult_isReal ⟨w,h⟩).symm.trans this)

variable [IsGalois ℚ K]

lemma mult_k (w : InfinitePlace K) : w.mult * k K = 2 := by
  classical
  unfold k
  split
  · next h =>
      obtain ⟨v,hv⟩ := h
      have hw : w.IsReal := by
        obtain ⟨σ,h⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ)
          v.embedding w.embedding (Subsingleton.elim ..)
        rw [← InfinitePlace.mk_embedding v, InfinitePlace.isReal_mk_iff] at hv
        rw [← InfinitePlace.mk_embedding w, ← h, InfinitePlace.isReal_mk_iff]
        exact hv.comp _
      simp [InfinitePlace.mult, hw]
  · next h =>
      have hw : ¬ w.IsReal := fun hw ↦ h ⟨w,hw⟩
      simp [InfinitePlace.mult, hw]

lemma copies_eq : (copies K : ℝ) = d K * k K / 2 := by
  rw [eq_div_iff (by norm_num)]
  unfold d copies
  norm_cast
  rw [← InfinitePlace.sum_mult_eq, Finset.sum_mul]
  simp [mult_k]

lemma mult_val (w : InfinitePlace K) : (w.mult : ℝ) = 2 / k K := by
  rw [eq_div_iff (k_pos K).ne']
  exact_mod_cast mult_k K w

lemma log_integral {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫ x : ℝ, exp (2*a*x - r*(exp x)^2)) = exp (-a * log r) * Gamma a / 2 := by
  rw [eq_div_iff (by norm_num), ← integral_mul_const]
  rw [show exp (-a * log r) = (1/r)^a by
    rw [Real.rpow_def_of_pos (by positivity), one_div, log_inv]; congr 1; ring]
  rw [← integral_rpow_mul_exp_neg_mul_Ioi ha hr]
  have him : (fun x : ℝ ↦ exp (2*x)) '' univ = Ioi 0 := by
    ext y
    refine ⟨?_, fun hy ↦ ⟨log y / 2, trivial, by
      beta_reduce; rw [mul_div_cancel₀ _ (by simp), exp_log hy]⟩⟩
    rintro ⟨x,-,rfl⟩; exact exp_pos _
  rw [← him, integral_image_eq_integral_deriv_smul_of_monotoneOn MeasurableSet.univ
    (f := fun x ↦ exp (2*x))
    (f' := fun x ↦ exp (2*x) * (2*1))
    (fun x _ ↦ ((hasDerivAt_id' x).const_mul 2).exp.hasDerivWithinAt)
    (fun x _ y _ h ↦ exp_le_exp.mpr (by (set_option backward.isDefEq.respectTransparency false in
                                         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                         let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                         have q4 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre x 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 x) q4
                                         have q6 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre y 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps))
                                         have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 y) q5 q6
                                         have q8 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ q7 h
                                         have q9 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre x 1 Cash.Proof.eps)
                                         have q10 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q9 rfl
                                         have q11 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 2) (@Cash.Proof.normAtom ℝ q3 x) q10
                                         have q12 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre y 1 Cash.Proof.eps)
                                         have q13 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q12 rfl
                                         have q14 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 2) (@Cash.Proof.normAtom ℝ q3 y) q13
                                         have q15 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre y 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                         have q16 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre y 1 Cash.Proof.eps))
                                         have q17 := Cash.Proof.normSub _ _ _ _ _ q11 (Cash.Proof.normNeg _ _ _ q14 q15) q16
                                         have q19 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre x 1 Cash.Proof.eps)
                                         have q20 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q19 rfl
                                         have q21 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre y 1 Cash.Proof.eps)
                                         have q22 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) q21 rfl
                                         have q23 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre y 1 Cash.Proof.eps))
                                         have q25 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre x 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q26 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre y 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q27 := Cash.Proof.both _ _ _ _ _ _ _ q25 q26 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                         have q29 := fun (q1 : ¬2 * x ≤ 2 * y) => have q18 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q17 (Cash.Proof.negLE _ _ _ q1) :); have q24 := (Cash.Proof.hmul _ _ _ _ _ q18 (@Cash.Proof.hpos ℝ q3
                                           (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q20 q22 q23) :); have q28 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q8 q24 q27 :); (Cash.Proof.hfalse q28 :)
                                         exact Classical.byContradiction q29))), setIntegral_univ]
  congr 1; funext x
  rw [Real.rpow_def_of_pos (exp_pos _), log_exp, smul_eq_mul, mul_one,
    mul_right_comm (exp (2*x)), ← exp_add, ← exp_add, two_mul x, exp_add x]
  congr 2; ring

def infFactor (s : ℝ) :=
  exp (C K * s) * (Gamma (s / k K) / 2)^copies K

omit [IsGalois ℚ K] in
lemma infFactor_pos {s : ℝ} (hs : 0 < s) : 0 < infFactor K s := by
  have := Gamma_pos_of_pos (div_pos hs (k_pos K))
  unfold infFactor; positivity

lemma cell_mellin (J : FI K) {s : ℝ} (hs : 0 < s) :
    (∫ y : Y K, exp (s * deg J y) * Point.weight y) =
      infFactor K s * exp (s * mass J) := by
  let r := 2*π / k K
  have hr : 0 < r := by have := k_pos K; unfold r; positivity
  let a := s / k K
  have ha : 0 < a := div_pos hs (k_pos K)
  let c := s * (offset K + mass J)
  have cell (y) : exp (s * deg J y) * Point.weight y = exp c *
      ∏ w, exp (2*a*y w - r*(exp (y w))^2) := by
    rw [Point.weight, ← exp_add, ← exp_sum, ← exp_add, deg,
      mul_add, add_assoc, sumArch, sumArch,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 2
    exact Finset.sum_congr rfl fun w _ ↦ by rw [mult_val]; unfold a r; ring
  simp_rw [cell]
  rw [integral_const_mul, integral_fintype_prod_volume_eq_prod
    (f := fun (_ : InfinitePlace K) x ↦ exp (2*a*x - r*(exp x)^2))]
  rw [Finset.prod_const, Finset.card_univ, log_integral ha hr, mul_div_assoc, mul_pow,
    ← exp_nat_mul, ← mul_assoc, ← exp_add, infFactor, mul_right_comm (exp (C K * s)),
    ← exp_add]
  congr 2
  rw [← copies, copies_eq]
  unfold c a r C offset d
  have := k_pos K
  field_simp; ring

open Classical in
lemma cell_charge (J : FI K) {s : ℝ} (hs : 0 < s) :
    (∫⁻ y : Y K, ep (s * Point.b ⟨J,y⟩) * Point.W ⟨J,y⟩) =
      if 1 ≤ J then ENNReal.ofReal (infFactor K s) * ep (s * mass J) else 0 := by
  simp only [Point.W]
  split
  · have hi : Integrable (fun y ↦ exp (s * deg J y) * Point.weight y) := by
      by_contra hn
      exact (mul_pos (infFactor_pos K hs) (exp_pos _)).ne'
        ((cell_mellin K J hs).symm.trans (integral_undef hn))
    rw [ep, ← ENNReal.ofReal_mul (infFactor_pos K hs).le, ← cell_mellin K J hs,
      ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ ↦
        mul_nonneg (exp_pos _).le (exp_pos _).le)]
    simp_rw [ENNReal.ofReal_mul (exp_pos _).le]
    rfl
  · simp

omit [IsGalois ℚ K] in
lemma tsum_entire (f : FI K → ℝ≥0∞) :
    (∑' J, {J : FI K | 1 ≤ J}.indicator f J) =
      ∑' I : II K, f (entire I).val := by
  rw [← tsum_subtype]
  exact (entire.tsum_eq (fun J ↦ f J.val)).symm

lemma moment_mellin {s : ℝ} (hs : 0 < s) :
    moment K s = ENNReal.ofReal (infFactor K s) *
      ∑' I : II K, ep (-s * log (Ideal.absNorm I.val)) := by
  classical
  rw [moment, lintegral_charge K (show Measurable (fun t ↦ ep (s*t)) by fun_prop),
    Point.integrate
      ((continuous_ep.measurable.fun_comp
        (measurable_const.fun_mul Point.meas_b)).fun_mul Point.meas_W)]
  simp_rw [cell_charge K _ hs]
  refine (tsum_entire K (fun J ↦ ENNReal.ofReal (infFactor K s) *
    ep (s * mass J))).trans ?_
  simp_rw [entire_mass, mul_neg, neg_mul, ENNReal.tsum_mul_left]

end OAI.NumberTheory.RankCircuits.Zeta
