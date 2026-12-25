-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Charge
public import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Construct the entire Xi function from the degree measure. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Zeta

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

/-- Exponential moment on a set. -/
def cut (μ : Measure ℝ) (S : Set ℝ) (s : ℝ) :=
  ∫⁻ t in S, ep (s*t) ∂μ

lemma cut_add (μ ν : Measure ℝ) (S) (s) :
    cut (μ+ν) S s = cut μ S s + cut ν S s := by
  simp [cut]

lemma cut_neg {s : ℝ} (h : 0 < s) :
    cut volume (Iic 0) s = ENNReal.ofReal s⁻¹ := by
  unfold cut ep
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Iic h _)
    (Eventually.of_forall fun _ ↦ (exp_pos _).le), integral_exp_mul_Iic h]
  simp

lemma cut_pos {s : ℝ} (h : 1 < s) :
    cut volume (Ici 0) (1-s) = ENNReal.ofReal (s-1)⁻¹ := by
  have h' : 1 - s < 0 := by (set_option backward.isDefEq.respectTransparency false in
                             have q4 := fun (q1 : ¬1 - s < 0) => have q2 : (0 : ℝ) ≤ (1 - s) := ((not_lt.mp q1) :); (lt_irrefl _ (by linear_combination q2 + h : (0 : ℝ) < 0) :)
                             exact Classical.byContradiction q4)
  unfold cut ep
  rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi h' _)
      (Eventually.of_forall fun _ ↦ (exp_pos _).le),
    integral_exp_mul_Ioi h', mul_zero, exp_zero, ← neg_div_neg_eq, neg_neg, neg_sub, one_div]

variable (K : Type*) [Field K] [NumberField K]

lemma cut_reflect (s : ℝ) :
    cut (haar K + charge K) (Iic 0) s = cut (haar K + charge K) (Ici 0) (1-s) := by
  unfold cut
  rw [← lintegral_indicator measurableSet_Iic, ← lintegral_indicator measurableSet_Ici,
    reflect K ((by fun_prop : Measurable (fun t ↦ ep (s*t))).indicator measurableSet_Iic)]
  congr 1; funext t
  by_cases ht : 0 ≤ t
  · simp only [indicator_of_mem (show -t ∈ Iic 0 by simpa),
      indicator_of_mem (show t ∈ Ici 0 by simpa), ← ep_add]
    congr 1; ring
  · simp [ht]

lemma cut_haar (h : moment K 2 < ⊤) (S) (s) :
    cut (haar K) S s = ENNReal.ofReal (pole K) * cut volume S s := by
  simp [cut, haar_eq K h]

lemma moment_reflect (h : moment K 2 < ⊤) {s} (hs : 1 < s) :
    moment K s = ENNReal.ofReal (pole K) * ENNReal.ofReal (s*(s-1))⁻¹ +
      (cut (charge K) (Ici 0) s + cut (charge K) (Ici 0) (1-s)) := by
  have h0 : 0 < s := by (set_option backward.isDefEq.respectTransparency false in
                         have q4 := fun (q1 : ¬0 < s) => have q2 : (s : ℝ) ≤ 0 := ((not_lt.mp q1) :); (lt_irrefl _ (by linear_combination q2 + hs : (0 : ℝ) < 0) :)
                         exact Classical.byContradiction q4)
  have h1 : 0 < s-1 := by (set_option backward.isDefEq.respectTransparency false in
                           have q4 := fun (q1 : ¬0 < s - 1) => have q2 : ((s - 1) : ℝ) ≤ 0 := ((not_lt.mp q1) :); (lt_irrefl _ (by linear_combination q2 + hs : (0 : ℝ) < 0) :)
                           exact Classical.byContradiction q4)
  have h2 := cut_reflect K s
  rw [cut_add, cut_add, cut_haar K h, cut_haar K h, cut_neg h0, cut_pos hs] at h2
  rw [show (s-1)⁻¹ = s⁻¹ + (s*(s-1))⁻¹ by field_simp; ring,
    ENNReal.ofReal_add (by positivity) (by positivity), mul_add, add_assoc] at h2
  have h3 := (ENNReal.add_right_inj (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top)).mp h2
  have hp : moment K s = cut (charge K) (Iic 0) s + cut (charge K) (Ici 0) s := by
    have : NullSingletonClass (charge K) := ⟨charge_atomless K h⟩
    unfold cut moment
    rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici, ← compl_Iic,
      lintegral_add_compl _ measurableSet_Iic]
  rw [hp, h3]
  ac_rfl

/-- Positive half of the theta integral. -/
def ray := complexMGF id ((charge K).restrict (Ici 0))

/-- Entire, symmetric completed zeta function. -/
def xi (s : ℂ) := (pole K : ℂ) + s * (s-1) * (ray K s + ray K (1-s))

lemma xi_symm (s : ℂ) : xi K (1-s) = xi K s := by
  rw [xi, xi, sub_sub_cancel]; ring

lemma xi_one : xi K 1 = pole K := by simp [xi]

lemma cut_le_moment {s t : ℝ} (h : s ≤ t) :
    cut (charge K) (Ici 0) s ≤ moment K t := by
  refine le_trans (b := cut (charge K) (Ici 0) t)
    (lintegral_mono_ae ?_) (setLIntegral_le_lintegral ..)
  exact ae_restrict_of_forall_mem measurableSet_Ici fun x hx ↦
    ep_mono (mul_le_mul_of_nonneg_right h hx)

lemma mgf_eq_cut (s : ℝ) :
    mgf id ((charge K).restrict (Ici 0)) s = (cut (charge K) (Ici 0) s).toReal := by
  rw [mgf, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ (exp_pos _).le)
    (by fun_prop)]
  rfl

lemma ray_real (s : ℝ) : ray K s = (cut (charge K) (Ici 0) s).toReal := by
  rw [ray, complexMGF_ofReal, mgf_eq_cut]

lemma ray_bound {s : ℂ} {x : ℝ} (h : s.re ≤ x) (hx : moment K x < ⊤) :
    ‖ray K s‖ ≤ (moment K x).toReal := by
  refine norm_complexMGF_le_mgf.trans ?_
  rw [mgf_eq_cut]
  exact ENNReal.toReal_mono hx.ne (cut_le_moment K h)

def FinMoments := ∀ s, 1 < s → moment K s < ⊤

lemma entire_ray (h : FinMoments K) : Differentiable ℂ (ray K) := by
  intro s
  refine (analyticAt_complexMGF ?_).differentiableAt
  have hI : integrableExpSet id ((charge K).restrict (Ici 0)) = univ := by
    refine eq_univ_of_forall fun x ↦ ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ (exp_pos _).le)]
    exact (cut_le_moment K (le_max_left x 2)).trans_lt (h _ (by (set_option backward.isDefEq.respectTransparency false in
                                                                 have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                 have q4 := @Cash.Rules.max_rule ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) x 2
                                                                 have q7 := fun (q1 : ¬1 < max x 2) => have q3 : ((max x 2) : ℝ) ≤ 1 := ((not_lt.mp q1) :); have q5 : (2 : ℝ) ≤ (max x 2) := ((And.left (And.right q4)) :);
                                                                   (lt_irrefl _ (by linear_combination q3 + q5 : (0 : ℝ) < 0) :)
                                                                 exact Classical.byContradiction q7)))
  simp [hI]

lemma entire_xi (h : FinMoments K) : Differentiable ℂ (xi K) := by
  have := entire_ray K h
  unfold xi; fun_prop

lemma xi_real (h : FinMoments K) {s : ℝ} (hs : 1 < s) :
    xi K s = ↑(s*(s-1) * (moment K s).toReal) := by
  rw [xi, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
    ray_real, ray_real]
  norm_cast
  rw [moment_reflect K (h 2 (by norm_num)) hs]
  have hp : 0 < s*(s-1) := by (set_option backward.isDefEq.respectTransparency false in
                               have q4 := fun (q1 : ¬0 < s * (s - 1)) => have q2 : ((s * (s - 1)) : ℝ) ≤ 0 := ((not_lt.mp q1) :);
                                 (lt_irrefl _ (by linear_combination (mul_pos (add_pos (by norm_num : (0 : ℝ) < 1) (sub_pos.mpr hs)) (sub_pos.mpr hs)) + q2 : (0 : ℝ) < 0) :)
                               exact Classical.byContradiction q4)
  have h1 := ((cut_le_moment K (le_refl s)).trans_lt (h s hs)).ne
  have h2 := ((cut_le_moment K (show 1-s ≤ s by (set_option backward.isDefEq.respectTransparency false in
                                                 have q4 := fun (q1 : ¬1 - s ≤ s) => have q2 : (s : ℝ) < (1 - s) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination q2 + 2 * hs : (0 : ℝ) < 0) :)
                                                 exact Classical.byContradiction q4))).trans_lt (h s hs)).ne
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add h1 h2,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (show 0 ≤ pole K from ENNReal.toReal_nonneg),
    ENNReal.toReal_ofReal (by positivity)]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := ENNReal.toReal (cut (charge K) (Ici 0) s)
   let q3 := ENNReal.toReal (cut (charge K) (Ici 0) (1 - s))
   let q4 := pole K + s * (s - 1) * (q2 + q3)
   let q5 := s * (s - 1)
   let q6 := q5⁻¹
   let q7 := s * (s - 1) * (pole K * q6 + (ENNReal.toReal (cut (charge K) (Ici 0) s) + ENNReal.toReal (cut (charge K) (Ici 0) (1 - s))))
   let q9 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q10 := Cash.Proof.pre s 1 Cash.Proof.eps
   have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q9 q10) rfl
   have q12 := Cash.Proof.preB s _ _ _ 1 1 (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps)
   have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q12 rfl
   have q14 := @Cash.Proof.ajs ℝ q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ q10) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre s 2 Cash.Proof.eps))
   have q15 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 s) (@Cash.Proof.normSub ℝ _ s _ _ _ _ (@Cash.Proof.normAtom ℝ q9 s) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl))
     (@Cash.Proof.ajs ℝ _ _ _)) (Cash.Proof.mulR _ _ _ _ _ _ q11 q13 q14)
   have q16 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre s 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q17 := @Cash.Proof.cLeaf ℝ q9 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q18 := Cash.Proof.both _ _ _ _ _ _ _ q16 q17 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q9) (Cash.Proof.normNeg _ _ _ q15 q18) (@Cash.Proof.azl ℝ _ _)
   have q21 := fun (q8 : q5 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q19 q8
   let q23 := Cash.Proof.pre q6 1 Cash.Proof.eps
   have q24 := Cash.Proof.preL s _ _ _ 2 (@Cash.Proof.epsL ℝ q9 q23)
   have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q24 (@Eq.refl Bool true)
   have q26 := Cash.Proof.preL s _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q23)
   have q27 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q26 rfl
   let q28 := Cash.Proof.pre s 2 q23
   let q29 := Cash.Proof.pre s 1 q23
   have q30 := @Cash.Proof.ajs ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q28) (Cash.Proof.leaf ⟨0, 1, 0⟩ q29)
   have q31 := Cash.Proof.normMul _ _ _ _ _ q15 (@Cash.Proof.invOther ℝ _ q5 q5 _ _ q15 q15 (@Cash.Proof.normAtom ℝ _ q6)) (Cash.Proof.mulL _ _ _ _ _ _ q25 q27 q30)
   have q32 := @Cash.Proof.cLeaf ℝ q9 q29 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q33 := @Cash.Proof.cLeaf ℝ q9 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q34 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q29) (Cash.Proof.leaf ⟨1, 0, 0⟩ q28) (Cash.Proof.leaf ⟨1, 0, 0⟩ q29) (Cash.Proof.leaf ⟨0, 1, 0⟩ q28) Cash.Proof.z Cash.Proof.z Cash.Proof.z q32 q33
     (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q35 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q9) (Cash.Proof.normNeg _ _ _ q31 q34) (@Cash.Proof.aj ℝ _ _ _)
   have q37 := fun (q22 : q5 * q5⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q35 q22
   have q38 := And.right (And.right (@Cash.Rules.inv_rule ℝ q9 q5))
   have q40 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre s 2 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q41 := @Cash.Proof.cLeaf ℝ q9 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q42 := Cash.Proof.both _ _ _ _ _ _ _ q40 q41 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q43 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q5 _ _ _ _ q15 (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q9) (@Cash.Proof.azl ℝ q9 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) hp
   have q45 := fun (q39 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre s 2 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q10))) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q39 q43 q42)
   have q46 := Or.resolve_left (Or.imp q21 q37 (And.right (And.right q38))) q45
   let q47 := Cash.Proof.pre (pole K) 1 Cash.Proof.eps
   have q48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 q47) rfl
   have q49 := @Cash.Proof.preR ℝ _ (pole K) q29 Cash.Proof.eps q29 1 (@Cash.Proof.epsR ℝ q9 q29)
   have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q49 (@Eq.refl Bool true)
   have q51 := @Cash.Proof.preR ℝ _ (pole K) q28 Cash.Proof.eps q28 1 (@Cash.Proof.epsR ℝ q9 q28)
   have q52 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q51 (@Eq.refl Bool true)
   let q53 := Cash.Proof.pre (pole K) 1 q29
   let q54 := Cash.Proof.leaf ⟨1, 0, 0⟩ q53
   let q55 := Cash.Proof.pre (pole K) 1 q28
   let q56 := Cash.Proof.leaf ⟨0, 1, 0⟩ q55
   have q57 := Cash.Proof.mulL _ _ _ _ _ _ q50 q52 (@Cash.Proof.aj ℝ q9 q54 q56)
   have q58 := Cash.Proof.mulL _ _ _ _ _ _ q48 q57 (@Cash.Proof.ajs ℝ _ _ _)
   have q59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q9 q47) rfl
   have q60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q9 q53) (@Eq.refl Bool true)
   have q61 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q55) (@Eq.refl Bool true)
   let q62 := Cash.Proof.leaf ⟨0, 1, 0⟩ q53
   let q63 := Cash.Proof.leaf ⟨1, 0, 0⟩ q55
   have q64 := Cash.Proof.mulL _ _ _ _ _ _ q60 q61 (@Cash.Proof.aj ℝ q9 q62 q63)
   let q65 := Cash.Proof.node q62 q63
   have q66 := @Cash.Proof.aj ℝ q9 q65 (Cash.Proof.leaf ⟨0, 1, 0⟩ q47)
   have q67 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q46 q58) (Cash.Proof.mulL _ _ _ _ _ _ q64 q59 q66)
   have q69 := @Cash.Proof.cLeaf ℝ q9 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q70 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q9) q69
   have q71 := @Cash.Proof.ajs ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q10) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q72 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 s) q70 q71
   have q73 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 s) q72 (Cash.Proof.mulR _ _ _ _ _ _ q11 q13 q14)
   have q74 := Cash.Proof.preL (pole K) _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q23)
   have q75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q74 rfl
   have q76 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 (pole K)) (@Cash.Proof.normAtom ℝ q9 q6) q75
   let q77 := Cash.Proof.pre q2 1 Cash.Proof.eps
   let q78 := Cash.Proof.leaf ⟨1, 0, 0⟩ q77
   let q79 := Cash.Proof.pre q3 1 Cash.Proof.eps
   let q80 := Cash.Proof.leaf ⟨1, 0, 0⟩ q79
   have q81 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q2) (@Cash.Proof.normAtom ℝ q9 q3) (@Cash.Proof.aj ℝ q9 q78 q80)
   let q82 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (pole K) 1 q23)
   have q83 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q78 q82) q80
   have q84 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q9 q82 q78) q83
   have q85 := @Cash.Proof.preL ℝ _ s Cash.Proof.eps q77 q77 2 (@Cash.Proof.epsL ℝ q9 q77)
   have q86 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q85 (@Eq.refl Bool true)
   have q87 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR (pole K) _ _ _ 1 q24) (@Eq.refl Bool true)
   let q88 := Cash.Proof.pre s 2 q77
   let q89 := Cash.Proof.leaf ⟨1, 0, 0⟩ q88
   have q90 := Cash.Proof.mulR _ _ _ _ _ _ q86 q87 (@Cash.Proof.aj ℝ q9 q89 q63)
   have q91 := Cash.Proof.preL s _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q77)
   have q92 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q91 rfl
   have q93 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR (pole K) _ _ _ 1 q26) (@Eq.refl Bool true)
   let q94 := Cash.Proof.pre s 1 q77
   let q95 := Cash.Proof.leaf ⟨0, 1, 0⟩ q94
   have q96 := Cash.Proof.mulR _ _ _ _ _ _ q92 q93 (@Cash.Proof.ajs ℝ q9 q95 q62)
   have q97 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q89 q62) (Cash.Proof.node q95 q63)
   have q98 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q89 q62) (@Cash.Proof.ajs ℝ q9 q63 q95) q97
   have q99 := @Cash.Proof.preL ℝ _ s Cash.Proof.eps q79 q79 2 (@Cash.Proof.epsL ℝ q9 q79)
   have q100 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q99 (@Eq.refl Bool true)
   have q101 := Cash.Proof.preL s _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q79)
   have q102 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q101 rfl
   let q103 := Cash.Proof.pre s 2 q79
   let q104 := Cash.Proof.pre s 1 q79
   have q105 := @Cash.Proof.ajs ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q103) (Cash.Proof.leaf ⟨0, 1, 0⟩ q104)
   have q106 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q90 q96 q98) (Cash.Proof.mulL _ _ _ _ _ _ q100 q102 q105) (@Cash.Proof.aj ℝ _ _ _)
   have q107 := Cash.Proof.normMul _ _ _ _ _ q73 (Cash.Proof.normAdd _ _ _ _ _ q76 q81 q84) q106
   have q108 := Cash.Proof.normMul _ _ _ _ _ q73 q81 (@Cash.Proof.mulR ℝ _ q78 q80 _ _ _ _ (@Cash.Proof.mulL ℝ _ _ _ q78 q89 q95 _ q86 q92 (@Cash.Proof.aj ℝ _ q89 q95)) (Cash.Proof.mulL _ _ _ _ _ _ q100 q102 q105) (@Cash.Proof.aj ℝ _ _ _))
   have q109 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 (pole K)) q108 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have q110 := @Cash.Proof.cLeaf ℝ q9 q88 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q111 := @Cash.Proof.cLeaf ℝ q9 q94 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q112 := @Cash.Proof.both ℝ _ q89 q95 (Cash.Proof.leaf ⟨0, 1, 0⟩ q88) (Cash.Proof.leaf ⟨1, 0, 0⟩ q94) Cash.Proof.z Cash.Proof.z Cash.Proof.z q110 q111 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q113 := @Cash.Proof.cLeaf ℝ q9 q104 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q114 := @Cash.Proof.cLeaf ℝ q9 q103 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q115 := @Cash.Proof.cLeaf ℝ q9 q47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q116 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q103) (Cash.Proof.leaf ⟨1, 0, 0⟩ q47) (Cash.Proof.leaf ⟨0, 1, 0⟩ q103) (Cash.Proof.leaf ⟨0, 1, 0⟩ q47) Cash.Proof.z Cash.Proof.z Cash.Proof.z q114 q115
     (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q117 := Cash.Proof.both _ _ _ _ _ _ _ q113 q116 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q118 := Cash.Proof.both _ _ _ _ _ _ _ q112 q117 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q119 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ q62 q63 q65 (@Cash.Proof.left0 ℝ _ q89 q62 _ _ q62 q110 (@Cash.Proof.azl ℝ _ q62)) (@Cash.Proof.left0 ℝ _ q95 q63 _ _ q63 q111 (@Cash.Proof.azl ℝ _ q63))
     (@Cash.Proof.aj ℝ q9 q62 q63)) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q113 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q114 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azl ℝ _ _)) q66
   have q120 := Cash.Proof.normSub _ _ _ _ _ q107 (Cash.Proof.normNeg _ _ _ q109 q118) q119
   have q121 := fun (q68 : Cash.Proof.cmp Cash.Proof.Kind.gt q4 q7) => Cash.Proof.certify _ _ _ _ q120 q68
   have q123 := @Cash.Proof.cLeaf ℝ q9 q53 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q124 := @Cash.Proof.both ℝ _ q89 q62 (Cash.Proof.leaf ⟨0, 1, 0⟩ q88) q54 Cash.Proof.z Cash.Proof.z Cash.Proof.z q110 q123 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q125 := @Cash.Proof.cLeaf ℝ q9 q55 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q126 := @Cash.Proof.both ℝ _ q95 q63 (Cash.Proof.leaf ⟨1, 0, 0⟩ q94) q56 Cash.Proof.z Cash.Proof.z Cash.Proof.z q111 q125 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q127 := Cash.Proof.both _ _ _ _ _ _ _ q124 q126 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q128 := Cash.Proof.both _ _ _ _ _ _ _ q113 q114 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q129 := Cash.Proof.both _ _ _ _ _ _ _ q127 q128 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q130 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ q54 q89 _ q54 q110 (@Cash.Proof.azl ℝ _ q54)) (@Cash.Proof.right0 ℝ _ _ q56 q95 _ q56 q111 (@Cash.Proof.azl ℝ _ q56)) (@Cash.Proof.aj ℝ q9 q54 q56)
   have q131 := @Cash.Proof.azl ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q47)
   have q132 := Cash.Proof.both _ _ _ _ _ _ _ q113 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q114 (@Cash.Proof.azl ℝ _ _)) q131
   have q133 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q54 q56) (Cash.Proof.leaf ⟨1, 0, 0⟩ q47)
   have q134 := Cash.Proof.normSub _ _ _ _ _ q109 (Cash.Proof.normNeg _ _ _ q107 q129) (Cash.Proof.both _ _ _ _ _ _ _ q130 q132 q133)
   have q135 := fun (q122 : Cash.Proof.cmp Cash.Proof.Kind.gt q7 q4) => Cash.Proof.certify _ _ _ _ q134 q122
   have q137 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q47) rfl
   have q138 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q53) rfl
   have q139 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q9 q55) rfl
   have q140 := @Cash.Proof.mulL ℝ _ q62 q63 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q54 q56 (Cash.Proof.node q54 q56) q138 q139 (@Cash.Proof.aj ℝ q9 q54 q56)
   have q141 := Cash.Proof.heqMul _ _ _ q67 (Cash.Proof.mulL _ _ _ _ _ _ q140 q137 q133)
   have q143 := fun (q136 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q65 (Cash.Proof.leaf ⟨0, 1, 0⟩ q47))) => have q142 := (Cash.Proof.hadd _ _ _ _ _ q136 q141 (@Cash.Proof.both ℝ _ q65 _ _ _ _ _ _
     (@Cash.Proof.both ℝ _ q62 q63 q54 q56 _ _ _ q123 q125 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)) (@Cash.Proof.cLeaf ℝ _ q47 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q9 Cash.Proof.z)) :); (Cash.Proof.hfalse q142 :)
   have q146 := fun (q1 : ¬q4 = q7) => have q144 := (Or.resolve_left (Or.imp q121 q135 (Cash.Proof.neCases _ _ _ q1)) q143 :); have q145 := (Cash.Proof.hadd _ _ _ _ _ q67 q144 (@Cash.Proof.both ℝ _ q65 _ _ _ _ _ _
     (@Cash.Proof.both ℝ _ q62 q63 q54 q56 _ _ _ q123 q125 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)) (@Cash.Proof.cLeaf ℝ _ q47 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q9 Cash.Proof.z)) :); (Cash.Proof.hfalse q145 :)
   exact Classical.byContradiction q146)

end OAI.NumberTheory.RankCircuits.Zeta
