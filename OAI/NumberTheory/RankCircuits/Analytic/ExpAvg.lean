-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Analytic.Gauge
public import OAI.NumberTheory.RankCircuits.Config.Cost
public import Mathlib.NumberTheory.Harmonic.GammaDeriv

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.GScan

open Real Set MeasureTheory Filter

def avg (f : ℝ → ℝ) :=
  ∫ x in Ioi (0 : ℝ), exp (-x) * f x

lemma avg_log :
    avg (fun x ↦ x * log x) = 1 - eulerMascheroniConstant := by
  have hg : Complex.Gamma =ᶠ[nhds ((1:ℕ)+1 : ℂ)] Complex.GammaIntegral := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually (Ioi_mem_nhds
      (show 0 < ((1:ℕ)+1 : ℂ).re by norm_num))] using fun _ ↦ Complex.Gamma_eq_integral
  have h := hg.deriv_eq
  rw [Complex.deriv_Gamma_nat, (Complex.hasDerivAt_GammaIntegral
    (show 0 < ((1:ℕ)+1 : ℂ).re by norm_num)).deriv] at h
  norm_num at h
  rw [← Complex.ofReal_inj, avg, Complex.ofReal_sub, Complex.ofReal_one,
    ← integral_complex_ofReal]
  rw [sub_eq_neg_add, h]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  push_cast
  ring

structure Mean (f : ℝ → ℝ) (r : ℝ) : Prop where
  int : IntegrableOn (fun x ↦ exp (-x) * f x) (Ioi 0)
  eq : avg f = r

variable {f g : ℝ → ℝ} {r s : ℝ}

lemma Mean.of_ne_zero (h : avg f = r) (hne : r ≠ 0) : Mean f r :=
  ⟨by by_contra hh; exact hne (h.symm.trans (integral_undef hh)),h⟩

lemma Mean.add (hf : Mean f r) (hg : Mean g s) :
    Mean (fun x ↦ f x + g x) (r+s) := by
  constructor
  · simp_rw [mul_add]
    exact hf.int.add hg.int
  rw [← hf.eq, ← hg.eq, avg, avg, avg, ← integral_add hf.int hg.int]
  simp_rw [mul_add]

lemma Mean.mul (c : ℝ) (hf : Mean f r) :
    Mean (fun x ↦ c * f x) (c*r) := by
  constructor
  · simp_rw [mul_left_comm (exp _) c]
    exact hf.int.const_mul c
  rw [← hf.eq, avg, avg, ← integral_const_mul]
  simp_rw [mul_left_comm (exp _) c]

lemma mean_pow (n : ℕ) : Mean (fun x ↦ x^n) n.factorial := by
  refine Mean.of_ne_zero ?_ (by positivity)
  rw [avg, ← Gamma_nat_eq_factorial, Gamma_eq_integral (by positivity), add_sub_cancel_right]
  simp_rw [Real.rpow_natCast]

lemma mean_const (c : ℝ) : Mean (fun _ ↦ c) c := by
  simpa using (mean_pow 0).mul c

lemma mean_id : Mean (fun x ↦ x) 1 := by simpa using mean_pow 1

lemma mean_sq : Mean (fun x ↦ x^2) 2 := by simpa using mean_pow 2

lemma mean_moment (a b c d : ℝ) :
    Mean (fun x ↦ a + b*x + c*x^2 + d*(x*log x))
      (a + b + c*2 + d*(1 - eulerMascheroniConstant)) := by
  simpa only [mul_one] using ((((mean_const a).add (mean_id.mul b)).add (mean_sq.mul c)).add
    ((Mean.of_ne_zero avg_log (by (set_option backward.isDefEq.respectTransparency false in
                                   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                                   have q7 := fun (q1 : ¬1 - eulerMascheroniConstant ≠ 0) => have q4 : (eulerMascheroniConstant : ℝ) < (2 / 3) := (eulerMascheroniConstant_lt_two_thirds :);
                                     have q5 : ((1 - eulerMascheroniConstant) : ℝ) = 0 := ((Classical.byContradiction q1) :); (lt_irrefl _ (by linear_combination q4 + q5 : (0 : ℝ) < 0) :)
                                   exact Classical.byContradiction q7))).mul d))

lemma mean_gauge {a : ℝ} (ha : 0 < a) (hf : Config.Gauge f) :
    Mean (fun x ↦ f (a⁻¹ * x)) (Config.expAvg a f) := by
  constructor
  · obtain ⟨hc,C,hC⟩ := hf
    have hm := ((mean_const 1).add (mean_id.mul a⁻¹)).mul C
    refine Integrable.mono' hm.int (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_)
    · exact (by fun_prop : ContinuousOn (fun x ↦ exp (-x)) _).mul
        (hc.comp' (by fun_prop) (fun x hx ↦ show 0 ≤ a⁻¹ * x by (set_option backward.isDefEq.respectTransparency false in
                                                                 let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                 have q4 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q3 a) (@Cash.Proof.normAtom ℝ q3 a) (@Cash.Proof.normAtom ℝ q3 (a⁻¹))
                                                                 have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                 have q6 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a⁻¹ 1 Cash.Proof.eps))
                                                                 have q8 := fun (q2 : 0 < a⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q4 q5 q6) q2
                                                                 let q10 := Cash.Proof.pre a 1 Cash.Proof.eps
                                                                 have q11 := @Cash.Proof.cLeaf ℝ q3 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                 have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 a) q11
                                                                 have q13 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q10)
                                                                 have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q12 q13
                                                                 have q16 := fun (q9 : a ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q14 q9
                                                                 have q17 := And.right (And.right (@Cash.Rules.inv_rule ℝ q3 a))
                                                                 have q19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                 have q20 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q10)
                                                                 have q21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 a) q19 q20
                                                                 have q22 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q21 ha
                                                                 have q23 := @Cash.Proof.cLeaf ℝ q3 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                 have q25 := fun (q18 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ q10)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q18 q22 q23)
                                                                 have q26 := Or.resolve_right (Or.imp q8 q16 (And.left q17)) q25
                                                                 have q27 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps))
                                                                 have q28 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 x) q19 q27
                                                                 have q29 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q28 (Iff.mp (@mem_Ioi ℝ instPreorder 0 x) hx)
                                                                 have q30 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre x 1 Cash.Proof.eps)
                                                                 have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (a⁻¹) _ _ _ 1 q30) rfl
                                                                 have q32 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre a⁻¹ 1 (Cash.Proof.pre x 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                 have q33 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ x _ _ _ (@Cash.Proof.normAtom ℝ q3 (a⁻¹)) (@Cash.Proof.normAtom ℝ q3 x) q31) q32
                                                                 have q34 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a⁻¹ 1 (Cash.Proof.pre x 1 Cash.Proof.eps)))
                                                                 have q35 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q33 q34
                                                                 have q38 := fun (q1 : ¬0 ≤ a⁻¹ * x) => have q36 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q35 (Cash.Proof.negLE _ _ _ q1) :);
                                                                   have q37 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q26 q29 q31) q36 q32 :); (Cash.Proof.hfalse q37 :)
                                                                 exact Classical.byContradiction q38)))
    rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le]
    gcongr
    exact hC _ (by (set_option backward.isDefEq.respectTransparency false in
                    let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                    have q4 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q3 a) (@Cash.Proof.normAtom ℝ q3 a) (@Cash.Proof.normAtom ℝ q3 (a⁻¹))
                    have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                    have q6 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a⁻¹ 1 Cash.Proof.eps))
                    have q8 := fun (q2 : 0 < a⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q4 q5 q6) q2
                    let q10 := Cash.Proof.pre a 1 Cash.Proof.eps
                    have q11 := @Cash.Proof.cLeaf ℝ q3 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 a) q11
                    have q13 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q10)
                    have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q12 q13
                    have q16 := fun (q9 : a ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q14 q9
                    have q17 := And.right (And.right (@Cash.Rules.inv_rule ℝ q3 a))
                    have q19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                    have q20 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q10)
                    have q21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 a) q19 q20
                    have q22 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q21 ha
                    have q23 := @Cash.Proof.cLeaf ℝ q3 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q25 := fun (q18 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ q10)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q18 q22 q23)
                    have q26 := Or.resolve_right (Or.imp q8 q16 (And.left q17)) q25
                    have q27 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps))
                    have q28 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 x) q19 q27
                    have q29 := @mem_Ioi ℝ instDistribLatticeOfLinearOrder.toSemilatticeInf.toPreorder 0 x
                    have q30 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q28 (Iff.mp q29 hx)
                    have q31 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre x 1 Cash.Proof.eps)
                    have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (a⁻¹) _ _ _ 1 q31) rfl
                    have q33 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre a⁻¹ 1 (Cash.Proof.pre x 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q34 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ x _ _ _ (@Cash.Proof.normAtom ℝ q3 (a⁻¹)) (@Cash.Proof.normAtom ℝ q3 x) q32) q33
                    have q35 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a⁻¹ 1 (Cash.Proof.pre x 1 Cash.Proof.eps)))
                    have q36 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q34 q35
                    have q39 := fun (q1 : ¬a⁻¹ * x ≥ 0) => have q37 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q36 (Cash.Proof.negLE _ _ _ q1) :); have q38 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _
                      (Cash.Proof.hmul _ _ _ _ _ q26 q30 q32) q37 q33 :); (Cash.Proof.hfalse q38 :)
                    exact Classical.byContradiction q39))
  · have h := integral_comp_mul_left_Ioi (fun x ↦ exp (-x) * f (a⁻¹ * x)) 0 ha
    simp_rw [mul_zero, smul_eq_mul, inv_mul_cancel_left₀ ha.ne'] at h
    rw [eq_inv_mul_iff_mul_eq₀ ha.ne'] at h
    rw [avg, ← h, ← integral_const_mul, Config.expAvg]
    simp_rw [neg_mul, mul_assoc]

lemma Mean.le (hf : Mean f r) (hg : Mean g s) (h : ∀ x, 0 < x → f x ≤ g x) : r ≤ s := by
  rw [← hf.eq, ← hg.eq]
  exact setIntegral_mono_on hf.int hg.int measurableSet_Ioi fun x hx ↦
    mul_le_mul_of_nonneg_left (h x hx) (exp_pos _).le

lemma gauge_lipschitzWith {K} (hf : LipschitzWith K f) : Config.Gauge f := by
  refine ⟨hf.continuous.continuousOn, |f 0|+K, fun x hx ↦ ?_⟩
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := f 0
   let q3 := |q2|
   let q4 := NNReal.toReal K
   let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q7 := x - 0
   let q8 := |q7|
   let q9 := Cash.Proof.pre q8 1 Cash.Proof.eps
   let q10 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
   have q11 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q4) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
     (NNReal.coe_nonneg K)
   have q12 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
     (And.left (@Cash.Rules.abs_rule ℝ q6 q2))
   have q13 := Cash.Proof.hadd _ _ _ _ _ q11 q12 (@Cash.Proof.aj ℝ _ _ _)
   have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   let q15 := Cash.Proof.pre x 1 Cash.Proof.eps
   have q16 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q15)
   have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 x) q14 q16
   have q18 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q17 hx
   have q19 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q15)
   have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q19 rfl
   have q21 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q15)
   have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q21 rfl
   have q23 := Cash.Proof.mulL _ _ _ _ _ _ q20 q22 (@Cash.Proof.aj ℝ _ _ _)
   have q24 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q13 q18 q23
   let q25 := Cash.Proof.pre q2 1 Cash.Proof.eps
   have q26 := @Cash.Proof.cLeaf ℝ q6 q25 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q27 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNeg ℝ _ q2 _ _ (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) q26
   let q28 := Cash.Proof.pre q3 1 Cash.Proof.eps
   let q29 := Cash.Proof.leaf ⟨1, 0, 0⟩ q28
   let q30 := Cash.Proof.leaf ⟨1, 0, 0⟩ q25
   have q31 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) q27 (@Cash.Proof.ajs ℝ q6 q29 q30)
   have q32 := And.right (And.right (@Cash.Rules.abs_rule ℝ q6 q2))
   have q33 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q31 (And.left q32)
   let q34 := Cash.Proof.pre q4 1 Cash.Proof.eps
   have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q34) rfl
   have q36 := Cash.Proof.mulR _ _ _ _ _ _ q35 q20 (@Cash.Proof.ajs ℝ _ _ _)
   have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q28) rfl
   have q38 := Cash.Proof.mulR _ _ _ _ _ _ q37 q22 (@Cash.Proof.ajs ℝ _ q29 _)
   let q39 := Cash.Proof.pre q4 1 q15
   let q40 := Cash.Proof.leaf ⟨1, 0, 0⟩ q39
   let q41 := Cash.Proof.leaf ⟨1, 0, 0⟩ q34
   let q42 := Cash.Proof.node q40 q41
   let q43 := Cash.Proof.pre q3 1 q15
   let q44 := Cash.Proof.leaf ⟨1, 0, 0⟩ q43
   have q45 := @Cash.Proof.aj ℝ q6 q42 (Cash.Proof.node q44 q29)
   have q46 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ q3 q4 q29 _ _ (@Cash.Proof.normAtom ℝ q6 q3) (@Cash.Proof.normAtom ℝ _ q4) (@Cash.Proof.ajs ℝ _ q29 _)) (@Cash.Proof.normAdd ℝ _ _ x _ _ _ (@Cash.Proof.normOne ℝ _)
     (@Cash.Proof.normAtom ℝ q6 x) (@Cash.Proof.aj ℝ _ _ _)) (Cash.Proof.mulL _ _ _ _ _ _ q36 q38 q45)
   have q47 := @Cash.Proof.cLeaf ℝ q6 q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q48 := @Cash.Proof.cLeaf ℝ q6 q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q49 := Cash.Proof.both _ _ _ _ _ _ _ q47 q48 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q50 := @Cash.Proof.cLeaf ℝ q6 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q51 := @Cash.Proof.cLeaf ℝ q6 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q52 := Cash.Proof.both _ _ _ _ _ _ _ q50 q51 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q53 := Cash.Proof.both _ _ _ _ _ _ _ q49 q52 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q54 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (|f x|)) (Cash.Proof.normNeg _ _ _ q46 q53) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     (@Cash.Proof.aj ℝ _ _ _))
   let q56 := Cash.Proof.leaf ⟨0, 1, 0⟩ q43
   let q57 := Cash.Proof.pre |f x| 1 Cash.Proof.eps
   let q58 := Cash.Proof.leaf ⟨1, 0, 0⟩ q57
   have q59 := Cash.Proof.right0 _ _ _ _ _ q51 (@Cash.Proof.azl ℝ q6 q58)
   let q60 := Cash.Proof.node q56 q30
   have q61 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q30 q56) q59 (@Cash.Proof.aj ℝ q6 q60 q58)
   let q62 := Cash.Proof.leaf ⟨0, 1, 0⟩ q39
   let q63 := Cash.Proof.node q62 (Cash.Proof.leaf ⟨0, 1, 0⟩ q34)
   have q64 := @Cash.Proof.aj ℝ q6 q63 (Cash.Proof.node q60 q58)
   have q67 := @Cash.Proof.cLeaf ℝ q6 q57 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q68 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (|f x|)) q67
   let q69 := Cash.Proof.pre (f x) 1 Cash.Proof.eps
   let q70 := Cash.Proof.leaf ⟨0, 1, 0⟩ q57
   have q71 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q69) q70
   have q72 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (f x)) q68 q71
   have q74 := fun (q66 : |f x| = f x) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q72 q66
   have q76 := @Cash.Proof.cLeaf ℝ q6 q69 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q77 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (f x)) q76
   let q78 := Cash.Proof.leaf ⟨0, 1, 0⟩ q69
   have q79 := Cash.Proof.normSub _ _ _ _ _ q77 q68 (@Cash.Proof.aj ℝ q6 q78 q70)
   have q81 := fun (q75 : |f x| = -f x) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q79 q75
   have q82 := And.right (And.right (@Cash.Rules.abs_rule ℝ q6 (f x)))
   let q84 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q69) q70
   have q85 := And.left (And.right (@Cash.Rules.abs_rule ℝ q6 q2))
   have q86 := @Cash.Proof.cLeaf ℝ q6 q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q87 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) q86
   let q88 := Cash.Proof.leaf ⟨0, 1, 0⟩ q25
   have q89 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) q87 (@Cash.Proof.ajs ℝ q6 q29 q88)
   have q90 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q89 q85
   have q92 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (|f x - q2|)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normSub ℝ _ _ q2 _ q88 _ (@Cash.Proof.normAtom ℝ q6 (f x)) q87 (@Cash.Proof.aj ℝ _ _ q88))
     (@Cash.Proof.both ℝ _ _ q88 q78 q30 _ _ _ q76 q26 (@Cash.Proof.azl ℝ q6 Cash.Proof.z))) (@Cash.Proof.right1 ℝ _ q78 q30 _ _ _ (@Cash.Proof.ajs ℝ _ _ q30) (@Cash.Proof.aj ℝ _ q78 _))
   have q93 := And.left (And.right (@Cash.Rules.abs_rule ℝ q6 (f x - q2)))
   have q94 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q92 q93
   let q95 := Cash.Proof.node q44 q30
   let q96 := Cash.Proof.pre |f x - q2| 1 Cash.Proof.eps
   let q97 := Cash.Proof.leaf ⟨1, 0, 0⟩ q96
   have q98 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q44 q30) (@Cash.Proof.aj ℝ q6 q95 q97)
   let q99 := Cash.Proof.node q95 q97
   have q100 := Cash.Proof.right1 _ _ _ _ _ q98 (@Cash.Proof.aj ℝ q6 q78 q99)
   have q101 := @Cash.Proof.aj ℝ q6 q40 (Cash.Proof.node q78 q99)
   have q102 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q24 q94 (Cash.Proof.left1 _ _ _ _ _ q100 q101)
   have q103 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q8 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q8) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z))
     (@Cash.Proof.azr ℝ _ _)) (And.left (@Cash.Rules.abs_rule ℝ q6 q7))
   have q104 := @Cash.Proof.cLeaf ℝ q6 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q105 := Cash.Proof.preR q4 _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q9)
   have q106 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q105 rfl
   let q108 := Cash.Proof.pre q4 1 q9
   have q109 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q108) (@Eq.refl Bool true)
   have q110 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q9)
   have q111 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q110 rfl
   have q112 := Eq.trans (Cash.Rules.realDist x 0) (@Cash.Proof.normAtom ℝ q6 q8)
   have q113 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q112 q111
   have q114 := Eq.trans (Cash.Rules.realDist (f x) q2) (@Cash.Proof.normAtom ℝ q6 (|f x - q2|))
   have q115 := @Cash.Proof.cLeaf ℝ q6 q96 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q116 := Cash.Proof.leaf ⟨0, 1, 0⟩ q96
   have q117 := @Cash.Proof.normNeg ℝ _ (dist (f x) q2) q97 q116 q114 q115
   let q118 := Cash.Proof.leaf ⟨1, 0, 0⟩ q108
   have q119 := Cash.Proof.normSub _ _ _ _ _ q113 q117 (@Cash.Proof.aj ℝ q6 q118 q116)
   have q120 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q119 (LipschitzWith.dist_le_mul hf x 0)
   have q122 := @Cash.Proof.left1 ℝ _ q95 q97 q116 Cash.Proof.z q95 q115 (@Cash.Proof.azr ℝ q6 q95)
   have q123 := @Cash.Proof.left1 ℝ _ q78 q99 q116 q95 (Cash.Proof.node q78 q95) q122 (@Cash.Proof.aj ℝ q6 q78 q95)
   have q124 := @Cash.Proof.aj ℝ q6 q40 (Cash.Proof.node q78 q95)
   have q127 := @Cash.Proof.cLeaf ℝ q6 q43 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q128 := Cash.Proof.both _ _ _ _ _ _ _ q127 q26 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q129 := @Cash.Proof.left0 ℝ _ (Cash.Proof.node q56 q88) q58 q95 Cash.Proof.z q58 q128 (@Cash.Proof.azl ℝ q6 q58)
   have q130 := Cash.Proof.right1 _ _ _ _ _ q129 (@Cash.Proof.aj ℝ q6 q78 q58)
   have q131 := @Cash.Proof.cLeaf ℝ q6 q39 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q132 := @Cash.Proof.cLeaf ℝ q6 q34 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q133 := Cash.Proof.both _ _ _ _ _ _ _ q131 q132 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q134 := Cash.Proof.both _ _ _ _ _ _ _ q133 q130 (@Cash.Proof.azl ℝ q6 (Cash.Proof.node q78 q58))
   have q136 := @Cash.Proof.cLeaf ℝ q6 q57 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q137 := Cash.Proof.both _ _ _ _ _ _ _ q76 q136 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q141 := @Cash.Proof.cLeaf ℝ q6 q69 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q142 := Cash.Proof.both _ _ _ _ _ _ _ q141 q86 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q143 := Cash.Proof.both _ _ _ _ _ _ _ q76 q26 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q144 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub ℝ _ _ q2 _ q88 _ (@Cash.Proof.normAtom ℝ q6 (f x)) q87 (@Cash.Proof.aj ℝ _ _ q88)) q143
   have q145 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (|f x - q2|)) (Cash.Proof.normNeg _ _ _ q144 q142) (@Cash.Proof.right1 ℝ _ _ q88 q97 _ _ (@Cash.Proof.ajs ℝ _ q97 q88) (@Cash.Proof.aj ℝ _ _ _))
   have q146 := And.right (And.right (@Cash.Rules.abs_rule ℝ q6 (f x - q2)))
   have q147 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q145 (And.left q146)
   have q151 := @Cash.Proof.left1 ℝ _ q56 q30 q88 Cash.Proof.z q56 q86 (@Cash.Proof.azr ℝ q6 q56)
   have q152 := @Cash.Proof.both ℝ _ q60 q58 q88 q70 q56 Cash.Proof.z q56 q151 q67 (@Cash.Proof.azr ℝ q6 q56)
   have q153 := @Cash.Proof.left1 ℝ _ q62 (Cash.Proof.leaf ⟨0, 1, 0⟩ q34) q41 Cash.Proof.z q62 q132 (@Cash.Proof.azr ℝ q6 q62)
   have q154 := Cash.Proof.both _ _ _ _ _ _ _ q153 q152 (@Cash.Proof.aj ℝ q6 q62 q56)
   have q156 := Cash.Proof.both _ _ _ _ _ _ _ q47 q50 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q160 := @Cash.Proof.cLeaf ℝ q6 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q161 := @Cash.Proof.cLeaf ℝ q6 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q162 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normNeg _ _ _ q17 q160) q161
   have q163 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q8) q162 (@Cash.Proof.ajs ℝ _ _ _)
   have q164 := And.right (And.right (@Cash.Rules.abs_rule ℝ q6 q7))
   have q165 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q163 (And.left q164)
   have q166 := Cash.Proof.preR x _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q25)
   have q167 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q166 rfl
   have q168 := Cash.Proof.mulL _ _ _ _ _ _ q167 q22 (@Cash.Proof.ajs ℝ _ _ q44)
   have q169 := Cash.Proof.preR q8 _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q25)
   have q170 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q169 rfl
   have q171 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q9)
   have q172 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q171 rfl
   let q173 := Cash.Proof.pre q8 1 q25
   let q174 := Cash.Proof.leaf ⟨0, 1, 0⟩ q173
   let q175 := Cash.Proof.pre q3 1 q9
   let q176 := Cash.Proof.leaf ⟨1, 0, 0⟩ q175
   have q177 := Cash.Proof.mulL _ _ _ _ _ _ q170 q172 (@Cash.Proof.ajs ℝ q6 q174 q176)
   let q178 := Cash.Proof.pre x 1 q25
   let q179 := Cash.Proof.leaf ⟨0, 1, 0⟩ q178
   let q180 := Cash.Proof.node q176 q174
   have q181 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.node q44 q179) q180
   have q182 := Cash.Proof.hmul _ _ _ _ _ q90 q165 (Cash.Proof.mulR _ _ _ _ _ _ q168 q177 q181)
   have q183 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR ℝ q6 q175) (@Eq.refl Bool true)
   have q184 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR ℝ q6 q173) (@Eq.refl Bool true)
   let q185 := Cash.Proof.leaf ⟨1, 0, 3⟩ q175
   let q186 := Cash.Proof.leaf ⟨0, 1, 3⟩ q173
   have q187 := Cash.Proof.mulL _ _ _ _ _ _ q183 q184 (@Cash.Proof.aj ℝ q6 q185 q186)
   have q188 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR ℝ q6 q43) rfl
   have q189 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR ℝ q6 q178) rfl
   have q190 := Cash.Proof.mulL _ _ _ _ _ _ q188 q189 (@Cash.Proof.aj ℝ _ _ _)
   let q191 := Cash.Proof.node q185 q186
   let q192 := Cash.Proof.leaf ⟨0, 1, 3⟩ q178
   have q193 := @Cash.Proof.aj ℝ q6 q191 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 3⟩ q43) q192)
   have q194 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q182 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 3⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q187 q190 q193)
   have q195 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q147 q194 (@Cash.Proof.both ℝ _ _ _ q191 _ _ _ _ (@Cash.Proof.right1 ℝ _ q185 q186 _ _ _ (@Cash.Proof.ajs ℝ _ _ q186) (@Cash.Proof.aj ℝ _ q185 _))
     (@Cash.Proof.both ℝ _ q88 q97 _ q192 _ _ _ (@Cash.Proof.ajs ℝ _ q88 _) (@Cash.Proof.aj ℝ _ q97 q192) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have q198 := fun (q196 : |q7| = q7) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ q7 q8 _ q10 _ q17 (@Cash.Proof.normNeg ℝ _ q8 _ q10 (@Cash.Proof.normAtom ℝ q6 q8) q104) (@Cash.Proof.aj ℝ _ _ q10)) q196
   have q201 := fun (q199 : |q7| = -q7) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ q8 _ q10 _ (Cash.Proof.normNeg _ _ _ q17 q160) (@Cash.Proof.normNeg ℝ _ q8 _ q10 (@Cash.Proof.normAtom ℝ q6 q8) q104)
     (@Cash.Proof.aj ℝ _ _ q10)) q199
   have q206 := Cash.Proof.preR q4 _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q15)
   have q207 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q206 rfl
   have q208 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q105 rfl
   let q209 := Cash.Proof.leaf ⟨0, 1, 0⟩ q108
   have q210 := Cash.Proof.mulL _ _ _ _ _ _ q207 q208 (@Cash.Proof.ajs ℝ q6 q40 q209)
   have q211 := Cash.Proof.preR q3 _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q15)
   have q212 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q211 rfl
   have q213 := Cash.Proof.preR q3 _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q9)
   have q214 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q213 rfl
   let q215 := Cash.Proof.leaf ⟨0, 1, 0⟩ q175
   have q216 := Cash.Proof.mulL _ _ _ _ _ _ q212 q214 (@Cash.Proof.ajs ℝ q6 q44 q215)
   have q217 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q209 q40) (Cash.Proof.node q215 q44)
   have q219 := And.left (And.right (@Cash.Rules.abs_rule ℝ q6 q7))
   have q220 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q8 q7 _ _ _ (@Cash.Proof.normAtom ℝ q6 q8) (Cash.Proof.normNeg _ _ _ q17 q160) (@Cash.Proof.ajs ℝ _ _ _)) q219
   have q221 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q166 rfl
   have q222 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q21 rfl
   have q223 := Cash.Proof.mulL _ _ _ _ _ _ q221 q222 (@Cash.Proof.ajs ℝ q6 q179 q56)
   have q224 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q169 rfl
   let q225 := Cash.Proof.leaf ⟨1, 0, 0⟩ q173
   have q226 := Cash.Proof.mulL _ _ _ _ _ _ q224 q172 (@Cash.Proof.ajs ℝ q6 q225 q176)
   let q227 := Cash.Proof.node q176 q225
   have q228 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.node q56 q179) q227
   have q229 := Cash.Proof.hmul _ _ _ _ _ q33 q220 (Cash.Proof.mulR _ _ _ _ _ _ q223 q226 q228)
   have q230 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR ℝ q6 q173) rfl
   let q231 := Cash.Proof.leaf ⟨1, 0, 3⟩ q173
   have q232 := Cash.Proof.mulL _ _ _ _ _ _ q183 q230 (@Cash.Proof.aj ℝ q6 q185 q231)
   have q233 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR ℝ q6 q43) rfl
   have q234 := Cash.Proof.mulL _ _ _ _ _ _ q233 q189 (@Cash.Proof.aj ℝ _ _ q192)
   let q235 := Cash.Proof.node q185 q231
   let q236 := Cash.Proof.leaf ⟨0, 1, 3⟩ q43
   have q237 := @Cash.Proof.aj ℝ q6 q235 (Cash.Proof.node q236 q192)
   have q238 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q229 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 3⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q232 q234 q237)
   have q239 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q166 rfl
   have q240 := Cash.Proof.mulL _ _ _ _ _ _ q239 q222 (@Cash.Proof.ajs ℝ _ _ q56)
   let q241 := Cash.Proof.leaf ⟨1, 0, 0⟩ q178
   have q242 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.node q56 q241) q180
   have q243 := Cash.Proof.hmul _ _ _ _ _ q90 q220 (Cash.Proof.mulR _ _ _ _ _ _ q240 q177 q242)
   have q244 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR ℝ q6 q178) rfl
   have q245 := Cash.Proof.mulL _ _ _ _ _ _ q233 q244 (@Cash.Proof.aj ℝ _ q236 _)
   let q246 := Cash.Proof.leaf ⟨1, 0, 3⟩ q178
   have q247 := @Cash.Proof.aj ℝ q6 q191 (Cash.Proof.node q236 q246)
   have q248 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q243 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 3⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q187 q245 q247)
   have q249 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q11 q248 (@Cash.Proof.aj ℝ _ q41 _)
   have q250 := @Cash.Proof.aLeaf ℝ q6 q175 (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (⟨1, 0, 1⟩) rfl
   have q251 := @Cash.Proof.cLeaf ℝ q6 q173 (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) rfl
   let q252 := Cash.Proof.leaf ⟨1, 0, 1⟩ q175
   have q253 := Cash.Proof.both _ _ _ _ _ _ _ q250 q251 (@Cash.Proof.azr ℝ q6 q252)
   have q254 := @Cash.Proof.aLeaf ℝ q6 q43 (⟨0, 1, 3⟩) (⟨0, 1, 3⟩) (⟨0, 1, 1⟩) rfl
   have q255 := @Cash.Proof.cLeaf ℝ q6 q178 (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) rfl
   have q256 := Cash.Proof.both _ _ _ _ _ _ _ q254 q255 (@Cash.Proof.azr ℝ _ _)
   let q257 := Cash.Proof.leaf ⟨0, 1, 1⟩ q43
   have q258 := Cash.Proof.both _ _ _ _ _ _ _ q253 q256 (@Cash.Proof.aj ℝ q6 q252 q257)
   have q259 := @Cash.Proof.aj ℝ q6 q41 (Cash.Proof.node q252 q257)
   have q260 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q238 q249 (Cash.Proof.right1 _ _ _ _ _ q258 q259)
   have q261 := @Cash.Proof.left1 ℝ _ q209 q40 q41 q42 (Cash.Proof.node q209 q42) (@Cash.Proof.aj ℝ q6 q40 q41) (@Cash.Proof.aj ℝ q6 q209 q42)
   have q262 := @Cash.Proof.aLeaf ℝ q6 q175 (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q263 := @Cash.Proof.aLeaf ℝ q6 q43 (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   let q264 := Cash.Proof.leaf ⟨0, 1, 1⟩ q175
   let q265 := Cash.Proof.leaf ⟨1, 0, 1⟩ q43
   have q266 := Cash.Proof.both _ _ _ _ _ _ _ q262 q263 (@Cash.Proof.aj ℝ q6 q264 q265)
   have q267 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q209 q42) (Cash.Proof.node q264 q265)
   have q270 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q90 q194 (@Cash.Proof.right1 ℝ _ q191 _ _ _ _ (@Cash.Proof.both ℝ _ q88 q29 _ q192 _ _ _ (@Cash.Proof.ajs ℝ _ q88 _) (@Cash.Proof.aj ℝ _ q29 q192) (@Cash.Proof.aj ℝ _ _ _))
     (@Cash.Proof.aj ℝ _ q191 _))
   let q271 := Cash.Proof.leaf ⟨0, 1, 0⟩ q28
   let q272 := Cash.Proof.node q58 q116
   have q273 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q58 q116) (@Cash.Proof.aj ℝ q6 q271 q272)
   let q274 := Cash.Proof.node q271 q272
   have q275 := Cash.Proof.left1 _ _ _ _ _ q273 (@Cash.Proof.aj ℝ q6 q56 q274)
   let q276 := Cash.Proof.node q118 q63
   have q277 := @Cash.Proof.aj ℝ q6 q276 (Cash.Proof.node q56 q274)
   have q278 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q63 q118) q275 q277
   have q279 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q166 rfl
   have q280 := Cash.Proof.mulL _ _ _ _ _ _ q279 q22 (@Cash.Proof.ajs ℝ q6 q241 q44)
   have q281 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.node q44 q241) q227
   have q282 := Cash.Proof.hmul _ _ _ _ _ q33 q165 (Cash.Proof.mulR _ _ _ _ _ _ q280 q226 q281)
   have q283 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q282 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 3⟩) rfl) (@Cash.Proof.mulL ℝ _ q227 _ _ q235 _ _ q232 (@Cash.Proof.mulL ℝ _ q44 q241 _ _ q246 _ q188 q244 (@Cash.Proof.aj ℝ _ _ q246))
     (@Cash.Proof.aj ℝ _ q235 _))
   have q284 := @Cash.Proof.aLeaf ℝ q6 q43 (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 3, 3⟩) rfl
   let q285 := Cash.Proof.leaf ⟨0, 3, 3⟩ q43
   let q286 := Cash.Proof.node q274 q246
   have q287 := Cash.Proof.both _ _ _ _ _ _ _ q284 (@Cash.Proof.aj ℝ q6 q274 q246) (@Cash.Proof.aj ℝ q6 q285 q286)
   let q288 := Cash.Proof.node q285 q286
   have q289 := Cash.Proof.right1 _ _ _ _ _ q287 (@Cash.Proof.aj ℝ q6 q235 q288)
   have q290 := @Cash.Proof.aj ℝ q6 q276 (Cash.Proof.node q235 q288)
   have q292 := Cash.Proof.right1 _ _ _ _ _ q115 (@Cash.Proof.azr ℝ q6 q58)
   let q293 := Cash.Proof.node q271 q58
   have q294 := @Cash.Proof.right1 ℝ _ q271 q272 q97 q58 q293 q292 (@Cash.Proof.aj ℝ q6 q271 q58)
   have q295 := Cash.Proof.right0 _ _ _ _ _ q294 (@Cash.Proof.aj ℝ q6 q293 q246)
   let q296 := Cash.Proof.node q285 q30
   let q297 := Cash.Proof.node q293 q246
   have q298 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q30 q285) q295 (@Cash.Proof.aj ℝ q6 q296 q297)
   let q299 := Cash.Proof.node q231 q78
   have q300 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q78 q231) (@Cash.Proof.aj ℝ q6 q185 q299)
   let q301 := Cash.Proof.node q185 q299
   let q302 := Cash.Proof.node q296 q297
   have q303 := Cash.Proof.both _ _ _ _ _ _ _ q300 q298 (@Cash.Proof.aj ℝ q6 q301 q302)
   have q304 := @Cash.Proof.aj ℝ q6 q276 (Cash.Proof.node q301 q302)
   have q306 := @Cash.Proof.cLeaf ℝ q6 q108 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q307 := @Cash.Proof.both ℝ _ q209 q42 q118 q63 Cash.Proof.z Cash.Proof.z Cash.Proof.z q306 q49 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q308 := @Cash.Proof.aLeaf ℝ q6 q175 (⟨0, 1, 1⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) rfl
   let q309 := Cash.Proof.leaf ⟨0, 1, 3⟩ q175
   have q310 := Cash.Proof.right0 _ _ _ _ _ q308 (@Cash.Proof.aj ℝ q6 q309 q299)
   have q311 := @Cash.Proof.aLeaf ℝ q6 q43 (⟨1, 0, 1⟩) (⟨0, 3, 3⟩) (⟨0, 1, 3⟩) rfl
   let q312 := Cash.Proof.node q236 q30
   have q313 := @Cash.Proof.right0 ℝ _ q285 q30 q265 q236 q312 q311 (@Cash.Proof.aj ℝ q6 q236 q30)
   have q314 := Cash.Proof.right0 _ _ _ _ _ q313 (@Cash.Proof.aj ℝ q6 q312 q297)
   let q315 := Cash.Proof.node q309 q299
   let q316 := Cash.Proof.node q312 q297
   have q317 := Cash.Proof.both _ _ _ _ _ _ _ q310 q314 (@Cash.Proof.aj ℝ q6 q315 q316)
   have q318 := Cash.Proof.both _ _ _ _ _ _ _ q307 q317 (@Cash.Proof.azl ℝ q6 (Cash.Proof.node q315 q316))
   have q320 := @Cash.Proof.cLeaf ℝ q6 q175 (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) rfl
   have q321 := @Cash.Proof.cLeaf ℝ q6 q173 (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) rfl
   have q322 := @Cash.Proof.right0 ℝ _ q231 q78 q186 Cash.Proof.z q78 q321 (@Cash.Proof.azl ℝ q6 q78)
   have q323 := @Cash.Proof.both ℝ _ q185 q186 q309 q299 Cash.Proof.z q78 q78 q320 q322 (@Cash.Proof.azl ℝ q6 q78)
   have q324 := Cash.Proof.both _ _ _ _ _ _ _ q59 q255 (@Cash.Proof.azr ℝ q6 q58)
   have q325 := @Cash.Proof.cLeaf ℝ q6 q43 (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) rfl
   have q326 := Cash.Proof.both _ _ _ _ _ _ _ q325 q26 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q327 := Cash.Proof.both _ _ _ _ _ _ _ q326 q324 (@Cash.Proof.azl ℝ q6 q58)
   have q328 := Cash.Proof.both _ _ _ _ _ _ _ q323 q327 (@Cash.Proof.aj ℝ q6 q78 q58)
   have q333 := @Cash.Proof.right0 ℝ _ q58 q116 q70 Cash.Proof.z q116 q136 (@Cash.Proof.azl ℝ q6 q116)
   let q334 := Cash.Proof.node q271 q116
   have q335 := @Cash.Proof.right1 ℝ _ q271 q272 q70 q116 q334 q333 (@Cash.Proof.aj ℝ q6 q271 q116)
   have q336 := Cash.Proof.right0 _ _ _ _ _ q335 (@Cash.Proof.aj ℝ q6 q334 q246)
   let q337 := Cash.Proof.node q334 q246
   have q338 := Cash.Proof.right1 _ _ _ _ _ q336 (@Cash.Proof.aj ℝ q6 q285 q337)
   have q339 := Cash.Proof.both _ _ _ _ _ _ _ q300 q338 (@Cash.Proof.aj ℝ _ q301 _)
   have q340 := @Cash.Proof.aj ℝ q6 q276 (Cash.Proof.node q301 (Cash.Proof.node q285 q337))
   let q342 := Cash.Proof.node q236 q337
   have q343 := @Cash.Proof.right0 ℝ _ q285 q337 q265 q236 q342 q311 (@Cash.Proof.aj ℝ q6 q236 q337)
   have q344 := Cash.Proof.both _ _ _ _ _ _ _ q310 q343 (@Cash.Proof.aj ℝ q6 q315 q342)
   have q345 := Cash.Proof.both _ _ _ _ _ _ _ q307 q344 (@Cash.Proof.azl ℝ q6 (Cash.Proof.node q315 q342))
   have q347 := @Cash.Proof.right1 ℝ _ q271 q116 q97 Cash.Proof.z q271 q115 (@Cash.Proof.azr ℝ q6 q271)
   have q348 := @Cash.Proof.both ℝ _ q97 q192 q334 q246 q271 Cash.Proof.z q271 q347 q255 (@Cash.Proof.azr ℝ q6 q271)
   have q349 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨1, 0, 3⟩ q43) q88 q236 Cash.Proof.z q88 q325 (@Cash.Proof.azl ℝ q6 q88)
   have q350 := Cash.Proof.both _ _ _ _ _ _ _ q349 q348 (@Cash.Proof.aj ℝ q6 q88 q271)
   have q351 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ q185 _ q309 q299 _ _ _ q320 (@Cash.Proof.both ℝ _ q186 _ q231 q78 _ _ _ q321 q76 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) q350
     (@Cash.Proof.azl ℝ _ _)
   have q353 := Cash.Proof.both _ _ _ _ _ _ _ q86 q51 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q357 := fun (q1 : ¬|f x| ≤ (q3 + q4) * (1 + x)) => have q55 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q54 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q65 := (Cash.Proof.hadd _ _ _ _ _ q33 q55
     (Cash.Proof.right1 _ _ _ _ _ q61 q64) :); have q91 := (Cash.Proof.hadd _ _ _ _ _ q90 q55 (@Cash.Proof.right1 ℝ _ q63 _ _ _ _ (@Cash.Proof.both ℝ _ q88 q29 q56 _ _ q58 _ (@Cash.Proof.ajs ℝ _ q88 q56) q59 (@Cash.Proof.aj ℝ _ _ q58))
     (@Cash.Proof.aj ℝ _ q63 _)) :); have q158 := (fun (q5 : Cash.Proof.Holds Cash.Proof.Kind.ge q10) => have q107 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heq _ _ q103 q5 q104) q106 :); have q121 := (Cash.Proof.hadd _ _ _ _ _
     (Cash.Proof.heqMul _ _ _ q107 q109) q120 (@Cash.Proof.right0 ℝ _ q118 q116 _ _ q116 (@Cash.Proof.cLeaf ℝ _ q108 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ q116)) :);
     have q125 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q102 q121 (Cash.Proof.left1 _ _ _ _ _ q123 q124) :); have q126 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q11 q125 (@Cash.Proof.right0 ℝ _ q40 _ q41 q42 _
     (@Cash.Proof.ajs ℝ _ q41 q40) (@Cash.Proof.aj ℝ _ q42 _)) :); have q135 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q91 q126 q134 :); have q139 := (fun (q83 : Cash.Proof.Holds Cash.Proof.Kind.eq q84) =>
     have q138 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q83 q135 q137 :); (Cash.Proof.hfalse q138 :) :); have q140 := (Or.resolve_left (Or.imp q74 q81 (And.right q82)) q139 :); have q148 := (Cash.Proof.hadd _ _ _ _ _ q140 q147
     (@Cash.Proof.both ℝ _ q78 q70 _ _ _ _ _ q141 (@Cash.Proof.right1 ℝ _ q88 q97 q70 _ _ (@Cash.Proof.aj ℝ _ q70 q97) (@Cash.Proof.aj ℝ _ q88 _)) (@Cash.Proof.azl ℝ _ _)) :);
     have q149 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q148 q121 (@Cash.Proof.left1 ℝ _ q88 _ q116 q70 _ (@Cash.Proof.left1 ℝ _ q70 q97 q116 _ q70 q115 (@Cash.Proof.azr ℝ _ q70)) (@Cash.Proof.aj ℝ _ q88 q70)) :);
     have q150 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q11 q149 (@Cash.Proof.aj ℝ _ q41 _) :); have q155 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q65 q150 q154 :);
     have q157 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q24 q155 q156 :); (Cash.Proof.hfalse q157 :) :); have q291 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _
     (Cash.Proof.hadd _ _ _ _ _ q55 q120 q278) q283 (Cash.Proof.left1 _ _ _ _ _ q289 q290) :); have q305 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q94 q291 (Cash.Proof.right1 _ _ _ _ _ q303 q304) :); have q355 := (fun
     (q159 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨1, 0, 0⟩ q9)) => have q204 := (fun (q202 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q15) q10)) => Cash.Proof.hfalse
     (@Cash.Proof.hadd ℝ _ _ _ _ _ _ q202 (@Cash.Proof.hadd ℝ _ _ _ _ _ _ q18 q159 (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.both ℝ _ _ q10 _ _ _ _ _ q161 (@Cash.Proof.cLeaf ℝ _ q9 _ _ (@Eq.refl Bool true))
     (@Cash.Proof.azl ℝ q6 Cash.Proof.z))) :); have q205 := (Or.resolve_right (Or.imp q198 q201 (And.right q164)) q204 :); have q218 := (Cash.Proof.heqMul _ _ _ q205 (Cash.Proof.mulR _ _ _ _ _ _ q210 q216 q217) :);
     have q268 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q218 q260 (Cash.Proof.both _ _ _ _ _ _ _ q261 q266 q267) :); have q319 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q268 q305 q318 :);
     have q329 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q270 q319 q328 :); have q331 := (fun (q269 : Cash.Proof.Holds Cash.Proof.Kind.eq q84) =>
     have q330 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q269 q329 q137 :); (Cash.Proof.hfalse q330 :) :); have q332 := (Or.resolve_left (Or.imp q74 q81 (And.right q82)) q331 :);
     have q341 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q332 q291 (Cash.Proof.right1 _ _ _ _ _ q339 q340) :); have q346 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q268 q341 q345 :);
     have q352 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q195 q346 q351 :); have q354 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q33 q352 q353 :); (Cash.Proof.hfalse q354 :) :);
     (Or.elim (@Cash.Proof.branchWeak ℝ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) q158 q355 :)
   exact Classical.byContradiction q357)

end OAI.NumberTheory.RankCircuits.GScan
