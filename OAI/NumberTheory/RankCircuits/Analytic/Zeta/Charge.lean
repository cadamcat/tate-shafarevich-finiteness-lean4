-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Point
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Degree measures: push the theta identity to ℝ and identify the measure
of partitions of unity as Haar. This gives a theta proof of the functional equation. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Zeta

open Real MeasureTheory Point Set
open scoped ENNReal

/-- Exponential in nonnegative-integral formulas. -/
def ep (x : ℝ) := ENNReal.ofReal (exp x)

lemma ep_add (x y : ℝ) : ep (x+y) = ep x * ep y := by
  rw [ep, exp_add, ENNReal.ofReal_mul (exp_pos _).le]; rfl

lemma ep_lt_top (x : ℝ) : ep x < ⊤ := ENNReal.ofReal_lt_top

lemma ep_pos (x : ℝ) : 0 < ep x := ENNReal.ofReal_pos.mpr (exp_pos _)

lemma ep_mono : Monotone ep :=
  fun _ _ h ↦ ENNReal.ofReal_le_ofReal (exp_le_exp.mpr h)

@[fun_prop] lemma continuous_ep : Continuous ep := ENNReal.continuous_ofReal.comp continuous_exp

variable (K : Type*) [Field K] [NumberField K]

/-- Degree measure corresponding to nonzero theta terms. -/
def charge : Measure ℝ := Measure.map Point.b ((Point.vol (K := K)).withDensity W)

def haar : Measure ℝ := Measure.map Point.b ((Point.vol (K := K)).withDensity partition)

lemma charge_ac : charge K ≪ haar K := by
  have e : W (K := K) = partition * sweep W :=
    funext fun p ↦ (partition_mul p).symm
  rw [charge, e, withDensity_mul _ meas_partition (meas_sweep meas_W)]
  exact (withDensity_absolutelyContinuous ..).map meas_b

variable {f : ℝ → ℝ≥0∞}

lemma lintegral_charge (hf : Measurable f) :
    (∫⁻ t, f t ∂(charge K)) = ∫⁻ p : Point K, f (b p) * W p ∂vol := by
  rw [charge, lintegral_map hf meas_b,
    lintegral_withDensity_eq_lintegral_mul _ meas_W (hf.fun_comp meas_b)]
  simp_rw [Pi.mul_apply, mul_comm (W _)]

lemma lintegral_haar (hf : Measurable f) :
    (∫⁻ t, f t ∂(haar K)) = ∫⁻ p : Point K, f (b p) * partition p ∂vol := by
  rw [haar, lintegral_map hf meas_b,
    lintegral_withDensity_eq_lintegral_mul _ meas_partition (hf.fun_comp meas_b)]
  simp_rw [Pi.mul_apply, mul_comm (partition _)]

lemma lintegral_combined (hf : Measurable f) :
    (∫⁻ t, f t ∂(haar K + charge K)) =
      ∫⁻ p : Point K, (f (b p) * (1 + sweep W p)) * partition p ∂vol := by
  rw [lintegral_add_measure, lintegral_charge K hf, lintegral_haar K hf,
    ← lintegral_add_left ((hf.fun_comp meas_b).fun_mul meas_partition)]
  congr 1; funext p
  rw [← partition_mul p]
  ring

lemma reflect (hf : Measurable f) :
    (∫⁻ t, f t ∂(haar K + charge K)) =
      ∫⁻ t, f (-t) * ep t ∂(haar K + charge K) := by
  rw [lintegral_combined K hf, lintegral_combined K
    ((hf.fun_comp measurable_neg).fun_mul continuous_ep.measurable)]
  rw [← invariant_D ((hf.fun_comp meas_b).fun_mul
    (measurable_const.fun_add (meas_sweep meas_W)))
    (fun x p ↦ by rw [b_move, sweep_move])]
  congr 1; funext p
  rw [poisson (D p), D_D, b_D, neg_neg, ← mul_assoc (f _)]
  rfl

lemma lintegral_haar_shift (hf : Measurable f) (a : ℝ) :
    (∫⁻ t, f (a+t) ∂(haar K)) = ∫⁻ t, f t ∂(haar K) := by
  let z : Y K := fun _ ↦ a / Module.finrank ℚ K
  have he : sumArch z = a := by
    rw [sumArch_eq]
    unfold z
    rw [Finset.sum_const, Finset.card_univ, NumberField.Embeddings.card, nsmul_eq_mul]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2
     have q2 := @NumberField.to_charZero _ _ qi2
     let q3 : ℝ := Nat.cast (Module.finrank ℚ K)
     let q4 : ℝ := Nat.cast (Module.finrank ℚ K)
     let q5 := q3 * (a / q4)
     let q7 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     let q8 := Cash.Proof.pre q3 1 Cash.Proof.eps
     have q9 := @Cash.Proof.cLeaf ℝ q7 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q3) q9
     let q11 := Cash.Proof.leaf ⟨0, 1, 0⟩ q8
     have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q7) q10 (@Cash.Proof.azl ℝ q7 q11)
     have q14 := fun (q6 : q4 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q12 q6
     let q16 := q4⁻¹
     let q17 := Cash.Proof.pre q16 1 Cash.Proof.eps
     have q18 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q17)
     have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q18 (@Eq.refl Bool true)
     have q20 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q3) (@Cash.Proof.normAtom ℝ q7 q16) q19
     have q21 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre q3 1 q17) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q7) (Cash.Proof.normNeg _ _ _ q20 q21) (@Cash.Proof.aj ℝ _ _ _)
     have q24 := fun (q15 : q4 * q16 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q22 q15
     have q25 := And.right (And.right (@Cash.Rules.inv_rule ℝ q7 q4))
     have q27 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q3) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q7) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
       (@deg_cast_pos _ _ qi2)
     have q28 := @Cash.Proof.cLeaf ℝ q7 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q30 := fun (q26 : Cash.Proof.Holds Cash.Proof.Kind.eq q11) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q26 q27 q28)
     have q31 := Or.resolve_left (Or.imp q14 q24 (And.right (And.right q25))) q30
     let q32 := Cash.Proof.pre a 1 Cash.Proof.eps
     have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q32) rfl
     have q34 := @Cash.Proof.preR ℝ _ a q17 Cash.Proof.eps q17 1 (@Cash.Proof.epsR ℝ q7 q17)
     let q35 := Cash.Proof.pre a 1 q17
     have q36 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preL ℝ _ q3 q17 q32 q35 1 q34) (@Eq.refl Bool true)
     have q37 := Cash.Proof.mulL _ _ _ _ _ _ q33 q36 (@Cash.Proof.aj ℝ _ _ _)
     have q39 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q17)
     have q40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q39 rfl
     have q41 := @Cash.Proof.normMul ℝ _ a q16 (Cash.Proof.leaf ⟨1, 0, 0⟩ q32) (Cash.Proof.leaf ⟨1, 0, 0⟩ q17) (Cash.Proof.leaf ⟨1, 0, 0⟩ q35) (@Cash.Proof.normAtom ℝ q7 a) (@Cash.Proof.normAtom ℝ q7 q16) q40
     have q42 := @Cash.Proof.preL ℝ _ q3 Cash.Proof.eps q35 q35 1 (@Cash.Proof.epsL ℝ q7 q35)
     have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q42 (@Eq.refl Bool true)
     have q44 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q3) (Eq.trans (@Cash.Rules.div_rule ℝ q7 a q4) q41) q43
     let q45 := Cash.Proof.pre q3 1 q35
     have q46 := @Cash.Proof.cLeaf ℝ q7 q45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q47 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 a) (Cash.Proof.normNeg _ _ _ q44 q46) (@Cash.Proof.aj ℝ _ _ _)
     have q48 := fun (q38 : Cash.Proof.cmp Cash.Proof.Kind.gt q5 a) => Cash.Proof.certify _ _ _ _ q47 q38
     have q50 := @Cash.Proof.cLeaf ℝ q7 q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q51 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 a) q50
     have q52 := Cash.Proof.normSub _ _ _ _ _ q44 q51 (@Cash.Proof.ajs ℝ _ _ _)
     have q53 := fun (q49 : Cash.Proof.cmp Cash.Proof.Kind.gt a q5) => Cash.Proof.certify _ _ _ _ q52 q49
     have q55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q32) rfl
     have q56 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q45) (@Eq.refl Bool true)
     have q57 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q32) (Cash.Proof.leaf ⟨1, 0, 0⟩ q45)
     have q58 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q31 q37) (Cash.Proof.mulL _ _ _ _ _ _ q55 q56 q57)
     have q60 := fun (q54 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q32) (Cash.Proof.leaf ⟨0, 1, 0⟩ q45))) => have q59 := (Cash.Proof.hadd _ _ _ _ _ q54 q58 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q50
       (@Cash.Proof.cLeaf ℝ _ q45 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q59 :)
     have q63 := fun (q1 : ¬q5 = a) => have q61 := (Or.resolve_left (Or.imp q48 q53 (Cash.Proof.neCases _ _ _ q1)) q60 :); have q62 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q31 q37) q61 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q50
       (@Cash.Proof.cLeaf ℝ _ q45 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q62 :)
     exact Classical.byContradiction q63)
  rw [lintegral_haar K (hf.fun_comp (measurable_const_add _)), lintegral_haar K hf,
    ← invariant_shift z (hf.fun_comp meas_b) (fun x p ↦ by rw [b_move])]
  simp_rw [b_shift, he, add_comm a]

instance haar_invariant : (haar K).IsAddLeftInvariant :=
  ⟨fun a ↦ Measure.ext_of_lintegral _ (fun _ hf ↦
    (lintegral_map hf (measurable_const_add _)).trans (lintegral_haar_shift K hf a))⟩

/-- Exponential moment total, as a nonnegative real integral. -/
def moment (s : ℝ) := ∫⁻ t, ep (s*t) ∂(charge K)

lemma sweep_ge_one (p : Point K) (h : b p ≤ -1) :
    1 ≤ sweep W p := by
  have he : 2 ≤ ENNReal.ofReal (exp (-b p)) := by
    have : 2 ≤ exp (-b p) := by (set_option backward.isDefEq.respectTransparency false in
                                 rename_i qi1 qi2
                                 have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                 let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                 have q4 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (rexp (-b p)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (rexp (-b p))) q4
                                 have q6 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (rexp (-b p)) 1 Cash.Proof.eps))
                                 have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 2) q5 q6
                                 have q9 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q10 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (b p) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q11 := Cash.Proof.both _ _ _ _ _ _ _ q9 q10 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                 have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.normOne ℝ _)
                                   (@Cash.Proof.ajs ℝ _ _ _)) q11
                                 have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (rexp (-b p))) q12 (@Cash.Proof.ajs ℝ _ _ _)
                                 have q14 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q13 (add_one_le_exp (-b p))
                                 have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q3) q9
                                 have q16 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (b p) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (b p)) q16
                                 have q18 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (b p) 1 Cash.Proof.eps))
                                 have q19 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q15 q17 q18) h
                                 have q20 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                 have q21 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
                                 have q22 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp (-b p)) 1 Cash.Proof.eps))
                                 have q23 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q20 q16 q21) q22
                                 have q25 := fun (q1 : ¬2 ≤ rexp (-b p)) => have q8 := (@Cash.Proof.certify _ q3 Cash.Proof.Kind.gt _ _ _ q7 (Cash.Proof.negLE _ _ _ q1) :); have q24 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q8
                                   (Cash.Proof.hadd _ _ _ _ _ q14 q19 q23) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :);
                                   (Cash.Proof.hfalse q24 :)
                                 exact Classical.byContradiction q25)
    simpa using ENNReal.ofReal_le_ofReal this
  have : 1 + 1 ≤ 1 + sweep W p := by
    rw [poisson p]
    simpa [one_add_one_eq_two] using mul_le_mul' he
      (show 1 ≤ 1 + sweep W (D p) by exact le_self_add)
  exact (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp this

lemma haar_patch :
    haar K (Ioo (-2) (-1)) ≤ ep 4 * moment K 2 := by
  rw [← lintegral_indicator_one measurableSet_Ioo,
    lintegral_haar K ((show Measurable (1 : ℝ → ℝ≥0∞) from measurable_const).indicator
      measurableSet_Ioo),
    moment, lintegral_charge K (show Measurable (fun t ↦ ep (2*t)) by fun_prop),
    ← lintegral_const_mul' _ _ (ep_lt_top 4).ne]
  apply lintegral_mono
  intro p
  beta_reduce
  by_cases hp : b p ∈ Ioo (-2) (-1)
  · rw [indicator_of_mem hp, Pi.one_apply, one_mul, ← partition_mul p, ← mul_assoc, ← ep_add]
    have h : 1 ≤ ep (4 + 2*b p) := by
      simpa [ep] using ep_mono (show 0 ≤ 4 + 2*b p by (set_option backward.isDefEq.respectTransparency false in
                                                       rename_i qi1 qi2
                                                       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                                       have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                       let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                       have q5 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                       have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q4 2) q5
                                                       have q7 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       let q8 := Cash.Proof.pre (b p) 1 Cash.Proof.eps
                                                       have q9 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                       have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (b p)) (Cash.Proof.normNeg _ _ _ q6 q7) q9
                                                       have q11 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q10 (And.left hp)
                                                       have q12 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q8) rfl
                                                       have q13 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 2) (@Cash.Proof.normAtom ℝ q4 (b p)) q12
                                                       have q14 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨4, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨2, 0, 0⟩ q8)
                                                       have q15 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 4) q13 q14
                                                       have q16 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                                       have q17 := @Cash.Proof.cLeaf ℝ q4 q8 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                       have q18 := Cash.Proof.both _ _ _ _ _ _ _ q16 q17 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                       have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) (Cash.Proof.normNeg _ _ _ q15 q18) (@Cash.Proof.azl ℝ _ _)
                                                       have q21 := Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨1, 0, 1⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                       have q22 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q8) rfl
                                                       have q23 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q8)
                                                       have q25 := @Cash.Proof.cLeaf ℝ q4 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have q26 := Cash.Proof.both _ _ _ _ _ _ _ q5 q25 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                       have q28 := fun (q1 : ¬0 ≤ 4 + 2 * b p) => have q20 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q19 (Cash.Proof.negLE _ _ _ q1) :); have q24 := (Cash.Proof.hmul _ _ _ _ _ q20
                                                         (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q21 q22 q23) :); have q27 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q11 q24 q26 :); (Cash.Proof.hfalse q27 :)
                                                       exact Classical.byContradiction q28))
    trans partition p * sweep W p
    · exact le_mul_of_one_le_right' (sweep_ge_one K p hp.2.le)
    · exact le_mul_of_one_le_left' h
  · simp [hp]

def pole := (haar K (Icc 0 1)).toReal

lemma haar_eq (h : moment K 2 < ⊤) :
    haar K = ENNReal.ofReal (pole K) • volume := by
  have : IsLocallyFiniteMeasure (haar K) := by
    refine ⟨fun x ↦ ?_⟩
    let a := -1.5-x
    refine ⟨(a+·) ⁻¹' Ioo (-2) (-1),
      (isOpen_Ioo.preimage (by fun_prop : Continuous (a + ·))).mem_nhds ⟨by (set_option backward.isDefEq.respectTransparency false in
                                                                             have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                             let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                             have q4 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                             have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 2) q4
                                                                             have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                                             have q7 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q3 10)
                                                                             have q8 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                                             have q9 := Cash.Proof.mLeaf _ _ _ (⟨15, 0, 0⟩) (⟨1, 0, 9⟩) (⟨3, 0, 1⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                                             have q10 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 15) (Cash.Proof.invConst _ _ _ q7 q8) q9
                                                                             have q11 := Eq.trans (@Cash.Rules.div_rule ℝ q3 (Nat.cast 15) (10 ^ 1)) q10
                                                                             have q12 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨3, 0, 1⟩) (⟨0, 3, 1⟩) rfl
                                                                             have q13 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.decimalNeg ℝ q3 15 1) q11) q12
                                                                             have q14 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre x 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                             have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 x) q14
                                                                             have q16 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 3, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps))
                                                                             have q17 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre x 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                             have q18 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨0, 3, 1⟩ Cash.Proof.eps)
                                                                             have q19 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q13 q15 q16) (@Cash.Proof.normAtom ℝ q3 x) (Cash.Proof.left1 _ _ _ _ _ q17 q18)
                                                                             have q20 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 3, 1⟩) (⟨3, 0, 1⟩) rfl
                                                                             have q21 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨3, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                                             have q22 := Cash.Proof.normSub _ _ _ _ _ q5 (Cash.Proof.normNeg _ _ _ q19 q20) q21
                                                                             have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                                             have q25 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) q24
                                                                             have q26 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                                                             have q28 := fun (q1 : ¬-2 < a + x) => have q23 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q22 (Cash.Proof.negLT _ _ _ q1) :);
                                                                               have q27 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q23 q25 q26 :); (Cash.Proof.hfalse q27 :)
                                                                             exact Classical.byContradiction q28), by (set_option backward.isDefEq.respectTransparency false in
                                                                                                                       let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                                                                       have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                                                                                       have q4 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q2 10)
                                                                                                                       have q5 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                                                                                       have q6 := Cash.Proof.mLeaf _ _ _ (⟨15, 0, 0⟩) (⟨1, 0, 9⟩) (⟨3, 0, 1⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                                                                                       have q7 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q2 15) (Cash.Proof.invConst _ _ _ q4 q5) q6
                                                                                                                       have q8 := Eq.trans (@Cash.Rules.div_rule ℝ q2 (Nat.cast 15) (10 ^ 1)) q7
                                                                                                                       have q9 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨3, 0, 1⟩) (⟨0, 3, 1⟩) rfl
                                                                                                                       have q10 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.decimalNeg ℝ q2 15 1) q8) q9
                                                                                                                       have q11 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre x 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                                       have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 x) q11
                                                                                                                       have q13 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 3, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩
                                                                                                                         (Cash.Proof.pre x 1 Cash.Proof.eps))
                                                                                                                       have q14 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre x 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                                       have q15 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨0, 3, 1⟩ Cash.Proof.eps)
                                                                                                                       have q16 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q10 q12 q13) (@Cash.Proof.normAtom ℝ q2 x)
                                                                                                                         (Cash.Proof.left1 _ _ _ _ _ q14 q15)
                                                                                                                       have q17 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                                       have q18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q17
                                                                                                                       have q19 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                                       have q20 := @Cash.Proof.aLeaf ℝ q2 Cash.Proof.eps (⟨0, 3, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) rfl
                                                                                                                       have q21 := Cash.Proof.normSub _ _ _ _ _ q16 (Cash.Proof.normNeg _ _ _ q18 q19) q20
                                                                                                                       have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                                                                                       have q24 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 1⟩) rfl) q23
                                                                                                                       have q25 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                                                                                                       have q27 := fun (q1 : ¬a + x < -1) => have q22 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q21
                                                                                                                         (Cash.Proof.negLT _ _ _ q1) :); have q26 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q22 q24 q25 :);
                                                                                                                         (Cash.Proof.hfalse q26 :)
                                                                                                                       exact Classical.byContradiction q27)⟩, ?_⟩
    rw [measure_preimage_add]
    exact (haar_patch K).trans_lt (ENNReal.mul_lt_top (ep_lt_top _) h)
  let c : ℝ≥0∞ := (haar K).addHaarScalarFactor volume
  have e : haar K = c • volume := Measure.isAddLeftInvariant_eq_smul _ _
  rw [pole, e, Measure.smul_apply, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
    smul_eq_mul, mul_one, ENNReal.ofReal_toReal (by simp [c])]

lemma pole_pos (h : moment K 2 < ⊤) (h' : 0 < moment K 2) : 0 < pole K := by
  by_contra! hn
  have e : haar K = 0 := by rw [haar_eq K h, ENNReal.ofReal_of_nonpos hn, zero_smul]
  have : charge K = 0 := by ext s; exact charge_ac K (by rw [e]; simp)
  simp [moment, this] at h'

lemma charge_atomless (h : moment K 2 < ⊤) (x : ℝ) :
    charge K {x} = 0 := charge_ac K (by rw [haar_eq K h]; simp)

end OAI.NumberTheory.RankCircuits.Zeta
