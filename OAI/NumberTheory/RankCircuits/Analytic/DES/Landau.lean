-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import Mathlib.Analysis.Normed.Group.Tannery
public import OAI.NumberTheory.RankCircuits.Analytic.DES.Wave

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.DES

open Real NumberField Module DeskTheory Sharp Analytic Filter

open Complex (ofReal)
open scoped Topology

namespace PoleTest

variable {I : Type} {c z : I → ℂ}

def pulse (z : ℂ) (t : ℝ) := Complex.exp (-t * z)

def sample (c z : I → ℂ) (r : ℝ) (n : ℕ) (i : I) (t : ℝ) :=
  c i * pulse (z i) t * (r / z i)^n

def echo (c z : I → ℂ) (r : ℝ) (n : ℕ) (t : ℝ) :=
  ∑' i, sample c z r n i t

lemma pulse_norm (s : ℂ) (t : ℝ) : ‖pulse s t‖ = exp (-(t*s.re)) := by
  rw [pulse,Complex.norm_exp,neg_mul,Complex.neg_re,Complex.re_ofReal_mul]

lemma pulse_decay (s : ℂ) (hs : 0 < s.re) : Tendsto (pulse s) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [pulse_norm]
  exact tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hs)

lemma sample_deriv (i : I) (hz : z i ≠ 0) (r : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (sample c z r (n+1) i) (-r * sample c z r n i t) t := by
  have d := (((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_id' t)).neg.mul_const (z i)).cexp.const_mul (c i)).mul_const
      ((r / z i)^(n+1))
  convert! d using 1
  simp [sample,pulse,pow_succ]

  field_simp

structure Basis (c z : I → ℂ) (r : ℝ) : Prop where
  summable : Summable (fun i => ‖c i‖)
  pos : 0 < r
  stable : ∀ i, 0 < (z i).re
  gap : ∀ i, r ≤ ‖z i‖

namespace Basis

variable {r : ℝ} (h : Basis c z r)
include h

lemma ne (i) : z i ≠ 0 := norm_pos_iff.mp (h.pos.trans_le (h.gap i))

lemma disk (i) : ‖r / z i‖ ≤ 1 := by
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg h.pos.le,
    div_le_one (norm_pos_iff.mpr (h.ne i))]
  exact h.gap i

lemma cost (n : ℕ) {t} (ht : 0 < t) (i) :
    ‖sample c z r n i t‖ ≤ ‖c i‖ := by
  rw [sample,norm_mul,norm_mul,norm_pow,pulse_norm]
  refine (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) (h.disk i))).trans
    (mul_le_of_le_one_right (norm_nonneg _) (exp_le_one_iff.mpr (by (set_option backward.isDefEq.respectTransparency false in
                                                                     let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                     have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                     have q4 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps))
                                                                     have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 t) q3 q4
                                                                     have q6 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q5 ht
                                                                     have q7 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (z i).re 1 Cash.Proof.eps)
                                                                     have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL t _ _ _ 1 q7) rfl
                                                                     have q9 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) q3 (@Cash.Proof.azr ℝ _ _)) (stable h i)
                                                                     have q10 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre t 1 (Cash.Proof.pre (z i).re 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                     have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ t _ _ _ _ (@Cash.Proof.normAtom ℝ q2 t) (@Cash.Proof.normAtom ℝ _ _) q8) q10
                                                                     have q12 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 (Cash.Proof.pre (z i).re 1 Cash.Proof.eps)))
                                                                     have q15 := fun (q1 : ¬-(t * (z i).re) ≤ 0) => have q13 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q11 q3 q12)
                                                                       (Cash.Proof.negLE _ _ _ q1) :); have q14 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q6 q9 q8) q13 q10 :); (Cash.Proof.hfalse q14 :)
                                                                     exact Classical.byContradiction q15))))

lemma series (n : ℕ) {t} (ht : 0 < t) :
    HasSum (fun i => sample c z r n i t) (echo c z r n t) :=
  (h.summable.of_norm_bounded (h.cost n ht)).hasSum

lemma decay (n : ℕ) : Tendsto (echo c z r n) atTop (𝓝 0) := by
  have lim (i) : Tendsto (sample c z r n i) atTop (𝓝 0) := by
    unfold sample
    simpa only [mul_zero,zero_mul] using
      ((pulse_decay (z i) (h.stable i)).const_mul (c i)).mul_const ((r / z i)^n)
  rw [← show ∑' _ : I, (0:ℂ) = 0 from tsum_zero]
  exact tendsto_tsum_of_dominated_convergence h.summable lim
    ((eventually_gt_atTop 0).mono (fun _ ht => h.cost n ht))

lemma derivative (n : ℕ) {t} (ht : 0 < t) :
    HasDerivAt (echo c z r (n+1)) (-r * echo c z r n t) t := by
  rw [(h.series n ht).tsum_eq.symm, ← tsum_mul_left]
  refine hasDerivAt_tsum_of_isPreconnected
    (g := sample c z r (n+1)) (g' := fun i x => -r * sample c z r n i x)
    (h.summable.mul_left ‖-(r:ℂ)‖) isOpen_Ioi isPreconnected_Ioi
    (fun i x _ => sample_deriv i (h.ne i) r n x) ?_
    ht (h.series _ ht).summable ht
  intro i x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h.cost n hx i) (norm_nonneg _)

lemma iterate {T b M : ℝ} (hT : 0 < T) (hb : 0 < b) (α : ℂ)
    (base : ∀ t ≥ T, (α * echo c z r 0 t).re ≤ M * exp (-(t * b))) (n : ℕ) :
    ∀ t ≥ T, (α * echo c z r n t).re ≤ M * exp (-(t * b)) * (r/b)^n := by
  let f (k : ℕ) (t : ℝ) := (α * echo c z r k t).re - M * exp (-(t * b)) * (r/b)^k
  induction n with
  | zero => simpa only [pow_zero,mul_one]
  | succ n ih =>
    have der (t) (ht : t ∈ Set.Ici T) :
        HasDerivAt (f (n+1)) (-r * f n t) t := by
      have d1 := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
        ((h.derivative n (hT.trans_le ht)).const_mul α))
      have d2 := ((((hasDerivAt_id' t).mul_const b).neg).exp.const_mul M).mul_const ((r/b)^(n+1))
      convert! d1.sub d2 using 1
      rw [neg_mul (r:ℂ), mul_neg, mul_left_comm α,Complex.reCLM_apply,
        Complex.neg_re,Complex.re_ofReal_mul,pow_succ]
      dsimp [f]
      (set_option backward.isDefEq.respectTransparency false in
       let q2 := (α * echo c z r n t).re
       let q3 := rexp (-(t * b))
       let q4 := (r / b) ^ n
       let q5 := -r * (q2 - M * q3 * q4)
       let q6 := -(r * (α * echo c z r n t).re) - M * (rexp (-(t * b)) * -(1 * b)) * (q4 * (r / b))
       let q8 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
       let q9 := Cash.Proof.pre b 1 Cash.Proof.eps
       have q10 := @Cash.Proof.cLeaf ℝ q8 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 b) q10
       have q12 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)
       have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q8) q11 q12
       have q15 := fun (q7 : b = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q13 q7
       have q17 := @Cash.Proof.epsL ℝ q8 (Cash.Proof.pre b⁻¹ 1 Cash.Proof.eps)
       have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL b _ _ _ 1 q17) rfl
       have q19 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 b) (@Cash.Proof.normAtom ℝ q8 (b⁻¹)) q18
       let q20 := Cash.Proof.pre b 1 (Cash.Proof.pre b⁻¹ 1 Cash.Proof.eps)
       have q21 := @Cash.Proof.cLeaf ℝ q8 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q8) (Cash.Proof.normNeg _ _ _ q19 q21) (@Cash.Proof.aj ℝ _ _ _)
       have q24 := fun (q16 : b * b⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q22 q16
       have q25 := And.right (And.right (@Cash.Rules.inv_rule ℝ q8 b))
       have q27 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q8) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
       have q28 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9)
       have q29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 b) q27 q28
       have q30 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q29 hb
       have q31 := @Cash.Proof.cLeaf ℝ q8 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q33 := fun (q26 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q26 q30 q31)
       have q34 := Or.resolve_left (Or.imp q15 q24 (And.right (And.right q25))) q33
       have q35 := Cash.Proof.preR q4 _ _ _ 1 (@Cash.Proof.epsR ℝ q8 q20)
       have q36 := Cash.Proof.preR M _ _ _ 1 (Cash.Proof.preR q3 _ _ _ 1 q35)
       have q37 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR r _ _ _ 1 q36) rfl
       let q38 := Cash.Proof.pre M 1 (Cash.Proof.pre q3 1 (Cash.Proof.pre q4 1 Cash.Proof.eps))
       let q39 := Cash.Proof.pre r 1 q38
       have q40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q39) (@Eq.refl Bool true)
       let q41 := Cash.Proof.leaf ⟨1, 0, 0⟩ q39
       let q42 := Cash.Proof.pre r 1 (Cash.Proof.pre M 1 (Cash.Proof.pre q3 1 (Cash.Proof.pre q4 1 q20)))
       let q43 := Cash.Proof.leaf ⟨0, 1, 0⟩ q42
       have q44 := Cash.Proof.mulL _ _ _ _ _ _ q40 q37 (@Cash.Proof.ajs ℝ q8 q41 q43)
       have q45 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q42) (@Eq.refl Bool true)
       have q46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q39) (@Eq.refl Bool true)
       let q47 := Cash.Proof.leaf ⟨1, 0, 0⟩ q42
       let q48 := Cash.Proof.leaf ⟨0, 1, 0⟩ q39
       have q49 := Cash.Proof.mulL _ _ _ _ _ _ q45 q46 (@Cash.Proof.aj ℝ q8 q47 q48)
       have q50 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q34 q44) q49
       let q52 := Cash.Proof.pre q2 1 Cash.Proof.eps
       have q53 := Cash.Proof.preL r _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q52)
       have q54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q53 (@Eq.refl Bool true)
       have q55 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 r) (@Cash.Proof.normAtom ℝ q8 q2) q54
       let q56 := Cash.Proof.pre r 1 q52
       have q57 := @Cash.Proof.cLeaf ℝ q8 q56 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q58 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q9) rfl
       have q59 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q8) (@Cash.Proof.normAtom ℝ q8 b) q58
       have q60 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q9)
       have q61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q60 rfl
       have q62 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q3) (Cash.Proof.normNeg _ _ _ q59 q10) q61
       have q63 := Cash.Proof.preL M _ _ _ 1 (@Cash.Proof.epsL ℝ q8 (Cash.Proof.pre q3 1 q9))
       have q64 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q63 (@Eq.refl Bool true)
       have q65 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 M) q62 q64
       have q66 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL r _ _ _ 1 q17) rfl
       have q67 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 r) (@Cash.Proof.normAtom ℝ q8 (b⁻¹)) q66
       have q68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preR ℝ _ r _ _ _ 1 (@Cash.Proof.preL ℝ _ q4 _ _ _ 1 q17)) rfl
       have q69 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q4) (Eq.trans (@Cash.Rules.div_rule ℝ q8 r b) q67) q68
       have q70 := Cash.Proof.preR r _ _ _ 1 (@Cash.Proof.preL ℝ _ M _ _ _ 1 (@Cash.Proof.preL ℝ _ q3 q9 _ _ 1 (@Cash.Proof.preR ℝ _ q4 q9 _ q20 1 (Cash.Proof.preL b _ _ _ 1 q17))))
       have q71 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q70 rfl
       have q72 := @Cash.Proof.cLeaf ℝ q8 q42 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q73 := @Cash.Proof.normNeg ℝ _ (M * (rexp (-(t * b)) * -(1 * b)) * (q4 * (r / b))) q43 q47 (Cash.Proof.normMul _ _ _ _ _ q65 q69 q71) q72
       have q74 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q55 q57) q73 (@Cash.Proof.ajs ℝ _ _ q47)
       have q75 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre r 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q76 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 r) q75
       have q77 := @Cash.Proof.epsL ℝ q8 (Cash.Proof.pre q3 1 Cash.Proof.eps)
       have q78 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL M _ _ _ 1 q77) rfl
       have q79 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 M) (@Cash.Proof.normAtom ℝ q8 q3) q78
       have q80 := @Cash.Proof.epsL ℝ q8 (Cash.Proof.pre q4 1 Cash.Proof.eps)
       have q81 := Cash.Proof.preL M _ _ _ 1 (Cash.Proof.preL q3 _ _ _ 1 q80)
       have q82 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q81 (@Eq.refl Bool true)
       have q83 := Cash.Proof.normMul _ _ _ _ _ q79 (@Cash.Proof.normAtom ℝ q8 q4) q82
       have q84 := @Cash.Proof.cLeaf ℝ q8 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q85 := @Cash.Proof.normNeg ℝ _ (M * q3 * q4) (Cash.Proof.leaf ⟨1, 0, 0⟩ q38) (Cash.Proof.leaf ⟨0, 1, 0⟩ q38) q83 q84
       have q86 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q2) q85 (@Cash.Proof.ajs ℝ _ _ _)
       have q87 := @Cash.Proof.preL ℝ _ r Cash.Proof.eps q38 q38 1 (@Cash.Proof.epsL ℝ q8 q38)
       have q88 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q87 (@Eq.refl Bool true)
       have q89 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q53 rfl
       have q90 := @Cash.Proof.aj ℝ q8 q41 (Cash.Proof.leaf ⟨0, 1, 0⟩ q56)
       have q91 := Cash.Proof.normMul _ _ _ _ _ q76 q86 (Cash.Proof.mulR _ _ _ _ _ _ q88 q89 q90)
       have q92 := @Cash.Proof.cLeaf ℝ q8 q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q93 := @Cash.Proof.cLeaf ℝ q8 q56 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q94 := @Cash.Proof.both ℝ _ q41 (Cash.Proof.leaf ⟨0, 1, 0⟩ q56) q48 (Cash.Proof.leaf ⟨1, 0, 0⟩ q56) Cash.Proof.z Cash.Proof.z Cash.Proof.z q92 q93 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
       have q95 := Cash.Proof.normSub _ _ _ _ _ q74 (Cash.Proof.normNeg _ _ _ q91 q94) (@Cash.Proof.left1 ℝ _ q47 _ _ q48 _ (@Cash.Proof.right1 ℝ _ q48 _ _ _ q48 q93 (@Cash.Proof.azr ℝ _ q48)) (@Cash.Proof.aj ℝ q8 q47 q48))
       have q96 := fun (q51 : Cash.Proof.cmp Cash.Proof.Kind.gt q5 q6) => Cash.Proof.certify _ _ _ _ q95 q51
       have q98 := @Cash.Proof.cLeaf ℝ q8 q42 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q99 := @Cash.Proof.both ℝ _ q47 (Cash.Proof.leaf ⟨0, 1, 0⟩ q56) q43 (Cash.Proof.leaf ⟨1, 0, 0⟩ q56) Cash.Proof.z Cash.Proof.z Cash.Proof.z q98 q93 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
       have q100 := @Cash.Proof.left1 ℝ _ q41 (Cash.Proof.leaf ⟨0, 1, 0⟩ q56) (Cash.Proof.leaf ⟨1, 0, 0⟩ q56) Cash.Proof.z q41 q93 (@Cash.Proof.azr ℝ q8 q41)
       have q101 := Cash.Proof.right1 _ _ _ _ _ q100 (@Cash.Proof.aj ℝ q8 q43 q41)
       have q102 := Cash.Proof.normSub _ _ _ _ _ q91 (Cash.Proof.normNeg _ _ _ q74 q99) q101
       have q103 := fun (q97 : Cash.Proof.cmp Cash.Proof.Kind.gt q6 q5) => Cash.Proof.certify _ _ _ _ q102 q97
       have q105 := @Cash.Proof.cLeaf ℝ q8 q39 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q106 := @Cash.Proof.both ℝ _ q47 q48 q43 q41 Cash.Proof.z Cash.Proof.z Cash.Proof.z q98 q105 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
       have q107 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q42) rfl
       have q108 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q39) rfl
       have q109 := @Cash.Proof.mulL ℝ _ q47 q48 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q43 q41 (Cash.Proof.node q43 q41) q107 q108 (@Cash.Proof.aj ℝ q8 q43 q41)
       have q111 := fun (q104 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q47 q48)) => have q110 := (Cash.Proof.hadd _ _ _ _ _ q104 (Cash.Proof.heqMul _ _ _ q50 q109) q106 :); (Cash.Proof.hfalse q110 :)
       have q114 := fun (q1 : ¬q5 = q6) => have q112 := (Or.resolve_left (Or.imp q96 q103 (Cash.Proof.neCases _ _ _ q1)) q111 :); (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q50 q112 q106) :)
       exact Classical.byContradiction q114)

    have diff : DifferentiableOn ℝ (f (n+1)) (Set.Ici T) :=
      fun t ht => (der t ht).differentiableAt.differentiableWithinAt
    have mono : MonotoneOn (f (n+1)) (Set.Ici T) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici T) diff.continuousOn (diff.mono interior_subset)
      intro x hx
      have hx' := interior_subset hx
      rw [(der x hx').deriv]
      (set_option backward.isDefEq.respectTransparency false in
       let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
       have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
       have q4 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre r 1 Cash.Proof.eps))
       have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 r) q3 q4
       have q6 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q5 (pos h)
       let q7 := rexp (-(x * b))
       have q8 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre q7 1 Cash.Proof.eps)
       have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL M _ _ _ 1 q8) rfl
       have q10 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 M) (@Cash.Proof.normAtom ℝ q2 q7) q9
       let q11 := (r / b) ^ n
       have q12 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre q11 1 Cash.Proof.eps)
       have q13 := Cash.Proof.preL M _ _ _ 1 (Cash.Proof.preL q7 _ _ _ 1 q12)
       have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q13 (@Eq.refl Bool true)
       have q15 := Cash.Proof.normMul _ _ _ _ _ q10 (@Cash.Proof.normAtom ℝ q2 q11) q14
       have q16 := @Cash.Proof.normAtom ℝ q2 ((α * echo c z r n x).re)
       let q17 := Cash.Proof.pre (α * echo c z r n x).re 1 Cash.Proof.eps
       have q18 := @Cash.Proof.cLeaf ℝ q2 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q19 := Cash.Proof.pre M 1 (Cash.Proof.pre q7 1 (Cash.Proof.pre q11 1 Cash.Proof.eps))
       let q20 := Cash.Proof.leaf ⟨1, 0, 0⟩ q19
       have q21 := @Cash.Proof.aj ℝ q2 q20 (Cash.Proof.leaf ⟨0, 1, 0⟩ q17)
       have q22 := Cash.Proof.normSub _ _ _ _ _ q15 (Cash.Proof.normNeg _ _ _ q16 q18) q21
       have q23 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q22 (ih _ hx')
       have q24 := @Cash.Proof.preL ℝ _ r Cash.Proof.eps q19 q19 1 (@Cash.Proof.epsL ℝ q2 q19)
       have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q24 (@Eq.refl Bool true)
       have q26 := @Cash.Proof.preL ℝ _ r Cash.Proof.eps q17 q17 1 (@Cash.Proof.epsL ℝ q2 q17)
       have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q26 (@Eq.refl Bool true)
       let q28 := Cash.Proof.pre r 1 q19
       let q29 := Cash.Proof.leaf ⟨1, 0, 0⟩ q28
       let q30 := Cash.Proof.pre r 1 q17
       let q31 := Cash.Proof.leaf ⟨0, 1, 0⟩ q30
       have q32 := Cash.Proof.mulR _ _ _ _ _ _ q25 q27 (@Cash.Proof.aj ℝ q2 q29 q31)
       have q33 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre r 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q34 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 r) q33
       have q35 := @Cash.Proof.cLeaf ℝ q2 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q36 := Cash.Proof.leaf ⟨0, 1, 0⟩ q19
       have q37 := @Cash.Proof.normNeg ℝ _ (M * q7 * q11) q20 q36 q15 q35
       let q38 := Cash.Proof.leaf ⟨1, 0, 0⟩ q17
       have q39 := Cash.Proof.normSub _ _ _ _ _ q16 q37 (@Cash.Proof.ajs ℝ q2 q38 q36)
       have q40 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q24 rfl
       have q41 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q26 rfl
       have q42 := @Cash.Proof.mulR ℝ _ q36 q38 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre r 1 Cash.Proof.eps)) q29 q31 (Cash.Proof.node q29 q31) q40 q41 (@Cash.Proof.aj ℝ q2 q29 q31)
       have q43 := @Cash.Proof.cLeaf ℝ q2 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q44 := @Cash.Proof.cLeaf ℝ q2 q30 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q45 := @Cash.Proof.both ℝ _ q29 q31 (Cash.Proof.leaf ⟨0, 1, 0⟩ q28) (Cash.Proof.leaf ⟨1, 0, 0⟩ q30) Cash.Proof.z Cash.Proof.z Cash.Proof.z q43 q44 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
       have q46 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normMul _ _ _ _ _ q34 q39 q42) q45
       have q47 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q46 (@Cash.Proof.azl ℝ _ _)
       have q50 := fun (q1 : ¬0 ≤ -r * f n x) => have q48 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q47 (Cash.Proof.negLE _ _ _ q1) :); have q49 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _
         (Cash.Proof.hmul _ _ _ _ _ q6 q23 q32) q48 q45 :); (Cash.Proof.hfalse q49 :)
       exact Classical.byContradiction q50)
    have lim : Tendsto (f (n+1)) atTop (𝓝 0) := by
      unfold f
      have e := (tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.atTop_mul_const hb)).const_mul M
      simpa [Function.comp_def] using ((Complex.continuous_re.tendsto _).comp
        ((h.decay (n+1)).const_mul α)).sub (e.mul_const ((r/b)^(n+1)))
    intro t ht
    apply sub_nonpos.mp
    exact ge_of_tendsto lim ((eventually_ge_atTop t).mono (fun x tx => mono ht (ht.trans tx) tx))

end Basis

open scoped BigOperators

lemma cesaro_zero {F : Type} [RCLike F] {s : F} (hs : ‖s‖ ≤ 1) (ne : s ≠ 1) :
    Tendsto (fun k => 𝔼 n ∈ Finset.range k, s^n) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) ?_
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop (a := 2 / ‖s-1‖))
  intro k
  rw [Finset.expect_eq_sum_div_card,Finset.card_range,geom_sum_eq ne,
    norm_div,norm_div,RCLike.norm_natCast]
  gcongr
  apply (norm_sub_le ..).trans
  rw [norm_pow,norm_one]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q3 := @IsOrderedRing.toPosMulMono _ _ _ instIsOrderedRing
   have q4 := @norm_nonneg F SeminormedAddCommGroup.toSeminormedAddGroup s
   let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q6 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (‖s‖ ^ k) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (‖s‖ ^ k)) q6
   have q8 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (‖s‖ ^ k) 1 Cash.Proof.eps))
   have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) q7 q8
   have q10 := @Cash.Proof.certify _ q5 Cash.Proof.Kind.ge _ _ _ q9 (@pow_le_one₀ _ _ _ _ q3 k q4 hs)
   have q11 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q5 2) q11
   have q13 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (‖s‖ ^ k)) (@Cash.Proof.normOne ℝ q5) (@Cash.Proof.ajs ℝ _ _ _)
   have q14 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
   have q15 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (‖s‖ ^ k) 1 Cash.Proof.eps))
   have q16 := Cash.Proof.normSub _ _ _ _ _ q13 q12 (Cash.Proof.left0 _ _ _ _ _ q14 q15)
   have q19 := fun (q1 : ¬‖s‖ ^ k + 1 ≤ 2) => have q17 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q16 (Cash.Proof.negLE _ _ _ q1) :); have q18 := (Cash.Proof.hadd _ _ _ _ _ q10 q17 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
     (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q18 :)
   exact Classical.byContradiction q19)

open Classical in
lemma cesaro {s : ℂ} (hs : ‖s‖ ≤ 1) :
    Tendsto (fun k => 𝔼 n ∈ Finset.range k, s^n) atTop (𝓝 (if s = 1 then 1 else 0)) := by
  split
  · subst s
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    simp [Finset.expect_eq_sum_div_card,hk.ne']
  · exact cesaro_zero hs ‹_›

lemma norm_mean_le {s : Finset I} {f : I → ℂ} {b : ℝ} (ne : s.Nonempty)
    (h : ∀ i ∈ s, ‖f i‖ ≤ b) : ‖𝔼 i ∈ s, f i‖ ≤ b := by
  rw [Finset.expect_eq_sum_div_card,norm_div,Complex.norm_natCast,
    div_le_iff₀ (by exact_mod_cast Finset.card_pos.mpr ne), mul_comm,← nsmul_eq_mul]
  exact (norm_sum_le ..).trans (Finset.sum_le_card_nsmul _ _ _ h)

open Classical in
def extracted (c z : I → ℂ) (t : ℝ) (s : ℂ) :=
  ∑' i, if z i = s then c i * pulse (z i) t else 0

variable {r : ℝ}

lemma Basis.extract (h : Basis c z r) {q : ℂ} (hq : ‖q‖ = 1) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun k => 𝔼 n ∈ Finset.range k, q^n * echo c z r n t)
      atTop (𝓝 (extracted c z t (q*r))) := by
  classical
  let twist (k : ℕ) (i : I) := 𝔼 n ∈ Finset.range k, q^n * sample c z r n i t
  have sum (k) : HasSum (twist k) (𝔼 n ∈ Finset.range k, q^n * echo c z r n t) := by
    unfold twist
    simp_rw [Finset.expect_eq_sum_div_card]
    exact (hasSum_sum (fun n _ => (h.series n ht).mul_left (q^n))).div_const _

  refine Tendsto.congr (fun k => (sum k).tsum_eq) ?_
  apply tendsto_tsum_of_dominated_convergence h.summable
  · intro i
    have hs : ‖q * (r / z i)‖ ≤ 1 := by rw [norm_mul,hq,one_mul]; exact h.disk i
    have l := (cesaro hs).const_mul (c i * pulse (z i) t)
    have iff : q * (r / z i) = 1 ↔ z i = q*r := by
      rw [← mul_div_assoc,div_eq_one_iff_eq (h.ne i), eq_comm]
    simp only [iff, mul_ite, mul_one,mul_zero] at l
    apply l.congr
    intro k
    rw [Finset.mul_expect]
    refine Finset.expect_congr rfl (fun n _ => ?_)
    rw [mul_pow,sample,mul_left_comm]
  · filter_upwards [eventually_gt_atTop 0] with k hk i
    refine norm_mean_le ⟨0,Finset.mem_range.mpr hk⟩ fun n _ => ?_
    rw [norm_mul,norm_pow,hq,one_pow,one_mul]
    exact h.cost n ht i

lemma Basis.law (h : Basis c z r) {T b M σ : ℝ} (hT : 0 < T) (hb : r < b)
    (base : ∀ t ≥ T, ‖echo c z r 0 t‖ ≤ σ * (echo c z r 0 t).re + M * exp (-(t*b)))
    {q v : ℂ} (hq : ‖q‖ = 1) (hv : ‖v‖ = 1) :
    (v * extracted c z T (q*r)).re ≤ σ * (extracted c z T r).re := by
  have tw := (Complex.continuous_re.tendsto _).comp ((h.extract hq hT).const_mul v)
  have ord := ((Complex.continuous_re.tendsto _).comp (h.extract (q := 1) (norm_one) hT)).const_mul σ
  simp only [Function.comp_def,one_pow,one_mul] at tw ord
  have hp := h.pos.trans hb
  have slack := (cesaro_zero (s := r/b) (by (set_option backward.isDefEq.respectTransparency false in
                                             let qq2 := r / b
                                             let qq3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                             have qq4 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre r 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have qq5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq3 r) qq4
                                             let qq6 := Cash.Proof.pre b 1 Cash.Proof.eps
                                             have qq7 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq6) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre r 1 Cash.Proof.eps))
                                             have qq8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 b) qq5 qq7
                                             have qq9 := @Cash.Proof.certify _ qq3 Cash.Proof.Kind.gt _ _ _ qq8 hb
                                             have qq11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq3) (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                             let qq12 := Cash.Proof.pre b⁻¹ 1 Cash.Proof.eps
                                             have qq13 := @Cash.Proof.azr ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq12)
                                             have qq14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 (b⁻¹)) qq11 qq13
                                             have qq16 := fun (qq10 : 0 < b⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq14 qq10
                                             have qq18 := @Cash.Proof.cLeaf ℝ qq3 qq6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have qq19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq3 b) qq18
                                             let qq20 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq6
                                             have qq21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq3) qq19 (@Cash.Proof.azl ℝ qq3 qq20)
                                             have qq23 := fun (qq17 : b ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq21 qq17
                                             have qq24 := And.right (And.right (@Cash.Rules.inv_rule ℝ qq3 b))
                                             have qq26 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq3) (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                             have qq27 := @Cash.Proof.azr ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq6)
                                             have qq28 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 b) qq26 qq27
                                             have qq29 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq28 hp
                                             have qq30 := @Cash.Proof.cLeaf ℝ qq3 qq6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                             have qq32 := fun (qq25 : Cash.Proof.Holds Cash.Proof.Kind.ge qq20) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ qq25 qq29 qq30)
                                             have qq33 := Or.resolve_right (Or.imp qq16 qq23 (And.left qq24)) qq32
                                             have qq34 := Cash.Proof.preL b _ _ _ 1 (@Cash.Proof.epsL ℝ qq3 qq12)
                                             have qq35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq34 rfl
                                             have qq36 := Cash.Proof.preL r _ _ _ 1 (@Cash.Proof.epsL ℝ qq3 qq12)
                                             have qq37 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq36 rfl
                                             have qq38 := Cash.Proof.mulL _ _ _ _ _ _ qq35 qq37 (@Cash.Proof.ajs ℝ _ _ _)
                                             have qq40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq36 rfl
                                             have qq41 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 r) (@Cash.Proof.normAtom ℝ qq3 (b⁻¹)) qq40
                                             have qq42 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre |qq2| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have qq43 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq3 (|qq2|)) qq42
                                             let qq44 := Cash.Proof.pre r 1 qq12
                                             let qq45 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |qq2| 1 Cash.Proof.eps)
                                             have qq46 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq44) qq45
                                             have qq47 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ qq3 r b) qq41) qq43 qq46
                                             have qq49 := fun (qq39 : |qq2| = qq2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq47 qq39
                                             have qq51 := @Cash.Proof.cLeaf ℝ qq3 qq44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have qq52 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ qq3 r b) qq41) qq51
                                             let qq53 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq44
                                             have qq54 := Cash.Proof.normSub _ _ _ _ _ qq52 qq43 (@Cash.Proof.aj ℝ qq3 qq53 qq45)
                                             have qq56 := fun (qq50 : |qq2| = -qq2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq54 qq50
                                             have qq57 := And.right (And.right (@Cash.Rules.abs_rule ℝ qq3 qq2))
                                             have qq59 := @Cash.Proof.azr ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre r 1 Cash.Proof.eps))
                                             have qq60 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 r) qq26 qq59
                                             have qq61 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq60 (pos h)
                                             have qq62 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have qq63 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ qq3) qq62
                                             have qq64 := Cash.Proof.normSub _ _ _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.realNorm qq2) (@Cash.Proof.normAtom ℝ qq3 (|qq2|))) qq63 (@Cash.Proof.ajs ℝ _ _ _)
                                             have qq73 := fun (qq71 : b = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq21 qq71
                                             have qq75 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre b 1 qq12) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have qq76 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ b _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 b) (@Cash.Proof.normAtom ℝ qq3 (b⁻¹)) qq35) qq75
                                             have qq77 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b 1 qq12))
                                             have qq78 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ qq3) qq76 qq77
                                             have qq80 := fun (qq74 : b * b⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq78 qq74
                                             have qq83 := fun (qq81 : Cash.Proof.Holds Cash.Proof.Kind.eq qq20) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ qq81 qq29 qq30)
                                             have qq84 := Or.resolve_left (Or.imp qq73 qq80 (And.right (And.right qq24))) qq83
                                             have qq88 := fun (qq1 : ¬‖qq2‖ ≤ 1) => have qq65 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq64 (Cash.Proof.negLE _ _ _ qq1) :); have qq66 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _
                                               (Cash.Proof.hmul _ _ _ _ _ qq61 qq33 qq40) qq65 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) :); have qq67 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _
                                               (@Cash.Proof.hpos ℝ qq3 (⟨1, 0, 0⟩) rfl) qq66 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ qq62 (@Cash.Proof.azl ℝ _ _)) :); have qq69 := (fun (qq58 : Cash.Proof.Holds Cash.Proof.Kind.eq
                                               (Cash.Proof.node qq53 qq45)) => have qq68 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq58 qq67 (@Cash.Proof.both ℝ _ qq53 qq45 _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ qq44 _ _ rfl)
                                               (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)) :); (Cash.Proof.hfalse qq68 :) :); have qq70 := (Or.resolve_right (Or.imp qq49 qq56 (And.right qq57)) qq69 :);
                                               have qq85 := (Cash.Proof.hadd _ _ _ _ _ qq65 qq84 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.azl ℝ _ _)) :);
                                               have qq86 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq70 qq85 (@Cash.Proof.left1 ℝ _ _ qq45 _ _ _ (@Cash.Proof.right0 ℝ _ _ _ qq45 _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                               (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have qq87 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq9 qq33 qq38) qq86
                                               (@Cash.Proof.both ℝ _ qq53 _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ qq44 _ _ rfl) qq75 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)) :); (Cash.Proof.hfalse qq87 :)
                                             exact Classical.byContradiction qq88)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                         let qq2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                                         have qq3 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre r 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                         have qq4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq2 r) qq3
                                                                                         let qq5 := Cash.Proof.pre b 1 Cash.Proof.eps
                                                                                         have qq6 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq5) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre r 1 Cash.Proof.eps))
                                                                                         have qq7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 b) qq4 qq6
                                                                                         have qq8 := @Cash.Proof.certify _ qq2 Cash.Proof.Kind.gt _ _ _ qq7 hb
                                                                                         have qq10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq2) (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
                                                                                         let qq11 := Cash.Proof.pre b⁻¹ 1 Cash.Proof.eps
                                                                                         have qq12 := @Cash.Proof.azr ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq11)
                                                                                         have qq13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 (b⁻¹)) qq10 qq12
                                                                                         have qq15 := fun (qq9 : 0 < b⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq13 qq9
                                                                                         have qq17 := @Cash.Proof.cLeaf ℝ qq2 qq5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                         have qq18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq2 b) qq17
                                                                                         let qq19 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq5
                                                                                         have qq20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq2) qq18 (@Cash.Proof.azl ℝ qq2 qq19)
                                                                                         have qq22 := fun (qq16 : b ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq20 qq16
                                                                                         have qq23 := And.right (And.right (@Cash.Rules.inv_rule ℝ qq2 b))
                                                                                         have qq25 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq2) (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
                                                                                         have qq26 := @Cash.Proof.azr ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq5)
                                                                                         have qq27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 b) qq25 qq26
                                                                                         have qq28 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq27 hp
                                                                                         have qq29 := @Cash.Proof.cLeaf ℝ qq2 qq5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                         have qq31 := fun (qq24 : Cash.Proof.Holds Cash.Proof.Kind.ge qq19) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ qq24 qq28 qq29)
                                                                                         have qq32 := Or.resolve_right (Or.imp qq15 qq22 (And.left qq23)) qq31
                                                                                         have qq33 := Cash.Proof.preL b _ _ _ 1 (@Cash.Proof.epsL ℝ qq2 qq11)
                                                                                         have qq34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq33 rfl
                                                                                         have qq35 := Cash.Proof.preL r _ _ _ 1 (@Cash.Proof.epsL ℝ qq2 qq11)
                                                                                         have qq36 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq35 rfl
                                                                                         have qq37 := Cash.Proof.mulL _ _ _ _ _ _ qq34 qq36 (@Cash.Proof.aj ℝ _ _ _)
                                                                                         have qq40 := fun (qq38 : b = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq20 qq38
                                                                                         have qq42 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre b 1 qq11) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                         have qq43 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ b _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 b) (@Cash.Proof.normAtom ℝ qq2 (b⁻¹)) qq34) qq42
                                                                                         have qq44 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b 1 qq11))
                                                                                         have qq45 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ qq2) qq43 qq44
                                                                                         have qq47 := fun (qq41 : b * b⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq45 qq41
                                                                                         have qq50 := fun (qq48 : Cash.Proof.Holds Cash.Proof.Kind.eq qq19) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ qq48 qq28 qq29)
                                                                                         have qq51 := Or.resolve_left (Or.imp qq40 qq47 (And.right (And.right qq23))) qq50
                                                                                         have qq52 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre r 1 qq11) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                         have qq53 := Cash.Proof.normNeg _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.div_rule ℝ _ r b) (@Cash.Proof.normMul ℝ _ r _ _ _ _
                                                                                           (@Cash.Proof.normAtom ℝ qq2 r) (@Cash.Proof.normAtom ℝ qq2 (b⁻¹)) (@Cash.Proof.mLeaf ℝ _ _ qq11 _ _ _ _ qq35 rfl))) qq52
                                                                                         have qq54 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ qq2) qq53 (@Cash.Proof.aj ℝ _ _ _)
                                                                                         have qq56 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ qq2 Cash.Proof.eps) rfl
                                                                                         have qq57 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq2 (Cash.Proof.pre r 1 qq11)) rfl
                                                                                         have qq58 := Cash.Proof.mulL _ _ _ _ _ _ qq56 qq57 (@Cash.Proof.aj ℝ _ _ _)
                                                                                         have qq61 := fun (qq1 : ¬r / b ≠ 1) => have qq55 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq54 (Classical.byContradiction qq1) :);
                                                                                           have qq59 := (Cash.Proof.hadd _ _ _ _ _ qq51 (Cash.Proof.heqMul _ _ _ qq55 qq58) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _
                                                                                           (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
                                                                                           have qq60 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq8 qq32 qq37) qq59
                                                                                           (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ qq42 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)) :); (Cash.Proof.hfalse qq60 :)
                                                                                         exact Classical.byContradiction qq61))).const_mul (M * exp (-(T*b)))
  have limit := ord.add slack
  rw [mul_zero,add_zero] at limit
  apply le_of_tendsto_of_tendsto' tw limit
  intro k
  rw [Finset.mul_expect, Complex.re_expect, Complex.re_expect,
    Finset.mul_expect, Finset.mul_expect, ← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro n _

  rw [← sub_le_iff_le_add', ← Complex.re_ofReal_mul, ← Complex.sub_re,
    ← mul_assoc, ← sub_mul]
  refine h.iterate hT hp _ ?_ n T le_rfl
  intro t ht
  rw [sub_mul,Complex.sub_re, Complex.re_ofReal_mul,sub_le_iff_le_add']
  apply (Complex.re_le_norm _).trans
  rw [norm_mul,norm_mul,norm_pow,hv,hq,one_pow,one_mul,one_mul]
  exact base t ht

lemma extracted_ne (t : ℝ) (i : I) (hc : c i ≠ 0)
    (fin : Set.Finite {j | z j = z i}) (eq : ∀ j, z j = z i → c j = c i) :
    extracted c z t (z i) ≠ 0 := by
  classical
  rw [extracted, tsum_eq_sum (s := fin.toFinset)]
  · rw [Finset.sum_congr rfl (g := fun _ => c i * pulse (z i) t) (by
      intro j hj
      have e : z j = z i := fin.mem_toFinset.mp hj
      rw [if_pos e, eq j e, e]), Finset.sum_const, nsmul_eq_mul]
    exact mul_ne_zero (by exact_mod_cast (Finset.card_pos.mpr
      ⟨i,fin.mem_toFinset.mpr rfl⟩).ne') (mul_ne_zero hc (Complex.exp_ne_zero _))
  · intro j hj
    exact if_neg (fun e => hj (fin.mem_toFinset.mpr e))

/-- Contradiction at a nearest pole. -/
lemma Basis.impossible (h : Basis c z r) {T b M σ : ℝ} (hT : 0 < T) (hb : r < b)
    (base : ∀ t ≥ T, ‖echo c z r 0 t‖ ≤ σ * (echo c z r 0 t).re + M * exp (-(t*b)))
    (absent : σ = 0 ∨ ∀ i, z i ≠ r)
    {i : I} (nearest : ‖z i‖ = r) (hc : c i ≠ 0)
    (fin : Set.Finite {j | z j = z i}) (eq : ∀ j, z j = z i → c j = c i) :
    False := by
  have zero : σ * (extracted c z T r).re = 0 := by
    rcases absent with hz|no
    · rw [hz, zero_mul]
    · simp [extracted,no]
  have ne := extracted_ne T i hc fin eq
  let a := extracted c z T (z i)
  have pos : 0 < ‖a‖ := norm_pos_iff.mpr ne
  have q : ‖z i / r‖ = 1 := by
    rw [norm_div,nearest,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h.pos,div_self h.pos.ne']
  have v : ‖‖a‖ / a‖ = 1 := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos,div_self pos.ne']
  have l := h.law hT hb base q v
  rw [zero,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr h.pos.ne'),
    div_mul_cancel₀ _ ne,Complex.ofReal_re] at l
  exact pos.not_ge l

end PoleTest

end OAI.NumberTheory.RankCircuits.DES
