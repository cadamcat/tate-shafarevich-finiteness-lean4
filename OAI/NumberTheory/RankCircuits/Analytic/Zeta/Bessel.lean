-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import OAI.NumberTheory.RankCircuits.Cash

/-! Bessel inequality for an orthogonal family of waves. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Zeta

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

variable {X I : Type*} [MeasurableSpace X] {μ : Measure X}

private lemma bessel_abstract {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]
    [DecidableEq I] {V : ℝ} (hV : 0 < V) (w : I → E)
    (hw : ∀ i j, ⟪w i, w j⟫_ℂ = if i = j then (V:ℂ) else 0) (p : E) :
    ∑' i, ‖⟪w i, p⟫_ℂ‖^2 ≤ V * ‖p‖^2 := by
  have ho : Orthonormal ℂ (fun i ↦ (↑(√V) : ℂ)⁻¹ • w i) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [inner_smul_left, inner_smul_right, hw, map_inv₀, Complex.conj_ofReal]
    split
    · exact_mod_cast show (√V)⁻¹ * ((√V)⁻¹ * V) = 1 by (set_option backward.isDefEq.respectTransparency false in
                                                        let q2 := (√V)⁻¹
                                                        let q3 := q2 * (q2 * V)
                                                        let q5 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                        let q6 := Cash.Proof.pre V 1 Cash.Proof.eps
                                                        have q7 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q6)
                                                        have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q7 rfl
                                                        have q9 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) (@Cash.Proof.normAtom ℝ q5 V) q8
                                                        have q10 := Cash.Proof.preB q2 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q5 q6)
                                                        have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q10 rfl
                                                        have q12 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) q9 q11
                                                        let q13 := Cash.Proof.pre q2 2 q6
                                                        have q14 := @Cash.Proof.cLeaf ℝ q5 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) (Cash.Proof.normNeg _ _ _ q12 q14) (@Cash.Proof.aj ℝ _ _ _)
                                                        have q16 := fun (q4 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 1) => Cash.Proof.certify _ _ _ _ q15 q4
                                                        have q18 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q5) q18
                                                        have q20 := Cash.Proof.normSub _ _ _ _ _ q12 q19 (@Cash.Proof.ajs ℝ _ _ _)
                                                        have q21 := fun (q17 : Cash.Proof.cmp Cash.Proof.Kind.gt 1 q3) => Cash.Proof.certify _ _ _ _ q20 q17
                                                        let q24 := Cash.Proof.pre (√V) 1 Cash.Proof.eps
                                                        have q25 := @Cash.Proof.cLeaf ℝ q5 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q26 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 √V) q25
                                                        have q27 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q24)
                                                        have q28 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q26 q27
                                                        have q30 := fun (q23 : √V = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q28 q23
                                                        have q32 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q5 √V) (@Cash.Proof.normAtom ℝ q5 √V) (@Cash.Proof.normAtom ℝ q5 q2)
                                                        have q33 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre q2 1 Cash.Proof.eps)
                                                        have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL √V _ _ _ 1 q33) rfl
                                                        have q35 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 √V) q32 q34
                                                        have q36 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (√V) 1 (Cash.Proof.pre q2 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q37 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) (Cash.Proof.normNeg _ _ _ q35 q36) (@Cash.Proof.aj ℝ _ _ _)
                                                        have q39 := fun (q31 : √V * (√V)⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q37 q31
                                                        have q40 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 √V))
                                                        have q43 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q44 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 V) q43
                                                        let q45 := Cash.Proof.leaf ⟨0, 1, 0⟩ q6
                                                        have q46 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q44 (@Cash.Proof.azl ℝ q5 q45)
                                                        have q48 := fun (q42 : V ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q46 q42
                                                        have q50 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                        have q51 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q24)
                                                        have q52 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 √V) q50 q51
                                                        have q54 := fun (q49 : 0 < √V) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q52 q49
                                                        have q55 := And.right (And.right (And.right (Cash.Rules.realSqrt V)))
                                                        have q57 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6)
                                                        have q58 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 V) q50 q57
                                                        have q59 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q58 hV
                                                        have q60 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q62 := fun (q56 : Cash.Proof.Holds Cash.Proof.Kind.ge q45) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q56 q59 q60)
                                                        have q63 := Or.resolve_left (Or.imp q48 q54 (And.right q55)) q62
                                                        have q64 := @Cash.Proof.cLeaf ℝ q5 q24 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q66 := fun (q41 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ q24)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q41 q63 q64)
                                                        have q67 := Or.resolve_left (Or.imp q30 q39 (And.right (And.right q40))) q66
                                                        have q68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q24) rfl
                                                        have q69 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre q2 1 Cash.Proof.eps)
                                                        have q70 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preB √V _ _ _ 1 1 q69) rfl
                                                        have q71 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q24) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (√V) 2 (Cash.Proof.pre q2 1 Cash.Proof.eps)))
                                                        have q72 := Cash.Proof.heqMul _ _ _ q67 (Cash.Proof.mulL _ _ _ _ _ _ q68 q70 q71)
                                                        have q73 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q24) rfl
                                                        have q74 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (√V) 2 (Cash.Proof.pre q2 1 Cash.Proof.eps))
                                                        have q75 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q74 (@Eq.refl Bool true)
                                                        have q76 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (√V) 2 (Cash.Proof.pre q2 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ q24)
                                                        have q77 := Cash.Proof.heqMul _ _ _ q72 (Cash.Proof.mulL _ _ _ _ _ _ q75 q73 q76)
                                                        have q80 := fun (q78 : V < 0) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q46 q78
                                                        have q82 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q5 √V)
                                                        have q83 := Cash.Proof.preB √V _ _ _ 1 1 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                                                        have q84 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q83 rfl
                                                        have q85 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (√V) 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q86 := Cash.Proof.normNeg _ _ _ (Cash.Proof.powDouble _ _ _ _ q82 q84) q85
                                                        have q87 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (√V) 2 Cash.Proof.eps))
                                                        have q88 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 V) q86 q87
                                                        have q90 := fun (q81 : (√V ^ 2 = V :)) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q88 q81
                                                        have q91 := And.left (And.right (And.right (Cash.Rules.realSqrt V)))
                                                        have q94 := fun (q92 : Cash.Proof.Holds Cash.Proof.Kind.gt q45) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q92 q59 q60)
                                                        have q95 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q6)
                                                        have q96 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q95 rfl
                                                        have q97 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL √V _ _ _ 2 q33) rfl
                                                        have q98 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 q6)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (√V) 2 (Cash.Proof.pre q2 1 Cash.Proof.eps)))
                                                        have q99 := Cash.Proof.heqMul _ _ _ (Or.resolve_left (Or.imp q80 q90 q91) q94) (Cash.Proof.mulL _ _ _ _ _ _ q96 q97 q98)
                                                        have q100 := Cash.Proof.preR √V _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q13)
                                                        have q101 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q100 rfl
                                                        have q102 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q24) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (√V) 1 q13))
                                                        have q104 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 (Cash.Proof.pre q2 1 q6)) rfl
                                                        have q105 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL √V _ _ _ 1 q10) rfl
                                                        have q106 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 q6)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (√V) 1 q13))
                                                        have q107 := Cash.Proof.heqMul _ _ _ q67 (Cash.Proof.mulL _ _ _ _ _ _ q104 q105 q106)
                                                        have q108 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 (Cash.Proof.pre q2 1 q6)) rfl
                                                        have q109 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (√V) 1 q13)
                                                        have q110 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q109 (@Eq.refl Bool true)
                                                        have q111 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 q6)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (√V) 1 q13))
                                                        have q112 := Cash.Proof.heqMul _ _ _ q107 (Cash.Proof.mulL _ _ _ _ _ _ q108 q110 q111)
                                                        have q116 := fun (q22 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q13))) =>
                                                          have q103 := (Cash.Proof.hmul _ _ _ _ _ q22 q63 (Cash.Proof.mulL _ _ _ _ _ _ q68 q101 q102) :); have q113 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q103 q112
                                                          (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) q51) (@Cash.Proof.aj ℝ _ _ _)) :);
                                                          have q114 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q99 q113 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _
                                                          (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q115 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q77 q114 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                                          (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) q64 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q115 :)
                                                        have q118 := Cash.Proof.heqMul _ _ _ q99 (@Cash.Proof.mulL ℝ _ _ _ _ _ _ _ q75 q108 (@Cash.Proof.aj ℝ _ _ _))
                                                        have q119 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q5 q24) rfl
                                                        have q120 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q100 rfl
                                                        have q121 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q24) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (√V) 1 q13))
                                                        have q123 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (√V) 2 (Cash.Proof.pre q2 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩
                                                          (Cash.Proof.pre q2 1 q6))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q24) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (√V) 1 q13)))
                                                        have q127 := fun (q117 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q13))) =>
                                                          have q122 := (Cash.Proof.hmul _ _ _ _ _ q117 q63 (Cash.Proof.mulL _ _ _ _ _ _ q119 q120 q121) :); have q124 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q118 q122 q123 :);
                                                          have q125 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q124 q107 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _
                                                          (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) q76) :);
                                                          have q126 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q72 q125 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) q25
                                                          (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q126 :)
                                                        have q129 := fun (q1 : ¬q3 = 1) => Or.elim (Or.imp q16 q21 (Cash.Proof.neCases _ _ _ q1)) q116 q127
                                                        exact Classical.byContradiction q129)
    · simp
  have h := ho.tsum_inner_products_le p
  simp_rw [inner_smul_left, map_inv₀, Complex.conj_ofReal, norm_mul, norm_inv,
    Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt hV.le,
    tsum_mul_left] at h
  exact (inv_mul_le_iff₀ hV).mp h

lemma inner_two {f g : X → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp _, hg.toLp _⟫_ℂ = ∫ x, g x * conj (f x) ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hx'
  rw [hx, hx', RCLike.inner_apply]

lemma norm_two {f : X → ℂ} (hf : MemLp f 2 μ) :
    ‖hf.toLp _‖^2 = ∫ x, ‖f x‖^2 ∂μ := by
  rw [← Complex.ofReal_inj, Complex.ofReal_pow]
  refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (hf.toLp _)).symm.trans ?_
  rw [inner_two,
    ← integral_complex_ofReal]
  simp_rw [Complex.mul_conj, Complex.sq_norm]

lemma bessel [DecidableEq I] {V : ℝ} (hV : 0 < V)
    (w : I → X → ℂ) (hw : ∀ i, MemLp (w i) 2 μ)
    (ho : ∀ i j, (∫ x, w j x * conj (w i x) ∂μ) = if i = j then (V:ℂ) else 0)
    (f : X → ℂ) (hf : MemLp f 2 μ) :
    ∑' i, ‖∫ x, f x * conj (w i x) ∂μ‖^2 ≤ V * ∫ x, ‖f x‖^2 ∂μ := by
  have h := bessel_abstract hV (fun i ↦ (hw i).toLp _)
    (fun i j ↦ (inner_two ..).trans (ho i j)) (hf.toLp _)
  simpa only [inner_two, norm_two] using h

end OAI.NumberTheory.RankCircuits.Zeta
