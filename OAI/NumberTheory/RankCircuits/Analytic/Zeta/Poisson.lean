-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Period
public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Bessel
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! Poisson summation for the lattices and Gaussians used here.
We prove the inequality via Bessel applied to the periodized half-kernel,
and will invoke symmetry for the identity. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Zeta

open Real Set MeasureTheory
open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι]

def qf (x : ι → ℝ) := ∑ i, (x i)^2

def gau (a : ℝ) (x : ι → ℝ) := exp (-π * a * qf x)

lemma integral_gau (a : ℝ) :
    (∫ x : ι → ℝ, gau a x) = (√(1/a))^(Fintype.card ι) := by
  simp_rw [gau, qf, neg_mul π, Finset.mul_sum, Real.exp_sum]
  rw [integral_fintype_prod_volume_eq_prod (f := fun (_ : ι) (x : ℝ) ↦
    exp (-(π * a) * x^2))]
  simp_rw [integral_gaussian, show π / (π*a) = 1/a by (set_option backward.isDefEq.respectTransparency false in
                                                       let q2 := π * a
                                                       let q3 := π / q2
                                                       let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                       let q6 := Cash.Proof.pre a⁻¹ 1 Cash.Proof.eps
                                                       have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q6) rfl
                                                       have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) (@Cash.Proof.normAtom ℝ q5 (a⁻¹)) q7
                                                       let q9 := q2⁻¹
                                                       let q10 := Cash.Proof.pre q9 1 Cash.Proof.eps
                                                       have q11 := Cash.Proof.preL π _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q10)
                                                       have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q11 rfl
                                                       have q13 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 π) (@Cash.Proof.normAtom ℝ q5 q9) q12
                                                       let q14 := Cash.Proof.pre π 1 q10
                                                       have q15 := @Cash.Proof.cLeaf ℝ q5 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have q16 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q5 π q2) q13) q15
                                                       have q17 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q5 1 a) q8) q16 (@Cash.Proof.ajs ℝ _ _ _)
                                                       have q18 := fun (q4 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 (1 / a)) => Cash.Proof.certify _ _ _ _ q17 q4
                                                       have q20 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have q21 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q5 1 a) q8) q20
                                                       have q22 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q5 π q2) q13) q21 (@Cash.Proof.aj ℝ _ _ _)
                                                       have q23 := fun (q19 : Cash.Proof.cmp Cash.Proof.Kind.gt (1 / a) q3) => Cash.Proof.certify _ _ _ _ q22 q19
                                                       let q25 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                                                       let q27 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
                                                       let q29 := Cash.Proof.pre a 1 Cash.Proof.eps
                                                       have q30 := Cash.Proof.preL π _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q29)
                                                       have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q30 rfl
                                                       have q32 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 π) (@Cash.Proof.normAtom ℝ q5 a) q31
                                                       let q33 := Cash.Proof.pre π 1 q29
                                                       have q34 := @Cash.Proof.cLeaf ℝ q5 q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have q35 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) (Cash.Proof.normNeg _ _ _ q32 q34) (@Cash.Proof.azl ℝ _ _)
                                                       have q37 := fun (q28 : q2 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q35 q28
                                                       have q39 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q10)
                                                       have q40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL π _ _ _ 1 q39) (@Eq.refl Bool true)
                                                       have q41 := Cash.Proof.normMul _ _ _ _ _ q32 (@Cash.Proof.normAtom ℝ q5 q9) q40
                                                       let q42 := Cash.Proof.pre π 1 (Cash.Proof.pre a 1 q10)
                                                       have q43 := @Cash.Proof.cLeaf ℝ q5 q42 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have q44 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) (Cash.Proof.normNeg _ _ _ q41 q43) (@Cash.Proof.aj ℝ _ _ _)
                                                       have q46 := fun (q38 : q2 * q9 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q44 q38
                                                       have q47 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 q2))
                                                       let q49 := Cash.Proof.leaf ⟨0, 1, 0⟩ q33
                                                       have q50 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                       have q51 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre π 1 Cash.Proof.eps))
                                                       have q52 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 π) q50 q51
                                                       have q53 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q52 pi_pos
                                                       have q55 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (a⁻¹)) q20
                                                       let q56 := Cash.Proof.leaf ⟨0, 1, 0⟩ q6
                                                       have q57 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q55 (@Cash.Proof.azl ℝ q5 q56)
                                                       have q59 := fun (q54 : a⁻¹ ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q57 q54
                                                       have q61 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                       let q62 := Cash.Proof.leaf ⟨1, 0, 0⟩ q29
                                                       have q63 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 a) q61 (@Cash.Proof.azr ℝ q5 q62)
                                                       have q65 := fun (q60 : 0 < a) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q63 q60
                                                       have q66 := And.left (And.right (@Cash.Rules.inv_rule ℝ q5 a))
                                                       have q68 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have q72 := @Cash.Proof.cLeaf ℝ q5 q33 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have q76 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                       have q77 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q42) (@Eq.refl Bool true)
                                                       let q78 := Cash.Proof.leaf ⟨1, 0, 0⟩ q42
                                                       have q79 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q78
                                                       have q82 := @Cash.Proof.cLeaf ℝ q5 q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have q83 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 a) q82
                                                       let q84 := Cash.Proof.leaf ⟨0, 1, 0⟩ q29
                                                       have q85 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q83 (@Cash.Proof.azl ℝ q5 q84)
                                                       have q87 := fun (q81 : a = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q85 q81
                                                       let q89 := Cash.Proof.pre a 1 q6
                                                       have q90 := @Cash.Proof.cLeaf ℝ q5 q89 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have q91 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q6)
                                                       have q92 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q91 rfl
                                                       have q93 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 a) (@Cash.Proof.normAtom ℝ q5 (a⁻¹)) q92
                                                       have q94 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) (Cash.Proof.normNeg _ _ _ q93 q90) (@Cash.Proof.aj ℝ _ _ _)
                                                       have q96 := fun (q88 : a * a⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q94 q88
                                                       have q97 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 a))
                                                       have q99 := @Cash.Proof.cLeaf ℝ q5 q29 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have q103 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR π _ _ _ 1 q39) (@Eq.refl Bool true)
                                                       let q104 := Cash.Proof.leaf ⟨0, 1, 0⟩ q42
                                                       have q105 := @Cash.Proof.aj ℝ q5 q104 (Cash.Proof.leaf ⟨1, 0, 0⟩ q89)
                                                       have q108 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have q109 := Cash.Proof.both _ _ _ _ _ _ _ q108 q43 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                       let q113 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
                                                       have q116 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q9) q61 (@Cash.Proof.azr ℝ q5 q27)
                                                       have q118 := fun (q115 : 0 ≤ q9) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q116 q115
                                                       have q121 := fun (q119 : q2 < 0) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q35 q119
                                                       have q122 := Or.imp q118 q121 (And.left (@Cash.Rules.inv_rule ℝ q5 q2))
                                                       have q124 := @Cash.Proof.cLeaf ℝ q5 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have q131 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q33) rfl
                                                       have q136 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q29) rfl
                                                       have q140 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q89) rfl
                                                       have q141 := Cash.Proof.mulL _ _ _ _ _ _ q76 q140 (@Cash.Proof.aj ℝ _ _ _)
                                                       have q143 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR π _ _ _ 1 q39) rfl
                                                       have q144 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q91 rfl
                                                       have q145 := @Cash.Proof.aj ℝ q5 q78 (Cash.Proof.leaf ⟨0, 1, 0⟩ q89)
                                                       have q147 := @Cash.Proof.cLeaf ℝ q5 q89 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have q148 := Cash.Proof.both _ _ _ _ _ _ _ q43 q147 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                       have q154 := fun (q24 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q14) q25)) => have q111 := (fun
                                                         (q26 : Cash.Proof.Holds Cash.Proof.Kind.ge q27) => have q70 := (fun (q67 : Cash.Proof.Holds Cash.Proof.Kind.ge q56) => have q69 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q67
                                                         (@Cash.Proof.hadd ℝ _ _ _ _ _ q25 q24 (@Cash.Proof.hmul ℝ _ _ _ _ q27 _ q53 q26 q12) (@Cash.Proof.left0 ℝ _ _ q25 _ _ q25 (@Cash.Proof.cLeaf ℝ _ q14 _ _ (@Eq.refl Bool true))
                                                         (@Cash.Proof.azl ℝ _ q25))) q68 :); (Cash.Proof.hfalse q69 :) :); have q71 := (Cash.Proof.hmul _ _ _ _ _ q53 (Or.resolve_left (Or.imp q59 q65 q66) q70) q31 :); have q74 := (fun
                                                         (q48 : Cash.Proof.Holds Cash.Proof.Kind.eq q49) => have q73 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q48 q71 q72 :); (Cash.Proof.hfalse q73 :) :); have q75 := (Or.resolve_left
                                                         (Or.imp q37 q46 (And.right (And.right q47))) q74 :); have q80 := (Cash.Proof.heqMul _ _ _ q75 (Cash.Proof.mulL _ _ _ _ _ _ q76 q77 q79) :); have q101 := (fun
                                                         (q98 : Cash.Proof.Holds Cash.Proof.Kind.eq q84) => have q100 := (Cash.Proof.hadd _ _ _ _ _ q98 (Or.resolve_left (Or.imp q59 q65 q66) q70) q99 :); (Cash.Proof.hfalse q100 :) :);
                                                         have q102 := (Or.resolve_left (Or.imp q87 q96 (And.right (And.right q97))) q101 :); have q106 := (Cash.Proof.hmul _ _ _ _ _ (Or.resolve_left (Or.imp q59 q65 q66) q70) q24
                                                         (Cash.Proof.mulR _ _ _ _ _ _ q103 q92 q105) :); have q107 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q102 q106 (@Cash.Proof.left1 ℝ _ _ _ _ q104 _
                                                         (@Cash.Proof.right1 ℝ _ q104 _ _ _ q104 (@Cash.Proof.cLeaf ℝ _ q89 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ q104)) (@Cash.Proof.aj ℝ _ _ q104)) :);
                                                         have q110 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q80 q107 q109 :); (Cash.Proof.hfalse q110 :) :); have q152 := (fun (q112 : Cash.Proof.Holds Cash.Proof.Kind.gt q113) =>
                                                         have q126 := (fun (q123 : Cash.Proof.Holds Cash.Proof.Kind.ge q27) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q123 q112 q124) :); have q128 := (fun
                                                         (q114 : Cash.Proof.Holds Cash.Proof.Kind.ge q62) => have q127 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (@Cash.Proof.hmul ℝ _ _ _ _ q62 _ q53 q114 q31)
                                                         (Or.resolve_left q122 q126) q34 :); (Cash.Proof.hfalse q127 :) :); have q133 := (fun (q130 : Cash.Proof.Holds Cash.Proof.Kind.eq q49) => have q132 := (Cash.Proof.hadd _ _ _ _ _
                                                         (Cash.Proof.heqMul _ _ _ q130 q131) (Or.resolve_left q122 q126) q34 :); (Cash.Proof.hfalse q132 :) :); have q134 := (Or.resolve_left (Or.imp q37 q46 (And.right
                                                         (And.right q47))) q133 :); have q150 := (fun (q129 : Cash.Proof.Holds Cash.Proof.Kind.gt q84) => have q138 := (fun (q135 : Cash.Proof.Holds Cash.Proof.Kind.eq q84) =>
                                                         have q137 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q135 q136) q129 q82 :); (Cash.Proof.hfalse q137 :) :); have q139 := (Or.resolve_left (Or.imp q87 q96 (And.right
                                                         (And.right q97))) q138 :); have q142 := (Cash.Proof.hadd _ _ _ _ _ q134 (Cash.Proof.heqMul _ _ _ q139 q141) (@Cash.Proof.both ℝ _ _ q104 _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _
                                                         (@Eq.refl Bool true)) q105 (@Cash.Proof.azl ℝ _ _)) :); have q146 := (Cash.Proof.hmul _ _ _ _ _ q129 q24 (Cash.Proof.mulR _ _ _ _ _ _ q143 q144 q145) :);
                                                         have q149 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q146 q142 q148 :); (Cash.Proof.hfalse q149 :) :); (Or.elim (Cash.Proof.branchWeak _ _ q82) q128 q150 :) :);
                                                         (Or.elim (@Cash.Proof.branchWeak ℝ _ _ _ (@Cash.Proof.cLeaf ℝ _ q10 _ _ rfl)) q111 q152 :)
                                                       have q156 := @Cash.Proof.cLeaf ℝ q5 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have q160 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (a⁻¹)) q61 (@Cash.Proof.azr ℝ q5 q25)
                                                       have q162 := fun (q159 : 0 ≤ a⁻¹) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q160 q159
                                                       have q165 := fun (q163 : a < 0) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q85 q163
                                                       have q166 := Or.imp q162 q165 (And.left (@Cash.Rules.inv_rule ℝ q5 a))
                                                       have q168 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q11 rfl
                                                       have q169 := Cash.Proof.left0 _ _ _ _ _ q15 (@Cash.Proof.azl ℝ q5 q56)
                                                       have q173 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q30 rfl
                                                       have q183 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR π _ _ _ 1 q39) rfl
                                                       have q184 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q91 rfl
                                                       have q185 := @Cash.Proof.mulR ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q14) q56 q84 q104 (Cash.Proof.leaf ⟨1, 0, 0⟩ q89) (Cash.Proof.node q104 (Cash.Proof.leaf ⟨1, 0, 0⟩ q89)) q183 q184 q105
                                                       have q187 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q104
                                                       have q188 := @Cash.Proof.right1 ℝ _ q104 (Cash.Proof.leaf ⟨1, 0, 0⟩ q89) (Cash.Proof.leaf ⟨0, 1, 0⟩ q89) Cash.Proof.z q104 q147 (@Cash.Proof.azr ℝ q5 q104)
                                                       have q195 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q9) q124
                                                       have q196 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q195 (@Cash.Proof.azl ℝ q5 q113)
                                                       have q198 := fun (q194 : q9 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q196 q194
                                                       have q201 := fun (q199 : 0 < q2) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ q32 q61 (@Cash.Proof.azr ℝ _ _)) q199
                                                       have q202 := And.left (And.right (@Cash.Rules.inv_rule ℝ q5 q2))
                                                       have q218 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR π _ _ _ 1 q39) rfl
                                                       have q219 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q91 rfl
                                                       have q220 := @Cash.Proof.mulR ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q14) q56 q62 q78 (Cash.Proof.leaf ⟨0, 1, 0⟩ q89) (Cash.Proof.node q78 (Cash.Proof.leaf ⟨0, 1, 0⟩ q89)) q218 q219 q145
                                                       have q226 := fun (q155 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q14) q56)) => have q191 := (fun
                                                         (q157 : Cash.Proof.Holds Cash.Proof.Kind.ge q113) => have q170 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q155 (Cash.Proof.hmul _ _ _ _ _ q53 q157 q168) q169 :); have q172 := (fun
                                                         (q167 : Cash.Proof.Holds Cash.Proof.Kind.ge q25) => have q171 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q167 q170 q20 :); (Cash.Proof.hfalse q171 :) :);
                                                         have q174 := (Cash.Proof.hmul _ _ _ _ _ q53 (Or.resolve_left q166 q172) q173 :); have q176 := (fun (q158 : Cash.Proof.Holds Cash.Proof.Kind.eq q49) =>
                                                         have q175 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.heqMul ℝ _ q49 _ _ q158 q131) q174 q34 :); (Cash.Proof.hfalse q175 :) :); have q177 := (Or.resolve_left
                                                         (Or.imp q37 q46 (And.right (And.right q47))) q176 :); have q178 := (Cash.Proof.heqMul _ _ _ q177 (Cash.Proof.mulL _ _ _ _ _ _ q76 q77 q79) :); have q181 := (fun
                                                         (q179 : Cash.Proof.Holds Cash.Proof.Kind.eq q84) => have q180 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q179 q136) (Or.resolve_left q166 q172) q82 :);
                                                         (Cash.Proof.hfalse q180 :) :); have q182 := (Or.resolve_left (Or.imp q87 q96 (And.right (And.right q97))) q181 :); have q186 := (Cash.Proof.hmul _ _ _ _ _
                                                         (Or.resolve_left q166 q172) q155 q185 :); have q189 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q182 q186 (Cash.Proof.left1 _ _ _ _ _ q188 q187) :);
                                                         have q190 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q178 q189 q109 :); (Cash.Proof.hfalse q190 :) :); have q224 := (fun (q192 : Cash.Proof.Holds Cash.Proof.Kind.gt q27) =>
                                                         have q205 := (fun (q203 : Cash.Proof.Holds Cash.Proof.Kind.ge q113) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q203 q192 q156) :); have q207 := (fun
                                                         (q193 : Cash.Proof.Holds Cash.Proof.Kind.ge q84) => have q206 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q53 q193 q173) (Or.resolve_left
                                                         (Or.imp q198 q201 q202) q205) q72 :); (Cash.Proof.hfalse q206 :) :); have q211 := (fun (q209 : Cash.Proof.Holds Cash.Proof.Kind.eq q49) => Cash.Proof.hfalse
                                                         (@Cash.Proof.hadd ℝ _ _ _ q49 _ _ q209 (Or.resolve_left (Or.imp q198 q201 q202) q205) q72) :); have q212 := (Or.resolve_left (Or.imp q37 q46 (And.right (And.right q47))) q211 :);
                                                         have q222 := (fun (q208 : Cash.Proof.Holds Cash.Proof.Kind.gt q62) => have q215 := (fun (q213 : Cash.Proof.Holds Cash.Proof.Kind.eq q84) => Cash.Proof.hfalse
                                                         (Cash.Proof.hadd _ _ _ _ _ q213 q208 q99) :); have q216 := (Or.resolve_left (Or.imp q87 q96 (And.right (And.right q97))) q215 :); have q217 := (Cash.Proof.hadd _ _ _ _ _ q212
                                                         (Cash.Proof.heqMul _ _ _ q216 q141) (@Cash.Proof.both ℝ _ _ q104 _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) q105 (@Cash.Proof.azl ℝ _ _)) :);
                                                         have q221 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ (Cash.Proof.hmul _ _ _ _ _ q208 q155 q220) q217 q148 :); (Cash.Proof.hfalse q221 :) :); (Or.elim
                                                         (Cash.Proof.branchWeak _ _ q99) q207 q222 :) :); (Or.elim (Cash.Proof.branchWeak _ _ q156) q191 q224 :)
                                                       have q228 := fun (q1 : ¬q3 = 1 / a) => Or.elim (Or.imp q18 q23 (Cash.Proof.neCases _ _ _ q1)) q154 q226
                                                       exact Classical.byContradiction q228)]
  rw [Finset.prod_const, Finset.card_univ]

lemma int_gau {a : ℝ} (ha : 0 < a) : Integrable (gau (ι := ι) a) := by
  by_contra hn
  have : 0 < (∫ x : ι → ℝ, gau a x) := by rw [integral_gau]; positivity
  exact this.ne' (integral_undef hn)

lemma gau_pos (a : ℝ) (x : ι → ℝ) : 0 < gau a x := Real.exp_pos _

lemma gau_corr (y : ι → ℝ) (x) :
    gau 2 (x+y) * gau 2 x = gau 4 (x + (1/2 : ℝ) • y) * gau 1 y := by
  unfold gau qf
  rw [← exp_add, ← exp_add]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring

lemma integral_corr (y : ι → ℝ) :
    (∫ x, gau 2 (x+y) * gau 2 x) = (1/2 : ℝ)^Fintype.card ι * gau 1 y := by
  simp_rw [gau_corr]
  rw [integral_mul_const, integral_add_right_eq_self, integral_gau,
    show √(1/4) = 1/2 by (set_option backward.isDefEq.respectTransparency false in
                          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                          have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                          let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                          have q6 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                          have q7 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q5 2) q6
                          have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                          have q9 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) q7 q8
                          have q10 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (√(1 / 4)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (√(1 / 4))) q10
                          have q12 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (√(1 / 4)) 1 Cash.Proof.eps))
                          have q13 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q5 1 2) q9) q11 q12
                          have q14 := fun (q4 : Cash.Proof.cmp Cash.Proof.Kind.gt (√(1 / 4)) (1 / 2)) => Cash.Proof.certify _ _ _ _ q13 q4
                          have q16 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                          have q17 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q5 1 2) q9) q16
                          have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (√(1 / 4))) q17 (@Cash.Proof.ajs ℝ _ _ _)
                          have q19 := fun (q15 : Cash.Proof.cmp Cash.Proof.Kind.gt (1 / 2) √(1 / 4)) => Cash.Proof.certify _ _ _ _ q18 q15
                          have q22 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                          have q23 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q5 4) q22
                          have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                          have q25 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) q23 q24
                          have q26 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) rfl
                          have q27 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q5 1 4) q25) q26
                          have q28 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 3⟩ Cash.Proof.eps)
                          have q29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q27 q28
                          have q31 := fun (q21 : @LT.lt ℝ _ (1 / 4) 0) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q29 q21
                          have q33 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q5 (√(1 / 4)))
                          have q34 := Cash.Proof.preB (√(1 / 4)) _ _ _ 1 1 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                          have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q34 rfl
                          have q36 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (√(1 / 4)) 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q37 := Cash.Proof.normNeg _ _ _ (Cash.Proof.powDouble _ _ _ _ q33 q35) q36
                          have q38 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q5 1 4) q25) q37 (@Cash.Proof.aj ℝ _ _ _)
                          have q40 := fun (q32 : √(1 / 4) ^ 2 = 1 / 4) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q38 q32
                          have q41 := And.right (And.right (Cash.Rules.realSqrt (1 / 4)))
                          have q43 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 3⟩) rfl) q24
                          have q44 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) rfl
                          have q46 := fun (q42 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.gt (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 3 } Cash.Proof.eps)) =>
                            have q45 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q42 q43 q44 :); (Cash.Proof.hfalse q45 :)
                          have q47 := Or.resolve_left (Or.imp q31 q40 (And.left q41)) q46
                          have q48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 3⟩) (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                          have q49 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (√(1 / 4)) 2 Cash.Proof.eps)
                          have q50 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q49 (@Eq.refl Bool true)
                          have q51 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (√(1 / 4)) 2 Cash.Proof.eps))
                          have q52 := Cash.Proof.heqMul _ _ _ q47 (Cash.Proof.mulL _ _ _ _ _ _ q48 q50 q51)
                          have q53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                          have q54 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre (√(1 / 4)) 1 Cash.Proof.eps)
                          have q55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q54 (@Eq.refl Bool true)
                          have q56 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (√(1 / 4)) 1 Cash.Proof.eps))
                          have q57 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (√(1 / 4)) 1 Cash.Proof.eps)
                          have q58 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q57 (@Eq.refl Bool true)
                          have q59 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) q34 rfl
                          have q60 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (√(1 / 4)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (√(1 / 4)) 2 Cash.Proof.eps))
                          have q61 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (√(1 / 4)) 2 Cash.Proof.eps))
                          have q62 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (√(1 / 4)) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (⟨0, 4, 0⟩) rfl
                          have q63 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (√(1 / 4)) 2 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre
                            (√(1 / 4)) 1 Cash.Proof.eps))
                          have q64 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q53 q55 q56) (Cash.Proof.mulR _ _ _ _ _ _ q58 q59 q60) (Cash.Proof.both _ _ _ _ _ _ _ q61 q62 q63)
                          have q65 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) q49 rfl
                          have q66 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (√(1 / 4)) 2 Cash.Proof.eps))
                          have q67 := Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨1, 0, 1⟩) (⟨0, 2, 0⟩) q57 rfl
                          have q68 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (√(1 / 4)) 2 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre
                            (√(1 / 4)) 1 Cash.Proof.eps))
                          have q69 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q8 q65 q66) q67 q68
                          have q70 := Cash.Proof.hmul _ _ _ _ _ (Cash.Proof.hsq _ _ q64) (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) q69
                          have q71 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
                          have q72 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                          have q73 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (√(1 / 4)) 2 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q74 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q71 q73 q72) q56
                          have q75 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q52 q70 q74
                          have q76 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) q57 rfl
                          have q77 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q75 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q8 q76 q12)
                          have q79 := fun (q20 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (√(1 / 4)) 1 Cash.Proof.eps)))) =>
                            have q78 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q20 q77 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) q10 (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q78 :)
                          have q81 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                          have q82 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q57 rfl
                          have q86 := fun (q84 : @LE.le ℝ _ (1 / 4) 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q29 q84
                          have q89 := fun (q87 : 0 < √(1 / 4)) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (√(1 / 4))) (@Cash.Proof.normNeg ℝ _ _ _ _
                            (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q87
                          have q92 := fun (q90 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.ge (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 3 } Cash.Proof.eps)) =>
                            have q91 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q90 q43 q44 :); (Cash.Proof.hfalse q91 :)
                          have q93 := Or.resolve_left (Or.imp q86 q89 (And.right (And.right q41))) q92
                          have q94 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q54 rfl
                          have q95 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q34 rfl
                          have q96 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (√(1 / 4)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (√(1 / 4)) 2 Cash.Proof.eps))
                          have q98 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 3⟩) (⟨0, 2, 0⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                          have q99 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) q49 rfl
                          have q100 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (√(1 / 4)) 2 Cash.Proof.eps))
                          have q101 := Cash.Proof.heqMul _ _ _ q47 (Cash.Proof.mulL _ _ _ _ _ _ q98 q99 q100)
                          have q102 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                          have q103 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (√(1 / 4)) 2 Cash.Proof.eps))
                          have q104 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (√(1 / 4)) 2 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (√(1 / 4)) 1 Cash.Proof.eps))
                          have q105 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q102 q103) q104
                          have q107 := fun (q1 : ¬√(1 / 4) = 1 / 2) => have q80 := (Or.resolve_right (Or.imp q14 q19 (Cash.Proof.neCases _ _ _ q1)) q79 :); have q83 := (Cash.Proof.hmul _ _ _ _ _ q80 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl)
                            (Cash.Proof.mulL _ _ _ _ _ _ q81 q82 q56) :); have q97 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q83 q93 (Cash.Proof.mulL _ _ _ _ _ _ q94 q95 q96) :);
                            have q106 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q97 (Cash.Proof.hadd _ _ _ _ _ q101 q80 q105) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q73 q10 (@Cash.Proof.azl ℝ _ _)) :);
                            (Cash.Proof.hfalse q106 :)
                          exact Classical.byContradiction q107)]

/-- Plane wave. -/
def wave (y x : ι → ℝ) :=
  Complex.exp (2 * π * Complex.I * (y ⬝ᵥ x))

lemma wave_shift (y x z : ι → ℝ) :
    wave y (x + z) = wave y x * wave y z := by
  rw [wave, wave, wave, dotProduct_add, Complex.ofReal_add, mul_add, Complex.exp_add]

lemma wave_norm (y x : ι → ℝ) : ‖wave y x‖ = 1 := by
  simp [wave, Complex.norm_exp, Complex.mul_re]

lemma wave_cont (y : ι → ℝ) : Continuous (wave y) := by
  unfold wave dotProduct
  fun_prop

lemma wave_sub (y z x : ι → ℝ) :
    wave y x * conj (wave z x) = wave (y-z) x := by
  unfold wave
  rw [← Complex.exp_conj, ← Complex.exp_add]
  simp [mul_add, sub_eq_add_neg, add_dotProduct, map_ofNat]

lemma wave_integer {y x : ι → ℝ} (h : ∃ n : ℤ, y ⬝ᵥ x = n) : wave y x = 1 := by
  obtain ⟨n,hn⟩ := h
  rw [wave, hn, Complex.ofReal_intCast, mul_comm, Complex.exp_int_mul_two_pi_mul_I]

lemma wave_half {y : ι → ℝ} (hy : y ≠ 0) : ∃ z, wave y z = -1 := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, y i ≠ 0 := by by_contra! h; exact hy (funext h)
  refine ⟨Pi.single i (1/2 / y i), ?_⟩
  rw [wave, dotProduct_single, mul_div_cancel₀ _ hi, ← Complex.exp_pi_mul_I]
  push_cast
  congr 1; ring

lemma wave_gau (y : ι → ℝ) :
    ‖∫ x, (gau 2 x : ℂ) * conj (wave y x)‖^2 =
      (1/2 : ℝ)^Fintype.card ι * gau 1 y := by
  let b : ℂ := π * 2
  let c (i : ι) : ℂ := -(2 * π * Complex.I) * y i
  have e (x : ι → ℝ) : (gau 2 x : ℂ) * conj (wave y x) =
      Complex.exp (-b * ∑ i, (x i : ℂ)^2 + ∑ i, c i * x i) := by
    simp [gau, wave, qf, ← Complex.exp_conj, ← Complex.exp_add, map_ofNat,
      b, c, dotProduct, ← Finset.mul_sum, mul_assoc]
  have pi : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hb : 0 < b.re := by simpa [b, Complex.mul_re] using Real.pi_pos
  have hc : (∑ i, c i ^ 2) / (4*b) = ↑(-π/2 * qf y) := by
    unfold qf b c
    push_cast
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow, neg_sq, mul_pow, Complex.I_sq]
    field_simp; ring
  simp_rw [e]
  rw [GaussianFourier.integral_cexp_neg_mul_sum_add hb, hc,
    show ↑π / b = ((1/2:ℝ):ℂ) by unfold b; push_cast; field_simp,
    norm_mul, Complex.norm_exp, Complex.ofReal_re, mul_pow,
    Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
  rw [pow_two, ← Real.rpow_add (by positivity),
    ← Complex.add_re, add_halves, Complex.natCast_re, Real.rpow_natCast,
    pow_two, ← exp_add, gau]
  congr 2; ring

variable {G : Type*} [AddCommGroup G] [Countable G] {e : G →+ (ι → ℝ)} {v : ℝ}
variable (T : HR.Tiling e v)

def theta (e : G →+ (ι → ℝ)) := ∑' g, gau 1 (e g)

include T in
lemma bounded {a : ℝ} (ha : 0 < a) :
    ∃ C, ∀ x, Summable (fun g ↦ gau a (x + e g)) ∧ (∑' g, gau a (x + e g)) ≤ C := by
  let B := π * a * (Fintype.card ι * T.rad^2)
  refine T.sample (fun x ↦ (gau_pos _ _).le) (fun x ↦ exp B * gau (a/2) x)
    ((int_gau (half_pos ha)).const_mul _) ?_
  intro x y hy
  have h : qf (y+x) ≤ 2 * (Fintype.card ι * T.rad^2 + qf x) := by
    rw [qf, qf, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Pi.add_apply]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 _ _
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q3 := T.rad
     let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     let q6 := Cash.Proof.pre |y i| 1 Cash.Proof.eps
     have q7 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6)
     have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (|y i|)) q5 q7
     have q9 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q8 (And.left (@Cash.Rules.abs_rule ℝ q4 (y i)))
     have q10 := Eq.trans (Cash.Rules.realNorm (y i)) (@Cash.Proof.normAtom ℝ q4 (|y i|))
     have q11 := @Cash.Proof.cLeaf ℝ q4 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q12 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
     have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q3) (Cash.Proof.normNeg _ _ _ q10 q11) q12
     have q14 := @norm_le_pi_norm ι (fun i => ℝ) qi1 (fun i => SeminormedAddCommGroup.toSeminormedAddGroup) y i
     have q15 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q13 (LE.le.trans q14 (HR.Tiling.norm_le_rad _ _ hy))
     have q16 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps))
     have q17 := Cash.Proof.hadd _ _ _ _ _ q9 q15 (Cash.Proof.right1 _ _ _ _ _ q11 q16)
     have q18 := Cash.Proof.preB q3 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
     have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q18 rfl
     have q20 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q6)
     have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q20 rfl
     have q22 := Cash.Proof.mulR _ _ _ _ _ _ q19 q21 (@Cash.Proof.aj ℝ _ _ _)
     have q23 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q17 q15 q22
     have q24 := Cash.Proof.preB (y i) _ _ _ 1 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
     have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q24 rfl
     let q26 := Cash.Proof.pre (y i) 1 Cash.Proof.eps
     have q27 := Cash.Proof.preR (x i) _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q26)
     have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q27 rfl
     have q29 := Cash.Proof.mulR _ _ _ _ _ _ q25 q28 (@Cash.Proof.aj ℝ _ _ _)
     have q30 := Cash.Proof.preL (x i) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q26)
     have q31 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q30 rfl
     have q32 := Cash.Proof.preB (x i) _ _ _ 1 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
     have q33 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q32 rfl
     have q34 := Cash.Proof.mulR _ _ _ _ _ _ q31 q33 (@Cash.Proof.ajs ℝ _ _ _)
     let q35 := Cash.Proof.pre (y i) 2 Cash.Proof.eps
     let q36 := Cash.Proof.leaf ⟨1, 0, 0⟩ q35
     let q37 := Cash.Proof.pre (x i) 2 Cash.Proof.eps
     have q38 := @Cash.Proof.aj ℝ q4 q36 (Cash.Proof.leaf ⟨1, 0, 0⟩ q37)
     let q39 := Cash.Proof.pre (x i) 1 q26
     have q40 := @Cash.Proof.aLeaf ℝ q4 q39 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
     have q41 := Cash.Proof.both _ _ _ _ _ _ _ q38 q40 (@Cash.Proof.aj ℝ _ _ _)
     have q42 := Cash.Proof.hsq _ _ (Cash.Proof.mulL _ _ _ _ _ _ q29 q34 q41)
     have q43 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q39) rfl
     have q44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q35) rfl
     have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q37) rfl
     let q46 := Cash.Proof.leaf ⟨1, 0, 1⟩ q35
     have q47 := @Cash.Proof.aj ℝ q4 q46 (Cash.Proof.leaf ⟨1, 0, 1⟩ q37)
     have q48 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q46 (Cash.Proof.leaf ⟨1, 0, 1⟩ q37)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q39)
     have q49 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q44 q45 q47) q43 q48
     have q50 := Cash.Proof.hmul _ _ _ _ _ q42 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) q49
     have q51 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q26) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (x i) 1 Cash.Proof.eps))
     have q52 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (y i)) (@Cash.Proof.normAtom ℝ q4 (x i)) q51
     have q53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q27 rfl
     have q54 := Cash.Proof.mulR _ _ _ _ _ _ q25 q53 (@Cash.Proof.aj ℝ _ q36 _)
     have q55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q30 rfl
     have q56 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q32 rfl
     have q57 := Cash.Proof.mulR _ _ _ _ _ _ q55 q56 (@Cash.Proof.ajs ℝ _ _ _)
     have q58 := @Cash.Proof.aLeaf ℝ q4 q39 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q59 := Cash.Proof.both _ _ _ _ _ _ _ q38 q58 (@Cash.Proof.aj ℝ _ _ _)
     have q60 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.normPowOne _ _ q52) (Cash.Proof.mulL _ _ _ _ _ _ q54 q57 q59)
     have q61 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q4 q3)
     have q62 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q4 (x i))
     let q63 := Cash.Proof.pre q3 2 Cash.Proof.eps
     have q64 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q63) (Cash.Proof.leaf ⟨1, 0, 0⟩ q37)
     have q65 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q61 q19) (Cash.Proof.powDouble _ _ _ _ q62 q56) q64
     have q66 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q37) rfl
     have q67 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q63) rfl
     have q68 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨2, 0, 0⟩ q37) (Cash.Proof.leaf ⟨2, 0, 0⟩ q63)
     have q69 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 2) q65 (Cash.Proof.mulR _ _ _ _ _ _ q66 q67 q68)
     have q70 := @Cash.Proof.cLeaf ℝ q4 q37 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q71 := @Cash.Proof.cLeaf ℝ q4 q63 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q72 := Cash.Proof.both _ _ _ _ _ _ _ q70 q71 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q73 := @Cash.Proof.aLeaf ℝ q4 q37 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
     have q74 := @Cash.Proof.aj ℝ q4 q36 (Cash.Proof.leaf ⟨0, 1, 0⟩ q37)
     let q75 := Cash.Proof.leaf ⟨2, 0, 0⟩ q39
     have q76 := @Cash.Proof.aj ℝ q4 q75 (Cash.Proof.leaf ⟨0, 2, 0⟩ q63)
     have q77 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q36 (Cash.Proof.leaf ⟨0, 1, 0⟩ q37)) (Cash.Proof.node q75 (Cash.Proof.leaf ⟨0, 2, 0⟩ q63))
     have q78 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q73 q74) q76 q77
     have q79 := Cash.Proof.normSub _ _ _ _ _ q60 (Cash.Proof.normNeg _ _ _ q69 q72) q78
     have q81 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q37) rfl
     let q82 := Cash.Proof.leaf ⟨0, 1, 1⟩ q37
     have q83 := Cash.Proof.mulL _ _ _ _ _ _ q44 q81 (@Cash.Proof.aj ℝ q4 q46 q82)
     have q84 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q39) rfl
     have q85 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q63) rfl
     have q86 := Cash.Proof.mulL _ _ _ _ _ _ q84 q85 (@Cash.Proof.aj ℝ _ _ _)
     let q87 := Cash.Proof.leaf ⟨1, 0, 0⟩ q39
     let q88 := Cash.Proof.leaf ⟨0, 1, 0⟩ q63
     have q89 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q46 q82) (Cash.Proof.node q87 q88)
     have q91 := @Cash.Proof.cLeaf ℝ q4 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q92 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (y i)) q91
     have q93 := @Cash.Proof.cLeaf ℝ q4 q26 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q94 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6) (Cash.Proof.leaf ⟨1, 0, 0⟩ q26)
     have q95 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (|y i|)) (Cash.Proof.normNeg _ _ _ q92 q93) q94
     have q96 := And.right (And.right (@Cash.Rules.abs_rule ℝ q4 (y i)))
     have q97 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q95 (And.left q96)
     have q98 := And.left (And.right (@Cash.Rules.abs_rule ℝ q4 (y i)))
     have q99 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (|y i|)) q92 (@Cash.Proof.ajs ℝ _ _ _)) q98
     have q100 := Cash.Proof.preR (y i) _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q6)
     have q101 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q100 rfl
     have q102 := Cash.Proof.preB (|y i|) _ _ _ 1 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
     have q103 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q102 rfl
     have q104 := Cash.Proof.mulR _ _ _ _ _ _ q101 q103 (@Cash.Proof.ajs ℝ _ _ _)
     have q105 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q24 rfl
     have q106 := Cash.Proof.preL (y i) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q6)
     have q107 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q106 rfl
     have q108 := Cash.Proof.mulR _ _ _ _ _ _ q105 q107 (@Cash.Proof.aj ℝ _ _ _)
     have q109 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q35) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |y i| 2 Cash.Proof.eps))
     have q110 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (y i) 1 q6) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q111 := Cash.Proof.both _ _ _ _ _ _ _ q109 q110 (@Cash.Proof.azr ℝ _ _)
     have q112 := Cash.Proof.hmul _ _ _ _ _ q97 q99 (Cash.Proof.mulL _ _ _ _ _ _ q108 q104 q111)
     have q113 := Cash.Proof.preR q3 _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q6)
     have q114 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q113 rfl
     have q115 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q102 rfl
     have q116 := Cash.Proof.mulR _ _ _ _ _ _ q114 q115 (@Cash.Proof.ajs ℝ _ _ _)
     have q117 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q112 (Cash.Proof.hmul _ _ _ _ _ q9 q15 q116) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
       (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
     have q118 := @Cash.Proof.aLeaf ℝ q4 q35 (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) rfl
     have q119 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 1⟩ q35) q82
     let q120 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 1 q6)
     let q121 := Cash.Proof.node q88 q120
     have q122 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q88 q120) (@Cash.Proof.aj ℝ q4 q87 q121)
     have q123 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ q35) q82) (Cash.Proof.node q87 q121)
     have q124 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q118 q119) q122 q123
     have q128 := fun (q1 : ¬(y i + x i) ^ 2 ≤ 2 * (q3 ^ 2 + x i ^ 2)) => have q80 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q79 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q90 := (Cash.Proof.hmul _ _ _ _ _ q80 (@Cash.Proof.hpos ℝ q4
       (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q83 q86 q89) :); have q125 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q90 q117 q124 :);
       have q126 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q50 q125 (@Cash.Proof.both ℝ _ _ _ _ _ _ q121 q121 (@Cash.Proof.both ℝ _ q46 _ _ q82 _ _ _ (@Cash.Proof.cLeaf ℝ _ q35 _ _ rfl)
       (@Cash.Proof.cLeaf ℝ _ q37 _ _ rfl) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.right0 ℝ _ q87 q121 _ _ q121 (@Cash.Proof.cLeaf ℝ _ q39 _ _ rfl) (@Cash.Proof.azl ℝ _ q121)) (@Cash.Proof.azl ℝ _ q121)) :);
       have q127 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q23 q126 (@Cash.Proof.both ℝ _ _ _ q88 q120 _ _ _ (@Cash.Proof.cLeaf ℝ _ q63 _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
       (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q127 :)
     exact Classical.byContradiction q128)
  rw [gau, gau, ← exp_add, exp_le_exp]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 _
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q5 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre π 1 Cash.Proof.eps))
   have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 π) q4 q5
   have q7 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q6 pi_pos
   have q8 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
   have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 a) q4 q8
   have q10 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q9 ha
   have q11 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre a 1 Cash.Proof.eps)
   have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL π _ _ _ 1 q11) rfl
   have q13 := @Cash.Proof.normAtom ℝ q3 (Nat.cast (Fintype.card ι))
   have q14 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q3 T.rad)
   have q15 := Cash.Proof.preB T.rad _ _ _ 1 1 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
   have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q15 rfl
   have q17 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre T.rad 2 Cash.Proof.eps)
   have q18 := Cash.Proof.preL (Nat.cast (Fintype.card ι)) _ _ _ 1 q17
   have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q18 rfl
   have q20 := Cash.Proof.normMul _ _ _ _ _ q13 (Cash.Proof.powDouble _ _ _ _ q14 q16) q19
   have q21 := Cash.Proof.normAdd _ _ _ _ _ q20 (@Cash.Proof.normAtom ℝ q3 (qf x)) (@Cash.Proof.ajs ℝ _ _ _)
   let q22 := Cash.Proof.pre (qf x) 1 Cash.Proof.eps
   have q23 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q22) rfl
   let q24 := Cash.Proof.pre (Nat.cast (Fintype.card ι)) 1 (Cash.Proof.pre T.rad 2 Cash.Proof.eps)
   have q25 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q24) (@Eq.refl Bool true)
   let q26 := Cash.Proof.leaf ⟨2, 0, 0⟩ q24
   have q27 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨2, 0, 0⟩ q22) q26
   have q28 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 2) q21 (Cash.Proof.mulR _ _ _ _ _ _ q23 q25 q27)
   let q29 := Cash.Proof.pre (qf (y + x)) 1 Cash.Proof.eps
   have q30 := @Cash.Proof.cLeaf ℝ q3 q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q31 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (qf (y + x))) q30
   have q32 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ q22) q26) (Cash.Proof.leaf ⟨0, 1, 0⟩ q29)
   have q33 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q28 q31 q32) h
   have q34 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q3 q29) rfl
   have q35 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q22) rfl
   have q36 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q24) (@Eq.refl Bool true)
   let q37 := Cash.Proof.leaf ⟨1, 0, 0⟩ q24
   have q38 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q22) q37
   have q39 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q22) q37) (Cash.Proof.leaf ⟨0, 1, 1⟩ q29)
   have q40 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q35 q36 q38) q34 q39
   have q41 := Cash.Proof.hmul _ _ _ _ _ q33 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) q40
   have q42 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q22)
   have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL π _ _ _ 1 q42) rfl
   have q44 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q24)
   have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL π _ _ _ 1 q44) (@Eq.refl Bool true)
   let q46 := Cash.Proof.pre π 1 (Cash.Proof.pre a 1 q24)
   have q47 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre π 1 (Cash.Proof.pre a 1 q22))) (Cash.Proof.leaf ⟨1, 0, 0⟩ q46)
   have q48 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q29)
   have q49 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (Cash.Proof.preL π _ _ _ 1 q48) (@Eq.refl Bool true)
   have q50 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q43 q45 q47) q49 (@Cash.Proof.ajs ℝ _ _ _)
   have q51 := Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q7 q10 q12) q41 q50
   have q52 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre π 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q53 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 π) q52
   have q54 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL π _ _ _ 1 q11) rfl
   have q55 := Cash.Proof.normMul _ _ _ _ _ q53 (@Cash.Proof.normAtom ℝ q3 a) q54
   have q56 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL π _ _ _ 1 q42) rfl
   have q57 := Cash.Proof.normMul _ _ _ _ _ q55 (@Cash.Proof.normAtom ℝ q3 (qf x)) q56
   have q58 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
   have q59 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 2) q58
   have q60 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre a 1 Cash.Proof.eps)
   have q61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q60 rfl
   have q62 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 a) q59 q61
   have q63 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (Cash.Proof.preL π _ _ _ 1 q11) rfl
   have q64 := Cash.Proof.normMul _ _ _ _ _ q53 (Eq.trans (@Cash.Rules.div_rule ℝ q3 a 2) q62) q63
   have q65 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (Cash.Proof.preL π _ _ _ 1 q48) rfl
   have q66 := Cash.Proof.normMul _ _ _ _ _ q64 (@Cash.Proof.normAtom ℝ q3 (qf (y + x))) q65
   have q67 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normMul ℝ _ _ _ _ q37 _ (@Cash.Proof.normMul ℝ _ _ a _ _ _ (@Cash.Proof.normAtom ℝ q3 π) (@Cash.Proof.normAtom ℝ q3 a) q12) q20 q45) q66 (@Cash.Proof.ajs ℝ _ _ _)
   have q68 := @Cash.Proof.cLeaf ℝ q3 q46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q69 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre π 1 (Cash.Proof.pre a 1 q29)) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q70 := Cash.Proof.both _ _ _ _ _ _ _ q69 q68 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q71 := Cash.Proof.normSub _ _ _ _ _ q57 (Cash.Proof.normNeg _ _ _ q67 q70) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q74 := fun (q1 : ¬-π * a * qf x ≤ B + -π * (a / 2) * qf (y + x)) => have q72 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q71 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q73 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q51 q72
     (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q69 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q68 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q73 :)
   exact Classical.byContradiction q74)

include T in
lemma summable_theta : Summable (fun g ↦ gau 1 (e g)) := by
  simpa using ((bounded T zero_lt_one).choose_spec 0).1

def P (e : G →+ (ι → ℝ)) (x : ι → ℝ) := ∑' g, gau 2 (x + e g)

lemma P_meas : Measurable (P e) := by
  unfold P gau qf; fun_prop

omit [Countable G] in
lemma P_period (x) (g) : P e (x + e g) = P e x := by
  unfold P
  simp_rw [add_assoc, ← map_add]
  exact (Equiv.addLeft g).tsum_eq (fun g ↦ gau 2 (x + e g))

include T

lemma P_bound : ∃ C, ∀ x, ‖P e x‖ ≤ C := by
  obtain ⟨C,h⟩ := bounded T (show 0 < 2 by norm_num)
  refine ⟨C, fun x ↦ ?_⟩
  rw [P, Real.norm_of_nonneg (tsum_nonneg (fun _ ↦ (gau_pos _ _).le))]
  exact (h x).2

lemma P_energy :
    (∫ x in T.base, ‖(P e x : ℂ)‖^2) = (1/2 : ℝ)^Fintype.card ι * theta e := by
  simp_rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  obtain ⟨C,hC⟩ := P_bound T
  have hi : Integrable (fun x ↦ P e x * gau 2 x) :=
    (int_gau (by norm_num)).bdd_mul P_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall hC)
  calc
    _ = ∫ x, P e x * gau 2 x := by
        rw [← T.integral_period hi]
        simp_rw [pow_two, P_period, tsum_mul_left]
        rfl
    _ = ∑' g, ∫ x, gau 2 (x + e g) * gau 2 x := by
        simp_rw [P, ← tsum_mul_right]
        symm
        apply integral_tsum_of_summable_integral_norm
        · intro g
          simp_rw [gau_corr]
          exact ((int_gau (by norm_num)).comp_add_right _).mul_const _
        · simp_rw [norm_mul, Real.norm_of_nonneg (gau_pos ..).le, integral_corr]
          exact (summable_theta T).mul_left _
    _ = _ := by simp_rw [integral_corr, tsum_mul_left]; rfl

lemma wave_P (y : ι → ℝ) (hy : ∀ g, wave y (e g) = 1) :
    ‖∫ x in T.base, (P e x : ℂ) * conj (wave y x)‖^2 =
      (1/2 : ℝ)^Fintype.card ι * gau 1 y := by
  have hi : Integrable (fun x ↦ (gau 2 x : ℂ) * conj (wave y x)) :=
    (int_gau (by norm_num)).ofReal.mul_bdd (wave_cont y).star.aestronglyMeasurable
      (c := 1) (Filter.Eventually.of_forall fun x ↦ by simp [wave_norm])
  rw [← wave_gau, ← T.integral_period hi]
  simp_rw [wave_shift, hy, mul_one, tsum_mul_right, P, Complex.ofReal_tsum]

lemma wave_zero (y : ι → ℝ) (hy : ∀ g, wave y (e g) = 1) (hne : y ≠ 0) :
    (∫ x in T.base, wave y x) = 0 := by
  obtain ⟨z,hz⟩ := wave_half hne
  have hi : IntegrableOn (wave y) T.base :=
    (integrableOn_const (C := (1:ℝ)) T.vol_lt_top.ne).mono'
      (wave_cont y).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ (wave_norm y x).le)
  have h := HR.Tiling.integral_shift_invariant e T hi
    (fun x g ↦ by rw [wave_shift, hy, mul_one]) z
  simp_rw [wave_shift, hz, mul_neg_one, integral_neg] at h
  exact neg_eq_self.mp h

/-- One direction of Poisson summation for a lattice; apply also with the
dual lattice for equality. -/
theorem poisson_ge {I : Type*} (y : I → ι → ℝ) (hy : Function.Injective y)
    (pairing : ∀ i g, ∃ n : ℤ, y i ⬝ᵥ e g = n) :
    ∑' i, gau 1 (y i) ≤ exp v * theta e := by
  classical
  have hp (i g) : wave (y i) (e g) = 1 := wave_integer (pairing i g)
  have ho (i j) : (∫ x in T.base, wave (y j) x * conj (wave (y i) x)) =
      if i = j then (exp v : ℂ) else 0 := by
    simp_rw [wave_sub]
    split
    · subst j
      simp [wave, T.vol_real]
    · rename_i h
      exact wave_zero T _ (fun g ↦ by rw [← wave_sub, hp, hp]; simp)
        (sub_ne_zero.mpr (fun he ↦ h (hy he.symm)))
  have : IsFiniteMeasure (volume.restrict T.base) := ⟨by simpa using T.vol_lt_top⟩
  obtain ⟨C,hC⟩ := P_bound T
  have h := bessel (exp_pos v) (fun i ↦ wave (y i))
    (fun i ↦ .of_bound (wave_cont _).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun _ ↦ (wave_norm ..).le)) ho
    (fun x ↦ (P e x : ℂ)) (.of_bound P_meas.complex_ofReal.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x ↦ by rw [Complex.norm_real]; exact hC x))
  simp_rw [fun i ↦ wave_P T _ (hp i), tsum_mul_left, P_energy T] at h
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 _
   let q2 := ∑' (i : I), gau 1 (y i)
   let q3 := theta e
   let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q5 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre q3 1 Cash.Proof.eps)
   have q6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (rexp v) _ _ _ 1 q5) rfl
   have q7 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp v)) (@Cash.Proof.normAtom ℝ q4 q3) q6
   have q8 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (rexp v) 1 (Cash.Proof.pre q3 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q9 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (rexp v) 1 (Cash.Proof.pre q3 1 Cash.Proof.eps)))
   have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) (Cash.Proof.normNeg _ _ _ q7 q8) q9
   have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q15 := fun (q12 : @LT.lt ℝ _ 0 ((1 / 2) ^ Fintype.card ι)) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
     (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q12
   have q17 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q18 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q4 2) q17
   have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q20 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) q18 q19
   have q21 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q22 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q4 1 2) q20) q21
   have q23 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps)
   have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q22 q23
   have q26 := fun (q16 : @LE.le ℝ _ (1 / 2) 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q24 q16
   have q27 := @Cash.Rules.powFacts ℝ q4 (1 / 2) (Fintype.card ι)
   have q29 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) q19
   have q30 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q32 := fun (q28 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.ge (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 1 } Cash.Proof.eps)) => have q31 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q28 q29 q30 :);
     (Cash.Proof.hfalse q31 :)
   have q33 := Or.resolve_right (Or.imp q15 q26 (And.left (And.right q27))) q32
   let q34 : ℝ := Cash.Proof.pre ((1 / 2) ^ Fintype.card ι) 1 Cash.Proof.eps
   have q35 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q34)
   have q36 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL (rexp v) _ _ _ 1 q35) (@Eq.refl Bool true)
   have q37 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q34)
   have q38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q37 (@Eq.refl Bool true)
   let q39 := Cash.Proof.pre q2 1 q34
   let q40 := Cash.Proof.pre q3 1 q34
   have q41 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q39) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (rexp v) 1 q40))
   have q43 := @Cash.Proof.preR ℝ _ q3 q34 Cash.Proof.eps q34 1 (@Cash.Proof.epsR ℝ q4 q34)
   have q44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q43 (@Eq.refl Bool true)
   have q45 := @Cash.Proof.normAtom ℝ q4 ((1 / 2) ^ Fintype.card ι)
   have q46 := Cash.Proof.normMul _ _ _ _ _ q45 (@Cash.Proof.normAtom ℝ q4 q3) q44
   have q47 := @Cash.Proof.preL ℝ _ (rexp v) Cash.Proof.eps q40 q40 1 (@Cash.Proof.epsL ℝ q4 q40)
   have q48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q47 (@Eq.refl Bool true)
   have q49 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp v)) q46 q48
   have q50 := @Cash.Proof.cLeaf ℝ q4 q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q51 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q34)
   have q52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q51 (@Eq.refl Bool true)
   have q53 := Cash.Proof.normMul _ _ _ _ _ q45 (@Cash.Proof.normAtom ℝ q4 q2) q52
   have q54 := Cash.Proof.normSub _ _ _ _ _ q49 (Cash.Proof.normNeg _ _ _ q53 q50) (@Cash.Proof.aj ℝ _ _ _)
   have q55 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q54 h
   have q57 := fun (q1 : ¬q2 ≤ rexp v * q3) => have q11 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q10 (Cash.Proof.negLE _ _ _ q1) :); have q42 := (Cash.Proof.hmul _ _ _ _ _ q11 q33 (Cash.Proof.mulL _ _ _ _ _ _ q38 q36 q41) :);
     have q56 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q42 q55 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) q50 (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q56 :)
   exact Classical.byContradiction q57)

end OAI.NumberTheory.RankCircuits.Zeta
