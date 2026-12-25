-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Apex.Prism.Scale
public import OAI.NumberTheory.EllipticRank.Apex.ACT.Knot

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set

variable {ι : Type} [Fintype ι] {A : Problem ι}

open OAI.NumberTheory.RankCircuits Spectrum
open scoped Pointwise

variable {S : Scene} {a : Chart S ι} {T : Tint}

namespace Laser

/-- With positive weight this compares bin centers to the target `χ(p)/w`:
closer is better. -/
def ray (i : T.Bin) (w : ℝ) (χ : Face ι) (p : Space ι) :=
  2*T.c i*χ (mom ι p) - (T.c i)^2*w

/-- Prepend a score level to select the bin. -/
def score {γ : Type} (i : T.Bin) (w : ℝ) (χ : Face ι) (X : Spot ι γ)
    (p : Space ι) : Tone :=
  (ray i w χ p, X.s (u i p), X.t (u i p))

lemma score_cont {γ : Type} {X : Spot ι γ} (i : T.Bin) (w : ℝ) (χ : Face ι) (h : X.Good) :
    Continuous (score i w χ X) := by
  exact (show Continuous (ray i w χ) by unfold ray; fun_prop).prodMk
    ((h.cs.comp (continuous_u i)).prodMk (h.ct.comp (continuous_u i)))

variable {i j k : T.Bin} {p q : Space ι} {χ : Face ι}

lemma ray_add (i : T.Bin) (χ : Face ι) (p q) :
    ray i T.w χ p + ray i 1 χ q = ray i (T.w+1) χ (p+q) := by
  simp [ray]
  ring

lemma ray_select (g : T.Good) {w : ℝ} (hw : 0 < w)
    (hx : |χ (u i p) - w| ≤ w*T.h/2) (ne : i ≠ k) :
    ray k w χ p < ray i w χ p := by
  let x := χ (mom ι p)/w
  have repr (j : T.Bin) : ray j w χ p = tangent (T.c j) x * w := by
    unfold ray tangent x
    field_simp
  rw [repr,repr]
  refine mul_lt_mul_of_pos_right (tangent_lt ?_) hw
  refine lt_of_le_of_lt ?_ (g.gap ne)
  have e : |χ (u i p)/w - 1| ≤ T.h/2 := by (set_option backward.isDefEq.respectTransparency false in
                                            rename_i qi1
                                            let q2 := DFunLike.coe χ (u i p)
                                            let q3 := q2 / w - 1
                                            let q4 := |q3|
                                            have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                            let q7 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                            let q8 := |q3|
                                            let q9 := Cash.Proof.pre w⁻¹ 1 Cash.Proof.eps
                                            have q10 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q9)
                                            have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q10 rfl
                                            have q12 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q2) (@Cash.Proof.normAtom ℝ q7 (w⁻¹)) q11
                                            have q13 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q7) q13
                                            have q15 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q7 q2 w) q12) q14 (@Cash.Proof.ajs ℝ _ _ _)
                                            let q16 := Cash.Proof.pre q4 1 Cash.Proof.eps
                                            have q17 := @Cash.Proof.cLeaf ℝ q7 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q4) q17
                                            let q19 := Cash.Proof.pre q2 1 q9
                                            let q20 := Cash.Proof.leaf ⟨1, 0, 0⟩ q19
                                            let q21 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q20
                                            let q22 := Cash.Proof.leaf ⟨0, 1, 0⟩ q16
                                            have q23 := Cash.Proof.normSub _ _ _ _ _ q15 q18 (@Cash.Proof.aj ℝ q7 q21 q22)
                                            have q25 := fun (q6 : q8 = q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q23 q6
                                            have q27 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have q28 := @Cash.Proof.cLeaf ℝ q7 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            let q29 := Cash.Proof.leaf ⟨0, 1, 0⟩ q19
                                            have q30 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q20 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q29 Cash.Proof.z Cash.Proof.z Cash.Proof.z q27 q28
                                              (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                            let q31 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q29
                                            have q32 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q15 q30) q18 (@Cash.Proof.aj ℝ q7 q31 q22)
                                            have q34 := fun (q26 : q8 = -q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q32 q26
                                            have q35 := And.right (And.right (@Cash.Rules.abs_rule ℝ q7 q3))
                                            let q37 := |q2 - w|
                                            let q38 := Cash.Proof.pre w 1 Cash.Proof.eps
                                            have q39 := @Cash.Proof.cLeaf ℝ q7 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q40 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 w) q39
                                            have q41 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q2) q40 (@Cash.Proof.ajs ℝ _ _ _)
                                            have q42 := @Cash.Proof.cLeaf ℝ q7 q38 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            let q43 := Cash.Proof.pre q2 1 Cash.Proof.eps
                                            have q44 := @Cash.Proof.cLeaf ℝ q7 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q45 := Cash.Proof.both _ _ _ _ _ _ _ q42 q44 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                            have q46 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q37) (Cash.Proof.normNeg _ _ _ q41 q45) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                            have q47 := And.left (And.right (@Cash.Rules.abs_rule ℝ q7 (q2 - w)))
                                            have q48 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q46 q47
                                            have q50 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q7) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                            have q51 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9)
                                            have q52 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (w⁻¹)) q50 q51
                                            have q54 := fun (q49 : 0 < w⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q52 q49
                                            let q56 := Cash.Proof.leaf ⟨0, 1, 0⟩ q38
                                            have q57 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q7) q40 (@Cash.Proof.azl ℝ q7 q56)
                                            have q59 := fun (q55 : w ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q57 q55
                                            have q60 := And.right (And.right (@Cash.Rules.inv_rule ℝ q7 w))
                                            have q62 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q7) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                            have q63 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q38)
                                            have q64 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 w) q62 q63
                                            have q65 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q64 hw
                                            have q67 := fun (q61 : Cash.Proof.Holds Cash.Proof.Kind.ge q56) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q61 q65 q42)
                                            have q68 := Or.resolve_right (Or.imp q54 q59 (And.left q60)) q67
                                            have q69 := Cash.Proof.preL w _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q9)
                                            have q70 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q69 rfl
                                            have q71 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q10 rfl
                                            have q72 := Cash.Proof.preL q37 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q9)
                                            have q73 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q72 rfl
                                            let q74 := Cash.Proof.pre q37 1 q9
                                            let q75 := Cash.Proof.leaf ⟨1, 0, 0⟩ q74
                                            have q76 := Cash.Proof.mulL _ _ _ _ _ _ q71 q73 (@Cash.Proof.aj ℝ q7 q29 q75)
                                            let q77 := Cash.Proof.pre w 1 q9
                                            let q78 := Cash.Proof.leaf ⟨1, 0, 0⟩ q77
                                            have q79 := @Cash.Proof.ajs ℝ q7 q78 (Cash.Proof.node q29 q75)
                                            have q80 := Cash.Proof.hmul _ _ _ _ _ q48 q68 (Cash.Proof.mulL _ _ _ _ _ _ q70 q76 q79)
                                            have q81 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                            have q82 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q7 2) q81
                                            let q83 := Cash.Proof.pre T.h 1 Cash.Proof.eps
                                            have q84 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q7 q83) rfl
                                            have q85 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 T.h) q82 q84
                                            have q86 := @Cash.Proof.cLeaf ℝ q7 q83 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                            have q87 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q7 T.h 2) q85) q86
                                            have q88 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q4) q87 (@Cash.Proof.aj ℝ _ _ _)
                                            have q92 := fun (q90 : w = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q57 q90
                                            have q94 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 w) (@Cash.Proof.normAtom ℝ q7 (w⁻¹)) q70
                                            have q95 := @Cash.Proof.cLeaf ℝ q7 q77 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            let q96 := Cash.Proof.leaf ⟨0, 1, 0⟩ q77
                                            have q97 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q96
                                            have q98 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q7) (Cash.Proof.normNeg _ _ _ q94 q95) q97
                                            have q100 := fun (q93 : w * w⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q98 q93
                                            have q103 := fun (q101 : Cash.Proof.Holds Cash.Proof.Kind.eq q56) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q101 q65 q42)
                                            have q104 := Or.resolve_left (Or.imp q92 q100 (And.right (And.right q60))) q103
                                            have q105 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q16) (@Eq.refl Bool true)
                                            have q106 := Cash.Proof.preR q4 _ _ _ 1 (@Cash.Proof.epsR ℝ q7 q77)
                                            have q107 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q106 rfl
                                            let q108 := Cash.Proof.leaf ⟨1, 0, 0⟩ q16
                                            let q109 := Cash.Proof.pre q4 1 q77
                                            let q110 := Cash.Proof.leaf ⟨0, 1, 0⟩ q109
                                            have q111 := Cash.Proof.mulL _ _ _ _ _ _ q105 q107 (@Cash.Proof.aj ℝ q7 q108 q110)
                                            have q112 := @Cash.Proof.aLeaf ℝ q7 q16 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                            have q113 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.leaf ⟨0, 1, 1⟩ q83) q110
                                            let q114 := Cash.Proof.node q110 (Cash.Proof.leaf ⟨0, 1, 1⟩ q83)
                                            have q115 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨2, 0, 0⟩ q16) q114
                                            have q118 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsL ℝ q7 q83) rfl
                                            have q119 := @Cash.Proof.aj ℝ q7 q108 (Cash.Proof.leaf ⟨0, 1, 1⟩ q83)
                                            have q120 := Cash.Proof.preR T.h _ _ _ 1 (@Cash.Proof.epsR ℝ q7 q77)
                                            have q121 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) q120 rfl
                                            let q122 := Cash.Proof.pre T.h 1 q77
                                            let q123 := Cash.Proof.leaf ⟨1, 0, 1⟩ q122
                                            have q124 := Cash.Proof.mulR _ _ _ _ _ _ q107 q121 (@Cash.Proof.ajs ℝ q7 q110 q123)
                                            have q125 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q108 q123) q114
                                            have q126 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q108 q123) q113 q125
                                            have q127 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q105 q118 q119) q124 q126
                                            have q128 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q16) (@Eq.refl Bool true)
                                            have q129 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q122) (@Eq.refl Bool true)
                                            let q130 := Cash.Proof.leaf ⟨0, 1, 1⟩ q122
                                            have q131 := Cash.Proof.mulL _ _ _ _ _ _ q128 q129 (@Cash.Proof.aj ℝ q7 q22 q130)
                                            have q132 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q109) (@Eq.refl Bool true)
                                            have q133 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q7 q83) rfl
                                            let q134 := Cash.Proof.leaf ⟨1, 0, 0⟩ q109
                                            let q135 := Cash.Proof.leaf ⟨1, 0, 1⟩ q83
                                            have q136 := Cash.Proof.mulL _ _ _ _ _ _ q132 q133 (@Cash.Proof.aj ℝ q7 q134 q135)
                                            have q137 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q22 q130) (Cash.Proof.node q134 q135)
                                            have q138 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q104 q127) (Cash.Proof.mulL _ _ _ _ _ _ q131 q136 q137)
                                            have q139 := Cash.Proof.preR T.h _ _ _ 1 (@Cash.Proof.epsR ℝ q7 q38)
                                            have q140 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q139 rfl
                                            have q141 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 w) (@Cash.Proof.normAtom ℝ q7 T.h) q140
                                            let q142 := Cash.Proof.pre T.h 1 q38
                                            have q143 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q7 q142) rfl
                                            have q144 := Eq.trans (@Cash.Rules.div_rule ℝ q7 (w * T.h) 2) (Cash.Proof.normMul _ _ _ _ _ q141 q82 q143)
                                            let q145 := Cash.Proof.pre q37 1 Cash.Proof.eps
                                            have q146 := @Cash.Proof.cLeaf ℝ q7 q145 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q147 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q37) q146
                                            have q148 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 1⟩ q142) (Cash.Proof.leaf ⟨0, 1, 0⟩ q145)
                                            have q149 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q144 q147 q148) hx
                                            have q150 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q142) rfl
                                            have q151 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q7 q145) (@Eq.refl Bool true)
                                            have q152 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q142) (Cash.Proof.leaf ⟨0, 2, 0⟩ q145)
                                            have q153 := Cash.Proof.hmul _ _ _ _ _ q149 (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q150 q151 q152)
                                            have q154 := Cash.Proof.preR w _ _ _ 1 (@Cash.Proof.epsR ℝ q7 q9)
                                            have q155 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR T.h _ _ _ 1 q154) rfl
                                            have q156 := Cash.Proof.preR q37 _ _ _ 1 (@Cash.Proof.epsR ℝ q7 q9)
                                            have q157 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q156 rfl
                                            have q158 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q122) (Cash.Proof.leaf ⟨0, 2, 0⟩ q74)
                                            have q159 := Cash.Proof.hmul _ Cash.Proof.Kind.ge _ _ _ q68 q153 (Cash.Proof.mulR _ _ _ _ _ _ q155 q157 q158)
                                            have q160 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q74) (@Eq.refl Bool true)
                                            have q161 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q7 q122) rfl
                                            let q162 := Cash.Proof.leaf ⟨0, 1, 0⟩ q74
                                            have q163 := Cash.Proof.mulL _ _ _ _ _ _ q160 q161 (@Cash.Proof.aj ℝ q7 q162 q123)
                                            have q164 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q159 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) q163
                                            have q165 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q164 q104 (@Cash.Proof.right0 ℝ _ _ q96 _ _ _ (@Cash.Proof.left0 ℝ _ q162 q123 _ _ _ (@Cash.Proof.ajs ℝ _ q162 _)
                                              (@Cash.Proof.aj ℝ _ _ q123)) (@Cash.Proof.aj ℝ _ _ q96))
                                            have q166 := @Cash.Proof.cLeaf ℝ q7 q122 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                            have q167 := @Cash.Proof.left1 ℝ _ q22 q130 q123 Cash.Proof.z q22 q166 (@Cash.Proof.azr ℝ q7 q22)
                                            let q168 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q162
                                            have q169 := Cash.Proof.right1 _ _ _ _ _ q167 (@Cash.Proof.aj ℝ q7 q168 q22)
                                            let q170 := Cash.Proof.node q135 q96
                                            have q171 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q135 q96) (@Cash.Proof.aj ℝ q7 q134 q170)
                                            have q172 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q168 q22) (Cash.Proof.node q134 q170)
                                            have q173 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q138 q165 (Cash.Proof.both _ _ _ _ _ _ _ q169 q171 q172)
                                            have q174 := @Cash.Proof.ajs ℝ q7 q29 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                            have q175 := @Cash.Proof.cLeaf ℝ q7 q74 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q176 := @Cash.Proof.both ℝ _ q29 q75 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q162 q31 Cash.Proof.z q31 q174 q175 (@Cash.Proof.azr ℝ q7 q31)
                                            have q177 := @Cash.Proof.aLeaf ℝ q7 q16 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have q178 := @Cash.Proof.both ℝ _ (Cash.Proof.node q29 q75) (Cash.Proof.leaf ⟨2, 0, 0⟩ q16) q168 q22 q31 q108 (Cash.Proof.node q31 q108) q176 q177 (@Cash.Proof.aj ℝ q7 q31 q108)
                                            have q179 := @Cash.Proof.cLeaf ℝ q7 q109 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have q180 := @Cash.Proof.cLeaf ℝ q7 q83 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                            have q181 := Cash.Proof.both _ _ _ _ _ _ _ q180 q95 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                            have q182 := @Cash.Proof.both ℝ _ q110 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ q83) q78) q134 q170 Cash.Proof.z Cash.Proof.z Cash.Proof.z q179 q181 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                            have q183 := Cash.Proof.both _ _ _ _ _ _ _ q178 q182 (@Cash.Proof.azr ℝ q7 (Cash.Proof.node q31 q108))
                                            have q185 := @Cash.Proof.cLeaf ℝ q7 q16 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have q186 := Cash.Proof.both _ _ _ _ _ _ _ q30 q185 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                            have q190 := @Cash.Proof.cLeaf ℝ q7 q43 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have q191 := Cash.Proof.both _ _ _ _ _ _ _ q39 q190 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                            have q192 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normNeg _ _ _ q41 q45) q191
                                            let q193 := Cash.Proof.leaf ⟨1, 0, 0⟩ q145
                                            let q194 := Cash.Proof.leaf ⟨1, 0, 0⟩ q43
                                            have q195 := @Cash.Proof.aj ℝ q7 q56 (Cash.Proof.node q194 q193)
                                            have q196 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q7 q193 q194) q195
                                            have q197 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q37) q192 q196
                                            have q198 := And.right (And.right (@Cash.Rules.abs_rule ℝ q7 (q2 - w)))
                                            have q199 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q197 (And.left q198)
                                            have q200 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q69 rfl
                                            have q201 := Cash.Proof.mulL _ _ _ _ _ _ q200 (@Cash.Proof.mulL ℝ _ q194 q193 _ q20 q75 _ q11 q73 (@Cash.Proof.aj ℝ _ q20 q75)) (@Cash.Proof.ajs ℝ _ q96 _)
                                            have q203 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                            have q204 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q77) rfl
                                            have q205 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q78
                                            have q206 := Cash.Proof.heqMul _ _ _ q104 (Cash.Proof.mulL _ _ _ _ _ _ q203 q204 q205)
                                            have q207 := @Cash.Proof.ajs ℝ q7 q162 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                            let q208 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q162
                                            have q209 := Cash.Proof.left0 _ _ _ _ _ q207 (@Cash.Proof.aj ℝ q7 q208 q123)
                                            have q210 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q208 q123) q78
                                            have q211 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q164 q206 (Cash.Proof.right0 _ _ _ _ _ q209 q210)
                                            have q212 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q138 q211 (@Cash.Proof.both ℝ _ _ _ _ q78 _ _ _ (@Cash.Proof.right1 ℝ _ q208 q123 _ q22 _ q167 (@Cash.Proof.aj ℝ _ q208 q22))
                                              (@Cash.Proof.left1 ℝ _ q134 q135 q78 _ _ (@Cash.Proof.aj ℝ _ q135 q78) (@Cash.Proof.aj ℝ _ q134 _)) (@Cash.Proof.aj ℝ _ _ _))
                                            have q213 := @Cash.Proof.ajs ℝ q7 q20 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                            have q214 := @Cash.Proof.both ℝ _ q20 q75 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q162 q21 Cash.Proof.z q21 q213 q175 (@Cash.Proof.azr ℝ q7 q21)
                                            have q215 := @Cash.Proof.both ℝ _ (Cash.Proof.node q20 q75) (Cash.Proof.leaf ⟨2, 0, 0⟩ q16) q208 q22 q21 q108 (Cash.Proof.node q21 q108) q214 q177 (@Cash.Proof.aj ℝ q7 q21 q108)
                                            have q216 := @Cash.Proof.cLeaf ℝ q7 q77 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have q217 := Cash.Proof.both _ _ _ _ _ _ _ q180 q216 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                            have q218 := @Cash.Proof.both ℝ _ q110 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ q83) q96) q134 (Cash.Proof.node q135 q78) Cash.Proof.z Cash.Proof.z Cash.Proof.z q179 q217
                                              (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                            have q219 := Cash.Proof.both _ _ _ _ _ _ _ q215 q218 (@Cash.Proof.azr ℝ q7 (Cash.Proof.node q21 q108))
                                            have q221 := @Cash.Proof.cLeaf ℝ q7 q19 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have q222 := Cash.Proof.both _ _ _ _ _ _ _ q13 q221 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                            have q223 := Cash.Proof.both _ _ _ _ _ _ _ q222 q185 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                            have q225 := fun (q1 : ¬q4 ≤ T.h / 2) => have q89 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q88 (Cash.Proof.negLE _ _ _ q1) :); have q116 := (Cash.Proof.hadd _ _ _ _ _ q89
                                              (Cash.Proof.heqMul _ _ _ q104 q111) (Cash.Proof.both _ _ _ _ _ _ _ q112 q113 q115) :); have q117 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q80 q116
                                              (@Cash.Proof.both ℝ _ _ q78 _ q114 _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.right1 ℝ _ q110 _ q78 _ _ (@Cash.Proof.ajs ℝ _ q78 _) (@Cash.Proof.aj ℝ _ q110 _)) (@Cash.Proof.aj ℝ _ _ _)) :);
                                              have q184 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q117 q173 q183 :); have q188 := (fun (q36 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q21 q22)) =>
                                              have q187 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q36 q184 q186 :); (Cash.Proof.hfalse q187 :) :); have q189 := (Or.resolve_left (Or.imp q25 q34 (And.right q35)) q188 :);
                                              have q202 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q199 q68 q201) q116 (@Cash.Proof.both ℝ _ _ q96 _ q114 _ _ _ (@Cash.Proof.aj ℝ _ _ _)
                                              (@Cash.Proof.right1 ℝ _ q110 _ q96 _ _ (@Cash.Proof.ajs ℝ _ q96 _) (@Cash.Proof.aj ℝ _ q110 _)) (@Cash.Proof.aj ℝ _ _ _)) :);
                                              have q220 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q202 q212 q219 :); have q224 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q189 q220 q223 :);
                                              (Cash.Proof.hfalse q224 :)
                                            exact Classical.byContradiction q225)
  have xt : x - T.c i = T.c i * (χ (u i p)/w - 1) := by
    unfold x
    conv_lhs => rw [← c_u i p,map_smul,smul_eq_mul]
    ring
  rw [xt,abs_mul,abs_of_pos (T.c_pos i)]
  calc
    _ ≤ 2 * (T.c i * (T.h/2)) := by have := T.c_pos i; gcongr
    _ ≤ _ := by (set_option backward.isDefEq.respectTransparency false in
                 have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                 have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 18)
                 have q10 := fun (q1 : ¬2 * (Tint.c T i * (T.h / 2)) ≤ Tint.c T i * (1 + 20 * T.q) * T.h) => have q4 : (0 : ℝ) < T.h := ((And.left (Tint.Good.tiny g)) :); have q5 : (T.h : ℝ) ≤ T.q := ((And.left (And.right
                   (Tint.Good.tiny g))) :); have q6 : (0 : ℝ) < (Tint.c T i) := ((Tint.c_pos T i) :); have q7 : (0 : ℝ) < T.h := ((And.left (Tint.Good.tiny g)) :);
                   have q8 : ((Tint.c T i * (1 + 20 * T.q) * T.h) : ℝ) < (2 * (Tint.c T i * (T.h / 2))) := ((not_le.mp q1) :);
                   (lt_irrefl _ (by linear_combination (mul_pos (add_pos_of_pos_of_nonneg (sub_pos.mpr q4) (sub_nonneg.mpr q5)) (mul_pos (sub_pos.mpr q6) (sub_pos.mpr q7))) + (1 / 20) * q8 : (0 : ℝ) < 0) :)
                 exact Classical.byContradiction q10)

variable {G : Grouping A} {X : Spot ι G.X} {Y : Spot ι G.Y}
variable {Z : Spot ι G.Z} {a₁ a₂ : ℝ}

/-- Selection of a common bin by the prepended score. Compare with using
bin `k` everywhere; in the zero-weight case X already has bin `k` by
rigidity, so we don't need a separate comparison on X. -/
lemma trace (g : T.Good)
    (gx : Facet.GoodX G T χ a₁ X) (gy : Facet.GoodY G T χ a₂ Y)
    (gz : Facet.GoodZ G T Z)
    (hx : u i p ∈ X.D) (hy : u j q ∈ Y.D) (hz : u k (p+q) ∈ Z.D)
    (h : ray i T.w χ p + ray j 1 χ q ≤ ray k (T.w+1) χ (p+q)) :
    i = k ∧ j = k := by
  rw [← ray_add] at h
  have y (ne : j ≠ k) := ray_select g zero_lt_one
    (by simpa using gy.aim _ hy : |χ (u j q)-1| ≤ 1*T.h/2) ne
  have y' : ray k 1 χ q ≤ ray j 1 χ q := by
    by_cases e : j = k
    · exact le_of_eq (by rw [e])
    · exact (y e).le
  have x : i = k := by
    rcases g.w_nonneg.eq_or_lt with w | w
    · exact g.rigid (gx.rig w.symm _ hx) (gy.shell _ hy) (gz.rig w.symm _ hz)
        (by rw [fst_u,fst_u,fst_u]; rfl) w.symm
    · by_contra ne
      exact h.not_gt (add_lt_add_of_lt_of_le (ray_select g w (gx.aim w _ hx) ne) y')
  refine ⟨x,?_⟩
  rw [x,add_le_add_iff_left] at h
  by_contra ne
  exact h.not_gt (y ne)

end Laser
end OAI.NumberTheory.EllipticRank.Apex
