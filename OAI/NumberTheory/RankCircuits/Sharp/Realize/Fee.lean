-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Realize.Debit
public import OAI.NumberTheory.RankCircuits.Sharp.Realize.Barrier

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open DeskTheory Encoder Spectrum NumberField
open Flow (Test Read)

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [IsGalois ℚ K]
    {S : Scene} {T : Tripods S} {P : Setup F S} {α β : Type}

open Real

namespace Barrier

def length (t : ℝ) := √(t^2 + 1)

/-- Tilt fee at slope t. -/
def fee (t : ℝ) := (1 + t / length t)/2

variable {t d : ℝ}

lemma shorter (t : ℝ) : |t| < length t := by unfold length; (set_option backward.isDefEq.respectTransparency false in
                                                             let q2 := t ^ 2 + 1
                                                             let q3 := √q2
                                                             let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                             let q5 := Cash.Proof.pre t 1 Cash.Proof.eps
                                                             have q6 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             let q8 := Cash.Proof.leaf ⟨1, 0, 0⟩ q5
                                                             let q10 := Cash.Proof.pre |t| 1 Cash.Proof.eps
                                                             have q11 := @Cash.Proof.cLeaf ℝ q4 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (|t|)) q11
                                                             let q13 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
                                                             have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 t) q12 (@Cash.Proof.aj ℝ q4 q8 q13)
                                                             have q16 := fun (q9 : |t| = t) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q14 q9
                                                             have q19 := fun (q17 : |t| = -t) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ q13 _ (@Cash.Proof.normNeg ℝ _ t q8 _
                                                               (@Cash.Proof.normAtom ℝ q4 t) q6) q12 (@Cash.Proof.aj ℝ _ _ q13)) q17
                                                             have q20 := And.right (And.right (@Cash.Rules.abs_rule ℝ q4 t))
                                                             let q22 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                                             have q23 := @Cash.Proof.cLeaf ℝ q4 q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q24 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q3) q23
                                                             have q25 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q10) (Cash.Proof.leaf ⟨0, 1, 0⟩ q22)
                                                             have q26 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (|t|)) q24 q25
                                                             have q30 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q4 t)
                                                             have q31 := Cash.Proof.preB t _ _ _ 1 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                             have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q31 rfl
                                                             let q33 := Cash.Proof.pre t 2 Cash.Proof.eps
                                                             have q34 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q33) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                             have q35 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q30 q32) (@Cash.Proof.normOne ℝ q4) q34
                                                             have q36 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q37 := @Cash.Proof.cLeaf ℝ q4 q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q38 := Cash.Proof.both _ _ _ _ _ _ _ q36 q37 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                             have q39 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) (Cash.Proof.normNeg _ _ _ q35 q38) (@Cash.Proof.azl ℝ _ _)
                                                             have q41 := fun (q29 : q2 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q39 q29
                                                             have q44 := fun (q42 : 0 < q3) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q3) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                               (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q42
                                                             have q45 := And.right (And.right (And.right (Cash.Rules.realSqrt q2)))
                                                             let q47 := Cash.Proof.leaf ⟨0, 1, 0⟩ q33
                                                             let q48 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q47
                                                             have q49 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                             have q50 := @Cash.Proof.cLeaf ℝ q4 q33 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                             have q51 := Cash.Proof.both _ _ _ _ _ _ _ q49 q50 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                             have q53 := fun (q46 : Cash.Proof.Holds Cash.Proof.Kind.ge q48) => have q52 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q46 (@Cash.Proof.hadd ℝ _ _ _ _ _ _
                                                               (@Cash.Proof.hpos ℝ _ _ rfl) (@Cash.Proof.hsq ℝ _ q8 _ q32) (@Cash.Proof.aj ℝ _ _ _)) q51 :); (Cash.Proof.hfalse q52 :)
                                                             have q54 := Or.resolve_left (Or.imp q41 q44 (And.right q45)) q53
                                                             have q56 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                             have q57 := @Cash.Proof.cLeaf ℝ q4 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                             have q58 := Cash.Proof.both _ _ _ _ _ _ _ q56 q57 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                             have q62 := Cash.Proof.preR (|t|) _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q5)
                                                             have q63 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q62 rfl
                                                             have q64 := Cash.Proof.mulR _ _ _ _ _ _ q32 q63 (@Cash.Proof.aj ℝ _ _ _)
                                                             have q65 := Cash.Proof.preL (|t|) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q5)
                                                             have q66 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q65 rfl
                                                             have q67 := Cash.Proof.preB (|t|) _ _ _ 1 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                             have q68 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q67 rfl
                                                             have q69 := Cash.Proof.mulR _ _ _ _ _ _ q66 q68 (@Cash.Proof.ajs ℝ _ _ _)
                                                             have q70 := Cash.Proof.mulL _ _ _ _ _ _ q64 q69 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _))
                                                             have q71 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q4 q3)
                                                             have q72 := Cash.Proof.preB q3 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                             have q73 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q72 (@Eq.refl Bool true)
                                                             let q74 := Cash.Proof.pre q3 2 Cash.Proof.eps
                                                             let q75 := Cash.Proof.leaf ⟨1, 0, 0⟩ q74
                                                             have q76 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q71 q73) (Cash.Proof.normNeg _ _ _ q35 q38) (@Cash.Proof.ajs ℝ q4 q75 q48)
                                                             have q77 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q76 (And.left (And.right (Cash.Rules.realSqrt q2)))
                                                             have q78 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) q77 (@Cash.Proof.right0 ℝ _ q48 q75 _ q47 _ (@Cash.Proof.right0 ℝ _ _ q47 _ _ q47 q36
                                                               (@Cash.Proof.azl ℝ _ q47)) (@Cash.Proof.aj ℝ _ q47 q75))
                                                             have q79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q67 rfl
                                                             have q80 := Cash.Proof.preR q3 _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q10)
                                                             have q81 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q80 (@Eq.refl Bool true)
                                                             let q82 := Cash.Proof.pre |t| 2 Cash.Proof.eps
                                                             let q83 := Cash.Proof.leaf ⟨1, 0, 0⟩ q82
                                                             let q84 := Cash.Proof.pre q3 1 q10
                                                             let q85 := Cash.Proof.leaf ⟨0, 1, 0⟩ q84
                                                             have q86 := Cash.Proof.mulR _ _ _ _ _ _ q79 q81 (@Cash.Proof.aj ℝ q4 q83 q85)
                                                             have q87 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q10)
                                                             have q88 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q87 (@Eq.refl Bool true)
                                                             have q89 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q72 rfl
                                                             have q90 := @Cash.Proof.mulR ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q10) (Cash.Proof.leaf ⟨0, 1, 0⟩ q22) (Cash.Proof.leaf ⟨0, 1, 0⟩ q22) q85 q75 (Cash.Proof.node q75 q85) q88 q89
                                                               (@Cash.Proof.ajs ℝ q4 q85 q75)
                                                             have q91 := @Cash.Proof.aLeaf ℝ q4 q84 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                                             let q92 := Cash.Proof.leaf ⟨0, 2, 0⟩ q84
                                                             have q93 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q83 q75) q92
                                                             have q94 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q83 q75) q91 q93
                                                             have q95 := Cash.Proof.hsq _ _ (Cash.Proof.mulL _ _ _ _ _ _ q86 q90 q94)
                                                             have q96 := @Cash.Proof.aLeaf ℝ q4 q74 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                             let q97 := Cash.Proof.node q47 q83
                                                             let q98 := Cash.Proof.leaf ⟨2, 0, 0⟩ q74
                                                             have q99 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q47 q83) q96 (@Cash.Proof.aj ℝ q4 q97 q98)
                                                             have q100 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q97 q98) q92
                                                             have q101 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q78 q95 (Cash.Proof.right0 _ _ _ _ _ q99 q100)
                                                             have q102 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q87 rfl
                                                             have q103 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q72 rfl
                                                             have q104 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q84) (Cash.Proof.leaf ⟨0, 1, 0⟩ q74)
                                                             have q106 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q4 q74) (@Eq.refl Bool true)
                                                             have q107 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q84) (@Eq.refl Bool true)
                                                             have q108 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 2, 0⟩ q74) (Cash.Proof.leaf ⟨2, 0, 0⟩ q84)
                                                             have q111 := @Cash.Proof.cLeaf ℝ q4 q82 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                             have q112 := Cash.Proof.both _ _ _ _ _ _ _ q37 q111 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                             have q118 := Cash.Proof.both _ _ _ _ _ _ _ q6 q57 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                             have q122 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
                                                             have q123 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q10) rfl
                                                             have q124 := @Cash.Proof.aj ℝ q4 q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q10)
                                                             have q126 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q65 rfl
                                                             have q127 := Cash.Proof.mulL _ _ _ _ _ _ q32 q126 (@Cash.Proof.aj ℝ _ _ _)
                                                             have q128 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                             have q129 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) q128
                                                             have q130 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q74) rfl
                                                             have q131 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                             have q132 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q33) rfl
                                                             let q133 := Cash.Proof.leaf ⟨0, 1, 1⟩ q33
                                                             have q134 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) q133
                                                             let q135 := Cash.Proof.leaf ⟨1, 0, 1⟩ q74
                                                             have q136 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) q133) q135
                                                             have q137 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q131 q132 q134) q130 q136
                                                             have q138 := Cash.Proof.hmul _ _ _ _ _ q77 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) q137
                                                             have q139 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q129 q138 (@Cash.Proof.right0 ℝ _ _ q135 _ q133 _ (@Cash.Proof.right0 ℝ _ _ q133 _ _ q133
                                                               (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ q133)) (@Cash.Proof.aj ℝ _ q133 q135))
                                                             have q140 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q84) rfl
                                                             have q141 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q82) rfl
                                                             let q142 := Cash.Proof.leaf ⟨1, 0, 1⟩ q82
                                                             have q143 := Cash.Proof.mulL _ _ _ _ _ _ q141 q130 (@Cash.Proof.aj ℝ q4 q142 q135)
                                                             have q144 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q142 q135) q85
                                                             have q145 := Cash.Proof.hmul _ _ _ _ _ q95 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q143 q140 q144)
                                                             have q146 := @Cash.Proof.aLeaf ℝ q4 q74 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
                                                             let q147 := Cash.Proof.node q133 q142
                                                             have q148 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q133 q142) q146 (@Cash.Proof.aj ℝ q4 q147 q75)
                                                             have q149 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q147 q75) q85
                                                             have q150 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q139 q145 (Cash.Proof.right0 _ _ _ _ _ q148 q149)
                                                             have q151 := Cash.Proof.mulR _ _ _ _ _ _ q126 q79 (@Cash.Proof.ajs ℝ _ _ q83)
                                                             have q152 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q33) q83
                                                             let q153 := Cash.Proof.pre |t| 1 q5
                                                             have q154 := @Cash.Proof.aLeaf ℝ q4 q153 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                             have q155 := Cash.Proof.both _ _ _ _ _ _ _ q152 q154 (@Cash.Proof.aj ℝ _ _ _)
                                                             have q157 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q153) rfl
                                                             have q158 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q33) rfl
                                                             have q159 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q82) rfl
                                                             have q160 := @Cash.Proof.aj ℝ q4 q133 (Cash.Proof.leaf ⟨0, 1, 1⟩ q82)
                                                             let q161 := Cash.Proof.leaf ⟨0, 1, 0⟩ q153
                                                             have q162 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q133 (Cash.Proof.leaf ⟨0, 1, 1⟩ q82)) q161
                                                             have q163 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q158 q159 q160) q157 q162
                                                             have q164 := @Cash.Proof.aLeaf ℝ q4 q33 (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) rfl
                                                             have q165 := @Cash.Proof.cLeaf ℝ q4 q82 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                             have q166 := Cash.Proof.both _ _ _ _ _ _ _ q164 q165 (@Cash.Proof.azr ℝ q4 q47)
                                                             let q167 := Cash.Proof.node q161 q75
                                                             have q168 := Cash.Proof.both _ _ _ _ _ _ _ q166 (@Cash.Proof.ajs ℝ q4 q75 q161) (@Cash.Proof.aj ℝ q4 q47 q167)
                                                             have q169 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q47 q167) q85
                                                             have q171 := @Cash.Proof.cLeaf ℝ q4 q84 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                             have q172 := @Cash.Proof.cLeaf ℝ q4 q74 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q173 := @Cash.Proof.left1 ℝ _ q161 q75 (Cash.Proof.leaf ⟨0, 1, 0⟩ q74) Cash.Proof.z q161 q172 (@Cash.Proof.azr ℝ q4 q161)
                                                             have q174 := Cash.Proof.left1 _ _ _ _ _ q173 (@Cash.Proof.aj ℝ q4 q47 q161)
                                                             have q175 := Cash.Proof.both _ _ _ _ _ _ _ q174 q171 (@Cash.Proof.azr ℝ q4 (Cash.Proof.node q47 q161))
                                                             have q180 := fun (q1 : ¬|t| < q3) => have q27 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q26 (Cash.Proof.negLT _ _ _ q1) :); have q105 := (Cash.Proof.hmul _ _ _ _ _ q54 q27
                                                               (Cash.Proof.mulR _ _ _ _ _ _ q102 q103 q104) :); have q109 := (Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q105 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl)
                                                               (Cash.Proof.mulL _ _ _ _ _ _ q106 q107 q108) :); have q110 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q101 q109 (@Cash.Proof.both ℝ _ _ q92 _ _ q97 _ q97
                                                               (@Cash.Proof.left1 ℝ _ q97 q98 _ _ q97 (@Cash.Proof.cLeaf ℝ _ q74 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ q97)) (@Cash.Proof.cLeaf ℝ _ q84 _ _ (@Eq.refl Bool true))
                                                               (@Cash.Proof.azr ℝ _ q97)) :); have q114 := (fun (q7 : Cash.Proof.Holds Cash.Proof.Kind.gt q8) => have q28 := (Cash.Proof.hadd _ _ _ _ _ q27 q7 (@Cash.Proof.left0 ℝ _ _ _ q8 _ _
                                                               (@Cash.Proof.ajs ℝ _ _ q8) (@Cash.Proof.aj ℝ _ _ _)) :); have q55 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q28 q54 (@Cash.Proof.left1 ℝ _ _ _ _ _ _
                                                               (@Cash.Proof.cLeaf ℝ _ q22 _ _ rfl) (@Cash.Proof.azr ℝ _ _)) :); have q60 := (fun (q21 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node (Cash.Proof.leaf
                                                               ⟨0, 1, 0⟩ q5) q13)) => have q59 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q21 q55 q58 :); (Cash.Proof.hfalse q59 :) :); have q61 := (Or.resolve_right (Or.imp q16 q19
                                                               (And.right q20)) q60 :); have q113 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q61 q70) q110 q112 :); (Cash.Proof.hfalse q113 :) :);
                                                               have q178 := (fun (q115 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)) => have q117 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _
                                                               (@Cash.Proof.hadd ℝ _ _ _ _ _ _ q115 q27 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))) q54 (@Cash.Proof.left1 ℝ _ _ _ _ _ _
                                                               (@Cash.Proof.cLeaf ℝ _ q22 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) :); have q120 := (fun (q116 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q8 q13)) =>
                                                               have q119 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q116 q117 q118 :); (Cash.Proof.hfalse q119 :) :); have q121 := (Or.resolve_left (Or.imp q16 q19
                                                               (And.right q20)) q120 :); have q125 := (Cash.Proof.heqMul _ _ _ q121 (Cash.Proof.mulL _ _ _ _ _ _ q122 q123 q124) :); have q156 := (Cash.Proof.heqMul _ _ _ q125
                                                               (Cash.Proof.mulL _ _ _ _ _ _ q64 q151 q155) :); have q170 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q150 (Cash.Proof.heqMul _ _ _ q156 q163)
                                                               (Cash.Proof.left0 _ _ _ _ _ q168 q169) :); have q176 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q170 q105 q175 :);
                                                               have q177 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q125 q127) q176 (@Cash.Proof.both ℝ _ _ _ q47 q161 _ _ _ q37 (@Cash.Proof.cLeaf ℝ _ q153 _ _
                                                               (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q177 :) :); (Or.elim (Cash.Proof.branchStrong _ _ q6) q114 q178 :)
                                                             exact Classical.byContradiction q180)

lemma floor_one (t : ℝ) : 1 ≤ length t := by unfold length; (set_option backward.isDefEq.respectTransparency false in
                                                             let q2 := t ^ 2 + 1
                                                             let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                             have q5 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q4 t)
                                                             have q6 := Cash.Proof.preB t _ _ _ 1 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                             have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q6 rfl
                                                             have q8 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 2 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                             have q9 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q5 q7) (@Cash.Proof.normOne ℝ q4) q8
                                                             have q10 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q11 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre t 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q12 := Cash.Proof.both _ _ _ _ _ _ _ q10 q11 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                             have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) (Cash.Proof.normNeg _ _ _ q9 q12) (@Cash.Proof.azl ℝ _ _)
                                                             have q15 := fun (q3 : q2 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q13 q3
                                                             have q18 := fun (q16 : 0 < √q2) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                               (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q16
                                                             have q19 := And.right (And.right (And.right (Cash.Rules.realSqrt q2)))
                                                             have q21 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                             have q22 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre t 2 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                             have q23 := Cash.Proof.both _ _ _ _ _ _ _ q21 q22 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                             have q25 := fun (q20 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩
                                                               (Cash.Proof.pre t 2 Cash.Proof.eps)))) => have q24 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q20 (@Cash.Proof.hadd ℝ _ _ _ _ _ _ (@Cash.Proof.hpos ℝ _ _ rfl)
                                                               (@Cash.Proof.hsq ℝ _ _ _ q7) (@Cash.Proof.aj ℝ _ _ _)) q23 :); (Cash.Proof.hfalse q24 :)
                                                             have q26 := Or.resolve_left (Or.imp q15 q18 (And.right q19)) q25
                                                             have q27 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (√q2) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q28 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 √q2) q27
                                                             have q29 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (√q2) 1 Cash.Proof.eps))
                                                             have q30 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) q28 q29
                                                             have q32 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (√q2) 1 Cash.Proof.eps)
                                                             have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q32 (@Eq.refl Bool true)
                                                             have q34 := Cash.Proof.preB √q2 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                             have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q34 (@Eq.refl Bool true)
                                                             have q36 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (√q2) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (√q2) 2 Cash.Proof.eps))
                                                             have q38 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q4 √q2)
                                                             have q39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q34 rfl
                                                             have q40 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (√q2) 2 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                                               ⟨0, 1, 0⟩ (Cash.Proof.pre t 2 Cash.Proof.eps)))
                                                             have q41 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q38 q39) (Cash.Proof.normNeg _ _ _ q9 q12) q40
                                                             have q42 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q41 (And.left (And.right (Cash.Rules.realSqrt q2)))
                                                             have q43 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 2 Cash.Proof.eps))
                                                             have q44 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 2 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (√q2) 2 Cash.Proof.eps))
                                                             have q45 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q10 q43) q44
                                                             have q46 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 2 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre
                                                               (√q2) 2 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (√q2) 1 Cash.Proof.eps))
                                                             have q50 := fun (q1 : ¬1 ≤ √q2) => have q31 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q30 (Cash.Proof.negLE _ _ _ q1) :); have q37 := (Cash.Proof.hmul _ _ _ _ _ q26 q31
                                                               (Cash.Proof.mulR _ _ _ _ _ _ q33 q35 q36) :); have q47 := (Cash.Proof.hadd _ _ _ _ _ q31 q42 (Cash.Proof.left0 _ _ _ _ _ q45 q46) :);
                                                               have q48 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q47 (Cash.Proof.hsq _ _ q7) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q22
                                                               (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q49 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q37 q48 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                                               (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) q27 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q49 :)
                                                             exact Classical.byContradiction q50)

lemma fee_pos : 0 < fee t := by
  unfold fee length
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := t ^ 2 + 1
   let q3 := √q2
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q7 := Cash.Proof.pre q3 1 Cash.Proof.eps
   have q8 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) q8
   let q10 := Cash.Proof.leaf ⟨0, 1, 0⟩ q7
   have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) q9 (@Cash.Proof.azl ℝ q6 q10)
   have q13 := fun (q5 : q3 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q11 q5
   let q15 := q3⁻¹
   let q16 := Cash.Proof.pre q15 1 Cash.Proof.eps
   have q17 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q16)
   have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q17 (@Eq.refl Bool true)
   have q19 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) (@Cash.Proof.normAtom ℝ q6 q15) q18
   let q20 := Cash.Proof.pre q3 1 q16
   have q21 := @Cash.Proof.cLeaf ℝ q6 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q6) (Cash.Proof.normNeg _ _ _ q19 q21) (@Cash.Proof.aj ℝ _ _ _)
   have q24 := fun (q14 : q3 * q15 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q22 q14
   have q25 := And.right (And.right (@Cash.Rules.inv_rule ℝ q6 q3))
   have q28 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q6 t)
   have q29 := Cash.Proof.preB t _ _ _ 1 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q29 rfl
   let q31 := Cash.Proof.pre t 2 Cash.Proof.eps
   have q32 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q31) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
   have q33 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q28 q30) (@Cash.Proof.normOne ℝ q6) q32
   have q34 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q35 := @Cash.Proof.cLeaf ℝ q6 q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q36 := Cash.Proof.both _ _ _ _ _ _ _ q34 q35 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q37 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) (Cash.Proof.normNeg _ _ _ q33 q36) (@Cash.Proof.azl ℝ _ _)
   have q39 := fun (q27 : q2 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q37 q27
   have q42 := fun (q40 : 0 < q3) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q6)
     (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q40
   have q43 := And.right (And.right (And.right (Cash.Rules.realSqrt q2)))
   let q45 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q31)
   have q46 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q47 := @Cash.Proof.cLeaf ℝ q6 q31 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q48 := Cash.Proof.both _ _ _ _ _ _ _ q46 q47 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q49 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q31)
   have q50 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 0⟩) rfl) (Cash.Proof.hsq _ _ q30) q49
   have q52 := fun (q44 : Cash.Proof.Holds Cash.Proof.Kind.ge q45) => have q51 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q44 q50 q48 :); (Cash.Proof.hfalse q51 :)
   have q53 := Or.resolve_left (Or.imp q39 q42 (And.right q43)) q52
   have q54 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q56 := fun (q26 : Cash.Proof.Holds Cash.Proof.Kind.eq q10) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q26 q53 q54)
   have q57 := Or.resolve_left (Or.imp q13 q24 (And.right (And.right q25))) q56
   have q58 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q7) (@Eq.refl Bool true)
   have q59 := @Cash.Proof.preB ℝ _ q3 q16 Cash.Proof.eps q16 1 1 (@Cash.Proof.epsR ℝ q6 q16)
   have q60 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q59 (@Eq.refl Bool true)
   let q61 := Cash.Proof.pre q3 2 q16
   let q62 := Cash.Proof.leaf ⟨0, 1, 0⟩ q61
   have q63 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q7) q62
   have q64 := Cash.Proof.heqMul _ _ _ q57 (Cash.Proof.mulL _ _ _ _ _ _ q58 q60 q63)
   have q65 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q16)
   have q66 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q65 rfl
   have q67 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 t) (@Cash.Proof.normAtom ℝ q6 q15) q66
   have q68 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normOne ℝ q6) (Eq.trans (@Cash.Rules.div_rule ℝ q6 t q3) q67) (@Cash.Proof.aj ℝ _ _ _)
   have q69 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q70 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q6 2) q69
   have q71 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   let q72 := Cash.Proof.pre t 1 q16
   have q73 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q6 q72) (@Eq.refl Bool true)
   have q74 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 1⟩ q72)
   have q75 := Cash.Proof.normMul _ _ _ _ _ q68 q70 (Cash.Proof.mulL _ _ _ _ _ _ q71 q73 q74)
   have q76 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q77 := @Cash.Proof.cLeaf ℝ q6 q72 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q78 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 1⟩ q72) (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 1⟩ q72) Cash.Proof.z Cash.Proof.z Cash.Proof.z q76 q77
     (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q79 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ _ _ _) q75) q78
   have q80 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) q79 (@Cash.Proof.azl ℝ _ _)
   have q82 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q83 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q72) rfl
   have q84 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q72)
   have q86 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q7) (@Eq.refl Bool true)
   have q87 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR t _ _ _ 1 q17) rfl
   let q88 := Cash.Proof.pre t 1 q20
   let q89 := Cash.Proof.leaf ⟨0, 1, 0⟩ q88
   have q90 := Cash.Proof.mulR _ _ _ _ _ _ q86 q87 (@Cash.Proof.aj ℝ q6 q10 q89)
   have q92 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre t 1 Cash.Proof.eps)
   have q93 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q92 rfl
   have q94 := @Cash.Proof.preR ℝ _ t q20 Cash.Proof.eps q20 1 (@Cash.Proof.epsR ℝ q6 q20)
   have q95 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q94 (@Eq.refl Bool true)
   let q96 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps)
   have q97 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q20) q96 q96 q89 (Cash.Proof.node q89 q96) q93 q95 (@Cash.Proof.ajs ℝ q6 q96 q89)
   have q98 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q88) (@Eq.refl Bool true)
   have q99 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre t 1 Cash.Proof.eps)
   have q100 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q99 rfl
   have q101 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q88) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps))
   have q102 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q57 q97) (Cash.Proof.mulL _ _ _ _ _ _ q98 q100 q101)
   have q105 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q99 rfl
   have q106 := Cash.Proof.preB t _ _ _ 1 1 (@Cash.Proof.epsL ℝ q6 q16)
   have q107 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q106 rfl
   let q108 := Cash.Proof.pre t 2 q16
   let q109 := Cash.Proof.leaf ⟨1, 0, 0⟩ q108
   have q110 := Cash.Proof.mulR _ _ _ _ _ _ q105 q107 (@Cash.Proof.ajs ℝ q6 q96 q109)
   have q114 := fun (q112 : 0 < q15) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q15 _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q15) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q6)
     (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q112
   have q117 := fun (q115 : q3 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q11 q115
   have q120 := fun (q118 : Cash.Proof.Holds Cash.Proof.Kind.ge q10) => Cash.Proof.hfalse (@Cash.Proof.hadd ℝ _ _ _ q10 _ _ q118 q53 q54)
   have q121 := Or.resolve_right (Or.imp q114 q117 (And.left q25)) q120
   have q125 := fun (q123 : q2 < 0) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q37 q123
   have q127 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q6 q3)
   have q128 := Cash.Proof.preB q3 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q129 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q128 rfl
   have q130 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre q3 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q131 := Cash.Proof.normNeg _ _ _ (Cash.Proof.powDouble _ _ _ _ q127 q129) q130
   have q132 := Cash.Proof.normSub _ _ _ _ _ q33 q131 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q134 := fun (q126 : (q3 ^ 2 = q2 :)) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q132 q126
   have q135 := And.left (And.right (And.right (Cash.Rules.realSqrt q2)))
   have q138 := fun (q136 : Cash.Proof.Holds Cash.Proof.Kind.gt q45) => Cash.Proof.hfalse (@Cash.Proof.hadd ℝ _ _ _ q45 _ _ q136 q50 q48)
   have q139 := Cash.Proof.preL t _ _ _ 2 (@Cash.Proof.epsL ℝ q6 q16)
   have q140 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q139 rfl
   have q141 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q16) rfl
   have q142 := Cash.Proof.preL q3 _ _ _ 2 (@Cash.Proof.epsL ℝ q6 q16)
   have q143 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q142 rfl
   let q144 := Cash.Proof.leaf ⟨1, 0, 0⟩ q16
   have q145 := Cash.Proof.mulL _ _ _ _ _ _ q141 q143 (@Cash.Proof.ajs ℝ q6 q144 q62)
   have q146 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q62 q144) q109
   have q147 := Cash.Proof.heqMul _ _ _ (Or.resolve_left (Or.imp q125 q134 q135) q138) (Cash.Proof.mulL _ _ _ _ _ _ q145 q140 q146)
   have q148 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q108) (@Eq.refl Bool true)
   have q149 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q61) (@Eq.refl Bool true)
   have q150 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q16) rfl
   let q151 := Cash.Proof.leaf ⟨1, 0, 0⟩ q61
   let q152 := Cash.Proof.leaf ⟨0, 1, 0⟩ q16
   have q153 := Cash.Proof.mulL _ _ _ _ _ _ q149 q150 (@Cash.Proof.aj ℝ q6 q151 q152)
   have q154 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q151 q152) (Cash.Proof.leaf ⟨0, 1, 0⟩ q108)
   have q155 := Cash.Proof.heqMul _ _ _ q147 (Cash.Proof.mulL _ _ _ _ _ _ q153 q148 q154)
   have q156 := @Cash.Proof.cLeaf ℝ q6 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q157 := @Cash.Proof.right1 ℝ _ q151 q152 q144 Cash.Proof.z q151 q156 (@Cash.Proof.azr ℝ q6 q151)
   have q158 := @Cash.Proof.cLeaf ℝ q6 q108 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q159 := @Cash.Proof.both ℝ _ q144 q109 (Cash.Proof.node q151 q152) (Cash.Proof.leaf ⟨0, 1, 0⟩ q108) q151 Cash.Proof.z q151 q157 q158 (@Cash.Proof.azr ℝ q6 q151)
   have q160 := Cash.Proof.left0 _ _ _ _ _ q159 (@Cash.Proof.aj ℝ q6 q151 q96)
   have q164 := fun (q1 : ¬0 < (1 + t / q3) / 2) => have q81 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q80 (@Cash.Proof.negLT ℝ _ _ _ q1) :); have q85 := (Cash.Proof.hmul _ _ _ _ _ q81 (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl)
     (Cash.Proof.mulL _ _ _ _ _ _ q82 q83 q84) :); have q91 := (Cash.Proof.hmul _ Cash.Proof.Kind.ge _ _ _ q53 q85 q90 :); have q103 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q91 q102 (@Cash.Proof.left1 ℝ _ q10 q89 _ _ _
     (@Cash.Proof.right0 ℝ _ _ _ q89 _ _ (@Cash.Proof.cLeaf ℝ _ q88 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ q10 _)) :); have q104 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q53 q103
     (@Cash.Proof.right0 ℝ _ q10 _ _ _ _ q8 (@Cash.Proof.azl ℝ _ _)) :); have q111 := (Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q104 q85 q110 :); have q122 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q111 q121
     (@Cash.Proof.left0 ℝ _ q109 q96 _ _ _ (@Cash.Proof.ajs ℝ _ q109 _) (@Cash.Proof.aj ℝ _ _ q96)) :); have q161 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q122 q155 q160 :);
     have q162 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q161 q103 (@Cash.Proof.both ℝ _ q151 q96 q10 _ _ _ _ (@Cash.Proof.aj ℝ _ q151 q10) (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
     (@Cash.Proof.azr ℝ _ _)) :); have q163 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q64 q162 (@Cash.Proof.both ℝ _ q62 _ q151 q10 _ _ _ (@Cash.Proof.cLeaf ℝ _ q61 _ _ (@Eq.refl Bool true)) q8 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) :);
     (Cash.Proof.hfalse q163 :)
   exact Classical.byContradiction q164)

lemma cheap (ht : 0 < t) : fee (-t) ≤ 1/t := by
  unfold fee length
  rw [neg_sq]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := t ^ 2 + 1
   let q3 := √q2
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q7 := Cash.Proof.pre t 1 Cash.Proof.eps
   have q8 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 t) q8
   let q10 := Cash.Proof.leaf ⟨0, 1, 0⟩ q7
   have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) q9 (@Cash.Proof.azl ℝ q6 q10)
   have q13 := fun (q5 : t = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q11 q5
   let q15 := Cash.Proof.pre t⁻¹ 1 Cash.Proof.eps
   have q16 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q15)
   have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 rfl
   have q18 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 t) (@Cash.Proof.normAtom ℝ q6 (t⁻¹)) q17
   let q19 := Cash.Proof.pre t 1 q15
   have q20 := @Cash.Proof.cLeaf ℝ q6 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q6) (Cash.Proof.normNeg _ _ _ q18 q20) (@Cash.Proof.aj ℝ _ _ _)
   have q23 := fun (q14 : t * t⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q21 q14
   have q24 := And.right (And.right (@Cash.Rules.inv_rule ℝ q6 t))
   have q26 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q27 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q7)
   have q28 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 t) q26 q27
   have q29 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q28 ht
   have q30 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q32 := fun (q25 : Cash.Proof.Holds Cash.Proof.Kind.eq q10) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q25 q29 q30)
   have q33 := Or.resolve_left (Or.imp q13 q23 (And.right (And.right q24))) q32
   have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q35 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q19) rfl
   have q36 := Cash.Proof.mulL _ _ _ _ _ _ q34 q35 (@Cash.Proof.aj ℝ _ _ _)
   let q38 := q3⁻¹
   have q40 := fun (q37 : 0 ≤ q38) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q38 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q38) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q6)
     (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q37
   let q42 := Cash.Proof.pre q3 1 Cash.Proof.eps
   have q43 := @Cash.Proof.cLeaf ℝ q6 q42 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q44 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) q43
   let q45 := Cash.Proof.leaf ⟨0, 1, 0⟩ q42
   have q46 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) q44 (@Cash.Proof.azl ℝ q6 q45)
   have q48 := fun (q41 : q3 < 0) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q46 q41
   have q49 := Or.imp q40 q48 (And.left (@Cash.Rules.inv_rule ℝ q6 q3))
   have q51 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) q26 (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.Rules.realSqrt q2))
   have q52 := @Cash.Proof.cLeaf ℝ q6 q42 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q54 := fun (q50 : Cash.Proof.Holds Cash.Proof.Kind.gt q45) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q50 q51 q52)
   let q55 := Cash.Proof.pre q38 1 Cash.Proof.eps
   have q56 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q55)
   have q57 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q56 (@Eq.refl Bool true)
   have q58 := Cash.Proof.hmul _ _ _ _ _ q29 (Or.resolve_right q49 q54) q57
   have q59 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q56 rfl
   have q60 := Cash.Proof.normMul _ _ _ _ _ q9 (@Cash.Proof.normAtom ℝ q6 q38) q59
   let q61 := Cash.Proof.pre t 1 q55
   let q62 := Cash.Proof.leaf ⟨0, 1, 0⟩ q61
   have q63 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q62
   have q64 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normOne ℝ q6) (Eq.trans (@Cash.Rules.div_rule ℝ q6 (-t) q3) q60) q63
   have q65 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q66 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q6 2) q65
   have q67 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q68 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q61) (@Eq.refl Bool true)
   have q69 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 1⟩ q61)
   have q70 := Cash.Proof.normMul _ _ _ _ _ q64 q66 (Cash.Proof.mulL _ _ _ _ _ _ q67 q68 q69)
   have q71 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q15) rfl
   have q72 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q6) (@Cash.Proof.normAtom ℝ q6 (t⁻¹)) q71
   have q73 := @Cash.Proof.cLeaf ℝ q6 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q74 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q6 1 t) q72) q73
   have q75 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ _ _ _) q70) q74 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q77 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q78 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q6 q15) rfl
   have q79 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q61) rfl
   have q80 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 2, 0⟩ q15) q62
   let q81 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ q15) q62
   have q82 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q15) (Cash.Proof.leaf ⟨0, 1, 1⟩ q61) (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 2, 0⟩ q15) q62 q81 q78 q79 q80
   have q83 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q81
   have q86 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q7) rfl
   have q87 := Cash.Proof.preR t _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q15)
   have q88 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q87 rfl
   have q89 := Cash.Proof.mulL _ _ _ _ _ _ q86 q88 (@Cash.Proof.ajs ℝ _ _ _)
   have q91 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q19) rfl
   have q92 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q6 q7) rfl
   have q93 := Cash.Proof.mulL _ _ _ _ _ _ q91 q92 (@Cash.Proof.aj ℝ _ _ _)
   have q96 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q97 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q15) rfl
   have q98 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q61) (@Eq.refl Bool true)
   let q99 := Cash.Proof.leaf ⟨2, 0, 0⟩ q15
   let q100 := Cash.Proof.leaf ⟨1, 0, 0⟩ q61
   have q101 := Cash.Proof.mulR _ _ _ _ _ _ q97 q98 (@Cash.Proof.aj ℝ q6 q99 q100)
   let q102 := Cash.Proof.node q99 q100
   have q103 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q102
   have q104 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q6 q7) rfl
   have q105 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) q16 rfl
   have q106 := Cash.Proof.preB t _ _ _ 1 1 (@Cash.Proof.epsL ℝ q6 q55)
   have q107 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) q106 rfl
   let q108 := Cash.Proof.leaf ⟨0, 1, 0⟩ q19
   let q109 := Cash.Proof.pre t 2 q55
   let q110 := Cash.Proof.leaf ⟨0, 1, 1⟩ q109
   have q111 := Cash.Proof.mulR _ _ _ _ _ _ q105 q107 (@Cash.Proof.ajs ℝ q6 q108 q110)
   have q112 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 1⟩ q7) (Cash.Proof.node q110 q108)
   have q113 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q96 q101 q103) (Cash.Proof.mulR _ _ _ _ _ _ q104 q111 q112) (@Cash.Proof.aj ℝ _ _ _)
   have q117 := fun (q115 : 0 < q38) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q38 _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q38) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q6)
     (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q115
   have q120 := fun (q118 : q3 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q46 q118
   have q121 := And.right (And.right (@Cash.Rules.inv_rule ℝ q6 q3))
   have q124 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q6 t)
   have q125 := Cash.Proof.preB t _ _ _ 1 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q126 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q125 rfl
   have q127 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 2 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
   have q128 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q124 q126) (@Cash.Proof.normOne ℝ q6) q127
   have q129 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q130 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre t 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q131 := Cash.Proof.both _ _ _ _ _ _ _ q129 q130 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q132 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) (Cash.Proof.normNeg _ _ _ q128 q131) (@Cash.Proof.azl ℝ _ _)
   have q134 := fun (q123 : q2 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q132 q123
   have q137 := fun (q135 : 0 < q3) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) q26 (@Cash.Proof.azr ℝ _ _)) q135
   have q138 := And.right (And.right (And.right (Cash.Rules.realSqrt q2)))
   let q140 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 2 Cash.Proof.eps))
   have q142 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q143 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q15)
   have q144 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (t⁻¹)) q142 q143
   have q146 := fun (q141 : 0 < t⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q144 q141
   have q149 := fun (q147 : t ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q11 q147
   have q152 := fun (q150 : Cash.Proof.Holds Cash.Proof.Kind.ge q10) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q150 q29 q30)
   have q153 := Or.resolve_right (Or.imp q146 q149 (And.left q24)) q152
   have q154 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q15) rfl
   have q155 := Cash.Proof.hmul _ _ _ _ _ q153 (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q154
   have q159 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q160 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre t 2 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q161 := Cash.Proof.both _ _ _ _ _ _ _ q159 q160 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q168 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q6 q55) rfl
   have q169 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q56 rfl
   have q170 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q55) (Cash.Proof.leaf ⟨1, 0, 1⟩ q61)
   have q172 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q61) rfl
   have q173 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q6 q55) (@Eq.refl Bool true)
   let q174 := Cash.Proof.leaf ⟨0, 2, 0⟩ q55
   have q175 := Cash.Proof.mulL _ _ _ _ _ _ q172 q173 (@Cash.Proof.aj ℝ q6 q100 q174)
   have q177 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ t q55 q15 _ 1 (@Cash.Proof.preR ℝ _ _ q55 _ q55 1 (@Cash.Proof.epsR ℝ q6 q55))) rfl
   let q179 := Cash.Proof.pre t 1 (Cash.Proof.pre t⁻¹ 1 q55)
   have q180 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q179) (@Eq.refl Bool true)
   have q182 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q15) rfl
   have q183 := Cash.Proof.preB (t⁻¹) _ _ _ 1 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q184 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q183 rfl
   have q185 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preR ℝ _ t q15 q55 _ 1 (@Cash.Proof.preL ℝ _ _ _ q55 q55 1 (@Cash.Proof.epsL ℝ q6 q55))) rfl
   let q186 := Cash.Proof.pre t⁻¹ 2 Cash.Proof.eps
   have q187 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨0, 2, 0⟩ q186) (Cash.Proof.leaf ⟨0, 1, 0⟩ q179)
   have q188 := Cash.Proof.mulR _ _ _ _ _ _ q182 (Cash.Proof.mulR _ _ _ _ _ _ q184 q185 q187) (@Cash.Proof.ajs ℝ _ _ _)
   have q190 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q6 q179) rfl
   have q191 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q6 q186) rfl
   let q192 := Cash.Proof.leaf ⟨0, 2, 0⟩ q179
   let q193 := Cash.Proof.leaf ⟨0, 4, 0⟩ q186
   have q194 := Cash.Proof.mulL _ _ _ _ _ _ q190 q191 (@Cash.Proof.aj ℝ q6 q192 q193)
   have q195 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q192 q193) q99
   have q199 := fun (q197 : q3 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q46 q197
   have q201 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q55)
   have q202 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q201 rfl
   have q203 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) (@Cash.Proof.normAtom ℝ q6 q38) q202
   let q204 := Cash.Proof.pre q3 1 q55
   have q205 := @Cash.Proof.cLeaf ℝ q6 q204 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q206 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q6) (Cash.Proof.normNeg _ _ _ q203 q205) (@Cash.Proof.aj ℝ _ _ _)
   have q208 := fun (q200 : q3 * q38 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q206 q200
   have q213 := @Cash.Proof.preR ℝ _ t q204 Cash.Proof.eps q204 1 (@Cash.Proof.epsR ℝ q6 q204)
   have q214 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q213 (@Eq.refl Bool true)
   let q215 := Cash.Proof.pre t 1 q204
   let q216 := Cash.Proof.leaf ⟨0, 1, 0⟩ q215
   have q217 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q7) q216
   have q219 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q6 q215) (@Eq.refl Bool true)
   have q220 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q7) rfl
   let q221 := Cash.Proof.leaf ⟨1, 0, 1⟩ q215
   let q222 := Cash.Proof.leaf ⟨0, 1, 1⟩ q7
   have q223 := Cash.Proof.mulL _ _ _ _ _ _ q219 q220 (@Cash.Proof.aj ℝ q6 q221 q222)
   have q225 := @Cash.Proof.cLeaf ℝ q6 q179 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q226 := @Cash.Proof.right0 ℝ _ q192 q193 (Cash.Proof.leaf ⟨2, 0, 0⟩ q179) Cash.Proof.z q193 q225 (@Cash.Proof.azl ℝ q6 q193)
   let q227 := Cash.Proof.node q221 q99
   have q228 := Cash.Proof.right0 _ _ _ _ _ q226 (@Cash.Proof.aj ℝ q6 q193 q227)
   have q229 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q193 q227) q222
   let q231 := Cash.Proof.node q221 q102
   have q232 := @Cash.Proof.right1 ℝ _ q221 q99 q100 q102 q231 (@Cash.Proof.ajs ℝ q6 q100 q99) (@Cash.Proof.aj ℝ q6 q221 q102)
   have q233 := Cash.Proof.right1 _ _ _ _ _ q232 (@Cash.Proof.aj ℝ q6 q193 q231)
   let q234 := Cash.Proof.node q222 q174
   have q235 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q193 q231) q234
   have q236 := Cash.Proof.both _ _ _ _ _ _ _ q233 (@Cash.Proof.ajs ℝ q6 q174 q222) q235
   have q238 := @Cash.Proof.preL ℝ _ (t⁻¹) Cash.Proof.eps q42 q42 1 (@Cash.Proof.epsL ℝ q6 q42)
   have q239 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q238 (@Eq.refl Bool true)
   have q240 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q42) rfl
   have q241 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR t _ _ _ 1 q201) rfl
   have q242 := @Cash.Proof.preR ℝ _ (t⁻¹) q42 Cash.Proof.eps q42 1 (@Cash.Proof.epsR ℝ q6 q42)
   have q243 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q242 (@Eq.refl Bool true)
   let q244 := Cash.Proof.pre t⁻¹ 1 q42
   let q245 := Cash.Proof.leaf ⟨0, 2, 0⟩ q244
   have q246 := Cash.Proof.mulR _ _ _ _ _ _ q243 q241 (@Cash.Proof.aj ℝ q6 q245 q216)
   let q247 := Cash.Proof.leaf ⟨1, 0, 0⟩ q42
   have q248 := @Cash.Proof.aj ℝ q6 q247 (Cash.Proof.node q245 q216)
   have q250 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q6 q42) rfl
   have q251 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q244) (@Eq.refl Bool true)
   have q252 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q215) rfl
   let q253 := Cash.Proof.leaf ⟨0, 1, 0⟩ q244
   let q254 := Cash.Proof.leaf ⟨0, 1, 1⟩ q215
   have q255 := Cash.Proof.mulL _ _ _ _ _ _ q251 q252 (@Cash.Proof.aj ℝ q6 q253 q254)
   let q256 := Cash.Proof.leaf ⟨1, 0, 1⟩ q42
   have q257 := @Cash.Proof.aj ℝ q6 q256 (Cash.Proof.node q253 q254)
   have q260 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q183 rfl
   have q261 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q186) rfl
   have q262 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q153 q153 q260) (@Cash.Proof.hpos ℝ q6 (⟨4, 0, 0⟩) rfl) q261
   have q263 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q264 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q6 q15) rfl
   have q265 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨4, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q6 q61) rfl
   let q266 := Cash.Proof.leaf ⟨0, 2, 0⟩ q61
   have q267 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 4, 0⟩ q15) q266
   have q268 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 4, 0⟩ q15) q266)
   have q269 := Cash.Proof.mulL _ _ _ _ _ _ q263 (Cash.Proof.mulL _ _ _ _ _ _ q264 q265 q267) q268
   have q273 := @Cash.Proof.cLeaf ℝ q6 q186 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
   have q274 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨4, 0, 0⟩ q186) q256 q193 Cash.Proof.z q256 q273 (@Cash.Proof.azl ℝ q6 q256)
   have q275 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q256
   let q276 := Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q256
   have q277 := @Cash.Proof.right1 ℝ _ (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨4, 0, 0⟩ q186) q256) q193 q256 q276 q274 q275
   have q278 := @Cash.Proof.cLeaf ℝ q6 q215 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q279 := @Cash.Proof.aLeaf ℝ q6 q15 (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 2, 0⟩) rfl
   have q280 := @Cash.Proof.aLeaf ℝ q6 q61 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
   have q281 := @Cash.Proof.both ℝ _ q99 q100 (Cash.Proof.leaf ⟨0, 4, 0⟩ q15) q266 (Cash.Proof.leaf ⟨0, 2, 0⟩ q15) q62 q81 q279 q280 q80
   have q282 := @Cash.Proof.both ℝ _ q221 q102 q254 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 4, 0⟩ q15) q266) Cash.Proof.z q81 q81 q278 q281 (@Cash.Proof.azl ℝ q6 q81)
   have q283 := Cash.Proof.both _ _ _ _ _ _ _ q277 q282 (@Cash.Proof.aj ℝ q6 q276 q81)
   have q284 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q276 q81) q234
   have q286 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q42) rfl
   have q287 := Cash.Proof.preB q3 _ _ _ 1 1 (@Cash.Proof.epsR ℝ q6 q55)
   have q288 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q287 rfl
   let q289 := Cash.Proof.pre q3 2 q55
   let q290 := Cash.Proof.leaf ⟨0, 1, 0⟩ q289
   have q291 := Cash.Proof.mulL _ _ _ _ _ _ q286 q288 (@Cash.Proof.aj ℝ q6 q247 q290)
   have q292 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q42) rfl
   have q293 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q6 q289) (@Eq.refl Bool true)
   let q294 := Cash.Proof.leaf ⟨0, 1, 1⟩ q42
   have q295 := @Cash.Proof.aj ℝ q6 q294 (Cash.Proof.leaf ⟨1, 0, 1⟩ q289)
   have q300 := fun (q298 : q2 < 0) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q132 q298
   have q302 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q6 q3)
   have q303 := Cash.Proof.preB q3 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q304 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q303 rfl
   have q305 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre q3 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q306 := Cash.Proof.normNeg _ _ _ (Cash.Proof.powDouble _ _ _ _ q302 q304) q305
   have q307 := Cash.Proof.normSub _ _ _ _ _ q128 q306 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q309 := fun (q301 : (q3 ^ 2 = q2 :)) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q307 q301
   have q310 := And.left (And.right (And.right (Cash.Rules.realSqrt q2)))
   have q314 := Cash.Proof.preL t _ _ _ 2 (@Cash.Proof.epsL ℝ q6 q55)
   have q315 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q314 rfl
   have q316 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q55) rfl
   have q317 := Cash.Proof.preL q3 _ _ _ 2 (@Cash.Proof.epsL ℝ q6 q55)
   have q318 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q317 rfl
   let q319 := Cash.Proof.leaf ⟨1, 0, 0⟩ q55
   have q320 := Cash.Proof.mulL _ _ _ _ _ _ q316 q318 (@Cash.Proof.aj ℝ q6 q319 q290)
   have q321 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.node q319 q290) (Cash.Proof.leaf ⟨1, 0, 0⟩ q109)
   have q323 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q6 q109) (@Eq.refl Bool true)
   have q324 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q6 q55) rfl
   have q325 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q289) rfl
   let q326 := Cash.Proof.leaf ⟨1, 0, 1⟩ q55
   let q327 := Cash.Proof.leaf ⟨0, 1, 1⟩ q289
   have q328 := Cash.Proof.mulL _ _ _ _ _ _ q324 q325 (@Cash.Proof.aj ℝ q6 q326 q327)
   let q329 := Cash.Proof.leaf ⟨1, 0, 1⟩ q109
   have q330 := @Cash.Proof.aj ℝ q6 q329 (Cash.Proof.node q326 q327)
   have q332 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 1⟩) (⟨3, 0, 1⟩) (@Cash.Proof.epsR ℝ q6 q55) rfl
   have q334 := @Cash.Proof.aLeaf ℝ q6 q55 (⟨3, 0, 1⟩) (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) rfl
   let q335 := Cash.Proof.leaf ⟨2, 0, 0⟩ q55
   have q336 := Cash.Proof.right0 _ _ _ _ _ q334 (@Cash.Proof.aj ℝ q6 q335 q327)
   have q337 := @Cash.Proof.aj ℝ q6 q329 (Cash.Proof.node q335 q327)
   let q339 := Cash.Proof.leaf ⟨1, 0, 0⟩ q19
   have q340 := @Cash.Proof.cLeaf ℝ q6 q289 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q341 := @Cash.Proof.right1 ℝ _ q335 q327 (Cash.Proof.leaf ⟨1, 0, 1⟩ q289) Cash.Proof.z q335 q340 (@Cash.Proof.azr ℝ q6 q335)
   let q342 := Cash.Proof.node q329 q339
   have q343 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q339 q329) q341 (@Cash.Proof.aj ℝ q6 q342 q335)
   have q344 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q294) (Cash.Proof.node q342 q335)
   have q346 := @Cash.Proof.aLeaf ℝ q6 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q347 := @Cash.Proof.cLeaf ℝ q6 q42 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q348 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
   have q349 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q256 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q294 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) Cash.Proof.z (Cash.Proof.leaf
     ⟨1, 0, 0⟩ Cash.Proof.eps) q346 q347 q348
   have q350 := @Cash.Proof.left0 ℝ _ q276 q81 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q294) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q81) q349 q83
   have q351 := @Cash.Proof.cLeaf ℝ q6 q55 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q352 := @Cash.Proof.left1 ℝ _ q222 q174 q335 Cash.Proof.z q222 q351 (@Cash.Proof.azr ℝ q6 q222)
   have q353 := @Cash.Proof.right1 ℝ _ q342 q335 q234 q222 (Cash.Proof.node q342 q222) q352 (@Cash.Proof.aj ℝ q6 q342 q222)
   have q354 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q81) (Cash.Proof.node q342 q222)
   have q356 := @Cash.Proof.cLeaf ℝ q6 q15 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q357 := @Cash.Proof.cLeaf ℝ q6 q61 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q358 := @Cash.Proof.both ℝ _ q99 q100 (Cash.Proof.leaf ⟨0, 2, 0⟩ q15) q62 Cash.Proof.z Cash.Proof.z Cash.Proof.z q356 q357 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q359 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q102 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q81 Cash.Proof.z Cash.Proof.z Cash.Proof.z q159 q358 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q360 := @Cash.Proof.cLeaf ℝ q6 q109 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q361 := @Cash.Proof.cLeaf ℝ q6 q19 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q362 := @Cash.Proof.both ℝ _ q110 q108 q329 q339 Cash.Proof.z Cash.Proof.z Cash.Proof.z q360 q361 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q363 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q364 := @Cash.Proof.both ℝ _ (Cash.Proof.node q110 q108) (Cash.Proof.leaf ⟨1, 0, 1⟩ q7) q342 q222 Cash.Proof.z Cash.Proof.z Cash.Proof.z q362 q363 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q365 := Cash.Proof.both _ _ _ _ _ _ _ q359 q364 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q367 := fun (q1 : ¬(1 + -t / q3) / 2 ≤ 1 / t) => have q76 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q75 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q84 := (Cash.Proof.hmul _ _ _ _ _ q76 (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl)
     (Cash.Proof.mulL _ _ _ _ _ _ q77 q82 q83) :); have q85 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q58 q84 (@Cash.Proof.right1 ℝ _ _ q81 _ _ _ (@Cash.Proof.right1 ℝ _ _ q62 _ _ _ (@Cash.Proof.cLeaf ℝ _ q61 _ _
     (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q90 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q85 q29 q89 :); have q94 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q90 (@Cash.Proof.hpos ℝ q6
     (⟨1, 0, 1⟩) rfl) q93 :); have q95 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q33 q36) q94 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q20 (@Cash.Proof.azl ℝ _ _))
     (@Cash.Proof.aj ℝ _ _ _)) :); have q114 := (Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q95 q84 q113 :); have q156 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _
     (Cash.Proof.hmul _ _ _ _ _ q29 q29 q126) q84 (@Cash.Proof.right1 ℝ _ _ q81 _ _ _ (@Cash.Proof.right1 ℝ _ _ q62 _ _ _ (@Cash.Proof.aj ℝ _ _ q62) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
     have q157 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q155 q156 (@Cash.Proof.right1 ℝ _ _ _ q99 _ _ (@Cash.Proof.right0 ℝ _ _ _ q99 _ _ (@Cash.Proof.cLeaf ℝ _ q15 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _))
     (@Cash.Proof.aj ℝ _ _ _)) :); have q158 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q58 q157 (@Cash.Proof.right1 ℝ _ _ _ q100 _ _ (@Cash.Proof.right1 ℝ _ _ q62 q100 _ _ (@Cash.Proof.cLeaf ℝ _ q61 _ _
     (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q163 := (fun (q139 : Cash.Proof.Holds Cash.Proof.Kind.ge q140) => have q162 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q139 q158 q161 :);
     (Cash.Proof.hfalse q162 :) :); have q164 := (Or.resolve_left (Or.imp q134 q137 (And.right q138)) q163 :); have q166 := (fun (q122 : Cash.Proof.Holds Cash.Proof.Kind.ge q45) => Cash.Proof.hfalse
     (Cash.Proof.hadd _ _ _ _ _ q122 q164 q52) :); have q167 := (Or.resolve_right (Or.imp q117 q120 (And.left q121)) q166 :); have q171 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q95 q167 (Cash.Proof.mulL _ _ _ _ _ _ q168 q169 q170) :);
     have q176 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q171 (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q175 :); have q178 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q29 q167 q57) q153 q177 :);
     have q181 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q178 (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q180 :); have q189 := (Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q153 q84 q188 :);
     have q196 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q189 (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q194 q154 q195) :); have q211 := (fun (q209 : Cash.Proof.Holds Cash.Proof.Kind.eq q45) =>
     Cash.Proof.hfalse (@Cash.Proof.hadd ℝ _ _ _ q45 _ _ q209 q164 q52) :); have q212 := (Or.resolve_left (Or.imp q199 q208 (And.right (And.right q121))) q211 :); have q218 := (Cash.Proof.heqMul _ _ _ q212
     (Cash.Proof.mulL _ _ _ _ _ _ q86 q214 q217) :); have q224 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q196 (Cash.Proof.heqMul _ _ _ q218 q223) (@Cash.Proof.right0 ℝ _ q221 q222 _ _ _ (@Cash.Proof.left1 ℝ _ _ q99 q221 _ _
     (@Cash.Proof.ajs ℝ _ q99 q221) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ q222)) :); have q230 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q181 q224 (Cash.Proof.right0 _ _ _ _ _ q228 q229) :);
     have q237 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q176 q230 q236 :); have q249 := (Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q164 q84 (Cash.Proof.mulR _ _ _ _ _ _ q240 q246 q248) :);
     have q258 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q249 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q250 q255 q257) :); have q259 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _
     (Cash.Proof.hmul _ _ _ _ _ q153 q164 q239) q258 (@Cash.Proof.right1 ℝ _ q256 _ _ q254 _ (@Cash.Proof.right0 ℝ _ q253 q254 _ _ q254 (@Cash.Proof.cLeaf ℝ _ q244 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ q254))
     (@Cash.Proof.aj ℝ _ q256 q254)) :); have q270 := (Cash.Proof.hmul _ _ _ _ _ q76 (@Cash.Proof.hpos ℝ q6 (⟨4, 0, 0⟩) rfl) q269 :); have q271 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q262 q270
     (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) :); have q272 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q259 q271 (@Cash.Proof.both ℝ _ q256 q254 _ _ _ _ _
     (@Cash.Proof.right1 ℝ _ _ _ q256 _ _ (@Cash.Proof.ajs ℝ _ q256 _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ q254 _) (@Cash.Proof.aj ℝ _ _ _)) :); have q285 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q237 q272
     (Cash.Proof.left0 _ _ _ _ _ q283 q284) :); have q296 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q212 q291) (Cash.Proof.mulL _ _ _ _ _ _ q292 q293 q295) :); have q297 := (Cash.Proof.hadd _ _ _ _ _ q296
     (Cash.Proof.heqMul _ _ _ q33 q36) (@Cash.Proof.both ℝ _ q294 _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ q294 _) (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) :); have q313 := (fun (q311 : Cash.Proof.Holds Cash.Proof.Kind.gt q140) =>
     Cash.Proof.hfalse (@Cash.Proof.hadd ℝ _ _ _ q140 _ _ q311 q158 q161) :); have q322 := (Cash.Proof.heqMul _ _ _ (Or.resolve_left (Or.imp q300 q309 q310) q313) (Cash.Proof.mulL _ _ _ _ _ _ q320 q315 q321) :);
     have q331 := (Cash.Proof.heqMul _ _ _ q322 (Cash.Proof.mulL _ _ _ _ _ _ q323 q328 q330) :); have q333 := (@Cash.Proof.hmul ℝ _ Cash.Proof.Kind.gt Cash.Proof.Kind.gt q319 (Cash.Proof.leaf ⟨3, 0, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf
     ⟨3, 0, 1⟩ q55) q167 (@Cash.Proof.hpos ℝ q6 (⟨3, 0, 1⟩) rfl) q332 :); have q338 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q333 q331 (Cash.Proof.right1 _ _ _ _ _ q336 q337) :);
     have q345 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q297 q338 (Cash.Proof.left1 _ _ _ _ _ q343 q344) :); have q355 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q285 q345
     (Cash.Proof.both _ _ _ _ _ _ _ q350 q353 q354) :); have q366 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q114 q355 q365 :); (Cash.Proof.hfalse q366 :)
   exact Classical.byContradiction q367)

private lemma length_dist (hd : 0 ≤ d) : |length (t+d) - length t| ≤ d := by
  have a := shorter t
  have b := shorter (t+d)
  unfold length at *
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := (t + d) ^ 2 + 1
   let q3 := √q2
   let q4 := t ^ 2 + 1
   let q5 := √q4
   let q6 := q3 - q5
   let q7 := |q6|
   let q9 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q10 := Cash.Proof.pre q5 1 Cash.Proof.eps
   let q11 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
   let q12 := Cash.Proof.pre q3 1 Cash.Proof.eps
   let q13 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
   have q14 := @Cash.Proof.cLeaf ℝ q9 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q9 q5) q14
   let q16 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
   let q17 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
   have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q3) q15 (@Cash.Proof.ajs ℝ q9 q16 q17)
   have q19 := @Cash.Proof.cLeaf ℝ q9 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q20 := @Cash.Proof.cLeaf ℝ q9 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q21 := Cash.Proof.both _ _ _ _ _ _ _ q19 q20 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q22 := @Cash.Proof.cLeaf ℝ q9 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q23 := Cash.Proof.both _ _ _ _ _ _ _ q14 q22 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q24 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normNeg _ _ _ q18 q21) q23
   have q25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q7) q24 (@Cash.Proof.right0 ℝ _ q17 q16 _ _ _ (@Cash.Proof.ajs ℝ _ _ q17) (@Cash.Proof.aj ℝ _ _ q16))
   have q26 := And.right (And.right (@Cash.Rules.abs_rule ℝ q9 q6))
   have q27 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q25 (And.left q26)
   let q28 := |t + d|
   let q29 := Cash.Proof.pre q28 1 Cash.Proof.eps
   have q30 := @Cash.Proof.cLeaf ℝ q9 q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q31 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q9 q28) q30
   have q32 := @Cash.Proof.ajs ℝ q9 q16 (Cash.Proof.leaf ⟨0, 1, 0⟩ q29)
   have q33 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q3) q31 q32
   have q34 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q33 b
   have q35 := Cash.Proof.preR q28 _ _ _ 1 (@Cash.Proof.epsR ℝ q9 q10)
   have q36 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q35 rfl
   have q37 := Cash.Proof.preL q7 _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q29)
   have q38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q37 rfl
   let q39 := Cash.Proof.pre q28 1 q10
   let q40 := Cash.Proof.pre q7 1 q29
   let q41 := Cash.Proof.leaf ⟨0, 1, 0⟩ q40
   have q42 := @Cash.Proof.ajs ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q39) q41
   have q43 := Cash.Proof.preR q3 _ _ _ 1 (@Cash.Proof.epsR ℝ q9 q10)
   have q44 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q43 rfl
   have q45 := Cash.Proof.preL q7 _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q12)
   have q46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q45 rfl
   let q47 := Cash.Proof.pre q3 1 q10
   let q48 := Cash.Proof.leaf ⟨0, 1, 0⟩ q47
   let q49 := Cash.Proof.pre q7 1 q12
   let q50 := Cash.Proof.leaf ⟨1, 0, 0⟩ q49
   have q51 := Cash.Proof.mulL _ _ _ _ _ _ q44 q46 (@Cash.Proof.aj ℝ q9 q48 q50)
   have q52 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q36 q38 q42) q51 (@Cash.Proof.aj ℝ _ _ _)
   have q53 := Cash.Proof.preR q28 _ _ _ 1 (@Cash.Proof.epsR ℝ q9 q12)
   have q54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q53 rfl
   have q55 := Cash.Proof.preB q3 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps)
   have q56 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q55 rfl
   let q57 := Cash.Proof.pre q28 1 q12
   let q58 := Cash.Proof.pre q3 2 Cash.Proof.eps
   let q59 := Cash.Proof.leaf ⟨1, 0, 0⟩ q58
   have q60 := @Cash.Proof.ajs ℝ q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ q57) q59
   have q61 := Cash.Proof.mulL _ _ _ _ _ _ q52 (Cash.Proof.mulR _ _ _ _ _ _ q54 q56 q60) (@Cash.Proof.both ℝ _ _ _ q59 _ _ _ _ (@Cash.Proof.left1 ℝ _ q41 _ q59 _ _ (@Cash.Proof.aj ℝ _ _ q59) (@Cash.Proof.aj ℝ _ q41 _))
     (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q35 rfl
   have q63 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q43 rfl
   let q64 := Cash.Proof.leaf ⟨0, 1, 0⟩ q39
   let q65 := Cash.Proof.leaf ⟨1, 0, 0⟩ q47
   have q66 := Cash.Proof.mulR _ _ _ _ _ _ q62 q63 (@Cash.Proof.aj ℝ q9 q64 q65)
   have q67 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q53 rfl
   have q68 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q55 rfl
   let q69 := Cash.Proof.leaf ⟨1, 0, 0⟩ q57
   let q70 := Cash.Proof.leaf ⟨0, 1, 0⟩ q58
   have q71 := Cash.Proof.mulR _ _ _ _ _ _ q67 q68 (@Cash.Proof.ajs ℝ q9 q69 q70)
   let q72 := Cash.Proof.node q64 q70
   let q73 := Cash.Proof.node q65 q69
   have q74 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q64 q70) (@Cash.Proof.aj ℝ q9 q65 q69) (@Cash.Proof.aj ℝ q9 q72 q73)
   have q76 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q9) (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q77 := @Cash.Proof.azr ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre d 1 Cash.Proof.eps))
   have q78 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 d) q76 q77
   have q79 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q78 hd
   let q80 := Cash.Proof.pre t 1 Cash.Proof.eps
   have q81 := @Cash.Proof.cLeaf ℝ q9 q80 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q82 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q9 t) q81
   have q83 := @Cash.Proof.cLeaf ℝ q9 q80 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q84 := Cash.Proof.pre |t| 1 Cash.Proof.eps
   have q85 := @Cash.Proof.ajs ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q84) (Cash.Proof.leaf ⟨1, 0, 0⟩ q80)
   have q86 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 (|t|)) (Cash.Proof.normNeg _ _ _ q82 q83) q85
   have q87 := And.right (And.right (@Cash.Rules.abs_rule ℝ q9 t))
   have q88 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q86 (And.left q87)
   have q89 := Cash.Proof.preL d _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q80)
   have q90 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q89 rfl
   have q91 := Cash.Proof.preL d _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q84)
   have q92 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q91 rfl
   have q93 := Cash.Proof.mulR _ _ _ _ _ _ q90 q92 (@Cash.Proof.aj ℝ _ _ _)
   have q96 := Cash.Proof.preB t _ _ _ 1 1 (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps)
   have q97 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q96 rfl
   have q98 := Cash.Proof.preR d _ _ _ 1 (@Cash.Proof.epsR ℝ q9 q80)
   have q99 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q98 rfl
   have q100 := Cash.Proof.mulR _ _ _ _ _ _ q97 q99 (@Cash.Proof.ajs ℝ _ _ _)
   have q101 := Cash.Proof.preB d _ _ _ 1 1 (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps)
   have q102 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q101 rfl
   have q103 := Cash.Proof.mulR _ _ _ _ _ _ q90 q102 (@Cash.Proof.aj ℝ _ _ _)
   let q104 := Cash.Proof.pre d 1 q80
   have q105 := @Cash.Proof.aLeaf ℝ q9 q104 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   let q106 := Cash.Proof.pre t 2 Cash.Proof.eps
   let q107 := Cash.Proof.leaf ⟨1, 0, 0⟩ q106
   let q108 := Cash.Proof.pre d 2 Cash.Proof.eps
   let q109 := Cash.Proof.leaf ⟨1, 0, 0⟩ q108
   have q110 := Cash.Proof.both _ _ _ _ _ _ _ q105 (@Cash.Proof.aj ℝ q9 q107 q109) (@Cash.Proof.aj ℝ _ _ _)
   have q111 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne ℝ _ _ _ (@Cash.Proof.normAdd ℝ _ t d _ _ _ (@Cash.Proof.normAtom ℝ q9 t) (@Cash.Proof.normAtom ℝ q9 d) (@Cash.Proof.aj ℝ _ _ _)))
     (Cash.Proof.mulL _ _ _ _ _ _ q100 q103 q110)
   have q112 := Cash.Proof.normAdd _ _ _ _ _ q111 (@Cash.Proof.normOne ℝ q9) (@Cash.Proof.ajs ℝ _ _ _)
   have q113 := @Cash.Proof.cLeaf ℝ q9 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q114 := @Cash.Proof.cLeaf ℝ q9 q104 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q115 := @Cash.Proof.cLeaf ℝ q9 q106 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q116 := @Cash.Proof.cLeaf ℝ q9 q108 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q117 := Cash.Proof.both _ _ _ _ _ _ _ q115 q116 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q118 := Cash.Proof.both _ _ _ _ _ _ _ q114 q117 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q119 := Cash.Proof.both _ _ _ _ _ _ _ q113 q118 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q120 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q9) (Cash.Proof.normNeg _ _ _ q112 q119) (@Cash.Proof.azl ℝ _ _)
   have q122 := fun (q95 : q2 < 0) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q120 q95
   let q124 := Cash.Proof.node q109 q70
   have q125 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q109 q70) (@Cash.Proof.aj ℝ q9 q107 q124)
   let q126 := Cash.Proof.leaf ⟨2, 0, 0⟩ q104
   let q127 := Cash.Proof.node q107 q124
   have q128 := Cash.Proof.left1 _ _ _ _ _ q125 (@Cash.Proof.aj ℝ q9 q126 q127)
   have q129 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node q126 q127)
   have q130 := Cash.Proof.normSub _ _ _ _ _ q112 (@Cash.Proof.normNeg ℝ _ _ q59 q70 (@Cash.Proof.powDouble ℝ _ q3 1 q16 q59 (@Cash.Proof.normPowOne ℝ _ q3 q16 (@Cash.Proof.normAtom ℝ q9 q3)) q56) (@Cash.Proof.cLeaf ℝ _ q58 _ _ rfl))
     (Cash.Proof.left1 _ _ _ _ _ q128 q129)
   have q132 := fun (q123 : (q3 ^ 2 = q2 :)) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q130 q123
   have q133 := And.left (And.right (And.right (Cash.Rules.realSqrt q2)))
   let q135 := Cash.Proof.leaf ⟨0, 2, 0⟩ q104
   let q136 := Cash.Proof.leaf ⟨0, 1, 0⟩ q106
   let q137 := Cash.Proof.leaf ⟨0, 1, 0⟩ q108
   have q138 := @Cash.Proof.cLeaf ℝ q9 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q139 := @Cash.Proof.cLeaf ℝ q9 q104 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q140 := @Cash.Proof.cLeaf ℝ q9 q106 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q141 := @Cash.Proof.cLeaf ℝ q9 q108 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q142 := Cash.Proof.both _ _ _ _ _ _ _ q140 q141 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q143 := Cash.Proof.both _ _ _ _ _ _ _ q139 q142 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q144 := Cash.Proof.both _ _ _ _ _ _ _ q138 q143 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q146 := fun (q134 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.node q135 (Cash.Proof.node q136 q137)))) =>
     have q145 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q134 (@Cash.Proof.hadd ℝ _ _ _ _ _ _ (@Cash.Proof.hpos ℝ _ _ rfl) (@Cash.Proof.hsq ℝ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q100 q103 q110)) (@Cash.Proof.aj ℝ _ _ _)) q144 :);
     (Cash.Proof.hfalse q145 :)
   have q147 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
   have q148 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q9 q104) rfl
   have q149 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q9 q106) rfl
   have q150 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q9 q108) rfl
   have q151 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q58) (@Eq.refl Bool true)
   have q152 := @Cash.Proof.mulL ℝ _ q109 q70 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q137 q59 (Cash.Proof.node q137 q59) q150 q151 (@Cash.Proof.aj ℝ q9 q137 q59)
   have q153 := @Cash.Proof.aj ℝ q9 q136 (Cash.Proof.node q137 q59)
   have q154 := Cash.Proof.mulL _ _ _ _ _ _ q148 (Cash.Proof.mulL _ _ _ _ _ _ q149 q152 q153) (@Cash.Proof.aj ℝ _ q135 _)
   have q155 := Cash.Proof.mulL _ _ _ _ _ _ q147 q154 (@Cash.Proof.aj ℝ _ _ _)
   have q156 := Cash.Proof.heqMul _ _ _ (Or.resolve_left (Or.imp q122 q132 q133) q146) q155
   have q157 := @Cash.Proof.aLeaf ℝ q9 q104 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
   have q158 := @Cash.Proof.cLeaf ℝ q9 q58 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q159 := Cash.Proof.node q137 q64
   have q160 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q9 q64 q137) q158 (@Cash.Proof.azr ℝ q9 q159)
   let q161 := Cash.Proof.pre d 1 q84
   let q162 := Cash.Proof.leaf ⟨1, 0, 0⟩ q161
   have q163 := Cash.Proof.left0 _ _ _ _ _ q160 (@Cash.Proof.aj ℝ q9 q159 q162)
   let q164 := Cash.Proof.node q159 q162
   have q165 := Cash.Proof.right1 _ _ _ _ _ q163 (@Cash.Proof.aj ℝ q9 q136 q164)
   have q166 := Cash.Proof.both _ _ _ _ _ _ _ q157 q165 (@Cash.Proof.aj ℝ _ _ _)
   let q167 := Cash.Proof.leaf ⟨0, 1, 0⟩ q104
   let q168 := Cash.Proof.node q167 (Cash.Proof.node q136 q164)
   have q169 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q168
   have q170 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q168) q73
   have q171 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q166 q169) q170
   have q173 := @Cash.Proof.cLeaf ℝ q9 q84 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q174 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q9 (|t|)) q173
   have q175 := @Cash.Proof.aj ℝ q9 q11 (Cash.Proof.leaf ⟨0, 1, 0⟩ q84)
   have q176 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q5) q174 q175
   have q177 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q176 a
   have q178 := Cash.Proof.preB q5 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps)
   have q179 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q178 rfl
   have q180 := Cash.Proof.preL q7 _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q10)
   have q181 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q180 rfl
   let q182 := Cash.Proof.pre q5 2 Cash.Proof.eps
   let q183 := Cash.Proof.leaf ⟨0, 1, 0⟩ q182
   let q184 := Cash.Proof.pre q7 1 q10
   let q185 := Cash.Proof.leaf ⟨1, 0, 0⟩ q184
   have q186 := Cash.Proof.mulL _ _ _ _ _ _ q179 q181 (@Cash.Proof.ajs ℝ q9 q183 q185)
   have q187 := Cash.Proof.preR (|t|) _ _ _ 1 (@Cash.Proof.epsR ℝ q9 q10)
   have q188 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q187 rfl
   have q189 := Cash.Proof.preL q7 _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q84)
   have q190 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q189 rfl
   let q191 := Cash.Proof.pre |t| 1 q10
   let q192 := Cash.Proof.leaf ⟨1, 0, 0⟩ q191
   let q193 := Cash.Proof.pre q7 1 q84
   let q194 := Cash.Proof.leaf ⟨0, 1, 0⟩ q193
   have q195 := Cash.Proof.mulL _ _ _ _ _ _ q188 q190 (@Cash.Proof.aj ℝ q9 q192 q194)
   let q196 := Cash.Proof.node q185 q183
   have q197 := @Cash.Proof.aj ℝ q9 q196 (Cash.Proof.node q192 q194)
   have q198 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q10)
   have q199 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q198 rfl
   have q200 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q84)
   have q201 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q200 rfl
   let q202 := Cash.Proof.pre q3 1 q84
   let q203 := Cash.Proof.leaf ⟨0, 1, 0⟩ q202
   have q204 := Cash.Proof.mulR _ _ _ _ _ _ q199 q201 (@Cash.Proof.ajs ℝ q9 q65 q203)
   let q205 := Cash.Proof.node q65 q192
   have q206 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q9 q192 q65) (@Cash.Proof.aj ℝ q9 q205 q194)
   have q207 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q196 q203) (Cash.Proof.node q205 q194)
   have q208 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q196 q203) q206 q207
   have q209 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q186 q195 q197) q204 q208
   have q210 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q9 q202) (@Eq.refl Bool true)
   have q211 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q9 q184) (@Eq.refl Bool true)
   have q212 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q9 q182) (@Eq.refl Bool true)
   let q213 := Cash.Proof.leaf ⟨1, 0, 1⟩ q184
   let q214 := Cash.Proof.leaf ⟨0, 1, 1⟩ q182
   have q215 := Cash.Proof.mulL _ _ _ _ _ _ q211 q212 (@Cash.Proof.aj ℝ q9 q213 q214)
   have q216 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q213 q214) (Cash.Proof.leaf ⟨0, 1, 1⟩ q202)
   have q217 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q9 q193) (@Eq.refl Bool true)
   have q218 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q9 q47) (@Eq.refl Bool true)
   have q219 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q9 q191) (@Eq.refl Bool true)
   let q220 := Cash.Proof.leaf ⟨1, 0, 1⟩ q47
   let q221 := Cash.Proof.leaf ⟨1, 0, 1⟩ q191
   have q222 := Cash.Proof.mulL _ _ _ _ _ _ q218 q219 (@Cash.Proof.aj ℝ q9 q220 q221)
   let q223 := Cash.Proof.leaf ⟨0, 1, 1⟩ q193
   have q224 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q220 q221) q223
   have q225 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q215 q210 q216) (Cash.Proof.mulL _ _ _ _ _ _ q222 q217 q224) (@Cash.Proof.aj ℝ _ _ _)
   have q226 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q27 q177 q209) (@Cash.Proof.hpos ℝ q9 (⟨1, 0, 1⟩) rfl) q225
   have q227 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre d 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q228 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q9 d) q227
   have q229 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q7) q228 (@Cash.Proof.aj ℝ _ _ _)
   have q231 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q28) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAdd ℝ _ t d _ _ _ (@Cash.Proof.normAtom ℝ q9 t) (@Cash.Proof.normAtom ℝ q9 d) (@Cash.Proof.aj ℝ _ _ _))
     (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q81 q227 (@Cash.Proof.azl ℝ q9 Cash.Proof.z))) (@Cash.Proof.aj ℝ _ _ _)
   have q232 := And.left (And.right (@Cash.Rules.abs_rule ℝ q9 (t + d)))
   have q233 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q231 q232
   have q234 := Cash.Proof.preL q7 _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q80)
   have q235 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q234 rfl
   let q236 := Cash.Proof.pre q7 1 Cash.Proof.eps
   have q237 := Cash.Proof.preR d _ _ _ 1 (@Cash.Proof.epsR ℝ q9 q236)
   have q238 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q237 (@Eq.refl Bool true)
   let q239 := Cash.Proof.pre q7 1 q80
   let q240 := Cash.Proof.leaf ⟨0, 1, 0⟩ q239
   let q241 := Cash.Proof.pre d 1 q236
   let q242 := Cash.Proof.leaf ⟨0, 1, 0⟩ q241
   have q243 := Cash.Proof.mulR _ _ _ _ _ _ q235 q238 (@Cash.Proof.aj ℝ q9 q240 q242)
   have q244 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q37 rfl
   let q245 := Cash.Proof.leaf ⟨1, 0, 0⟩ q40
   let q246 := Cash.Proof.node q240 q242
   have q247 := Cash.Proof.mulR _ _ _ _ _ _ q244 q243 (@Cash.Proof.aj ℝ q9 q245 q246)
   have q248 := Cash.Proof.preL d _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q29)
   have q249 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q248 rfl
   have q250 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q89 rfl
   have q251 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q101 rfl
   have q252 := Cash.Proof.mulR _ _ _ _ _ _ q250 q251 (@Cash.Proof.aj ℝ _ _ q109)
   let q253 := Cash.Proof.pre d 1 q29
   let q254 := Cash.Proof.leaf ⟨0, 1, 0⟩ q253
   let q255 := Cash.Proof.leaf ⟨1, 0, 0⟩ q104
   have q256 := @Cash.Proof.ajs ℝ q9 q254 (Cash.Proof.node q255 q109)
   let q257 := Cash.Proof.node q245 q255
   have q258 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q245 q255) (@Cash.Proof.aj ℝ q9 q257 q109)
   let q259 := Cash.Proof.node q257 q109
   have q260 := @Cash.Proof.aj ℝ q9 q259 (Cash.Proof.node q246 q254)
   have q261 := Cash.Proof.both _ _ _ _ _ _ _ q258 (@Cash.Proof.aj ℝ q9 q246 q254) q260
   have q262 := Cash.Proof.mulL _ _ _ _ _ _ q247 (Cash.Proof.mulR _ _ _ _ _ _ q249 q252 q256) q261
   have q263 := And.left (And.right (@Cash.Rules.abs_rule ℝ q9 q6))
   have q264 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q7 q6 _ _ _ (@Cash.Proof.normAtom ℝ q9 q7) (Cash.Proof.normNeg _ _ _ q18 q21) (@Cash.Proof.right0 ℝ _ q11 q13 _ _ _ (@Cash.Proof.ajs ℝ _ _ q11)
     (@Cash.Proof.aj ℝ _ _ q13))) q263
   have q265 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q178 rfl
   let q266 := Cash.Proof.leaf ⟨1, 0, 0⟩ q182
   have q267 := Cash.Proof.mulL _ _ _ _ _ _ q265 q181 (@Cash.Proof.ajs ℝ q9 q266 q185)
   have q268 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q187 rfl
   let q269 := Cash.Proof.leaf ⟨0, 1, 0⟩ q191
   have q270 := Cash.Proof.mulL _ _ _ _ _ _ q268 q190 (@Cash.Proof.aj ℝ q9 q269 q194)
   let q271 := Cash.Proof.node q185 q266
   have q272 := @Cash.Proof.aj ℝ q9 q271 (Cash.Proof.node q269 q194)
   have q273 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q198 rfl
   have q274 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q200 rfl
   let q275 := Cash.Proof.leaf ⟨1, 0, 0⟩ q202
   have q276 := Cash.Proof.mulR _ _ _ _ _ _ q273 q274 (@Cash.Proof.ajs ℝ q9 q48 q275)
   let q277 := Cash.Proof.node q48 q269
   have q278 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q9 q269 q48) (@Cash.Proof.aj ℝ q9 q277 q194)
   have q279 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q271 q275) (Cash.Proof.node q277 q194)
   have q280 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q271 q275) q278 q279
   have q281 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q267 q270 q272) q276 q280
   have q282 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q9 q202) rfl
   have q283 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q9 q182) rfl
   let q284 := Cash.Proof.leaf ⟨1, 0, 1⟩ q182
   have q285 := Cash.Proof.mulL _ _ _ _ _ _ q211 q283 (@Cash.Proof.aj ℝ q9 q213 q284)
   let q286 := Cash.Proof.node q213 q284
   let q287 := Cash.Proof.leaf ⟨1, 0, 1⟩ q202
   have q288 := Cash.Proof.mulL _ _ _ _ _ _ q285 q282 (@Cash.Proof.aj ℝ q9 q286 q287)
   have q289 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q9 q47) rfl
   have q290 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q9 q191) rfl
   let q291 := Cash.Proof.leaf ⟨0, 1, 1⟩ q47
   let q292 := Cash.Proof.leaf ⟨0, 1, 1⟩ q191
   have q293 := Cash.Proof.mulL _ _ _ _ _ _ q289 q290 (@Cash.Proof.aj ℝ q9 q291 q292)
   let q294 := Cash.Proof.node q291 q292
   have q295 := Cash.Proof.mulL _ _ _ _ _ _ q293 q217 (@Cash.Proof.aj ℝ q9 q294 q223)
   have q296 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q286 q287) (Cash.Proof.node q294 q223)
   have q297 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q264 q177 q281) (@Cash.Proof.hpos ℝ q9 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q288 q295 q296)
   let q298 := Cash.Proof.node q109 q287
   have q299 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q109 q287) (@Cash.Proof.aj ℝ q9 q257 q298)
   let q300 := Cash.Proof.node q257 q298
   have q301 := Cash.Proof.right1 _ _ _ _ _ q299 (@Cash.Proof.aj ℝ q9 q286 q300)
   let q302 := Cash.Proof.node q240 q294
   let q303 := Cash.Proof.node q223 q242
   have q304 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q240 q294) (@Cash.Proof.ajs ℝ q9 q242 q223) (@Cash.Proof.aj ℝ q9 q302 q303)
   let q305 := Cash.Proof.node q302 q303
   have q306 := Cash.Proof.left0 _ _ _ _ _ q304 (@Cash.Proof.aj ℝ q9 q305 q254)
   have q307 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q286 q300) (Cash.Proof.node q305 q254)
   let q310 := |q6|
   have q311 := @Cash.Proof.cLeaf ℝ q9 q236 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q312 := Cash.Proof.leaf ⟨1, 0, 0⟩ q236
   let q313 := Cash.Proof.leaf ⟨0, 1, 0⟩ q236
   have q314 := @Cash.Proof.normNeg ℝ _ q7 q312 q313 (@Cash.Proof.normAtom ℝ q9 q7) q311
   let q315 := Cash.Proof.node q17 q313
   have q316 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q17 q313) (@Cash.Proof.aj ℝ q9 q315 q16)
   have q318 := fun (q309 : q310 = q6) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q18 q314 q316) q309
   have q321 := fun (q319 : q310 = -q6) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ q7 _ q313 _ (Cash.Proof.normNeg _ _ _ q18 q21) q314 (@Cash.Proof.left0 ℝ _ q11 q13 q313 _ _ (@Cash.Proof.aj ℝ _ q11 q313)
     (@Cash.Proof.aj ℝ _ _ q13))) q319
   have q327 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q180 rfl
   let q328 := Cash.Proof.leaf ⟨0, 1, 0⟩ q184
   have q329 := Cash.Proof.mulL _ _ _ _ _ _ q265 q327 (@Cash.Proof.ajs ℝ q9 q266 q328)
   let q330 := Cash.Proof.node q328 q266
   have q331 := Cash.Proof.mulL _ _ _ _ _ _ q329 q273 (@Cash.Proof.aj ℝ q9 q330 q48)
   have q332 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q9 q47) rfl
   have q333 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q9 q184) rfl
   have q334 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q182) rfl
   let q335 := Cash.Proof.leaf ⟨0, 2, 0⟩ q184
   let q336 := Cash.Proof.leaf ⟨2, 0, 0⟩ q182
   have q337 := Cash.Proof.mulL _ _ _ _ _ _ q333 q334 (@Cash.Proof.aj ℝ q9 q335 q336)
   let q338 := Cash.Proof.leaf ⟨0, 2, 0⟩ q47
   have q339 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q335 q336) q338
   have q341 := @Cash.Proof.aLeaf ℝ q9 q47 (⟨0, 1, 1⟩) (⟨0, 2, 0⟩) (⟨0, 5, 1⟩) rfl
   let q342 := Cash.Proof.leaf ⟨0, 5, 1⟩ q47
   have q343 := Cash.Proof.left0 _ _ _ _ _ q341 (@Cash.Proof.aj ℝ q9 q342 q292)
   let q344 := Cash.Proof.node q342 q292
   have q345 := Cash.Proof.left1 _ _ _ _ _ q343 (@Cash.Proof.aj ℝ q9 q240 q344)
   let q346 := Cash.Proof.node q240 q344
   have q347 := Cash.Proof.left0 _ _ _ _ _ q345 (@Cash.Proof.aj ℝ q9 q346 q303)
   let q348 := Cash.Proof.node q346 q303
   have q349 := Cash.Proof.left0 _ _ _ _ _ q347 (@Cash.Proof.aj ℝ q9 q348 q254)
   have q350 := @Cash.Proof.aLeaf ℝ q9 q184 (⟨1, 0, 1⟩) (⟨0, 2, 0⟩) (⟨0, 3, 1⟩) rfl
   have q351 := @Cash.Proof.aLeaf ℝ q9 q182 (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨5, 0, 1⟩) rfl
   let q352 := Cash.Proof.leaf ⟨0, 3, 1⟩ q184
   let q353 := Cash.Proof.leaf ⟨5, 0, 1⟩ q182
   have q354 := Cash.Proof.both _ _ _ _ _ _ _ q350 q351 (@Cash.Proof.aj ℝ q9 q352 q353)
   let q355 := Cash.Proof.node q352 q353
   have q356 := Cash.Proof.left0 _ _ _ _ _ q354 (@Cash.Proof.aj ℝ q9 q355 q300)
   have q357 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q355 q300) (Cash.Proof.node q348 q254)
   have q359 := @Cash.Proof.aLeaf ℝ q9 q184 (⟨1, 0, 1⟩) (⟨0, 3, 1⟩) (⟨0, 1, 0⟩) rfl
   have q360 := @Cash.Proof.aLeaf ℝ q9 q182 (⟨0, 1, 1⟩) (⟨5, 0, 1⟩) (⟨2, 0, 0⟩) rfl
   have q361 := @Cash.Proof.both ℝ _ q213 q214 q352 q353 q328 q336 (Cash.Proof.node q328 q336) q359 q360 (@Cash.Proof.aj ℝ q9 q328 q336)
   have q362 := @Cash.Proof.cLeaf ℝ q9 q202 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q363 := @Cash.Proof.right1 ℝ _ q109 q287 (Cash.Proof.leaf ⟨0, 1, 1⟩ q202) Cash.Proof.z q109 q362 (@Cash.Proof.azr ℝ q9 q109)
   have q364 := Cash.Proof.right1 _ _ _ _ _ q363 (@Cash.Proof.aj ℝ q9 q257 q109)
   have q365 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q328 q336) q259
   have q366 := @Cash.Proof.aLeaf ℝ q9 q47 (⟨1, 0, 1⟩) (⟨0, 5, 1⟩) (⟨0, 2, 0⟩) rfl
   have q367 := @Cash.Proof.cLeaf ℝ q9 q191 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q368 := @Cash.Proof.both ℝ _ q220 q221 q342 q292 q338 Cash.Proof.z q338 q366 q367 (@Cash.Proof.azr ℝ q9 q338)
   let q369 := Cash.Proof.node q240 q338
   have q370 := @Cash.Proof.right1 ℝ _ q240 q344 (Cash.Proof.node q220 q221) q338 q369 q368 (@Cash.Proof.aj ℝ q9 q240 q338)
   have q371 := @Cash.Proof.aLeaf ℝ q9 q193 (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) rfl
   let q372 := Cash.Proof.node q194 q242
   have q373 := @Cash.Proof.right0 ℝ _ q223 q242 q223 q194 q372 q371 (@Cash.Proof.aj ℝ q9 q194 q242)
   have q374 := Cash.Proof.both _ _ _ _ _ _ _ q370 q373 (@Cash.Proof.aj ℝ q9 q369 q372)
   have q375 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q369 q372) q254
   have q376 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q361 q364 q365) (Cash.Proof.right0 _ _ _ _ _ q374 q375) (@Cash.Proof.aj ℝ _ _ _)
   have q378 := @Cash.Proof.cLeaf ℝ q9 q104 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q379 := @Cash.Proof.right1 ℝ _ q245 q255 q167 Cash.Proof.z q245 q378 (@Cash.Proof.azr ℝ q9 q245)
   have q380 := @Cash.Proof.left0 ℝ _ q137 q64 q109 Cash.Proof.z q64 q141 (@Cash.Proof.azl ℝ q9 q64)
   let q381 := Cash.Proof.node q64 q162
   have q382 := @Cash.Proof.left0 ℝ _ q159 q162 q109 q64 q381 q380 (@Cash.Proof.aj ℝ q9 q64 q162)
   have q383 := Cash.Proof.left1 _ _ _ _ _ q382 (@Cash.Proof.aj ℝ q9 q136 q381)
   let q384 := Cash.Proof.node q136 q381
   have q385 := Cash.Proof.both _ _ _ _ _ _ _ q379 q383 (@Cash.Proof.aj ℝ q9 q245 q384)
   have q386 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q328
   let q387 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q328
   have q388 := Cash.Proof.right0 _ _ _ _ _ q386 (@Cash.Proof.aj ℝ q9 q387 q336)
   have q389 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q387 q336) (Cash.Proof.node q245 q384)
   have q390 := @Cash.Proof.aLeaf ℝ q9 q47 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
   let q391 := Cash.Proof.node q240 q48
   have q392 := @Cash.Proof.right1 ℝ _ q240 q338 q65 q48 q391 q390 (@Cash.Proof.aj ℝ q9 q240 q48)
   have q393 := Cash.Proof.right0 _ _ _ _ _ q392 (@Cash.Proof.aj ℝ q9 q391 q372)
   have q394 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q391 q372) (Cash.Proof.node q69 q254)
   have q395 := Cash.Proof.both _ _ _ _ _ _ _ q393 (@Cash.Proof.aj ℝ q9 q69 q254) q394
   have q396 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q388 q385 q389) q395 (@Cash.Proof.aj ℝ _ _ _)
   have q398 := @Cash.Proof.preL ℝ _ d Cash.Proof.eps q236 q236 1 (@Cash.Proof.epsL ℝ q9 q236)
   have q399 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q398 (@Eq.refl Bool true)
   have q400 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q101 rfl
   let q401 := Cash.Proof.leaf ⟨1, 0, 0⟩ q241
   have q402 := Cash.Proof.mulR _ _ _ _ _ _ q399 q400 (@Cash.Proof.ajs ℝ q9 q401 q137)
   have q403 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre d 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q404 := Cash.Proof.both _ _ _ _ _ _ _ q83 q403 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q405 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAdd ℝ _ t d _ _ _ (@Cash.Proof.normAtom ℝ q9 t) (@Cash.Proof.normAtom ℝ q9 d) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q81 q227
     (@Cash.Proof.azl ℝ q9 Cash.Proof.z))) q404
   have q406 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q28) q405 (@Cash.Proof.aj ℝ _ _ _)
   have q407 := And.right (And.right (@Cash.Rules.abs_rule ℝ q9 (t + d)))
   have q408 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q406 (And.left q407)
   have q409 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q248 rfl
   have q410 := Cash.Proof.mulR _ _ _ _ _ _ q409 q103 (@Cash.Proof.ajs ℝ _ _ _)
   have q412 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q234 rfl
   have q413 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q189 rfl
   let q414 := Cash.Proof.leaf ⟨1, 0, 0⟩ q239
   let q415 := Cash.Proof.leaf ⟨1, 0, 0⟩ q193
   have q416 := Cash.Proof.mulR _ _ _ _ _ _ q412 q413 (@Cash.Proof.aj ℝ q9 q414 q415)
   have q417 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q89 rfl
   have q418 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q91 rfl
   have q419 := Cash.Proof.mulR _ _ _ _ _ _ q417 q418 (@Cash.Proof.aj ℝ _ q167 _)
   let q420 := Cash.Proof.node q414 q415
   let q421 := Cash.Proof.leaf ⟨0, 1, 0⟩ q161
   have q422 := @Cash.Proof.ajs ℝ q9 q420 (Cash.Proof.node q167 q421)
   have q425 := Cash.Proof.both _ _ _ _ _ _ _ q113 q115 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q426 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ q107 _ _ (@Cash.Proof.powDouble ℝ _ t 1 _ q107 (@Cash.Proof.normPowOne ℝ _ t _ (@Cash.Proof.normAtom ℝ q9 t)) q97) (@Cash.Proof.normOne ℝ q9)
     (@Cash.Proof.ajs ℝ _ q107 _)) q425
   have q427 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q9) q426 (@Cash.Proof.azl ℝ _ _)
   have q429 := fun (q424 : q4 < 0) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q427 q424
   have q431 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q9 t)
   have q432 := @Cash.Proof.ajs ℝ q9 q107 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
   have q433 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q431 q97) (@Cash.Proof.normOne ℝ q9) q432
   have q434 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q9 q5)
   have q435 := @Cash.Proof.cLeaf ℝ q9 q182 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q436 := @Cash.Proof.normNeg ℝ _ (q5 ^ 2 :) q266 q183 (Cash.Proof.powDouble _ _ _ _ q434 q265) q435
   have q437 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q183
   let q438 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q183
   have q439 := Cash.Proof.left0 _ _ _ _ _ q437 (@Cash.Proof.aj ℝ q9 q438 q107)
   have q441 := fun (q430 : (q5 ^ 2 = q4 :)) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q433 q436 q439) q430
   have q442 := And.left (And.right (And.right (Cash.Rules.realSqrt q4)))
   have q444 := Cash.Proof.both _ _ _ _ _ _ _ q138 q140 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q445 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q107
   have q446 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q9 (⟨1, 0, 0⟩) rfl) (Cash.Proof.hsq _ _ q97) q445
   have q448 := fun (q443 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q136)) => have q447 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q443 q446 q444 :); (Cash.Proof.hfalse q447 :)
   let q449 := Cash.Proof.node q107 q421
   have q450 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q9 q421 q107) (@Cash.Proof.aj ℝ q9 q167 q449)
   let q451 := Cash.Proof.node q167 q449
   have q452 := Cash.Proof.right1 _ _ _ _ _ q450 (@Cash.Proof.aj ℝ q9 q438 q451)
   have q453 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q438 q451) q420
   have q455 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q43 rfl
   have q456 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q45 rfl
   have q457 := @Cash.Proof.mulL ℝ _ q11 q313 q13 q48 q50 (Cash.Proof.node q48 q50) q455 q456 (@Cash.Proof.aj ℝ q9 q48 q50)
   have q458 := @Cash.Proof.aj ℝ q9 q330 (Cash.Proof.node q48 q50)
   have q459 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q55 rfl
   have q460 := @Cash.Proof.mulR ℝ _ q11 q13 q13 q48 q59 (Cash.Proof.node q59 q48) q273 q459 (@Cash.Proof.ajs ℝ q9 q48 q59)
   have q461 := @Cash.Proof.aLeaf ℝ q9 q47 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   have q462 := @Cash.Proof.left0 ℝ _ q48 q50 q48 q338 (Cash.Proof.node q338 q50) q461 (@Cash.Proof.aj ℝ q9 q338 q50)
   have q463 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q330 q59) (Cash.Proof.node q338 q50)
   have q464 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q330 q59) q462 q463
   have q465 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q329 q457 q458) q460 q464
   have q466 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q184) rfl
   have q467 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q9 q182) rfl
   have q468 := @Cash.Proof.mulL ℝ _ q328 q266 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q185 q183 q196 q466 q467 (@Cash.Proof.aj ℝ q9 q185 q183)
   have q469 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q9 q58) rfl
   have q470 := @Cash.Proof.mulL ℝ _ q330 q59 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q196 q70 (Cash.Proof.node q196 q70) q468 q469 (@Cash.Proof.aj ℝ q9 q196 q70)
   have q471 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q47) rfl
   have q472 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q9 q49) (@Eq.refl Bool true)
   let q473 := Cash.Proof.leaf ⟨2, 0, 0⟩ q47
   let q474 := Cash.Proof.leaf ⟨0, 1, 0⟩ q49
   have q475 := Cash.Proof.mulL _ _ _ _ _ _ q471 q472 (@Cash.Proof.aj ℝ q9 q473 q474)
   have q476 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q196 q70) (Cash.Proof.node q473 q474)
   have q478 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q185
   have q479 := @Cash.Proof.aLeaf ℝ q9 q182 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   let q480 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q185
   let q481 := Cash.Proof.leaf ⟨0, 2, 0⟩ q182
   have q482 := Cash.Proof.both _ _ _ _ _ _ _ q478 q479 (@Cash.Proof.aj ℝ q9 q480 q481)
   let q483 := Cash.Proof.node q70 q421
   have q484 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q9 q421 q70) (@Cash.Proof.aj ℝ q9 q107 q483)
   let q485 := Cash.Proof.node q107 q483
   have q486 := Cash.Proof.left1 _ _ _ _ _ q484 (@Cash.Proof.aj ℝ q9 q167 q485)
   let q487 := Cash.Proof.node q480 q481
   let q488 := Cash.Proof.node q167 q485
   have q489 := Cash.Proof.both _ _ _ _ _ _ _ q482 q486 (@Cash.Proof.aj ℝ q9 q487 q488)
   let q490 := Cash.Proof.node q414 q473
   let q491 := Cash.Proof.node q415 q474
   have q492 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q414 q473) (@Cash.Proof.aj ℝ q9 q415 q474) (@Cash.Proof.aj ℝ q9 q490 q491)
   have q493 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q487 q488) (Cash.Proof.node q490 q491)
   have q495 := @Cash.Proof.cLeaf ℝ q9 q104 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q496 := @Cash.Proof.right0 ℝ _ q167 q485 q255 Cash.Proof.z q485 q495 (@Cash.Proof.azl ℝ q9 q485)
   have q497 := @Cash.Proof.right1 ℝ _ q487 q488 q255 q485 (Cash.Proof.node q487 q485) q496 (@Cash.Proof.aj ℝ q9 q487 q485)
   let q498 := Cash.Proof.node q491 q401
   have q499 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q9 q401 q491) (@Cash.Proof.aj ℝ q9 q490 q498)
   let q500 := Cash.Proof.node q490 q498
   let q501 := Cash.Proof.leaf ⟨1, 0, 0⟩ q253
   have q502 := Cash.Proof.left0 _ _ _ _ _ q499 (@Cash.Proof.aj ℝ q9 q500 q501)
   have q503 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q487 q485) (Cash.Proof.node q500 q501)
   have q505 := @Cash.Proof.cLeaf ℝ q9 q184 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q506 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q328 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q185 Cash.Proof.z Cash.Proof.z Cash.Proof.z q138 q505 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q507 := @Cash.Proof.cLeaf ℝ q9 q182 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q508 := @Cash.Proof.both ℝ _ q387 q336 q480 q481 Cash.Proof.z Cash.Proof.z Cash.Proof.z q506 q507 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q509 := @Cash.Proof.cLeaf ℝ q9 q161 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q510 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q64 q70) q509 (@Cash.Proof.azr ℝ q9 q72)
   have q511 := @Cash.Proof.both ℝ _ q136 q381 q107 q483 Cash.Proof.z q72 q72 q140 q510 (@Cash.Proof.azl ℝ q9 q72)
   have q512 := @Cash.Proof.left1 ℝ _ q245 q384 q485 q72 (Cash.Proof.node q245 q72) q511 (@Cash.Proof.aj ℝ q9 q245 q72)
   have q513 := Cash.Proof.both _ _ _ _ _ _ _ q508 q512 (@Cash.Proof.azl ℝ q9 (Cash.Proof.node q245 q72))
   have q514 := @Cash.Proof.cLeaf ℝ q9 q239 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q515 := @Cash.Proof.aLeaf ℝ q9 q47 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
   have q516 := @Cash.Proof.both ℝ _ q240 q48 q414 q473 Cash.Proof.z q65 q65 q514 q515 (@Cash.Proof.azl ℝ q9 q65)
   have q517 := @Cash.Proof.cLeaf ℝ q9 q193 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q518 := @Cash.Proof.right0 ℝ _ q415 q474 q194 Cash.Proof.z q474 q517 (@Cash.Proof.azl ℝ q9 q474)
   have q519 := @Cash.Proof.cLeaf ℝ q9 q241 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q520 := @Cash.Proof.both ℝ _ q194 q242 q491 q401 q474 Cash.Proof.z q474 q518 q519 (@Cash.Proof.azr ℝ q9 q474)
   have q521 := @Cash.Proof.both ℝ _ q391 q372 q490 q498 q65 q474 (Cash.Proof.node q65 q474) q516 q520 (@Cash.Proof.aj ℝ q9 q65 q474)
   have q522 := @Cash.Proof.cLeaf ℝ q9 q253 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q523 := @Cash.Proof.left1 ℝ _ q69 q254 q501 Cash.Proof.z q69 q522 (@Cash.Proof.azr ℝ q9 q69)
   have q524 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q65 q474) q69
   have q525 := Cash.Proof.both _ _ _ _ _ _ _ q513 (Cash.Proof.both _ _ _ _ _ _ _ q521 q523 q524) (@Cash.Proof.aj ℝ _ _ _)
   have q527 := @Cash.Proof.cLeaf ℝ q9 q40 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q528 := @Cash.Proof.cLeaf ℝ q9 q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q529 := @Cash.Proof.cLeaf ℝ q9 q58 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q530 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q39) q59 q64 q70 Cash.Proof.z Cash.Proof.z Cash.Proof.z q528 q529 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q531 := Cash.Proof.both _ _ _ _ _ _ _ q527 q530 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q532 := @Cash.Proof.cLeaf ℝ q9 q47 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q533 := @Cash.Proof.cLeaf ℝ q9 q49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q534 := @Cash.Proof.both ℝ _ q48 q50 q65 q474 Cash.Proof.z Cash.Proof.z Cash.Proof.z q532 q533 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q535 := @Cash.Proof.cLeaf ℝ q9 q57 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q536 := @Cash.Proof.both ℝ _ (Cash.Proof.node q48 q50) (Cash.Proof.leaf ⟨0, 1, 0⟩ q57) (Cash.Proof.node q65 q474) q69 Cash.Proof.z Cash.Proof.z Cash.Proof.z q534 q535 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q537 := Cash.Proof.both _ _ _ _ _ _ _ q531 q536 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q541 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q89 rfl
   have q542 := Cash.Proof.mulR _ _ _ _ _ _ q541 q400 (@Cash.Proof.aj ℝ q9 q167 q137)
   let q543 := Cash.Proof.node q167 q137
   have q544 := Cash.Proof.mulR _ _ _ _ _ _ q409 q542 (@Cash.Proof.ajs ℝ q9 q501 q543)
   have q545 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q253) rfl
   have q546 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q9 q104) rfl
   have q547 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q9 q108) rfl
   have q548 := @Cash.Proof.aj ℝ q9 q135 (Cash.Proof.leaf ⟨0, 2, 0⟩ q108)
   let q549 := Cash.Proof.leaf ⟨2, 0, 0⟩ q253
   have q550 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q135 (Cash.Proof.leaf ⟨0, 2, 0⟩ q108)) q549
   have q551 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q546 q547 q548) q545 q550
   have q552 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q79 q233 q544) (@Cash.Proof.hpos ℝ q9 (⟨2, 0, 0⟩) rfl) q551
   have q553 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
   have q554 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q104) rfl
   have q555 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q106) rfl
   have q556 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q108) rfl
   have q557 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q9 q58) rfl
   let q558 := Cash.Proof.leaf ⟨0, 2, 0⟩ q58
   have q559 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨2, 0, 0⟩ q108) q558
   let q560 := Cash.Proof.leaf ⟨2, 0, 0⟩ q106
   let q561 := Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ q108) q558
   have q562 := Cash.Proof.mulL _ _ _ _ _ _ q555 (Cash.Proof.mulL _ _ _ _ _ _ q556 q557 q559) (@Cash.Proof.aj ℝ q9 q560 q561)
   have q563 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨4, 0, 0⟩ q104) (Cash.Proof.node q560 q561)
   have q564 := Cash.Proof.mulL _ _ _ _ _ _ q553 (Cash.Proof.mulL _ _ _ _ _ _ q554 q562 q563) (@Cash.Proof.aj ℝ _ _ _)
   have q565 := Cash.Proof.heqMul _ _ _ (Or.resolve_left (Or.imp q122 q132 q133) q146) q564
   have q566 := @Cash.Proof.aLeaf ℝ q9 q104 (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q567 := @Cash.Proof.cLeaf ℝ q9 q108 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q568 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨2, 0, 0⟩ q108) q558 (Cash.Proof.leaf ⟨0, 2, 0⟩ q108) Cash.Proof.z q558 q567 (@Cash.Proof.azl ℝ q9 q558)
   let q569 := Cash.Proof.node q560 q558
   have q570 := @Cash.Proof.right1 ℝ _ q560 q561 (Cash.Proof.leaf ⟨0, 2, 0⟩ q108) q558 q569 q568 (@Cash.Proof.aj ℝ q9 q560 q558)
   have q571 := Cash.Proof.both _ _ _ _ _ _ _ q566 q570 (@Cash.Proof.aj ℝ q9 q126 q569)
   let q572 := Cash.Proof.node q126 q569
   have q573 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q572
   have q574 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q572) q549
   have q575 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q571 q573) q574
   have q576 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q552 q565 q575
   have q577 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q248 rfl
   have q578 := Cash.Proof.preL d _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q12)
   have q579 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q578 rfl
   let q580 := Cash.Proof.pre d 1 q12
   have q581 := @Cash.Proof.ajs ℝ q9 q254 (Cash.Proof.leaf ⟨1, 0, 0⟩ q580)
   have q582 := Cash.Proof.hmul _ _ _ _ _ q79 q34 (Cash.Proof.mulR _ _ _ _ _ _ q577 q579 q581)
   have q583 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q580) (@Eq.refl Bool true)
   have q584 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q9 q253) rfl
   have q585 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨2, 0, 0⟩ q580) (Cash.Proof.leaf ⟨0, 2, 0⟩ q253)
   have q586 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q582 (@Cash.Proof.hpos ℝ q9 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q583 q584 q585)
   have q592 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q9 q12) rfl
   have q593 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q10) rfl
   have q594 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q236) rfl
   have q595 := @Cash.Proof.mulL ℝ _ q17 q313 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q11 q312 (Cash.Proof.node q11 q312) q593 q594 (@Cash.Proof.aj ℝ q9 q11 q312)
   have q596 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q11 q312) q13
   have q598 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q45 rfl
   have q599 := @Cash.Proof.mulL ℝ _ q11 q312 q13 q48 q474 (Cash.Proof.node q48 q474) q455 q598 (@Cash.Proof.aj ℝ q9 q48 q474)
   have q600 := @Cash.Proof.aj ℝ q9 q271 (Cash.Proof.node q48 q474)
   have q601 := @Cash.Proof.left0 ℝ _ q48 q474 q48 q338 (Cash.Proof.node q338 q474) q461 (@Cash.Proof.aj ℝ q9 q338 q474)
   have q602 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q271 q59) (Cash.Proof.node q338 q474)
   have q603 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q271 q59) q601 q602
   have q604 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q267 q599 q600) q460 q603
   have q605 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q58) rfl
   have q606 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q184) rfl
   let q607 := Cash.Proof.leaf ⟨2, 0, 0⟩ q184
   have q608 := Cash.Proof.mulL _ _ _ _ _ _ q606 q334 (@Cash.Proof.aj ℝ q9 q607 q336)
   let q609 := Cash.Proof.node q607 q336
   let q610 := Cash.Proof.leaf ⟨2, 0, 0⟩ q58
   have q611 := Cash.Proof.mulL _ _ _ _ _ _ q608 q605 (@Cash.Proof.aj ℝ q9 q609 q610)
   have q612 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q9 q47) rfl
   have q613 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q9 q49) rfl
   let q614 := Cash.Proof.leaf ⟨0, 4, 0⟩ q47
   let q615 := Cash.Proof.leaf ⟨0, 2, 0⟩ q49
   have q616 := Cash.Proof.mulL _ _ _ _ _ _ q612 q613 (@Cash.Proof.aj ℝ q9 q614 q615)
   have q617 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q609 q610) (Cash.Proof.node q614 q615)
   have q620 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ q4 q266 _ _ (Cash.Proof.powDouble _ _ _ _ q434 q265) q426 (@Cash.Proof.right0 ℝ _ _ q136 q266 _ _ (@Cash.Proof.ajs ℝ _ q266 _)
     (@Cash.Proof.aj ℝ _ _ q136))) (And.left (And.right (Cash.Rules.realSqrt q4)))
   have q621 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q9 q106) rfl
   have q622 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
   have q623 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q336
   let q624 := Cash.Proof.leaf ⟨0, 2, 0⟩ q106
   have q625 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q336) q624
   have q626 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q622 q334 q623) q621 q625
   have q627 := Cash.Proof.hmul _ _ _ _ _ q620 (@Cash.Proof.hpos ℝ q9 (⟨2, 0, 0⟩) rfl) q626
   have q629 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q47) rfl
   have q630 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q9 q184) rfl
   have q631 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q9 q182) rfl
   let q632 := Cash.Proof.leaf ⟨0, 4, 0⟩ q184
   let q633 := Cash.Proof.leaf ⟨0, 4, 0⟩ q182
   have q634 := Cash.Proof.mulL _ _ _ _ _ _ q630 q631 (@Cash.Proof.aj ℝ q9 q632 q633)
   let q635 := Cash.Proof.node q632 q633
   let q636 := Cash.Proof.leaf ⟨4, 0, 0⟩ q47
   have q637 := Cash.Proof.mulL _ _ _ _ _ _ q634 q629 (@Cash.Proof.aj ℝ q9 q635 q636)
   have q639 := Cash.Proof.preR q7 _ _ _ 1 (@Cash.Proof.epsR ℝ q9 q29)
   have q640 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q639 rfl
   have q641 := Cash.Proof.preR d _ _ _ 1 (@Cash.Proof.epsR ℝ q9 q29)
   have q642 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q641 rfl
   have q643 := @Cash.Proof.mulR ℝ _ q312 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre d 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q29) q41 q501 (Cash.Proof.node q41 q501) q640 q642 (@Cash.Proof.aj ℝ q9 q41 q501)
   have q644 := Cash.Proof.preR q7 _ _ _ 1 (@Cash.Proof.epsR ℝ q9 q12)
   have q645 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q644 rfl
   have q646 := Cash.Proof.preR d _ _ _ 1 (@Cash.Proof.epsR ℝ q9 q12)
   have q647 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q646 rfl
   let q648 := Cash.Proof.leaf ⟨0, 1, 0⟩ q580
   have q649 := Cash.Proof.mulR _ _ _ _ _ _ q645 q647 (@Cash.Proof.ajs ℝ q9 q50 q648)
   have q650 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q41 q648) (Cash.Proof.node q50 q501)
   have q651 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q41 q648) (@Cash.Proof.ajs ℝ q9 q501 q50) q650
   have q653 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q9 q40) (@Eq.refl Bool true)
   have q654 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q9 q580) rfl
   let q655 := Cash.Proof.leaf ⟨0, 2, 0⟩ q40
   let q656 := Cash.Proof.leaf ⟨0, 2, 0⟩ q580
   have q657 := Cash.Proof.mulL _ _ _ _ _ _ q653 q654 (@Cash.Proof.aj ℝ q9 q655 q656)
   have q658 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q49) rfl
   let q659 := Cash.Proof.leaf ⟨2, 0, 0⟩ q49
   have q660 := Cash.Proof.mulL _ _ _ _ _ _ q658 q545 (@Cash.Proof.aj ℝ q9 q659 q549)
   have q661 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q655 q656) (Cash.Proof.node q659 q549)
   let q663 := Cash.Proof.node q655 q167
   let q664 := Cash.Proof.node q656 q421
   have q665 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q9 q167 q655) (@Cash.Proof.ajs ℝ q9 q421 q656) (@Cash.Proof.aj ℝ q9 q663 q664)
   let q666 := Cash.Proof.node q663 q664
   have q667 := Cash.Proof.left1 _ _ _ _ _ q665 (@Cash.Proof.aj ℝ q9 q635 q666)
   let q668 := Cash.Proof.node q414 q636
   let q669 := Cash.Proof.node q415 q659
   have q670 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q415 q659) (@Cash.Proof.aj ℝ q9 q668 q669)
   let q671 := Cash.Proof.node q668 q669
   have q672 := Cash.Proof.right0 _ _ _ _ _ q670 (@Cash.Proof.aj ℝ q9 q671 q549)
   let q673 := Cash.Proof.node q671 q549
   have q674 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q635 q666) q673
   have q676 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q632
   have q677 := @Cash.Proof.aLeaf ℝ q9 q182 (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 2, 0⟩) rfl
   let q678 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q632
   have q679 := Cash.Proof.both _ _ _ _ _ _ _ q676 q677 (@Cash.Proof.aj ℝ q9 q678 q481)
   let q680 := Cash.Proof.node q624 q664
   have q681 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q624 q664) (@Cash.Proof.aj ℝ q9 q663 q680)
   let q682 := Cash.Proof.node q678 q481
   let q683 := Cash.Proof.node q663 q680
   have q684 := Cash.Proof.both _ _ _ _ _ _ _ q679 q681 (@Cash.Proof.aj ℝ q9 q682 q683)
   have q685 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q682 q683) q673
   have q687 := @Cash.Proof.cLeaf ℝ q9 q580 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q688 := @Cash.Proof.right0 ℝ _ q656 q421 (Cash.Proof.leaf ⟨2, 0, 0⟩ q580) Cash.Proof.z q421 q687 (@Cash.Proof.azl ℝ q9 q421)
   have q689 := Cash.Proof.left1 _ _ _ _ _ q688 (@Cash.Proof.aj ℝ q9 q610 q421)
   let q690 := Cash.Proof.node q610 q421
   have q691 := Cash.Proof.right1 _ _ _ _ _ q689 (@Cash.Proof.aj ℝ q9 q624 q690)
   let q692 := Cash.Proof.node q624 q690
   have q693 := Cash.Proof.right1 _ _ _ _ _ q691 (@Cash.Proof.aj ℝ q9 q663 q692)
   have q694 := @Cash.Proof.aLeaf ℝ q9 q184 (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 2, 0⟩) rfl
   have q695 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q335
   let q696 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q335
   have q697 := @Cash.Proof.right1 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q632 q607 q335 q696 q694 q695
   have q698 := Cash.Proof.both _ _ _ _ _ _ _ q697 q507 (@Cash.Proof.azr ℝ q9 q696)
   have q699 := @Cash.Proof.aj ℝ q9 q696 (Cash.Proof.node q663 q692)
   have q700 := @Cash.Proof.cLeaf ℝ q9 q47 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
   have q701 := @Cash.Proof.right1 ℝ _ q414 q636 q614 Cash.Proof.z q414 q700 (@Cash.Proof.azr ℝ q9 q414)
   have q702 := @Cash.Proof.cLeaf ℝ q9 q49 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q703 := @Cash.Proof.right1 ℝ _ q415 q659 q615 Cash.Proof.z q415 q702 (@Cash.Proof.azr ℝ q9 q415)
   have q704 := @Cash.Proof.both ℝ _ q614 q615 q668 q669 q414 q415 q420 q701 q703 (@Cash.Proof.aj ℝ q9 q414 q415)
   have q705 := @Cash.Proof.cLeaf ℝ q9 q253 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q706 := @Cash.Proof.both ℝ _ (Cash.Proof.node q614 q615) (Cash.Proof.leaf ⟨0, 2, 0⟩ q253) q671 q549 q420 Cash.Proof.z q420 q704 q705 (@Cash.Proof.azr ℝ q9 q420)
   have q707 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q698 q693 q699) q706 (@Cash.Proof.aj ℝ _ _ q420)
   have q709 := @Cash.Proof.cLeaf ℝ q9 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q710 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q335 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) Cash.Proof.z q335 q709 (@Cash.Proof.azl ℝ q9 q335)
   have q711 := @Cash.Proof.cLeaf ℝ q9 q106 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q712 := @Cash.Proof.cLeaf ℝ q9 q58 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q713 := @Cash.Proof.right0 ℝ _ q610 q421 q558 Cash.Proof.z q421 q712 (@Cash.Proof.azl ℝ q9 q421)
   have q714 := @Cash.Proof.both ℝ _ q560 q558 q624 q690 Cash.Proof.z q421 q421 q711 q713 (@Cash.Proof.azl ℝ q9 q421)
   have q715 := @Cash.Proof.aLeaf ℝ q9 q104 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q716 := Cash.Proof.node q655 q255
   have q717 := @Cash.Proof.right1 ℝ _ q655 q167 q126 q255 q716 q715 (@Cash.Proof.aj ℝ q9 q655 q255)
   have q718 := Cash.Proof.both _ _ _ _ _ _ _ q717 q714 (@Cash.Proof.aj ℝ q9 q716 q421)
   let q719 := Cash.Proof.node q716 q421
   have q720 := Cash.Proof.both _ _ _ _ _ _ _ q710 q718 (@Cash.Proof.aj ℝ q9 q335 q719)
   have q721 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q335 q719) (Cash.Proof.node q420 q549)
   have q722 := Cash.Proof.both _ _ _ _ _ _ _ q720 (@Cash.Proof.ajs ℝ q9 q549 q420) q721
   have q724 := And.left (And.right (@Cash.Rules.abs_rule ℝ q9 t))
   have q725 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ t _ _ _ (@Cash.Proof.normAtom ℝ q9 (|t|)) q82 (@Cash.Proof.ajs ℝ _ _ _)) q724
   have q727 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q237 rfl
   let q728 := Cash.Proof.node q414 q401
   have q729 := @Cash.Proof.mulR ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q80) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre d 1 Cash.Proof.eps)) q312 q414 q401 q728 q412 q727 (@Cash.Proof.aj ℝ q9 q414 q401)
   have q730 := Cash.Proof.mulR _ _ _ _ _ _ q244 q729 (@Cash.Proof.aj ℝ q9 q245 q728)
   have q731 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q101 rfl
   have q732 := Cash.Proof.mulR _ _ _ _ _ _ q417 q731 (@Cash.Proof.aj ℝ q9 q167 q137)
   have q733 := @Cash.Proof.mulR ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q29) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q80) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre d 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩
     (Cash.Proof.pre d 1 Cash.Proof.eps)) q254 q543 (Cash.Proof.node q543 q254) q249 q732 (@Cash.Proof.ajs ℝ q9 q254 q543)
   let q734 := Cash.Proof.node q245 q167
   have q735 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q245 q167) (@Cash.Proof.aj ℝ q9 q734 q137)
   have q736 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q734 q137) (Cash.Proof.node q728 q254)
   have q737 := Cash.Proof.both _ _ _ _ _ _ _ q735 (@Cash.Proof.aj ℝ q9 q728 q254) q736
   have q739 := Cash.Proof.preR q7 _ _ _ 1 (@Cash.Proof.epsR ℝ q9 q84)
   have q740 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q739 rfl
   have q741 := Cash.Proof.preR d _ _ _ 1 (@Cash.Proof.epsR ℝ q9 q84)
   have q742 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q741 rfl
   have q743 := @Cash.Proof.mulR ℝ _ q312 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre d 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q84) q194 q162 (Cash.Proof.node q162 q194) q740 q742 (@Cash.Proof.ajs ℝ q9 q194 q162)
   have q744 := Cash.Proof.preR q7 _ _ _ 1 (@Cash.Proof.epsR ℝ q9 q10)
   have q745 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q744 rfl
   have q746 := Cash.Proof.preR d _ _ _ 1 (@Cash.Proof.epsR ℝ q9 q10)
   have q747 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q746 rfl
   let q748 := Cash.Proof.pre d 1 q10
   let q749 := Cash.Proof.leaf ⟨0, 1, 0⟩ q748
   have q750 := Cash.Proof.mulR _ _ _ _ _ _ q745 q747 (@Cash.Proof.aj ℝ q9 q185 q749)
   have q751 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q185 q162) (Cash.Proof.node q749 q194)
   have q752 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q185 q162) (@Cash.Proof.aj ℝ q9 q749 q194) q751
   have q754 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q161) rfl
   have q755 := Cash.Proof.mulL _ _ _ _ _ _ q606 q754 (@Cash.Proof.aj ℝ _ q607 _)
   have q756 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q9 q748) (@Eq.refl Bool true)
   have q757 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q9 q193) rfl
   let q758 := Cash.Proof.leaf ⟨0, 2, 0⟩ q748
   let q759 := Cash.Proof.leaf ⟨0, 2, 0⟩ q193
   have q760 := Cash.Proof.mulL _ _ _ _ _ _ q756 q757 (@Cash.Proof.aj ℝ q9 q758 q759)
   let q761 := Cash.Proof.leaf ⟨2, 0, 0⟩ q161
   have q762 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q607 q761) (Cash.Proof.node q758 q759)
   let q764 := Cash.Proof.node q137 q761
   have q765 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q137 q761) (@Cash.Proof.aj ℝ q9 q734 q764)
   let q766 := Cash.Proof.node q734 q764
   have q767 := Cash.Proof.right1 _ _ _ _ _ q765 (@Cash.Proof.aj ℝ q9 q607 q766)
   let q768 := Cash.Proof.node q414 q758
   let q769 := Cash.Proof.node q759 q401
   have q770 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q414 q758) (@Cash.Proof.ajs ℝ q9 q401 q759) (@Cash.Proof.aj ℝ q9 q768 q769)
   let q771 := Cash.Proof.node q768 q769
   have q772 := Cash.Proof.left0 _ _ _ _ _ q770 (@Cash.Proof.aj ℝ q9 q771 q254)
   have q773 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q607 q766) (Cash.Proof.node q771 q254)
   have q775 := Cash.Proof.right1 _ _ _ _ _ q495 (@Cash.Proof.azr ℝ q9 q245)
   have q776 := @Cash.Proof.aLeaf ℝ q9 q161 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
   let q777 := Cash.Proof.node q137 q162
   have q778 := @Cash.Proof.right1 ℝ _ q137 q761 q421 q162 q777 q776 (@Cash.Proof.aj ℝ q9 q137 q162)
   have q779 := Cash.Proof.both _ _ _ _ _ _ _ q775 q778 (@Cash.Proof.aj ℝ q9 q245 q777)
   have q780 := @Cash.Proof.aj ℝ q9 q607 (Cash.Proof.node q245 q777)
   have q781 := @Cash.Proof.right0 ℝ _ q414 q758 q240 Cash.Proof.z q758 q514 (@Cash.Proof.azl ℝ q9 q758)
   have q782 := @Cash.Proof.aLeaf ℝ q9 q193 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
   let q783 := Cash.Proof.node q194 q401
   have q784 := @Cash.Proof.right0 ℝ _ q759 q401 q415 q194 q783 q782 (@Cash.Proof.aj ℝ q9 q194 q401)
   have q785 := Cash.Proof.both _ _ _ _ _ _ _ q781 q784 (@Cash.Proof.aj ℝ q9 q758 q783)
   have q786 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q758 q783) q254
   have q787 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q779 q780) (Cash.Proof.right0 _ _ _ _ _ q785 q786) (@Cash.Proof.aj ℝ _ _ _)
   have q789 := Cash.Proof.preL d _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q10)
   have q790 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q789 rfl
   have q791 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q91 rfl
   have q792 := @Cash.Proof.ajs ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q748) q421
   have q793 := Cash.Proof.hmul _ _ _ _ _ q79 q177 (Cash.Proof.mulR _ _ _ _ _ _ q790 q791 q792)
   have q794 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q9 q161) rfl
   have q795 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q748) rfl
   have q796 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨0, 2, 0⟩ q161) (Cash.Proof.leaf ⟨2, 0, 0⟩ q748)
   have q797 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q793 (@Cash.Proof.hpos ℝ q9 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q794 q795 q796)
   have q798 := @Cash.Proof.aLeaf ℝ q9 q161 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
   let q799 := Cash.Proof.node q137 q421
   have q800 := @Cash.Proof.left1 ℝ _ q137 q162 (Cash.Proof.leaf ⟨0, 2, 0⟩ q161) q421 q799 q798 (@Cash.Proof.aj ℝ q9 q137 q421)
   have q801 := Cash.Proof.left1 _ _ _ _ _ q800 (@Cash.Proof.aj ℝ q9 q245 q799)
   let q802 := Cash.Proof.node q245 q799
   have q803 := Cash.Proof.left1 _ _ _ _ _ q801 (@Cash.Proof.aj ℝ q9 q607 q802)
   have q804 := @Cash.Proof.cLeaf ℝ q9 q748 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q805 := @Cash.Proof.left0 ℝ _ q758 q783 (Cash.Proof.leaf ⟨2, 0, 0⟩ q748) Cash.Proof.z q783 q804 (@Cash.Proof.azl ℝ q9 q783)
   have q806 := Cash.Proof.left0 _ _ _ _ _ q805 (@Cash.Proof.aj ℝ q9 q783 q254)
   let q807 := Cash.Proof.node q783 q254
   have q808 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q607 q802) q807
   have q810 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ (@Cash.Proof.hmul ℝ _ _ _ _ _ _ q79 q725 (@Cash.Proof.mulR ℝ _ _ _ _ q167 q162 _ q541 q92 (@Cash.Proof.aj ℝ _ q167 q162))) (@Cash.Proof.hpos ℝ q9 (⟨2, 0, 0⟩) rfl)
     (@Cash.Proof.mulL ℝ _ q167 q162 _ q135 q761 _ q546 q754 (@Cash.Proof.aj ℝ _ q135 q761))
   have q811 := Cash.Proof.left1 _ _ _ _ _ q776 (@Cash.Proof.aj ℝ q9 q137 q162)
   let q812 := Cash.Proof.node q245 q135
   have q813 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q245 q135) q811 (@Cash.Proof.aj ℝ q9 q812 q777)
   let q814 := Cash.Proof.node q812 q777
   have q815 := Cash.Proof.left1 _ _ _ _ _ q813 (@Cash.Proof.aj ℝ q9 q607 q814)
   have q816 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q607 q814) q807
   have q818 := @Cash.Proof.cLeaf ℝ q9 q184 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q819 := @Cash.Proof.cLeaf ℝ q9 q161 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q820 := Cash.Proof.right1 _ _ _ _ _ q819 (@Cash.Proof.azr ℝ q9 q137)
   have q821 := @Cash.Proof.aLeaf ℝ q9 q40 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q822 := Cash.Proof.node q41 q167
   have q823 := @Cash.Proof.both ℝ _ q655 q255 q245 q135 q41 q167 q822 q821 q157 (@Cash.Proof.aj ℝ q9 q41 q167)
   have q824 := Cash.Proof.both _ _ _ _ _ _ _ q823 q820 (@Cash.Proof.aj ℝ q9 q822 q137)
   have q825 := Cash.Proof.both _ _ _ _ _ _ _ q818 q824 (@Cash.Proof.azl ℝ q9 (Cash.Proof.node q822 q137))
   have q826 := @Cash.Proof.cLeaf ℝ q9 q193 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q827 := @Cash.Proof.right0 ℝ _ q194 q401 q415 Cash.Proof.z q401 q826 (@Cash.Proof.azl ℝ q9 q401)
   have q828 := @Cash.Proof.left1 ℝ _ q414 q415 q783 q401 q728 q827 (@Cash.Proof.aj ℝ q9 q414 q401)
   have q829 := @Cash.Proof.aLeaf ℝ q9 q253 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q830 := @Cash.Proof.both ℝ _ q420 q549 q783 q254 q728 q501 (Cash.Proof.node q728 q501) q828 q829 (@Cash.Proof.aj ℝ q9 q728 q501)
   have q831 := Cash.Proof.both _ _ _ _ _ _ _ q825 q830 (@Cash.Proof.aj ℝ _ _ _)
   have q833 := @Cash.Proof.cLeaf ℝ q9 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q834 := @Cash.Proof.both ℝ _ q245 q255 q41 q167 Cash.Proof.z Cash.Proof.z Cash.Proof.z q833 q495 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q835 := @Cash.Proof.both ℝ _ q257 q109 q822 q137 Cash.Proof.z Cash.Proof.z Cash.Proof.z q834 q116 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q836 := Cash.Proof.both _ _ _ _ _ _ _ q514 q519 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q837 := Cash.Proof.both _ _ _ _ _ _ _ q836 q522 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q838 := @Cash.Proof.both ℝ _ q259 (Cash.Proof.node q246 q254) (Cash.Proof.node q822 q137) (Cash.Proof.node q728 q501) Cash.Proof.z Cash.Proof.z Cash.Proof.z q835 q837 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q842 := fun (q1 : ¬q7 ≤ d) => have q230 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q229 (Cash.Proof.negLE _ _ _ q1) :); have q308 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _
     (Cash.Proof.hmul _ _ _ _ _ q230 q233 q262) q297 (Cash.Proof.both _ _ _ _ _ _ _ q301 q306 q307) :); have q411 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q79 q230 q402)
     (Cash.Proof.hmul _ _ _ _ _ q79 q408 q410) (@Cash.Proof.both ℝ _ q137 q401 _ _ q255 _ _ (@Cash.Proof.right1 ℝ _ q255 q109 q137 _ q255 q141 (@Cash.Proof.azr ℝ _ q255)) (@Cash.Proof.aj ℝ _ q401 _) (@Cash.Proof.aj ℝ _ q255 _)) :);
     have q423 := (Cash.Proof.hmul _ _ _ _ _ q230 q88 (Cash.Proof.mulL _ _ _ _ _ _ q416 q419 q422) :); have q454 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q423 (Or.resolve_left (Or.imp q429 q441 q442) q448)
     (Cash.Proof.left0 _ _ _ _ _ q452 q453) :); have q539 := (fun (q8 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q11 q13)) => have q75 := (Cash.Proof.hmul _ _ _ _ _ q8 q34 (Cash.Proof.mulL _ _ _ _ _ _ q66 q71 q74) :);
     have q94 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q75 (Cash.Proof.hmul _ _ _ _ _ q79 q88 q93) (@Cash.Proof.left0 ℝ _ q72 q73 _ _ _ (@Cash.Proof.right1 ℝ _ _ _ q72 _ _ (@Cash.Proof.aj ℝ _ q72 _)
     (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ q73)) :); have q172 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q94 q156 q171 :); have q323 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (@Cash.Proof.hadd ℝ _ _ _ _ _ q312 q79 q230
     (@Cash.Proof.right1 ℝ _ q312 _ _ _ q312 q227 (@Cash.Proof.azr ℝ _ q312))) q8 (@Cash.Proof.right0 ℝ _ q11 q13 q312 _ _ (@Cash.Proof.ajs ℝ _ q312 q11) (@Cash.Proof.aj ℝ _ _ q13)) :); have q325 := (fun
     (q322 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q315 q16)) => have q324 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q322 q323 (@Cash.Proof.both ℝ _ q315 q16 _ q13 _ _ _ (@Cash.Proof.both ℝ _ q17 q313 q11 q312 _ _ _ q19
     (@Cash.Proof.cLeaf ℝ _ q236 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q9 Cash.Proof.z)) q20 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)) :); (Cash.Proof.hfalse q324 :) :); have q326 := (Or.resolve_left (Or.imp q318 q321
     (And.right q26)) q325 :); have q340 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q326 q331) (Cash.Proof.mulL _ _ _ _ _ _ q337 q332 q339) :); have q358 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q308 q340
     (Cash.Proof.both _ _ _ _ _ _ _ q356 q349 q357) :); have q377 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q226 q358 q376 :);
     have q397 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q172 q377 q396 :); have q477 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q326 q465) (Cash.Proof.mulL _ _ _ _ _ _ q470 q475 q476) :);
     have q494 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q454 q477 (Cash.Proof.both _ _ _ _ _ _ _ q489 q492 q493) :); have q504 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q411 q494
     (Cash.Proof.both _ _ _ _ _ _ _ q497 q502 q503) :); have q526 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q397 q504 q525 :); have q538 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _
     (Cash.Proof.hmul _ _ _ _ _ q27 q34 q61) q526 q537 :); (Cash.Proof.hfalse q538 :) :); have q652 := (Cash.Proof.hmul _ _ _ _ _ q34 q230 (Cash.Proof.mulL _ _ _ _ _ _ q643 q649 q651) :);
     have q662 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q652 (@Cash.Proof.hpos ℝ q9 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q657 q660 q661) :); have q726 := (Cash.Proof.hmul _ _ _ _ _ q230 q725
     (@Cash.Proof.mulL ℝ _ q312 _ _ _ _ _ (@Cash.Proof.mulR ℝ _ _ _ q312 q240 q415 _ q235 q413 (@Cash.Proof.aj ℝ _ q240 q415)) (@Cash.Proof.mulR ℝ _ _ _ _ q255 q421 _ q250 q418 (@Cash.Proof.aj ℝ _ q255 q421)) (@Cash.Proof.ajs ℝ _ _ _)) :);
     have q738 := (Cash.Proof.hmul _ _ _ _ _ q230 q408 (Cash.Proof.mulL _ _ _ _ _ _ q730 q733 q737) :); have q753 := (Cash.Proof.hmul _ _ _ _ _ q177 q230 (Cash.Proof.mulL _ _ _ _ _ _ q750 q743 q752) :);
     have q763 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q753 (@Cash.Proof.hpos ℝ q9 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q755 q760 q762) :); have q774 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q738 q763
     (Cash.Proof.both _ _ _ _ _ _ _ q767 q772 q773) :); have q788 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q726 q774 q787 :); have q809 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q788 q797
     (Cash.Proof.both _ _ _ _ _ _ _ q803 q806 q808) :); have q817 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q809 q810 (Cash.Proof.left0 _ _ _ _ _ q815 q816) :); have q840 := (fun
     (q540 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.node q17 q16)) => have q588 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (@Cash.Proof.hadd ℝ _ _ _ _ _ q312 q79 q230 (@Cash.Proof.right1 ℝ _ q312 _ _ _ q312 q227
     (@Cash.Proof.azr ℝ _ q312))) q540 (@Cash.Proof.right0 ℝ _ q17 q16 q312 _ _ (@Cash.Proof.ajs ℝ _ q312 q17) (@Cash.Proof.aj ℝ _ _ q16)) :); have q590 := (fun (q587 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node
     (Cash.Proof.node q11 q313) q13)) => have q589 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q587 q588 (@Cash.Proof.both ℝ _ _ q13 _ q16 _ _ _ (@Cash.Proof.both ℝ _ q11 q313 q17 q312 _ _ _ q14 (@Cash.Proof.cLeaf ℝ _ q236 _ _
     (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q9 Cash.Proof.z)) q22 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)) :); (Cash.Proof.hfalse q589 :) :); have q591 := (Or.resolve_right (Or.imp q318 q321 (And.right q26)) q590 :);
     have q597 := (Cash.Proof.heqMul _ _ _ q591 (Cash.Proof.mulL _ _ _ _ _ _ q595 q592 q596) :); have q618 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q597 q604) (Cash.Proof.mulL _ _ _ _ _ _ q611 q616 q617) :);
     have q619 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q586 q618 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ q609 q610 _ _ _ (@Cash.Proof.ajs ℝ _ _ q610) (@Cash.Proof.aj ℝ _ q609 _)) (@Cash.Proof.ajs ℝ _ _ _)
     (@Cash.Proof.aj ℝ _ _ _)) :); have q628 := (Cash.Proof.heqMul _ _ _ q597 (@Cash.Proof.mulL ℝ _ _ q13 q11 q271 q48 _ q267 q273 (@Cash.Proof.aj ℝ _ q271 q48)) :); have q638 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _
     (Cash.Proof.heqMul _ _ _ q628 q637) q423 (@Cash.Proof.both ℝ _ q635 q636 _ q420 _ _ _ (@Cash.Proof.aj ℝ _ q635 _) (@Cash.Proof.right0 ℝ _ q414 q415 q636 _ _ (@Cash.Proof.ajs ℝ _ q636 q414) (@Cash.Proof.aj ℝ _ _ q415))
     (@Cash.Proof.aj ℝ _ _ _)) :); have q675 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q638 q662 (Cash.Proof.both _ _ _ _ _ _ _ q667 q672 q674) :);
     have q686 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q627 q675 (Cash.Proof.right0 _ _ _ _ _ q684 q685) :); have q708 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q619 q686 q707 :);
     have q723 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q576 q708 q722 :); have q832 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q723 q817 q831 :);
     have q839 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q230 q233 q262) q832 q838 :); (Cash.Proof.hfalse q839 :) :);
     (Or.elim (@Cash.Proof.branchStrong ℝ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _))) q539 q840 :)
   exact Classical.byContradiction q842)

lemma lipschitz (hd : 0 ≤ d) : fee (t+d) ≤ fee t + d := by
  have e := length_dist (t := t) hd
  unfold fee
  have h : |t / length t| ≤ 1 := by (set_option backward.isDefEq.respectTransparency false in
                                     let q2 := length t
                                     let q3 := t / q2
                                     let q4 := |q3|
                                     let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                     have q6 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 t) q6
                                     have q8 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q9 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |t| 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps))
                                     have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (|t|)) (Cash.Proof.normNeg _ _ _ q7 q8) q9
                                     have q11 := And.right (And.right (@Cash.Rules.abs_rule ℝ q5 t))
                                     have q12 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q10 (And.left q11)
                                     have q15 := fun (q13 : 0 < q2⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                       (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q13
                                     let q17 := Cash.Proof.pre q2 1 Cash.Proof.eps
                                     have q18 := @Cash.Proof.cLeaf ℝ q5 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) q18
                                     let q20 := Cash.Proof.leaf ⟨0, 1, 0⟩ q17
                                     have q21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q19 (@Cash.Proof.azl ℝ q5 q20)
                                     have q23 := fun (q16 : q2 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q21 q16
                                     have q24 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 q2))
                                     have q26 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre |t| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q27 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (|t|)) q26
                                     have q28 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) q27 (@Cash.Proof.aj ℝ _ _ _)
                                     have q29 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q28 (shorter t)
                                     have q30 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                     have q31 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |t| 1 Cash.Proof.eps))
                                     have q32 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (|t|)) q30 q31
                                     have q33 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q32 (And.left (@Cash.Rules.abs_rule ℝ q5 t))
                                     have q34 := Cash.Proof.hadd _ _ _ _ _ q29 q33 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _))
                                     have q35 := @Cash.Proof.cLeaf ℝ q5 q17 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q37 := fun (q25 : Cash.Proof.Holds Cash.Proof.Kind.ge q20) => have q36 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q25 q34 q35 :); (Cash.Proof.hfalse q36 :)
                                     have q38 := Or.resolve_right (Or.imp q15 q23 (And.left q24)) q37
                                     let q39 := Cash.Proof.pre q2⁻¹ 1 Cash.Proof.eps
                                     have q40 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q39)
                                     have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q40 rfl
                                     have q42 := Cash.Proof.preL (|t|) _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q39)
                                     have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q42 rfl
                                     let q44 := Cash.Proof.pre t 1 q39
                                     let q45 := Cash.Proof.leaf ⟨1, 0, 0⟩ q44
                                     let q46 := Cash.Proof.pre |t| 1 q39
                                     let q47 := Cash.Proof.leaf ⟨1, 0, 0⟩ q46
                                     have q48 := Cash.Proof.mulL _ _ _ _ _ _ q41 q43 (@Cash.Proof.ajs ℝ q5 q45 q47)
                                     have q50 := Eq.trans (@Cash.Rules.div_rule ℝ q5 t q2) (@Cash.Proof.normMul ℝ _ t _ _ _ q45 (@Cash.Proof.normAtom ℝ q5 t) (@Cash.Proof.normAtom ℝ _ _) q41)
                                     have q51 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre q4 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q52 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q4) q51
                                     let q53 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q4 1 Cash.Proof.eps)
                                     have q54 := Cash.Proof.normSub _ _ _ _ _ q50 q52 (@Cash.Proof.aj ℝ q5 q45 q53)
                                     have q56 := fun (q49 : |q3| = q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q54 q49
                                     have q58 := @Cash.Proof.cLeaf ℝ q5 q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     let q59 := Cash.Proof.leaf ⟨0, 1, 0⟩ q44
                                     have q60 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNeg ℝ _ q3 q45 q59 q50 q58) q52 (@Cash.Proof.aj ℝ q5 q59 q53)
                                     have q62 := fun (q57 : |q3| = -q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q60 q57
                                     have q63 := And.right (And.right (@Cash.Rules.abs_rule ℝ q5 q3))
                                     have q65 := And.left (And.right (@Cash.Rules.abs_rule ℝ q5 t))
                                     have q66 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ t _ _ _ (@Cash.Proof.normAtom ℝ q5 (|t|)) q7 (@Cash.Proof.ajs ℝ _ _ _)) q65
                                     have q67 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q40 rfl
                                     have q68 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |t| 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q39) q59 q47
                                       (Cash.Proof.node q47 q59) q67 q43 (@Cash.Proof.ajs ℝ q5 q59 q47)
                                     have q69 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q42 rfl
                                     have q70 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q39)
                                     have q71 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q70 rfl
                                     let q72 := Cash.Proof.pre q2 1 q39
                                     have q73 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q72) (Cash.Proof.leaf ⟨0, 1, 0⟩ q46)
                                     have q74 := Cash.Proof.hmul _ _ _ _ _ q29 q38 (Cash.Proof.mulL _ _ _ _ _ _ q71 q69 q73)
                                     have q75 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q66 q38 q68) q74 (@Cash.Proof.right0 ℝ _ _ _ _ q59 _ (@Cash.Proof.left0 ℝ _ q47 q59 _ _ q59
                                       (@Cash.Proof.cLeaf ℝ _ q46 _ _ rfl) (@Cash.Proof.azl ℝ _ q59)) (@Cash.Proof.aj ℝ _ q59 _))
                                     have q76 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q77 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q5) q76
                                     have q78 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q4) q77 (@Cash.Proof.ajs ℝ _ _ _)
                                     have q82 := fun (q80 : q2 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q21 q80
                                     have q84 := @Cash.Proof.cLeaf ℝ q5 q72 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q85 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) (@Cash.Proof.normAtom ℝ q5 (q2⁻¹)) q71
                                     have q86 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q72)
                                     have q87 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) (Cash.Proof.normNeg _ _ _ q85 q84) q86
                                     have q89 := fun (q83 : q2 * q2⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q87 q83
                                     have q92 := fun (q90 : Cash.Proof.Holds Cash.Proof.Kind.eq q20) => Cash.Proof.hfalse (@Cash.Proof.hadd ℝ _ _ _ q20 _ _ q90 q34 q35)
                                     have q93 := Or.resolve_left (Or.imp q82 q89 (And.right (And.right q24))) q92
                                     have q102 := fun (q1 : ¬q4 ≤ 1) => have q79 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q78 (Cash.Proof.negLE _ _ _ q1) :); have q94 := (Cash.Proof.hadd _ _ _ _ _ q79 q93
                                       (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.azl ℝ _ _)) :);
                                       have q95 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q75 q94 (@Cash.Proof.left1 ℝ _ q59 _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ q84 (@Cash.Proof.azr ℝ _ _))
                                       (@Cash.Proof.aj ℝ _ q59 _)) :); have q97 := (fun (q64 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q45 q53)) => have q96 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q64 q95
                                       (@Cash.Proof.both ℝ _ q45 q53 q59 _ _ _ _ q58 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q96 :) :); have q98 := (Or.resolve_left (Or.imp q56 q62
                                       (And.right q63)) q97 :); have q99 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q98 q74 (@Cash.Proof.both ℝ _ q59 q53 _ _ _ _ _ (@Cash.Proof.ajs ℝ _ q59 _) (@Cash.Proof.aj ℝ _ q53 _)
                                       (@Cash.Proof.aj ℝ _ _ _)) :); have q100 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q99 q94 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ q53 _ _ _ _ _ _
                                       (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q84 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) :); have q101 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _
                                       (Cash.Proof.hmul _ _ _ _ _ q12 q38 q48) q100 (@Cash.Proof.both ℝ _ q47 q45 _ q59 _ _ _ (@Cash.Proof.cLeaf ℝ _ q46 _ _ rfl) q58 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q101 :)
                                     exact Classical.byContradiction q102)
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := length (t + d)
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q4 := length t
   let q5 := t / q4
   let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q7 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (And.left
     (@Cash.Rules.abs_rule ℝ q6 q5))
   let q8 := q2 - q4
   let q9 := Cash.Proof.pre |q8| 1 Cash.Proof.eps
   have q10 := @Cash.Proof.cLeaf ℝ q6 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (|q8|)) q10
   let q12 := Cash.Proof.pre d 1 Cash.Proof.eps
   let q13 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
   have q14 := @Cash.Proof.ajs ℝ q6 q13 (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)
   have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 d) q11 q14
   have q16 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q15 e
   let q17 := |q5|
   have q18 := @Cash.Proof.preL ℝ _ q17 Cash.Proof.eps q9 q9 1 (@Cash.Proof.epsL ℝ q6 q9)
   have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q18 (@Eq.refl Bool true)
   let q20 := Cash.Proof.pre q17 1 Cash.Proof.eps
   have q21 := Cash.Proof.preR d _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q20)
   have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q21 rfl
   let q23 := Cash.Proof.pre q17 1 q9
   let q24 := Cash.Proof.pre d 1 q20
   have q25 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q23) (Cash.Proof.leaf ⟨1, 0, 0⟩ q24)
   have q26 := Cash.Proof.hmul _ _ _ _ _ q7 q16 (Cash.Proof.mulR _ _ _ _ _ _ q19 q22 q25)
   have q27 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q28 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 d) q27 (@Cash.Proof.azr ℝ q6 q13)
   have q29 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q28 hd
   have q30 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q31 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q6) q30
   have q32 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) q31 (@Cash.Proof.ajs ℝ _ _ _)
   have q33 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q32 (floor_one (t + d))
   have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q12) rfl
   let q35 := Cash.Proof.pre q2 1 Cash.Proof.eps
   have q36 := Cash.Proof.preL d _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q35)
   have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q36 rfl
   let q38 := Cash.Proof.pre d 1 q35
   have q39 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q12) (Cash.Proof.leaf ⟨1, 0, 0⟩ q38)
   have q40 := Cash.Proof.hmul _ _ _ _ _ q29 q33 (Cash.Proof.mulR _ _ _ _ _ _ q34 q37 q39)
   have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q38) (@Eq.refl Bool true)
   have q42 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q6 q12) rfl
   let q43 := Cash.Proof.leaf ⟨2, 0, 0⟩ q38
   let q44 := Cash.Proof.leaf ⟨0, 2, 0⟩ q12
   have q45 := Cash.Proof.mulL _ _ _ _ _ _ q41 q42 (@Cash.Proof.aj ℝ q6 q43 q44)
   have q46 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q40 (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q45
   have q47 := @Cash.Proof.cLeaf ℝ q6 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q48 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q17) q47
   have q49 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q20)
   have q50 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q6) q48 q49
   have q51 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q50 h
   have q52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q12) rfl
   have q53 := Cash.Proof.preL d _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q20)
   have q54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q53 rfl
   let q55 := Cash.Proof.leaf ⟨0, 1, 0⟩ q24
   have q56 := Cash.Proof.mulR _ _ _ _ _ _ q52 q54 (@Cash.Proof.ajs ℝ q6 q13 q55)
   have q57 := @Cash.Proof.aLeaf ℝ q6 q12 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q58 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q55 q43) (Cash.Proof.leaf ⟨0, 1, 0⟩ q12)
   have q59 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q43 q55) q57 q58
   have q60 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q46 (Cash.Proof.hmul _ _ _ _ _ q29 q51 q56) q59
   let q62 := Cash.Proof.pre q4 1 Cash.Proof.eps
   have q63 := @Cash.Proof.cLeaf ℝ q6 q62 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q64 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q63
   let q65 := Cash.Proof.leaf ⟨0, 1, 0⟩ q62
   have q66 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) q64 (@Cash.Proof.azl ℝ q6 q65)
   have q68 := fun (q61 : q4 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q66 q61
   let q70 := q4⁻¹
   let q71 := Cash.Proof.pre q70 1 Cash.Proof.eps
   have q72 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q71)
   have q73 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q72 rfl
   have q74 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) (@Cash.Proof.normAtom ℝ q6 q70) q73
   let q75 := Cash.Proof.pre q4 1 q71
   have q76 := @Cash.Proof.cLeaf ℝ q6 q75 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q77 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q6) (Cash.Proof.normNeg _ _ _ q74 q76) (@Cash.Proof.aj ℝ _ _ _)
   have q79 := fun (q69 : q4 * q70 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q77 q69
   have q80 := And.right (And.right (@Cash.Rules.inv_rule ℝ q6 q4))
   have q82 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q31 (@Cash.Proof.ajs ℝ _ _ _)) (floor_one t)
   let q83 := Cash.Proof.leaf ⟨1, 0, 0⟩ q62
   have q84 := Cash.Proof.right0 _ _ _ _ _ q30 (@Cash.Proof.azl ℝ q6 q83)
   have q85 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 0⟩) rfl) q82 q84
   have q86 := @Cash.Proof.cLeaf ℝ q6 q62 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q88 := fun (q81 : Cash.Proof.Holds Cash.Proof.Kind.eq q65) => have q87 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q81 q85 q86 :); (Cash.Proof.hfalse q87 :)
   have q89 := Or.resolve_left (Or.imp q68 q79 (And.right (And.right q80))) q88
   have q90 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q62) rfl
   have q91 := Cash.Proof.preB q4 _ _ _ 1 1 (@Cash.Proof.epsR ℝ q6 q71)
   have q92 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q91 rfl
   let q93 := Cash.Proof.pre q4 2 q71
   let q94 := Cash.Proof.leaf ⟨0, 1, 0⟩ q93
   have q95 := Cash.Proof.mulL _ _ _ _ _ _ q90 q92 (@Cash.Proof.ajs ℝ q6 q83 q94)
   let q96 := Cash.Proof.pre |t| 1 Cash.Proof.eps
   have q97 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q6 q96) rfl
   have q98 := Cash.Proof.preL q70 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q96)
   have q99 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q4 _ _ _ 1 q98) (@Eq.refl Bool true)
   let q100 := Cash.Proof.leaf ⟨0, 1, 0⟩ q96
   let q101 := Cash.Proof.pre q4 1 (Cash.Proof.pre q70 1 q96)
   let q102 := Cash.Proof.leaf ⟨1, 0, 0⟩ q101
   have q103 := Cash.Proof.mulL _ _ _ _ _ _ q97 q99 (@Cash.Proof.ajs ℝ q6 q100 q102)
   have q104 := Cash.Proof.mulR _ _ _ _ _ _ q95 q103 (@Cash.Proof.aj ℝ _ _ _)
   have q105 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q60 (Cash.Proof.heqMul _ _ _ q89 q104) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ q55 q43 q94 q83 _ _ _ (@Cash.Proof.ajs ℝ _ q55 q94) (@Cash.Proof.ajs ℝ _ q43 q83)
     (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.right1 ℝ _ q102 q100 _ _ _ (@Cash.Proof.ajs ℝ _ _ q100) (@Cash.Proof.aj ℝ _ q102 _)) (@Cash.Proof.aj ℝ _ _ _))
   have q107 := @Cash.Proof.cLeaf ℝ q6 q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q108 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) q107
   let q109 := Cash.Proof.leaf ⟨0, 1, 0⟩ q35
   have q110 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) q108 (@Cash.Proof.azl ℝ q6 q109)
   have q112 := fun (q106 : q2 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q110 q106
   let q114 := q2⁻¹
   let q115 := Cash.Proof.pre q114 1 Cash.Proof.eps
   have q116 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q115)
   have q117 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q116 (@Eq.refl Bool true)
   have q118 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) (@Cash.Proof.normAtom ℝ q6 q114) q117
   let q119 := Cash.Proof.pre q2 1 q115
   have q120 := @Cash.Proof.cLeaf ℝ q6 q119 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q121 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q6) (Cash.Proof.normNeg _ _ _ q118 q120) (@Cash.Proof.aj ℝ _ _ _)
   have q123 := fun (q113 : q2 * q114 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q121 q113
   have q124 := And.right (And.right (@Cash.Rules.inv_rule ℝ q6 q2))
   have q126 := @Cash.Proof.cLeaf ℝ q6 q35 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q128 := fun (q125 : Cash.Proof.Holds Cash.Proof.Kind.eq q109) => have q127 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q125 (@Cash.Proof.hadd ℝ _ _ _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 0⟩) rfl) q33
     (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q30 (@Cash.Proof.azl ℝ _ _))) q126 :); (Cash.Proof.hfalse q127 :)
   have q129 := Or.resolve_left (Or.imp q112 q123 (And.right (And.right q124))) q128
   have q130 := @Cash.Proof.preR ℝ _ q4 q119 Cash.Proof.eps q119 1 (@Cash.Proof.epsR ℝ q6 q119)
   have q131 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q130 (@Eq.refl Bool true)
   have q132 := Cash.Proof.preL q114 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q96)
   have q133 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q132) (@Eq.refl Bool true)
   let q134 := Cash.Proof.pre q4 1 q119
   let q135 := Cash.Proof.leaf ⟨0, 1, 0⟩ q134
   let q136 := Cash.Proof.pre q2 1 (Cash.Proof.pre q114 1 q96)
   let q137 := Cash.Proof.leaf ⟨1, 0, 0⟩ q136
   have q138 := Cash.Proof.mulR _ _ _ _ _ _ q131 q133 (@Cash.Proof.ajs ℝ q6 q135 q137)
   have q139 := Cash.Proof.mulL _ _ _ _ _ _ (@Cash.Proof.mulR ℝ _ q83 q100 _ q83 q100 _ q90 q97 (@Cash.Proof.aj ℝ _ q83 q100)) q138 (@Cash.Proof.both ℝ _ q83 q100 q137 q135 _ _ _ (@Cash.Proof.ajs ℝ _ q83 q137) (@Cash.Proof.aj ℝ _ q100 q135)
     (@Cash.Proof.aj ℝ _ _ _))
   have q140 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q136) (@Eq.refl Bool true)
   have q141 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q62) rfl
   let q142 := Cash.Proof.leaf ⟨0, 1, 0⟩ q136
   have q143 := Cash.Proof.mulL _ _ _ _ _ _ q140 q141 (@Cash.Proof.aj ℝ q6 q142 q65)
   have q144 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q96) rfl
   have q145 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q134) (@Eq.refl Bool true)
   let q146 := Cash.Proof.leaf ⟨1, 0, 0⟩ q96
   let q147 := Cash.Proof.leaf ⟨1, 0, 0⟩ q134
   have q148 := Cash.Proof.mulL _ _ _ _ _ _ q144 q145 (@Cash.Proof.aj ℝ q6 q146 q147)
   have q149 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q142 q65) (Cash.Proof.node q146 q147)
   have q150 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q129 q139) (Cash.Proof.mulL _ _ _ _ _ _ q143 q148 q149)
   have q151 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q12) rfl
   have q152 := Cash.Proof.preR d _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q119)
   have q153 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q152 rfl
   let q154 := Cash.Proof.pre d 1 q119
   let q155 := Cash.Proof.leaf ⟨0, 1, 0⟩ q154
   have q156 := Cash.Proof.mulL _ _ _ _ _ _ q151 q153 (@Cash.Proof.ajs ℝ q6 q13 q155)
   have q157 := Cash.Proof.hadd _ _ _ _ _ q150 (Cash.Proof.heqMul _ _ _ q129 q156) (@Cash.Proof.both ℝ _ _ _ q155 q13 _ _ _ (@Cash.Proof.left0 ℝ _ q142 q65 q155 _ _ (@Cash.Proof.ajs ℝ _ q142 q155) (@Cash.Proof.aj ℝ _ _ q65))
     (@Cash.Proof.left1 ℝ _ q146 q147 q13 _ _ (@Cash.Proof.ajs ℝ _ q147 q13) (@Cash.Proof.aj ℝ _ q146 _)) (@Cash.Proof.aj ℝ _ _ _))
   have q158 := @Cash.Proof.cLeaf ℝ q6 q96 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q159 := @Cash.Proof.cLeaf ℝ q6 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q160 := @Cash.Proof.right0 ℝ _ q13 q147 (Cash.Proof.leaf ⟨0, 1, 0⟩ q12) Cash.Proof.z q147 q159 (@Cash.Proof.azl ℝ q6 q147)
   have q161 := @Cash.Proof.both ℝ _ q100 (Cash.Proof.leaf ⟨0, 1, 0⟩ q12) q146 (Cash.Proof.node q13 q147) Cash.Proof.z q147 q147 q158 q160 (@Cash.Proof.azl ℝ q6 q147)
   have q162 := Cash.Proof.left1 _ _ _ _ _ q161 (@Cash.Proof.aj ℝ q6 q102 q147)
   have q163 := @Cash.Proof.left0 ℝ _ q83 q43 q65 Cash.Proof.z q43 q63 (@Cash.Proof.azl ℝ q6 q43)
   let q164 := Cash.Proof.node q155 q94
   let q165 := Cash.Proof.node q142 q55
   have q166 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q94 q155) (@Cash.Proof.ajs ℝ q6 q55 q142) (@Cash.Proof.aj ℝ q6 q164 q165)
   let q167 := Cash.Proof.node q164 q165
   have q168 := Cash.Proof.both _ _ _ _ _ _ _ q166 q163 (@Cash.Proof.aj ℝ q6 q167 q43)
   have q169 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q167 q43) (Cash.Proof.node q102 q147)
   have q170 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q105 q157 (Cash.Proof.both _ _ _ _ _ _ _ q168 q162 q169)
   have q171 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q172 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q75) (@Eq.refl Bool true)
   let q173 := Cash.Proof.leaf ⟨1, 0, 0⟩ q75
   have q174 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q173
   have q175 := Cash.Proof.heqMul _ _ _ q89 (Cash.Proof.mulL _ _ _ _ _ _ q171 q172 q174)
   have q176 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (|q8|)) (@Cash.Proof.normNeg ℝ _ q8 _ _ (@Cash.Proof.normSub ℝ _ q2 q4 _ q65 _ (@Cash.Proof.normAtom ℝ q6 q2) q64 (@Cash.Proof.ajs ℝ _ _ q65))
     (@Cash.Proof.both ℝ _ q65 _ q83 q109 _ _ _ q86 q107 (@Cash.Proof.azl ℝ q6 Cash.Proof.z))) (@Cash.Proof.right1 ℝ _ q83 q109 _ _ _ (@Cash.Proof.aj ℝ _ _ q109) (@Cash.Proof.aj ℝ _ q83 _))
   have q177 := @And.right (0 ≤ |q8|) (q8 ≤ |q8| ∧ -q8 ≤ |q8| ∧ (|q8| = q8 ∨ |q8| = -q8)) (@Cash.Rules.abs_rule ℝ q6 q8)
   have q178 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q176 (And.left q177)
   have q179 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q71)
   have q180 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q179 rfl
   have q181 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 t) (@Cash.Proof.normAtom ℝ q6 q70) q180
   let q182 := Cash.Proof.pre t 1 q71
   have q183 := @Cash.Proof.cLeaf ℝ q6 q182 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q184 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q6 t q4) q181) q183
   have q185 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q17) q184 (@Cash.Proof.aj ℝ _ _ _)
   have q186 := And.left (And.right (@Cash.Rules.abs_rule ℝ q6 q5))
   have q187 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q185 q186
   have q188 := Cash.Proof.preR q17 _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q9)
   have q189 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q188 (@Eq.refl Bool true)
   have q190 := @Cash.Proof.preR ℝ _ q70 q9 Cash.Proof.eps q9 1 (@Cash.Proof.epsR ℝ q6 q9)
   have q191 := @Cash.Proof.preR ℝ _ t q9 q71 (Cash.Proof.pre q70 1 q9) 1 q190
   have q192 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q191 (@Eq.refl Bool true)
   let q193 := Cash.Proof.leaf ⟨1, 0, 0⟩ q23
   let q194 := Cash.Proof.pre t 1 (Cash.Proof.pre q70 1 q9)
   let q195 := Cash.Proof.leaf ⟨0, 1, 0⟩ q194
   have q196 := Cash.Proof.mulR _ _ _ _ _ _ q189 q192 (@Cash.Proof.ajs ℝ q6 q193 q195)
   have q197 := Cash.Proof.preR q70 _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q35)
   have q198 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR t _ _ _ 1 q197) (@Eq.refl Bool true)
   have q199 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q20)
   have q200 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q199 rfl
   let q201 := Cash.Proof.pre q2 1 q20
   let q202 := Cash.Proof.leaf ⟨0, 1, 0⟩ q201
   let q203 := Cash.Proof.pre t 1 (Cash.Proof.pre q70 1 q35)
   let q204 := Cash.Proof.leaf ⟨1, 0, 0⟩ q203
   have q205 := Cash.Proof.mulR _ _ _ _ _ _ q200 q198 (@Cash.Proof.aj ℝ q6 q202 q204)
   have q206 := Cash.Proof.mulL _ _ _ _ _ _ q196 q205 (@Cash.Proof.both ℝ _ q195 q193 q202 q204 _ _ _ (@Cash.Proof.aj ℝ _ q195 q202) (@Cash.Proof.aj ℝ _ q193 q204) (@Cash.Proof.aj ℝ _ _ _))
   have q207 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q20)
   have q208 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q207 rfl
   have q209 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR t _ _ _ 1 q72) rfl
   let q210 := Cash.Proof.pre q4 1 q20
   let q211 := Cash.Proof.leaf ⟨1, 0, 0⟩ q210
   let q212 := Cash.Proof.pre t 1 q75
   let q213 := Cash.Proof.leaf ⟨0, 1, 0⟩ q212
   have q214 := Cash.Proof.mulR _ _ _ _ _ _ q208 q209 (@Cash.Proof.ajs ℝ q6 q211 q213)
   let q215 := Cash.Proof.node q193 q204
   have q216 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.node q213 q211) (Cash.Proof.node (Cash.Proof.node q195 q202) q215)
   have q217 := Cash.Proof.hmul _ _ _ _ _ q178 q187 (Cash.Proof.mulL _ _ _ _ _ _ q214 q206 q216)
   have q218 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q194) (@Eq.refl Bool true)
   have q219 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q201) (@Eq.refl Bool true)
   let q220 := Cash.Proof.leaf ⟨0, 1, 1⟩ q194
   let q221 := Cash.Proof.leaf ⟨0, 1, 1⟩ q201
   have q222 := Cash.Proof.mulL _ _ _ _ _ _ q218 q219 (@Cash.Proof.aj ℝ q6 q220 q221)
   have q223 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q6 q23) (@Eq.refl Bool true)
   have q224 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q6 q203) (@Eq.refl Bool true)
   let q225 := Cash.Proof.leaf ⟨1, 0, 1⟩ q23
   let q226 := Cash.Proof.leaf ⟨1, 0, 1⟩ q203
   have q227 := Cash.Proof.mulL _ _ _ _ _ _ q223 q224 (@Cash.Proof.aj ℝ q6 q225 q226)
   let q228 := Cash.Proof.node q220 q221
   let q229 := Cash.Proof.node q225 q226
   have q230 := Cash.Proof.mulL _ _ _ _ _ _ q222 q227 (@Cash.Proof.aj ℝ q6 q228 q229)
   have q231 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q212) (@Eq.refl Bool true)
   have q232 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q6 q210) (@Eq.refl Bool true)
   let q233 := Cash.Proof.leaf ⟨0, 1, 1⟩ q212
   let q234 := Cash.Proof.leaf ⟨1, 0, 1⟩ q210
   have q235 := Cash.Proof.mulL _ _ _ _ _ _ q231 q232 (@Cash.Proof.aj ℝ q6 q233 q234)
   let q236 := Cash.Proof.node q233 q234
   have q237 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q228 q229) q236
   have q238 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q217 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q230 q235 q237)
   have q239 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q220
   let q240 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q220
   have q241 := Cash.Proof.right0 _ _ _ _ _ q239 (@Cash.Proof.aj ℝ q6 q240 q221)
   let q242 := Cash.Proof.node q173 q225
   have q243 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q173 q225) (@Cash.Proof.aj ℝ q6 q242 q226)
   let q244 := Cash.Proof.node q240 q221
   let q245 := Cash.Proof.node q242 q226
   have q246 := Cash.Proof.both _ _ _ _ _ _ _ q241 q243 (@Cash.Proof.aj ℝ q6 q244 q245)
   have q247 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q244 q245) q236
   have q248 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q175 q238 (Cash.Proof.right0 _ _ _ _ _ q246 q247)
   have q249 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q96) rfl
   let q250 := Cash.Proof.pre t 1 Cash.Proof.eps
   have q251 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q6 q250) rfl
   let q252 := Cash.Proof.leaf ⟨0, 1, 0⟩ q250
   have q253 := Cash.Proof.mulR _ _ _ _ _ _ q249 q251 (@Cash.Proof.aj ℝ q6 q146 q252)
   have q254 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q132) rfl
   have q255 := Cash.Proof.preR t _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q119)
   have q256 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q255 rfl
   let q257 := Cash.Proof.pre t 1 q119
   let q258 := Cash.Proof.leaf ⟨1, 0, 0⟩ q257
   have q259 := Cash.Proof.mulR _ _ _ _ _ _ q254 q256 (@Cash.Proof.ajs ℝ q6 q142 q258)
   let q260 := Cash.Proof.node q146 q252
   have q261 := @Cash.Proof.ajs ℝ q6 q260 (Cash.Proof.node q258 q142)
   have q262 := Cash.Proof.heqMul _ _ _ q129 (Cash.Proof.mulL _ _ _ _ _ _ q253 q259 q261)
   have q263 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q257) (@Eq.refl Bool true)
   have q264 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q136) rfl
   let q265 := Cash.Proof.leaf ⟨0, 1, 0⟩ q257
   have q266 := Cash.Proof.mulL _ _ _ _ _ _ q263 q264 (@Cash.Proof.aj ℝ q6 q265 q137)
   have q267 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q96) rfl
   have q268 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q250) rfl
   let q269 := Cash.Proof.leaf ⟨1, 0, 0⟩ q250
   have q270 := Cash.Proof.mulL _ _ _ _ _ _ q267 q268 (@Cash.Proof.aj ℝ q6 q100 q269)
   have q271 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q265 q137) (Cash.Proof.node q100 q269)
   have q272 := Cash.Proof.heqMul _ _ _ q262 (Cash.Proof.mulL _ _ _ _ _ _ q266 q270 q271)
   let q273 := Cash.Proof.node q265 q220
   have q274 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q273
   have q275 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q220 q265) q274
   let q276 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q273
   let q277 := Cash.Proof.node q137 q221
   have q278 := Cash.Proof.both _ _ _ _ _ _ _ q275 (@Cash.Proof.ajs ℝ q6 q221 q137) (@Cash.Proof.aj ℝ q6 q276 q277)
   let q279 := Cash.Proof.node q276 q277
   have q280 := Cash.Proof.left0 _ _ _ _ _ q278 (@Cash.Proof.aj ℝ q6 q279 q245)
   let q281 := Cash.Proof.node q100 q234
   have q282 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q234 q100) (@Cash.Proof.aj ℝ q6 q281 q269)
   let q283 := Cash.Proof.node q281 q269
   have q284 := Cash.Proof.left1 _ _ _ _ _ q282 (@Cash.Proof.aj ℝ q6 q233 q283)
   have q285 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q279 q245) (Cash.Proof.node q233 q283)
   have q286 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q248 q272 (Cash.Proof.both _ _ _ _ _ _ _ q280 q284 q285)
   have q287 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 t) (@Cash.Proof.normAtom ℝ q6 d) (@Cash.Proof.aj ℝ q6 q269 q13)
   have q288 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q115)
   have q289 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q288 rfl
   have q290 := Cash.Proof.preL d _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q115)
   have q291 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q290 rfl
   let q292 := Cash.Proof.pre t 1 q115
   let q293 := Cash.Proof.leaf ⟨1, 0, 0⟩ q292
   let q294 := Cash.Proof.pre d 1 q115
   let q295 := Cash.Proof.leaf ⟨1, 0, 0⟩ q294
   have q296 := Cash.Proof.mulL _ _ _ _ _ _ q289 q291 (@Cash.Proof.ajs ℝ q6 q293 q295)
   have q297 := Cash.Proof.normMul _ _ _ _ _ q287 (@Cash.Proof.normAtom ℝ q6 q114) q296
   have q298 := Eq.trans (@Cash.Rules.div_rule ℝ q6 (t + d) q2) q297
   have q299 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normOne ℝ q6) q298 (@Cash.Proof.aj ℝ _ _ _)
   have q300 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q301 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q6 2) q300
   have q302 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q303 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q6 q294) (@Eq.refl Bool true)
   have q304 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q6 q292) (@Eq.refl Bool true)
   let q305 := Cash.Proof.leaf ⟨1, 0, 1⟩ q294
   let q306 := Cash.Proof.leaf ⟨1, 0, 1⟩ q292
   have q307 := Cash.Proof.mulL _ _ _ _ _ _ q303 q304 (@Cash.Proof.aj ℝ q6 q305 q306)
   have q308 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) (Cash.Proof.node q305 q306)
   have q309 := Cash.Proof.normMul _ _ _ _ _ q299 q301 (Cash.Proof.mulL _ _ _ _ _ _ q302 q307 q308)
   have q310 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normOne ℝ q6) (Eq.trans (@Cash.Rules.div_rule ℝ q6 t q4) q181) (@Cash.Proof.aj ℝ _ _ _)
   have q311 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q6 q182) (@Eq.refl Bool true)
   have q312 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 1⟩ q182)
   have q313 := Cash.Proof.normMul _ _ _ _ _ q310 q301 (Cash.Proof.mulL _ _ _ _ _ _ q302 q311 q312)
   have q314 := Eq.trans (@Cash.Rules.div_rule ℝ q6 (1 + q5) 2) q313
   have q315 := Cash.Proof.normAdd _ _ _ _ _ q314 (@Cash.Proof.normAtom ℝ q6 d) (@Cash.Proof.left1 ℝ _ _ _ q13 _ _ (@Cash.Proof.aj ℝ _ _ q13) (@Cash.Proof.aj ℝ _ _ _))
   have q316 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q317 := @Cash.Proof.cLeaf ℝ q6 q182 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q318 := @Cash.Proof.cLeaf ℝ q6 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q319 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 1⟩ q182) q13 (Cash.Proof.leaf ⟨0, 1, 1⟩ q182) (Cash.Proof.leaf ⟨0, 1, 0⟩ q12) Cash.Proof.z Cash.Proof.z Cash.Proof.z q317 q318 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q320 := Cash.Proof.both _ _ _ _ _ _ _ q316 q319 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q321 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ _ _ _) q309) (Cash.Proof.normNeg _ _ _ q315 q320) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q316 (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.azl ℝ _ _))
   have q323 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q294) rfl
   have q324 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q292) rfl
   have q325 := @Cash.Proof.mulL ℝ _ q305 q306 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q295 q293 (Cash.Proof.node q295 q293) q323 q324 (@Cash.Proof.aj ℝ q6 q295 q293)
   have q326 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q182) rfl
   let q327 := Cash.Proof.leaf ⟨0, 1, 0⟩ q182
   have q328 := Cash.Proof.mulL _ _ _ _ _ _ q326 q42 (@Cash.Proof.aj ℝ q6 q327 q44)
   let q329 := Cash.Proof.node q327 q44
   have q330 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q295 q293) q329
   have q332 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q6 q294) (@Eq.refl Bool true)
   have q333 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q6 q292) (@Eq.refl Bool true)
   let q334 := Cash.Proof.leaf ⟨0, 1, 0⟩ q294
   let q335 := Cash.Proof.leaf ⟨0, 1, 0⟩ q292
   have q336 := Cash.Proof.mulR _ _ _ _ _ _ q332 q333 (@Cash.Proof.aj ℝ q6 q334 q335)
   have q337 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q182) (@Eq.refl Bool true)
   have q338 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q12) rfl
   let q339 := Cash.Proof.leaf ⟨1, 0, 0⟩ q182
   let q340 := Cash.Proof.leaf ⟨2, 0, 0⟩ q12
   have q341 := Cash.Proof.mulR _ _ _ _ _ _ q337 q338 (@Cash.Proof.aj ℝ q6 q339 q340)
   have q342 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q334 q335) (Cash.Proof.node q339 q340)
   have q343 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR d _ _ _ 1 q116) rfl
   have q344 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR t _ _ _ 1 q116) rfl
   let q345 := Cash.Proof.leaf ⟨1, 0, 0⟩ q154
   have q346 := Cash.Proof.mulR _ _ _ _ _ _ q343 q344 (@Cash.Proof.aj ℝ q6 q345 q258)
   have q347 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR t _ _ _ 1 q197) rfl
   have q348 := Cash.Proof.preR d _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q35)
   have q349 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q348 rfl
   let q350 := Cash.Proof.leaf ⟨0, 1, 0⟩ q203
   let q351 := Cash.Proof.leaf ⟨0, 2, 0⟩ q38
   have q352 := Cash.Proof.mulR _ _ _ _ _ _ q347 q349 (@Cash.Proof.aj ℝ q6 q350 q351)
   have q353 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q345 q258) (Cash.Proof.node q350 q351)
   have q354 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q336 q341 q342) (Cash.Proof.mulR _ _ _ _ _ _ q346 q352 q353) (@Cash.Proof.ajs ℝ _ _ _)
   have q356 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q345
   have q357 := @Cash.Proof.cLeaf ℝ q6 q257 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q358 := @Cash.Proof.left0 ℝ _ q265 q220 q258 Cash.Proof.z q220 q357 (@Cash.Proof.azl ℝ q6 q220)
   let q359 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q345
   have q360 := Cash.Proof.both _ _ _ _ _ _ _ q356 q358 (@Cash.Proof.aj ℝ q6 q359 q220)
   let q361 := Cash.Proof.node q359 q220
   have q362 := Cash.Proof.left0 _ _ _ _ _ q360 (@Cash.Proof.aj ℝ q6 q361 q277)
   have q363 := @Cash.Proof.aLeaf ℝ q6 q203 (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) rfl
   let q364 := Cash.Proof.leaf ⟨0, 1, 1⟩ q203
   have q365 := Cash.Proof.left1 _ _ _ _ _ q363 (@Cash.Proof.aj ℝ q6 q242 q364)
   let q366 := Cash.Proof.node q242 q364
   have q367 := Cash.Proof.right0 _ _ _ _ _ q365 (@Cash.Proof.aj ℝ q6 q366 q351)
   have q368 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q361 q277) (Cash.Proof.node q366 q351)
   let q369 := Cash.Proof.node q334 q233
   have q370 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q233 q334) (@Cash.Proof.aj ℝ q6 q369 q335)
   let q371 := Cash.Proof.node q339 q100
   have q372 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q100 q339) (@Cash.Proof.aj ℝ q6 q371 q234)
   let q373 := Cash.Proof.node q371 q234
   let q374 := Cash.Proof.node q269 q340
   have q375 := Cash.Proof.both _ _ _ _ _ _ _ q372 (@Cash.Proof.aj ℝ q6 q269 q340) (@Cash.Proof.aj ℝ q6 q373 q374)
   let q376 := Cash.Proof.node q369 q335
   have q377 := @Cash.Proof.aj ℝ q6 q376 (Cash.Proof.node q373 q374)
   have q378 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q362 q367 q368) (Cash.Proof.both _ _ _ _ _ _ _ q370 q375 q377) (@Cash.Proof.aj ℝ _ _ _)
   have q380 := @Cash.Proof.cLeaf ℝ q6 q154 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q381 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q382 := @Cash.Proof.right1 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q345 q155 Cash.Proof.z (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q380 q381
   have q383 := @Cash.Proof.right0 ℝ _ q359 q220 q155 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q240 q382 q239
   let q384 := Cash.Proof.node q240 q94
   have q385 := @Cash.Proof.left0 ℝ _ q155 q94 q361 q240 q384 q383 (@Cash.Proof.aj ℝ q6 q240 q94)
   have q386 := @Cash.Proof.cLeaf ℝ q6 q136 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q387 := Cash.Proof.node q221 q55
   have q388 := Cash.Proof.both _ _ _ _ _ _ _ q386 (@Cash.Proof.ajs ℝ q6 q55 q221) (@Cash.Proof.azl ℝ q6 q387)
   have q389 := Cash.Proof.both _ _ _ _ _ _ _ q385 q388 (@Cash.Proof.aj ℝ q6 q384 q387)
   have q390 := @Cash.Proof.cLeaf ℝ q6 q38 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q391 := @Cash.Proof.right1 ℝ _ q366 q351 q43 Cash.Proof.z q366 q390 (@Cash.Proof.azr ℝ q6 q366)
   let q392 := Cash.Proof.node q384 q387
   have q393 := Cash.Proof.both _ _ _ _ _ _ _ q389 q391 (@Cash.Proof.aj ℝ q6 q392 q366)
   let q394 := Cash.Proof.node q374 q147
   have q395 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q147 q374) (@Cash.Proof.aj ℝ q6 q373 q394)
   let q396 := Cash.Proof.node q376 q102
   let q397 := Cash.Proof.node q373 q394
   have q398 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q102 q376) q395 (@Cash.Proof.aj ℝ q6 q396 q397)
   have q399 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q392 q366) (Cash.Proof.node q396 q397)
   let q401 := Cash.Proof.leaf ⟨0, 1, 0⟩ q119
   let q402 := Cash.Proof.node q295 q401
   have q403 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q295 q401) (@Cash.Proof.aj ℝ q6 q402 q293)
   let q404 := Cash.Proof.node q402 q293
   have q405 := Cash.Proof.left0 _ _ _ _ _ q403 (@Cash.Proof.aj ℝ q6 q404 q329)
   let q406 := Cash.Proof.node q404 q329
   have q407 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q406
   have q409 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q410 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q6 q62) rfl
   have q411 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q65
   have q412 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q75) rfl
   have q413 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q91 rfl
   let q414 := Cash.Proof.leaf ⟨0, 1, 0⟩ q75
   let q415 := Cash.Proof.leaf ⟨1, 0, 0⟩ q93
   have q416 := Cash.Proof.mulR _ _ _ _ _ _ q412 q413 (@Cash.Proof.ajs ℝ q6 q414 q415)
   have q417 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q415
   let q418 := Cash.Proof.node q414 q65
   have q419 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q415) q418
   have q420 := Cash.Proof.both _ _ _ _ _ _ _ q417 (@Cash.Proof.ajs ℝ q6 q65 q414) q419
   have q421 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q409 q410 q411) q416 q420
   have q422 := @Cash.Proof.aLeaf ℝ q6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q423 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q415
   let q424 := Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q415
   have q425 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q415 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q424 q422 q423
   have q426 := Cash.Proof.right0 _ _ _ _ _ q425 (@Cash.Proof.aj ℝ q6 q424 q418)
   have q427 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q424 q418) q406
   have q429 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q4 _ _ _ 1 q98) rfl
   have q430 := Cash.Proof.preR t _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q75)
   have q431 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q430 rfl
   let q432 := Cash.Proof.leaf ⟨0, 1, 0⟩ q101
   let q433 := Cash.Proof.leaf ⟨1, 0, 0⟩ q212
   have q434 := Cash.Proof.mulR _ _ _ _ _ _ q429 q431 (@Cash.Proof.ajs ℝ q6 q432 q433)
   have q435 := @Cash.Proof.ajs ℝ q6 q260 (Cash.Proof.node q433 q432)
   have q436 := Cash.Proof.heqMul _ _ _ q89 (Cash.Proof.mulL _ _ _ _ _ _ q253 q434 q435)
   have q437 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNeg ℝ _ q8 _ _ (@Cash.Proof.normSub ℝ _ q2 q4 _ q65 _ (@Cash.Proof.normAtom ℝ q6 q2) q64 (@Cash.Proof.ajs ℝ _ _ q65)) (@Cash.Proof.both ℝ _ q65 _ q83 q109 _ _ _ q86 q107
     (@Cash.Proof.azl ℝ q6 Cash.Proof.z))) (@Cash.Proof.both ℝ _ q83 q109 q65 _ _ _ _ q63 q126 (@Cash.Proof.azl ℝ q6 Cash.Proof.z))
   have q438 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (|q8|)) q437 (@Cash.Proof.right1 ℝ _ q65 _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ q65 _))
   have q439 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q438 (And.left (And.right q177))
   have q440 := And.right (And.right (@Cash.Rules.abs_rule ℝ q6 q5))
   have q441 := @Cash.Proof.cLeaf ℝ q6 q182 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q442 := @Cash.Proof.normNeg ℝ _ (-q5) q327 q339 q184 q441
   have q443 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q20) q339
   have q444 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q17) q442 q443
   have q445 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q444 (And.left q440)
   have q446 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q207 rfl
   have q447 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR t _ _ _ 1 q72) rfl
   let q448 := Cash.Proof.leaf ⟨0, 1, 0⟩ q210
   have q449 := Cash.Proof.mulR _ _ _ _ _ _ q446 q447 (@Cash.Proof.ajs ℝ q6 q448 q213)
   have q450 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q191 rfl
   let q451 := Cash.Proof.leaf ⟨1, 0, 0⟩ q194
   have q452 := Cash.Proof.mulR _ _ _ _ _ _ q189 q450 (@Cash.Proof.ajs ℝ q6 q193 q451)
   have q453 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q199 rfl
   have q454 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR t _ _ _ 1 q197) rfl
   let q455 := Cash.Proof.leaf ⟨1, 0, 0⟩ q201
   have q456 := Cash.Proof.mulR _ _ _ _ _ _ q453 q454 (@Cash.Proof.aj ℝ q6 q455 q204)
   let q457 := Cash.Proof.node q451 q455
   have q458 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q451 q455) (@Cash.Proof.aj ℝ q6 q193 q204) (@Cash.Proof.aj ℝ q6 q457 q215)
   have q459 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.node q213 q448) (Cash.Proof.node q457 q215)
   have q460 := Cash.Proof.mulL _ _ _ _ _ _ q449 (Cash.Proof.mulL _ _ _ _ _ _ q452 q456 q458) q459
   have q461 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q6 q194) rfl
   have q462 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q6 q201) rfl
   let q463 := Cash.Proof.leaf ⟨1, 0, 1⟩ q194
   let q464 := Cash.Proof.leaf ⟨1, 0, 1⟩ q201
   have q465 := Cash.Proof.mulL _ _ _ _ _ _ q461 q462 (@Cash.Proof.aj ℝ q6 q463 q464)
   let q466 := Cash.Proof.node q463 q464
   have q467 := Cash.Proof.mulL _ _ _ _ _ _ q465 q227 (@Cash.Proof.aj ℝ q6 q466 q229)
   have q468 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q210) rfl
   let q469 := Cash.Proof.leaf ⟨0, 1, 1⟩ q210
   have q470 := Cash.Proof.mulL _ _ _ _ _ _ q231 q468 (@Cash.Proof.aj ℝ q6 q233 q469)
   have q471 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q466 q229) (Cash.Proof.node q233 q469)
   have q472 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q439 q445 q460) (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q467 q470 q471)
   have q473 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q119) rfl
   have q474 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q130 rfl
   have q475 := @Cash.Proof.mulR ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q65 q401 q401 q147 (Cash.Proof.node q401 q147) q473 q474 (@Cash.Proof.aj ℝ q6 q401 q147)
   have q476 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q65) (Cash.Proof.node q401 q147)
   have q477 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q409 q410 q411) q475 q476
   have q478 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q62) rfl
   have q479 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q83
   have q480 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q119) rfl
   have q481 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q134) rfl
   let q482 := Cash.Proof.leaf ⟨1, 0, 0⟩ q119
   have q483 := Cash.Proof.mulL _ _ _ _ _ _ q480 q481 (@Cash.Proof.aj ℝ q6 q482 q135)
   have q484 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q83) (Cash.Proof.node q482 q135)
   have q485 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q171 q478 q479) q483 q484
   have q486 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q129 q477) q485
   have q487 := @Cash.Proof.ajs ℝ q6 q463 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   let q488 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q463
   have q489 := Cash.Proof.left0 _ _ _ _ _ q487 (@Cash.Proof.aj ℝ q6 q488 q464)
   let q490 := Cash.Proof.node q488 q464
   let q491 := Cash.Proof.node q229 q83
   have q492 := Cash.Proof.both _ _ _ _ _ _ _ q489 (@Cash.Proof.aj ℝ q6 q229 q83) (@Cash.Proof.aj ℝ q6 q490 q491)
   let q493 := Cash.Proof.node q233 q482
   let q494 := Cash.Proof.node q469 q135
   have q495 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q233 q482) (@Cash.Proof.aj ℝ q6 q469 q135) (@Cash.Proof.aj ℝ q6 q493 q494)
   let q496 := Cash.Proof.node q490 q491
   have q497 := @Cash.Proof.aj ℝ q6 q496 (Cash.Proof.node q493 q494)
   have q498 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q472 q486 (Cash.Proof.both _ _ _ _ _ _ _ q492 q495 q497)
   have q499 := @Cash.Proof.aLeaf ℝ q6 q212 (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   let q500 := Cash.Proof.leaf ⟨1, 0, 1⟩ q212
   have q501 := Cash.Proof.right0 _ _ _ _ _ q499 (@Cash.Proof.aj ℝ q6 q500 q482)
   let q502 := Cash.Proof.node q500 q482
   have q503 := Cash.Proof.left0 _ _ _ _ _ q501 (@Cash.Proof.aj ℝ q6 q502 q432)
   let q504 := Cash.Proof.node q146 q469
   let q505 := Cash.Proof.node q252 q135
   have q506 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q146 q469) (@Cash.Proof.aj ℝ q6 q252 q135) (@Cash.Proof.aj ℝ q6 q504 q505)
   let q507 := Cash.Proof.node q502 q432
   let q508 := Cash.Proof.node q504 q505
   have q509 := Cash.Proof.both _ _ _ _ _ _ _ q503 q506 (@Cash.Proof.aj ℝ q6 q507 q508)
   have q510 := @Cash.Proof.aj ℝ q6 q496 (Cash.Proof.node q507 q508)
   have q511 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q436 q498 (Cash.Proof.right1 _ _ _ _ _ q509 q510)
   have q512 := @Cash.Proof.aLeaf ℝ q6 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q513 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q463
   let q514 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q463
   have q515 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q463 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q514 q512 q513
   have q516 := Cash.Proof.left0 _ _ _ _ _ q515 (@Cash.Proof.aj ℝ q6 q514 q415)
   let q517 := Cash.Proof.node q514 q415
   have q518 := Cash.Proof.right0 _ _ _ _ _ q516 (@Cash.Proof.aj ℝ q6 q517 q464)
   let q519 := Cash.Proof.node q414 q225
   have q520 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q414 q225) (@Cash.Proof.aj ℝ q6 q519 q226)
   let q521 := Cash.Proof.node q519 q226
   have q522 := Cash.Proof.both _ _ _ _ _ _ _ q520 q86 (@Cash.Proof.azr ℝ q6 q521)
   have q523 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q517 q464) q521
   have q524 := @Cash.Proof.cLeaf ℝ q6 q119 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q525 := Cash.Proof.node q295 q500
   have q526 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q295 q500) q524 (@Cash.Proof.azr ℝ q6 q525)
   have q527 := Cash.Proof.left0 _ _ _ _ _ q526 (@Cash.Proof.aj ℝ q6 q525 q293)
   let q528 := Cash.Proof.node q525 q293
   have q529 := Cash.Proof.right0 _ _ _ _ _ q527 (@Cash.Proof.aj ℝ q6 q528 q432)
   let q530 := Cash.Proof.node q327 q146
   have q531 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q327 q146) (@Cash.Proof.aj ℝ q6 q530 q469)
   let q532 := Cash.Proof.node q252 q44
   have q533 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q44 q252) (@Cash.Proof.aj ℝ q6 q532 q135)
   let q534 := Cash.Proof.node q530 q469
   let q535 := Cash.Proof.node q532 q135
   have q536 := Cash.Proof.both _ _ _ _ _ _ _ q531 q533 (@Cash.Proof.aj ℝ q6 q534 q535)
   have q537 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q528 q432) (Cash.Proof.node q534 q535)
   have q538 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q518 q522 q523) (Cash.Proof.both _ _ _ _ _ _ _ q529 q536 q537) (@Cash.Proof.aj ℝ _ _ _)
   have q540 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q541 := @Cash.Proof.cLeaf ℝ q6 q194 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q542 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q220 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q463 Cash.Proof.z Cash.Proof.z Cash.Proof.z q540 q541 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q543 := @Cash.Proof.cLeaf ℝ q6 q93 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q544 := @Cash.Proof.both ℝ _ q240 q94 q514 q415 Cash.Proof.z Cash.Proof.z Cash.Proof.z q542 q543 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q545 := @Cash.Proof.cLeaf ℝ q6 q201 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q546 := @Cash.Proof.left0 ℝ _ q221 q55 q464 Cash.Proof.z q55 q545 (@Cash.Proof.azl ℝ q6 q55)
   have q547 := @Cash.Proof.both ℝ _ q384 q387 q517 q464 Cash.Proof.z q55 q55 q544 q546 (@Cash.Proof.azl ℝ q6 q55)
   have q548 := @Cash.Proof.aLeaf ℝ q6 q23 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
   have q549 := @Cash.Proof.both ℝ _ q173 q225 q414 q225 Cash.Proof.z q193 q193 q76 q548 (@Cash.Proof.azl ℝ q6 q193)
   have q550 := @Cash.Proof.cLeaf ℝ q6 q203 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q551 := @Cash.Proof.both ℝ _ q242 q364 q519 q226 q193 Cash.Proof.z q193 q549 q550 (@Cash.Proof.azr ℝ q6 q193)
   have q552 := @Cash.Proof.both ℝ _ q392 q366 (Cash.Proof.node q517 q464) q521 q55 q193 (Cash.Proof.node q55 q193) q547 q551 (@Cash.Proof.aj ℝ q6 q55 q193)
   have q553 := @Cash.Proof.cLeaf ℝ q6 q294 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q554 := @Cash.Proof.cLeaf ℝ q6 q212 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q555 := @Cash.Proof.both ℝ _ q334 q233 q295 q500 Cash.Proof.z Cash.Proof.z Cash.Proof.z q553 q554 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q556 := @Cash.Proof.cLeaf ℝ q6 q292 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q557 := @Cash.Proof.both ℝ _ q369 q335 q525 q293 Cash.Proof.z Cash.Proof.z Cash.Proof.z q555 q556 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q558 := @Cash.Proof.cLeaf ℝ q6 q101 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q559 := @Cash.Proof.both ℝ _ q376 q102 q528 q432 Cash.Proof.z Cash.Proof.z Cash.Proof.z q557 q558 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q560 := Cash.Proof.both _ _ _ _ _ _ _ q183 q158 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q561 := @Cash.Proof.cLeaf ℝ q6 q210 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q562 := @Cash.Proof.both ℝ _ q371 q234 q530 q469 Cash.Proof.z Cash.Proof.z Cash.Proof.z q560 q561 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q563 := @Cash.Proof.cLeaf ℝ q6 q250 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q564 := @Cash.Proof.cLeaf ℝ q6 q12 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q565 := Cash.Proof.both _ _ _ _ _ _ _ q563 q564 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q566 := @Cash.Proof.cLeaf ℝ q6 q134 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q567 := @Cash.Proof.both ℝ _ q374 q147 q532 q135 Cash.Proof.z Cash.Proof.z Cash.Proof.z q565 q566 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q568 := @Cash.Proof.both ℝ _ q373 q394 q534 q535 Cash.Proof.z Cash.Proof.z Cash.Proof.z q562 q567 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q569 := Cash.Proof.both _ _ _ _ _ _ _ q559 q568 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q570 := Cash.Proof.both _ _ _ _ _ _ _ q552 q569 (@Cash.Proof.azr ℝ _ _)
   have q573 := fun (q1 : ¬(1 + (t + d) / q2) / 2 ≤ (1 + q5) / 2 + d) => have q322 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q321 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q331 := (Cash.Proof.hmul _ _ _ _ _ q322 (@Cash.Proof.hpos ℝ q6
     (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q325 q328 q330) :); have q355 := (Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q33 q331 q354 :); have q379 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q286 q355 q378 :);
     have q400 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q170 q379 (Cash.Proof.both _ _ _ _ _ _ _ q393 q398 q399) :); have q408 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q331 q129
     (Cash.Proof.right1 _ _ _ _ _ q405 q407) :); have q428 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q408 (Cash.Proof.heqMul _ _ _ q89 q421) (Cash.Proof.left0 _ _ _ _ _ q426 q427) :);
     have q539 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q428 q511 q538 :); have q571 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q400 q539 q570 :);
     have q572 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q26 q571 (@Cash.Proof.both ℝ _ _ _ q55 q193 _ _ _ (@Cash.Proof.cLeaf ℝ _ q24 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q23 _ _ (@Eq.refl Bool true))
     (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q572 :)
   exact Classical.byContradiction q573)

lemma both (t : ℝ) (hd : 0 ≤ d) : fee (t+d) + fee (-t+d) ≤ 1 + 2*d := by
  have e : fee t + fee (-t) = 1 := by
    unfold fee length
    rw [neg_sq]; ring
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q7 := fun (q1 : ¬fee (t + d) + fee (-t + d) ≤ 1 + 2 * d) => have q3 : ((1 + 2 * d) : ℝ) < (fee (t + d) + fee (-t + d)) := ((not_le.mp q1) :); have q4 : ((fee (t + d)) : ℝ) ≤ (fee t + d) := ((@lipschitz t _ hd) :);
     have q5 : ((fee (-t + d)) : ℝ) ≤ (fee (-t) + d) := ((@lipschitz (-t) _ hd) :); (lt_irrefl _ (by linear_combination e + q3 + q4 + q5 : (0 : ℝ) < 0) :)
   exact Classical.byContradiction q7)

lemma flank (l : Line) (t : ℝ) :
    flankFee (l.tilt T t).f (l.tilt T t).v = fee t := by
  rw [flankFee, WithLp.prod_norm_eq_of_L2]
  change (1 + t / √(‖t‖^2 + ‖(1:ℝ)‖^2))/2 = fee t
  simp [fee, length]

lemma buy [Angular P] [Finite β] (T : Tripods S)
    (x : Desk P α) (l : Line) (t : ℝ) (f : α → β) :
    ∃ y, Debit x y id (fee t * log (Nat.card β)) ∧ Barrier T y l t f := by
  obtain ⟨y,k,b⟩ := Debit.flank x _ _ (l.tilt T t).ne f
  rw [flank] at k
  have := x.nonempty
  refine ⟨y,k.mono (mul_le_mul_of_nonneg_left ?_ fee_pos.le),b⟩
  exact log_le_log (Nat.cast_pos.mpr Nat.card_pos)
    (Nat.cast_le.mpr (Nat.card_le_card_of_injective _ Subtype.val_injective))

end Barrier

end OAI.NumberTheory.RankCircuits.Sharp
