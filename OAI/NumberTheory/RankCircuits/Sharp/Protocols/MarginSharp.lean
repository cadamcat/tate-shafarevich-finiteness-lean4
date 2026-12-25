-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Margin

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open DeskTheory
open scoped NumberField

variable {F : Type} [Field F] [NumberField F] {S : Scene} {P : Setup F S}

open Real Module
open Flow (Test)

namespace Sharp.Protocols

variable {α β γ A B : Type}

variable {K : Type} [Field K] [NumberField K] {N : Type}

open Analytic Filter

namespace Plan

variable (p : Plan K)

theorem distance (i) {y : ℝ} (e : y ≤ p.shelf i) :
    1 + |y - dimℚ K * p.wall i| ≤
    (p.shelf i - y) + dimℚ K * (rdLog K + p.B + 20) := by
  have b : 1 + |p.shelf i - dimℚ K * p.wall i| ≤
      dimℚ K * (rdLog K + p.B + 20) := by
    unfold shelf ideal HR.vol wall
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2
     have q2 := @NumberField.to_charZero _ _ qi2
     let q3 : ℝ := Nat.cast (finrank ℚ K)
     let q4 := p.w i
     let q5 := rdLog K
     let q6 := Band.ell (p.band i)
     let q7 := q3 * (q4 + HR.gaussianVol - q5 / 2) - q6 + 4 * error p i - q3 * (q4 + p.B + 1)
     let q8 := |q7|
     have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 18)
     let q10 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     have q11 := @Cash.Proof.cLeaf ℝ q10 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q10) q11
     have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 q3) q12 (@Cash.Proof.ajs ℝ _ _ _)
     have q14 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q13 (@deg_one _ _ qi2)
     have q15 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q10 (⟨1, 0, 0⟩) rfl) q14 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q11 (@Cash.Proof.azl ℝ _ _))
     have q16 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q5 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q5) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
       (@rdLog_nonneg _ _ qi2)
     let q17 := Cash.Proof.pre q5 1 Cash.Proof.eps
     have q18 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q10 q17)
     have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q18 rfl
     have q20 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q15 q16 q19
     have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨34, 0, 0⟩) (⟨34, 0, 0⟩) (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps) rfl
     have q22 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q10 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q10 (⟨34, 0, 0⟩) rfl) q21
     have q23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q10) (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q24 := @Cash.Proof.azr ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre HR.gaussianVol 1 Cash.Proof.eps))
     have q25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 HR.gaussianVol) q23 q24
     have q26 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q25 (And.left gaussian)
     have q27 := @Cash.Proof.epsL ℝ q10 (Cash.Proof.pre HR.gaussianVol 1 Cash.Proof.eps)
     have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q3 _ _ _ 1 q27) rfl
     have q29 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q15 q26 q28
     let q30 := Cash.Proof.pre q3 1 (Cash.Proof.pre HR.gaussianVol 1 Cash.Proof.eps)
     have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q30) (@Eq.refl Bool true)
     have q32 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q29 (@Cash.Proof.hpos ℝ q10 (⟨2, 0, 0⟩) rfl) q31
     have q33 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q22 q32 (@Cash.Proof.aj ℝ _ _ _)
     let q35 := |q7|
     have q36 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps) rfl
     have q37 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q10 2) q36
     have q38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q10 q17) rfl
     have q39 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 q5) q37 q38
     have q40 := @Cash.Proof.cLeaf ℝ q10 q17 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q41 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q10 q5 2) q39) q40
     have q42 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 q4) (@Cash.Proof.normAtom ℝ q10 HR.gaussianVol) (@Cash.Proof.aj ℝ _ _ _)
     let q43 := Cash.Proof.pre q4 1 Cash.Proof.eps
     let q44 := Cash.Proof.leaf ⟨1, 0, 0⟩ q43
     have q45 := @Cash.Proof.aj ℝ q10 q44 (Cash.Proof.leaf ⟨0, 1, 1⟩ q17)
     have q46 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q44 (Cash.Proof.leaf ⟨0, 1, 1⟩ q17)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre HR.gaussianVol 1 Cash.Proof.eps))
     have q47 := Cash.Proof.normSub _ _ _ _ _ q42 q41 (Cash.Proof.left0 _ _ _ _ _ q45 q46)
     have q48 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q10 q43)
     have q49 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q48 rfl
     have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) q18 rfl
     let q51 := Cash.Proof.pre q3 1 q43
     let q52 := Cash.Proof.leaf ⟨1, 0, 0⟩ q51
     let q53 := Cash.Proof.pre q3 1 q17
     let q54 := Cash.Proof.leaf ⟨0, 1, 1⟩ q53
     have q55 := Cash.Proof.mulR _ _ _ _ _ _ q49 q50 (@Cash.Proof.aj ℝ q10 q52 q54)
     have q56 := Cash.Proof.mulR _ _ _ _ _ _ q55 q28 (@Cash.Proof.ajs ℝ _ _ _)
     have q57 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 q3) q47 q56
     let q58 := Cash.Proof.pre q6 1 Cash.Proof.eps
     have q59 := @Cash.Proof.cLeaf ℝ q10 q58 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q60 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q10 q6) q59
     let q61 := Cash.Proof.node q52 q54
     let q62 := Cash.Proof.leaf ⟨0, 1, 0⟩ q58
     let q63 := Cash.Proof.leaf ⟨1, 0, 0⟩ q30
     have q64 := @Cash.Proof.aj ℝ q10 q63 (Cash.Proof.node q61 q62)
     have q65 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q61 q62) q64
     let q66 := Cash.Proof.pre (error p i) 1 Cash.Proof.eps
     have q67 := @Cash.Proof.ajs ℝ q10 q54 (Cash.Proof.leaf ⟨4, 0, 0⟩ q66)
     let q68 := Cash.Proof.node (Cash.Proof.leaf ⟨4, 0, 0⟩ q66) q54
     have q69 := Cash.Proof.left1 _ _ _ _ _ q67 (@Cash.Proof.aj ℝ q10 q52 q68)
     let q70 := Cash.Proof.node q52 q68
     have q71 := Cash.Proof.left0 _ _ _ _ _ q69 (@Cash.Proof.aj ℝ q10 q70 q62)
     have q72 := @Cash.Proof.aj ℝ q10 q63 (Cash.Proof.node q70 q62)
     have q73 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q10 q66) rfl
     have q74 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q10 4) (@Cash.Proof.normAtom ℝ q10 (error p i)) q73
     have q75 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q57 q60 q65) q74 (Cash.Proof.left1 _ _ _ _ _ q71 q72)
     let q76 := Cash.Proof.pre q3 1 Cash.Proof.eps
     have q77 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q76) rfl
     let q78 := Cash.Proof.pre p.B 1 Cash.Proof.eps
     have q79 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q10 q78)
     have q80 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q79 rfl
     let q81 := Cash.Proof.leaf ⟨1, 0, 0⟩ q76
     let q82 := Cash.Proof.pre q3 1 q78
     let q83 := Cash.Proof.leaf ⟨1, 0, 0⟩ q82
     have q84 := Cash.Proof.mulR _ _ _ _ _ _ q77 q80 (@Cash.Proof.ajs ℝ q10 q81 q83)
     have q85 := Cash.Proof.mulR _ _ _ _ _ _ q84 q49 (@Cash.Proof.ajs ℝ _ _ q52)
     have q86 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 q3) (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ q4 _ q44 _ _ (@Cash.Proof.normAtom ℝ q10 q4) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.ajs ℝ _ q44 _))
       (@Cash.Proof.normOne ℝ q10) (@Cash.Proof.left0 ℝ _ _ q44 _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ q44))) q85
     have q87 := @Cash.Proof.cLeaf ℝ q10 q51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q88 := @Cash.Proof.cLeaf ℝ q10 q82 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q89 := @Cash.Proof.cLeaf ℝ q10 q76 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q90 := Cash.Proof.leaf ⟨0, 1, 0⟩ q82
     let q91 := Cash.Proof.leaf ⟨0, 1, 0⟩ q76
     have q92 := @Cash.Proof.both ℝ _ q83 q81 q90 q91 Cash.Proof.z Cash.Proof.z Cash.Proof.z q88 q89 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q93 := Cash.Proof.both _ _ _ _ _ _ _ q87 q92 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q94 := @Cash.Proof.left0 ℝ _ q52 q68 (Cash.Proof.leaf ⟨0, 1, 0⟩ q51) Cash.Proof.z q68 q87 (@Cash.Proof.azl ℝ q10 q68)
     let q95 := Cash.Proof.node q91 q62
     have q96 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q10 q62 q91) (@Cash.Proof.aj ℝ q10 q90 q95)
     let q97 := Cash.Proof.node q90 q95
     have q98 := Cash.Proof.both _ _ _ _ _ _ _ q94 q96 (@Cash.Proof.aj ℝ q10 q68 q97)
     have q99 := @Cash.Proof.aj ℝ q10 q63 (Cash.Proof.node q68 q97)
     have q100 := Cash.Proof.normSub _ _ _ _ _ q75 (Cash.Proof.normNeg _ _ _ q86 q93) (Cash.Proof.left1 _ _ _ _ _ q98 q99)
     let q101 := Cash.Proof.pre q8 1 Cash.Proof.eps
     let q102 := Cash.Proof.leaf ⟨0, 1, 0⟩ q101
     let q103 := Cash.Proof.node q102 q62
     have q104 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q10 q62 q102) (@Cash.Proof.aj ℝ q10 q91 q103)
     let q105 := Cash.Proof.node q91 q103
     have q106 := Cash.Proof.left1 _ _ _ _ _ q104 (@Cash.Proof.aj ℝ q10 q90 q105)
     let q107 := Cash.Proof.node q90 q105
     have q108 := Cash.Proof.left1 _ _ _ _ _ q106 (@Cash.Proof.aj ℝ q10 q68 q107)
     let q109 := Cash.Proof.node q68 q107
     have q110 := Cash.Proof.left1 _ _ _ _ _ q108 (@Cash.Proof.aj ℝ q10 q63 q109)
     have q111 := @Cash.Proof.cLeaf ℝ q10 q101 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q112 := Cash.Proof.leaf ⟨1, 0, 0⟩ q101
     have q113 := @Cash.Proof.normNeg ℝ _ q8 q112 q102 (@Cash.Proof.normAtom ℝ q10 q8) q111
     have q115 := fun (q34 : q35 = q7) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q100 q113 q110) q34
     have q117 := @Cash.Proof.cLeaf ℝ q10 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q118 := @Cash.Proof.cLeaf ℝ q10 q66 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
     have q119 := @Cash.Proof.cLeaf ℝ q10 q53 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     let q120 := Cash.Proof.leaf ⟨0, 4, 0⟩ q66
     let q121 := Cash.Proof.leaf ⟨1, 0, 1⟩ q53
     have q122 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨4, 0, 0⟩ q66) q54 q120 q121 Cash.Proof.z Cash.Proof.z Cash.Proof.z q118 q119 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q123 := @Cash.Proof.cLeaf ℝ q10 q82 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q124 := @Cash.Proof.cLeaf ℝ q10 q76 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q125 := @Cash.Proof.cLeaf ℝ q10 q58 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q126 := Cash.Proof.leaf ⟨1, 0, 0⟩ q58
     have q127 := @Cash.Proof.both ℝ _ q91 q62 q81 q126 Cash.Proof.z Cash.Proof.z Cash.Proof.z q124 q125 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q128 := Cash.Proof.both _ _ _ _ _ _ _ q123 q127 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q129 := Cash.Proof.both _ _ _ _ _ _ _ q122 q128 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     let q130 := Cash.Proof.leaf ⟨0, 1, 0⟩ q30
     let q131 := Cash.Proof.node q120 q121
     have q132 := @Cash.Proof.both ℝ _ q63 (Cash.Proof.node q68 q97) q130 (Cash.Proof.node q131 (Cash.Proof.node q83 (Cash.Proof.node q81 q126))) Cash.Proof.z Cash.Proof.z Cash.Proof.z q117 q129 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     let q133 := Cash.Proof.node q102 q126
     have q134 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q10 q126 q102) (@Cash.Proof.aj ℝ q10 q81 q133)
     let q135 := Cash.Proof.node q81 q133
     have q136 := Cash.Proof.left1 _ _ _ _ _ q134 (@Cash.Proof.aj ℝ q10 q83 q135)
     let q137 := Cash.Proof.node q83 q135
     have q138 := Cash.Proof.left1 _ _ _ _ _ q136 (@Cash.Proof.aj ℝ q10 q131 q137)
     have q139 := @Cash.Proof.aj ℝ q10 q130 (Cash.Proof.node q131 q137)
     have q140 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q100 q132) q113 (Cash.Proof.left1 _ _ _ _ _ q138 q139)
     have q142 := fun (q116 : q35 = -q7) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q140 q116
     have q143 := And.right (And.right (@Cash.Rules.abs_rule ℝ q10 q7))
     have q145 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨15, 0, 0⟩) (⟨15, 0, 0⟩) (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps) rfl
     have q146 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q10 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q10 (⟨15, 0, 0⟩) rfl) q145
     have q147 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) q12 (@Cash.Proof.ajs ℝ _ _ _)) (@bound _ _ qi2 p)
     have q148 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨16, 0, 20⟩) (⟨0, 16, 20⟩) (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps) rfl
     have q149 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 20⟩) (⟨16, 0, 20⟩) (@Cash.Proof.epsR ℝ q10 q78) rfl
     have q150 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨0, 16, 20⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨16, 0, 20⟩ q78)
     have q151 := Cash.Proof.hmul _ _ _ _ _ q147 (@Cash.Proof.hpos ℝ q10 (⟨16, 0, 20⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q148 q149 q150)
     have q152 := @Cash.Proof.aLeaf ℝ q10 Cash.Proof.eps (⟨15, 0, 0⟩) (⟨0, 16, 20⟩) (⟨299, 0, 20⟩) rfl
     have q153 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨299, 0, 20⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨16, 0, 20⟩ q78)
     have q154 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q146 q151 (Cash.Proof.right0 _ _ _ _ _ q152 q153)
     have q155 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨31, 0, 41⟩) (⟨31, 0, 41⟩) (@Cash.Proof.epsR ℝ q10 q53) (@Eq.refl Bool true)
     let q156 := Cash.Proof.leaf ⟨1, 0, 0⟩ q53
     have q157 := @Cash.Proof.hmul ℝ _ Cash.Proof.Kind.ge Cash.Proof.Kind.gt q156 (Cash.Proof.leaf ⟨31, 0, 41⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨31, 0, 41⟩ q53) q20 (@Cash.Proof.hpos ℝ q10 (⟨31, 0, 41⟩) rfl) q155
     have q158 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 20⟩) (⟨16, 0, 20⟩) (@Cash.Proof.epsR ℝ q10 q17) rfl
     have q159 := Cash.Proof.hmul _ _ _ _ _ q16 (@Cash.Proof.hpos ℝ q10 (⟨16, 0, 20⟩) rfl) q158
     have q160 := @Cash.Proof.ajs ℝ q10 (Cash.Proof.leaf ⟨31, 0, 41⟩ q53) (Cash.Proof.leaf ⟨16, 0, 20⟩ q17)
     have q161 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q157 q159 q160
     have q162 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q154 q161 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have q163 := @Cash.Proof.cLeaf ℝ q10 q66 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q164 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q10 (error p i)) q163
     have q165 := @Cash.Proof.ajs ℝ q10 q81 (Cash.Proof.leaf ⟨0, 1, 0⟩ q66)
     have q166 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 q3) q164 q165
     have q167 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q166 (And.right (@error_bound _ _ qi2 p i))
     have q168 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q10 q66) rfl
     have q169 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q76) rfl
     have q170 := Cash.Proof.mulL _ _ _ _ _ _ q168 q169 (@Cash.Proof.aj ℝ _ q120 _)
     have q171 := Cash.Proof.hmul _ _ _ _ _ q167 (@Cash.Proof.hpos ℝ q10 (⟨4, 0, 0⟩) rfl) q170
     have q172 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q10 q76) rfl
     have q173 := Cash.Proof.mulR _ _ _ _ _ _ q172 q80 (@Cash.Proof.ajs ℝ q10 q91 q83)
     have q174 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q15 q147 q173
     have q175 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨26, 0, 20⟩) (⟨26, 0, 20⟩) (@Cash.Proof.epsR ℝ q10 q82) (@Eq.refl Bool true)
     have q176 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨26, 0, 20⟩) (⟨0, 26, 20⟩) (@Cash.Proof.epsR ℝ q10 q76) rfl
     let q177 := Cash.Proof.leaf ⟨26, 0, 20⟩ q82
     have q178 := @Cash.Proof.aj ℝ q10 q177 (Cash.Proof.leaf ⟨0, 26, 20⟩ q76)
     have q179 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q174 (@Cash.Proof.hpos ℝ q10 (⟨26, 0, 20⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q175 q176 q178)
     have q180 := @Cash.Proof.aLeaf ℝ q10 q76 (⟨4, 0, 0⟩) (⟨0, 26, 20⟩) (⟨58, 0, 20⟩) rfl
     let q181 := Cash.Proof.leaf ⟨58, 0, 20⟩ q76
     have q182 := Cash.Proof.right1 _ _ _ _ _ q180 (@Cash.Proof.aj ℝ q10 q177 q181)
     have q183 := @Cash.Proof.aj ℝ q10 q120 (Cash.Proof.node q177 q181)
     have q184 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q171 q179 (Cash.Proof.left1 _ _ _ _ _ q182 q183)
     have q185 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 q5) (@Cash.Proof.normAtom ℝ q10 p.B) (@Cash.Proof.ajs ℝ _ _ _)
     have q186 := @Cash.Proof.ajs ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q78) (Cash.Proof.leaf ⟨20, 0, 0⟩ Cash.Proof.eps)
     have q187 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node (Cash.Proof.leaf ⟨20, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q78)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q17)
     have q188 := Cash.Proof.normAdd _ _ _ _ _ q185 (@Cash.Proof.normNat ℝ q10 20) (Cash.Proof.left0 _ _ _ _ _ q186 q187)
     have q189 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q76) rfl
     have q190 := Cash.Proof.mulR _ _ _ _ _ _ q189 q80 (@Cash.Proof.ajs ℝ _ _ q83)
     have q191 := @Cash.Proof.ajs ℝ q10 (Cash.Proof.node q83 (Cash.Proof.leaf ⟨20, 0, 0⟩ q76)) q156
     have q192 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 q3) q188 (Cash.Proof.mulR _ _ _ _ _ _ q190 q19 q191)
     have q193 := @Cash.Proof.cLeaf ℝ q10 q53 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q194 := @Cash.Proof.cLeaf ℝ q10 q76 (⟨20, 0, 0⟩) (⟨0, 20, 0⟩) rfl
     have q195 := Cash.Proof.both _ _ _ _ _ _ _ q88 q194 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q196 := Cash.Proof.both _ _ _ _ _ _ _ q193 q195 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     let q197 := Cash.Proof.leaf ⟨0, 20, 0⟩ q76
     let q198 := Cash.Proof.node q197 q112
     have q199 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q10 q112 q197) (@Cash.Proof.aj ℝ q10 q90 q198)
     let q200 := Cash.Proof.leaf ⟨0, 1, 0⟩ q53
     let q201 := Cash.Proof.node q90 q198
     have q202 := Cash.Proof.right1 _ _ _ _ _ q199 (@Cash.Proof.aj ℝ q10 q200 q201)
     have q203 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node q200 q201)
     have q204 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ q8 _ q112 _ (@Cash.Proof.normOne ℝ q10) (@Cash.Proof.normAtom ℝ q10 q8) (@Cash.Proof.aj ℝ _ _ q112)) (Cash.Proof.normNeg _ _ _ q192 q196)
       (Cash.Proof.left1 _ _ _ _ _ q202 q203)
     have q206 := @Cash.Proof.cLeaf ℝ q10 (Cash.Proof.pre HR.gaussianVol 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q207 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q10 HR.gaussianVol) q206
     have q208 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre HR.gaussianVol 1 Cash.Proof.eps))
     have q209 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNat ℝ q10 3) q207 q208
     have q210 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q209 (And.right gaussian)
     have q211 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps) rfl
     have q212 := @Cash.Proof.epsR ℝ q10 (Cash.Proof.pre HR.gaussianVol 1 Cash.Proof.eps)
     have q213 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 2⟩) (⟨0, 1, 2⟩) q212 rfl
     have q214 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 2⟩ (Cash.Proof.pre HR.gaussianVol 1 Cash.Proof.eps))
     have q215 := Cash.Proof.hmul _ _ _ _ _ q210 (@Cash.Proof.hpos ℝ q10 (⟨1, 0, 2⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q211 q213 q214)
     have q216 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 2⟩) (⟨0, 1, 2⟩) (Cash.Proof.preL q3 _ _ _ 1 q27) rfl
     have q217 := @Cash.Proof.ajs ℝ q10 q81 (Cash.Proof.leaf ⟨0, 1, 2⟩ q30)
     have q218 := Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q15 q215 (Cash.Proof.mulR _ _ _ _ _ _ q77 q216 q217)
     have q219 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 2⟩) (⟨3, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q10 q30) rfl
     have q220 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q76) rfl
     have q221 := @Cash.Proof.aj ℝ q10 q130 (Cash.Proof.leaf ⟨3, 0, 0⟩ q76)
     have q222 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q218 (@Cash.Proof.hpos ℝ q10 (⟨3, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q219 q220 q221)
     have q223 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨21, 0, 19⟩) (⟨21, 0, 19⟩) (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps) rfl
     have q224 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q10 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q10 (⟨21, 0, 19⟩) rfl) q223
     have q225 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 19⟩) (⟨0, 1, 19⟩) (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps) rfl
     have q226 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 19⟩) (@Cash.Proof.epsR ℝ q10 q78) rfl
     let q227 := Cash.Proof.leaf ⟨1, 0, 19⟩ q78
     have q228 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨0, 1, 19⟩ Cash.Proof.eps) q227
     have q229 := Cash.Proof.hmul _ _ _ _ _ q147 (@Cash.Proof.hpos ℝ q10 (⟨1, 0, 19⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q225 q226 q228)
     have q230 := @Cash.Proof.aLeaf ℝ q10 Cash.Proof.eps (⟨21, 0, 19⟩) (⟨0, 1, 19⟩) (⟨1, 0, 0⟩) rfl
     have q231 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q227
     have q232 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q224 q229 (Cash.Proof.right0 _ _ _ _ _ q230 q231)
     have q233 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 19⟩) (@Cash.Proof.epsR ℝ q10 q17) rfl
     have q234 := Cash.Proof.hmul _ _ _ _ _ q16 (@Cash.Proof.hpos ℝ q10 (⟨1, 0, 19⟩) rfl) q233
     have q235 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q227) (Cash.Proof.leaf ⟨1, 0, 19⟩ q17)
     have q236 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q232 q234 q235
     have q237 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 19⟩) (⟨0, 1, 19⟩) (@Cash.Proof.epsL ℝ q10 q17) rfl
     have q238 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps) rfl
     have q239 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 19⟩) (⟨0, 1, 19⟩) (@Cash.Proof.epsL ℝ q10 q78) rfl
     have q240 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 19⟩ q78)
     let q241 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 19⟩ q78)
     have q242 := @Cash.Proof.aj ℝ q10 q241 (Cash.Proof.leaf ⟨0, 1, 19⟩ q17)
     have q243 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q238 q239 q240) q237 q242
     have q244 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 19⟩) q18 rfl
     have q245 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 19⟩) q79 rfl
     let q246 := Cash.Proof.leaf ⟨1, 0, 19⟩ q82
     have q247 := Cash.Proof.mulR _ _ _ _ _ _ q77 q245 (@Cash.Proof.ajs ℝ q10 q81 q246)
     let q248 := Cash.Proof.node q246 q81
     let q249 := Cash.Proof.leaf ⟨1, 0, 19⟩ q53
     have q250 := Cash.Proof.mulR _ _ _ _ _ _ q247 q244 (@Cash.Proof.ajs ℝ q10 q248 q249)
     have q251 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q241 (Cash.Proof.leaf ⟨0, 1, 19⟩ q17)) (Cash.Proof.node q249 q248)
     have q252 := Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q14 q236 (Cash.Proof.mulL _ _ _ _ _ _ q243 q250 q251)
     have q253 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 19⟩) (⟨320, 0, 20⟩) (⟨0, 16, 20⟩) (@Cash.Proof.epsR ℝ q10 q17) rfl
     have q254 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨320, 0, 20⟩) (⟨0, 320, 20⟩) (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps) rfl
     have q255 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 19⟩) (⟨320, 0, 20⟩) (⟨0, 16, 20⟩) (@Cash.Proof.epsR ℝ q10 q78) rfl
     let q256 := Cash.Proof.leaf ⟨0, 16, 20⟩ q78
     have q257 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨0, 320, 20⟩ Cash.Proof.eps) q256
     let q258 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 320, 20⟩ Cash.Proof.eps) q256
     let q259 := Cash.Proof.leaf ⟨0, 16, 20⟩ q17
     have q260 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q254 q255 q257) q253 (@Cash.Proof.aj ℝ q10 q258 q259)
     have q261 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 19⟩) (⟨320, 0, 20⟩) (⟨16, 0, 20⟩) (@Cash.Proof.epsR ℝ q10 q53) rfl
     have q262 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 19⟩) (⟨320, 0, 20⟩) (⟨16, 0, 20⟩) (@Cash.Proof.epsR ℝ q10 q82) rfl
     have q263 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨320, 0, 20⟩) (⟨320, 0, 20⟩) (@Cash.Proof.epsR ℝ q10 q76) rfl
     let q264 := Cash.Proof.leaf ⟨16, 0, 20⟩ q82
     let q265 := Cash.Proof.leaf ⟨320, 0, 20⟩ q76
     have q266 := Cash.Proof.mulL _ _ _ _ _ _ q262 q263 (@Cash.Proof.aj ℝ q10 q264 q265)
     let q267 := Cash.Proof.leaf ⟨16, 0, 20⟩ q53
     let q268 := Cash.Proof.node q264 q265
     have q269 := Cash.Proof.mulL _ _ _ _ _ _ q261 q266 (@Cash.Proof.aj ℝ q10 q267 q268)
     let q270 := Cash.Proof.node q258 q259
     have q271 := @Cash.Proof.aj ℝ q10 q270 (Cash.Proof.node q267 q268)
     have q272 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q252 (@Cash.Proof.hpos ℝ q10 (⟨320, 0, 20⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q260 q269 q271)
     have q273 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 q6) q23 (@Cash.Proof.azr ℝ q10 q126)
     have q274 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q273 (Band.ell_pos (p.band i))
     let q275 := Cash.Proof.node q265 q126
     have q276 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q265 q126) (@Cash.Proof.aj ℝ q10 q264 q275)
     let q277 := Cash.Proof.node q264 q275
     have q278 := Cash.Proof.left1 _ _ _ _ _ q276 (@Cash.Proof.aj ℝ q10 q267 q277)
     have q279 := @Cash.Proof.aj ℝ q10 q270 (Cash.Proof.node q267 q277)
     have q280 := @Cash.Proof.hadd ℝ _ Cash.Proof.Kind.ge Cash.Proof.Kind.gt (Cash.Proof.node q270 (Cash.Proof.node q267 q268)) q126 (Cash.Proof.node q270 (Cash.Proof.node q267 q277)) q272 q274 (Cash.Proof.left1 _ _ _ _ _ q278 q279)
     have q281 := @Cash.Proof.aLeaf ℝ q10 q76 (⟨3, 0, 0⟩) (⟨320, 0, 20⟩) (⟨383, 0, 20⟩) rfl
     let q282 := Cash.Proof.leaf ⟨383, 0, 20⟩ q76
     have q283 := Cash.Proof.right0 _ _ _ _ _ q281 (@Cash.Proof.aj ℝ q10 q282 q126)
     let q284 := Cash.Proof.node q282 q126
     have q285 := Cash.Proof.right1 _ _ _ _ _ q283 (@Cash.Proof.aj ℝ q10 q264 q284)
     let q286 := Cash.Proof.node q264 q284
     have q287 := Cash.Proof.right1 _ _ _ _ _ q285 (@Cash.Proof.aj ℝ q10 q267 q286)
     let q288 := Cash.Proof.node q130 q259
     have q289 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q130 q259) (@Cash.Proof.aj ℝ q10 q258 q288)
     have q290 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q258 q288) (Cash.Proof.node q267 q286)
     have q291 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q222 q280 (Cash.Proof.both _ _ _ _ _ _ _ q289 q287 q290)
     have q292 := @Cash.Proof.aLeaf ℝ q10 q53 (⟨0, 1, 0⟩) (⟨16, 0, 20⟩) (⟨0, 5, 20⟩) rfl
     have q293 := @Cash.Proof.aLeaf ℝ q10 q82 (⟨0, 1, 0⟩) (⟨16, 0, 20⟩) (⟨0, 5, 20⟩) rfl
     have q294 := @Cash.Proof.aLeaf ℝ q10 q76 (⟨0, 20, 0⟩) (⟨383, 0, 20⟩) (⟨0, 37, 20⟩) rfl
     let q295 := Cash.Proof.leaf ⟨0, 37, 20⟩ q76
     let q296 := Cash.Proof.node q112 q126
     have q297 := Cash.Proof.both _ _ _ _ _ _ _ q294 (@Cash.Proof.aj ℝ q10 q112 q126) (@Cash.Proof.aj ℝ q10 q295 q296)
     let q298 := Cash.Proof.leaf ⟨0, 5, 20⟩ q82
     let q299 := Cash.Proof.node q295 q296
     have q300 := Cash.Proof.both _ _ _ _ _ _ _ q293 q297 (@Cash.Proof.aj ℝ q10 q298 q299)
     let q301 := Cash.Proof.leaf ⟨0, 5, 20⟩ q53
     let q302 := Cash.Proof.node q298 q299
     have q303 := Cash.Proof.both _ _ _ _ _ _ _ q292 q300 (@Cash.Proof.aj ℝ q10 q301 q302)
     have q304 := @Cash.Proof.aLeaf ℝ q10 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 320, 20⟩) (⟨0, 299, 20⟩) rfl
     have q305 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨0, 299, 20⟩ Cash.Proof.eps) q256
     let q306 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 299, 20⟩ Cash.Proof.eps) q256
     have q307 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q304 q305) (@Cash.Proof.aj ℝ q10 q306 q288)
     let q308 := Cash.Proof.node q306 q288
     have q309 := @Cash.Proof.aj ℝ q10 q308 (Cash.Proof.node q301 q302)
     have q311 := @Cash.Proof.aLeaf ℝ q10 q82 (⟨26, 0, 20⟩) (⟨0, 5, 20⟩) (⟨1, 0, 0⟩) rfl
     have q312 := @Cash.Proof.aLeaf ℝ q10 q76 (⟨58, 0, 20⟩) (⟨0, 37, 20⟩) (⟨1, 0, 0⟩) rfl
     let q313 := Cash.Proof.node q81 q296
     have q314 := @Cash.Proof.right0 ℝ _ q295 q296 q181 q81 q313 q312 (@Cash.Proof.aj ℝ q10 q81 q296)
     have q315 := Cash.Proof.both _ _ _ _ _ _ _ q311 q314 (@Cash.Proof.aj ℝ q10 q83 q313)
     let q316 := Cash.Proof.node q120 q301
     let q317 := Cash.Proof.node q83 q313
     have q318 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q120 q301) q315 (@Cash.Proof.aj ℝ q10 q316 q317)
     have q319 := @Cash.Proof.aj ℝ q10 q308 (Cash.Proof.node q316 q317)
     have q321 := @Cash.Proof.cLeaf ℝ q10 Cash.Proof.eps (⟨299, 0, 20⟩) (⟨0, 299, 20⟩) rfl
     have q322 := @Cash.Proof.cLeaf ℝ q10 q78 (⟨16, 0, 20⟩) (⟨0, 16, 20⟩) rfl
     have q323 := Cash.Proof.both _ _ _ _ _ _ _ q321 q322 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q324 := @Cash.Proof.cLeaf ℝ q10 q17 (⟨16, 0, 20⟩) (⟨0, 16, 20⟩) rfl
     have q325 := @Cash.Proof.right1 ℝ _ q130 q259 (Cash.Proof.leaf ⟨16, 0, 20⟩ q17) Cash.Proof.z q130 q324 (@Cash.Proof.azr ℝ q10 q130)
     have q326 := Cash.Proof.both _ _ _ _ _ _ _ q323 q325 (@Cash.Proof.azl ℝ q10 q130)
     have q327 := @Cash.Proof.aLeaf ℝ q10 q53 (⟨31, 0, 41⟩) (⟨0, 5, 20⟩) (⟨1, 0, 1⟩) rfl
     have q328 := @Cash.Proof.right1 ℝ _ q120 q301 (Cash.Proof.leaf ⟨31, 0, 41⟩ q53) q121 q131 q327 (@Cash.Proof.aj ℝ q10 q120 q121)
     have q329 := Cash.Proof.right0 _ _ _ _ _ q328 (@Cash.Proof.aj ℝ q10 q131 q317)
     have q330 := @Cash.Proof.aj ℝ q10 q130 (Cash.Proof.node q131 q317)
     have q332 := @Cash.Proof.cLeaf ℝ q10 q101 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q333 := @Cash.Proof.both ℝ _ q102 q62 q112 q126 Cash.Proof.z Cash.Proof.z Cash.Proof.z q332 q125 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q334 := @Cash.Proof.both ℝ _ q91 q103 q81 q296 Cash.Proof.z Cash.Proof.z Cash.Proof.z q124 q333 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q335 := @Cash.Proof.both ℝ _ q90 q105 q83 q313 Cash.Proof.z Cash.Proof.z Cash.Proof.z q123 q334 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q336 := Cash.Proof.both _ _ _ _ _ _ _ q122 q335 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q337 := Cash.Proof.both _ _ _ _ _ _ _ q117 q336 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q341 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q10 q30) rfl
     have q342 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q82) rfl
     have q343 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q76) rfl
     have q344 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q10 q101) (@Eq.refl Bool true)
     have q345 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q58) (@Eq.refl Bool true)
     let q346 := Cash.Proof.leaf ⟨0, 2, 0⟩ q101
     let q347 := Cash.Proof.leaf ⟨2, 0, 0⟩ q58
     have q348 := Cash.Proof.mulL _ _ _ _ _ _ q344 q345 (@Cash.Proof.aj ℝ q10 q346 q347)
     let q349 := Cash.Proof.leaf ⟨2, 0, 0⟩ q76
     let q350 := Cash.Proof.node q346 q347
     have q351 := Cash.Proof.mulL _ _ _ _ _ _ q343 q348 (@Cash.Proof.aj ℝ q10 q349 q350)
     let q352 := Cash.Proof.leaf ⟨2, 0, 0⟩ q82
     let q353 := Cash.Proof.node q349 q350
     have q354 := Cash.Proof.mulL _ _ _ _ _ _ q342 q351 (@Cash.Proof.aj ℝ q10 q352 q353)
     have q355 := Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) (⟨0, 8, 0⟩) (@Cash.Proof.epsR ℝ q10 q66) rfl
     have q356 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q53) rfl
     have q357 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨0, 8, 0⟩ q66) q156
     let q358 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 8, 0⟩ q66) q156
     let q359 := Cash.Proof.node q352 q353
     have q360 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q355 q356 q357) q354 (@Cash.Proof.aj ℝ q10 q358 q359)
     let q361 := Cash.Proof.leaf ⟨0, 2, 0⟩ q30
     have q362 := @Cash.Proof.aj ℝ q10 q361 (Cash.Proof.node q358 q359)
     have q364 := @Cash.Proof.ajs ℝ q10 q361 (Cash.Proof.leaf ⟨0, 38, 0⟩ Cash.Proof.eps)
     have q365 := @Cash.Proof.aLeaf ℝ q10 q76 (⟨2, 0, 0⟩) (⟨38, 0, 0⟩) (⟨40, 0, 0⟩) rfl
     let q366 := Cash.Proof.leaf ⟨40, 0, 0⟩ q76
     have q367 := Cash.Proof.left0 _ _ _ _ _ q365 (@Cash.Proof.aj ℝ q10 q366 q350)
     let q368 := Cash.Proof.node q366 q350
     have q369 := Cash.Proof.left1 _ _ _ _ _ q367 (@Cash.Proof.aj ℝ q10 q352 q368)
     let q370 := Cash.Proof.node q352 q368
     have q371 := Cash.Proof.left1 _ _ _ _ _ q369 (@Cash.Proof.aj ℝ q10 q358 q370)
     have q372 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 38, 0⟩ Cash.Proof.eps) q361) (Cash.Proof.node q358 q370)
     have q373 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨38, 0, 0⟩) (⟨0, 38, 0⟩) (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps) rfl
     have q374 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨38, 0, 0⟩) (⟨38, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q76) rfl
     have q375 := Cash.Proof.mulL _ _ _ _ _ _ q373 q374 (@Cash.Proof.aj ℝ _ _ _)
     have q376 := Cash.Proof.hmul _ _ _ _ _ q14 (@Cash.Proof.hpos ℝ q10 (⟨38, 0, 0⟩) rfl) q375
     have q378 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps) rfl
     have q379 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q10 q53) rfl
     have q380 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q10 q82) rfl
     have q381 := Cash.Proof.mLeaf _ _ _ (⟨0, 20, 0⟩) (⟨2, 0, 0⟩) (⟨0, 40, 0⟩) (@Cash.Proof.epsR ℝ q10 q76) rfl
     have q382 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q101) rfl
     let q383 := Cash.Proof.leaf ⟨0, 40, 0⟩ q76
     let q384 := Cash.Proof.leaf ⟨2, 0, 0⟩ q101
     have q385 := Cash.Proof.mulL _ _ _ _ _ _ q381 q382 (@Cash.Proof.aj ℝ q10 q383 q384)
     let q386 := Cash.Proof.leaf ⟨0, 2, 0⟩ q82
     let q387 := Cash.Proof.node q383 q384
     have q388 := Cash.Proof.mulL _ _ _ _ _ _ q380 q385 (@Cash.Proof.aj ℝ q10 q386 q387)
     let q389 := Cash.Proof.leaf ⟨0, 2, 0⟩ q53
     have q390 := @Cash.Proof.aj ℝ q10 q389 (Cash.Proof.node q386 q387)
     have q391 := Cash.Proof.mulL _ _ _ _ _ _ q378 (Cash.Proof.mulL _ _ _ _ _ _ q379 q388 q390) (@Cash.Proof.aj ℝ _ _ _)
     have q393 := @Encoder.Design.Good.ratio _ _ qi2 _ _ _ _ _ _ _ _ _ _ (@good _ _ qi2 p) i
     have q394 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ q6 _ q62 _ (@Cash.Proof.normOne ℝ q10) q60 (@Cash.Proof.aj ℝ _ _ q62)) (ell_one _ q393)
     have q395 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q10 q58) rfl
     let q396 := Cash.Proof.leaf ⟨0, 2, 0⟩ q58
     have q397 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q396
     have q398 := Cash.Proof.hmul _ _ _ _ _ q394 (@Cash.Proof.hpos ℝ q10 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q378 q395 q397)
     have q399 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 (error p i)) q23 (@Cash.Proof.azr ℝ _ _)) (And.left (@error_bound _ _ qi2 p i))
     have q400 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q66) rfl
     have q401 := Cash.Proof.hmul _ _ _ _ _ q399 (@Cash.Proof.hpos ℝ q10 (⟨8, 0, 0⟩) rfl) q400
     have q402 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q398 q401 (@Cash.Proof.left1 ℝ _ _ q396 _ _ _ (@Cash.Proof.ajs ℝ _ q396 _) (@Cash.Proof.aj ℝ _ _ _))
     have q403 := @Cash.Proof.aLeaf ℝ q10 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
     have q404 := @Cash.Proof.ajs ℝ q10 q389 (Cash.Proof.leaf ⟨8, 0, 0⟩ q66)
     let q405 := Cash.Proof.node q384 q396
     have q406 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q384 q396) (@Cash.Proof.aj ℝ q10 q383 q405)
     let q407 := Cash.Proof.node q383 q405
     have q408 := Cash.Proof.left1 _ _ _ _ _ q406 (@Cash.Proof.aj ℝ q10 q386 q407)
     have q409 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node (Cash.Proof.leaf ⟨8, 0, 0⟩ q66) q389) (Cash.Proof.node q386 q407)
     have q410 := Cash.Proof.both _ _ _ _ _ _ _ q403 (Cash.Proof.both _ _ _ _ _ _ _ q404 q408 q409) (@Cash.Proof.aj ℝ _ _ _)
     have q412 := @Cash.Proof.cLeaf ℝ q10 q82 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q413 := @Cash.Proof.cLeaf ℝ q10 q76 (⟨40, 0, 0⟩) (⟨0, 40, 0⟩) rfl
     have q414 := @Cash.Proof.cLeaf ℝ q10 q101 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q415 := @Cash.Proof.cLeaf ℝ q10 q58 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q416 := @Cash.Proof.both ℝ _ q346 q347 q384 q396 Cash.Proof.z Cash.Proof.z Cash.Proof.z q414 q415 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q417 := @Cash.Proof.both ℝ _ q366 q350 q383 q405 Cash.Proof.z Cash.Proof.z Cash.Proof.z q413 q416 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q418 := @Cash.Proof.both ℝ _ q352 q368 q386 q407 Cash.Proof.z Cash.Proof.z Cash.Proof.z q412 q417 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
     have q419 := @Cash.Proof.cLeaf ℝ q10 q66 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
     have q420 := @Cash.Proof.aLeaf ℝ q10 q53 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
     have q421 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 8, 0⟩ q66) q156 (Cash.Proof.leaf ⟨8, 0, 0⟩ q66) q389 Cash.Proof.z q200 q200 q419 q420 (@Cash.Proof.azl ℝ q10 q200)
     have q422 := Cash.Proof.both _ _ _ _ _ _ _ q421 q418 (@Cash.Proof.azr ℝ q10 q200)
     have q423 := @Cash.Proof.aLeaf ℝ q10 Cash.Proof.eps (⟨0, 38, 0⟩) (⟨4, 0, 0⟩) (⟨0, 34, 0⟩) rfl
     have q424 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨0, 34, 0⟩ Cash.Proof.eps) q361
     have q425 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 38, 0⟩ Cash.Proof.eps) q361 (Cash.Proof.leaf ⟨4, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 34, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf
       ⟨0, 34, 0⟩ Cash.Proof.eps) q361) q423 q424
     have q426 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 34, 0⟩ Cash.Proof.eps) q361) q200
     have q430 := fun (q1 : ¬1 + q8 ≤ q3 * (q5 + p.B + 20)) => have q205 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q204 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q310 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q205 q291
       (Cash.Proof.both _ _ _ _ _ _ _ q307 q303 q309) :); have q320 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q184 q310 (Cash.Proof.right1 _ _ _ _ _ q318 q319) :);
       have q331 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q162 q320 (Cash.Proof.both _ _ _ _ _ _ _ q326 q329 q330) :); have q339 := (fun (q144 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q63 q109)) =>
       have q338 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q144 q331 q337 :); (Cash.Proof.hfalse q338 :) :); have q340 := (Or.resolve_left (Or.imp q115 q142 (And.right q143)) q339 :); have q363 := (Cash.Proof.heqMul _ _ _ q340
       (Cash.Proof.mulL _ _ _ _ _ _ q341 q360 q362) :); have q377 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q363 q376 (Cash.Proof.both _ _ _ _ _ _ _ q364 q371 q372) :); have q392 := (Cash.Proof.hmul _ _ _ _ _ q205
       (@Cash.Proof.hpos ℝ q10 (⟨2, 0, 0⟩) rfl) q391 :); have q411 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q392 q402 q410 :); have q427 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q377 q411
       (Cash.Proof.both _ _ _ _ _ _ _ q425 q422 q426) :); have q428 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q33 q427 (@Cash.Proof.right0 ℝ _ _ q200 _ _ q200 (@Cash.Proof.both ℝ _ _ _ _ q361 _ _ _
       (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q30 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q10 Cash.Proof.z)) (@Cash.Proof.azl ℝ q10 q200)) :);
       have q429 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q20 q428 q193 :); (Cash.Proof.hfalse q429 :)
     exact Classical.byContradiction q430)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   have q2 := @NumberField.to_charZero _ _ qi2
   let q3 : ℝ := Nat.cast (finrank ℚ K)
   let q4 := y - q3 * wall p i
   let q5 := |q4|
   have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 18)
   let q8 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q9 := |q4|
   have q10 := @Cash.Proof.epsL ℝ q8 (Cash.Proof.pre (wall p i) 1 Cash.Proof.eps)
   have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q3 _ _ _ 1 q10) rfl
   have q12 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q3) (@Cash.Proof.normAtom ℝ q8 (wall p i)) q11
   let q13 := Cash.Proof.pre q3 1 (Cash.Proof.pre (wall p i) 1 Cash.Proof.eps)
   have q14 := @Cash.Proof.cLeaf ℝ q8 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 y) (Cash.Proof.normNeg _ _ _ q12 q14) (@Cash.Proof.aj ℝ _ _ _)
   let q16 := Cash.Proof.pre q5 1 Cash.Proof.eps
   have q17 := @Cash.Proof.cLeaf ℝ q8 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q5) q17
   let q19 := Cash.Proof.pre y 1 Cash.Proof.eps
   let q20 := Cash.Proof.leaf ⟨1, 0, 0⟩ q19
   let q21 := Cash.Proof.leaf ⟨0, 1, 0⟩ q16
   let q22 := Cash.Proof.node q21 q20
   let q23 := Cash.Proof.leaf ⟨0, 1, 0⟩ q13
   have q24 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q20 q21) (@Cash.Proof.aj ℝ q8 q22 q23)
   have q26 := fun (q7 : q9 = q4) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q15 q18 q24) q7
   have q28 := @Cash.Proof.cLeaf ℝ q8 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q29 := @Cash.Proof.cLeaf ℝ q8 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q30 := Cash.Proof.both _ _ _ _ _ _ _ q28 q29 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   let q31 := Cash.Proof.leaf ⟨0, 1, 0⟩ q19
   let q32 := Cash.Proof.node q21 q31
   let q33 := Cash.Proof.leaf ⟨1, 0, 0⟩ q13
   have q34 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q31 q21) (@Cash.Proof.aj ℝ q8 q32 q33)
   have q35 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q15 q30) q18 q34
   have q37 := fun (q27 : q9 = -q4) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q35 q27
   have q38 := And.right (And.right (@Cash.Rules.abs_rule ℝ q8 q4))
   let q40 := shelf p i - q3 * wall p i
   let q41 := |q40|
   have q42 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (shelf p i)) (Cash.Proof.normNeg _ _ _ q12 q14) (@Cash.Proof.ajs ℝ _ _ q23)
   let q43 := Cash.Proof.pre (shelf p i) 1 Cash.Proof.eps
   have q44 := @Cash.Proof.cLeaf ℝ q8 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q45 := Cash.Proof.both _ _ _ _ _ _ _ q29 q44 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   let q46 := Cash.Proof.pre q41 1 Cash.Proof.eps
   let q47 := Cash.Proof.leaf ⟨1, 0, 0⟩ q46
   let q48 := Cash.Proof.leaf ⟨0, 1, 0⟩ q43
   have q49 := @Cash.Proof.aj ℝ q8 q33 (Cash.Proof.node q47 q48)
   have q50 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q47 q48) q49
   have q51 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q41) (Cash.Proof.normNeg _ _ _ q42 q45) q50
   have q52 := @And.right (0 ≤ |q40|) (q40 ≤ |q40| ∧ -q40 ≤ |q40| ∧ (|q40| = q40 ∨ |q40| = -q40)) (@Cash.Rules.abs_rule ℝ q8 q40)
   have q53 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q51 (And.left q52)
   have q54 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ y _ q31 _ (@Cash.Proof.normAtom ℝ q8 (shelf p i)) (@Cash.Proof.normNeg ℝ _ y q20 q31 (@Cash.Proof.normAtom ℝ q8 y) q28) (@Cash.Proof.ajs ℝ _ _ q31)) e
   have q55 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q8 q19) rfl
   have q56 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q43) rfl
   have q57 := Cash.Proof.mulL _ _ _ _ _ _ q55 q56 (@Cash.Proof.aj ℝ _ _ _)
   have q58 := Cash.Proof.hmul _ _ _ _ _ q54 (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 0⟩) rfl) q57
   have q59 := @Cash.Proof.aLeaf ℝ q8 q19 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q60 := Cash.Proof.right1 _ _ _ _ _ q59 (@Cash.Proof.aj ℝ q8 q21 q31)
   have q61 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.leaf ⟨2, 0, 0⟩ q43) q23
   have q62 := @Cash.Proof.aj ℝ q8 q32 (Cash.Proof.node q23 (Cash.Proof.leaf ⟨2, 0, 0⟩ q43))
   let q64 := Cash.Proof.pre q3 1 Cash.Proof.eps
   have q65 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q64) rfl
   have q66 := @Cash.Proof.epsL ℝ q8 (Cash.Proof.pre (rdLog K) 1 Cash.Proof.eps)
   have q67 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q3 _ _ _ 1 q66) rfl
   have q68 := @Cash.Proof.epsL ℝ q8 (Cash.Proof.pre p.B 1 Cash.Proof.eps)
   have q69 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q3 _ _ _ 1 q68) rfl
   let q70 := Cash.Proof.pre q3 1 (Cash.Proof.pre (rdLog K) 1 Cash.Proof.eps)
   let q71 := Cash.Proof.leaf ⟨1, 0, 0⟩ q70
   let q72 := Cash.Proof.pre q3 1 (Cash.Proof.pre p.B 1 Cash.Proof.eps)
   let q73 := Cash.Proof.leaf ⟨1, 0, 0⟩ q72
   have q74 := Cash.Proof.mulR _ _ _ _ _ _ q67 q69 (@Cash.Proof.aj ℝ q8 q71 q73)
   have q75 := Cash.Proof.mulR _ _ _ _ _ _ q65 q74 (@Cash.Proof.aj ℝ _ _ _)
   have q76 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q3) (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.aj ℝ _ _ _))
     (@Cash.Proof.normNat ℝ _ 20) (@Cash.Proof.ajs ℝ _ _ _)) q75
   have q77 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q47
   have q78 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normOne ℝ q8) (@Cash.Proof.normAtom ℝ q8 q41) q77
   have q79 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q80 := @Cash.Proof.cLeaf ℝ q8 q46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q81 := Cash.Proof.leaf ⟨0, 1, 0⟩ q46
   have q82 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q47 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q81 Cash.Proof.z Cash.Proof.z Cash.Proof.z q79 q80 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   let q83 := Cash.Proof.leaf ⟨20, 0, 0⟩ q64
   have q84 := @Cash.Proof.ajs ℝ q8 q83 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   let q85 := Cash.Proof.node q71 q73
   have q86 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q83) (Cash.Proof.node q85 q81)
   have q87 := Cash.Proof.both _ _ _ _ _ _ _ q84 (@Cash.Proof.aj ℝ q8 q85 q81) q86
   have q88 := Cash.Proof.normSub _ _ _ _ _ q76 (Cash.Proof.normNeg _ _ _ q78 q82) q87
   have q89 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q88 b
   have q90 := @Cash.Proof.cLeaf ℝ q8 q64 (⟨20, 0, 0⟩) (⟨0, 20, 0⟩) rfl
   have q91 := @Cash.Proof.cLeaf ℝ q8 q19 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q92 := Cash.Proof.both _ _ _ _ _ _ _ q90 q91 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q93 := @Cash.Proof.cLeaf ℝ q8 q70 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q94 := @Cash.Proof.cLeaf ℝ q8 q72 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q95 := @Cash.Proof.both ℝ _ q71 q73 (Cash.Proof.leaf ⟨0, 1, 0⟩ q70) (Cash.Proof.leaf ⟨0, 1, 0⟩ q72) Cash.Proof.z Cash.Proof.z Cash.Proof.z q93 q94 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q96 := Cash.Proof.both _ _ _ _ _ _ _ q95 q44 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q97 := Cash.Proof.both _ _ _ _ _ _ _ q92 q96 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q98 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normSub ℝ _ _ y _ q31 _ (@Cash.Proof.normAtom ℝ q8 (shelf p i)) (@Cash.Proof.normNeg ℝ _ y q20 q31 (@Cash.Proof.normAtom ℝ q8 y) q28)
     (@Cash.Proof.ajs ℝ _ _ q31)) q76 (@Cash.Proof.both ℝ _ q31 _ q83 q85 _ _ _ (@Cash.Proof.ajs ℝ _ q31 q83) (@Cash.Proof.ajs ℝ _ _ q85) (@Cash.Proof.aj ℝ _ _ _))) q97
   have q99 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ q5 _ _ _ (@Cash.Proof.normOne ℝ q8) (@Cash.Proof.normAtom ℝ q8 q5) (@Cash.Proof.aj ℝ _ _ _)) q98 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ q20 _ _ _
     (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ q20) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have q101 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q102 := Cash.Proof.both _ _ _ _ _ _ _ q101 q90 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   let q103 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q16) q20
   have q104 := Cash.Proof.right0 _ _ _ _ _ q102 (@Cash.Proof.azl ℝ q8 q103)
   have q105 := @Cash.Proof.left0 ℝ _ q85 q81 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q70) (Cash.Proof.leaf ⟨0, 1, 0⟩ q72)) Cash.Proof.z q81 q95 (@Cash.Proof.azl ℝ q8 q81)
   have q106 := Cash.Proof.right0 _ _ _ _ _ q105 (@Cash.Proof.aj ℝ q8 q81 q48)
   have q107 := @Cash.Proof.aj ℝ q8 q103 (Cash.Proof.node q81 q48)
   have q109 := @Cash.Proof.cLeaf ℝ q8 q16 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q110 := @Cash.Proof.both ℝ _ q21 q31 (Cash.Proof.leaf ⟨1, 0, 0⟩ q16) q20 Cash.Proof.z Cash.Proof.z Cash.Proof.z q109 q91 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q111 := @Cash.Proof.aLeaf ℝ q8 q43 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q112 := Cash.Proof.leaf ⟨1, 0, 0⟩ q43
   have q113 := Cash.Proof.right1 _ _ _ _ _ q111 (@Cash.Proof.aj ℝ q8 q81 q112)
   let q114 := Cash.Proof.node q81 q112
   have q115 := Cash.Proof.left1 _ _ _ _ _ q113 (@Cash.Proof.aj ℝ q8 q23 q114)
   have q116 := Cash.Proof.both _ _ _ _ _ _ _ q110 q115 (@Cash.Proof.azl ℝ q8 (Cash.Proof.node q23 q114))
   have q121 := @Cash.Proof.cLeaf ℝ q8 q43 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q122 := Cash.Proof.both _ _ _ _ _ _ _ q14 q121 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q123 := @Cash.Proof.normNeg ℝ _ (-q40) (Cash.Proof.node q33 q48) (Cash.Proof.node q23 q112) (Cash.Proof.normNeg _ _ _ q42 q45) q122
   have q124 := @Cash.Proof.aj ℝ q8 q23 (Cash.Proof.node q47 q112)
   have q125 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q47 q112) q124
   have q126 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q41) q123 q125
   have q127 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q126 (And.left (And.right q52))
   have q131 := fun (q1 : ¬1 + q5 ≤ shelf p i - y + q3 * (rdLog K + p.B + 20)) => have q100 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q99 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q108 := (Cash.Proof.hadd _ _ _ _ _ q89 q100
     (Cash.Proof.both _ _ _ _ _ _ _ q104 q106 q107) :); have q119 := (fun (q39 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q22 q23)) => have q63 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q58 q39
     (Cash.Proof.both _ _ _ _ _ _ _ q60 q61 q62) :); have q117 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q63 q108 q116 :); have q118 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q53 q117
     (@Cash.Proof.both ℝ _ q33 _ q23 q114 _ _ _ q14 (@Cash.Proof.both ℝ _ q47 q48 q81 q112 _ _ _ q80 (@Cash.Proof.cLeaf ℝ _ q43 _ _ rfl) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) :);
     (Cash.Proof.hfalse q118 :) :); have q129 := (fun (q120 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q32 q33)) => have q128 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q127 (@Cash.Proof.hadd ℝ _ _ _ _ _ _ q120 q108
     (@Cash.Proof.both ℝ _ q32 q33 q103 _ _ _ _ q110 (@Cash.Proof.aj ℝ _ q33 _) (@Cash.Proof.azl ℝ _ _))) (@Cash.Proof.both ℝ _ q23 _ q33 _ _ _ _ q29 (@Cash.Proof.both ℝ _ q47 q112 q81 q48 _ _ _ q80 q44 (@Cash.Proof.azl ℝ q8 Cash.Proof.z))
     (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) :); (Cash.Proof.hfalse q128 :) :); (Or.elim (Or.imp q26 q37 (And.right q38)) q119 q129 :)
   exact Classical.byContradiction q131)

set_option maxHeartbeats 4000000 in
theorem rent (i) {y δ : ℝ} (pos : 0 < δ)
    (small : δ * (p.t.a * dimℚ K * (rdLog K + p.B + 20)) ≤ p.eps / p.B)
    (e : p.u * y ≤ p.limit i) :
    p.h * (δ * (1 + |y - dimℚ K * p.wall i|)) ≤
    p.eps * (p.limit i - p.u * y) + p.eps / p.B := by
  have b := le_of_mul_le_mul_left e p.u_pos
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (p.distance i b) pos.le) p.h_pos.le).trans
  rw [mul_add,mul_add,limit,←mul_sub]
  apply add_le_add
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2
     have q1 := @mul_assoc ℝ instSemigroup (h p) δ (shelf p i - y)
     have q2 := @congrArg _ Prop _ _ (fun _a => _a ≤ eps p * (u p * (shelf p i - y))) (Eq.symm q1)
     have q3 := @mul_assoc ℝ instSemigroup (eps p) (u p) (shelf p i - y)
     have q4 := @congrArg _ Prop _ _ (fun _a => h p * δ * (shelf p i - y) ≤ _a) (Eq.symm q3)
     have q5 := @IsOrderedRing.toMulPosMono _ _ _ instIsOrderedRing
     let q7 := p.t.a
     let q8 : ℝ := Nat.cast p.t.L
     let q9 := q7 / q8 * δ
     have q10 := @NumberField.to_charZero _ _ qi2
     let q11 : ℝ := Nat.cast (finrank ℚ K)
     let q12 := q11 * q8
     let q14 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     let q15 := q12⁻¹
     let q16 := Cash.Proof.pre q15 1 Cash.Proof.eps
     let q17 := Cash.Proof.pre (eps p) 1 q16
     let q18 := Cash.Proof.leaf ⟨1, 0, 0⟩ q17
     let q19 := Cash.Proof.pre (Cash.L.Lg q18) 1 Cash.Proof.eps
     let q20 := Cash.Proof.leaf ⟨1, 0, 0⟩ q19
     let q21 := q8⁻¹
     let q22 := Cash.Proof.pre δ 1 Cash.Proof.eps
     let q23 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 1 (Cash.Proof.pre q21 1 q22))
     let q24 := Cash.Proof.pre (Cash.L.Lg q23) 1 Cash.Proof.eps
     let q25 := Cash.Proof.leaf ⟨0, 1, 0⟩ q24
     let q26 := Cash.Proof.node q20 q25
     have q28 := Cash.Proof.preL (eps p) _ _ _ 1 (@Cash.Proof.epsL ℝ q14 q16)
     have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 rfl
     have q30 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q14) (@Cash.Proof.azl ℝ q14 Cash.Proof.z)
     let q31 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (eps p) 1 Cash.Proof.eps)
     have q32 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q14 (eps p)) q30 (@Cash.Proof.azr ℝ q14 q31)
     have q33 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q32 (And.left (@eps_pos _ _ qi2 p))
     let q35 := Cash.Proof.leaf ⟨1, 0, 0⟩ q16
     have q36 := And.right (And.right (@Cash.Rules.inv_rule ℝ q14 q12))
     have q38 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q14) (@Cash.Proof.azl ℝ q14 Cash.Proof.z)
     have q39 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q14 q15) q38 (@Cash.Proof.azr ℝ q14 q35)
     let q44 := Cash.Proof.pre q8 1 Cash.Proof.eps
     have q45 := Cash.Proof.preL q11 _ _ _ 1 (@Cash.Proof.epsL ℝ q14 q44)
     have q46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q45 rfl
     have q47 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q14 q11) (@Cash.Proof.normAtom ℝ q14 q8) q46
     let q48 := Cash.Proof.pre q11 1 q44
     have q49 := @Cash.Proof.cLeaf ℝ q14 q48 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q50 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q14) (Cash.Proof.normNeg _ _ _ q47 q49) (@Cash.Proof.azl ℝ _ _)
     let q53 := Cash.Proof.leaf ⟨1, 0, 0⟩ q48
     let q55 := Cash.Proof.pre q11 1 Cash.Proof.eps
     let q56 := Cash.Proof.leaf ⟨1, 0, 0⟩ q55
     have q57 := @Cash.Proof.cLeaf ℝ q14 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q58 := Cash.Proof.left0 _ _ _ _ _ q57 (@Cash.Proof.azl ℝ q14 q56)
     have q59 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q14 (⟨1, 0, 0⟩) rfl)
     have q60 := @Cash.Proof.cLeaf ℝ q14 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q61 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q14) q60
     have q62 := @Cash.Proof.ajs ℝ q14 q56 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
     have q63 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q14 q11) q61 q62
     have q64 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q63 (@deg_one _ _ qi2)
     have q65 := @Cash.Proof.cLeaf ℝ q14 q55 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q66 := Cash.Proof.both _ _ _ _ _ _ _ q57 q65 (@Cash.Proof.azl ℝ q14 Cash.Proof.z)
     have q67 := @Cash.Proof.cLeaf ℝ q14 q55 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q68 := Cash.Proof.both _ _ _ _ _ _ _ q60 q67 (@Cash.Proof.azl ℝ q14 Cash.Proof.z)
     have q69 := Cash.L.negD _ _ 6 q68 (Cash.L.negD _ _ 5 q66 (Cash.L.packD _ _ q64))
     have q71 := fun (q54 : Cash.L.D q56 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q14 Cash.L.Rules.realLaw q56) (@Cash.L.linkOne ℝ q14 Cash.L.Rules.realLaw) q58 (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q54 q59 q69
       (@Cash.L.topD ℝ _ _) rfl
     have q73 := And.left (And.right (@Cash.Rules.inv_rule ℝ q14 q8))
     let q75 := Cash.Proof.pre q21 1 Cash.Proof.eps
     have q76 := @Cash.Proof.cLeaf ℝ q14 q75 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q77 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q14 q21) q76
     have q78 := @Cash.Proof.azl ℝ q14 (Cash.Proof.leaf ⟨0, 1, 0⟩ q75)
     have q79 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q14) q77 q78
     have q82 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q7 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q7) q30 (@Cash.Proof.azr ℝ _ _)) (And.left (span p.t))
     let q84 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 1 q75)
     have q85 := Cash.Proof.preL q21 _ _ _ 1 (@Cash.Proof.epsL ℝ q14 q22)
     have q86 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q7 _ _ _ 1 q85) (@Eq.refl Bool true)
     let q87 := Cash.Proof.leaf ⟨1, 0, 0⟩ q22
     have q88 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q14 δ) q30 (@Cash.Proof.azr ℝ q14 q87)
     have q89 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q88 pos
     have q99 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q14 q11) q38 (@Cash.Proof.azr ℝ q14 q56)
     have q100 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q99 (@Cash.Rules.natNonneg ℝ q14 (finrank ℚ K))
     have q101 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q8 _ _ _ _ (@Cash.Proof.normAtom ℝ q14 q8) q38 (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ q14 p.t.L)
     have q103 := fun (q98 : Cash.L.D q53 2) => Cash.L.Product.conflict _ _ _ q46 5 5 _ (Cash.L.packD _ _ q100) (Cash.L.packD _ _ q101) q98 rfl
     have q106 := fun (q97 : q12 < 0) => have q104 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q50 q97 :); have q105 := (Cash.L.intersect _ 1 6 (Cash.L.packD _ _ q104) (Cash.L.negD _ _ _ q49 (Cash.L.refute _ _ q103)) :);
       (Cash.L.botD _ q105 :)
     have q108 := fun (q92 : Cash.L.D q35 2) => have q96 := (fun (q93 : 0 ≤ q15) => have q94 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q39 q93 :); have q95 := (Cash.L.intersect _ 5 _ (Cash.L.packD _ _ q94) q92 :);
       (Cash.L.botD _ q95 :) :); (Or.elim (And.left (@Cash.Rules.inv_rule ℝ q14 q12)) q96 q106 :)
     have q110 := fun (q91 : Cash.L.D q18 2) => Cash.L.Product.conflict _ _ _ q29 1 _ _ (Cash.L.packD _ _ q33) (Cash.L.refute _ _ q108) q91 (@Eq.refl Bool true)
     have q111 := Cash.Proof.preL q7 _ _ _ 1 (@Cash.Proof.epsL ℝ q14 q75)
     have q112 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q111 rfl
     have q113 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q14 q7) (@Cash.Proof.normAtom ℝ q14 q21) q112
     have q114 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q14 q7 q8) q113) (@Cash.Proof.normAtom ℝ q14 δ) q86
     have q115 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q14 (eps p)) (@Eq.trans ℝ _ _ q35 (@Cash.Rules.div_rule ℝ _ _ q12) (@Cash.Proof.normMul ℝ _ _ q15 _ q35 q35 (@Cash.Proof.normOne ℝ q14) (@Cash.Proof.normAtom ℝ q14 q15)
       (@Cash.Proof.mLeaf ℝ _ _ q16 q16 _ _ _ (@Cash.Proof.epsL ℝ q14 q16) (@Eq.refl Bool true)))) q29
     have q116 := @Cash.Proof.cLeaf ℝ q14 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q117 := @Cash.Proof.normNeg ℝ _ (eps p * (1 / q12)) q18 (Cash.Proof.leaf ⟨0, 1, 0⟩ q17) q115 q116
     have q118 := Cash.Proof.normSub _ _ _ _ _ q114 q117 (@Cash.Proof.aj ℝ _ q23 _)
     have q120 := @Cash.Proof.cLeaf ℝ q14 q17 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q121 := @Cash.Proof.left1 ℝ _ q23 (Cash.Proof.leaf ⟨0, 1, 0⟩ q17) q18 Cash.Proof.z q23 q120 (@Cash.Proof.azr ℝ q14 q23)
     have q122 := @Cash.Proof.cLeaf ℝ q14 q19 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q123 := Cash.Proof.leaf ⟨1, 0, 0⟩ q24
     have q124 := Cash.Proof.left0 _ _ _ _ _ q122 (@Cash.Proof.azl ℝ q14 q123)
     have q125 := @Cash.Proof.cLeaf ℝ q14 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q126 := @Cash.Proof.cLeaf ℝ q14 q24 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q127 := Cash.Proof.both _ _ _ _ _ _ _ q125 q126 (@Cash.Proof.azl ℝ q14 Cash.Proof.z)
     let q152 := Cash.Proof.pre (rdLog K) 1 Cash.Proof.eps
     let q153 := Cash.Proof.pre p.B 1 Cash.Proof.eps
     let q154 := Cash.Proof.leaf ⟨1, 0, 0⟩ q153
     let q155 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q152) q154
     let q156 := Cash.Proof.node (Cash.Proof.leaf ⟨20, 0, 0⟩ Cash.Proof.eps) q155
     let q157 := Cash.Proof.pre (Cash.L.Lg q156) 1 Cash.Proof.eps
     let q158 := Cash.Proof.leaf ⟨1, 0, 0⟩ q157
     let q159 := Cash.Proof.pre q7 1 Cash.Proof.eps
     let q160 := Cash.Proof.pre q11 1 q159
     let q161 := Cash.Proof.leaf ⟨1, 0, 0⟩ q160
     let q162 := Cash.Proof.pre (Cash.L.Lg q161) 1 Cash.Proof.eps
     let q163 := Cash.Proof.leaf ⟨1, 0, 0⟩ q162
     let q164 := Cash.Proof.pre q11 1 (Cash.Proof.pre q7 1 q152)
     let q165 := Cash.Proof.pre q11 1 (Cash.Proof.pre q7 1 q153)
     let q166 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q164) (Cash.Proof.leaf ⟨1, 0, 0⟩ q165)) (Cash.Proof.leaf ⟨20, 0, 0⟩ q160)
     let q167 := Cash.Proof.pre (Cash.L.Lg q166) 1 Cash.Proof.eps
     let q168 := Cash.Proof.leaf ⟨0, 1, 0⟩ q167
     let q169 := Cash.Proof.node q158 (Cash.Proof.node q163 q168)
     have q170 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) (@Cash.Proof.epsR ℝ q14 q160) rfl
     have q171 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ q11 q159 q152 _ 1 (@Cash.Proof.preL ℝ _ q7 _ q152 q152 1 (@Cash.Proof.epsL ℝ _ q152))) rfl
     have q172 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ q11 q159 q153 _ 1 (@Cash.Proof.preL ℝ _ q7 _ q153 q153 1 (@Cash.Proof.epsL ℝ _ q153))) rfl
     have q173 := Cash.Proof.mulR _ _ _ _ _ _ q171 q172 (@Cash.Proof.aj ℝ _ _ _)
     have q174 := Cash.Proof.mulR _ _ _ _ _ _ q170 q173 (@Cash.Proof.ajs ℝ _ _ _)
     have q175 := @Cash.Proof.cLeaf ℝ q14 q157 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q176 := @Cash.Proof.cLeaf ℝ q14 q162 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q177 := Cash.Proof.leaf ⟨1, 0, 0⟩ q167
     have q178 := Cash.Proof.left0 _ _ _ _ _ q176 (@Cash.Proof.azl ℝ q14 q177)
     have q179 := Cash.Proof.both _ _ _ _ _ _ _ q175 q178 (@Cash.Proof.azl ℝ q14 q177)
     have q180 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q14 Cash.L.Rules.realLaw q161) (@Cash.L.linkAtom ℝ q14 Cash.L.Rules.realLaw q156) (@Cash.L.linkAtom ℝ q14 Cash.L.Rules.realLaw q166) q174
       (@Cash.Proof.ajs ℝ q14 q163 q158) q179
     have q182 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q14 q160) rfl
     have q183 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 19⟩) (@Cash.Proof.preL ℝ _ q11 q159 q152 _ 1 (@Cash.Proof.preL ℝ _ q7 _ q152 q152 1 (@Cash.Proof.epsL ℝ _ q152))) rfl
     have q184 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 19⟩) (@Cash.Proof.preL ℝ _ q11 q159 q153 _ 1 (@Cash.Proof.preL ℝ _ q7 _ q153 q153 1 (@Cash.Proof.epsL ℝ _ q153))) rfl
     have q185 := Cash.Proof.mulR _ _ _ _ _ _ q183 q184 (@Cash.Proof.aj ℝ _ _ _)
     have q186 := Cash.Proof.mulR _ _ _ _ _ _ q182 q185 (@Cash.Proof.ajs ℝ _ q161 _)
     have q188 := Cash.Proof.preR q11 _ _ _ 1 (@Cash.Proof.epsR ℝ q14 q159)
     have q189 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q188 rfl
     have q191 := fun (q187 : Cash.L.D q161 6) => Cash.L.Product.conflict _ _ _ q189 1 _ _ (Cash.L.packD _ _ q82) (Cash.L.refute _ _ q71) q187 rfl
     have q193 := @Cash.Proof.aLeaf ℝ q14 Cash.Proof.eps (⟨19, 0, 0⟩) (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) rfl
     have q194 := @Cash.Proof.aj ℝ q14 (Cash.Proof.leaf ⟨20, 0, 0⟩ Cash.Proof.eps) q155
     have q195 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) (@Cash.Proof.epsL ℝ q14 Cash.Proof.eps) rfl
     have q196 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 19⟩) (⟨20, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q14 q152) rfl
     have q197 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 19⟩) (⟨20, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q14 q153) rfl
     have q198 := Cash.Proof.mulL _ _ _ _ _ _ q196 q197 (@Cash.Proof.aj ℝ _ _ q154)
     have q200 := @Cash.Proof.ajs ℝ q14 q155 (Cash.Proof.leaf ⟨20, 0, 0⟩ Cash.Proof.eps)
     have q201 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q14 (rdLog K)) (@Cash.Proof.normAtom ℝ q14 p.B) (@Cash.Proof.aj ℝ _ _ q154)
     have q202 := Cash.Proof.normAdd _ _ _ _ _ q201 (@Cash.Proof.normNat ℝ q14 20) q200
     have q203 := @Cash.Proof.aLeaf ℝ q14 Cash.Proof.eps (⟨20, 0, 0⟩) (⟨0, 1, 0⟩) (⟨19, 0, 0⟩) rfl
     have q204 := @Cash.Proof.aj ℝ q14 (Cash.Proof.leaf ⟨19, 0, 0⟩ Cash.Proof.eps) q155
     have q205 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨20, 0, 0⟩ Cash.Proof.eps) q155 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨19, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf
       ⟨19, 0, 0⟩ Cash.Proof.eps) q155) q203 q204
     have q207 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 18)
     have q208 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q14 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q14 (⟨20, 0, 0⟩) rfl) q195
     have q209 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ q154 _ (@Cash.Proof.normAtom ℝ q14 (rdLog K)) (@Cash.Proof.normAtom ℝ q14 p.B) (@Cash.Proof.ajs ℝ _ _ q154)) (@Cash.Proof.normNat ℝ q14 20)
       (@Cash.Proof.left0 ℝ _ q154 _ _ _ _ (@Cash.Proof.ajs ℝ _ q154 _) (@Cash.Proof.aj ℝ _ _ _))
     have q210 := @Cash.Proof.cLeaf ℝ q14 Cash.Proof.eps (⟨20, 0, 0⟩) (⟨0, 20, 0⟩) rfl
     have q211 := @Cash.Proof.cLeaf ℝ q14 q153 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q212 := Cash.Proof.both _ _ _ _ _ _ _ q210 q211 (@Cash.Proof.azl ℝ q14 Cash.Proof.z)
     have q213 := @Cash.Proof.cLeaf ℝ q14 q152 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q214 := Cash.Proof.both _ _ _ _ _ _ _ q212 q213 (@Cash.Proof.azl ℝ q14 Cash.Proof.z)
     have q215 := @Cash.Proof.aLeaf ℝ q14 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 20, 0⟩) (⟨0, 19, 0⟩) rfl
     let q216 := Cash.Proof.leaf ⟨0, 1, 0⟩ q153
     have q217 := @Cash.Proof.aj ℝ q14 (Cash.Proof.leaf ⟨0, 19, 0⟩ Cash.Proof.eps) q216
     let q218 := Cash.Proof.leaf ⟨0, 1, 0⟩ q152
     have q219 := @Cash.Proof.aj ℝ q14 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 19, 0⟩ Cash.Proof.eps) q216) q218
     have q220 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q215 q217) q219
     have q221 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q14) (Cash.Proof.normNeg _ _ _ q209 q214) q220
     have q223 := @Cash.Proof.aLeaf ℝ q14 Cash.Proof.eps (⟨20, 0, 0⟩) (⟨0, 19, 0⟩) (⟨1, 0, 0⟩) rfl
     have q224 := @Cash.Proof.aj ℝ q14 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q216
     have q225 := @Cash.Proof.aj ℝ q14 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q216) q218
     have q226 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q223 q224) q225
     have q228 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q154 _ _ (@Cash.Proof.normAtom ℝ q14 p.B) q61 (@Cash.Proof.ajs ℝ _ q154 _)) (@bound _ _ qi2 p)
     have q229 := @Cash.Proof.cLeaf ℝ q14 q153 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q230 := Cash.Proof.both _ _ _ _ _ _ _ q60 q229 (@Cash.Proof.azl ℝ q14 Cash.Proof.z)
     have q231 := @Cash.Proof.left0 ℝ _ (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q216) q218 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q154) Cash.Proof.z q218 q230 (@Cash.Proof.azl ℝ q14 q218)
     have q233 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q14 (rdLog K)) q30 (@Cash.Proof.azr ℝ _ _)) (@rdLog_nonneg _ _ qi2)
     have q235 := fun (q206 : ¬1 ≤ rdLog K + p.B + 20) => have q222 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q221 (@Cash.Proof.negLE ℝ _ _ _ q206) :); have q227 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q208 q222 q226 :);
       have q232 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q227 q228 q231 :); have q234 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q233 q232 q213 :); (Cash.Proof.hfalse q234 :)
     have q236 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q202 q61 q205) (Classical.byContradiction q235)
     have q237 := Cash.Proof.mLeaf _ _ _ (⟨19, 0, 0⟩) (⟨1, 0, 18⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q14 Cash.Proof.eps) rfl
     have q238 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 18⟩) (⟨1, 0, 18⟩) (@Cash.Proof.epsR ℝ q14 q152) rfl
     have q239 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 18⟩) (⟨1, 0, 18⟩) (@Cash.Proof.epsR ℝ q14 q153) rfl
     have q240 := Cash.Proof.mulL _ _ _ _ _ _ q238 q239 (@Cash.Proof.aj ℝ _ _ _)
     have q241 := @Cash.Proof.aj ℝ q14 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 18⟩ q152) (Cash.Proof.leaf ⟨1, 0, 18⟩ q153))
     have q242 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q14 (⟨1, 0, 18⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q237 q240 q241) (Cash.L.packD _ _ q236)
     have q243 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨19, 0, 0⟩) (⟨19, 0, 0⟩) (@Cash.Proof.epsL ℝ q14 Cash.Proof.eps) rfl
     have q244 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 18⟩) (⟨19, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q14 q152) rfl
     have q245 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 18⟩) (⟨19, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q14 q153) rfl
     have q246 := Cash.Proof.mulL _ _ _ _ _ _ q244 q245 (@Cash.Proof.aj ℝ _ _ q154)
     have q247 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q14 (⟨19, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q243 q246 q204) q242
     have q249 := fun (q192 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 19⟩ q152) (Cash.Proof.leaf ⟨1, 0, 19⟩ q153))) 6) => have q199 := (Cash.L.posScaleD _ _ _ _
       (@Cash.Proof.hpos ℝ q14 (⟨20, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q195 q198 q194) q192 :);
       (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q14 Cash.L.Rules.realLaw q156) (@Cash.L.linkOne ℝ q14 Cash.L.Rules.realLaw) (Cash.Proof.left0 _ _ _ _ _ q193 q194) (@Cash.Proof.azr ℝ q14 q158) _ 1 _ _ q199 q59 q247
          (@Cash.L.topD ℝ q14 q158) (@Eq.refl Bool true) :)
     have q250 := Cash.Proof.mLeaf _ _ _ (⟨20, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q14 q160) rfl
     have q251 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 19⟩) (@Cash.Proof.epsR ℝ q14 q164) (@Eq.refl Bool true)
     have q252 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 19⟩) (@Cash.Proof.epsR ℝ q14 q165) (@Eq.refl Bool true)
     let q253 := Cash.Proof.leaf ⟨1, 0, 19⟩ q164
     let q254 := Cash.Proof.leaf ⟨1, 0, 19⟩ q165
     have q255 := Cash.Proof.mulL _ _ _ _ _ _ q251 q252 (@Cash.Proof.aj ℝ q14 q253 q254)
     have q256 := @Cash.Proof.aj ℝ q14 (Cash.Proof.node q253 q254) q161
     have q259 := fun (q181 : Cash.L.D q166 6) => have q257 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q14 (⟨1, 0, 19⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q255 q250 q256) q181 :);
       (Cash.L.Product.conflict _ _ _ q186 _ _ _ (Cash.L.refute _ _ q191) (Cash.L.refute _ _ q249) q257 rfl :)
     have q260 := @Cash.L.weaken ℝ _ q166 1 3 rfl (Cash.L.refute _ _ q259)
     have q261 := @Cash.Proof.cLeaf ℝ q14 q157 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q262 := @Cash.Proof.cLeaf ℝ q14 q162 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q263 := @Cash.Proof.cLeaf ℝ q14 q167 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q264 := Cash.Proof.leaf ⟨0, 1, 0⟩ q162
     have q265 := @Cash.Proof.both ℝ _ q163 q168 q264 q177 Cash.Proof.z Cash.Proof.z Cash.Proof.z q262 q263 (@Cash.Proof.azl ℝ q14 Cash.Proof.z)
     have q266 := Cash.Proof.both _ _ _ _ _ _ _ q261 q265 (@Cash.Proof.azl ℝ q14 Cash.Proof.z)
     have q268 := fun (q151 : Cash.L.D q169 3) => Cash.L.orClash _ _ _ _ q180 q260 (Cash.L.negD _ _ _ q266 q151)
     have q269 := @Cash.L.unpackD ℝ q14 q169 Cash.Proof.Kind.eq (Cash.L.refute _ _ q268)
     have q270 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q14 q157) (@Eq.refl Bool true)
     have q271 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q14 q162) (@Eq.refl Bool true)
     have q272 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q14 q167) rfl
     have q273 := @Cash.Proof.mulL ℝ _ q163 q168 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q264 q177 (Cash.Proof.node q264 q177) q271 q272 (@Cash.Proof.aj ℝ q14 q264 q177)
     have q274 := @Cash.Proof.aj ℝ q14 (Cash.Proof.leaf ⟨0, 1, 0⟩ q157) (Cash.Proof.node q264 q177)
     have q275 := Cash.Proof.heqMul _ _ _ q269 (Cash.Proof.mulL _ _ _ _ _ _ q270 q273 q274)
     let q277 := Cash.Proof.pre (Cash.L.Lg q84) 1 Cash.Proof.eps
     let q278 := Cash.Proof.leaf ⟨1, 0, 0⟩ q277
     let q279 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ q159)) 1 Cash.Proof.eps
     let q280 := Cash.Proof.leaf ⟨0, 1, 0⟩ q279
     let q281 := Cash.Proof.pre (log q8⁻¹) 1 Cash.Proof.eps
     let q282 := Cash.Proof.leaf ⟨0, 1, 0⟩ q281
     let q283 := Cash.Proof.node q280 q282
     let q284 := Cash.Proof.node q278 q283
     have q285 := @Cash.L.linkAtom ℝ q14 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ q159)
     have q286 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ q8 q8 _ _ (@Cash.Proof.normAtom ℝ q14 q8) (@Cash.Proof.normAtom ℝ q14 q8) (@Cash.Proof.normAtom ℝ q14 q21)) (@Cash.Proof.normAtom ℝ q14 (log q8⁻¹))
     let q287 := Cash.Proof.leaf ⟨1, 0, 0⟩ q279
     let q288 := Cash.Proof.leaf ⟨1, 0, 0⟩ q281
     have q289 := @Cash.Proof.cLeaf ℝ q14 q279 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q290 := @Cash.Proof.cLeaf ℝ q14 q281 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q291 := @Cash.Proof.both ℝ _ q280 q282 q287 q288 Cash.Proof.z Cash.Proof.z Cash.Proof.z q289 q290 (@Cash.Proof.azl ℝ q14 Cash.Proof.z)
     let q292 := Cash.Proof.node q287 q288
     have q293 := @Cash.Proof.left1 ℝ _ q278 q283 q292 Cash.Proof.z q278 q291 (@Cash.Proof.azr ℝ q14 q278)
     have q294 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q285 q286 (@Cash.L.linkAtom ℝ q14 Cash.L.Rules.realLaw q84) q112 (@Cash.Proof.aj ℝ q14 q287 q288) q293
     have q298 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q14 q277) (@Eq.refl Bool true)
     have q299 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q14 q279) (@Eq.refl Bool true)
     have q300 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q14 q281) (@Eq.refl Bool true)
     have q301 := @Cash.Proof.mulL ℝ _ q280 q282 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q287 q288 q292 q299 q300 (@Cash.Proof.aj ℝ q14 q287 q288)
     have q302 := @Cash.Proof.aj ℝ q14 (Cash.Proof.leaf ⟨0, 1, 0⟩ q277) q292
     let q306 := Cash.Proof.pre (log q12⁻¹) 1 Cash.Proof.eps
     let q307 := Cash.Proof.leaf ⟨0, 1, 0⟩ q306
     let q308 := Cash.Proof.pre (Cash.L.Lg q31) 1 Cash.Proof.eps
     let q309 := Cash.Proof.leaf ⟨0, 1, 0⟩ q308
     let q310 := Cash.Proof.node (Cash.Proof.node q20 q307) q309
     have q311 := Cash.Proof.invOther _ _ _ _ q47 q47 (@Cash.Proof.normAtom ℝ q14 q15)
     have q312 := Cash.L.linkGiven _ _ _ q311 (@Cash.Proof.normAtom ℝ _ _)
     let q313 := Cash.Proof.leaf ⟨1, 0, 0⟩ q308
     let q314 := Cash.Proof.leaf ⟨1, 0, 0⟩ q306
     have q315 := @Cash.Proof.cLeaf ℝ q14 q306 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q316 := Cash.Proof.left1 _ _ _ _ _ q315 (@Cash.Proof.azr ℝ q14 q20)
     have q317 := @Cash.Proof.cLeaf ℝ q14 q308 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q318 := @Cash.Proof.both ℝ _ (Cash.Proof.node q20 q307) q309 q314 q313 q20 Cash.Proof.z q20 q316 q317 (@Cash.Proof.azr ℝ q14 q20)
     have q319 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q14 Cash.L.Rules.realLaw q31) q312 (@Cash.L.linkAtom ℝ q14 Cash.L.Rules.realLaw q18) q29 (@Cash.Proof.ajs ℝ q14 q313 q314) q318
     let q324 := Cash.Proof.pre (log p.B) 1 Cash.Proof.eps
     let q325 := Cash.Proof.leaf ⟨1, 0, 0⟩ q324
     have q326 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q14 p.B) (@Cash.Proof.normAtom ℝ q14 (log p.B))
     have q327 := Cash.Proof.left0 _ _ _ _ _ q57 (@Cash.Proof.azl ℝ q14 q154)
     have q329 := fun (q323 : Cash.L.D q325 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q326 (@Cash.L.linkOne ℝ q14 Cash.L.Rules.realLaw) q327 (@Cash.Proof.azr ℝ q14 q325) _ 1 5 _ (@Cash.L.topD ℝ q14 q154) q59 (@Cash.L.negD ℝ _ _ _ 6 q230
       (@Cash.L.negD ℝ _ _ _ 5 (@Cash.Proof.both ℝ _ _ q154 _ q216 _ _ _ q57 q211 (@Cash.Proof.azl ℝ q14 Cash.Proof.z)) (@Cash.L.packD ℝ _ _ _ q228))) q323 rfl
     have q330 := @Cash.L.unpackD ℝ q14 q325 Cash.Proof.Kind.ge (Cash.L.refute _ _ q329)
     have q334 := fun (q332 : Cash.L.D q158 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q14 Cash.L.Rules.realLaw q156) (@Cash.L.linkOne ℝ q14 Cash.L.Rules.realLaw) (Cash.Proof.left0 _ _ _ _ _ q193 q194)
       (@Cash.Proof.azr ℝ q14 q158) _ 1 _ _ (@Cash.L.posScaleD ℝ _ _ q156 _ 7 (@Cash.Proof.hpos ℝ q14 (⟨20, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q195 q198 q194) (@Cash.L.topD ℝ _ _)) q59 q247 q332 rfl
     have q335 := @Cash.L.unpackD ℝ q14 q158 Cash.Proof.Kind.ge (Cash.L.refute _ _ q334)
     let q337 := Cash.Proof.pre (Cash.L.Lg q87) 1 Cash.Proof.eps
     let q338 := Cash.Proof.leaf ⟨1, 0, 0⟩ q337
     let q339 := Cash.Proof.node (Cash.Proof.node q278 q338) q25
     have q340 := @Cash.Proof.cLeaf ℝ q14 q277 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q341 := @Cash.Proof.cLeaf ℝ q14 q337 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q342 := Cash.Proof.leaf ⟨0, 1, 0⟩ q337
     have q343 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q277) q342 q278 q338 Cash.Proof.z Cash.Proof.z Cash.Proof.z q340 q341 (@Cash.Proof.azl ℝ q14 Cash.Proof.z)
     have q344 := Cash.Proof.left0 _ _ _ _ _ q343 (@Cash.Proof.azl ℝ q14 q123)
     have q345 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q14 Cash.L.Rules.realLaw q84) (@Cash.L.linkAtom ℝ q14 Cash.L.Rules.realLaw q87) (@Cash.L.linkAtom ℝ q14 Cash.L.Rules.realLaw q23) q86
       (@Cash.Proof.aj ℝ q14 q278 q338) q344
     have q347 := @Cash.Proof.cLeaf ℝ q14 q277 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q348 := @Cash.Proof.cLeaf ℝ q14 q337 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q349 := @Cash.Proof.both ℝ _ q278 q338 (Cash.Proof.leaf ⟨0, 1, 0⟩ q277) q342 Cash.Proof.z Cash.Proof.z Cash.Proof.z q347 q348 (@Cash.Proof.azl ℝ q14 Cash.Proof.z)
     have q350 := Cash.Proof.both _ _ _ _ _ _ _ q349 q126 (@Cash.Proof.azl ℝ q14 Cash.Proof.z)
     have q355 := @Cash.Proof.cLeaf ℝ q14 q324 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q356 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q14 (log p.B)) q355
     let q357 := Cash.Proof.pre (log p.B⁻¹) 1 Cash.Proof.eps
     have q358 := @Cash.Proof.cLeaf ℝ q14 q357 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q359 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q14 (log p.B⁻¹)) q358
     let q360 := Cash.Proof.leaf ⟨0, 1, 0⟩ q357
     have q361 := @Cash.Proof.aj ℝ q14 (Cash.Proof.leaf ⟨0, 1, 0⟩ q324) q360
     have q362 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q356 q359 q361) (And.right (And.right (Cash.L.Rules.inv p.B)))
     have q363 := @Cash.Proof.cLeaf ℝ q14 q324 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q364 := @Cash.Proof.cLeaf ℝ q14 q357 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q365 := Cash.Proof.both _ _ _ _ _ _ _ q363 q364 (@Cash.Proof.azl ℝ q14 Cash.Proof.z)
     let q366 := Cash.Proof.leaf ⟨1, 0, 0⟩ q357
     have q367 := @Cash.L.unpackD ℝ q14 (Cash.Proof.node q325 q366) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q365 (Cash.L.packD _ _ q362))
     have q368 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q14 q324) rfl
     have q369 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q14 q357) rfl
     have q370 := Cash.Proof.heqMul _ _ _ q367 (Cash.Proof.mulL _ _ _ _ _ _ q368 q369 q361)
     let q371 := log q12
     let q372 := Cash.Proof.pre q371 1 Cash.Proof.eps
     have q373 := @Cash.Proof.cLeaf ℝ q14 q372 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q374 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q14 q371) q373
     have q375 := @Cash.Proof.cLeaf ℝ q14 q306 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q376 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ _ _) q375
     let q377 := Cash.Proof.leaf ⟨0, 1, 0⟩ q372
     have q378 := Cash.Proof.normSub _ _ _ _ _ q374 q376 (@Cash.Proof.ajs ℝ q14 q377 q307)
     have q379 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q378 (And.right (And.right (Cash.L.Rules.inv q12)))
     have q380 := @Cash.Proof.cLeaf ℝ q14 q372 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q381 := Cash.Proof.both _ _ _ _ _ _ _ q315 q380 (@Cash.Proof.azl ℝ q14 Cash.Proof.z)
     let q382 := Cash.Proof.leaf ⟨1, 0, 0⟩ q372
     have q383 := @Cash.L.unpackD ℝ q14 (Cash.Proof.node q314 q382) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q381 (Cash.L.packD _ _ q379))
     have q384 := Cash.Proof.hadd _ _ _ _ _ q370 q383 (@Cash.Proof.both ℝ _ _ q360 q314 q382 _ _ _ (@Cash.Proof.aj ℝ _ _ q314) (@Cash.Proof.aj ℝ _ q360 q382) (@Cash.Proof.aj ℝ _ _ _))
     have q386 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q14 q20 q338) (@Cash.Proof.both ℝ _ q325 q307 _ q314 _ _ _ q355 q315 (@Cash.Proof.azl ℝ q14 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)
     let q387 := Cash.Proof.node q158 q278
     let q388 := Cash.Proof.node q338 q20
     have q389 := Cash.Proof.right1 _ _ _ _ _ q386 (@Cash.Proof.aj ℝ q14 q387 q388)
     let q390 := Cash.Proof.node q360 (Cash.Proof.node q25 q382)
     let q391 := Cash.Proof.node q309 q390
     have q392 := @Cash.Proof.aj ℝ q14 (Cash.Proof.node q387 q388) q391
     have q393 := Cash.Proof.both _ _ _ _ _ _ _ q389 (@Cash.Proof.aj ℝ q14 q309 q390) q392
     have q395 := Cash.Proof.both _ _ _ _ _ _ _ q175 q340 (@Cash.Proof.azl ℝ q14 Cash.Proof.z)
     let q396 := Cash.Proof.node q264 q388
     let q397 := Cash.Proof.node q177 q292
     have q398 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q14 q264 q388) (@Cash.Proof.aj ℝ q14 q396 q397)
     let q399 := Cash.Proof.node q396 q397
     have q400 := Cash.Proof.both _ _ _ _ _ _ _ q395 q398 (@Cash.Proof.azl ℝ q14 q399)
     have q401 := Cash.Proof.right0 _ _ _ _ _ q400 (@Cash.Proof.aj ℝ q14 q399 q391)
     let q404 := Cash.Proof.pre p.B⁻¹ 1 Cash.Proof.eps
     let q405 := Cash.Proof.pre (eps p) 1 q404
     let q406 := Cash.Proof.leaf ⟨1, 0, 0⟩ q405
     let q407 := Cash.Proof.pre (Cash.L.Lg q406) 1 Cash.Proof.eps
     let q408 := Cash.Proof.node (Cash.Proof.node q313 (Cash.Proof.leaf ⟨0, 1, 0⟩ q407)) q366
     have q409 := Cash.Proof.preL (eps p) _ _ _ 1 (@Cash.Proof.epsL ℝ q14 q404)
     have q410 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q409 rfl
     have q411 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q14 Cash.L.Rules.realLaw q31) (@Cash.L.linkGiven ℝ _ _ _ _ q366 (@Cash.Proof.invOther ℝ _ _ _ q154 _ (@Cash.Proof.normAtom ℝ q14 p.B) (@Cash.Proof.normAtom ℝ q14 p.B)
       (@Cash.Proof.normAtom ℝ _ _)) (@Cash.Proof.normAtom ℝ q14 (log p.B⁻¹))) (@Cash.L.linkAtom ℝ q14 Cash.L.Rules.realLaw q406) q410 (@Cash.Proof.aj ℝ q14 q313 q366) (@Cash.Proof.both ℝ _ _ q360 q313 q366 _ _ _
       (@Cash.Proof.left0 ℝ _ q309 _ q313 _ _ q317 (@Cash.Proof.azl ℝ _ _)) q364 (@Cash.Proof.azr ℝ _ _))
     have q414 := And.right (And.right (@Cash.Rules.inv_rule ℝ q14 p.B))
     have q420 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q14 p.B) q211
     have q421 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q14) q420 (@Cash.Proof.azl ℝ q14 q216)
     have q425 := fun (q423 : Cash.L.D q154 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q326 (@Cash.L.linkOne ℝ q14 Cash.L.Rules.realLaw) q327 (@Cash.Proof.azr ℝ q14 q325) _ 1 5 _ q423 q59 (@Cash.L.negD ℝ _ _ _ 6 q230 (@Cash.L.negD ℝ _ _ _ 5
       (@Cash.Proof.both ℝ _ _ q154 _ q216 _ _ _ q57 q211 (@Cash.Proof.azl ℝ q14 Cash.Proof.z)) (@Cash.L.packD ℝ _ _ _ q228))) (@Cash.L.topD ℝ q14 q325) rfl
     have q427 := fun (q419 : p.B ≤ 0) => have q422 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q421 q419 :); have q426 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q422) (Cash.L.negD _ _ _ q211 (Cash.L.refute _ _ q425)) :);
       (Cash.L.botD _ q426 :)
     have q428 := fun (q413 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q404) 6) => have q418 := (fun (q415 : 0 < p.B⁻¹) => have q416 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _
       (@Cash.Proof.normAtom ℝ _ _) q38 (@Cash.Proof.azr ℝ _ _)) q415 :); have q417 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q416) q413 :); (Cash.L.botD _ q417 :) :); (Or.elim (And.left q414) q418 q427 :)
     have q430 := fun (q412 : Cash.L.D q406 6) => Cash.L.Product.conflict _ _ _ q410 1 _ _ (Cash.L.packD _ _ q33) (Cash.L.refute _ _ q428) q412 (@Eq.refl Bool true)
     have q431 := @Cash.L.weaken ℝ _ q406 1 3 rfl (Cash.L.refute _ _ q430)
     have q432 := @Cash.Proof.cLeaf ℝ q14 q308 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q433 := @Cash.Proof.cLeaf ℝ q14 q407 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q434 := Cash.Proof.both _ _ _ _ _ _ _ q432 q433 (@Cash.Proof.azl ℝ q14 Cash.Proof.z)
     have q435 := Cash.Proof.both _ _ _ _ _ _ _ q434 q358 (@Cash.Proof.azl ℝ q14 Cash.Proof.z)
     have q437 := fun (q403 : Cash.L.D q408 3) => Cash.L.orClash _ _ _ _ q411 q431 (Cash.L.negD _ _ _ q435 q403)
     have q438 := @Cash.L.unpackD ℝ q14 q408 Cash.Proof.Kind.eq (Cash.L.refute _ _ q437)
     let q440 := Cash.Proof.node q163 q280
     let q441 := Cash.Proof.pre (Cash.L.Lg q56) 1 Cash.Proof.eps
     let q442 := Cash.Proof.leaf ⟨0, 1, 0⟩ q441
     let q443 := Cash.Proof.node q440 q442
     let q444 := Cash.Proof.leaf ⟨1, 0, 0⟩ q441
     have q445 := Cash.Proof.left1 _ _ _ _ _ q289 (@Cash.Proof.azr ℝ q14 q163)
     have q446 := @Cash.Proof.cLeaf ℝ q14 q441 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q447 := Cash.Proof.both _ _ _ _ _ _ _ q445 q446 (@Cash.Proof.azr ℝ q14 q163)
     have q448 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q285 (@Cash.L.linkAtom ℝ q14 Cash.L.Rules.realLaw q56) (@Cash.L.linkAtom ℝ q14 Cash.L.Rules.realLaw q161) q189 (@Cash.Proof.aj ℝ q14 q287 q444) q447
     have q449 := @Cash.L.weaken ℝ _ q161 1 3 rfl (Cash.L.refute _ _ q191)
     have q450 := fun (q439 : Cash.L.D q443 3) => Cash.L.orClash _ _ _ _ q448 q449 q439
     have q451 := @Cash.L.unpackD ℝ q14 q443 Cash.Proof.Kind.eq (Cash.L.refute _ _ q450)
     let q453 := Cash.Proof.pre q11 1 (Cash.Proof.pre q7 1 q22)
     let q454 := Cash.Proof.leaf ⟨20, 0, 0⟩ q453
     let q455 := Cash.Proof.pre q11 1 (Cash.Proof.pre q7 1 (Cash.Proof.pre δ 1 q152))
     let q456 := Cash.Proof.pre q11 1 (Cash.Proof.pre q7 1 (Cash.Proof.pre δ 1 q153))
     let q457 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q455) (Cash.Proof.leaf ⟨1, 0, 0⟩ q456)
     let q458 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.node q454 q457)) 1 Cash.Proof.eps
     let q459 := Cash.Proof.leaf ⟨0, 1, 0⟩ q458
     let q460 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q407) q459
     have q461 := @Cash.Proof.cLeaf ℝ q14 q453 (⟨0, 20, 0⟩) (⟨20, 0, 0⟩) rfl
     have q462 := @Cash.Proof.cLeaf ℝ q14 q455 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q463 := @Cash.Proof.cLeaf ℝ q14 q456 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q464 := Cash.Proof.both _ _ _ _ _ _ _ q462 q463 (@Cash.Proof.azl ℝ q14 Cash.Proof.z)
     have q465 := Cash.Proof.left1 _ _ _ _ _ q464 (@Cash.Proof.azr ℝ q14 q406)
     have q466 := Cash.Proof.both _ _ _ _ _ _ _ q461 q465 (@Cash.Proof.azl ℝ q14 q406)
     have q467 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) (@Cash.Proof.epsR ℝ q14 q453) rfl
     have q468 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 19⟩) (⟨20, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q14 q455) rfl
     have q469 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 19⟩) (⟨20, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q14 q456) rfl
     have q470 := Cash.Proof.mulL _ _ _ _ _ _ q468 q469 (@Cash.Proof.aj ℝ _ _ _)
     have q471 := Cash.Proof.mulL _ _ _ _ _ _ q467 q470 (@Cash.Proof.aj ℝ q14 q454 q457)
     let q473 := Cash.Proof.leaf ⟨1, 0, 0⟩ q453
     let q474 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 19⟩ q455) (Cash.Proof.leaf ⟨1, 0, 19⟩ q456)
     have q475 := Cash.Proof.preL δ _ _ _ 1 (@Cash.Proof.epsL ℝ q14 q152)
     have q476 := Cash.Proof.preR q11 _ _ _ 1 (Cash.Proof.preR q7 _ _ _ 1 q475)
     have q477 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q476 rfl
     have q478 := Cash.Proof.preL δ _ _ _ 1 (@Cash.Proof.epsL ℝ q14 q153)
     have q479 := Cash.Proof.preR q11 _ _ _ 1 (Cash.Proof.preR q7 _ _ _ 1 q478)
     have q480 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q479 rfl
     have q481 := Cash.Proof.mulR _ _ _ _ _ _ q477 q480 (@Cash.Proof.aj ℝ _ _ _)
     have q482 := Cash.Proof.preR q7 _ _ _ 1 (@Cash.Proof.epsR ℝ q14 q22)
     have q483 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) (Cash.Proof.preR q11 _ _ _ 1 q482) rfl
     have q484 := Cash.Proof.mulR _ _ _ _ _ _ q481 q483 (@Cash.Proof.ajs ℝ q14 q457 q454)
     have q486 := fun (q472 : Cash.L.D (Cash.Proof.node q473 q474) 6) => Cash.L.Product.conflict _ _ _ q484 1 _ _ (Cash.L.packD _ _ q89) (Cash.L.refute _ _ q259) (@Cash.L.posScaleD ℝ _ _ _ _ 6 (@Cash.Proof.hpos ℝ q14
       (⟨20, 0, 0⟩) rfl) q471 q472) rfl
     have q487 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q14 (⟨20, 0, 0⟩) rfl) q471 (Cash.L.refute _ _ q486)
     have q488 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨20, 0, 0⟩) (⟨0, 20, 0⟩) (@Cash.Proof.epsR ℝ q14 q453) rfl
     have q489 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 19⟩) (⟨20, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q14 q405) (@Eq.refl Bool true)
     have q490 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 19⟩) (⟨20, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q14 q455) rfl
     have q491 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 19⟩) (⟨20, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q14 q456) rfl
     have q492 := Cash.Proof.mulL _ _ _ _ _ _ q490 q491 (@Cash.Proof.aj ℝ _ _ _)
     let q493 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q455) (Cash.Proof.leaf ⟨0, 1, 0⟩ q456)
     have q494 := Cash.Proof.mulL _ _ _ _ _ _ q489 q492 (@Cash.Proof.aj ℝ q14 q406 q493)
     have q495 := @Cash.Proof.aj ℝ q14 (Cash.Proof.leaf ⟨0, 20, 0⟩ q453) (Cash.Proof.node q406 q493)
     have q496 := @Cash.Proof.cLeaf ℝ q14 q453 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q497 := @Cash.Proof.cLeaf ℝ q14 q405 (⟨0, 1, 19⟩) (⟨1, 0, 19⟩) rfl
     have q498 := @Cash.Proof.cLeaf ℝ q14 q455 (⟨1, 0, 19⟩) (⟨0, 1, 19⟩) rfl
     have q499 := @Cash.Proof.cLeaf ℝ q14 q456 (⟨1, 0, 19⟩) (⟨0, 1, 19⟩) rfl
     have q500 := Cash.Proof.both _ _ _ _ _ _ _ q498 q499 (@Cash.Proof.azl ℝ q14 Cash.Proof.z)
     have q501 := Cash.Proof.both _ _ _ _ _ _ _ q497 q500 (@Cash.Proof.azl ℝ q14 Cash.Proof.z)
     have q502 := Cash.Proof.both _ _ _ _ _ _ _ q496 q501 (@Cash.Proof.azl ℝ q14 Cash.Proof.z)
     have q503 := Cash.Proof.mLeaf _ _ _ (⟨20, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q14 q453) rfl
     have q504 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 19⟩) (⟨0, 1, 19⟩) (@Cash.Proof.epsR ℝ q14 q405) rfl
     have q505 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 19⟩) (@Cash.Proof.epsR ℝ q14 q455) rfl
     have q506 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 19⟩) (@Cash.Proof.epsR ℝ q14 q456) rfl
     have q507 := Cash.Proof.mulL _ _ _ _ _ _ q505 q506 (@Cash.Proof.aj ℝ _ _ _)
     let q508 := Cash.Proof.leaf ⟨0, 1, 19⟩ q405
     have q509 := Cash.Proof.mulL _ _ _ _ _ _ q504 q507 (@Cash.Proof.aj ℝ q14 q508 q474)
     have q510 := @Cash.Proof.aj ℝ q14 q473 (Cash.Proof.node q508 q474)
     have q511 := Eq.trans (@Cash.Rules.div_rule ℝ q14 (eps p) p.B) (@Cash.Proof.normMul ℝ _ _ _ q31 _ q406 (@Cash.Proof.normAtom ℝ q14 (eps p)) (@Cash.Proof.normAtom ℝ _ _) q410)
     have q512 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q14 δ) (@Cash.Proof.normMul ℝ _ _ _ q161 q156 q166 (@Cash.Proof.normMul ℝ _ q7 q11 _ q56 q161 (@Cash.Proof.normAtom ℝ q14 q7)
       (@Cash.Proof.normAtom ℝ q14 q11) q189) q202 q174) q484
     have q513 := @Cash.Proof.cLeaf ℝ q14 q453 (⟨20, 0, 0⟩) (⟨0, 20, 0⟩) rfl
     have q514 := @Cash.Proof.cLeaf ℝ q14 q455 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q515 := @Cash.Proof.cLeaf ℝ q14 q456 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q516 := Cash.Proof.both _ _ _ _ _ _ _ q514 q515 (@Cash.Proof.azl ℝ q14 Cash.Proof.z)
     have q517 := Cash.Proof.both _ _ _ _ _ _ _ q513 q516 (@Cash.Proof.azl ℝ q14 Cash.Proof.z)
     have q518 := Cash.Proof.normSub _ _ _ _ _ q511 (Cash.Proof.normNeg _ _ _ q512 q517) (@Cash.Proof.right1 ℝ _ _ q493 q406 _ _ (@Cash.Proof.aj ℝ q14 q406 q493) q495)
     have q519 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q518 small
     have q520 := @Cash.Proof.cLeaf ℝ q14 q405 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q521 := @Cash.Proof.both ℝ _ q406 q493 (Cash.Proof.leaf ⟨0, 1, 0⟩ q405) q457 Cash.Proof.z Cash.Proof.z Cash.Proof.z q520 q464 (@Cash.Proof.azl ℝ q14 Cash.Proof.z)
     have q522 := Cash.Proof.both _ _ _ _ _ _ _ q461 q521 (@Cash.Proof.azl ℝ q14 Cash.Proof.z)
     have q523 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q14 (⟨1, 0, 19⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q503 q509 q510) (Cash.L.negD _ _ 5 q522 (Cash.L.packD _ _ q519))
     have q524 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q14 (⟨20, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q488 q494 q495) (Cash.L.negD _ _ _ q502 q523)
     have q526 := fun (q452 : Cash.L.D q460 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q14 Cash.L.Rules.realLaw q406) (@Cash.L.linkAtom ℝ _ _ _) q466 (@Cash.Proof.left1 ℝ _ _ q459 _ _ _ (@Cash.Proof.cLeaf ℝ _ q458 _ _
       (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) _ _ _ _ (@Cash.L.topD ℝ q14 q406) q487 q524 q452 rfl
     have q527 := @Cash.L.unpackD ℝ q14 q460 Cash.Proof.Kind.ge (Cash.L.refute _ _ q526)
     have q528 := Cash.Proof.hadd _ _ _ _ _ q451 q527 (@Cash.Proof.left1 ℝ _ q440 q442 q460 _ _ (@Cash.Proof.right0 ℝ _ _ q459 q442 _ _ (@Cash.Proof.aj ℝ _ q442 _) (@Cash.Proof.aj ℝ _ _ q459)) (@Cash.Proof.aj ℝ _ q440 _))
     have q529 := @Cash.Proof.right1 ℝ _ q442 (Cash.Proof.leaf ⟨1, 0, 0⟩ q407) (Cash.Proof.leaf ⟨0, 1, 0⟩ q407) Cash.Proof.z q442 q433 (@Cash.Proof.azr ℝ q14 q442)
     have q530 := Cash.Proof.left1 _ _ _ _ _ q529 (@Cash.Proof.aj ℝ q14 q313 q442)
     let q531 := Cash.Proof.node q313 q442
     let q532 := Cash.Proof.node q459 q366
     have q533 := Cash.Proof.both _ _ _ _ _ _ _ q530 (@Cash.Proof.ajs ℝ q14 q366 q459) (@Cash.Proof.aj ℝ q14 q531 q532)
     have q534 := @Cash.Proof.aj ℝ q14 q440 (Cash.Proof.node q531 q532)
     have q535 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q438 q528 (Cash.Proof.right1 _ _ _ _ _ q533 q534)
     have q536 := @Cash.Proof.cLeaf ℝ q14 q281 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q537 := @Cash.Proof.normNeg ℝ _ (log q8⁻¹) q288 q282 (@Cash.Proof.normAtom ℝ q14 (log q8⁻¹)) q536
     let q538 := Cash.Proof.pre (log q8) 1 Cash.Proof.eps
     have q539 := @Cash.Proof.cLeaf ℝ q14 q538 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q540 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q14 (log q8)) q539
     let q541 := Cash.Proof.leaf ⟨0, 1, 0⟩ q538
     have q542 := Cash.Proof.normSub _ _ _ _ _ q540 q537 (@Cash.Proof.ajs ℝ q14 q541 q282)
     have q543 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q542 (And.right (And.right (Cash.L.Rules.inv q8)))
     have q544 := @Cash.Proof.cLeaf ℝ q14 q538 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q545 := Cash.Proof.both _ _ _ _ _ _ _ q290 q544 (@Cash.Proof.azl ℝ q14 Cash.Proof.z)
     let q546 := Cash.Proof.leaf ⟨1, 0, 0⟩ q538
     have q547 := @Cash.L.unpackD ℝ q14 (Cash.Proof.node q288 q546) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q545 (Cash.L.packD _ _ q543))
     have q548 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q14 q281) rfl
     have q549 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q14 q538) rfl
     have q550 := @Cash.Proof.mulL ℝ _ q288 q546 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q282 q541 (Cash.Proof.node q282 q541) q548 q549 (@Cash.Proof.aj ℝ q14 q282 q541)
     let q552 := Cash.Proof.node (Cash.Proof.node q338 q177) q459
     have q553 := @Cash.Proof.cLeaf ℝ q14 q167 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q554 := Cash.Proof.both _ _ _ _ _ _ _ q348 q553 (@Cash.Proof.azl ℝ q14 Cash.Proof.z)
     have q555 := @Cash.Proof.cLeaf ℝ q14 q458 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q556 := Cash.Proof.leaf ⟨1, 0, 0⟩ q458
     have q557 := @Cash.Proof.both ℝ _ (Cash.Proof.node q338 q177) q459 (Cash.Proof.node q342 q168) q556 Cash.Proof.z Cash.Proof.z Cash.Proof.z q554 q555 (@Cash.Proof.azl ℝ q14 Cash.Proof.z)
     have q559 := fun (q551 : Cash.L.D q552 3) => Cash.L.orClash _ _ _ _ (@Cash.L.prodLinked ℝ _ _ q87 q166 _ q338 q177 _ _ _ (@Cash.L.linkAtom ℝ q14 Cash.L.Rules.realLaw q87) (@Cash.L.linkAtom ℝ q14 Cash.L.Rules.realLaw q166)
       (@Cash.L.linkAtom ℝ _ _ _) q484 (@Cash.Proof.aj ℝ _ q338 q177) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ q342 q168 q338 q177 _ _ _ q341 q263 (@Cash.Proof.azl ℝ q14 Cash.Proof.z)) (@Cash.Proof.azl ℝ _ _)))
       (@Cash.L.posScaleD ℝ _ _ _ _ 3 (@Cash.Proof.hpos ℝ q14 (⟨20, 0, 0⟩) rfl) q471 (@Cash.L.weaken ℝ _ _ 1 3 (@Eq.refl Bool true) (Cash.L.refute _ _ q486))) (Cash.L.negD _ _ _ q557 q551)
     have q560 := @Cash.L.unpackD ℝ q14 q552 Cash.Proof.Kind.eq (Cash.L.refute _ _ q559)
     have q561 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q14 q458) (@Eq.refl Bool true)
     have q562 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q14 q337) (@Eq.refl Bool true)
     have q563 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q14 q167) rfl
     have q564 := @Cash.Proof.mulL ℝ _ q338 q177 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q342 q168 (Cash.Proof.node q342 q168) q562 q563 (@Cash.Proof.aj ℝ q14 q342 q168)
     have q565 := @Cash.Proof.aj ℝ q14 (Cash.Proof.node q342 q168) q556
     have q566 := Cash.Proof.heqMul _ _ _ q560 (Cash.Proof.mulL _ _ _ _ _ _ q564 q561 q565)
     have q567 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q547 q550) q566 (@Cash.Proof.both ℝ _ q282 q541 _ q556 _ _ _ (@Cash.Proof.right1 ℝ _ q342 q168 q282 _ _ (@Cash.Proof.ajs ℝ _ q282 q168) (@Cash.Proof.aj ℝ _ q342 _))
       (@Cash.Proof.aj ℝ _ q541 q556) (@Cash.Proof.aj ℝ _ _ _))
     let q569 := Cash.Proof.node q444 (Cash.Proof.node q546 q377)
     have q570 := Cash.L.linkGiven _ _ _ q47 (@Cash.Proof.normAtom ℝ q14 q371)
     have q571 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q14 Cash.L.Rules.realLaw q56) (@Cash.L.linkGiven ℝ _ _ q8 _ q546 (@Cash.Proof.normAtom ℝ q14 q8) (@Cash.Proof.normAtom ℝ q14 (log q8))) q570 q46
       (@Cash.Proof.aj ℝ q14 q444 q546) (@Cash.Proof.both ℝ _ q442 _ q444 q546 _ q382 q382 q446 (@Cash.Proof.left0 ℝ _ q541 q382 q546 _ q382 q544 (@Cash.Proof.azl ℝ _ q382)) (@Cash.Proof.azl ℝ _ q382))
     have q576 := @Cash.Proof.left0 ℝ _ q541 q556 q546 Cash.Proof.z q556 q544 (@Cash.Proof.azl ℝ q14 q556)
     let q577 := Cash.Proof.node q556 q377
     have q578 := @Cash.Proof.right0 ℝ _ q546 q377 (Cash.Proof.node q541 q556) q556 q577 q576 (@Cash.Proof.aj ℝ q14 q556 q377)
     have q579 := Cash.Proof.right1 _ _ _ _ _ q578 (@Cash.Proof.aj ℝ q14 q444 q577)
     have q580 := @Cash.Proof.aj ℝ q14 (Cash.Proof.node q342 (Cash.Proof.node q168 q282)) (Cash.Proof.node q444 q577)
     have q582 := @Cash.Proof.left1 ℝ _ q313 q442 q444 Cash.Proof.z q313 q446 (@Cash.Proof.azr ℝ q14 q313)
     have q583 := Cash.Proof.left0 _ _ _ _ _ q555 (@Cash.Proof.azl ℝ q14 q366)
     let q584 := Cash.Proof.node q366 q377
     have q585 := @Cash.Proof.right0 ℝ _ q556 q377 q532 q366 q584 q583 (@Cash.Proof.aj ℝ q14 q366 q377)
     have q586 := Cash.Proof.both _ _ _ _ _ _ _ q582 q585 (@Cash.Proof.aj ℝ q14 q313 q584)
     let q587 := Cash.Proof.node q168 q283
     have q588 := @Cash.Proof.right1 ℝ _ q168 q282 q280 q283 q587 (@Cash.Proof.aj ℝ q14 q280 q282) (@Cash.Proof.aj ℝ q14 q168 q283)
     let q589 := Cash.Proof.node q163 q342
     have q590 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q14 q163 q342) q588 (@Cash.Proof.aj ℝ q14 q589 q587)
     have q591 := @Cash.Proof.aj ℝ q14 (Cash.Proof.node q589 q587) (Cash.Proof.node q313 q584)
     have q593 := Cash.Proof.left0 _ _ _ _ _ q348 (@Cash.Proof.azl ℝ q14 q20)
     have q594 := Cash.Proof.both _ _ _ _ _ _ _ q176 q593 (@Cash.Proof.azl ℝ q14 q20)
     have q595 := @Cash.Proof.cLeaf ℝ q14 q279 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q596 := @Cash.Proof.both ℝ _ q287 q288 q280 q282 Cash.Proof.z Cash.Proof.z Cash.Proof.z q595 q536 (@Cash.Proof.azl ℝ q14 Cash.Proof.z)
     have q597 := @Cash.Proof.both ℝ _ q177 q292 q168 q283 Cash.Proof.z Cash.Proof.z Cash.Proof.z q553 q596 (@Cash.Proof.azl ℝ q14 Cash.Proof.z)
     have q598 := @Cash.Proof.both ℝ _ q396 q397 q589 q587 q20 Cash.Proof.z q20 q594 q597 (@Cash.Proof.azr ℝ q14 q20)
     have q599 := Cash.Proof.both _ _ _ _ _ _ _ q317 (@Cash.Proof.both ℝ _ q360 _ q366 q377 _ q25 q25 q364 (@Cash.Proof.left1 ℝ _ q25 q382 q377 _ q25 q373 (@Cash.Proof.azr ℝ _ q25)) (@Cash.Proof.azl ℝ _ q25)) (@Cash.Proof.azl ℝ q14 q25)
     have q600 := Cash.Proof.both _ _ _ _ _ _ _ q598 q599 (@Cash.Proof.aj ℝ q14 q20 q25)
     have q603 := fun (q6 : ¬q9 ≤ eps p * (1 / q12)) => have q119 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q118 (@Cash.Proof.negLE ℝ _ q9 _ q6) :); have q129 := (fun (q90 : Cash.L.D q23 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _
       (@Cash.L.linkAtom ℝ q14 Cash.L.Rules.realLaw q23) (@Cash.L.linkAtom ℝ q14 Cash.L.Rules.realLaw q18) q121 q124 _ _ 1 7 q90 (Cash.L.refute _ _ q110) (Cash.L.packD _ _ q119) (Cash.L.negD _ _ _ q127 (@Cash.L.topD ℝ q14 q26))
       (@Eq.refl Bool true) :); have q131 := (fun (q83 : Cash.L.D q84 6) => Cash.L.Product.conflict _ _ _ q86 _ 1 _ q83 (Cash.L.packD _ _ q89) (Cash.L.refute _ _ q129) rfl :); have q133 := (fun (q81 : Cash.L.D (Cash.Proof.leaf
       ⟨1, 0, 0⟩ q75) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ q75 _ _ _ _ (@Cash.Proof.preL ℝ _ q7 _ q75 q75 1 (@Cash.Proof.epsL ℝ _ q75)) rfl) 1 _ _ (Cash.L.packD _ _ q82) q81 (Cash.L.refute _ _ q131) rfl :);
       have q135 := (fun (q74 : q21 ≤ 0) => have q80 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q79 q74 :); have q134 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q80) (Cash.L.negD _ _ _ q76 (Cash.L.refute _ _ q133)) :);
       (Cash.L.botD _ q134 :) :); have q140 := (fun (q72 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q44) 6) => have q139 := (fun (q136 : 0 < q8) => have q137 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q8 _ _ _ _
       (@Cash.Proof.normAtom ℝ q14 q8) q38 (@Cash.Proof.azr ℝ _ _)) q136 :); have q138 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q137) q72 :); (Cash.L.botD _ q138 :) :); (Or.elim q73 q135 q139 :) :); have q142 := (fun
       (q52 : Cash.L.D q53 6) => Cash.L.Product.conflict _ _ _ q46 _ _ _ (Cash.L.refute _ _ q71) (Cash.L.refute _ _ q140) q52 rfl :); have q144 := (fun (q43 : q12 ≤ 0) => have q51 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q50 q43 :);
       have q143 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q51) (Cash.L.negD _ _ _ q49 (Cash.L.refute _ _ q142)) :); (Cash.L.botD _ q143 :) :); have q145 := (fun (q34 : Cash.L.D q35 6) => have q42 := (fun (q37 : 0 < q15) =>
       have q40 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q39 q37 :); have q41 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q40) q34 :); (Cash.L.botD _ q41 :) :); (Or.elim (And.left q36) q42 q144 :) :); have q147 := (fun
       (q27 : Cash.L.D q18 6) => Cash.L.Product.conflict _ _ _ q29 1 _ _ (Cash.L.packD _ _ q33) (Cash.L.refute _ _ q145) q27 rfl :); have q149 := (fun (q13 : Cash.L.D q26 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _
       (@Cash.L.linkAtom ℝ q14 Cash.L.Rules.realLaw q23) (@Cash.L.linkAtom ℝ q14 Cash.L.Rules.realLaw q18) (@Cash.Proof.left1 ℝ _ q23 _ q18 _ q23 (@Cash.Proof.cLeaf ℝ _ q17 _ _ rfl) (@Cash.Proof.azr ℝ _ q23))
       (@Cash.Proof.left0 ℝ _ _ _ q20 _ _ (@Cash.Proof.cLeaf ℝ _ q19 _ _ rfl) (@Cash.Proof.azl ℝ _ _)) _ _ 1 6 (@Cash.L.topD ℝ q14 q23) (Cash.L.refute _ _ q147) (Cash.L.packD _ _ q119) (@Cash.L.negD ℝ _ q26 _ 5 q127 q13) rfl :);
       have q150 := (@Cash.L.unpackD ℝ q14 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q19) q123) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q127 (Cash.L.refute _ _ q149)) :); have q295 := (@Cash.L.weaken ℝ _ q84 1 3 rfl
       (Cash.L.refute _ _ q131) :); have q296 := (fun (q276 : Cash.L.D q284 3) => Cash.L.orClash _ _ _ _ q294 q295 q276 :); have q297 := (@Cash.L.unpackD ℝ q14 q284 Cash.Proof.Kind.eq (Cash.L.refute _ _ q296) :);
       have q303 := (Cash.Proof.heqMul _ _ _ q297 (Cash.Proof.mulL _ _ _ _ _ _ q298 q301 q302) :); have q304 := (Cash.Proof.hadd _ _ _ _ _ q275 q303 (@Cash.Proof.both ℝ _ _ _ _ q292 _ _ _ (@Cash.Proof.aj ℝ _ _ _)
       (@Cash.Proof.left1 ℝ _ q264 q177 q292 _ _ (@Cash.Proof.aj ℝ _ q177 q292) (@Cash.Proof.aj ℝ _ q264 _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q320 := (@Cash.L.weaken ℝ _ q18 1 3 rfl (Cash.L.refute _ _ q147) :); have q321 := (fun
       (q305 : Cash.L.D q310 3) => Cash.L.orClash _ _ _ _ q319 q320 q305 :); have q322 := (@Cash.L.unpackD ℝ q14 q310 Cash.Proof.Kind.eq (Cash.L.refute _ _ q321) :); have q331 := (Cash.Proof.hadd _ _ _ _ _ q322 q330
       (@Cash.Proof.left0 ℝ _ _ q309 q325 _ _ (@Cash.Proof.left1 ℝ _ q20 q307 q325 _ _ (@Cash.Proof.ajs ℝ _ q307 q325) (@Cash.Proof.aj ℝ _ q20 _)) (@Cash.Proof.aj ℝ _ _ q309)) :); have q346 := (@Cash.L.weaken ℝ _ q23 1 3 rfl
       (Cash.L.refute _ _ q129) :); have q352 := (fun (q336 : Cash.L.D q339 3) => Cash.L.orClash _ _ _ _ q345 q346 (Cash.L.negD _ _ _ q350 q336) :); have q353 := (@Cash.L.unpackD ℝ q14 q339 Cash.Proof.Kind.eq (Cash.L.refute _ _ q352) :);
       have q354 := (Cash.Proof.hadd _ _ _ _ _ q335 q353 (@Cash.Proof.right0 ℝ _ _ q25 q158 _ _ (@Cash.Proof.right0 ℝ _ q278 q338 q158 _ _ (@Cash.Proof.aj ℝ _ q158 q278) (@Cash.Proof.aj ℝ _ _ q338)) (@Cash.Proof.aj ℝ _ _ q25)) :);
       have q385 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q354 q384 (@Cash.Proof.both ℝ _ _ q25 _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ q338 _ _ _ (@Cash.Proof.aj ℝ _ q338 _) (@Cash.Proof.aj ℝ _ _ _))
       (@Cash.Proof.right1 ℝ _ q360 q382 q25 _ _ (@Cash.Proof.aj ℝ _ q25 q382) (@Cash.Proof.aj ℝ _ q360 _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q394 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q331 q385 q393 :);
       have q402 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ q304 q394 q401 :); have q572 := (@Cash.L.weaken ℝ _ q53 1 3 rfl (Cash.L.refute _ _ q142) :); have q574 := (fun (q568 : Cash.L.D q569 3) =>
       Cash.L.orClash _ _ _ _ q571 q572 (@Cash.L.negD ℝ _ q569 _ 3 (@Cash.Proof.both ℝ _ q444 _ q442 _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q441 _ _ (@Eq.refl Bool true)) (@Cash.Proof.both ℝ _ q546 q377 q541 q382 _ _ _ q539 q380
       (@Cash.Proof.azl ℝ q14 Cash.Proof.z)) (@Cash.Proof.azl ℝ q14 Cash.Proof.z)) q568) :); have q575 := (@Cash.L.unpackD ℝ q14 q569 Cash.Proof.Kind.eq (Cash.L.refute _ _ q574) :);
       have q581 := (Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q567 q575 (Cash.Proof.left1 _ _ _ _ _ q579 q580) :); have q592 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q535 q581
       (Cash.Proof.both _ _ _ _ _ _ _ q590 q586 q591) :); have q601 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q402 q592 q600 :); have q602 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q150 q601
       (@Cash.Proof.both ℝ _ _ q123 q20 q25 _ _ _ q122 (@Cash.Proof.cLeaf ℝ _ q24 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q14 Cash.Proof.z)) :); (Cash.Proof.hfalse q602 :)
     have q604 := @id (q9 ≤ eps p * u p) (Classical.byContradiction q603)
     have q605 := @IsOrderedAddMonoid.toAddLeftMono _ _ _ instIsOrderedAddMonoid
     have q606 := @sub_nonneg _ _ _ (@covariant_swap_add_of_covariant_add _ _ _ q605) (shelf p i) y
     have q607 := @mul_le_mul_of_nonneg_right _ _ _ _ _ _ _ q5 (@id (h p * δ ≤ eps p * u p) q604) (Iff.mpr q606 b)
     exact Eq.mpr (id q2) (Eq.mpr (id q4) q607))
  · unfold h
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2
     let q2 := p.t.a
     let q3 : ℝ := Nat.cast p.t.L
     have q4 := @NumberField.to_charZero _ _ qi2
     let q5 : ℝ := Nat.cast (finrank ℚ K)
     have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 18)
     let q8 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     let q9 := Cash.Proof.pre (log q3) 1 Cash.Proof.eps
     let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
     have q11 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 0⟩) rfl)
     let q13 := Cash.Proof.pre q3 1 Cash.Proof.eps
     let q14 := Cash.Proof.leaf ⟨0, 1, 0⟩ q13
     have q16 := @Cash.Proof.cLeaf ℝ q8 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q3) q16
     have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q8) q17 (@Cash.Proof.azl ℝ q8 q14)
     let q21 := Cash.Proof.leaf ⟨1, 0, 0⟩ q13
     have q22 := And.left (And.right (@Cash.Rules.inv_rule ℝ q8 q3))
     let q24 := q3⁻¹
     let q25 := Cash.Proof.pre q24 1 Cash.Proof.eps
     have q26 := @Cash.Proof.cLeaf ℝ q8 q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q27 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q24) q26
     have q28 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q25)
     have q29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q8) q27 q28
     let q32 := Cash.Proof.leaf ⟨1, 0, 0⟩ q25
     have q33 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q8) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
       (And.left (span p.t))
     let q35 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 q25)
     let q36 := Cash.Proof.pre q5 1 Cash.Proof.eps
     let q37 := Cash.Proof.pre δ 1 q36
     have q38 := Cash.Proof.preL q24 _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q37)
     have q39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q38) (@Eq.refl Bool true)
     have q40 := Cash.Proof.preR p.B _ _ _ 1 (Cash.Proof.preL q2 _ _ _ 1 q38)
     have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 19⟩) q40 (@Eq.refl Bool true)
     let q42 := Cash.Proof.pre q2 1 (Cash.Proof.pre q24 1 q37)
     let q43 := Cash.Proof.leaf ⟨1, 0, 0⟩ q42
     let q44 := Cash.Proof.pre p.B 1 q42
     let q45 := Cash.Proof.leaf ⟨1, 0, 19⟩ q44
     have q46 := Cash.Proof.mulR _ _ _ _ _ _ q39 q41 (@Cash.Proof.aj ℝ q8 q43 q45)
     let q47 := Cash.Proof.pre (rdLog K) 1 Cash.Proof.eps
     let q48 := Cash.Proof.pre q5 1 q47
     let q49 := Cash.Proof.pre δ 1 q48
     have q50 := Cash.Proof.preL q24 _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q49)
     have q51 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 19⟩) (Cash.Proof.preL q2 _ _ _ 1 q50) (@Eq.refl Bool true)
     have q52 := Cash.Proof.mulR _ _ _ _ _ _ q46 q51 (@Cash.Proof.ajs ℝ _ _ _)
     let q53 := Cash.Proof.pre q2 1 (Cash.Proof.pre q24 1 q49)
     have q54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 19⟩) (@Cash.Proof.epsR ℝ q8 q53) (@Eq.refl Bool true)
     have q55 := Cash.Proof.mLeaf _ _ _ (⟨20, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q42) rfl
     have q56 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 19⟩) (@Cash.Proof.epsR ℝ q8 q44) (@Eq.refl Bool true)
     let q57 := Cash.Proof.leaf ⟨20, 0, 0⟩ q42
     let q58 := Cash.Proof.leaf ⟨1, 0, 0⟩ q44
     have q59 := @Cash.Proof.mulL ℝ _ q57 q58 (Cash.Proof.leaf ⟨1, 0, 19⟩ Cash.Proof.eps) q43 q45 (Cash.Proof.node q43 q45) q55 q56 (@Cash.Proof.aj ℝ q8 q43 q45)
     have q60 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 19⟩ q53) (Cash.Proof.node q43 q45)
     let q62 := Cash.Proof.leaf ⟨1, 0, 0⟩ q53
     let q63 := Cash.Proof.node q57 q58
     let q64 := Cash.Proof.node q62 q63
     let q65 := Cash.Proof.pre p.B⁻¹ 1 Cash.Proof.eps
     let q66 := Cash.Proof.pre (eps p) 1 q65
     have q67 := @Cash.Proof.cLeaf ℝ q8 q66 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q68 := Cash.Proof.left0 _ _ _ _ _ q67 (@Cash.Proof.azl ℝ q8 q58)
     have q69 := Cash.Proof.left1 _ _ _ _ _ q68 (@Cash.Proof.aj ℝ q8 q57 q58)
     have q70 := Cash.Proof.left1 _ _ _ _ _ q69 (@Cash.Proof.aj ℝ q8 q62 q63)
     let q72 := Cash.Proof.leaf ⟨1, 0, 0⟩ q66
     have q73 := Cash.Proof.preL (eps p) _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q65)
     have q74 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q73 rfl
     have q75 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q8) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q76 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (eps p) 1 Cash.Proof.eps))
     have q77 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (eps p)) q75 q76
     have q78 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q77 (And.left (@eps_pos _ _ qi2 p))
     have q80 := And.right (And.right (@Cash.Rules.inv_rule ℝ q8 p.B))
     let q86 := Cash.Proof.pre p.B 1 Cash.Proof.eps
     have q87 := @Cash.Proof.cLeaf ℝ q8 q86 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q88 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 p.B) q87
     have q89 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q86)
     have q90 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q8) q88 q89
     let q93 := Cash.Proof.leaf ⟨1, 0, 0⟩ q86
     have q94 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q95 := Cash.Proof.left0 _ _ _ _ _ q94 (@Cash.Proof.azl ℝ q8 q93)
     have q96 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q97 := @Cash.Proof.cLeaf ℝ q8 q86 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q98 := Cash.Proof.both _ _ _ _ _ _ _ q96 q97 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q99 := Cash.Proof.both _ _ _ _ _ _ _ q94 q87 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q100 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q93 _ _ (@Cash.Proof.normAtom ℝ q8 p.B) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) q96) (@Cash.Proof.ajs ℝ _ q93 _)) (@bound _ _ qi2 p)
     have q101 := Cash.L.negD _ _ 6 q98 (Cash.L.negD _ _ 5 q99 (Cash.L.packD _ _ q100))
     have q103 := fun (q92 : Cash.L.D q93 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkGiven ℝ _ _ _ q93 _ (@Cash.Proof.normAtom ℝ q8 p.B) (@Cash.Proof.normAtom ℝ _ _)) (@Cash.L.linkOne ℝ q8 Cash.L.Rules.realLaw) q95
       (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q92 q11 q101 (@Cash.L.topD ℝ _ _) rfl
     have q105 := fun (q85 : p.B ≤ 0) => have q91 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q90 q85 :); have q104 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q91) (Cash.L.negD _ _ _ q87 (Cash.L.refute _ _ q103)) :);
       (Cash.L.botD _ q104 :)
     have q106 := fun (q79 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q65) 6) => have q84 := (fun (q81 : 0 < p.B⁻¹) => have q82 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _)
       (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q8) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q81 :); have q83 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q82) q79 :); (Cash.L.botD _ q83 :) :);
       (Or.elim (And.left q80) q84 q105 :)
     have q108 := fun (q71 : Cash.L.D q72 6) => Cash.L.Product.conflict _ _ _ q74 1 _ _ (Cash.L.packD _ _ q78) (Cash.L.refute _ _ q106) q71 (@Eq.refl Bool true)
     have q109 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q25)
     have q110 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q109 rfl
     have q111 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q2) (@Cash.Proof.normAtom ℝ q8 q24) q110
     have q112 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q36) rfl
     have q113 := Cash.Proof.preR p.B _ _ _ 1 (@Cash.Proof.epsR ℝ q8 q36)
     have q114 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q113 rfl
     let q115 := Cash.Proof.leaf ⟨20, 0, 0⟩ q36
     let q116 := Cash.Proof.pre p.B 1 q36
     let q117 := Cash.Proof.leaf ⟨1, 0, 0⟩ q116
     have q118 := Cash.Proof.mulR _ _ _ _ _ _ q112 q114 (@Cash.Proof.aj ℝ q8 q115 q117)
     have q119 := Cash.Proof.preL q5 _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q47)
     have q120 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q119 rfl
     have q121 := Cash.Proof.mulR _ _ _ _ _ _ q118 q120 (@Cash.Proof.ajs ℝ _ _ _)
     have q122 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q5) (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ q93 _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ q8 p.B) (@Cash.Proof.ajs ℝ _ _ q93))
       (@Cash.Proof.normNat ℝ _ 20) (@Cash.Proof.left0 ℝ _ q93 _ _ _ _ (@Cash.Proof.ajs ℝ _ q93 _) (@Cash.Proof.aj ℝ _ _ _))) q121
     have q123 := Cash.Proof.preL δ _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q48)
     have q124 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q123 rfl
     have q125 := Cash.Proof.preL δ _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q36)
     have q126 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) q125 rfl
     have q127 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR p.B _ _ _ 1 q125) rfl
     let q128 := Cash.Proof.leaf ⟨20, 0, 0⟩ q37
     let q129 := Cash.Proof.pre p.B 1 q37
     let q130 := Cash.Proof.leaf ⟨1, 0, 0⟩ q129
     have q131 := Cash.Proof.mulR _ _ _ _ _ _ q126 q127 (@Cash.Proof.aj ℝ q8 q128 q130)
     have q132 := Cash.Proof.mulR _ _ _ _ _ _ q124 q131 (@Cash.Proof.ajs ℝ _ _ _)
     have q133 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 δ) q122 q132
     have q134 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q38) rfl
     have q135 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q40 rfl
     have q136 := Cash.Proof.mulR _ _ _ _ _ _ q134 q135 (@Cash.Proof.aj ℝ q8 q57 q58)
     have q137 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q50) rfl
     have q138 := Cash.Proof.mulR _ _ _ _ _ _ q136 q137 (@Cash.Proof.ajs ℝ q8 q63 q62)
     have q139 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q8 q2 q3) q111) q133 q138
     have q140 := Eq.trans (@Cash.Rules.div_rule ℝ q8 (eps p) p.B) (@Cash.Proof.normMul ℝ _ _ _ _ _ q72 (@Cash.Proof.normAtom ℝ q8 (eps p)) (@Cash.Proof.normAtom ℝ _ _) q74)
     have q141 := @Cash.Proof.cLeaf ℝ q8 q66 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q142 := @Cash.Proof.normNeg ℝ _ (eps p / p.B) q72 (Cash.Proof.leaf ⟨0, 1, 0⟩ q66) q140 q141
     have q143 := Cash.Proof.normSub _ _ _ _ _ q139 q142 (@Cash.Proof.left1 ℝ _ q62 q63 _ _ _ (@Cash.Proof.left1 ℝ _ q57 q58 _ _ _ (@Cash.Proof.ajs ℝ _ q58 _) (@Cash.Proof.aj ℝ _ q57 _)) (@Cash.Proof.aj ℝ _ q62 _))
     let q145 := Cash.Proof.pre (Cash.L.Lg q72) 1 Cash.Proof.eps
     have q146 := @Cash.Proof.cLeaf ℝ q8 q145 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q147 := Cash.Proof.pre (Cash.L.Lg q64) 1 Cash.Proof.eps
     let q148 := Cash.Proof.leaf ⟨1, 0, 0⟩ q147
     have q149 := Cash.Proof.left0 _ _ _ _ _ q146 (@Cash.Proof.azl ℝ q8 q148)
     have q150 := @Cash.Proof.cLeaf ℝ q8 q145 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q151 := @Cash.Proof.cLeaf ℝ q8 q147 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q152 := Cash.Proof.both _ _ _ _ _ _ _ q150 q151 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     let q153 := Cash.Proof.leaf ⟨1, 0, 0⟩ q145
     let q154 := Cash.Proof.leaf ⟨0, 1, 0⟩ q147
     let q155 := Cash.Proof.node q153 q154
     have q164 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q8) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q165 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q24) q164 (@Cash.Proof.azr ℝ q8 q32)
     have q170 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q8) q17 (@Cash.Proof.azl ℝ q8 q14)
     have q172 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q3) q164 (@Cash.Proof.azr ℝ q8 q21)
     have q173 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q172 (@Cash.Rules.natNonneg ℝ q8 p.t.L)
     have q175 := fun (q169 : q3 < 0) => have q171 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q170 q169 :); have q174 := (@Cash.L.intersect ℝ _ q14 1 6 (@Cash.L.packD ℝ _ q14 Cash.Proof.Kind.gt q171) (Cash.L.negD _ _ 5 q16
       (Cash.L.packD _ _ q173)) :); (Cash.L.botD _ q174 :)
     have q177 := fun (q162 : Cash.L.D q32 2) => have q168 := (fun (q163 : 0 ≤ q24) => have q166 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q165 q163 :); have q167 := (Cash.L.intersect _ 5 _ (Cash.L.packD _ _ q166) q162 :);
       (Cash.L.botD _ q167 :) :); (Or.elim (And.left (@Cash.Rules.inv_rule ℝ q8 q3)) q168 q175 :)
     have q179 := fun (q161 : Cash.L.D q35 2) => Cash.L.Product.conflict _ _ _ q110 1 _ _ (Cash.L.packD _ _ q33) (Cash.L.refute _ _ q177) q161 rfl
     have q195 := @Cash.Proof.cLeaf ℝ q8 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q196 := Cash.Proof.both _ _ _ _ _ _ _ q96 q195 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     let q205 := Cash.Proof.pre (log q3⁻¹) 1 Cash.Proof.eps
     let q206 := Cash.Proof.leaf ⟨1, 0, 0⟩ q205
     let q207 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))) 1 Cash.Proof.eps
     let q208 := Cash.Proof.leaf ⟨1, 0, 0⟩ q207
     let q209 := Cash.Proof.pre (Cash.L.Lg q35) 1 Cash.Proof.eps
     let q210 := Cash.Proof.node (Cash.Proof.node q206 q208) (Cash.Proof.leaf ⟨0, 1, 0⟩ q209)
     have q211 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q3) (@Cash.Proof.normAtom ℝ q8 q3) (@Cash.Proof.normAtom ℝ q8 q24)
     have q212 := Cash.L.linkGiven _ _ _ q211 (@Cash.Proof.normAtom ℝ q8 (log q3⁻¹))
     have q213 := @Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))
     have q214 := @Cash.Proof.cLeaf ℝ q8 q205 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q215 := @Cash.Proof.cLeaf ℝ q8 q207 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q216 := Cash.Proof.leaf ⟨0, 1, 0⟩ q205
     let q217 := Cash.Proof.leaf ⟨0, 1, 0⟩ q207
     have q218 := @Cash.Proof.both ℝ _ q216 q217 q206 q208 Cash.Proof.z Cash.Proof.z Cash.Proof.z q214 q215 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     let q219 := Cash.Proof.leaf ⟨1, 0, 0⟩ q209
     have q220 := Cash.Proof.left0 _ _ _ _ _ q218 (@Cash.Proof.azl ℝ q8 q219)
     have q221 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q213 q212 (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q35) q110 (@Cash.Proof.ajs ℝ q8 q208 q206) q220
     have q222 := @Cash.Proof.cLeaf ℝ q8 q205 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q223 := @Cash.Proof.cLeaf ℝ q8 q207 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q224 := @Cash.Proof.both ℝ _ q206 q208 q216 q217 Cash.Proof.z Cash.Proof.z Cash.Proof.z q222 q223 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q225 := @Cash.Proof.cLeaf ℝ q8 q209 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q226 := @Cash.Proof.both ℝ _ (Cash.Proof.node q206 q208) (Cash.Proof.leaf ⟨0, 1, 0⟩ q209) (Cash.Proof.node q216 q217) q219 Cash.Proof.z Cash.Proof.z Cash.Proof.z q224 q225 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     let q231 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q48) (Cash.Proof.node q115 q117)
     let q232 := Cash.Proof.pre (Cash.L.Lg q231) 1 Cash.Proof.eps
     let q233 := Cash.Proof.leaf ⟨1, 0, 0⟩ q232
     let q234 := Cash.Proof.node q128 q130
     let q235 := Cash.Proof.leaf ⟨1, 0, 0⟩ q49
     let q236 := Cash.Proof.node q234 q235
     let q237 := Cash.Proof.pre (Cash.L.Lg q236) 1 Cash.Proof.eps
     let q238 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre δ 1 Cash.Proof.eps)
     let q239 := Cash.Proof.pre (Cash.L.Lg q238) 1 Cash.Proof.eps
     let q240 := Cash.Proof.leaf ⟨1, 0, 0⟩ q239
     let q241 := Cash.Proof.node (Cash.Proof.node q233 (Cash.Proof.leaf ⟨0, 1, 0⟩ q237)) q240
     have q242 := @Cash.Proof.cLeaf ℝ q8 q239 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q243 := @Cash.Proof.cLeaf ℝ q8 q232 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q244 := Cash.Proof.leaf ⟨1, 0, 0⟩ q237
     have q245 := Cash.Proof.left0 _ _ _ _ _ q243 (@Cash.Proof.azl ℝ q8 q244)
     have q246 := Cash.Proof.both _ _ _ _ _ _ _ q245 q242 (@Cash.Proof.azr ℝ q8 q244)
     have q247 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q238) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q231) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q236) q132
       (@Cash.Proof.ajs ℝ q8 q240 q233) q246
     have q248 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 19⟩) (⟨20, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q49) rfl
     have q249 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q37) rfl
     have q250 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 19⟩) (⟨20, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q129) rfl
     have q251 := Cash.Proof.mulL _ _ _ _ _ _ q249 q250 (@Cash.Proof.aj ℝ q8 q128 q130)
     have q252 := Cash.Proof.mulL _ _ _ _ _ _ q251 q248 (@Cash.Proof.aj ℝ q8 q234 q235)
     let q254 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q37) (Cash.Proof.leaf ⟨1, 0, 19⟩ q129)) (Cash.Proof.leaf ⟨1, 0, 19⟩ q49)
     have q259 := @Cash.Proof.cLeaf ℝ q8 q239 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q260 := @Cash.Proof.cLeaf ℝ q8 q232 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q261 := @Cash.Proof.cLeaf ℝ q8 q237 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q262 := Cash.Proof.leaf ⟨0, 1, 0⟩ q232
     have q263 := @Cash.Proof.both ℝ _ q233 (Cash.Proof.leaf ⟨0, 1, 0⟩ q237) q262 q244 Cash.Proof.z Cash.Proof.z Cash.Proof.z q260 q261 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q264 := Cash.Proof.both _ _ _ _ _ _ _ q263 q259 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     let q270 := Cash.Proof.pre q2 1 q36
     let q271 := Cash.Proof.leaf ⟨1, 0, 0⟩ q270
     let q272 := Cash.Proof.pre (Cash.L.Lg q271) 1 Cash.Proof.eps
     let q273 := Cash.Proof.leaf ⟨1, 0, 0⟩ q272
     let q274 := Cash.Proof.leaf ⟨1, 0, 0⟩ q36
     let q275 := Cash.Proof.pre (Cash.L.Lg q274) 1 Cash.Proof.eps
     let q276 := Cash.Proof.leaf ⟨0, 1, 0⟩ q275
     let q277 := Cash.Proof.node q273 (Cash.Proof.node q276 q217)
     have q278 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q36)
     have q279 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q278 rfl
     have q280 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q213 (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q274) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q271) q279 (@Cash.Proof.ajs ℝ _ q208 _) (@Cash.Proof.left1 ℝ _ q273 _ _ _ q273
       (@Cash.Proof.both ℝ _ q276 q217 _ q208 _ _ _ (@Cash.Proof.cLeaf ℝ _ q275 _ _ (@Eq.refl Bool true)) q215 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ q273))
     have q283 := Cash.Proof.left0 _ _ _ _ _ q94 (@Cash.Proof.azl ℝ q8 q274)
     have q284 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q5 _ q274 _ _ (@Cash.Proof.normAtom ℝ q8 q5) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) q96) (@Cash.Proof.ajs ℝ _ q274 _))
       (@deg_one _ _ qi2)
     have q285 := @Cash.Proof.cLeaf ℝ q8 q36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q286 := Cash.Proof.both _ _ _ _ _ _ _ q94 q285 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q287 := @Cash.Proof.cLeaf ℝ q8 q36 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q288 := Cash.Proof.both _ _ _ _ _ _ _ q96 q287 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q289 := Cash.L.negD _ _ 6 q288 (Cash.L.negD _ _ 5 q286 (Cash.L.packD _ _ q284))
     have q291 := fun (q282 : Cash.L.D q274 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q274) (@Cash.L.linkOne ℝ q8 Cash.L.Rules.realLaw) q283 (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q282 q11 q289
       (@Cash.L.topD ℝ _ _) rfl
     have q293 := fun (q281 : Cash.L.D q271 6) => Cash.L.Product.conflict _ _ _ q279 1 _ _ (Cash.L.packD _ _ q33) (Cash.L.refute _ _ q291) q281 rfl
     have q294 := @Cash.L.weaken ℝ _ q271 1 3 rfl (Cash.L.refute _ _ q293)
     have q295 := fun (q269 : Cash.L.D q277 3) => Cash.L.orClash _ _ _ _ q280 q294 q269
     have q296 := @Cash.L.unpackD ℝ q8 q277 Cash.Proof.Kind.eq (Cash.L.refute _ _ q295)
     let q298 := Cash.Proof.node q219 q154
     let q299 := Cash.Proof.node q244 q298
     have q301 := @Cash.Proof.cLeaf ℝ q8 q237 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q302 := @Cash.Proof.cLeaf ℝ q8 q209 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q303 := Cash.Proof.both _ _ _ _ _ _ _ q302 q151 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q304 := Cash.Proof.both _ _ _ _ _ _ _ q301 q303 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     let q309 := Cash.Proof.node (Cash.Proof.leaf ⟨20, 0, 0⟩ Cash.Proof.eps) q93
     let q310 := Cash.Proof.node q309 (Cash.Proof.leaf ⟨1, 0, 0⟩ q47)
     let q311 := Cash.Proof.pre (Cash.L.Lg q310) 1 Cash.Proof.eps
     let q312 := Cash.Proof.leaf ⟨0, 1, 0⟩ q311
     let q313 := Cash.Proof.node q233 (Cash.Proof.node q312 q276)
     let q314 := Cash.Proof.leaf ⟨1, 0, 0⟩ q275
     let q315 := Cash.Proof.leaf ⟨1, 0, 0⟩ q311
     have q316 := @Cash.Proof.cLeaf ℝ q8 q311 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q317 := @Cash.Proof.cLeaf ℝ q8 q275 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q318 := @Cash.Proof.both ℝ _ q312 q276 q315 q314 Cash.Proof.z Cash.Proof.z Cash.Proof.z q316 q317 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q319 := @Cash.Proof.left1 ℝ _ q233 (Cash.Proof.node q312 q276) (Cash.Proof.node q315 q314) Cash.Proof.z q233 q318 (@Cash.Proof.azr ℝ q8 q233)
     have q320 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q274) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q310) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q231) q121
       (@Cash.Proof.ajs ℝ q8 q314 q315) q319
     have q322 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 δ) q75 (@Cash.Proof.azr ℝ q8 q238)
     have q323 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q322 pos
     have q330 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q232) (@Eq.refl Bool true)
     have q331 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q311) rfl
     have q332 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q275) (@Eq.refl Bool true)
     have q333 := @Cash.Proof.mulL ℝ _ q312 q276 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q315 q314 (Cash.Proof.node q315 q314) q331 q332 (@Cash.Proof.aj ℝ q8 q315 q314)
     have q334 := @Cash.Proof.aj ℝ q8 q262 (Cash.Proof.node q315 q314)
     let q338 := Cash.Proof.pre q2 1 q49
     let q339 := Cash.Proof.leaf ⟨1, 0, 0⟩ q338
     let q340 := Cash.Proof.pre q2 1 q37
     let q341 := Cash.Proof.pre p.B 1 q340
     let q342 := Cash.Proof.leaf ⟨1, 0, 0⟩ q341
     let q343 := Cash.Proof.leaf ⟨20, 0, 0⟩ q340
     let q344 := Cash.Proof.node q342 q343
     let q345 := Cash.Proof.node q339 q344
     let q346 := Cash.Proof.pre (Cash.L.Lg q345) 1 Cash.Proof.eps
     let q347 := Cash.Proof.leaf ⟨0, 1, 0⟩ q346
     let q348 := Cash.Proof.node q153 q347
     have q349 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q66) q343 q72 Cash.Proof.z q343 q67 (@Cash.Proof.azl ℝ q8 q343)
     have q350 := Cash.Proof.left1 _ _ _ _ _ q349 (@Cash.Proof.aj ℝ q8 q342 q343)
     have q351 := Cash.Proof.left1 _ _ _ _ _ q350 (@Cash.Proof.aj ℝ q8 q339 q344)
     have q353 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR q2 _ _ _ 1 q125) rfl
     have q354 := Cash.Proof.preR p.B _ _ _ 1 (Cash.Proof.preR q2 _ _ _ 1 q125)
     have q355 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 19⟩) q354 rfl
     let q356 := Cash.Proof.leaf ⟨1, 0, 0⟩ q340
     let q357 := Cash.Proof.leaf ⟨1, 0, 19⟩ q341
     have q358 := Cash.Proof.mulR _ _ _ _ _ _ q353 q355 (@Cash.Proof.ajs ℝ q8 q356 q357)
     have q359 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 19⟩) (Cash.Proof.preR q2 _ _ _ 1 q123) rfl
     let q360 := Cash.Proof.node q357 q356
     let q361 := Cash.Proof.leaf ⟨1, 0, 19⟩ q338
     have q362 := Cash.Proof.mulR _ _ _ _ _ _ q358 q359 (@Cash.Proof.ajs ℝ q8 q360 q361)
     let q364 := Cash.Proof.pre p.B 1 q270
     let q365 := Cash.Proof.pre q2 1 q48
     have q366 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q270) rfl
     have q367 := Cash.Proof.preR p.B _ _ _ 1 (@Cash.Proof.epsR ℝ q8 q270)
     have q368 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 19⟩) q367 rfl
     have q369 := Cash.Proof.mulR _ _ _ _ _ _ q366 q368 (@Cash.Proof.aj ℝ _ q271 _)
     have q370 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 19⟩) (Cash.Proof.preL q2 _ _ _ 1 q119) rfl
     have q371 := Cash.Proof.mulR _ _ _ _ _ _ q369 q370 (@Cash.Proof.aj ℝ _ _ _)
     have q373 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 19⟩) (@Cash.Proof.epsR ℝ q8 q48) rfl
     have q374 := Cash.Proof.mLeaf _ _ _ (⟨20, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q36) rfl
     have q375 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 19⟩) (@Cash.Proof.epsR ℝ q8 q116) (@Eq.refl Bool true)
     let q376 := Cash.Proof.leaf ⟨1, 0, 19⟩ q116
     have q377 := Cash.Proof.mulL _ _ _ _ _ _ q374 q375 (@Cash.Proof.aj ℝ q8 q274 q376)
     let q378 := Cash.Proof.leaf ⟨1, 0, 19⟩ q48
     let q379 := Cash.Proof.node q274 q376
     have q380 := Cash.Proof.mulL _ _ _ _ _ _ q373 q377 (@Cash.Proof.aj ℝ q8 q378 q379)
     have q382 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q36) rfl
     have q383 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 19⟩) q113 rfl
     have q384 := @Cash.Proof.mulR ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 19⟩ q86) q274 q274 q376 q379 q382 q383 (@Cash.Proof.aj ℝ q8 q274 q376)
     have q385 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 19⟩) q119 rfl
     have q386 := @Cash.Proof.mulR ℝ _ (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 19⟩ q86)) (Cash.Proof.leaf ⟨1, 0, 19⟩ q47) q274 q379 q378 (Cash.Proof.node q378 q379) q384 q385
       (@Cash.Proof.ajs ℝ q8 q379 q378)
     have q391 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 19⟩) (@Cash.Proof.epsR ℝ q8 q338) (@Eq.refl Bool true)
     have q392 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 19⟩) (@Cash.Proof.epsR ℝ q8 q341) (@Eq.refl Bool true)
     have q393 := Cash.Proof.mLeaf _ _ _ (⟨20, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q340) rfl
     have q394 := @Cash.Proof.mulL ℝ _ q342 q343 (Cash.Proof.leaf ⟨1, 0, 19⟩ Cash.Proof.eps) q357 q356 q360 q392 q393 (@Cash.Proof.aj ℝ q8 q357 q356)
     have q395 := @Cash.Proof.mulL ℝ _ q339 q344 (Cash.Proof.leaf ⟨1, 0, 19⟩ Cash.Proof.eps) q361 q360 (Cash.Proof.node q361 q360) q391 q394 (@Cash.Proof.aj ℝ q8 q361 q360)
     have q399 := @Cash.Proof.cLeaf ℝ q8 q338 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q400 := @Cash.Proof.cLeaf ℝ q8 q341 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q401 := @Cash.Proof.cLeaf ℝ q8 q340 (⟨0, 20, 0⟩) (⟨20, 0, 0⟩) rfl
     have q402 := Cash.Proof.both _ _ _ _ _ _ _ q141 q401 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q403 := Cash.Proof.both _ _ _ _ _ _ _ q400 q402 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q404 := Cash.Proof.both _ _ _ _ _ _ _ q399 q403 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q405 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q2) (@Cash.Proof.normAtom ℝ q8 q5) q279
     have q406 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (rdLog K)) (@Cash.Proof.normAtom ℝ q8 p.B) (@Cash.Proof.ajs ℝ _ _ q93)
     have q407 := @Cash.Proof.ajs ℝ q8 q93 (Cash.Proof.leaf ⟨20, 0, 0⟩ Cash.Proof.eps)
     have q408 := @Cash.Proof.aj ℝ q8 q309 (Cash.Proof.leaf ⟨1, 0, 0⟩ q47)
     have q409 := Cash.Proof.normAdd _ _ _ _ _ q406 (@Cash.Proof.normNat ℝ q8 20) (Cash.Proof.left0 _ _ _ _ _ q407 q408)
     have q410 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q119) rfl
     have q411 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q270) rfl
     have q412 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q367 rfl
     have q413 := Cash.Proof.mulR _ _ _ _ _ _ q411 q412 (@Cash.Proof.aj ℝ _ _ _)
     let q414 := Cash.Proof.node (Cash.Proof.leaf ⟨20, 0, 0⟩ q270) (Cash.Proof.leaf ⟨1, 0, 0⟩ q364)
     let q415 := Cash.Proof.leaf ⟨1, 0, 0⟩ q365
     have q416 := Cash.Proof.mulR _ _ _ _ _ _ q413 q410 (@Cash.Proof.aj ℝ q8 q414 q415)
     have q417 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR q2 _ _ _ 1 q123) rfl
     have q418 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) (Cash.Proof.preR q2 _ _ _ 1 q125) rfl
     have q419 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q354 rfl
     have q420 := @Cash.Proof.mulR ℝ _ (Cash.Proof.leaf ⟨20, 0, 0⟩ q270) (Cash.Proof.leaf ⟨1, 0, 0⟩ q364) q238 q343 q342 q344 q418 q419 (@Cash.Proof.ajs ℝ q8 q343 q342)
     have q421 := Cash.Proof.mulR _ _ _ _ _ _ q420 q417 (@Cash.Proof.ajs ℝ q8 q344 q339)
     let q422 := Cash.Proof.node q414 q415
     have q423 := @Cash.Proof.normMul ℝ _ δ (q2 * q5 * (rdLog K + p.B + 20)) q238 q422 q345 (@Cash.Proof.normAtom ℝ q8 δ) (Cash.Proof.normMul _ _ _ _ _ q405 q409 q416) q421
     have q424 := @Cash.Proof.cLeaf ℝ q8 q338 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q425 := @Cash.Proof.cLeaf ℝ q8 q341 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q426 := @Cash.Proof.cLeaf ℝ q8 q340 (⟨20, 0, 0⟩) (⟨0, 20, 0⟩) rfl
     have q427 := @Cash.Proof.both ℝ _ q342 q343 (Cash.Proof.leaf ⟨0, 1, 0⟩ q341) (Cash.Proof.leaf ⟨0, 20, 0⟩ q340) Cash.Proof.z Cash.Proof.z Cash.Proof.z q425 q426 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q428 := Cash.Proof.both _ _ _ _ _ _ _ q424 q427 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q429 := Cash.Proof.normSub _ _ _ _ _ q140 (Cash.Proof.normNeg _ _ _ q423 q428) (@Cash.Proof.right1 ℝ _ _ _ q72 _ _ (@Cash.Proof.right1 ℝ _ _ _ q72 _ _ (@Cash.Proof.aj ℝ _ q72 _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
     have q430 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q429 small
     have q435 := @Cash.Proof.right1 ℝ _ q315 q314 q276 Cash.Proof.z q315 q317 (@Cash.Proof.azr ℝ q8 q315)
     let q436 := Cash.Proof.node q244 q315
     have q437 := @Cash.Proof.right1 ℝ _ q244 (Cash.Proof.node q315 q314) q276 q315 q436 q435 (@Cash.Proof.aj ℝ q8 q244 q315)
     have q438 := Cash.Proof.left0 _ _ _ _ _ q437 (@Cash.Proof.aj ℝ q8 q436 q217)
     have q439 := Cash.Proof.left1 _ _ _ _ _ q438 (@Cash.Proof.aj ℝ _ q273 _)
     let q440 := Cash.Proof.node q273 (Cash.Proof.node q436 q217)
     have q441 := Cash.Proof.right0 _ _ _ _ _ q439 (@Cash.Proof.aj ℝ q8 q440 q347)
     let q442 := Cash.Proof.node q262 q153
     let q443 := Cash.Proof.node q440 q347
     have q444 := Cash.Proof.right1 _ _ _ _ _ q441 (@Cash.Proof.aj ℝ q8 q442 q443)
     have q445 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q442 q443) q298
     let q448 := Cash.Proof.pre (Cash.L.Lg q422) 1 Cash.Proof.eps
     let q449 := Cash.Proof.leaf ⟨0, 1, 0⟩ q448
     let q450 := Cash.Proof.leaf ⟨0, 1, 0⟩ q239
     let q451 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q346) (Cash.Proof.node q449 q450)
     have q452 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q238) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q422) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q345) q421 (@Cash.Proof.ajs ℝ _ q240 _)
       (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ q449 q450 _ q240 _ _ _ (@Cash.Proof.cLeaf ℝ _ q448 _ _ (@Eq.refl Bool true)) q242 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _))
     have q456 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 (log q3⁻¹)) q222
     have q457 := @Cash.Proof.cLeaf ℝ q8 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q458 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 (log q3)) q457
     let q459 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
     have q460 := Cash.Proof.normSub _ _ _ _ _ q458 q456 (@Cash.Proof.ajs ℝ q8 q459 q216)
     have q461 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q460 (And.right (And.right (Cash.L.Rules.inv q3)))
     have q462 := @Cash.Proof.cLeaf ℝ q8 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q463 := Cash.Proof.both _ _ _ _ _ _ _ q214 q462 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q464 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q206 q10) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q463 (Cash.L.packD _ _ q461))
     have q465 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q205) (@Eq.refl Bool true)
     have q466 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q9) rfl
     have q467 := @Cash.Proof.mulL ℝ _ q206 q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q216 q459 (Cash.Proof.node q216 q459) q465 q466 (@Cash.Proof.aj ℝ q8 q216 q459)
     let q469 := Cash.Proof.node q216 q262
     have q470 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q262 q216) (@Cash.Proof.aj ℝ q8 q469 q153)
     have q471 := @Cash.Proof.cLeaf ℝ q8 q346 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q472 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q346) q459 q347 Cash.Proof.z q459 q471 (@Cash.Proof.azl ℝ q8 q459)
     have q473 := Cash.Proof.left1 _ _ _ _ _ q472 (@Cash.Proof.aj ℝ q8 q440 q459)
     let q474 := Cash.Proof.node q469 q153
     let q475 := Cash.Proof.node q440 q459
     have q476 := Cash.Proof.both _ _ _ _ _ _ _ q470 q473 (@Cash.Proof.aj ℝ q8 q474 q475)
     let q477 := Cash.Proof.node q219 q449
     have q478 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q219 q449) (@Cash.Proof.aj ℝ q8 q477 q450)
     let q479 := Cash.Proof.node q477 q450
     have q480 := Cash.Proof.left0 _ _ _ _ _ q478 (@Cash.Proof.aj ℝ q8 q479 q154)
     have q481 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q474 q475) (Cash.Proof.node q479 q154)
     have q483 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.both ℝ _ _ q208 q436 q217 q315 _ q315 (@Cash.Proof.right0 ℝ _ q244 q315 _ _ q315 q261 (@Cash.Proof.azl ℝ _ q315)) q223 (@Cash.Proof.azr ℝ q8 q315)) (@Cash.Proof.aj ℝ q8 q273 q315)
     let q484 := Cash.Proof.node q273 q315
     have q485 := Cash.Proof.right0 _ _ _ _ _ q483 (@Cash.Proof.aj ℝ q8 q484 q459)
     have q486 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ q469 q153 _ _ q153 (@Cash.Proof.both ℝ _ q206 q233 q216 q262 _ _ _ q222 q260 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) (@Cash.Proof.azl ℝ _ q153)) q485
       (@Cash.Proof.aj ℝ _ q153 _)
     have q487 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.both ℝ _ _ q240 q477 q450 q449 _ q449 (@Cash.Proof.right0 ℝ _ q219 q449 _ _ q449 q225 (@Cash.Proof.azl ℝ _ q449)) q259 (@Cash.Proof.azr ℝ _ q449)) (@Cash.Proof.aj ℝ q8 q449 q154)
     have q488 := Cash.Proof.both _ _ _ _ _ _ _ q486 q487 (@Cash.Proof.aj ℝ _ _ _)
     let q491 := Cash.Proof.node q484 q449
     have q492 := @Cash.Proof.cLeaf ℝ q8 q272 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q493 := Cash.Proof.leaf ⟨0, 1, 0⟩ q272
     have q494 := @Cash.Proof.both ℝ _ q493 q312 q273 q315 Cash.Proof.z Cash.Proof.z Cash.Proof.z q492 q316 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     let q495 := Cash.Proof.leaf ⟨1, 0, 0⟩ q448
     have q496 := Cash.Proof.left0 _ _ _ _ _ q494 (@Cash.Proof.azl ℝ q8 q495)
     have q497 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q271) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q310) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q422) q416
       (@Cash.Proof.aj ℝ q8 q273 q315) q496
     have q498 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 19⟩) (⟨20, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q365) rfl
     have q499 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 19⟩) (⟨20, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q364) rfl
     have q500 := Cash.Proof.mulL _ _ _ _ _ _ q411 q499 (@Cash.Proof.aj ℝ _ _ _)
     have q501 := Cash.Proof.mulL _ _ _ _ _ _ q500 q498 (@Cash.Proof.aj ℝ q8 q414 q415)
     have q503 := @Cash.Proof.cLeaf ℝ q8 q272 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q504 := @Cash.Proof.cLeaf ℝ q8 q311 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q505 := @Cash.Proof.both ℝ _ q273 q315 q493 q312 Cash.Proof.z Cash.Proof.z Cash.Proof.z q503 q504 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q506 := @Cash.Proof.cLeaf ℝ q8 q448 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q507 := @Cash.Proof.both ℝ _ q484 q449 (Cash.Proof.node q493 q312) q495 Cash.Proof.z Cash.Proof.z Cash.Proof.z q505 q506 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q511 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q448) (@Eq.refl Bool true)
     have q512 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q272) (@Eq.refl Bool true)
     have q513 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q311) rfl
     have q514 := @Cash.Proof.mulL ℝ _ q273 q315 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q493 q312 (Cash.Proof.node q493 q312) q512 q513 (@Cash.Proof.aj ℝ q8 q493 q312)
     have q515 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q493 q312) q495
     have q524 := fun (q1 : ¬q2 / q3 * (δ * (q5 * (rdLog K + p.B + 20))) ≤ eps p / p.B) => have q144 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q143 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q157 := (fun (q61 : Cash.L.D q64 6) =>
       Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q64) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q72) q70 q149 _ _ 1 7 q61 (Cash.L.refute _ _ q108) (Cash.L.packD _ _ q144) (Cash.L.negD _ _ _ q152
       (@Cash.L.topD ℝ q8 q155)) (@Eq.refl Bool true) :); have q158 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 19⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q54 q59 q60) (Cash.L.refute _ _ q157) :); have q160 := (fun
       (q34 : Cash.L.D q35 4) => Cash.L.Product.conflict _ _ _ q52 _ _ _ q34 (@Cash.L.topD ℝ _ _) q158 rfl :); have q180 := (Cash.L.intersect _ _ _ (Cash.L.refute _ _ q160) (Cash.L.refute _ _ q179) :); have q182 := (fun
       (q31 : Cash.L.D q32 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ q25 _ _ _ _ (@Cash.Proof.preL ℝ _ q2 _ q25 q25 1 (@Cash.Proof.epsL ℝ _ q25)) rfl) 1 _ _ (Cash.L.packD _ _ q33) q31 q180 rfl :); have q184 := (fun
       (q23 : q24 ≤ 0) => have q30 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q29 q23 :); have q183 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q30) (Cash.L.negD _ _ _ q26 (Cash.L.refute _ _ q182)) :); (Cash.L.botD _ q183 :) :);
       have q189 := (fun (q20 : Cash.L.D q21 6) => have q188 := (fun (q185 : 0 < q3) => have q186 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q172 q185 :); have q187 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q186) q20 :);
       (Cash.L.botD _ q187 :) :); (Or.elim q22 q184 q188 :) :); have q190 := (@Cash.L.weaken ℝ _ q21 1 3 rfl (Cash.L.refute _ _ q189) :); have q192 := (fun (q15 : q3 = 0) =>
       have q19 := (@Cash.Proof.certify ℝ _ Cash.Proof.Kind.eq q3 0 q14 q18 q15 :); have q191 := (Cash.L.intersect _ 4 3 (Cash.L.packD _ _ q19) (Cash.L.negD _ _ _ q16 q190) :); (Cash.L.botD _ q191 :) :); have q200 := (fun (q12 : Cash.L.D
       (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q14) 1) => have q197 := (@Cash.L.negD ℝ _ (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q14) (Cash.Proof.node (Cash.Proof.leaf
       ⟨0, 1, 0⟩ Cash.Proof.eps) q21) 1 q196 q12 :); have q199 := (fun (q193 : 1 ≤ q3) => have q194 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ q21 _ _ (@Cash.Proof.normAtom ℝ q8 q3)
       (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) q96) (@Cash.Proof.ajs ℝ _ q21 _)) q193 :); have q198 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q194) q197 :); (Cash.L.botD _ q198 :) :); (Or.elim
       (Cash.L.Rules.natGap p.t.L) q192 q199 :) :); have q202 := (fun (q7 : Cash.L.D q10 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkGiven ℝ _ _ q3 _ q10 (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.normAtom ℝ _ _))
       (@Cash.L.linkOne ℝ q8 Cash.L.Rules.realLaw) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ q8 q10) _ 1 5 _ (@Cash.L.topD ℝ _ _) q11 (Cash.L.negD _ _ _ q196
       (Cash.L.refute _ _ q200)) q7 rfl :); have q203 := (@Cash.L.unpackD ℝ q8 q10 Cash.Proof.Kind.ge (Cash.L.refute _ _ q202) :); have q228 := (fun (q204 : Cash.L.D q210 3) => Cash.L.orClash _ _ _ _ q221
       (@Cash.L.weaken ℝ _ q35 1 3 rfl q180) (Cash.L.negD _ _ _ q226 q204) :); have q229 := (@Cash.L.unpackD ℝ q8 q210 Cash.Proof.Kind.eq (Cash.L.refute _ _ q228) :); have q256 := (fun (q253 : Cash.L.D q254 6) =>
       Cash.L.Product.conflict _ _ _ q52 _ _ _ q180 q253 q158 rfl :); have q257 := (@Cash.L.weaken ℝ _ q254 1 3 rfl (Cash.L.refute _ _ q256) :); have q258 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨20, 0, 0⟩) rfl) q252 q257 :);
       have q266 := (fun (q230 : Cash.L.D q241 3) => Cash.L.orClash _ _ _ _ q247 q258 (Cash.L.negD _ _ _ q264 q230) :); have q267 := (@Cash.L.unpackD ℝ q8 q241 Cash.Proof.Kind.eq (Cash.L.refute _ _ q266) :);
       have q268 := (Cash.Proof.hadd _ _ _ _ _ q229 q267 (@Cash.Proof.both ℝ _ _ _ _ q240 _ _ _ (@Cash.Proof.both ℝ _ q206 q208 q233 _ _ _ _ (@Cash.Proof.aj ℝ _ q206 q233) (@Cash.Proof.ajs ℝ _ q208 _) (@Cash.Proof.aj ℝ _ _ _))
       (@Cash.Proof.aj ℝ _ _ q240) (@Cash.Proof.aj ℝ _ _ _)) :); have q300 := (@Cash.L.weaken ℝ _ q64 1 3 rfl (Cash.L.refute _ _ q157) :); have q306 := (fun (q297 : Cash.L.D q299 3) => Cash.L.orClash _ _ _ _
       (@Cash.L.prodLinked ℝ _ _ q35 q236 q64 q219 q244 q148 _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q35) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q236) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q64) q138
       (@Cash.Proof.ajs ℝ _ q219 q244) (@Cash.Proof.both ℝ _ _ _ q244 q219 _ q148 q148 q261 (@Cash.Proof.left0 ℝ _ _ q148 q219 _ q148 q225 (@Cash.Proof.azl ℝ q8 q148)) (@Cash.Proof.azl ℝ q8 q148))) q300 (Cash.L.negD _ _ _ q304 q297) :);
       have q307 := (@Cash.L.unpackD ℝ q8 q299 Cash.Proof.Kind.eq (Cash.L.refute _ _ q306) :); have q324 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨20, 0, 0⟩) rfl) q252 (Cash.L.refute _ _ q256) :); have q326 := (fun
       (q321 : Cash.L.D q231 6) => Cash.L.Product.conflict _ _ _ q132 1 _ _ (Cash.L.packD _ _ q323) q321 q324 rfl :); have q327 := (@Cash.L.weaken ℝ _ q231 1 3 rfl (Cash.L.refute _ _ q326) :); have q328 := (fun (q308 : Cash.L.D q313 3) =>
       Cash.L.orClash _ _ _ _ q320 q327 q308 :); have q329 := (@Cash.L.unpackD ℝ q8 q313 Cash.Proof.Kind.eq (Cash.L.refute _ _ q328) :); have q335 := (Cash.Proof.heqMul _ _ _ q329 (Cash.Proof.mulL _ _ _ _ _ _ q330 q333 q334) :);
       have q336 := (Cash.Proof.hadd _ _ _ _ _ q307 q335 (@Cash.Proof.left0 ℝ _ q244 q298 _ _ _ (@Cash.Proof.right1 ℝ _ q262 _ q244 _ _ (@Cash.Proof.aj ℝ _ q244 _) (@Cash.Proof.aj ℝ _ q262 _)) (@Cash.Proof.aj ℝ _ _ q298)) :);
       have q381 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 19⟩) rfl) q380 (Cash.L.refute _ _ q326) :); have q388 := (fun (q372 : Cash.L.D (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
       (Cash.Proof.leaf ⟨1, 0, 19⟩ q86)) (Cash.Proof.leaf ⟨1, 0, 19⟩ q47)) 6) => Cash.L.Product.conflict _ _ _ q386 _ _ _ (Cash.L.refute _ _ q291) q372 q381 (@Eq.refl Bool true) :); have q390 := (fun (q363 : Cash.L.D (Cash.Proof.node
       (Cash.Proof.node q271 (Cash.Proof.leaf ⟨1, 0, 19⟩ q364)) (Cash.Proof.leaf ⟨1, 0, 19⟩ q365)) 6) => Cash.L.Product.conflict _ _ _ q371 _ _ _ (Cash.L.refute _ _ q293) (Cash.L.refute _ _ q388) q363 rfl :); have q398 := (fun
       (q352 : Cash.L.D q345 6) => have q396 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 19⟩) rfl) q395 q352 :); (Cash.L.Product.conflict _ _ _ q362 1 _ _ (Cash.L.packD _ _ q323) (Cash.L.refute _ _ q390) q396 rfl :) :);
       have q432 := (fun (q337 : Cash.L.D q348 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q345) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q72) q351 (@Cash.Proof.left0 ℝ _ _ _ q153 _ _ q146
       (@Cash.Proof.azl ℝ _ _)) _ _ 6 1 (Cash.L.refute _ _ q398) (@Cash.L.topD ℝ q8 q72) (Cash.L.negD _ _ 5 q404 (Cash.L.packD _ _ q430)) (@Cash.L.negD ℝ _ q348 _ 2 (@Cash.Proof.both ℝ _ q153 q347 _ _ _ _ _ q150
       (@Cash.Proof.cLeaf ℝ _ q346 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) q337) rfl :); have q433 := (@Cash.L.unpackD ℝ q8 q348 Cash.Proof.Kind.ge (Cash.L.refute _ _ q432) :);
       have q434 := (Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q336 q433 (@Cash.Proof.left0 ℝ _ _ q298 q348 _ _ (@Cash.Proof.both ℝ _ q262 _ q153 q347 _ _ _ (@Cash.Proof.aj ℝ _ q262 q153) (@Cash.Proof.aj ℝ _ _ q347)
       (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ q298)) :); have q446 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q296 q434 (Cash.Proof.right0 _ _ _ _ _ q444 q445) :); have q453 := (@Cash.L.weaken ℝ _ q345 1 3 rfl
       (Cash.L.refute _ _ q398) :); have q454 := (fun (q447 : Cash.L.D q451 3) => Cash.L.orClash _ _ _ _ q452 q453 q447 :); have q455 := (@Cash.L.unpackD ℝ q8 q451 Cash.Proof.Kind.eq (Cash.L.refute _ _ q454) :);
       have q468 := (Cash.Proof.hadd _ _ _ _ _ q455 (Cash.Proof.heqMul _ _ _ q464 q467) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ q216 q459 _ _ _ (@Cash.Proof.aj ℝ _ _ q459) (@Cash.Proof.aj ℝ _ q216 _))
       (@Cash.Proof.aj ℝ _ _ _)) :); have q482 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q446 q468 (Cash.Proof.both _ _ _ _ _ _ _ q476 q480 q481) :);
       have q489 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ q268 q482 q488 :); have q502 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨20, 0, 0⟩) rfl) q501 (@Cash.L.weaken ℝ _ _ 1 3 (@Eq.refl Bool true)
       (Cash.L.refute _ _ q390)) :); have q509 := (fun (q490 : Cash.L.D q491 3) => Cash.L.orClash _ _ _ _ q497 q502 (Cash.L.negD _ _ _ q507 q490) :); have q510 := (@Cash.L.unpackD ℝ q8 q491 Cash.Proof.Kind.eq (Cash.L.refute _ _ q509) :);
       have q516 := (Cash.Proof.heqMul _ _ _ q510 (Cash.Proof.mulL _ _ _ _ _ _ q514 q511 q515) :); have q519 := (fun (q517 : Cash.L.D q155 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q64)
       (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q72) q70 q149 _ _ 1 6 (@Cash.L.topD ℝ q8 q64) (Cash.L.refute _ _ q108) (Cash.L.packD _ _ q144) (@Cash.L.negD ℝ _ q155 _ 5 q152 q517) rfl :); have q520 := (@Cash.L.unpackD ℝ q8
       (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q145) q148) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q152 (Cash.L.refute _ _ q519)) :); have q521 := (Cash.Proof.hadd _ _ _ _ _ q516 q520 (@Cash.Proof.both ℝ _ _ q495 _ q148 _ _ _
       (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ q495 q148) (@Cash.Proof.aj ℝ _ _ _)) :); have q522 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q489 q521 (@Cash.Proof.both ℝ _ _ _ _ _ q459 _ q459
       (@Cash.Proof.both ℝ _ q153 _ _ _ _ q459 q459 q150 (@Cash.Proof.left0 ℝ _ q484 q459 _ _ q459 q505 (@Cash.Proof.azl ℝ q8 q459)) (@Cash.Proof.azl ℝ q8 q459)) (@Cash.Proof.both ℝ _ q449 q154 q495 q148 _ _ _ q506 q151
       (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ q459)) :); have q523 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q203 q522 q457 :); (Cash.Proof.hfalse q523 :)
     exact Classical.byContradiction q524)

theorem sharp {ι : K →+* F} (c : Calibrated P ι)
    (C g B a : ℝ) (pc : 1 ≤ C) (pb : 1 ≤ B) (pa : 0 < a) :
    ∃ W : ℝ, ∀ p : Plan K, p.C = C → p.g = g → p.B = B → p.t.a = a →
      (∀ i, W ≤ p.w i) → Nonempty (p.Margin P ι 0) := by
  obtain ⟨δ,pos,small⟩ : ∃ δ : ℝ, 0 < δ ∧
      δ * (a * dimℚ K * (rdLog K + B + 20)) ≤ exp (-g) / B :=
    ⟨_ / _,div_pos (by (set_option backward.isDefEq.respectTransparency false in
                        let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                        have q3 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q2 B) (@Cash.Proof.normAtom ℝ q2 (log B))
                        have q4 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        let q5 := Cash.Proof.pre B 1 Cash.Proof.eps
                        have q6 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5)
                        let q7 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log B) 1 Cash.Proof.eps)
                        have q9 := And.right (And.right (@Cash.Rules.inv_rule ℝ q2 B))
                        have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                        have q12 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre B⁻¹ 1 Cash.Proof.eps))
                        have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (B⁻¹)) q11 q12
                        have q16 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z))
                          (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (-g)))
                        have q17 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre B⁻¹ 1 Cash.Proof.eps)
                        have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (rexp (-g)) _ _ _ 1 q17) rfl
                        have q19 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (rexp (-g))) (@Cash.Proof.normAtom ℝ q2 (B⁻¹)) q18
                        have q20 := Eq.trans (@Cash.Rules.div_rule ℝ q2 (rexp (-g)) B) q19
                        have q21 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (rexp (-g)) 1 (Cash.Proof.pre B⁻¹ 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q20 q21) (@Cash.Proof.azl ℝ _ _)
                        have q24 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (rexp (-g)) 1 (Cash.Proof.pre B⁻¹ 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q30 := @Cash.Proof.cLeaf ℝ q2 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q31 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 B) q30
                        have q32 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
                        have q33 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q31 q32
                        have q38 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl)
                        have q39 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q40 := @Cash.Proof.cLeaf ℝ q2 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q41 := Cash.Proof.both _ _ _ _ _ _ _ q39 q40 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                        have q42 := Cash.Proof.both _ _ _ _ _ _ _ q4 q30 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                        have q43 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ B _ _ _ _ (@Cash.Proof.normAtom ℝ q2 B) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) q39) (@Cash.Proof.ajs ℝ _ _ _)) pb
                        have q44 := Cash.L.negD _ _ 6 q41 (Cash.L.negD _ _ 5 q42 (Cash.L.packD _ _ q43))
                        have q46 := fun (q1 : ¬0 < rexp (-g) / B) => have q23 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q22 (Cash.Proof.negLT _ _ _ q1) :); have q26 := (fun (q15 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩
                          (Cash.Proof.pre B⁻¹ 1 Cash.Proof.eps)) 1) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preL ℝ _ _ _ _ _ 1 (@Cash.Proof.epsL ℝ _ _)) rfl) 1 _ 6 (Cash.L.packD _ _ q16) q15
                          (Cash.L.negD _ _ 5 q24 (Cash.L.packD _ _ q23)) rfl :); have q28 := (fun (q10 : 0 < B⁻¹) => have q14 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q13 q10 :); have q27 := (Cash.L.intersect _ 1 _
                          (Cash.L.packD _ _ q14) (Cash.L.refute _ _ q26) :); (Cash.L.botD _ q27 :) :); have q37 := (fun (q8 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q5) 1) => have q36 := (fun (q29 : B ≤ 0) =>
                          have q34 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q33 q29 :); have q35 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q34) (Cash.L.negD _ _ _ q30 q8) :); (Cash.L.botD _ q35 :) :); (Or.elim
                          (And.left q9) q28 q36 :) :); (Cash.L.OrderBox.conflict _ _ _ _ _ _ q3 (@Cash.L.linkOne ℝ q2 Cash.L.Rules.realLaw) (Cash.Proof.left0 _ _ _ _ _ q4 q6) (@Cash.Proof.azr ℝ q2 q7) _ 1 5 _ (Cash.L.refute _ _ q37) q38 q44
                                                          (@Cash.L.topD ℝ q2 q7) rfl :)
                        exact Classical.byContradiction q46)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                   rename_i qi1 qi2
                                                                   have q2 := @NumberField.to_charZero _ _ qi2
                                                                   let q3 : ℝ := Nat.cast (finrank ℚ K)
                                                                   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 18)
                                                                   let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                   have q6 := @Cash.Proof.certify _ q5 Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                                     (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (@rdLog_nonneg _ _ qi2)
                                                                   have q7 := @Cash.Proof.hpos ℝ q5 (⟨100000000, 0, 69314718⟩) rfl
                                                                   have q8 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                                   have q9 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q10 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                                                   have q11 := Cash.L.log2Upper _ _ q8 (Cash.Proof.left1 _ _ _ _ _ q9 q10)
                                                                   have q12 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                                   have q13 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                                   have q14 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q13 rfl
                                                                   have q15 := Cash.Proof.mulL _ _ _ _ _ _ q12 q14 (@Cash.Proof.aj ℝ _ _ _)
                                                                   have q16 := Cash.L.posScaleD _ _ _ 1 q7 q15 (Cash.L.packD _ _ q11)
                                                                   have q17 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg
                                                                     (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q16
                                                                   have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1455609099, 0, 0⟩) (⟨1455609099, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                                   have q19 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨1455609099, 0, 0⟩) (⟨0, 2100000000, 0⟩) q13 rfl
                                                                   have q20 := Cash.Proof.mulL _ _ _ _ _ _ q18 q19 (@Cash.Proof.aj ℝ _ _ _)
                                                                   have q21 := Cash.Proof.hmul _ _ _ _ _ q17 (@Cash.Proof.hpos ℝ q5 (⟨1455609099, 0, 0⟩) rfl) q20
                                                                   let q23 := Cash.Proof.pre (rdLog K) 1 Cash.Proof.eps
                                                                   let q24 := Cash.Proof.pre B 1 Cash.Proof.eps
                                                                   have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 19⟩) (@Cash.Proof.preL ℝ _ a _ q23 _ 1 (@Cash.Proof.preL ℝ _ q3 _ q23 q23 1
                                                                     (@Cash.Proof.epsL ℝ _ q23))) rfl
                                                                   let q26 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                                                   let q27 := Cash.Proof.pre a 1 q26
                                                                   have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q27) (@Eq.refl Bool true)
                                                                   let q29 := Cash.Proof.leaf ⟨1, 0, 0⟩ q27
                                                                   let q30 := Cash.Proof.pre a 1 (Cash.Proof.pre q3 1 q23)
                                                                   let q31 := Cash.Proof.leaf ⟨1, 0, 19⟩ q30
                                                                   have q32 := Cash.Proof.mulR _ _ _ _ _ _ q28 q25 (@Cash.Proof.ajs ℝ q5 q29 q31)
                                                                   have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 19⟩) (@Cash.Proof.preL ℝ _ a q26 q24 _ 1 (@Cash.Proof.preL ℝ _ q3 _ q24 q24 1
                                                                     (@Cash.Proof.epsL ℝ _ q24))) rfl
                                                                   have q34 := Cash.Proof.mulR _ _ _ _ _ _ q32 q33 (@Cash.Proof.ajs ℝ _ _ _)
                                                                   have q36 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q26)
                                                                   have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q36 rfl
                                                                   have q38 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q39 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
                                                                   have q40 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 a) q38 q39
                                                                   have q41 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q40 pa
                                                                   let q43 := Cash.Proof.leaf ⟨1, 0, 0⟩ q26
                                                                   have q44 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q45 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q43 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) Cash.Proof.z q43 q44 (@Cash.Proof.azl ℝ q5 q43)
                                                                   have q46 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl)
                                                                   have q47 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q48 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q5) q47
                                                                   have q49 := @Cash.Proof.ajs ℝ q5 q43 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                   have q50 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q48 q49
                                                                   have q51 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q50 (@deg_one _ _ qi2)
                                                                   have q52 := @Cash.Proof.cLeaf ℝ q5 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q53 := Cash.Proof.both _ _ _ _ _ _ _ q44 q52 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q54 := @Cash.Proof.cLeaf ℝ q5 q26 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q55 := Cash.Proof.both _ _ _ _ _ _ _ q47 q54 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q56 := Cash.L.negD _ _ 6 q55 (Cash.L.negD _ _ 5 q53 (Cash.L.packD _ _ q51))
                                                                   let q57 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q43) 1 Cash.Proof.eps)
                                                                   have q59 := fun (q42 : Cash.L.D q43 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q43)
                                                                     (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) q45 (@Cash.Proof.azr ℝ q5 q57) _ 1 5 _ q42 q46 q56 (@Cash.L.topD ℝ q5 q57) (@Eq.refl Bool true)
                                                                   have q61 := fun (q35 : Cash.L.D q29 6) => Cash.L.Product.conflict _ _ _ q37 1 _ _ (Cash.L.packD _ _ q41) (Cash.L.refute _ _ q59) q35 (@Eq.refl Bool true)
                                                                   let q62 := Cash.Proof.pre a 1 (Cash.Proof.pre q3 1 q24)
                                                                   have q63 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 19⟩) (@Cash.Proof.epsR ℝ q5 q62) (@Eq.refl Bool true)
                                                                   have q64 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 19⟩) (@Cash.Proof.epsR ℝ q5 q30) (@Eq.refl Bool true)
                                                                   have q65 := Cash.Proof.mLeaf _ _ _ (⟨20, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q27) rfl
                                                                   have q66 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q30) (Cash.Proof.leaf ⟨20, 0, 0⟩ q27) (Cash.Proof.leaf ⟨1, 0, 19⟩ Cash.Proof.eps) q31 q29
                                                                     (Cash.Proof.node q31 q29) q64 q65 (@Cash.Proof.aj ℝ q5 q31 q29)
                                                                   have q67 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 19⟩ q62) (Cash.Proof.node q31 q29)
                                                                   have q68 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 a) (@Cash.Proof.normAtom ℝ q5 q3) q37
                                                                   have q69 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q27) rfl
                                                                   have q70 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ a q26 q23 _ 1 (@Cash.Proof.preL ℝ _ q3 _ q23 q23 1
                                                                     (@Cash.Proof.epsL ℝ _ q23))) rfl
                                                                   have q71 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨20, 0, 0⟩ q27) (Cash.Proof.leaf ⟨1, 0, 0⟩ q30)
                                                                   have q72 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ a q26 q24 _ 1 (@Cash.Proof.preL ℝ _ q3 _ q24 q24 1
                                                                     (@Cash.Proof.epsL ℝ _ q24))) rfl
                                                                   have q73 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q69 q70 q71) q72 (@Cash.Proof.ajs ℝ _ _ _)
                                                                   have q74 := Cash.Proof.normMul _ _ _ _ _ q68 (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ B _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ B)
                                                                     (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.normNat ℝ _ 20) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))) q73
                                                                   have q75 := @Cash.Proof.cLeaf ℝ q5 q62 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q76 := @Cash.Proof.cLeaf ℝ q5 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q77 := @Cash.Proof.cLeaf ℝ q5 q27 (⟨20, 0, 0⟩) (⟨0, 20, 0⟩) rfl
                                                                   have q78 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q30) (Cash.Proof.leaf ⟨20, 0, 0⟩ q27) (Cash.Proof.leaf ⟨0, 1, 0⟩ q30) (Cash.Proof.leaf
                                                                     ⟨0, 20, 0⟩ q27) Cash.Proof.z Cash.Proof.z Cash.Proof.z q76 q77 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q79 := Cash.Proof.both _ _ _ _ _ _ _ q75 q78 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q80 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) (Cash.Proof.normNeg _ _ _ q74 q79) (@Cash.Proof.azl ℝ _ _)
                                                                   have q82 := @Cash.Proof.cLeaf ℝ q5 q62 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q83 := @Cash.Proof.cLeaf ℝ q5 q30 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q84 := @Cash.Proof.cLeaf ℝ q5 q27 (⟨0, 20, 0⟩) (⟨20, 0, 0⟩) rfl
                                                                   have q85 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q30) (Cash.Proof.leaf ⟨0, 20, 0⟩ q27) (Cash.Proof.leaf ⟨1, 0, 0⟩ q30) (Cash.Proof.leaf
                                                                     ⟨20, 0, 0⟩ q27) Cash.Proof.z Cash.Proof.z Cash.Proof.z q83 q84 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q86 := Cash.Proof.both _ _ _ _ _ _ _ q82 q85 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q90 := @Cash.Proof.cLeaf ℝ q5 q24 (⟨1, 0, 19⟩) (⟨0, 1, 19⟩) rfl
                                                                   have q91 := @Cash.Proof.cLeaf ℝ q5 q23 (⟨1, 0, 19⟩) (⟨0, 1, 19⟩) rfl
                                                                   have q92 := Cash.Proof.both _ _ _ _ _ _ _ q47 q91 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q93 := Cash.Proof.both _ _ _ _ _ _ _ q92 q90 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q95 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 19⟩) (⟨20, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q24) rfl
                                                                   have q96 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨20, 0, 0⟩) (⟨0, 20, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                                   have q97 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 19⟩) (⟨20, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q23) rfl
                                                                   have q98 := Cash.Proof.mulL _ _ _ _ _ _ q96 q97 (@Cash.Proof.aj ℝ _ _ _)
                                                                   let q99 := Cash.Proof.leaf ⟨0, 1, 0⟩ q23
                                                                   let q100 := Cash.Proof.leaf ⟨0, 1, 0⟩ q24
                                                                   have q101 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 20, 0⟩ Cash.Proof.eps) q99) q100
                                                                   have q103 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨1455609099, 0, 0⟩) (⟨0, 20, 0⟩) (⟨1455609079, 0, 0⟩) rfl
                                                                   have q104 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1455609079, 0, 0⟩ Cash.Proof.eps) q99
                                                                   have q105 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨0, 20, 0⟩ Cash.Proof.eps) q99 (Cash.Proof.leaf ⟨1455609099, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                                                     ⟨1455609079, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨1455609079, 0, 0⟩ Cash.Proof.eps) q99) q103 q104
                                                                   have q106 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨0, 2100000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q100
                                                                   have q107 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1455609079, 0, 0⟩ Cash.Proof.eps) q99) (Cash.Proof.node q100 (Cash.Proof.leaf ⟨0, 2100000000, 0⟩
                                                                     (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                                   have q109 := @Cash.Proof.cLeaf ℝ q5 q24 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q110 := Cash.Proof.both _ _ _ _ _ _ _ q47 q109 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q111 := @Cash.Proof.cLeaf ℝ q5 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q112 := Cash.Proof.both _ _ _ _ _ _ _ q44 q111 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q113 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ B _ _ _ _ (@Cash.Proof.normAtom ℝ _ B) q48 (@Cash.Proof.ajs ℝ _ _ _)) pb
                                                                   have q114 := Cash.L.negD _ _ 6 q110 (Cash.L.negD _ _ 5 q112 (Cash.L.packD _ _ q113))
                                                                   let q115 := Cash.Proof.leaf ⟨1, 0, 0⟩ q24
                                                                   have q116 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q115) Cash.Proof.Kind.ge q114
                                                                   have q117 := @Cash.Proof.hpos ℝ q5 (⟨50000000, 0, 34657358⟩) rfl
                                                                   have q118 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                                                   have q119 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                   have q120 := Cash.L.log2Lower _ _ q8 (Cash.Proof.left0 _ _ _ _ _ q118 q119)
                                                                   have q121 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q122 := Cash.Proof.both _ _ _ _ _ _ _ q118 q121 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q123 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                                   have q124 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q13 rfl
                                                                   have q125 := Cash.Proof.mulL _ _ _ _ _ _ q123 q124 (@Cash.Proof.aj ℝ _ _ _)
                                                                   have q126 := Cash.L.posScaleD _ _ _ 2 q117 q125 (Cash.L.negD _ _ 1 q122 (Cash.L.packD _ _ q120))
                                                                   have q127 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩)
                                                                     (⟨50000000, 0, 34657358⟩) rfl
                                                                   have q128 := Cash.Proof.both _ _ _ _ _ _ _ q47 q127 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q129 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg
                                                                     (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q128 q126)
                                                                   have q130 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1455609078, 0, 0⟩) (⟨0, 1455609078, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                                   have q131 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨1455609078, 0, 0⟩) (⟨2100000000, 0, 0⟩) q13 rfl
                                                                   have q132 := Cash.Proof.mulL _ _ _ _ _ _ q130 q131 (@Cash.Proof.aj ℝ _ _ _)
                                                                   have q133 := Cash.Proof.hmul _ _ _ _ _ q129 (@Cash.Proof.hpos ℝ q5 (⟨1455609078, 0, 0⟩) rfl) q132
                                                                   have q134 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨0, 1455609078, 0⟩) (⟨0, 1455609079, 0⟩) rfl
                                                                   have q135 := @Cash.Proof.aj ℝ q5 q115 (Cash.Proof.leaf ⟨2100000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                   have q136 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1455609079, 0⟩ Cash.Proof.eps) (Cash.Proof.node q115 (Cash.Proof.leaf ⟨2100000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg
                                                                     (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                                   have q137 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q116 q133 (Cash.Proof.both _ _ _ _ _ _ _ q134 q135 q136)
                                                                   have q139 := @Cash.Proof.cLeaf ℝ q5 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q141 := fun (q1 : ¬0 < a * q3 * (rdLog K + B + 20)) => have q81 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q80 (@Cash.Proof.negLT ℝ _ _ _ q1) :);
                                                                     have q87 := (Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 19⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q63 q66 q67) (Cash.L.negD _ _ 5 q86 (Cash.L.packD _ _ q81)) :);
                                                                     have q89 := (fun (q22 : Cash.L.D (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 19⟩ q23)) (Cash.Proof.leaf
                                                                     ⟨1, 0, 19⟩ q24)) 1) => Cash.L.Product.conflict _ _ _ q34 _ _ _ (Cash.L.refute _ _ q61) q22 q87 rfl :); have q94 := (@Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.node
                                                                     (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 19⟩ q23)) (Cash.Proof.leaf ⟨0, 1, 19⟩ q24)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q93
                                                                     (Cash.L.refute _ _ q89)) :); have q102 := (Cash.Proof.hmul _ _ _ _ _ q94 (@Cash.Proof.hpos ℝ q5 (⟨20, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q98 q95 q101) :);
                                                                     have q108 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q21 q102 (Cash.Proof.both _ _ _ _ _ _ _ q105 q106 q107) :);
                                                                     have q138 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q108 q137 (@Cash.Proof.both ℝ _ _ _ _ _ q99 _ q99 (@Cash.Proof.left0 ℝ _ _ q99 _ _ q99
                                                                     (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ q99)) (@Cash.Proof.both ℝ _ q100 _ q115 _ _ _ _ q109 (@Cash.Proof.cLeaf ℝ _ _ _ _
                                                                     (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ q99)) :); have q140 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.L.unpackD _ _
                                                                     (Cash.L.packD _ _ q6)) q138 q139 :); (Cash.Proof.hfalse q140 :)
                                                                   exact Classical.byContradiction q141)),
      (div_mul_cancel₀ _ (by (set_option backward.isDefEq.respectTransparency false in
                              rename_i qi1 qi2
                              have q2 := @NumberField.to_charZero _ _ qi2
                              let q3 : ℝ := Nat.cast (finrank ℚ K)
                              have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 18)
                              let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                              have q6 := @Cash.Proof.certify _ q5 Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
                                (@Cash.Proof.azr ℝ _ _)) (@rdLog_nonneg _ _ qi2)
                              have q7 := @Cash.Proof.hpos ℝ q5 (⟨100000000, 0, 69314718⟩) rfl
                              have q8 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                              have q9 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q10 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                              have q11 := Cash.L.log2Upper _ _ q8 (Cash.Proof.left1 _ _ _ _ _ q9 q10)
                              have q12 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                              have q13 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                              have q14 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q13 rfl
                              have q15 := Cash.Proof.mulL _ _ _ _ _ _ q12 q14 (@Cash.Proof.aj ℝ _ _ _)
                              have q16 := Cash.L.posScaleD _ _ _ 1 q7 q15 (Cash.L.packD _ _ q11)
                              have q17 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q16
                              have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1455609099, 0, 0⟩) (⟨1455609099, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                              have q19 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨1455609099, 0, 0⟩) (⟨0, 2100000000, 0⟩) q13 rfl
                              have q20 := Cash.Proof.mulL _ _ _ _ _ _ q18 q19 (@Cash.Proof.aj ℝ _ _ _)
                              have q21 := Cash.Proof.hmul _ _ _ _ _ q17 (@Cash.Proof.hpos ℝ q5 (⟨1455609099, 0, 0⟩) rfl) q20
                              let q23 := Cash.Proof.pre (rdLog K) 1 Cash.Proof.eps
                              let q24 := Cash.Proof.pre B 1 Cash.Proof.eps
                              let q25 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 19⟩ q23)) (Cash.Proof.leaf ⟨1, 0, 19⟩ q24)
                              have q26 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q23)
                              have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 19⟩) (Cash.Proof.preL a _ _ _ 1 q26) (@Eq.refl Bool true)
                              let q28 := Cash.Proof.pre q3 1 Cash.Proof.eps
                              let q29 := Cash.Proof.pre a 1 q28
                              have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q29) (@Eq.refl Bool true)
                              let q31 := Cash.Proof.leaf ⟨1, 0, 0⟩ q29
                              let q32 := Cash.Proof.pre a 1 (Cash.Proof.pre q3 1 q23)
                              let q33 := Cash.Proof.leaf ⟨1, 0, 19⟩ q32
                              have q34 := Cash.Proof.mulR _ _ _ _ _ _ q30 q27 (@Cash.Proof.ajs ℝ q5 q31 q33)
                              have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 19⟩) (@Cash.Proof.preL ℝ _ a q28 q24 _ 1 (@Cash.Proof.preL ℝ _ q3 _ q24 q24 1 (@Cash.Proof.epsL ℝ _ q24))) rfl
                              have q36 := Cash.Proof.mulR _ _ _ _ _ _ q34 q35 (@Cash.Proof.ajs ℝ _ _ _)
                              have q38 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q28)
                              have q39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q38 rfl
                              have q40 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                              have q41 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
                              have q42 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 a) q40 q41
                              have q43 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q42 pa
                              let q45 := Cash.Proof.leaf ⟨1, 0, 0⟩ q28
                              have q46 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q47 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q45 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) Cash.Proof.z q45 q46 (@Cash.Proof.azl ℝ q5 q45)
                              have q48 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl)
                              have q49 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q50 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q5) q49
                              have q51 := @Cash.Proof.ajs ℝ q5 q45 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                              have q52 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q50 q51
                              have q53 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q52 (@deg_one _ _ qi2)
                              have q54 := @Cash.Proof.cLeaf ℝ q5 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q55 := Cash.Proof.both _ _ _ _ _ _ _ q46 q54 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                              have q56 := @Cash.Proof.cLeaf ℝ q5 q28 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q57 := Cash.Proof.both _ _ _ _ _ _ _ q49 q56 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                              have q58 := Cash.L.negD _ _ 6 q57 (Cash.L.negD _ _ 5 q55 (Cash.L.packD _ _ q53))
                              let q59 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q45) 1 Cash.Proof.eps)
                              have q61 := fun (q44 : Cash.L.D q45 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q45) (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) q47
                                (@Cash.Proof.azr ℝ q5 q59) _ 1 5 _ q44 q48 q58 (@Cash.L.topD ℝ q5 q59) (@Eq.refl Bool true)
                              have q63 := fun (q37 : Cash.L.D q31 6) => Cash.L.Product.conflict _ _ _ q39 1 _ _ (Cash.L.packD _ _ q43) (Cash.L.refute _ _ q61) q37 (@Eq.refl Bool true)
                              let q64 := Cash.Proof.pre a 1 (Cash.Proof.pre q3 1 q24)
                              have q65 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 19⟩) (@Cash.Proof.epsR ℝ q5 q64) (@Eq.refl Bool true)
                              have q66 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 19⟩) (@Cash.Proof.epsR ℝ q5 q32) (@Eq.refl Bool true)
                              have q67 := Cash.Proof.mLeaf _ _ _ (⟨20, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q29) rfl
                              let q68 := Cash.Proof.leaf ⟨1, 0, 0⟩ q32
                              let q69 := Cash.Proof.leaf ⟨20, 0, 0⟩ q29
                              have q70 := @Cash.Proof.mulL ℝ _ q68 q69 (Cash.Proof.leaf ⟨1, 0, 19⟩ Cash.Proof.eps) q33 q31 (Cash.Proof.node q33 q31) q66 q67 (@Cash.Proof.aj ℝ q5 q33 q31)
                              have q71 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 19⟩ q64) (Cash.Proof.node q33 q31)
                              have q72 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 a) (@Cash.Proof.normAtom ℝ q5 q3) q39
                              have q73 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ a q28 q24 _ 1 (@Cash.Proof.preL ℝ _ q3 _ q24 q24 1 (@Cash.Proof.epsL ℝ _ q24))) rfl
                              have q74 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q29) rfl
                              have q75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL a _ _ _ 1 q26) rfl
                              have q76 := @Cash.Proof.mulR ℝ _ (Cash.Proof.leaf ⟨20, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q23) q31 q69 q68 (Cash.Proof.node q68 q69) q74 q75 (@Cash.Proof.ajs ℝ q5 q69 q68)
                              have q77 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.node q68 q69) (Cash.Proof.leaf ⟨1, 0, 0⟩ q64)
                              have q78 := Cash.Proof.normMul _ _ _ _ _ q72 (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ B _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ B) (@Cash.Proof.aj ℝ _ _ _))
                                (@Cash.Proof.normNat ℝ _ 20) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))) (Cash.Proof.mulR _ _ _ _ _ _ q76 q73 q77)
                              have q79 := @Cash.Proof.cLeaf ℝ q5 q64 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q80 := @Cash.Proof.cLeaf ℝ q5 q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q81 := @Cash.Proof.cLeaf ℝ q5 q29 (⟨20, 0, 0⟩) (⟨0, 20, 0⟩) rfl
                              have q82 := @Cash.Proof.both ℝ _ q68 q69 (Cash.Proof.leaf ⟨0, 1, 0⟩ q32) (Cash.Proof.leaf ⟨0, 20, 0⟩ q29) Cash.Proof.z Cash.Proof.z Cash.Proof.z q80 q81 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                              have q83 := Cash.Proof.both _ _ _ _ _ _ _ q79 q82 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                              have q84 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) (Cash.Proof.normNeg _ _ _ q78 q83) (@Cash.Proof.azl ℝ _ _)
                              have q86 := @Cash.Proof.cLeaf ℝ q5 q64 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q87 := @Cash.Proof.cLeaf ℝ q5 q32 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q88 := @Cash.Proof.cLeaf ℝ q5 q29 (⟨0, 20, 0⟩) (⟨20, 0, 0⟩) rfl
                              have q89 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q32) (Cash.Proof.leaf ⟨0, 20, 0⟩ q29) q68 q69 Cash.Proof.z Cash.Proof.z Cash.Proof.z q87 q88 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                              have q90 := Cash.Proof.both _ _ _ _ _ _ _ q86 q89 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                              have q95 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 19⟩) (⟨0, 20, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q24) rfl
                              have q96 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 20, 0⟩) (⟨0, 20, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                              have q97 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 19⟩) (⟨0, 20, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q23) rfl
                              have q98 := Cash.Proof.mulL _ _ _ _ _ _ q96 q97 (@Cash.Proof.aj ℝ _ _ _)
                              let q99 := Cash.Proof.leaf ⟨0, 1, 0⟩ q23
                              let q100 := Cash.Proof.leaf ⟨0, 1, 0⟩ q24
                              have q101 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 20, 0⟩ Cash.Proof.eps) q99) q100
                              have q103 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨1455609099, 0, 0⟩) (⟨0, 20, 0⟩) (⟨1455609079, 0, 0⟩) rfl
                              have q104 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1455609079, 0, 0⟩ Cash.Proof.eps) q99
                              have q105 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨0, 20, 0⟩ Cash.Proof.eps) q99 (Cash.Proof.leaf ⟨1455609099, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1455609079, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node
                                (Cash.Proof.leaf ⟨1455609079, 0, 0⟩ Cash.Proof.eps) q99) q103 q104
                              have q106 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨0, 2100000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q100
                              have q107 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1455609079, 0, 0⟩ Cash.Proof.eps) q99) (Cash.Proof.node q100 (Cash.Proof.leaf ⟨0, 2100000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                              have q109 := @Cash.Proof.cLeaf ℝ q5 q24 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q110 := Cash.Proof.both _ _ _ _ _ _ _ q49 q109 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                              have q111 := @Cash.Proof.cLeaf ℝ q5 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q112 := Cash.Proof.both _ _ _ _ _ _ _ q46 q111 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                              have q113 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ B _ _ _ _ (@Cash.Proof.normAtom ℝ _ B) q50 (@Cash.Proof.ajs ℝ _ _ _)) pb
                              have q114 := Cash.L.negD _ _ 6 q110 (Cash.L.negD _ _ 5 q112 (Cash.L.packD _ _ q113))
                              let q115 := Cash.Proof.leaf ⟨1, 0, 0⟩ q24
                              have q116 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q115) Cash.Proof.Kind.ge q114
                              have q117 := @Cash.Proof.hpos ℝ q5 (⟨50000000, 0, 34657358⟩) rfl
                              have q118 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                              have q119 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                              have q120 := Cash.L.log2Lower _ _ q8 (Cash.Proof.left0 _ _ _ _ _ q118 q119)
                              have q121 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q122 := Cash.Proof.both _ _ _ _ _ _ _ q118 q121 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                              have q123 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                              have q124 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q13 rfl
                              have q125 := Cash.Proof.mulL _ _ _ _ _ _ q123 q124 (@Cash.Proof.aj ℝ _ _ _)
                              have q126 := Cash.L.posScaleD _ _ _ 2 q117 q125 (Cash.L.negD _ _ 1 q122 (Cash.L.packD _ _ q120))
                              have q127 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                              have q128 := Cash.Proof.both _ _ _ _ _ _ _ q49 q127 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                              have q129 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q128 q126)
                              have q130 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1455609078, 0, 0⟩) (⟨0, 1455609078, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                              have q131 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨1455609078, 0, 0⟩) (⟨2100000000, 0, 0⟩) q13 rfl
                              have q132 := Cash.Proof.mulL _ _ _ _ _ _ q130 q131 (@Cash.Proof.aj ℝ _ _ _)
                              have q133 := Cash.Proof.hmul _ _ _ _ _ q129 (@Cash.Proof.hpos ℝ q5 (⟨1455609078, 0, 0⟩) rfl) q132
                              have q134 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨0, 1455609078, 0⟩) (⟨0, 1455609079, 0⟩) rfl
                              have q135 := @Cash.Proof.aj ℝ q5 q115 (Cash.Proof.leaf ⟨2100000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                              have q136 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1455609079, 0⟩ Cash.Proof.eps) (Cash.Proof.node q115 (Cash.Proof.leaf ⟨2100000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                              have q137 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q116 q133 (Cash.Proof.both _ _ _ _ _ _ _ q134 q135 q136)
                              have q139 := @Cash.Proof.cLeaf ℝ q5 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q141 := fun (q1 : ¬a * q3 * (rdLog K + B + 20) ≠ 0) => have q85 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q84 (@Classical.byContradiction _ q1) :); have q91 := (Cash.L.posScaleD _ _ _ 4
                                (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 19⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q65 q70 q71) (Cash.L.negD _ _ 4 q90 (Cash.L.packD _ _ q85)) :); have q93 := (fun (q22 : Cash.L.D q25 3) =>
                                Cash.L.Product.conflict _ _ _ q36 _ _ _ (Cash.L.refute _ _ q63) q22 q91 rfl :); have q94 := (@Cash.L.unpackD ℝ q5 q25 Cash.Proof.Kind.eq (Cash.L.refute _ _ q93) :); have q102 := (Cash.Proof.heqMul _ _ _ q94
                                (Cash.Proof.mulL _ _ _ _ _ _ q98 q95 q101) :); have q108 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q21 q102 (Cash.Proof.both _ _ _ _ _ _ _ q105 q106 q107) :);
                                have q138 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q108 q137 (@Cash.Proof.both ℝ _ _ _ _ _ q99 _ q99 (@Cash.Proof.left0 ℝ _ _ q99 _ _ q99 (@Cash.Proof.cLeaf ℝ _ _ _ _
                                (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ q99)) (@Cash.Proof.both ℝ _ q100 _ q115 _ _ _ _ q109 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z))
                                (@Cash.Proof.azr ℝ _ q99)) :); have q140 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q6)) q138 q139 :); (Cash.Proof.hfalse q140 :)
                              exact Classical.byContradiction q141))).le⟩
  obtain ⟨W,cal⟩ := eventually_atTop.mp
    (c 1 (min (a/C) (1/B)) (C*a) δ (by decide) (by (set_option backward.isDefEq.respectTransparency false in
                                                    let q2 := a / C
                                                    let q3 := 1 / B
                                                    let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                    let q6 := Cash.Proof.pre C⁻¹ 1 Cash.Proof.eps
                                                    let q7 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 q6)
                                                    have q8 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q6)
                                                    have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q8 rfl
                                                    have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                    have q11 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
                                                    have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 a) q10 q11
                                                    have q13 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q12 pa
                                                    have q15 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 C))
                                                    have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                    have q18 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6)
                                                    have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (C⁻¹)) q17 q18
                                                    let q24 := Cash.Proof.pre C 1 Cash.Proof.eps
                                                    have q25 := @Cash.Proof.cLeaf ℝ q5 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q26 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 C) q25
                                                    have q27 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q24)
                                                    have q28 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q26 q27
                                                    have q31 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q5 C) (@Cash.Proof.normAtom ℝ q5 (log C))
                                                    have q32 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have q33 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q24)
                                                    let q34 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log C) 1 Cash.Proof.eps)
                                                    have q35 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl)
                                                    have q36 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q37 := @Cash.Proof.cLeaf ℝ q5 q24 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have q38 := Cash.Proof.both _ _ _ _ _ _ _ q36 q37 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                    have q39 := Cash.Proof.both _ _ _ _ _ _ _ q32 q25 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                    have q40 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ C _ _ _ _ (@Cash.Proof.normAtom ℝ q5 C) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) q36)
                                                      (@Cash.Proof.ajs ℝ _ _ _)) pc
                                                    have q41 := Cash.L.negD _ _ 6 q38 (Cash.L.negD _ _ 5 q39 (Cash.L.packD _ _ q40))
                                                    have q43 := fun (q30 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q24) 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q31 (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw)
                                                      (Cash.Proof.left0 _ _ _ _ _ q32 q33) (@Cash.Proof.azr ℝ q5 q34) _ 1 5 _ q30 q35 q41 (@Cash.L.topD ℝ q5 q34) rfl
                                                    have q45 := fun (q23 : C ≤ 0) => have q29 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q28 q23 :); have q44 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q29) (Cash.L.negD _ _ _ q25
                                                      (Cash.L.refute _ _ q43)) :); (Cash.L.botD _ q44 :)
                                                    have q46 := fun (q14 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q6) 6) => have q22 := (fun (q16 : 0 < C⁻¹) => have q20 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q19 q16 :);
                                                      have q21 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q20) q14 :); (Cash.L.botD _ q21 :) :); (Or.elim (And.left q15) q22 q45 :)
                                                    have q48 := fun (q4 : Cash.L.D q7 6) => Cash.L.Product.conflict _ _ _ q9 1 _ _ (Cash.L.packD _ _ q13) (Cash.L.refute _ _ q46) q4 rfl
                                                    have q49 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (min q2 q3) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q50 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (min q2 q3)) q49
                                                    let q51 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (min q2 q3) 1 Cash.Proof.eps)
                                                    have q52 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q50 (@Cash.Proof.azl ℝ q5 q51)
                                                    have q54 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (min q2 q3) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have q56 := And.right (And.right (@Cash.Rules.min_rule ℝ q5 q2 q3))
                                                    have q62 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre B⁻¹ 1 Cash.Proof.eps)
                                                    have q63 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q62 rfl
                                                    have q64 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) (@Cash.Proof.normAtom ℝ q5 (B⁻¹)) q63
                                                    let q65 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre B⁻¹ 1 Cash.Proof.eps)
                                                    have q66 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q5 1 B) q64) q50 (@Cash.Proof.aj ℝ q5 q65 q51)
                                                    let q69 := Cash.Proof.node q65 q51
                                                    have q71 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 B))
                                                    have q73 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (B⁻¹)) q17 (@Cash.Proof.azr ℝ q5 q65)
                                                    let q78 := Cash.Proof.pre B 1 Cash.Proof.eps
                                                    have q79 := @Cash.Proof.cLeaf ℝ q5 q78 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q80 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 B) q79
                                                    have q81 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q78)
                                                    have q82 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q80 q81
                                                    have q85 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q5 B) (@Cash.Proof.normAtom ℝ q5 (log B))
                                                    have q86 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q78)
                                                    let q87 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log B) 1 Cash.Proof.eps)
                                                    have q88 := @Cash.Proof.cLeaf ℝ q5 q78 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have q89 := Cash.Proof.both _ _ _ _ _ _ _ q36 q88 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                    have q90 := Cash.Proof.both _ _ _ _ _ _ _ q32 q79 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                    have q91 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ B _ _ _ _ (@Cash.Proof.normAtom ℝ q5 B) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ q5) q36)
                                                      (@Cash.Proof.ajs ℝ _ _ _)) pb
                                                    have q92 := Cash.L.negD _ _ 6 q89 (Cash.L.negD _ _ 5 q90 (Cash.L.packD _ _ q91))
                                                    have q94 := fun (q84 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q78) 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q85 (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw)
                                                      (Cash.Proof.left0 _ _ _ _ _ q32 q86) (@Cash.Proof.azr ℝ q5 q87) _ 1 5 _ q84 q35 q92 (@Cash.L.topD ℝ q5 q87) rfl
                                                    have q96 := fun (q77 : B ≤ 0) => have q83 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q82 q77 :); have q95 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q83) (Cash.L.negD _ _ _ q79
                                                      (Cash.L.refute _ _ q94)) :); (Cash.L.botD _ q95 :)
                                                    have q97 := fun (q70 : Cash.L.D q65 6) => have q76 := (fun (q72 : 0 < B⁻¹) => have q74 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q73 q72 :); have q75 := (Cash.L.intersect _ 1 _
                                                      (Cash.L.packD _ _ q74) q70 :); (Cash.L.botD _ q75 :) :); (Or.elim (And.left q71) q76 q96 :)
                                                    have q98 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (min q2 q3) 1 Cash.Proof.eps))
                                                    have q99 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q5 B) (@Cash.Proof.normAtom ℝ q5 B) (@Cash.Proof.normAtom ℝ q5 (B⁻¹))
                                                    have q100 := Cash.L.linkGiven _ _ _ q99 (@Cash.Proof.normAtom ℝ q5 (log B⁻¹))
                                                    have q101 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre B⁻¹ 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have q102 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (min q2 q3) 1 Cash.Proof.eps))
                                                    have q103 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (log B⁻¹) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have q104 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (min q2 q3) 1 Cash.Proof.eps))) 1 Cash.Proof.eps))
                                                    have q105 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre B⁻¹ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q106 := Cash.Proof.both _ _ _ _ _ _ _ q105 q54 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                    have q107 := @Cash.L.topD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre
                                                      (min q2 q3) 1 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log B⁻¹) 1 Cash.Proof.eps)))
                                                    have q114 := Cash.Proof.left1 _ _ _ _ _ q54 (@Cash.Proof.azr ℝ q5 q7)
                                                    have q115 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (min q2 q3) 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have q116 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q7) 1 Cash.Proof.eps))
                                                    have q117 := @Cash.L.topD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q7) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg
                                                      (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (min q2 q3) 1 Cash.Proof.eps))) 1 Cash.Proof.eps)))
                                                    have q119 := fun (q1 : ¬0 < min q2 q3) => have q53 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q52 (Cash.Proof.negLT _ _ _ q1) :); have q109 := (fun (q68 : Cash.L.D q69 6) =>
                                                      Cash.L.OrderBox.conflict _ _ _ _ _ _ q98 q100 (Cash.Proof.left0 _ _ _ _ _ q101 q102) (Cash.Proof.left1 _ _ _ _ _ q103 q104) 6 _ 5 _ (Cash.L.negD _ _ 5 q54 (Cash.L.packD _ _ q53))
                                                      (Cash.L.refute _ _ q97) (Cash.L.negD _ _ _ q106 q68) q107 (@Eq.refl Bool true) :); have q110 := (@Cash.L.weaken ℝ _ q69 1 3 rfl (Cash.L.refute _ _ q109) :); have q112 := (fun
                                                      (q61 : min q2 q3 = q3) => have q67 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q66 q61 :); have q111 := (Cash.L.intersect _ 4 _ (Cash.L.packD _ _ q67) q110 :);
                                                      (Cash.L.botD _ q111 :) :); have q113 := (fun (q55 : Cash.L.D (Cash.Proof.node q7 q51) 3) => have q60 := (fun (q57 : min q2 q3 = q2) =>
                                                      have q58 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ q7 q51 _ (@Eq.trans ℝ q2 _ q7 (@Cash.Rules.div_rule ℝ _ a C) (@Cash.Proof.normMul ℝ _ a _ _ _ q7
                                                      (@Cash.Proof.normAtom ℝ q5 a) (@Cash.Proof.normAtom ℝ q5 (C⁻¹)) q9)) q50 (@Cash.Proof.aj ℝ _ q7 q51)) q57 :); have q59 := (Cash.L.intersect _ 4 _ (Cash.L.packD _ _ q58) q55 :);
                                                      (Cash.L.botD _ q59 :) :); (Or.elim q56 q60 q112 :) :); (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q7) q98 q114
                                                                                                                (Cash.Proof.left1 _ _ _ _ _ q115 q116) _ 6 _ _ (Cash.L.refute _ _ q48) (Cash.L.negD _ _ 5 q54 (Cash.L.packD _ _ q53))
                                                                                                                (Cash.L.refute _ _ q113) q117 (@Eq.refl Bool true) :)
                                                    exact Classical.byContradiction q119)) pos)
  refine ⟨W,?_⟩
  rintro p rfl rfl rfl rfl wide
  refine ⟨fun i => p.refCost i - p.eps/p.B,?_,?_⟩
  · simp only [sub_sub_cancel,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,add_zero]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2
     let q2 : ℝ := Nat.cast (Fintype.card p.I)
     let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     let q5 := Cash.Proof.pre p.B⁻¹ 1 Cash.Proof.eps
     let q6 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (eps p) 1 q5)
     let q7 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q6) 1 Cash.Proof.eps)
     let q8 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (eps p) 1 Cash.Proof.eps)
     let q9 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q8) 1 Cash.Proof.eps)
     let q10 := Cash.Proof.node q7 (Cash.Proof.node q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log p.B⁻¹) 1 Cash.Proof.eps)))
     have q11 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _)) (@Cash.Proof.normAtom ℝ q4 (log p.B⁻¹))
     have q12 := Cash.Proof.preL (eps p) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q5)
     have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q12 rfl
     have q14 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q8) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log p.B⁻¹) 1 Cash.Proof.eps))
     have q15 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (log p.B⁻¹) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q16 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg q8) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q17 := Cash.Proof.both _ _ _ _ _ _ _ q16 q15 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q18 := Cash.Proof.left1 _ _ _ _ _ q17 (@Cash.Proof.azr ℝ q4 q7)
     have q19 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q8) q11 (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q6) q13 q14 q18
     have q21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (eps p)) q21 (@Cash.Proof.azr ℝ q4 q8)
     have q23 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q22 (And.left (@eps_pos _ _ qi2 p))
     have q25 := And.right (And.right (@Cash.Rules.inv_rule ℝ q4 p.B))
     let q31 := Cash.Proof.pre p.B 1 Cash.Proof.eps
     have q32 := @Cash.Proof.cLeaf ℝ q4 q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q33 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 p.B) q32
     have q34 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q31)
     have q35 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q33 q34
     let q38 := Cash.Proof.leaf ⟨1, 0, 0⟩ q31
     have q39 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q40 := Cash.Proof.left0 _ _ _ _ _ q39 (@Cash.Proof.azl ℝ q4 q38)
     have q41 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl)
     have q42 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q43 := @Cash.Proof.cLeaf ℝ q4 q31 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q44 := Cash.Proof.both _ _ _ _ _ _ _ q42 q43 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q45 := Cash.Proof.both _ _ _ _ _ _ _ q39 q32 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q46 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q38 _ _ (@Cash.Proof.normAtom ℝ q4 p.B) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) q42) (@Cash.Proof.ajs ℝ _ q38 _)) (@bound _ _ qi2 p)
     have q47 := Cash.L.negD _ _ 6 q44 (Cash.L.negD _ _ 5 q45 (Cash.L.packD _ _ q46))
     have q49 := fun (q37 : Cash.L.D q38 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkGiven ℝ _ _ _ q38 _ (@Cash.Proof.normAtom ℝ q4 p.B) (@Cash.Proof.normAtom ℝ _ _)) (@Cash.L.linkOne ℝ q4 Cash.L.Rules.realLaw) q40
       (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q37 q41 q47 (@Cash.L.topD ℝ _ _) rfl
     have q51 := fun (q30 : p.B ≤ 0) => have q36 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q35 q30 :); have q50 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q36) (Cash.L.negD _ _ _ q32 (Cash.L.refute _ _ q49)) :);
       (Cash.L.botD _ q50 :)
     have q52 := fun (q24 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q5) 6) => have q29 := (fun (q26 : 0 < p.B⁻¹) => have q27 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _)
       (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q26 :); have q28 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q27) q24 :); (Cash.L.botD _ q28 :) :);
       (Or.elim (And.left q25) q29 q51 :)
     have q54 := fun (q20 : Cash.L.D q6 6) => Cash.L.Product.conflict _ _ _ q13 1 _ _ (Cash.L.packD _ _ q23) (Cash.L.refute _ _ q52) q20 rfl
     have q55 := @Cash.L.weaken ℝ _ q6 1 3 rfl (Cash.L.refute _ _ q54)
     have q56 := fun (q3 : Cash.L.D q10 3) => Cash.L.orClash _ _ _ _ q19 q55 q3
     have q57 := @Cash.L.unpackD ℝ q4 q10 Cash.Proof.Kind.eq (Cash.L.refute _ _ q56)
     have q58 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (Cash.L.Lg q6) 1 Cash.Proof.eps)
     have q59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q58 (@Eq.refl Bool true)
     have q60 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (log p.B⁻¹) 1 Cash.Proof.eps)
     have q61 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q60 rfl
     have q62 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (Cash.L.Lg q8) 1 Cash.Proof.eps)
     have q63 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q62 (@Eq.refl Bool true)
     have q64 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q6) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q8) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩
       (Cash.Proof.pre (log p.B⁻¹) 1 Cash.Proof.eps)))
     have q65 := Cash.Proof.mulL _ _ _ _ _ _ q59 (Cash.Proof.mulL _ _ _ _ _ _ q63 q61 q14) q64
     let q67 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps)
     let q68 := Cash.Proof.pre (Cash.L.Lg q67) 1 Cash.Proof.eps
     let q69 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log p.B) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q68)
     have q70 := Cash.Proof.left0 _ _ _ _ _ q43 (@Cash.Proof.azl ℝ q4 q67)
     let q73 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (eps p) 1 (Cash.Proof.pre q2 1 q5))
     have q74 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (eps p) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q75 := Cash.Proof.left1 _ _ _ _ _ q74 (@Cash.Proof.azr ℝ q4 q73)
     have q76 := Eq.trans (@Cash.Rules.div_rule ℝ q4 (eps p) p.B) (@Cash.Proof.normMul ℝ _ _ _ q8 _ q6 (@Cash.Proof.normAtom ℝ q4 (eps p)) (@Cash.Proof.normAtom ℝ _ _) q13)
     have q77 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q5)
     have q78 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR (eps p) _ _ _ 1 q77) (@Eq.refl Bool true)
     have q79 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q76 q78
     have q80 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (eps p) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q81 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (eps p)) q80
     have q82 := @Cash.Proof.aj ℝ q4 q73 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (eps p) 1 Cash.Proof.eps))
     have q88 := @Encoder.Design.Good.count _ _ qi2 _ _ _ _ _ _ _ _ _ _ (@good _ _ qi2 p)
     have q89 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q90 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q89
     have q91 := @Cash.Proof.aj ℝ q4 q38 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))
     have q92 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 p.B) q90 q91
     have q93 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q92 q88
     have q94 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q95 := Cash.Proof.both _ _ _ _ _ _ _ q32 q94 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q96 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q4 p.B) (@Cash.Proof.normAtom ℝ q4 (log p.B))
     have q97 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (log p.B) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q98 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q68)
     have q99 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (log p.B) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q100 := @Cash.Proof.cLeaf ℝ q4 q68 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q101 := Cash.Proof.both _ _ _ _ _ _ _ q99 q100 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     let q106 := Cash.Proof.pre (Cash.L.Lg q73) 1 Cash.Proof.eps
     let q107 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q106) q9
     let q112 := Cash.Proof.node q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q106) (Cash.Proof.leaf ⟨1, 0, 0⟩ q68))
     have q113 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q68) q7
     have q114 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg q6) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q115 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q106)
     have q116 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q106)
     have q117 := Cash.Proof.both _ _ _ _ _ _ _ q114 (Cash.Proof.left1 _ _ _ _ _ q100 q115) q116
     have q118 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q67) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q6) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q73) q78 q113 q117
     have q120 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg q6) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q121 := @Cash.Proof.cLeaf ℝ q4 q106 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q122 := @Cash.Proof.cLeaf ℝ q4 q68 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q123 := Cash.Proof.both _ _ _ _ _ _ _ q121 q122 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q124 := Cash.Proof.both _ _ _ _ _ _ _ q120 q123 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q129 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (log p.B)) q99
     have q130 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (log p.B⁻¹) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q131 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (log p.B⁻¹)) q130
     have q132 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log p.B) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log p.B⁻¹) 1 Cash.Proof.eps))
     have q133 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q129 q131 q132) (And.right (And.right (Cash.L.Rules.inv p.B)))
     have q134 := Cash.L.negD _ _ 4 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q97 q15 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (Cash.L.packD _ _ q133)
     have q135 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log p.B) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log p.B⁻¹) 1 Cash.Proof.eps))) Cash.Proof.Kind.eq q134
     have q136 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (log p.B) 1 Cash.Proof.eps)
     have q137 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q136 rfl
     have q138 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q60 rfl
     have q139 := Cash.Proof.heqMul _ _ _ q135 (Cash.Proof.mulL _ _ _ _ _ _ q137 q138 q132)
     have q141 := Cash.Proof.right1 _ _ _ _ _ q99 (@Cash.Proof.azr ℝ q4 q7)
     have q142 := Cash.Proof.right1 _ _ _ _ _ q100 (@Cash.Proof.azr ℝ q4 q9)
     have q143 := @Cash.Proof.aj ℝ q4 q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log p.B⁻¹) 1 Cash.Proof.eps))
     have q144 := @Cash.Proof.aj ℝ q4 q7 (Cash.Proof.node q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log p.B⁻¹) 1 Cash.Proof.eps)))
     have q145 := Cash.Proof.both _ _ _ _ _ _ _ q141 (Cash.Proof.right0 _ _ _ _ _ q142 q143) q144
     have q148 := fun (q1 : ¬q2 * (eps p / p.B) ≤ eps p) => have q83 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q79 q81 q82) (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q85 := (fun (q72 : Cash.L.D q73 6) =>
       Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q73) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q8) q75 (@Cash.Proof.left1 ℝ _ _ q9 _ _ _ q16 (@Cash.Proof.azr ℝ _ _)) _ 1 1 _ q72
       (Cash.L.packD _ _ q23) (Cash.L.packD _ _ q83) (@Cash.L.topD ℝ _ _) rfl :); have q87 := (fun (q71 : Cash.L.D q67 6) => Cash.L.Product.conflict _ _ _ q78 _ _ _ q71 (Cash.L.refute _ _ q54) (Cash.L.refute _ _ q85)
       (@Eq.refl Bool true) :); have q103 := (fun (q66 : Cash.L.D q69 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q67) q96 q70 (Cash.Proof.left0 _ _ _ _ _ q97 q98) _ _ 6 1 (Cash.L.refute _ _ q87)
       (@Cash.L.topD ℝ q4 q38) (Cash.L.negD _ _ 5 q95 (Cash.L.packD _ _ q93)) (Cash.L.negD _ _ _ q101 q66) (@Eq.refl Bool true) :); have q104 := (@Cash.L.unpackD ℝ q4 q69 Cash.Proof.Kind.ge (Cash.L.refute _ _ q103) :); have q109 := (fun
       (q105 : Cash.L.D q107 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q73) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q8) q75 (@Cash.Proof.left1 ℝ _ _ q9 _ _ _ q16
       (@Cash.Proof.azr ℝ _ _)) _ 1 1 _ (@Cash.L.topD ℝ q4 q73) (Cash.L.packD _ _ q23) (Cash.L.packD _ _ q83) q105 rfl :); have q110 := (@Cash.L.unpackD ℝ q4 q107 Cash.Proof.Kind.gt (Cash.L.refute _ _ q109) :);
       have q119 := (@Cash.L.weaken ℝ _ q73 1 3 rfl (Cash.L.refute _ _ q85) :); have q126 := (fun (q111 : Cash.L.D q112 3) => Cash.L.orClash _ _ _ _ q118 q119 (Cash.L.negD _ _ _ q124 q111) :);
       have q127 := (@Cash.L.unpackD ℝ q4 q112 Cash.Proof.Kind.eq (Cash.L.refute _ _ q126) :); have q128 := (Cash.Proof.hadd _ _ _ _ _ q110 q127 (@Cash.Proof.right1 ℝ _ q7 _ q107 _ _ (@Cash.Proof.both ℝ _ _ q9 _ _ _ _ _
       (@Cash.Proof.cLeaf ℝ _ q106 _ _ (@Eq.refl Bool true)) (@Cash.Proof.aj ℝ _ q9 _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ q7 _)) :); have q140 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q128 q139
       (@Cash.Proof.both ℝ _ q7 _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ q7 _) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) :); have q146 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q104 q140 q145 :);
       have q147 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q57 q65) q146 (@Cash.Proof.both ℝ _ _ _ q7 _ _ _ _ q114 (@Cash.Proof.both ℝ _ _ _ q9 _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) q130
       (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q147 :)
     exact Classical.byContradiction q148)
  intro i x f e
  have wide' : W ≤ p.wall i := by unfold wall; (set_option backward.isDefEq.respectTransparency false in
                                                rename_i qi1 qi2
                                                have q6 := fun (q1 : ¬W ≤ p.w i + p.B + 1) => have q2 : (W : ℝ) ≤ (p.w i) := ((wide i) :); have q3 : ((p.w i + p.B + 1) : ℝ) < W := ((not_le.mp q1) :);
                                                  have q4 : (1 : ℝ) ≤ p.B := ((@bound _ _ qi2 p) :); (lt_irrefl _ (by linear_combination q2 + q3 + q4 : (0 : ℝ) < 0) :)
                                                exact Classical.byContradiction q6)
  have d := cal _ wide' _ ((min_le_left ..).trans (p.good.lower i))
    (p.good.upper i) (p.good.ratio i) ((min_le_right ..).trans (p.good.gap i)) x f.cube f.tagged
  norm_num only [Nat.cast_one,one_pow,one_mul] at d
  unfold refCost
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4
   have q3 := @NumberField.to_charZero _ _ qi4
   have q7 := fun (q1 : ¬h p * Band.target (p.band i) K - eps p / p.B ≤ h p * Batch.excess x (p.band i) 1 + eps p * (limit p i - u p * Batch.e x)) => have q2 : (0 : ℝ) < (h p) := ((@h_pos _ _ qi4 p) :);
     have q4 : ((h p * (δ * (1 + |Batch.e x - Nat.cast (finrank ℚ K) * wall p i|))) : ℝ) ≤ (eps p * (limit p i - u p * Batch.e x) + eps p / p.B) := ((@rent _ _ qi4 _ _ _ _ pos small e) :);
     have q5 : ((h p * Batch.excess x (p.band i) 1 + eps p * (limit p i - u p * Batch.e x)) : ℝ) < (h p * Band.target (p.band i) K - eps p / p.B) := ((not_le.mp q1) :);
     (lt_irrefl _ (by linear_combination (mul_nonneg (le_of_lt (sub_pos.mpr q2)) (sub_nonneg.mpr d)) + q4 + q5 : (0 : ℝ) < 0) :)
   exact Classical.byContradiction q7)

end Plan

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
