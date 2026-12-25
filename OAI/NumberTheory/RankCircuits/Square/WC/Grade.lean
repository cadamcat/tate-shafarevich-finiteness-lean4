-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.WC.Rebate

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj
open scoped HX.Sizes

set_option synthInstance.maxSize 4096

namespace Curve

/-- Degree hypothesis for work curves. -/
class Graded {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} (W : Curve C H t) : Prop extends W.Sound where
  grade_mark {X Y X' Y'} {a : W.Bundle X X'} {b : W.Bundle Y Y'} {f f'} :
    a.Arrow b f f' → ∀ U V, t.h.Mod (a.mark U) → t.h.Mod (b.mark V) →
    a.mark U + b.mark V + a.rebate b f U V ≤ₐ[t.h.v]
      a.mark (f.stop U V) + b.mark (f.pass U V)

end Curve

namespace Curve.Bundle

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {W : Curve C H t}
  {X Y Z R : C.Obj} {X' Y' Z' R' : HPrime → H.Obj} {p : HPrime}
  {a : W.Bundle X X'} {b : W.Bundle Y Y'} {c : W.Bundle Z Z'} {e : W.Bundle R R'}
variable [C.Compact] [W.Graded] {f : X ⟶ₕ Y}

namespace Arrow

variable {f' : ∀ p, X' p ⟶ₕ Y' p}

theorem grade_best (hf : a.Arrow b f f') {U U' : X.Sub} {V V' : Y.Sub} {k : t.Speed}
    (hu : a.Best U U' k) (hv : b.Best V V' k) :
    a.d U k + b.d V k + a.rebate b f U' V' ≤ₐ[t.h.v]
      a.d (f.stop U V) k + b.d (f.pass U V) k := by
  have h : (a.d U k + b.d V k) - (a.d (f.stop U V) k + b.d (f.pass U V) k) ≤
      (a.mark U' + b.mark V') - (a.mark (f.stop U' V') + b.mark (f.pass U' V')) := by
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _
     let q2 := Hom.stop f U V
     let q3 := Hom.pass f U V
     let q4 := d a U k + d b V k - (d a q2 k + d b q3 k)
     let q5 := mark a (Hom.stop f U' V')
     let q6 := mark b (Hom.pass f U' V')
     have q7 := @Scale.instIsStrictOrderedRingR G
     let q8 : (Cash.Proof.Setup (Scale.R G)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q7 }
     let q9 := k.rate
     have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Scale.R G) q8) (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z)
     let q11 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q9 1 Cash.Proof.eps)
     have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 q9) q10 (@Cash.Proof.azr (Scale.R G) q8 q11)
     have q13 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12 (@Roof.Speed.nonneg G t k)
     have q14 := @Cash.Proof.normAtom (Scale.R G) q8 (Sub.delta U U')
     have q15 := @Cash.Proof.normAtom (Scale.R G) q8 (Sub.delta V V')
     have q16 := Cash.Proof.normAdd _ _ _ _ _ q14 q15 (@Cash.Proof.aj _ _ _ _)
     let q17 := Sub.delta q2 (Hom.stop f U' V')
     let q18 := Sub.delta q3 (Hom.pass f U' V')
     have q19 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 q17) (@Cash.Proof.normAtom (Scale.R G) q8 q18) (@Cash.Proof.ajs _ _ _ _)
     let q20 := Cash.Proof.pre q18 1 Cash.Proof.eps
     have q21 := @Cash.Proof.cLeaf (Scale.R G) q8 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q22 := Cash.Proof.pre q17 1 Cash.Proof.eps
     have q23 := @Cash.Proof.cLeaf (Scale.R G) q8 q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q24 := Cash.Proof.both _ _ _ _ _ _ _ q21 q23 (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z)
     let q25 := Cash.Proof.pre (Sub.delta U U') 1 Cash.Proof.eps
     let q26 := Cash.Proof.leaf ⟨0, 1, 0⟩ q22
     have q27 := @Cash.Proof.ajs (Scale.R G) q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q25) q26
     let q28 := Cash.Proof.leaf ⟨0, 1, 0⟩ q20
     let q29 := Cash.Proof.node q26 (Cash.Proof.leaf ⟨1, 0, 0⟩ q25)
     have q30 := Cash.Proof.right1 _ _ _ _ _ q27 (@Cash.Proof.aj (Scale.R G) q8 q28 q29)
     let q31 := Cash.Proof.pre (Sub.delta V V') 1 Cash.Proof.eps
     have q32 := @Cash.Proof.aj (Scale.R G) q8 (Cash.Proof.node q28 q29) (Cash.Proof.leaf ⟨1, 0, 0⟩ q31)
     have q33 := Cash.Proof.normSub _ _ _ _ _ q16 (Cash.Proof.normNeg _ _ _ q19 q24) (Cash.Proof.left0 _ _ _ _ _ q30 q32)
     have q34 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q33 (@Hom.delta_stop_pass G κC C X Y f U U' V V')
     have q35 := @Cash.Proof.preL (Scale.R G) _ q9 Cash.Proof.eps q22 q22 1 (@Cash.Proof.epsL (Scale.R G) q8 q22)
     have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q35 (@Eq.refl Bool true)
     have q37 := Cash.Proof.preL q9 _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q8 q25)
     have q38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q37 rfl
     let q39 := Cash.Proof.pre q9 1 q22
     let q40 := Cash.Proof.leaf ⟨0, 1, 0⟩ q39
     let q41 := Cash.Proof.pre q9 1 q25
     let q42 := Cash.Proof.leaf ⟨1, 0, 0⟩ q41
     have q43 := Cash.Proof.mulR _ _ _ _ _ _ q36 q38 (@Cash.Proof.aj (Scale.R G) q8 q40 q42)
     have q44 := @Cash.Proof.preL (Scale.R G) _ q9 Cash.Proof.eps q20 q20 1 (@Cash.Proof.epsL (Scale.R G) q8 q20)
     have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q44 (@Eq.refl Bool true)
     let q46 := Cash.Proof.pre q9 1 q20
     let q47 := Cash.Proof.leaf ⟨0, 1, 0⟩ q46
     let q48 := Cash.Proof.node q40 q42
     have q49 := Cash.Proof.mulR _ _ _ _ _ _ q45 q43 (@Cash.Proof.aj (Scale.R G) q8 q47 q48)
     have q50 := Cash.Proof.preL q9 _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q8 q31)
     have q51 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q50 rfl
     let q52 := Cash.Proof.pre q9 1 q31
     have q53 := @Cash.Proof.ajs (Scale.R G) q8 (Cash.Proof.node q47 q48) (Cash.Proof.leaf ⟨1, 0, 0⟩ q52)
     have q54 := Cash.Proof.hmul _ _ _ _ _ q13 q34 (Cash.Proof.mulR _ _ _ _ _ _ q49 q51 q53)
     let q55 := Cash.Proof.pre (clip a ⊥ k) 1 Cash.Proof.eps
     have q56 := @Cash.Proof.cLeaf (Scale.R G) q8 q55 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q57 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 (clip a ⊥ k)) q56
     let q58 := Cash.Proof.pre (clip a U k) 1 Cash.Proof.eps
     let q59 := Cash.Proof.leaf ⟨1, 0, 0⟩ q58
     let q60 := Cash.Proof.leaf ⟨0, 1, 0⟩ q55
     have q61 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 (clip a U k)) q57 (@Cash.Proof.ajs (Scale.R G) q8 q59 q60)
     let q62 := clip b ⊥ k
     let q63 := Cash.Proof.pre q62 1 Cash.Proof.eps
     have q64 := @Cash.Proof.cLeaf (Scale.R G) q8 q63 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q65 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 q62) q64
     let q66 := Cash.Proof.pre (clip b V k) 1 Cash.Proof.eps
     let q67 := Cash.Proof.leaf ⟨1, 0, 0⟩ q66
     let q68 := Cash.Proof.leaf ⟨0, 1, 0⟩ q63
     have q69 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 (clip b V k)) q65 (@Cash.Proof.ajs (Scale.R G) q8 q67 q68)
     let q70 := Cash.Proof.node q67 q59
     have q71 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q8 q59 q67) (@Cash.Proof.aj (Scale.R G) q8 q68 q70)
     have q72 := @Cash.Proof.aj (Scale.R G) q8 q60 (Cash.Proof.node q68 q70)
     have q73 := Cash.Proof.normAdd _ _ _ _ _ q61 q69 (Cash.Proof.left1 _ _ _ _ _ q71 q72)
     have q74 := @Cash.Proof.normAtom (Scale.R G) q8 (clip a q2 k)
     have q75 := Cash.Proof.normSub _ _ _ _ _ q74 q57 (@Cash.Proof.ajs _ _ _ q60)
     let q76 := clip b q3 k
     have q77 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 q76) q65 (@Cash.Proof.aj _ _ _ q68)
     let q78 := Cash.Proof.pre q76 1 Cash.Proof.eps
     let q79 := Cash.Proof.leaf ⟨1, 0, 0⟩ q78
     let q80 := Cash.Proof.pre (clip a q2 k) 1 Cash.Proof.eps
     let q81 := Cash.Proof.leaf ⟨1, 0, 0⟩ q80
     have q82 := @Cash.Proof.aj (Scale.R G) q8 (Cash.Proof.node q79 q60) (Cash.Proof.node q68 q81)
     have q83 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q8 q60 q79) (@Cash.Proof.ajs (Scale.R G) q8 q81 q68) q82
     have q84 := @Cash.Proof.cLeaf (Scale.R G) q8 q78 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q85 := @Cash.Proof.cLeaf (Scale.R G) q8 q55 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q86 := Cash.Proof.leaf ⟨0, 1, 0⟩ q78
     let q87 := Cash.Proof.leaf ⟨1, 0, 0⟩ q55
     have q88 := @Cash.Proof.both (Scale.R G) _ q79 q60 q86 q87 Cash.Proof.z Cash.Proof.z Cash.Proof.z q84 q85 (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z)
     have q89 := @Cash.Proof.cLeaf (Scale.R G) q8 q63 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q90 := @Cash.Proof.cLeaf (Scale.R G) q8 q80 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q91 := Cash.Proof.leaf ⟨1, 0, 0⟩ q63
     let q92 := Cash.Proof.leaf ⟨0, 1, 0⟩ q80
     have q93 := @Cash.Proof.both (Scale.R G) _ q68 q81 q91 q92 Cash.Proof.z Cash.Proof.z Cash.Proof.z q89 q90 (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z)
     have q94 := Cash.Proof.both _ _ _ _ _ _ _ q88 q93 (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z)
     have q95 := Cash.Proof.normNeg (d a q2 k + (q76 - q62)) _ _ (Cash.Proof.normAdd _ _ _ _ _ q75 q77 q83) q94
     have q96 := @Cash.Proof.right1 (Scale.R G) _ q86 q87 q60 Cash.Proof.z q86 q85 (@Cash.Proof.azr (Scale.R G) q8 q86)
     have q97 := @Cash.Proof.right0 (Scale.R G) _ q91 q92 q68 Cash.Proof.z q92 q89 (@Cash.Proof.azl (Scale.R G) q8 q92)
     let q98 := Cash.Proof.node q92 q70
     have q99 := @Cash.Proof.left0 (Scale.R G) _ q68 q70 (Cash.Proof.node q91 q92) q92 q98 q97 (@Cash.Proof.aj (Scale.R G) q8 q92 q70)
     have q100 := Cash.Proof.both _ _ _ _ _ _ _ q96 q99 (@Cash.Proof.aj (Scale.R G) q8 q86 q98)
     have q101 := Cash.Proof.normSub (d a U k + (clip b V k - q62)) _ _ _ _ q73 q95 q100
     have q102 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 (mark a U')) (@Cash.Proof.normAtom (Scale.R G) q8 (mark b V')) (@Cash.Proof.ajs _ _ _ _)
     have q103 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 q5) (@Cash.Proof.normAtom (Scale.R G) q8 q6) (@Cash.Proof.aj _ _ _ _)
     let q104 := Cash.Proof.pre q5 1 Cash.Proof.eps
     have q105 := @Cash.Proof.cLeaf (Scale.R G) q8 q104 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q106 := Cash.Proof.pre q6 1 Cash.Proof.eps
     have q107 := @Cash.Proof.cLeaf (Scale.R G) q8 q106 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q108 := Cash.Proof.both _ _ _ _ _ _ _ q105 q107 (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z)
     let q109 := Cash.Proof.pre (mark b V') 1 Cash.Proof.eps
     let q110 := Cash.Proof.leaf ⟨1, 0, 0⟩ q109
     let q111 := Cash.Proof.leaf ⟨0, 1, 0⟩ q104
     let q112 := Cash.Proof.pre (mark a U') 1 Cash.Proof.eps
     let q113 := Cash.Proof.leaf ⟨1, 0, 0⟩ q112
     let q114 := Cash.Proof.leaf ⟨0, 1, 0⟩ q106
     have q115 := @Cash.Proof.aj (Scale.R G) q8 (Cash.Proof.node q111 q110) (Cash.Proof.node q113 q114)
     have q116 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q8 q110 q111) (@Cash.Proof.aj (Scale.R G) q8 q113 q114) q115
     have q117 := Cash.Proof.normSub _ _ _ _ _ q102 (Cash.Proof.normNeg _ _ _ q103 q108) q116
     have q118 := @Cash.Proof.cLeaf (Scale.R G) q8 q104 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q119 := @Cash.Proof.cLeaf (Scale.R G) q8 q109 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q120 := Cash.Proof.both _ _ _ _ _ _ _ q118 q119 (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z)
     have q121 := @Cash.Proof.cLeaf (Scale.R G) q8 q112 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q122 := @Cash.Proof.cLeaf (Scale.R G) q8 q106 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q123 := Cash.Proof.both _ _ _ _ _ _ _ q121 q122 (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z)
     have q124 := Cash.Proof.both _ _ _ _ _ _ _ q120 q123 (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z)
     let q125 := Cash.Proof.leaf ⟨1, 0, 0⟩ q106
     let q126 := Cash.Proof.node q125 q59
     have q127 := @Cash.Proof.aj (Scale.R G) q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q112) q126
     have q128 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q8 q59 q125) q127
     let q129 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q112) q126
     have q130 := Cash.Proof.left1 _ _ _ _ _ q128 (@Cash.Proof.aj (Scale.R G) q8 q67 q129)
     let q131 := Cash.Proof.node q67 q129
     have q132 := Cash.Proof.left1 _ _ _ _ _ q130 (@Cash.Proof.aj (Scale.R G) q8 q92 q131)
     have q133 := @Cash.Proof.aj (Scale.R G) q8 q86 (Cash.Proof.leaf ⟨0, 1, 0⟩ q109)
     let q134 := Cash.Proof.leaf ⟨1, 0, 0⟩ q104
     let q135 := Cash.Proof.node q86 (Cash.Proof.leaf ⟨0, 1, 0⟩ q109)
     have q136 := Cash.Proof.right1 _ _ _ _ _ q133 (@Cash.Proof.aj (Scale.R G) q8 q134 q135)
     have q137 := @Cash.Proof.aj (Scale.R G) q8 (Cash.Proof.node q134 q135) (Cash.Proof.node q92 q131)
     have q138 := Cash.Proof.normSub q4 _ _ _ _ q101 (Cash.Proof.normNeg _ _ _ q117 q124) (Cash.Proof.both _ _ _ _ _ _ _ q136 q132 q137)
     have q140 := @Cash.Proof.cLeaf (Scale.R G) q8 q52 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q141 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 q9) q15 q51
     let q142 := Cash.Proof.leaf ⟨0, 1, 0⟩ q52
     have q143 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 (mark b V')) (Cash.Proof.normNeg _ _ _ q141 q140) (@Cash.Proof.ajs (Scale.R G) q8 q110 q142)
     have q144 := @Cash.Proof.cLeaf (Scale.R G) q8 q66 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q145 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 (clip b V k)) q144
     have q146 := @Cash.Proof.aj (Scale.R G) q8 (Cash.Proof.node q142 q110) (Cash.Proof.leaf ⟨0, 1, 0⟩ q66)
     have q147 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q143 q145 q146) (Best.clip hv)
     have q148 := @Cash.Proof.cLeaf (Scale.R G) q8 q109 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q149 := Cash.Proof.left1 _ _ _ _ _ q148 (@Cash.Proof.azr (Scale.R G) q8 q86)
     let q150 := Cash.Proof.node q142 q134
     have q151 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q8 q134 q142) q149 (@Cash.Proof.aj (Scale.R G) q8 q150 q86)
     have q152 := @Cash.Proof.left0 (Scale.R G) _ q67 q129 (Cash.Proof.leaf ⟨0, 1, 0⟩ q66) Cash.Proof.z q129 q144 (@Cash.Proof.azl (Scale.R G) q8 q129)
     have q153 := Cash.Proof.left1 _ _ _ _ _ q152 (@Cash.Proof.aj (Scale.R G) q8 q92 q129)
     let q154 := Cash.Proof.node q150 q86
     let q155 := Cash.Proof.node q92 q129
     have q156 := Cash.Proof.both _ _ _ _ _ _ _ q151 q153 (@Cash.Proof.aj (Scale.R G) q8 q154 q155)
     have q157 := @Cash.Proof.cLeaf (Scale.R G) q8 q46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q158 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q44 rfl
     let q159 := Cash.Proof.leaf ⟨1, 0, 0⟩ q46
     have q160 := @Cash.Proof.normMul (Scale.R G) _ q9 q18 q11 (Cash.Proof.leaf ⟨1, 0, 0⟩ q20) q159 (@Cash.Proof.normAtom (Scale.R G) q8 q9) (@Cash.Proof.normAtom (Scale.R G) q8 q18) q158
     have q161 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 q6) (Cash.Proof.normNeg _ _ _ q160 q157) (@Cash.Proof.ajs (Scale.R G) q8 q125 q47)
     have q162 := @Cash.Proof.cLeaf (Scale.R G) q8 q46 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q163 := @Cash.Proof.both (Scale.R G) _ q47 q125 q159 q114 Cash.Proof.z Cash.Proof.z Cash.Proof.z q162 q107 (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z)
     have q164 := @Cash.Proof.normNeg (Scale.R G) _ (q6 - q9 * q18) (Cash.Proof.node q47 q125) (Cash.Proof.node q159 q114) q161 q163
     have q165 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 q76) q164 (@Cash.Proof.aj _ _ q79 _)
     have q166 := @le_clip _ _ _ κH H t W Y Y' b qi1 q3 (Hom.pass f U' V') k
     have q167 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q165 q166
     have q168 := @Cash.Proof.cLeaf (Scale.R G) q8 q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q169 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q35 rfl
     let q170 := Cash.Proof.leaf ⟨1, 0, 0⟩ q39
     have q171 := @Cash.Proof.normMul (Scale.R G) _ q9 q17 q11 (Cash.Proof.leaf ⟨1, 0, 0⟩ q22) q170 (@Cash.Proof.normAtom (Scale.R G) q8 q9) (@Cash.Proof.normAtom (Scale.R G) q8 q17) q169
     have q172 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 q5) (Cash.Proof.normNeg _ _ _ q171 q168) (@Cash.Proof.aj (Scale.R G) q8 q134 q40)
     have q173 := @Cash.Proof.cLeaf (Scale.R G) q8 q39 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q174 := @Cash.Proof.both (Scale.R G) _ q134 q40 q111 q170 Cash.Proof.z Cash.Proof.z Cash.Proof.z q105 q173 (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z)
     have q175 := @Cash.Proof.normNeg (Scale.R G) _ (q5 - q9 * q17) (Cash.Proof.node q134 q40) (Cash.Proof.node q111 q170) q172 q174
     have q176 := Cash.Proof.normSub _ _ _ _ _ q74 q175 (@Cash.Proof.right1 _ _ q111 q170 q81 _ _ (@Cash.Proof.aj _ _ q81 q170) (@Cash.Proof.aj _ _ q111 _))
     have q177 := @le_clip _ _ _ κH H t W X X' a qi1 q2 (Hom.stop f U' V') k
     have q178 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q176 q177
     have q179 := @Cash.Proof.cLeaf (Scale.R G) q8 q41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q180 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 q9) q14 q38
     let q181 := Cash.Proof.leaf ⟨0, 1, 0⟩ q41
     have q182 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 (mark a U')) (Cash.Proof.normNeg _ _ _ q180 q179) (@Cash.Proof.aj (Scale.R G) q8 q113 q181)
     have q183 := @Cash.Proof.cLeaf (Scale.R G) q8 q58 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q184 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 (clip a U k)) q183
     let q185 := Cash.Proof.leaf ⟨0, 1, 0⟩ q58
     let q186 := Cash.Proof.node q113 q185
     have q187 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q8 q113 q185) (@Cash.Proof.aj (Scale.R G) q8 q186 q181)
     have q188 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q182 q184 q187) (Best.clip hu)
     let q189 := Cash.Proof.node q170 q181
     have q190 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q8 q170 q181) (@Cash.Proof.aj (Scale.R G) q8 q186 q189)
     let q191 := Cash.Proof.node q186 q189
     have q192 := Cash.Proof.left1 _ _ _ _ _ q190 (@Cash.Proof.aj (Scale.R G) q8 q81 q191)
     have q193 := @Cash.Proof.aj (Scale.R G) q8 q111 (Cash.Proof.node q81 q191)
     have q194 := Cash.Proof.hadd _ _ _ _ _ q178 q188 (Cash.Proof.left1 _ _ _ _ _ q192 q193)
     let q195 := Cash.Proof.node q114 q185
     have q196 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q8 q114 q185) (@Cash.Proof.aj (Scale.R G) q8 q113 q195)
     let q197 := Cash.Proof.node q113 q195
     have q198 := Cash.Proof.right0 _ _ _ _ _ q196 (@Cash.Proof.aj (Scale.R G) q8 q197 q189)
     let q199 := Cash.Proof.node q159 q81
     let q200 := Cash.Proof.node q197 q189
     have q201 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q8 q159 q81) q198 (@Cash.Proof.aj (Scale.R G) q8 q199 q200)
     let q202 := Cash.Proof.node q111 q79
     let q203 := Cash.Proof.node q199 q200
     have q204 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q8 q79 q111) q201 (@Cash.Proof.aj (Scale.R G) q8 q202 q203)
     have q205 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q167 q194 q204
     have q206 := @Cash.Proof.left1 (Scale.R G) _ q142 q134 q111 Cash.Proof.z q142 q105 (@Cash.Proof.azr (Scale.R G) q8 q142)
     have q207 := @Cash.Proof.cLeaf (Scale.R G) q8 q78 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q208 := @Cash.Proof.both (Scale.R G) _ q150 q86 q111 q79 q142 Cash.Proof.z q142 q206 q207 (@Cash.Proof.azr (Scale.R G) q8 q142)
     have q209 := @Cash.Proof.cLeaf (Scale.R G) q8 q80 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q210 := @Cash.Proof.right1 (Scale.R G) _ q159 q81 q92 Cash.Proof.z q159 q209 (@Cash.Proof.azr (Scale.R G) q8 q159)
     have q211 := @Cash.Proof.cLeaf (Scale.R G) q8 q112 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q212 := Cash.Proof.both _ _ _ _ _ _ _ q107 q183 (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z)
     have q213 := Cash.Proof.both _ _ _ _ _ _ _ q211 q212 (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z)
     have q214 := Cash.Proof.right0 _ _ _ _ _ q213 (@Cash.Proof.azl (Scale.R G) q8 q189)
     let q215 := Cash.Proof.node q159 q189
     have q216 := @Cash.Proof.both (Scale.R G) _ q92 q129 q199 q200 q159 q189 q215 q210 q214 (@Cash.Proof.aj (Scale.R G) q8 q159 q189)
     have q217 := @Cash.Proof.both (Scale.R G) _ q154 q155 q202 q203 q142 q215 (Cash.Proof.node q142 q215) q208 q216 (@Cash.Proof.aj (Scale.R G) q8 q142 q215)
     have q220 := fun (q1 : ¬q4 ≤ mark a U' + mark b V' - (q5 + q6)) => have q139 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q138 (@Cash.Proof.negLE _ _ q4 _ q1) :);
       have q218 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hadd _ _ _ _ _ q139 q147 q156) q205 q217 :); have q219 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q54 q218
       (@Cash.Proof.both _ _ _ _ q142 q215 _ _ _ q140 (@Cash.Proof.both _ _ q47 q48 q159 q189 _ _ _ q162 (@Cash.Proof.both _ _ q40 q42 q170 q181 _ _ _ q173 q179 (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z)) (@Cash.Proof.azl
       (Scale.R G) q8 Cash.Proof.z)) (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z)) :); (Cash.Proof.hfalse q219 :)
     exact Classical.byContradiction q220)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := Scale.R.val (rebate a b f U' V')
   let q3 := Scale.R.val (d a U k) + Scale.R.val (d b V k) + q2
   let q4 := Scale.R.val (d a (Hom.stop f U V) k) + Scale.R.val (d b (Hom.pass f U V) k)
   have q5 := @Best.affordable _ _ _ _ _ _ _ _ _ _ qi1 (@Graded.toSound _ _ _ _ _ _ _ qi2) _ _ _ hu
   have q6 := @Best.affordable _ _ _ _ _ _ _ _ _ _ qi1 (@Graded.toSound _ _ _ _ _ _ _ qi2) _ _ _ hv
   have q7 := @Graded.grade_mark _ _ _ _ _ _ _ qi2 _ _ _ _ _ _ _ _ hf _ _ q5 q6
   have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
   let q10 := Tropic.Step.one q9
   let q11 := max (Scale.R.val (mark a U') + Scale.R.val (mark b V') + q2 - (Scale.R.val (mark a (Hom.stop f U' V')) + Scale.R.val (mark b (Hom.pass f U' V')))) 0
   have q12 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v t.h) q10 q11) (@Iff.refl _) q7
   let q14 := q3 - q4
   let q15 := max q14 0
   let q16 := Tropic.Step.zero q9
   let q17 := Tropic.Op.sub q9 q15 q16
   let q18 := d a (Hom.stop f U V) k + d b (Hom.pass f U V) k
   let q19 := mark a (Hom.stop f U' V') + mark b (Hom.pass f U' V')
   let q20 := Tropic.Op.sub q9 (Scale.R.val (d a U k + d b V k) - Scale.R.val q18) (Scale.R.val (mark a U' + mark b V') - Scale.R.val q19)
   let q21 : (Tropic.Basis q9) := { base := 37, env := Tropic.fork q9 8 (Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q11) fun h => q10) (Tropic.fork q9 2 (fun h => q15) fun h => q17)) (Tropic.fork q9 5 (Tropic.fork q9 4
                                      (fun h => Scale.R.val (d a U k) + Scale.R.val (d b V k)) fun h => q2) (Tropic.fork q9 6 (fun h => q3) (Tropic.fork q9 7 (fun h => q14) fun h => q4)))) (Tropic.fork q9 13 (Tropic.fork q9 10
     (Tropic.fork q9 9 (fun h => Tropic.Op.sub q9 q15 q14) fun h => q16) (Tropic.fork q9 11 (fun h => Scale.R.val (d a U k + d b V k) - Scale.R.val q18) (Tropic.fork q9 12 (fun h => Scale.R.val (mark a U' + mark b V') - Scale.R.val q19)
     fun h => Scale.R.val (mark a (Hom.stop f U' V')) + Scale.R.val (mark b (Hom.pass f U' V'))))) (Tropic.fork q9 15 (Tropic.fork q9 14 (fun h => Scale.R.val (mark a U') + Scale.R.val (mark b V')) fun h => q20) (Tropic.fork q9 16 (fun h =>
     Scale.R.val (mark a U') + Scale.R.val (mark b V') + q2) (Tropic.fork q9 17 (fun h => Scale.R.val (mark a U') + Scale.R.val (mark b V') + q2 - (Scale.R.val (mark a (Hom.stop f U' V')) + Scale.R.val (mark b (Hom.pass f U' V')))) fun h =>
     Tropic.Op.sub q9 q11 (Scale.R.val (mark a U') + Scale.R.val (mark b V') + q2 - (Scale.R.val (mark a (Hom.stop f U' V')) + Scale.R.val (mark b (Hom.pass f U' V')))))))) }
   have q22 := Tropic.spot_intro q9 q21 4 (Scale.R.val (d a U k) + Scale.R.val (d b V k)) 37 rfl rfl
   have q23 := Tropic.Lin.radd _ _ _ _ q22 _ _ (Tropic.spot_intro q9 q21 5 q2 37 rfl rfl) _ _ (Tropic.spot_intro q9 q21 6 q3 37 rfl rfl) (@Eq.refl (Hy ℝ) q3)
   have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q21 7 q14 37 rfl rfl) _ _ (Tropic.spot_intro q9 q21 8 q4 37 rfl rfl) _ _ (Tropic.spot_intro q9 q21 6 q3 37 rfl rfl) (Tropic.Op.subRow q9 q3 q4)
   have q25 := Tropic.Lin.rzPlus _ _ _ q23 _ (Tropic.Lin.rzNeg _ _ _ q24)
   have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q21 _ (@Tropic.Lin.radd q9 q21 q17 _ (@Tropic.spot_intro q9 q21 3 q17 37 rfl rfl) q16 _ (@Tropic.spot_intro q9 q21 10 q16 37 rfl rfl) q15 _
     (@Tropic.spot_intro q9 q21 2 q15 37 rfl rfl) (@Tropic.Op.subRow q9 q15 q16))) _ (@Tropic.Lin.radd q9 q21 _ _ (@Tropic.spot_intro q9 q21 11 _ 37 rfl rfl) q4 _ (Tropic.spot_intro q9 q21 8 q4 37 rfl rfl) _ _ q22
     (@Tropic.Op.subRow q9 _ q4))
   have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q21 _ _ (@Tropic.spot_intro q9 q21 9 _ 37 rfl rfl) q14 _ (Tropic.spot_intro q9 q21 7 q14 37 rfl rfl) q15 _ (@Tropic.spot_intro q9 q21 2 q15 37 rfl rfl)
     (@Tropic.Op.subRow q9 q15 q14)) _ q26
   have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q21 _ (@Tropic.Lin.radd q9 q21 _ _ (@Tropic.spot_intro q9 q21 12 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q9 q21 13 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q9 q21 14 _ 37 rfl rfl)
     (@Tropic.Op.subRow q9 _ _))) _ (@Tropic.Lin.radd q9 q21 q20 _ (@Tropic.spot_intro q9 q21 15 q20 37 rfl rfl) _ _ (@Tropic.spot_intro q9 q21 12 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q9 q21 11 _ 37 rfl rfl) (@Tropic.Op.subRow q9 _ _))
   have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q21 _ _ (@Tropic.spot_intro q9 q21 17 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q9 q21 13 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q9 q21 16 _ 37 rfl rfl) (@Tropic.Op.subRow q9 _ _)) _
     (@Tropic.Lin.rzNeg q9 q21 _ (@Tropic.Lin.radd q9 q21 _ _ (@Tropic.spot_intro q9 q21 18 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q9 q21 17 _ 37 rfl rfl) q11 _ (@Tropic.spot_intro q9 q21 0 q11 37 rfl rfl) (@Tropic.Op.subRow q9 q11 _)))
   have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q21 _ (@Tropic.Lin.radd q9 q21 _ _ (@Tropic.spot_intro q9 q21 14 _ 37 rfl rfl) q2 _ (Tropic.spot_intro q9 q21 5 q2 37 rfl rfl) _ _
     (@Tropic.spot_intro q9 q21 16 _ 37 rfl rfl) rfl)) _ q29
   have q31 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q25 _ q27) _ (Tropic.Lin.rzPlus _ _ _ q28 _ q30)
   have q32 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q16)
   have q33 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q9 q21 10 q16 37 rfl rfl) q32
   let q36 := Tropic.Step.two q9
   have q37 := Tropic.Lin.ofZero _ _ false q15 _ (@Tropic.Lin.rzNeg q9 q21 _ (@Tropic.Lin.radd q9 q21 q17 _ (@Tropic.spot_intro q9 q21 3 q17 37 rfl rfl) q16 _ (Tropic.spot_intro q9 q21 10 q16 37 rfl rfl) q15 _
     (Tropic.spot_intro q9 q21 2 q15 37 rfl rfl) (@Tropic.Op.subRow q9 q15 q16)))
   have q38 := Tropic.Lin.ofGood _ _ false q15 false _ _ (Tropic.spot_intro q9 q21 10 q16 37 rfl rfl) rfl
   have q52 := @Iff.mp (Scale.R.val (d a U k + d b V k - q18) ≤ Scale.R.val (mark a U' + mark b V' - q19)) (Tropic.Good q9 true true q20) (@Tropic.Op.leSub q9 _ _) (@Iff.mp _ _ (@RTrop.le G _ _) h)
   have q53 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q9 q21 15 q20 37 rfl rfl) q52
   have q55 := Tropic.Lin.ofGood _ _ true q17 false _ _ (@Tropic.spot_intro q9 q21 18 _ 37 rfl rfl) (@Tropic.Op.maxX q9 _ q16)
   have q68 := Tropic.checked q9 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 3))))))) 37 rfl rfl
   have q70 := fun (q1 : ¬AlmostLE (Scale.v t.h) q3 q4) => have q42 := (fun (q41 : ¬Tropic.Cmp q9 (Scale.v t.h) q10 q15) => q1 (@Iff.mpr _ _ (@Iff.refl _) q41) :); have q43 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q42)
     (Tropic.Step.cmp_z _ _ _ _ q12) :); have q45 := (fun (q35 : ¬Tropic.Cmp q9 q36 q15 q17) => have q39 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q21 3 q17 37 rfl rfl) q35 :); have q40 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 37 10)) q38 (Tropic.Pack.spot (Nat.pow 37 3)) q39 :); (Tropic.Lin.finish q9 q21 false q15 false (Tropic.Pack.spot (Nat.pow 37 2)) (Tropic.spot_intro q9 q21 2 q15 37 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 3)) (Tropic.Pack.spot (Nat.pow 37 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 10))
     (Tropic.Pack.spot (Nat.pow 37 3)))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q40) 0 (@Tropic.checked q9 q21 _ 37 rfl rfl) q43 :) :); have q47 := (fun (q34 : ¬Tropic.Good q9 false false (Tropic.Op.sub q9 q15 q14)) =>
     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q45) q43 (Tropic.Op.maxComp q9 q14 q16 q34) :); have q48 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q47) :); have q49 := (Tropic.Lin.ofGood _ _ _ q17 _ _ _
     (@Tropic.spot_intro q9 q21 9 _ 37 rfl rfl) q48 :); have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 10)) q33 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 9))) q49 :); have q51 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q17 _ q31) _ q50 :); have q61 := (fun (q58 : Tropic.Good q9 true true q17) => have q59 := (Tropic.Step.sign_zero _ q17 (Tropic.Op.maxY q9 q14 q16) q58 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q45) q43 q59 :) :); have q63 := (fun (q13 : ¬Tropic.Promo q9 true q17 q11) => have q54 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q21 0 q11 37 rfl rfl) q13 :);
     have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0))) q54 (Tropic.Pack.spot (Nat.pow 37 18)) q55 :); have q57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 37 15))) q53 _ q56 :); (Tropic.Lin.finish q9 q21 true q17 true (Tropic.Pack.spot (Nat.pow 37 3)) (@Tropic.spot_intro q9 _ 3 q17 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 4)) (Tropic.Pack.spot (Nat.pow 37 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.Pack.spot (Nat.pow 37 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 9)) (Tropic.Pack.spot
     (Nat.pow 37 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 3)) (Tropic.Pack.spot (Nat.pow 37 10))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 11)) (Tropic.Pack.spot (Nat.pow 37 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4))))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 12)) (Tropic.Pack.spot (Nat.pow 37 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 37 15)) (Tropic.Pack.spot (Nat.pow 37 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 14)) (Tropic.Pack.spot
     (Nat.pow 37 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 16))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 17)) (Tropic.Pack.spot (Nat.pow 37 13))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 37 16)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 18)) (Tropic.Pack.spot (Nat.pow 37 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0))))))))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 37 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0)))
     (Tropic.Pack.spot (Nat.pow 37 18))))) (Tropic.Lin.plus _ _ _ _ _ q51 _ q57) 0 (@Tropic.checked q9 q21 _ 37 rfl rfl) q61 :) :); have q64 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q63) :);
     have q65 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q45) q43 :); have q66 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q21 1 q10 37 rfl rfl) _ _ (Tropic.spot_intro q9 q21 2 q15 37 rfl rfl)
     (Classical.byContradiction q42) (Tropic.Step.cmp_z _ _ _ _ q12) (Tropic.Mag.rootMark q9 (Scale.v t.h)) :); have q67 := (Tropic.Mag.plus _ _ _ _ q66 _ (@Tropic.Mag.plus q9 q21 _ _ (@Tropic.Mag.weak q9 q21 _ q36 q15 _
     (Tropic.spot_intro q9 q21 2 q15 37 rfl rfl) q17 _ (Tropic.spot_intro q9 q21 3 q17 37 rfl rfl) (Classical.byContradiction q45) q43 (@Tropic.Mag.twoMark q9 _)) _ (@Tropic.Mag.weak q9 q21 _ q36 q17 _
     (Tropic.spot_intro q9 q21 3 q17 37 rfl rfl) q11 _ (Tropic.spot_intro q9 q21 0 q11 37 rfl rfl) q64 q65 (@Tropic.Mag.twoMark q9 _))) :); have q69 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q21 0 q11 37 rfl rfl) _ _
     (Tropic.spot_intro q9 q21 1 q10 37 rfl rfl) q12 (Tropic.Step.cmp_link _ q36 _ _ q64 q65) _ q67 q68 :); (Tropic.Mag.finish _ _ q69 :)
   exact Classical.byContradiction q70)

theorem grade (hf : a.Arrow b f f') (U : X.Sub) (V : Y.Sub)
    (k : t.Speed := t.fast) :
    a.d U k + b.d V k ≤ₐ[t.h.v] a.d (f.stop U V) k + b.d (f.pass U V) k := by
  obtain ⟨U',hu⟩ := a.best U k
  obtain ⟨V',hv⟩ := b.best V k
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := Scale.R.val (d a U k) + Scale.R.val (d b V k)
   let q3 := Scale.R.val (d a (Hom.stop f U V) k) + Scale.R.val (d b (Hom.pass f U V) k)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Step.zero q5
   let q7 := Scale.R.val (rebate a b f U' V')
   let q8 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q7
   let q9 := q2 - q3
   let q10 := max q9 0
   let q11 := Tropic.Op.sub q5 q10 q6
   let q12 := Tropic.Step.one q5
   let q13 : (Tropic.Basis q5) := { base := 29, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q8) (Tropic.fork q5 1 (fun h => q7) fun h => q6)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q9) fun h => q3)
                                      (Tropic.fork q5 5 (fun h => q2) fun h => Tropic.Op.sub q5 q10 q9))) (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h => q10) (Tropic.fork q5 8 (fun h => q11) fun h => q2 + q7)) (Tropic.fork q5 11
     (Tropic.fork q5 10 (fun h => q2 + q7 - q3) fun h => Tropic.Op.sub q5 (max (q2 + q7 - q3) 0) (q2 + q7 - q3)) (Tropic.fork q5 12 (fun h => max (q2 + q7 - q3) 0) fun h => q12))) }
   have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q13 0 q8 29 rfl rfl) _ _ (Tropic.spot_intro q5 q13 1 q7 29 rfl rfl) _ _ (Tropic.spot_intro q5 q13 2 q6 29 rfl rfl) (Tropic.Op.subRow q5 q6 q7)
   have q15 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzNeg _ _ _ q14)
   have q16 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) q6)
   have q17 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q5 q13 2 q6 29 rfl rfl) q16
   have q18 := @rebate_nonneg G κC C κH H t W X Y X' Y' a b f U' V'
   have q19 := @Iff.mp _ (Tropic.Good q5 true false q7) (@RTrop.le G 0 (rebate a b f U' V')) q18
   have q20 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q5 q13 1 q7 29 rfl rfl) q19
   have q21 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))) q17 (Tropic.Pack.spot (Nat.pow 29 1)) q20
   have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 6 _ 29 rfl rfl) q9 _ (@Tropic.spot_intro q5 q13 3 q9 29 rfl rfl) q10 _ (@Tropic.spot_intro q5 q13 7 q10 29 rfl rfl)
     (@Tropic.Op.subRow q5 q10 q9)) _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 q11 _ (Tropic.spot_intro q5 q13 8 q11 29 rfl rfl) q6 _ (Tropic.spot_intro q5 q13 2 q6 29 rfl rfl) q10 _ (@Tropic.spot_intro q5 q13 7 q10 29 rfl rfl)
     (@Tropic.Op.subRow q5 q10 q6)))
   have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 q9 _ (@Tropic.spot_intro q5 q13 3 q9 29 rfl rfl) q3 _ (@Tropic.spot_intro q5 q13 4 q3 29 rfl rfl) q2 _ (@Tropic.spot_intro q5 q13 5 q2 29 rfl rfl)
     (@Tropic.Op.subRow q5 q2 q3))) _ q23
   have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 q2 _ (@Tropic.spot_intro q5 q13 5 q2 29 rfl rfl) q7 _ (Tropic.spot_intro q5 q13 1 q7 29 rfl rfl) _ _
     (@Tropic.spot_intro q5 q13 9 _ 29 rfl rfl) rfl)) _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 10 _ 29 rfl rfl) q3 _ (@Tropic.spot_intro q5 q13 4 q3 29 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 9 _ 29 rfl rfl)
     (@Tropic.Op.subRow q5 _ q3))
   have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 11 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 10 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 12 _ 29 rfl rfl)
     (@Tropic.Op.subRow q5 _ _))) _ q14
   have q27 := Tropic.Lin.rzPlus _ _ _ q24 _ (Tropic.Lin.rzPlus _ _ _ q25 _ q26)
   have q28 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q6)
   have q29 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q5 q13 2 q6 29 rfl rfl) q28
   have q30 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 2)) q29 2
   have q33 := Tropic.Lin.ofZero _ _ false q10 _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 q11 _ (Tropic.spot_intro q5 q13 8 q11 29 rfl rfl) q6 _ (Tropic.spot_intro q5 q13 2 q6 29 rfl rfl) q10 _
     (Tropic.spot_intro q5 q13 7 q10 29 rfl rfl) (@Tropic.Op.subRow q5 q10 q6)))
   have q34 := Tropic.Lin.ofGood _ _ false q10 false _ _ (Tropic.spot_intro q5 q13 2 q6 29 rfl rfl) rfl
   have q55 := Tropic.Lin.ofGood _ _ true q11 false _ _ (@Tropic.spot_intro q5 q13 11 _ 29 rfl rfl) (@Tropic.Op.maxX q5 _ q6)
   have q66 := fun (q1 : ¬AlmostLE (Scale.v t.h) q2 q3) => have q38 := (fun (q37 : ¬Tropic.Cmp q5 (Scale.v t.h) q12 q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q37) :); have q39 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38)
     (@Tropic.Step.cmp_z q5 _ q12 _ (@Iff.mp _ _ (@Iff.refl _) (@grade_best G κC C κH H t W X Y X' Y' a b qi1 qi2 f f' hf U U' V V' k hu hv))) :); have q41 := (fun (q32 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q10 q11) =>
     have q35 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q13 8 q11 29 rfl rfl) q32 :); have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 2)) q34 (Tropic.Pack.spot (Nat.pow 29 8)) q35 :);
     (Tropic.Lin.finish q5 q13 false q10 false (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.spot_intro q5 q13 7 q10 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8))
     (Tropic.Pack.spot (Nat.pow 29 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.Pack.spot (Nat.pow 29 8)))) (Tropic.Lin.plus _ _ _ _ _ q33 _ q36) 0
     (@Tropic.checked q5 q13 _ 29 rfl rfl) q39 :) :); have q43 := (fun (q31 : ¬Tropic.Good q5 false false (Tropic.Op.sub q5 q10 q9)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) q39 (Tropic.Op.maxComp q5 q9 q6 q31) :);
     have q44 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q43) :); have q45 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _ (@Tropic.spot_intro q5 q13 6 _ 29 rfl rfl) q44 :); have q46 := (Tropic.Lin.plus _ _ _ _ _ q30
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))) q45 :); have q47 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q27) _ q46 :); have q49 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q13 13 q12 29 rfl rfl) _ _ (Tropic.spot_intro q5 q13 7 q10 29 rfl rfl) (Classical.byContradiction q38) (@Tropic.Step.cmp_z q5 _ q12 _ (@Iff.mp _ _ (@Iff.refl _)
     (@grade_best G κC C κH H t W X Y X' Y' a b qi1 qi2 f f' hf U U' V V' k hu hv))) (Tropic.Mag.rootMark q5 (Scale.v t.h)) :); have q52 := (fun (q48 : Tropic.Promo q5 true q11 (max (q2 + q7 - q3) 0)) =>
     have q50 := (Tropic.Mag.plus _ _ _ _ q49 _ (@Tropic.Mag.plus q5 q13 _ _ (@Tropic.Mag.weak q5 q13 _ _ q10 _ (Tropic.spot_intro q5 q13 7 q10 29 rfl rfl) q11 _ (Tropic.spot_intro q5 q13 8 q11 29 rfl rfl)
     (Classical.byContradiction q41) q39 (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q13 _ _ q11 _ (Tropic.spot_intro q5 q13 8 q11 29 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 12 _ 29 rfl rfl) (@Tropic.Step.promo_cmp q5 q11 _ _ q48)
     (@Tropic.Step.cmp_link q5 _ q10 q11 (Classical.byContradiction q41) q39) (@Tropic.Mag.twoMark q5 _))) :); have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 q13 12 _ 29 rfl rfl) _ _
     (Tropic.spot_intro q5 q13 13 q12 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@grade_best G κC C κH H t W X Y X' Y' a b qi1 qi2 f f' hf U U' V V' k hu hv)) (@Tropic.Step.cmp_link q5 _ q11 _ (@Tropic.Step.promo_cmp q5 q11 _ _ q48)
     (@Tropic.Step.cmp_link q5 _ q10 q11 (Classical.byContradiction q41) q39)) _ q50 (@Tropic.checked q5 q13 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q51 :) :); have q53 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (@Tropic.spot_intro q5 q13 12 _ 29 rfl rfl) q52 :); have q61 := (fun (q58 : Tropic.Good q5 true true q11) => have q59 := (Tropic.Step.sign_zero _ q11 (Tropic.Op.maxY q5 q9 q6) q58 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q41) q39 q59 :) :); have q63 := (fun (q22 : ¬Tropic.Promo q5 true q11 q8) => have q54 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q13 0 q8 29 rfl rfl) q22 :);
     have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 11)) q55 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))) q54 :); have q57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 12))) q53 _ q56 :); (Tropic.Lin.finish q5 q13 true q11 true (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.spot_intro q5 q13 8 q11 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.Pack.spot (Nat.pow 29 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot
     (Nat.pow 29 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 1)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 2)) 2) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))))))
     (Tropic.Lin.plus _ _ _ _ _ q47 _ q57) 0 (@Tropic.checked q5 q13 _ 29 rfl rfl) q61 :) :); have q64 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q63) :);
     (Tropic.Lin.finish q5 q13 true q8 true (Tropic.Pack.spot (Nat.pow 29 0)) (@Tropic.spot_intro _ _ 0 _ 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0))
        (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))) (Tropic.Pack.spot (Nat.pow 29 1))))
        (Tropic.Lin.plus _ _ _ _ _ q15 _ q21) 0 (@Tropic.checked q5 q13 _ 29 rfl rfl) q64 :)
   exact Classical.byContradiction q66)

theorem grade_rebate (hf : a.Arrow b f f') (U : X.Sub) (V : Y.Sub)
    (uu : t.r.Mod (a.d U)) (vv : t.r.Mod (b.d V)) :
    a.d U + b.d V + a.rebate b f U V ≤ₐ[t.r.v]
      a.d (f.stop U V) + b.d (f.pass U V) := by
  obtain ⟨U',hu⟩ := a.best U t.fast
  obtain ⟨V',hv⟩ := b.best V t.fast
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := Scale.v t.r
   let q3 := Scale.R.val (d a U) + Scale.R.val (d b V)
   let q4 := q3 + Scale.R.val (rebate a b f U V)
   let q5 := Scale.R.val (d a (Hom.stop f U V)) + Scale.R.val (d b (Hom.pass f U V))
   let q6 : (Hy ℝ) := hnatCast (HFinset.card t.pays)
   have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
   let q10 := Tropic.Step.one q9
   let q12 := Tropic.Step.zero q9
   have q14 := fun (q11 : Tropic.Good q9 false false t.bar) => @Iff.mp (0 < t.bar) (¬Tropic.Good q9 true true t.bar) (Tropic.Op.ltNot q9 q12 t.bar) (And.left (@Roof.bar_bounds G t)) (Tropic.Step.of_zero q9 t.bar true q11)
   have q15 := Tropic.Step.cmp_link q9 q2 t.bar q10 (And.right (@Roof.bar_bounds G t)) q14
   let q16 := Scale.R.val (Scale.res G q6)
   let q17 := q6 - q16
   let q18 := q4 - q5
   let q19 := max q18 0
   let q20 := Scale.R.val (Scale.res G t.bar)
   let q21 := Scale.res G t.bar * (Sub.delta U U' + Sub.delta V V')
   let q22 := q16 * Scale.R.val q21
   let q23 := Tropic.Op.sub q9 q19 q12
   let q24 := Scale.R.val (Sub.delta U U') + Scale.R.val (Sub.delta V V')
   let q25 := t.bar - q20
   let q26 : (Tropic.Basis q9) := { base := 35, env := Tropic.fork q9 15 (Tropic.fork q9 7 (Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q17) fun h => q10) (Tropic.fork q9 2 (fun h => q19) fun h => q16)) (Tropic.fork q9 5
                                      (Tropic.fork q9 4 (fun h => q20 * Scale.R.val (Sub.delta U U' + Sub.delta V V')) fun h => q22) (Tropic.fork q9 6 (fun h => q23) fun h => Scale.v t.h))) (Tropic.fork q9 11 (Tropic.fork q9 9
                                      (Tropic.fork q9 8 (fun h => Tropic.Step.cost q9 (Scale.v t.h)) fun h => Scale.v G) (Tropic.fork q9 10 (fun h => Tropic.Step.cost q9 (Scale.v G)) fun h => q6)) (Tropic.fork q9 13 (Tropic.fork q9 12
                                      (fun h => q3) fun h => Scale.R.val (rebate a b f U V)) (Tropic.fork q9 14 (fun h => q4) fun h => q18)))) (Tropic.fork q9 23 (Tropic.fork q9 19 (Tropic.fork q9 17 (Tropic.fork q9 16 (fun h => q5)
     fun h => Tropic.Op.sub q9 q19 q18) (Tropic.fork q9 18 (fun h => q12) fun h => Scale.R.val (rebate a b f U' V'))) (Tropic.fork q9 21 (Tropic.fork q9 20 (fun h => q3 + Scale.R.val (rebate a b f U' V')) fun h => q3 + Scale.R.val
     (rebate a b f U' V') - q5) (Tropic.fork q9 22 (fun h => Tropic.Op.sub q9 (max (q3 + Scale.R.val (rebate a b f U' V') - q5) 0) (q3 + Scale.R.val (rebate a b f U' V') - q5)) fun h => max (q3 + Scale.R.val (rebate a b f U' V') - q5) 0)))
     (Tropic.fork q9 27 (Tropic.fork q9 25 (Tropic.fork q9 24 (fun h => Scale.R.val (rebate a b f U V) - Scale.R.val (rebate a b f U' V')) fun h => Tropic.Op.sub q9 (Scale.R.val (rebate a b f U V) - Scale.R.val (rebate a b f U' V')) q22)
     (Tropic.fork q9 26 (fun h => Scale.R.val (Sub.delta U U')) fun h => q20)) (Tropic.fork q9 29 (Tropic.fork q9 28 (fun h => q24) fun h => t.bar) (Tropic.fork q9 30 (fun h => q25) fun h => Scale.R.val (Sub.delta V V'))))) }
   let q27 := Tropic.Mag.join q9 (Tropic.Mag.join q9 (Scale.v G) q2) (Scale.v t.h)
   have q28 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q9 q27)
   have q31 := Tropic.spot_intro q9 q26 7 (Scale.v t.h) 35 rfl rfl
   have q32 := @Iff.mp _ (¬Tropic.Cmp q9 q2 (Scale.v t.h) q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Roof.gaps_h G t)))
   have q33 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q9 q26 1 q10 35 rfl rfl)
   have q34 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q27 _ q33) _ (@Tropic.Mag.plus q9 q26 q27 _ (@Tropic.Mag.marked q9 q26 q27 _ _ (@Tropic.spot_intro q9 q26 8 _ 35 rfl rfl) (@Tropic.Mag.rightMark q9 q27 _ _
     (Tropic.Mag.rootMark q9 q27))) _ (@Tropic.Mag.weak q9 q26 q27 _ _ _ q31 _ _ (@Tropic.spot_intro q9 q26 8 _ 35 rfl rfl) (@Tropic.Step.cost_lb q9 _) (@Tropic.Step.cmp_z q9 q2 _ q10 q32) (@Tropic.Mag.twoMark q9 q27)))
   have q35 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q26 1 q10 35 rfl rfl) _ _ q31 q32 q15 _ q34 (@Tropic.checked q9 q26 _ 35 rfl rfl)
   have q36 := Tropic.spot_intro q9 q26 9 (Scale.v G) 35 rfl rfl
   have q37 := Tropic.spot_intro q9 q26 10 (Tropic.Step.cost q9 (Scale.v G)) 35 rfl rfl
   have q38 := Tropic.Mag.marked _ _ _ _ _ q37 (Tropic.Mag.leftMark _ _ _ _ q28)
   have q39 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v t.h) (Scale.v G) q10) (Iff.refl (¬Grow (Scale.v t.h) (Scale.v G) 1)) (@And.left _ _ (@Roof.gaps_h G t))
   let q40 := Tropic.Step.two q9
   have q41 := Tropic.Mag.weak _ _ _ q40 _ _ q36 _ _ q37 (Tropic.Step.cost_lb q9 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q39) (Tropic.Mag.twoMark q9 q27)
   have q42 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q27 _ q33) _ (Tropic.Mag.plus _ _ _ _ q38 _ q41)
   have q43 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q26 1 q10 35 rfl rfl) _ _ q36 (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@Roof.gaps_h G t))) q15 _ q42 (@Tropic.checked q9 q26 _ 35 rfl rfl)
   have q45 := fun (q7 : ¬Tropic.Cmp q9 (Scale.v G) q6 q10) => have q29 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q26 11 q6 35 rfl rfl) _ _ (Tropic.spot_intro q9 q26 1 q10 35 rfl rfl) (@Scale.light_mod _ _ _
     (@Roof.pays_small G t)) (Tropic.Step.cmp_z _ _ _ _ q7) (Tropic.Mag.rightMark _ _ _ _ q28) :); have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q9 _ 1 q10 35 rfl rfl) _ _
     (@Tropic.spot_intro q9 _ 11 q6 35 rfl rfl) q7 q15 _ q29 (@Tropic.checked q9 q26 _ 35 rfl rfl) :); have q44 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q30 q35) q43 :); (Tropic.Mag.finish _ _ q44 :)
   have q46 := Tropic.Op.impApp _ _ (@Scale.res_approx G q6) (Classical.byContradiction q45)
   have q47 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v G) q10 q17) (@Iff.refl _) q46
   have q49 := Tropic.Lin.ofZero _ _ false q16 _ (@Tropic.Lin.rzNeg q9 q26 _ (@Tropic.Lin.radd q9 q26 q17 _ (@Tropic.spot_intro q9 q26 0 q17 35 rfl rfl) q16 _ (Tropic.spot_intro q9 q26 3 q16 35 rfl rfl) q6 _
     (Tropic.spot_intro q9 q26 11 q6 35 rfl rfl) (@Tropic.Op.subRow q9 q6 q16)))
   have q54 := fun (q51 : ¬Tropic.Cmp q9 (Scale.v G) t.bar q10) => have q52 := (Tropic.Mag.joinOut _ _ _ _ (@Tropic.Mag.forceOut q9 q26 q27 _ q10 _ (Tropic.spot_intro q9 q26 1 q10 35 rfl rfl) _ _
     (@Tropic.spot_intro q9 q26 29 _ 35 rfl rfl) q51 q15 _ (@Tropic.Mag.weak q9 q26 q27 q2 _ _ (@Tropic.spot_intro q9 q26 29 _ 35 rfl rfl) q10 _ (Tropic.spot_intro q9 q26 1 q10 35 rfl rfl) (And.right (@Roof.bar_bounds G t)) q14
     (Tropic.Mag.rightMark _ _ _ _ q28)) (@Tropic.checked q9 q26 _ 35 rfl rfl)) q35 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q52 q43) :)
   have q55 := Tropic.Op.impApp _ _ (@Scale.res_approx G t.bar) (Classical.byContradiction q54)
   have q56 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v G) q10 q25) (@Iff.refl _) q55
   have q58 := Tropic.Lin.ofZero _ _ false q20 _ (@Tropic.Lin.rzNeg q9 q26 _ (@Tropic.Lin.radd q9 q26 q25 _ (Tropic.spot_intro q9 q26 30 q25 35 rfl rfl) q20 _ (Tropic.spot_intro q9 q26 27 q20 35 rfl rfl) _ _
     (@Tropic.spot_intro q9 q26 29 _ 35 rfl rfl) (@Tropic.Op.subRow q9 _ q20)))
   have q60 := Tropic.spot_intro q9 q26 31 (Scale.R.val (Sub.delta V V')) 35 rfl rfl
   have q62 := Tropic.spot_intro q9 q26 26 (Scale.R.val (Sub.delta U U')) 35 rfl rfl
   have q68 := Tropic.spot_intro q9 q26 13 (Scale.R.val (rebate a b f U V)) 35 rfl rfl
   have q69 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q26 12 q3 35 rfl rfl) _ _ q68 _ _ (Tropic.spot_intro q9 q26 14 q4 35 rfl rfl) rfl
   have q70 := Tropic.Lin.rzPlus _ _ _ q69 _ (@Tropic.Lin.rzNeg q9 q26 _ (@Tropic.Lin.radd q9 q26 q18 _ (@Tropic.spot_intro q9 q26 15 q18 35 rfl rfl) q5 _ (@Tropic.spot_intro q9 q26 16 q5 35 rfl rfl) q4 _
     (Tropic.spot_intro q9 q26 14 q4 35 rfl rfl) (@Tropic.Op.subRow q9 q4 q5)))
   have q71 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q26 _ _ (@Tropic.spot_intro q9 q26 17 _ 35 rfl rfl) q18 _ (@Tropic.spot_intro q9 q26 15 q18 35 rfl rfl) q19 _ (@Tropic.spot_intro q9 q26 2 q19 35 rfl rfl)
     (@Tropic.Op.subRow q9 q19 q18)) _ (@Tropic.Lin.rzNeg q9 q26 _ (@Tropic.Lin.radd q9 q26 q23 _ (Tropic.spot_intro q9 q26 6 q23 35 rfl rfl) q12 _ (@Tropic.spot_intro q9 q26 18 q12 35 rfl rfl) q19 _
     (@Tropic.spot_intro q9 q26 2 q19 35 rfl rfl) (@Tropic.Op.subRow q9 q19 q12)))
   have q72 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q26 _ (@Tropic.Lin.radd q9 q26 q3 _ (Tropic.spot_intro q9 q26 12 q3 35 rfl rfl) _ _ (@Tropic.spot_intro q9 q26 19 _ 35 rfl rfl) _ _
     (@Tropic.spot_intro q9 q26 20 _ 35 rfl rfl) rfl)) _ (@Tropic.Lin.radd q9 q26 _ _ (@Tropic.spot_intro q9 q26 21 _ 35 rfl rfl) q5 _ (@Tropic.spot_intro q9 q26 16 q5 35 rfl rfl) _ _ (@Tropic.spot_intro q9 q26 20 _ 35 rfl rfl)
     (@Tropic.Op.subRow q9 _ q5))
   have q73 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q26 _ (@Tropic.Lin.radd q9 q26 _ _ (@Tropic.spot_intro q9 q26 22 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q9 q26 21 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q9 q26 23 _ 35 rfl rfl)
     (@Tropic.Op.subRow q9 _ _))) _ (@Tropic.Lin.rzPlus q9 q26 _ (@Tropic.Lin.radd q9 q26 _ _ (@Tropic.spot_intro q9 q26 24 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q9 q26 19 _ 35 rfl rfl) _ _ q68 (@Tropic.Op.subRow q9 _ _)) _
     (@Tropic.Lin.radd q9 q26 _ _ (@Tropic.spot_intro q9 q26 25 _ 35 rfl rfl) q22 _ (@Tropic.spot_intro q9 q26 5 q22 35 rfl rfl) _ _ (@Tropic.spot_intro q9 q26 24 _ 35 rfl rfl) (@Tropic.Op.subRow q9 _ q22)))
   have q74 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q70 _ q71) _ (Tropic.Lin.rzPlus _ _ _ q72 _ q73)
   have q75 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q12)
   have q76 := Tropic.Lin.ofGood _ _ _ q23 _ _ _ (Tropic.spot_intro q9 q26 18 q12 35 rfl rfl) q75
   have q78 := Tropic.Lin.ofZero _ _ false q19 _ (@Tropic.Lin.rzNeg q9 q26 _ (@Tropic.Lin.radd q9 q26 q23 _ (Tropic.spot_intro q9 q26 6 q23 35 rfl rfl) q12 _ (Tropic.spot_intro q9 q26 18 q12 35 rfl rfl) q19 _
     (Tropic.spot_intro q9 q26 2 q19 35 rfl rfl) (@Tropic.Op.subRow q9 q19 q12)))
   have q79 := Tropic.Lin.ofGood _ _ false q19 false _ _ (Tropic.spot_intro q9 q26 18 q12 35 rfl rfl) rfl
   have q99 := Tropic.checked q9 q26 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.Pack.spot (Nat.pow 35 18))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 18)) (Tropic.Pack.spot (Nat.pow 35 6)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 2)) 1))) 35 rfl rfl
   have q102 := Tropic.Mag.twoMark q9 (Tropic.Mag.join q9 (Scale.v t.h) q2)
   have q107 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q9 q26 _ _ _ (@Tropic.spot_intro q9 q26 8 _ 35 rfl rfl) (@Tropic.Mag.leftMark q9 _ _ q2 (@Tropic.Mag.rootMark q9 _))) _ (@Tropic.Mag.weak q9 q26 _ q40 _ _ q31 _ _
     (@Tropic.spot_intro q9 q26 8 _ 35 rfl rfl) (@Tropic.Step.cost_lb q9 _) (@Tropic.Step.cmp_z q9 q2 _ q10 q32) q102)
   have q108 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q26 _ _ q33) _ q107
   have q109 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q26 1 q10 35 rfl rfl) _ _ q31 q32 q15 _ q108 (@Tropic.checked q9 q26 _ 35 rfl rfl)
   have q113 := Tropic.Lin.ofGood _ _ true q23 false _ _ (@Tropic.spot_intro q9 q26 22 _ 35 rfl rfl) (@Tropic.Op.maxX q9 _ q12)
   have q116 := @Iff.mp (Scale.R.val (rebate a b f U V - rebate a b f U' V') ≤ Scale.R.val (Scale.res G q6 * q21)) (Tropic.Good q9 true true (Tropic.Op.sub q9 (Scale.R.val (rebate a b f U V) - Scale.R.val (rebate a b f U' V')) q22))
     (@Tropic.Op.leSub q9 _ q22) (@Iff.mp _ _ (@RTrop.le G _ _) (@rebate_lip G κC C κH H t W X Y X' Y' a b f (@Graded.toSound G κC C κH H t W qi2) f' hf U U' V V'))
   have q117 := Tropic.Lin.ofGood _ _ _ q23 _ _ _ (@Tropic.spot_intro q9 q26 25 _ 35 rfl rfl) q116
   have q131 := Tropic.Mag.ofUnit _ _ q2 _ (Tropic.Mag.negUnit _ _ _ q33)
   have q145 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q26 29 t.bar 35 rfl rfl) _ _ (Tropic.spot_intro q9 q26 1 q10 35 rfl rfl) (And.right (@Roof.bar_bounds G t)) q14 (Tropic.Mag.rootMark q9 q2)
   have q196 := Tropic.Mag.ofUnit _ _ q27 _ (Tropic.Mag.negUnit _ _ _ q33)
   have q203 := fun (q1 : ¬AlmostLE q2 q4 q5) => have q83 := (fun (q82 : ¬Tropic.Cmp q9 q2 q10 q19) => q1 (@Iff.mpr _ _ (@Iff.refl _) q82) :); have q84 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q83) q15 :);
     have q86 := (fun (q77 : ¬Tropic.Good q9 false false (Tropic.Op.sub q9 q19 q18)) => have q80 := (Tropic.Lin.ofGood _ _ false q19 false _ _ (Tropic.spot_intro q9 q26 6 q23 35 rfl rfl) (Tropic.Op.maxComp q9 q18 q12 q77) :);
     have q81 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 18)) q79 (Tropic.Pack.spot (Nat.pow 35 6)) q80 :); (Tropic.Lin.finish q9 q26 false q19 false (Tropic.Pack.spot (Nat.pow 35 2))
     (Tropic.spot_intro q9 q26 2 q19 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.Pack.spot (Nat.pow 35 18))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 18)) (Tropic.Pack.spot (Nat.pow 35 6)))) (Tropic.Lin.plus _ _ _ _ _ q78 _ q81) 0 (@Tropic.checked q9 q26 _ 35 rfl rfl) q84 :) :);
     have q87 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q86) :); have q88 := (Tropic.Lin.ofGood _ _ _ q23 _ _ _ (@Tropic.spot_intro q9 q26 17 _ 35 rfl rfl) q87 :); have q89 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 35 18)) q76 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 17))) q88 :); have q90 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q23 _ q74) _ q89 :); have q94 := (fun (q92 : Tropic.Good q9 false false q23) =>
     Tropic.Lin.finish q9 q26 false q19 false (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.spot_intro q9 q26 2 q19 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 6))
     (Tropic.Pack.spot (Nat.pow 35 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 18)) (Tropic.Pack.spot (Nat.pow 35 6)))) (@Tropic.Lin.plus q9 q26 _ q19 _ q78 _
     (@Tropic.Lin.plus q9 q26 _ q19 _ q79 _ (@Tropic.Lin.ofGood q9 q26 _ q19 _ q23 _ (Tropic.spot_intro q9 q26 6 q23 35 rfl rfl) q92))) 0 (@Tropic.checked q9 q26 _ 35 rfl rfl) q84 :); have q101 := (fun (q96 : ¬Tropic.Cmp q9 q40 q19 q23) =>
     have q97 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q26 6 q23 35 rfl rfl) q96 :); have q98 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 18)) q79 (Tropic.Pack.spot (Nat.pow 35 6)) q97 :);
     (Tropic.Lin.finish q9 q26 false q19 false (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.spot_intro q9 q26 2 q19 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 6))
     (Tropic.Pack.spot (Nat.pow 35 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 18)) (Tropic.Pack.spot (Nat.pow 35 6)))) (Tropic.Lin.plus _ _ _ _ _ q78 _ q98) 0 q99 q84 :) :);
     have q103 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q26 2 q19 35 rfl rfl) _ _ (Tropic.spot_intro q9 q26 6 q23 35 rfl rfl) (Classical.byContradiction q101) q84 q102 :); have q111 := (fun (q91 : Tropic.Promo q9 true q23 (max
     (q3 + Scale.R.val (rebate a b f U' V') - q5) 0)) => have q95 := (Tropic.Step.cmp_link _ q40 _ _ (@Tropic.Step.promo_cmp q9 q23 _ _ q91) q94 :); have q104 := (Tropic.Mag.plus _ _ _ _ q103 _ (@Tropic.Mag.weak q9 q26 _ q40 q23 _
     (Tropic.spot_intro q9 q26 6 q23 35 rfl rfl) _ _ (@Tropic.spot_intro q9 q26 23 _ 35 rfl rfl) (@Tropic.Step.promo_cmp q9 q23 _ _ q91) q94 q102) :); have q105 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q9 q26 _ q2 q10 _
     (Tropic.spot_intro q9 q26 1 q10 35 rfl rfl) q19 _ (Tropic.spot_intro q9 q26 2 q19 35 rfl rfl) (Classical.byContradiction q83) q15 (@Tropic.Mag.rightMark q9 _ _ q2 (@Tropic.Mag.rootMark q9 _))) _ q104 :);
     have q106 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q9 q26 23 _ 35 rfl rfl) _ _ (Tropic.spot_intro q9 q26 1 q10 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
     (@grade_best G κC C κH H t W X Y X' Y' a b qi1 qi2 f f' hf U U' V V' _ hu hv)) q95 _ q105 (@Tropic.checked q9 q26 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q106 q109) :) :);
     have q112 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q9 q26 23 _ 35 rfl rfl) q111 :); have q114 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 23))) q112 (Tropic.Pack.spot
     (Nat.pow 35 22)) q113 :); have q125 := (fun (q120 : Tropic.Good q9 true true q23) => have q121 := (Tropic.Step.sign_zero _ q23 (Tropic.Op.maxY q9 q18 q12) q120 :); have q122 := (Tropic.Lin.ofGood _ _ false q19 false _ _
     (Tropic.spot_intro q9 q26 6 q23 35 rfl rfl) q121 :); have q123 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 18)) q79 (Tropic.Pack.spot (Nat.pow 35 6)) q122 :); (Tropic.Lin.finish q9 q26 false q19 false (Tropic.Pack.spot
     (Nat.pow 35 2)) (Tropic.spot_intro q9 q26 2 q19 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.Pack.spot (Nat.pow 35 18))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 18)) (Tropic.Pack.spot (Nat.pow 35 6)))) (Tropic.Lin.plus _ _ _ _ _ q78 _ q123) 0 q99 q84 :) :); have q127 := (fun
     (q67 : ¬Tropic.Promo q9 true q23 q22) => have q115 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q26 5 q22 35 rfl rfl) q67 :); have q118 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 5))) q115 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 25))) q117 :); have q119 := (Tropic.Lin.plus _ _ _ _ _ q90 _ (Tropic.Lin.plus _ _ _ _ _ q114 _ q118) :); (Tropic.Lin.finish q9 q26 true q23 true (Tropic.Pack.spot
     (Nat.pow 35 6)) (Tropic.spot_intro q9 q26 6 q23 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 12))
     (Tropic.Pack.spot (Nat.pow 35 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 15)) (Tropic.Pack.spot (Nat.pow 35 16))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 14)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 17)) (Tropic.Pack.spot (Nat.pow 35 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.Pack.spot (Nat.pow 35 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.Pack.spot (Nat.pow 35 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 20))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 21)) (Tropic.Pack.spot
     (Nat.pow 35 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 20))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 22)) (Tropic.Pack.spot (Nat.pow 35 21))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 23))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 24)) (Tropic.Pack.spot (Nat.pow 35 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 25)) (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 24)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 18)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 23))) (Tropic.Pack.spot (Nat.pow 35 22))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 25)))))) q119 0 (@Tropic.checked q9 q26 _ 35 rfl rfl) q125 :) :); have q128 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q127) :); have q130 := (fun
     (q66 : Tropic.Good q9 false false q24) => Tropic.Step.cmp_link _ q40 _ _ q128 q94 (@Tropic.Step.prod_right q9 q16 _ q22 rfl (@Tropic.Step.prod_right q9 q20 q24 _ rfl q66)) :); have q132 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q9 q26 1 q10 35 rfl rfl) _ _ (Tropic.spot_intro q9 q26 2 q19 35 rfl rfl) (Classical.byContradiction q83) q15 (Tropic.Mag.rootMark q9 q2) :); have q133 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.times _ _ _ _ q131 2) _ q132 :); have q136 := (fun (q134 : Tropic.Good q9 false false (q20 * Scale.R.val (Sub.delta U U' + Sub.delta V V'))) => Tropic.Step.cmp_link _ q40 _ _ q128 q94
     (@Tropic.Step.prod_right q9 q16 _ q22 rfl q134) :); have q137 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q9 q26 27 q20 35 rfl rfl) _ _ (Tropic.spot_intro q9 q26 28 q24 35 rfl rfl) _ _
     (@Tropic.spot_intro q9 q26 4 _ 35 rfl rfl) rfl q136 :); have q140 := (fun (q138 : Tropic.Good q9 false false q16) => Tropic.Step.cmp_link _ q40 _ _ q128 q94 (@Tropic.Step.prod_left q9 q16 _ q22 rfl q138) :);
     have q143 := (Tropic.Mag.ofUnit _ _ q2 _ q137 :); have q146 := (Tropic.Mag.plus _ _ _ _ q145 _ (@Tropic.Mag.plus q9 q26 q2 _ (@Tropic.Mag.weak q9 q26 q2 q40 q19 _ (Tropic.spot_intro q9 q26 2 q19 35 rfl rfl) q23 _
     (Tropic.spot_intro q9 q26 6 q23 35 rfl rfl) (Classical.byContradiction q101) q84 (@Tropic.Mag.twoMark q9 q2)) _ (@Tropic.Mag.weak q9 q26 q2 q40 q23 _ (Tropic.spot_intro q9 q26 6 q23 35 rfl rfl) q22 _
     (Tropic.spot_intro q9 q26 5 q22 35 rfl rfl) q128 q94 (@Tropic.Mag.twoMark q9 q2))) :); have q151 := (fun (q149 : Tropic.Good q9 false false q20) => Tropic.Step.cmp_link _ q40 _ _ q128 q94 (@Tropic.Step.prod_right q9 q16 _ q22 rfl
     (@Tropic.Step.prod_left q9 q20 q24 _ rfl q149)) :); have q164 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q26 q27 _ q137) _ (@Tropic.Mag.ofUnit q9 q26 q27 _ (@Tropic.Mag.ofMul q9 q26 q16 _
     (Tropic.spot_intro q9 q26 3 q16 35 rfl rfl) _ _ (@Tropic.spot_intro q9 q26 4 _ 35 rfl rfl) q22 _ (Tropic.spot_intro q9 q26 5 q22 35 rfl rfl) rfl (@Tropic.Step.cmp_link q9 q40 q23 q22 q128 q94))) :); have q189 := (fun
     (q50 : Tropic.Cmp q9 q40 q16 q6) => have q141 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q26 11 q6 35 rfl rfl) _ _ (Tropic.spot_intro q9 q26 1 q10 35 rfl rfl) (@Scale.light_mod _ _ _ (@Roof.pays_small G t))
     (Tropic.Step.cmp_link _ _ _ _ q50 q140) (Tropic.Mag.rootMark q9 q2) :); have q142 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q26 q2 _ (@Tropic.Mag.ofMul q9 q26 q16 _ (Tropic.spot_intro q9 q26 3 q16 35 rfl rfl) _ _
     (@Tropic.spot_intro q9 q26 4 _ 35 rfl rfl) q22 _ (Tropic.spot_intro q9 q26 5 q22 35 rfl rfl) rfl (@Tropic.Step.cmp_link q9 q40 q23 q22 q128 q94))) _ q141 :); have q144 := (Tropic.Mag.plus _ _ _ _ q133 _
     (Tropic.Mag.plus _ _ _ _ q143 _ q142) :); have q147 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q26 3 q16 35 rfl rfl) _ _ (Tropic.spot_intro q9 q26 11 q6 35 rfl rfl) q50 q140 (Tropic.Mag.twoMark q9 q2) :); have q169 := (fun
     (q63 : Tropic.Cmp q9 q40 q24 (Scale.R.val (Sub.delta U U'))) => have q148 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q26 28 q24 35 rfl rfl) _ _ q62 q63 q130 (Tropic.Mag.twoMark q9 q2) :); have q156 := (fun
     (q65 : Tropic.Cmp q9 q40 q20 t.bar) => have q152 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q26 27 q20 35 rfl rfl) _ _ (Tropic.spot_intro q9 q26 29 t.bar 35 rfl rfl) q65 q151 (Tropic.Mag.twoMark q9 q2) :);
     have q153 := (Tropic.Mag.plus _ _ _ _ q147 _ (Tropic.Mag.plus _ _ _ _ q148 _ q152) :); have q154 := (Tropic.Mag.plus _ _ _ _ q144 _ (Tropic.Mag.plus _ _ _ _ q146 _ q153) :); have q155 := (Tropic.Mag.forceOut _ _ _ _ _ _ q62 _ _
     (Tropic.spot_intro q9 q26 1 q10 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Best.close G κC C κH H t W X X' a qi1 (@Graded.toSound G κC C κH H t W qi2) U U' hu uu)) (Tropic.Step.cmp_link _ _ _ _ q63 q130) _ q154
     (@Tropic.checked q9 q26 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q155 :) :); have q157 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q9 q26 29 t.bar 35 rfl rfl) q156 :); have q161 := (fun
     (q64 : ¬Tropic.Cmp q9 q40 q20 q25) => have q158 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q26 30 q25 35 rfl rfl) q64 :); have q159 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 29))) q157 (Tropic.Pack.spot (Nat.pow 35 30)) q158 :); (Tropic.Lin.finish q9 q26 false q20 true (Tropic.Pack.spot (Nat.pow 35 27)) (Tropic.spot_intro q9 q26 27 q20 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 30)) (Tropic.Pack.spot (Nat.pow 35 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 29))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 29)))
     (Tropic.Pack.spot (Nat.pow 35 30)))) (Tropic.Lin.plus _ _ _ _ _ q58 _ q159) 0 (@Tropic.checked q9 q26 _ 35 rfl rfl) q151 :) :); have q162 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q161) q151 :);
     have q163 := (Tropic.Mag.strong _ _ q27 _ _ _ q62 _ _ (Tropic.spot_intro q9 q26 1 q10 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Best.close G κC C κH H t W X X' a qi1 (@Graded.toSound G κC C κH H t W qi2) U U' hu uu))
     (Tropic.Step.cmp_link _ _ _ _ q63 q130) :); have q165 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q26 q27 _ (@Tropic.Mag.times q9 q26 q27 _ (@Tropic.Mag.ofUnit q9 q26 q27 _ (Tropic.Mag.negUnit _ _ _ q33)) 2) _
     (@Tropic.Mag.weak q9 q26 q27 q2 q10 _ (Tropic.spot_intro q9 q26 1 q10 35 rfl rfl) q19 _ (Tropic.spot_intro q9 q26 2 q19 35 rfl rfl) (Classical.byContradiction q83) q15 (Tropic.Mag.rightMark _ _ _ _ q28))) _
     (Tropic.Mag.plus _ _ _ _ q163 _ q164) :); have q166 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q26 q27 _ (@Tropic.Mag.weak q9 q26 q27 q2 q6 _ (Tropic.spot_intro q9 q26 11 q6 35 rfl rfl) q10 _
     (Tropic.spot_intro q9 q26 1 q10 35 rfl rfl) (@Scale.light_mod _ _ _ (@Roof.pays_small G t)) (Tropic.Step.cmp_link _ _ _ _ q50 q140) (Tropic.Mag.rightMark _ _ _ _ q28)) _ (@Tropic.Mag.plus q9 q26 q27 _
     (@Tropic.Mag.weak q9 q26 q27 q40 q19 _ (Tropic.spot_intro q9 q26 2 q19 35 rfl rfl) q23 _ (Tropic.spot_intro q9 q26 6 q23 35 rfl rfl) (Classical.byContradiction q101) q84 (Tropic.Mag.twoMark q9 q27)) _
     (@Tropic.Mag.weak q9 q26 q27 q40 q23 _ (Tropic.spot_intro q9 q26 6 q23 35 rfl rfl) q22 _ (Tropic.spot_intro q9 q26 5 q22 35 rfl rfl) q128 q94 (Tropic.Mag.twoMark q9 q27)))) _ (@Tropic.Mag.plus q9 q26 q27 _
     (@Tropic.Mag.weak q9 q26 q27 q40 q16 _ (Tropic.spot_intro q9 q26 3 q16 35 rfl rfl) q6 _ (Tropic.spot_intro q9 q26 11 q6 35 rfl rfl) q50 q140 (Tropic.Mag.twoMark q9 q27)) _ (@Tropic.Mag.plus q9 q26 q27 _
     (@Tropic.Mag.weak q9 q26 q27 q40 q24 _ (Tropic.spot_intro q9 q26 28 q24 35 rfl rfl) _ _ q62 q63 q130 (Tropic.Mag.twoMark q9 q27)) _ (@Tropic.Mag.weak q9 q26 q27 q40 q20 _ (Tropic.spot_intro q9 q26 27 q20 35 rfl rfl) q25 _
     (Tropic.spot_intro q9 q26 30 q25 35 rfl rfl) (Classical.byContradiction q161) q151 (Tropic.Mag.twoMark q9 q27)))) :); have q167 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q26 30 q25 35 rfl rfl) _ _
     (Tropic.spot_intro q9 q26 1 q10 35 rfl rfl) q56 q162 _ (Tropic.Mag.plus _ _ _ _ q165 _ q166) (@Tropic.checked q9 q26 _ 35 rfl rfl) :); have q168 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q167 q35) q43 :);
     (Tropic.Mag.finish _ _ q168 :) :); have q173 := (fun (q61 : ¬Tropic.Cmp q9 q40 q24 (Scale.R.val (Sub.delta V V'))) => have q170 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 26)))
     (Tropic.Lin.ofSmall _ _ false _ true _ _ q62 q169) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 31))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q60 q61) :); have q171 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q26 _ q24 _
     (@Tropic.Lin.radd q9 q26 _ _ (@Tropic.spot_intro q9 q26 26 _ 35 rfl rfl) _ _ q60 q24 _ (Tropic.spot_intro q9 q26 28 q24 35 rfl rfl) rfl)) _ q170 :); (Tropic.Lin.finish q9 q26 false q24 true (Tropic.Pack.spot (Nat.pow 35 28))
     (Tropic.spot_intro q9 q26 28 q24 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 26)) (Tropic.Pack.spot (Nat.pow 35 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 28))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 31))))) q171 0 (@Tropic.checked q9 q26 _ 35 rfl rfl) q130 :) :); have q174 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q173) q130 :); have q177 := (fun (q59 : Tropic.Cmp q9 q40 q20 t.bar) => have q175 := (Tropic.Mag.plus _ _ _ _ q146 _ (@Tropic.Mag.plus q9 q26 q2 _ q147 _ (@Tropic.Mag.plus q9 q26 q2 _
     (@Tropic.Mag.weak q9 q26 q2 q40 q20 _ (Tropic.spot_intro q9 q26 27 q20 35 rfl rfl) _ _ (Tropic.spot_intro q9 q26 29 t.bar 35 rfl rfl) q59 q151 (Tropic.Mag.twoMark q9 q2)) _ (@Tropic.Mag.weak q9 q26 q2 q40 q24 _
     (Tropic.spot_intro q9 q26 28 q24 35 rfl rfl) _ _ q60 (Classical.byContradiction q173) q130 (Tropic.Mag.twoMark q9 q2)))) :); have q176 := (Tropic.Mag.forceOut _ _ _ _ _ _ q60 _ _ (Tropic.spot_intro q9 q26 1 q10 35 rfl rfl) (@Iff.mp _ _
     (@Iff.refl _) (@Best.close G κC C κH H t W Y Y' b qi1 (@Graded.toSound G κC C κH H t W qi2) V V' hv vv)) q174 _ (Tropic.Mag.plus _ _ _ _ q144 _ q175) (@Tropic.checked q9 q26 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q176 :) :);
     have q178 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q9 q26 29 t.bar 35 rfl rfl) q177 :); have q182 := (fun (q57 : ¬Tropic.Cmp q9 q40 q20 q25) => have q179 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q9 q26 30 q25 35 rfl rfl) q57 :); have q180 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 29))) q178 (Tropic.Pack.spot (Nat.pow 35 30)) q179 :); (Tropic.Lin.finish q9 q26 false q20 true
     (Tropic.Pack.spot (Nat.pow 35 27)) (Tropic.spot_intro q9 q26 27 q20 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 30)) (Tropic.Pack.spot (Nat.pow 35 27)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 29))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 29))) (Tropic.Pack.spot (Nat.pow 35 30)))) (Tropic.Lin.plus _ _ _ _ _ q58 _ q180) 0
     (@Tropic.checked q9 q26 _ 35 rfl rfl) q151 :) :); have q183 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q182) q151 :); have q184 := (Tropic.Mag.strong _ _ q27 _ _ _ q60 _ _ (Tropic.spot_intro q9 q26 1 q10 35 rfl rfl)
     (@Iff.mp _ _ (@Iff.refl _) (@Best.close G κC C κH H t W Y Y' b qi1 (@Graded.toSound G κC C κH H t W qi2) V V' hv vv)) q174 :); have q185 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q26 q27 _ (@Tropic.Mag.times q9 q26 q27 _
     (@Tropic.Mag.ofUnit q9 q26 q27 _ (Tropic.Mag.negUnit _ _ _ q33)) 2) _ (@Tropic.Mag.weak q9 q26 q27 q2 q10 _ (Tropic.spot_intro q9 q26 1 q10 35 rfl rfl) q19 _ (Tropic.spot_intro q9 q26 2 q19 35 rfl rfl)
     (Classical.byContradiction q83) q15 (Tropic.Mag.rightMark _ _ _ _ q28))) _ (Tropic.Mag.plus _ _ _ _ q184 _ q164) :); have q186 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q26 q27 _ (@Tropic.Mag.weak q9 q26 q27 q2 q6 _
     (Tropic.spot_intro q9 q26 11 q6 35 rfl rfl) q10 _ (Tropic.spot_intro q9 q26 1 q10 35 rfl rfl) (@Scale.light_mod _ _ _ (@Roof.pays_small G t)) (Tropic.Step.cmp_link _ _ _ _ q50 q140) (Tropic.Mag.rightMark _ _ _ _ q28)) _
     (@Tropic.Mag.plus q9 q26 q27 _ (@Tropic.Mag.weak q9 q26 q27 q40 q19 _ (Tropic.spot_intro q9 q26 2 q19 35 rfl rfl) q23 _ (Tropic.spot_intro q9 q26 6 q23 35 rfl rfl) (Classical.byContradiction q101) q84 (Tropic.Mag.twoMark q9 q27)) _
     (@Tropic.Mag.weak q9 q26 q27 q40 q23 _ (Tropic.spot_intro q9 q26 6 q23 35 rfl rfl) q22 _ (Tropic.spot_intro q9 q26 5 q22 35 rfl rfl) q128 q94 (Tropic.Mag.twoMark q9 q27)))) _ (@Tropic.Mag.plus q9 q26 q27 _
     (@Tropic.Mag.weak q9 q26 q27 q40 q16 _ (Tropic.spot_intro q9 q26 3 q16 35 rfl rfl) q6 _ (Tropic.spot_intro q9 q26 11 q6 35 rfl rfl) q50 q140 (Tropic.Mag.twoMark q9 q27)) _ (@Tropic.Mag.plus q9 q26 q27 _
     (@Tropic.Mag.weak q9 q26 q27 q40 q20 _ (Tropic.spot_intro q9 q26 27 q20 35 rfl rfl) q25 _ (Tropic.spot_intro q9 q26 30 q25 35 rfl rfl) (Classical.byContradiction q182) q151 (Tropic.Mag.twoMark q9 q27)) _
     (@Tropic.Mag.weak q9 q26 q27 q40 q24 _ (Tropic.spot_intro q9 q26 28 q24 35 rfl rfl) _ _ q60 (Classical.byContradiction q173) q130 (Tropic.Mag.twoMark q9 q27)))) :); have q187 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q9 q26 30 q25 35 rfl rfl) _ _ (Tropic.spot_intro q9 q26 1 q10 35 rfl rfl) q56 q183 _ (Tropic.Mag.plus _ _ _ _ q185 _ q186) (@Tropic.checked q9 q26 _ 35 rfl rfl) :); have q188 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q187 q35) q43 :); (Tropic.Mag.finish _ _ q188 :) :); have q190 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q9 q26 11 q6 35 rfl rfl) q189 :); have q194 := (fun
     (q48 : ¬Tropic.Cmp q9 q40 q16 q17) => have q191 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q26 0 q17 35 rfl rfl) q48 :); have q192 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 11))) q190 (Tropic.Pack.spot (Nat.pow 35 0)) q191 :); (Tropic.Lin.finish q9 q26 false q16 true (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.spot_intro q9 q26 3 q16 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11)))
     (Tropic.Pack.spot (Nat.pow 35 0)))) (Tropic.Lin.plus _ _ _ _ _ q49 _ q192) 0 (@Tropic.checked q9 q26 _ 35 rfl rfl) q140 :) :); have q195 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q194) q140 :);
     have q197 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q26 1 q10 35 rfl rfl) _ _ (Tropic.spot_intro q9 q26 2 q19 35 rfl rfl) (Classical.byContradiction q83) q15 (Tropic.Mag.rightMark _ _ _ _ q28) :);
     have q198 := (Tropic.Mag.plus _ _ _ _ q197 _ (@Tropic.Mag.ofUnit q9 q26 q27 _ (@Tropic.Mag.ofMul q9 q26 q16 _ (Tropic.spot_intro q9 q26 3 q16 35 rfl rfl) _ _ (@Tropic.spot_intro q9 q26 4 _ 35 rfl rfl) q22 _
     (Tropic.spot_intro q9 q26 5 q22 35 rfl rfl) rfl (@Tropic.Step.cmp_link q9 q40 q23 q22 q128 q94))) :); have q199 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q26 q27 _ (@Tropic.Mag.weak q9 q26 q27 _ _ _
     (@Tropic.spot_intro q9 q26 4 _ 35 rfl rfl) q10 _ (Tropic.spot_intro q9 q26 1 q10 35 rfl rfl) (@Scale.R.mod G q21) q136 (Tropic.Mag.leftMark _ _ _ _ q28)) _ (@Tropic.Mag.weak q9 q26 q27 q40 q19 _
     (Tropic.spot_intro q9 q26 2 q19 35 rfl rfl) q23 _ (Tropic.spot_intro q9 q26 6 q23 35 rfl rfl) (Classical.byContradiction q101) q84 (Tropic.Mag.twoMark q9 q27))) _ (@Tropic.Mag.plus q9 q26 q27 _ (@Tropic.Mag.weak q9 q26 q27 q40 q23 _
     (Tropic.spot_intro q9 q26 6 q23 35 rfl rfl) q22 _ (Tropic.spot_intro q9 q26 5 q22 35 rfl rfl) q128 q94 (Tropic.Mag.twoMark q9 q27)) _ (@Tropic.Mag.weak q9 q26 q27 q40 q16 _ (Tropic.spot_intro q9 q26 3 q16 35 rfl rfl) q17 _
     (Tropic.spot_intro q9 q26 0 q17 35 rfl rfl) (Classical.byContradiction q194) q140 (Tropic.Mag.twoMark q9 q27))) :); have q200 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q196 _ q198) _ q199 :);
     have q201 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 35 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 35 rfl rfl) q47 q195 _ q200 (@Tropic.checked q9 q26 _ 35 rfl rfl) :); have q202 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q201 q35) q43 :); (Tropic.Mag.finish _ _ q202 :)
   exact Classical.byContradiction q203)

end Arrow

theorem super (a : W.Bundle X X') (U V : X.Sub) (k : t.Speed := t.fast) :
    a.d U k + a.d V k ≤ₐ[t.h.v] a.d (U ⊓ V) k + a.d (U ⊔ V) k := by
  simpa using a.arrow_id.grade U V k

namespace Arrow
variable {f' : ∀ p, X' p ⟶ₕ Y' p}

theorem push_d (hf : a.Arrow b f f') (U : X.Sub) (k : t.Speed := t.fast) :
    a.d U k ≤ₐ[t.h.v] a.d (U ⊓ f.ker) k + b.d (f.image U) k := by
  simpa using hf.grade U ⊥ k

theorem d_split (hf : a.Arrow b f f') {g g'} (hg : b.Arrow a g g')
    (h : g.comp f = Hom.id X) (U : X.Sub) (V : Y.Sub) (hv : V ≤ g.ker)
    (k : t.Speed := t.fast) :
    b.d (f.image U ⊔ V) k =ₐ[t.h.v] a.d U k + b.d V k := by
  have hh {s} (x : X.El s) : g (f x) = x := by simpa using Hom.congr h x
  have e₁ : f.stop U V = ⊥ := by
    refine le_bot_iff.mp ?_
    intro s x hx
    simpa [hh] using hv ((Hom.mem_stop _).mp hx).2
  have e₂ : g.image (f.image U ⊔ V) = U := by
    have e : g.image V = ⊥ := le_bot_iff.mp (Hom.image_le.mpr hv)
    rw [Hom.image_sup,e,sup_bot_eq,← Hom.image_comp,h]
    ext; simp [_root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relImage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_hull, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Descends.mem_push, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relPreimage, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_after, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_dom]
  have e₃ : V = (f.image U ⊔ V) ⊓ g.ker := by
    apply Sub.eq_of_le_of_dim_ge (le_inf le_sup_right hv)
    have d₁ := f.dim_stop_pass U V
    rw [e₁,Sub.dim_bot,Hom.pass] at d₁
    have d₂ := g.dim_inf_ker_add_image (f.image U ⊔ V)
    rw [e₂] at d₂
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Scale.instIsStrictOrderedRingR G
     let q3 : (Cash.Proof.Setup (Scale.R G)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }
     have q4 := @Cash.Proof.aj (Scale.R G) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Sub.dim U) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Sub.dim V) 1 Cash.Proof.eps))
     have q5 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 (Sub.dim U)) (@Cash.Proof.normAtom (Scale.R G) q3 (Sub.dim V)) q4
     have q6 := @Cash.Proof.cLeaf (Scale.R G) q3 (Cash.Proof.pre (Sub.dim (Hom.image f U ⊔ V)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd _ _ _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.azl _ _ _)) q6
     have q8 := @Cash.Proof.aj (Scale.R G) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Sub.dim V) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Sub.dim (Hom.image f U ⊔ V)) 1 Cash.Proof.eps))
     have q9 := @Cash.Proof.aj (Scale.R G) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Sub.dim U) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Sub.dim V) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩
       (Cash.Proof.pre (Sub.dim (Hom.image f U ⊔ V)) 1 Cash.Proof.eps)))
     have q10 := @Cash.Proof.normSub _ q3 _ _ _ _ _ q5 q7 (Cash.Proof.left1 _ _ _ _ _ q8 q9)
     have q11 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q10 d₁
     have q12 := @Cash.Proof.normAtom (Scale.R G) q3 (Sub.dim ((Hom.image f U ⊔ V) ⊓ Hom.ker g))
     have q13 := @Cash.Proof.cLeaf (Scale.R G) q3 (Cash.Proof.pre (Sub.dim V) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 (Sub.dim V)) q13
     have q15 := Cash.Proof.normSub _ _ _ _ _ q12 q14 (@Cash.Proof.aj _ _ _ _)
     have q17 := @Cash.Proof.normAtom (Scale.R G) q3 (Sub.dim (Hom.image f U ⊔ V))
     have q18 := Cash.Proof.normAdd _ _ _ _ _ q12 (@Cash.Proof.normAtom (Scale.R G) q3 (Sub.dim U)) (@Cash.Proof.ajs _ _ _ _)
     have q19 := @Cash.Proof.cLeaf (Scale.R G) q3 (Cash.Proof.pre (Sub.dim U) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q20 := @Cash.Proof.cLeaf (Scale.R G) q3 (Cash.Proof.pre (Sub.dim ((Hom.image f U ⊔ V) ⊓ Hom.ker g)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q21 := Cash.Proof.both _ _ _ _ _ _ _ q19 q20 (@Cash.Proof.azl (Scale.R G) q3 Cash.Proof.z)
     have q22 := @Cash.Proof.ajs (Scale.R G) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Sub.dim (Hom.image f U ⊔ V)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Sub.dim U) 1 Cash.Proof.eps))
       (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Sub.dim ((Hom.image f U ⊔ V) ⊓ Hom.ker g)) 1 Cash.Proof.eps)))
     have q23 := Cash.Proof.normSub _ _ _ _ _ q17 (Cash.Proof.normNeg _ _ _ q18 q21) q22
     have q24 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q23 d₂
     have q27 := fun (q1 : ¬Sub.dim ((Hom.image f U ⊔ V) ⊓ Hom.ker g) ≤ Sub.dim V) => have q16 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q15 (Cash.Proof.negLE _ _ _ q1) :); have q25 := (Cash.Proof.hadd _ _ _ _ _ q16 q24
       (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.right1 _ _ _ _ _ _ _ q20 (@Cash.Proof.azr _ _ _)) (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _)) :); have q26 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q11 q25
       (@Cash.Proof.both _ _ _ _ _ _ _ _ _ q19 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ q13 (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azl (Scale.R G) q3 Cash.Proof.z)) (@Cash.Proof.azl (Scale.R G) q3 Cash.Proof.z)) :);
       (Cash.Proof.hfalse q26 :)
     exact Classical.byContradiction q27)
  have up := hg.push_d (f.image U ⊔ V) k
  rw [← e₃,e₂] at up
  have low := hf.grade U V k
  rw [e₁,d_bot _ k,Hom.pass] at low
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Scale.R.val (d b (Hom.image f U ⊔ V) k)
   let q3 := Scale.R.val (d a U k) + Scale.R.val (d b V k)
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q3 (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q2)
   let q8 := max q7 0
   let q9 := Tropic.Op.sub q6 q8 q7
   let q10 := max (q2 - (Scale.R.val (d b V k) + Scale.R.val (d a U k))) 0
   let q11 := Tropic.Step.one q6
   let q12 := q2 - q3
   let q13 := Tropic.Step.zero q6
   let q14 := @Tropic.Basis.mk q6 31 (@Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => q11) (Tropic.fork q6 2 (fun h => q12) fun h => q9)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h =>
     Scale.R.val (d a U k)) fun h => Scale.R.val (d b V k)) (Tropic.fork q6 6 (fun h => q3) fun h => Scale.R.val (d b V k) + Scale.R.val (d a U k)))) (@Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => q2 - (Scale.R.val
     (d b V k) + Scale.R.val (d a U k))) fun h => q2) (Tropic.fork q6 10 (fun h => Tropic.Op.sub q6 q10 (q2 - (Scale.R.val (d b V k) + Scale.R.val (d a U k)))) fun h => q13)) (@Tropic.fork q6 13 (@Tropic.fork q6 12 (fun (x49 : ℕ) =>
     @HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q2) (fun h => q7)) (Tropic.fork q6 14 (fun h => q8) fun h => Tropic.Op.sub q6 q8 q13))))
   have q15 := Tropic.spot_intro q6 q14 4 (Scale.R.val (d a U k)) 31 rfl rfl
   have q16 := Tropic.spot_intro q6 q14 5 (Scale.R.val (d b V k)) 31 rfl rfl
   have q17 := Tropic.Lin.radd _ _ _ _ q15 _ _ q16 _ _ (Tropic.spot_intro q6 q14 6 q3 31 rfl rfl) (@Eq.refl (Hy ℝ) q3)
   have q18 := Tropic.Lin.radd _ _ _ _ q16 _ _ q15 _ _ (@Tropic.spot_intro q6 q14 7 _ 31 rfl rfl) rfl
   have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q17) _ q18
   have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q14 _ _ (@Tropic.spot_intro q6 q14 8 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q14 7 _ 31 rfl rfl) q2 _ (@Tropic.spot_intro q6 q14 9 q2 31 rfl rfl) (@Tropic.Op.subRow q6 q2 _)) _
     (@Tropic.Lin.rzNeg q6 q14 _ (@Tropic.Lin.radd q6 q14 _ _ (@Tropic.spot_intro q6 q14 10 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q14 8 _ 31 rfl rfl) q10 _ (@Tropic.spot_intro q6 q14 0 q10 31 rfl rfl) (@Tropic.Op.subRow q6 q10 _)))
   have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q14 _ (@Tropic.Lin.radd q6 q14 q9 _ (@Tropic.spot_intro q6 q14 3 q9 31 rfl rfl) q7 _ (@Tropic.spot_intro q6 q14 13 q7 31 rfl rfl) q8 _ (@Tropic.spot_intro q6 q14 14 q8 31 rfl rfl)
     (@Tropic.Op.subRow q6 q8 q7))) _ (@Tropic.Lin.radd q6 q14 _ _ (@Tropic.spot_intro q6 q14 15 _ 31 rfl rfl) q13 _ (@Tropic.spot_intro q6 q14 11 q13 31 rfl rfl) q8 _ (@Tropic.spot_intro q6 q14 14 q8 31 rfl rfl)
     (@Tropic.Op.subRow q6 q8 q13))
   have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q6 q14 _ (@Tropic.Lin.radd q6 q14 q13 _ (@Tropic.spot_intro q6 q14 11 q13 31 rfl rfl) q2 _ (@Tropic.spot_intro q6 q14 9 q2 31 rfl rfl) _ _
     (@Tropic.spot_intro q6 q14 12 _ 31 rfl rfl) rfl) _ (@Tropic.Lin.radd q6 q14 q7 _ (@Tropic.spot_intro q6 q14 13 q7 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q14 12 _ 31 rfl rfl) q3 _ (Tropic.spot_intro q6 q14 6 q3 31 rfl rfl)
     (@Tropic.Op.subRow q6 q3 _))) _ q21
   have q23 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q19 _ q20) _ q22
   have q24 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) q13)
   have q25 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q6 q14 11 q13 31 rfl rfl) q24
   have q26 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11))) q25 2
   have q27 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q23) _ q26
   let q30 := Tropic.Step.two q6
   have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q14 q7 _ (@Tropic.spot_intro q6 q14 13 q7 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q14 12 _ 31 rfl rfl) q3 _ (Tropic.spot_intro q6 q14 6 q3 31 rfl rfl) (@Tropic.Op.subRow q6 q3 _)) _
     (@Tropic.Lin.rzNeg q6 q14 _ (@Tropic.Lin.radd q6 q14 q9 _ (@Tropic.spot_intro q6 q14 3 q9 31 rfl rfl) q7 _ (@Tropic.spot_intro q6 q14 13 q7 31 rfl rfl) q8 _ (@Tropic.spot_intro q6 q14 14 q8 31 rfl rfl) (@Tropic.Op.subRow q6 q8 q7)))
   have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q6 q14 _ (@Tropic.Lin.radd q6 q14 q12 _ (Tropic.spot_intro q6 q14 2 q12 31 rfl rfl) q3 _ (Tropic.spot_intro q6 q14 6 q3 31 rfl rfl) q2 _ (@Tropic.spot_intro q6 q14 9 q2 31 rfl rfl)
     (@Tropic.Op.subRow q6 q2 q3)) _ (@Tropic.Lin.radd q6 q14 q13 _ (Tropic.spot_intro q6 q14 11 q13 31 rfl rfl) q2 _ (@Tropic.spot_intro q6 q14 9 q2 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q14 12 _ 31 rfl rfl) rfl)) _ q31
   have q33 := Tropic.Lin.ofGood _ _ false q12 true _ _ (Tropic.spot_intro q6 q14 11 q13 31 rfl rfl) rfl
   have q34 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q12 _ q32) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11))) q33
   have q38 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v t.h) q11 q8) (@Iff.refl _) low
   have q50 := Tropic.Lin.ofGood _ _ true q9 false _ _ (@Tropic.spot_intro q6 q14 10 _ 31 rfl rfl) (@Tropic.Op.maxX q6 _ q13)
   have q62 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v t.h) q11 q10) (@Iff.refl _) up
   have q63 := Tropic.checked q6 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))))))) 31 rfl rfl
   have q65 := fun (q1 : ¬AlmostEq (Scale.v t.h) q2 q3) => have q37 := (fun (q36 : ¬Tropic.Cmp q6 (Scale.v t.h) q11 q12) => q1 (@Iff.mpr _ _ (@Iff.refl _) q36) :); have q39 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37)
     (Tropic.Step.cmp_z _ _ _ _ q38) :); have q41 := (fun (q35 : Tropic.Cmp q6 q30 q12 q8) => have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q14 14 q8 31 rfl rfl) _ _ (Tropic.spot_intro q6 q14 1 q11 31 rfl rfl)
     (@Iff.mp _ _ (@Iff.refl _) low) (Tropic.Step.cmp_link _ _ _ _ q35 q39) _ (@Tropic.Mag.plus q6 q14 _ _ (@Tropic.Mag.weak q6 q14 _ _ q11 _ (Tropic.spot_intro q6 q14 1 q11 31 rfl rfl) q12 _ (Tropic.spot_intro q6 q14 2 q12 31 rfl rfl)
     (Classical.byContradiction q37) (Tropic.Step.cmp_z _ _ _ _ q38) (@Tropic.Mag.rootMark q6 _)) _ (@Tropic.Mag.weak q6 q14 _ q30 q12 _ (Tropic.spot_intro q6 q14 2 q12 31 rfl rfl) q8 _ (Tropic.spot_intro q6 q14 14 q8 31 rfl rfl) q35 q39
     (@Tropic.Mag.twoMark q6 _))) (@Tropic.checked q6 q14 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q40 :) :); have q42 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q14 14 q8 31 rfl rfl) q41 :); have q46 := (fun
     (q29 : ¬Tropic.Cmp q6 q30 q12 q9) => have q43 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q14 3 q9 31 rfl rfl) q29 :); have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 14))) q42 (Tropic.Pack.spot (Nat.pow 31 3)) q43 :); (Tropic.Lin.finish q6 q14 false q12 false (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.spot_intro q6 q14 2 q12 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Pack.spot
     (Nat.pow 31 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 13))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 14))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))) (Tropic.Pack.spot (Nat.pow 31 3)))) (Tropic.Lin.plus _ _ _ _ _ q34 _ q44) 0
     (@Tropic.checked q6 q14 _ 31 rfl rfl) q39 :) :); have q47 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q46) q39 :); have q48 := (Tropic.Step.of_zero _ (Tropic.Op.sub q6 q8 q13) true (Tropic.Op.maxComp q6 q7 q13 q47) :);
     have q49 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (@Tropic.spot_intro q6 q14 15 _ 31 rfl rfl) q48 :); have q51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 10)) q50 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15))) q49 :);
     have q56 := (fun (q53 : Tropic.Good q6 true true q9) => have q54 := (Tropic.Step.sign_zero _ q9 (Tropic.Op.maxX q6 q7 q13) q53 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q46) q39 q54 :) :); have q58 := (fun
     (q4 : ¬Tropic.Promo q6 true q9 q10) => have q28 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q14 0 q10 31 rfl rfl) q4 :); have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 0))) q28 _ q51 :); (Tropic.Lin.finish q6 q14 true q9 true (Tropic.Pack.spot (Nat.pow 31 3)) (@Tropic.spot_intro q6 _ 3 q9 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 31 5)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Pack.spot (Nat.pow 31 7)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Pack.spot (Nat.pow 31 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3))
     (Tropic.Pack.spot (Nat.pow 31 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 15)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 14))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15)))))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q52) 0 (@Tropic.checked q6 q14 _ 31 rfl rfl) q56 :) :); have q59 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q58) :);
     have q60 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q14 1 q11 31 rfl rfl) _ _ (Tropic.spot_intro q6 q14 2 q12 31 rfl rfl) (Classical.byContradiction q37) (Tropic.Step.cmp_z _ _ _ _ q38) (Tropic.Mag.rootMark q6
     (Scale.v t.h)) :); have q61 := (Tropic.Mag.plus _ _ _ _ q60 _ (@Tropic.Mag.plus q6 q14 _ _ (@Tropic.Mag.weak q6 q14 _ q30 q12 _ (Tropic.spot_intro q6 q14 2 q12 31 rfl rfl) q9 _ (Tropic.spot_intro q6 q14 3 q9 31 rfl rfl)
     (Classical.byContradiction q46) q39 (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q14 _ q30 q9 _ (Tropic.spot_intro q6 q14 3 q9 31 rfl rfl) q10 _ (Tropic.spot_intro q6 q14 0 q10 31 rfl rfl) q59 q47 (@Tropic.Mag.twoMark q6 _))) :);
     have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q14 0 q10 31 rfl rfl) _ _ (Tropic.spot_intro q6 q14 1 q11 31 rfl rfl) q62 (Tropic.Step.cmp_link _ q30 _ _ q59 q47) _ q61 q63 :); (Tropic.Mag.finish _ _ q64 :)
   exact Classical.byContradiction q65)

theorem d_image (hf : a.Arrow b f f') {g g'} (hg : b.Arrow a g g')
    (h : g.comp f = Hom.id X) (U : X.Sub) (k : t.Speed := t.fast) :
    b.d (f.image U) k =ₐ[t.h.v] a.d U k := by
  simpa using hf.d_split hg h U ⊥ bot_le k

end Arrow

theorem d_prod (a : W.Bundle X X') (b : W.Bundle Y Y') (U : X.Sub) (V : Y.Sub)
    (k : t.Speed := t.fast) :
    (a ×ᵥ b).d (U.prod V) k =ₐ[t.h.v] a.d U k + b.d V k := by
  have h₁ := (a.arrow_inr b).d_image (a.arrow_snd b) (by ext; simp) V k
  have h₂ := (a.arrow_inl b).d_split (a.arrow_fst b) (by ext; simp)
    U ((Hom.inr ..).image V) (by simp [Hom.image_le_iff]) k
  have e : U.prod V = (Hom.inl ..).image U ⊔ (Hom.inr ..).image V := by
    ext; simp [_root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relImage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_hull, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Descends.mem_push, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relPreimage, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_after, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_dom, El.ext_iff, El.exists_pair]
  rw [e]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Scale.R.val (d (prod a b) (Hom.image (Hom.inl X Y) U ⊔ Hom.image (Hom.inr X Y) V) k)
   let q3 := Scale.R.val (d a U k)
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Tropic.Step.two q6
   let q8 := q2 - (q3 + Scale.R.val (d b V k))
   let q9 := Scale.R.val (d (prod a b) (Hom.image (Hom.inr X Y) V) k)
   let q10 := q3 + q9
   let q11 := q2 - q10
   let q12 := Tropic.Step.one q6
   let q13 := q9 - Scale.R.val (d b V k)
   let q14 : (Tropic.Basis q6) := { base := 19, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q11) fun h => q12) (Tropic.fork q6 2 (fun h => q8) (Tropic.fork q6 3 (fun h => q3) fun h => Scale.R.val (d b V k))))
                                      (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => q3 + Scale.R.val (d b V k)) fun h => q2) (Tropic.fork q6 7 (fun h => q13) (Tropic.fork q6 8 (fun h => q9) fun h => q10))) }
   have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q14 3 q3 19 rfl rfl) _ _ (Tropic.spot_intro q6 q14 8 q9 19 rfl rfl) _ _ (Tropic.spot_intro q6 q14 9 q10 19 rfl rfl) (@Eq.refl (Hy ℝ) q10)
   have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q14 0 q11 19 rfl rfl) _ _ (Tropic.spot_intro q6 q14 9 q10 19 rfl rfl) _ _ (Tropic.spot_intro q6 q14 6 q2 19 rfl rfl) (Tropic.Op.subRow q6 q2 q10)
   have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ (Tropic.Lin.rzNeg _ _ _ q16)
   have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 _ _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 7 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 4 _ 19 rfl rfl) q9 _ (@Tropic.spot_intro q6 _ 8 q9 19 rfl rfl)
     (@Tropic.Op.subRow q6 q9 _))) _ q17
   have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q6 _ _ (@Tropic.Lin.radd q6 _ q3 _ (@Tropic.spot_intro q6 _ 3 q3 19 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 4 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 5 _ 19 rfl rfl) rfl) _
     (@Tropic.Lin.radd q6 _ q8 _ (@Tropic.spot_intro q6 _ 2 q8 19 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 5 _ 19 rfl rfl) q2 _ (@Tropic.spot_intro q6 _ 6 q2 19 rfl rfl) (@Tropic.Op.subRow q6 q2 _))) _ q18
   have q23 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v t.h) q12 q11) (@Iff.refl _) h₂
   have q25 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v t.h) q12 q13) (@Iff.refl _) h₁
   have q28 := Tropic.checked q6 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) 19 rfl rfl
   have q39 := Tropic.checked q6 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) 19 rfl rfl
   have q41 := fun (q1 : ¬AlmostEq (Scale.v t.h) q2 (q3 + Scale.R.val (d b V k))) => have q22 := (fun (q21 : ¬Tropic.Cmp q6 (Scale.v t.h) q12 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q21) :); have q24 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q22) (Tropic.Step.cmp_z _ _ _ _ q23) :); have q26 := (Tropic.Mag.weak q6 q14 (Scale.v t.h) (Scale.v t.h) q12 (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q6 q14 1 q12 19 rfl rfl) q8 (Tropic.Pack.spot
     (Nat.pow 19 2)) (Tropic.spot_intro q6 q14 2 q8 19 rfl rfl) (Classical.byContradiction q22) (Tropic.Step.cmp_z _ _ _ _ q23) (Tropic.Mag.rootMark q6 (Scale.v t.h)) :); have q30 := (fun (q20 : Tropic.Cmp q6 q7 q8 q13) =>
     have q27 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q14 2 q8 19 rfl rfl) _ _ (Tropic.spot_intro q6 q14 7 q13 19 rfl rfl) q20 q24 (Tropic.Mag.twoMark q6 (Scale.v t.h)) :); have q29 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q6 q14 7 q13 19 rfl rfl) _ _ (Tropic.spot_intro q6 q14 1 q12 19 rfl rfl) q25 (Tropic.Step.cmp_link _ _ _ _ q20 q24) _ (Tropic.Mag.plus _ _ _ _ q26 _ q27) q28 :); (Tropic.Mag.finish _ _ q29 :) :);
     have q31 := (Tropic.Lin.ofSmall q6 q14 false q8 false q13 (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.spot_intro q6 q14 7 q13 19 rfl rfl) q30 :); have q36 := (fun (q4 : ¬Tropic.Cmp q6 q7 q8 q11) =>
     have q32 := (Tropic.Lin.ofSmall q6 q14 false q8 false q11 (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.spot_intro q6 q14 0 q11 19 rfl rfl) q4 :); have q33 := (Tropic.Lin.plus q6 q14 false q8 (Tropic.Pack.spot (Nat.pow 19 7)) q31
     (Tropic.Pack.spot (Nat.pow 19 0)) q32 :); have q34 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q8 _ q19) _ q33 :); (Tropic.Lin.finish q6 q14 false q8 false (Tropic.Pack.spot (Nat.pow 19 2))
     (@Tropic.spot_intro q6 _ 2 q8 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot
     (Nat.pow 19 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 0)))) q34 0 (@Tropic.checked q6 q14 _ 19 rfl rfl) q24 :) :);
     have q37 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) q24 :); have q38 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q14 2 q8 19 rfl rfl) _ _ (Tropic.spot_intro q6 q14 0 q11 19 rfl rfl)
     (Classical.byContradiction q36) q24 (Tropic.Mag.twoMark q6 (Scale.v t.h)) :); have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q14 0 q11 19 rfl rfl) _ _ (Tropic.spot_intro q6 q14 1 q12 19 rfl rfl) q23 q37 _
     (Tropic.Mag.plus _ _ _ _ q26 _ q38) q39 :); (Tropic.Mag.finish _ _ q40 :)
   exact Classical.byContradiction q41)

theorem vol_prod (a : W.Bundle X X') (b : W.Bundle Y Y')
    (k : t.Speed := t.fast) :
    (a ×ᵥ b).vol k =ₐ[t.h.v] a.vol k + b.vol k := by
  have e : (⊤ : X.Sub).prod (⊤ : Y.Sub) = ⊤ := by ext; simp
  simpa [e] using a.d_prod b ⊤ ⊤ k

section

variable (a b f)

theorem d_graphOver_lower (U : X.Sub) (k : t.Speed := t.fast) :
    a.d U k - a.pole b f k ≤ₐ[t.h.v] (a ×ᵥ b).d (f.graphOver U) k := by
  have h := (a.arrow_fst b).grade (f.graphOver ⊤) U k
  have e : (Hom.fst X Y).stop f.graph U = f.graphOver U := by
    ext; simp; exact and_comm
  rw [Hom.pass, Hom.fst_image_graphOver, top_sup_eq, d_top _ k,
    Hom.graphOver_top, e] at h
  unfold pole
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Scale.R.val (d a U k) - Scale.R.val (vol a k - d (prod a b) f.graph k)
   let q3 := Scale.R.val (d (prod a b) (Hom.graphOver f U) k)
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := q2 - q3
   let q8 := max q7 0
   let q9 := Tropic.Step.zero q6
   let q10 := Tropic.Op.sub q6 q8 q9
   let q11 := Scale.R.val (d (prod a b) f.graph k)
   let q12 := max (q11 + Scale.R.val (d a U k) - (q3 + Scale.R.val (vol a k))) 0
   let q13 := Tropic.Step.one q6
   let q14 : (Tropic.Basis q6) := { base := 33, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q12) fun h => q13) (Tropic.fork q6 2 (fun h => q8) fun h => q10)) (Tropic.fork q6 5 (Tropic.fork q6 4
                                      (fun h => Scale.R.val (vol a k) - q11) fun h => q11) (Tropic.fork q6 6 (fun h => Scale.R.val (vol a k)) fun h => q2))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => Scale.R.val
     (d a U k)) fun h => q7) (Tropic.fork q6 10 (fun h => q3) fun h => Tropic.Op.sub q6 q8 q7)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => q9) fun h => q11 + Scale.R.val (d a U k)) (Tropic.fork q6 14 (fun h => q3 + Scale.R.val
     (vol a k)) (Tropic.fork q6 15 (fun h => q11 + Scale.R.val (d a U k) - (q3 + Scale.R.val (vol a k))) fun h => Tropic.Op.sub q6 q12 (q11 + Scale.R.val (d a U k) - (q3 + Scale.R.val (vol a k))))))) }
   have q15 := Tropic.spot_intro q6 q14 4 (Scale.R.val (vol a k) - q11) 33 rfl rfl
   have q16 := Tropic.spot_intro q6 q14 6 (Scale.R.val (vol a k)) 33 rfl rfl
   have q17 := Tropic.Lin.radd _ _ _ _ q15 _ _ (Tropic.spot_intro q6 q14 5 q11 33 rfl rfl) _ _ q16 (Tropic.Op.subRow q6 (Scale.R.val (vol a k)) q11)
   have q18 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q6 q14 q2 _ (@Tropic.spot_intro q6 q14 7 q2 33 rfl rfl) _ _ q15 _ _ (@Tropic.spot_intro q6 q14 8 _ 33 rfl rfl) (@Tropic.Op.subRow q6 _ _))
   have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q14 _ (@Tropic.Lin.radd q6 q14 q7 _ (@Tropic.spot_intro q6 q14 9 q7 33 rfl rfl) q3 _ (@Tropic.spot_intro q6 q14 10 q3 33 rfl rfl) q2 _ (@Tropic.spot_intro q6 q14 7 q2 33 rfl rfl)
     (@Tropic.Op.subRow q6 q2 q3))) _ (@Tropic.Lin.radd q6 q14 _ _ (@Tropic.spot_intro q6 q14 11 _ 33 rfl rfl) q7 _ (@Tropic.spot_intro q6 q14 9 q7 33 rfl rfl) q8 _ (@Tropic.spot_intro q6 q14 2 q8 33 rfl rfl) (@Tropic.Op.subRow q6 q8 q7))
   have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q17 _ q18) _ q19
   have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q14 _ (@Tropic.Lin.radd q6 q14 q10 _ (@Tropic.spot_intro q6 q14 3 q10 33 rfl rfl) q9 _ (@Tropic.spot_intro q6 q14 12 q9 33 rfl rfl) q8 _
     (@Tropic.spot_intro q6 q14 2 q8 33 rfl rfl) (@Tropic.Op.subRow q6 q8 q9))) _ (@Tropic.Lin.rzNeg q6 q14 _ (@Tropic.Lin.radd q6 q14 q11 _ (Tropic.spot_intro q6 q14 5 q11 33 rfl rfl) _ _ (@Tropic.spot_intro q6 q14 8 _ 33 rfl rfl) _ _
     (@Tropic.spot_intro q6 q14 13 _ 33 rfl rfl) rfl))
   have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q14 _ _ (@Tropic.spot_intro q6 q14 15 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q6 q14 14 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q6 q14 13 _ 33 rfl rfl) (@Tropic.Op.subRow q6 _ _)) _
     (@Tropic.Lin.rzNeg q6 q14 _ (@Tropic.Lin.radd q6 q14 _ _ (@Tropic.spot_intro q6 q14 16 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q6 q14 15 _ 33 rfl rfl) q12 _ (@Tropic.spot_intro q6 q14 0 q12 33 rfl rfl) (@Tropic.Op.subRow q6 q12 _)))
   have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q14 q3 _ (@Tropic.spot_intro q6 q14 10 q3 33 rfl rfl) _ _ q16 _ _ (@Tropic.spot_intro q6 q14 14 _ 33 rfl rfl) rfl) _ q22
   have q24 := Tropic.Lin.rzPlus _ _ _ q20 _ (Tropic.Lin.rzPlus _ _ _ q21 _ q23)
   have q25 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q9)
   have q26 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q6 q14 12 q9 33 rfl rfl) q25
   have q27 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q24) (Tropic.Pack.spot (Nat.pow 33 12)) q26
   let q30 := Tropic.Step.two q6
   have q31 := Tropic.Lin.ofZero _ _ false q8 _ (@Tropic.Lin.rzNeg q6 q14 _ (@Tropic.Lin.radd q6 q14 q10 _ (@Tropic.spot_intro q6 q14 3 q10 33 rfl rfl) q9 _ (Tropic.spot_intro q6 q14 12 q9 33 rfl rfl) q8 _
     (Tropic.spot_intro q6 q14 2 q8 33 rfl rfl) (@Tropic.Op.subRow q6 q8 q9)))
   have q32 := Tropic.Lin.ofGood _ _ false q8 false _ _ (Tropic.spot_intro q6 q14 12 q9 33 rfl rfl) rfl
   have q37 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v t.h) q13 q12) (@Iff.refl _) h
   have q46 := Tropic.Lin.ofGood _ _ true q10 false _ _ (@Tropic.spot_intro q6 q14 16 _ 33 rfl rfl) (@Tropic.Op.maxX q6 _ q9)
   have q59 := Tropic.checked q6 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3))))))) 33 rfl rfl
   have q61 := fun (q1 : ¬AlmostLE (Scale.v t.h) q2 q3) => have q36 := (fun (q35 : ¬Tropic.Cmp q6 (Scale.v t.h) q13 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q35) :); have q38 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36)
     (Tropic.Step.cmp_z _ _ _ _ q37) :); have q40 := (fun (q29 : ¬Tropic.Cmp q6 q30 q8 q10) => have q33 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q14 3 q10 33 rfl rfl) q29 :); have q34 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 33 12)) q32 (Tropic.Pack.spot (Nat.pow 33 3)) q33 :); (Tropic.Lin.finish q6 q14 false q8 false (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.spot_intro q6 q14 2 q8 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.spot
     (Nat.pow 33 3)))) (Tropic.Lin.plus _ _ _ _ _ q31 _ q34) 0 (@Tropic.checked q6 q14 _ 33 rfl rfl) q38 :) :); have q42 := (fun (q28 : ¬Tropic.Good q6 false false (Tropic.Op.sub q6 q8 q7)) => Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q40) q38 (Tropic.Op.maxComp q6 q7 q9 q28) :); have q43 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q42) :); have q44 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _
     (@Tropic.spot_intro q6 q14 11 _ 33 rfl rfl) q43 :); have q52 := (fun (q49 : Tropic.Good q6 true true q10) => have q50 := (Tropic.Step.sign_zero _ q10 (Tropic.Op.maxY q6 q7 q9) q49 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q40) q38 q50 :) :); have q54 := (fun (q4 : ¬Tropic.Promo q6 true q10 q12) => have q45 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q14 0 q12 33 rfl rfl) q4 :);
     have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0))) q45 (Tropic.Pack.spot (Nat.pow 33 16)) q46 :); have q48 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 11))) q44 _ q47 :); (Tropic.Lin.finish q6 q14 true q10 true (Tropic.Pack.spot (Nat.pow 33 3)) (@Tropic.spot_intro q6 _ 3 q10 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9))
     (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.spot (Nat.pow 33 9))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 13)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 33 10)) (Tropic.Pack.spot (Nat.pow 33 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 15)) (Tropic.Pack.spot
     (Nat.pow 33 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 13)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 16)) (Tropic.Pack.spot (Nat.pow 33 15))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 0))))))))) (Tropic.Pack.spot (Nat.pow 33 12))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 11))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0))) (Tropic.Pack.spot
     (Nat.pow 33 16))))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q48) 0 (@Tropic.checked q6 q14 _ 33 rfl rfl) q52 :) :); have q55 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q54) :); have q56 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q40) q38 :); have q57 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q14 1 q13 33 rfl rfl) _ _ (Tropic.spot_intro q6 q14 2 q8 33 rfl rfl) (Classical.byContradiction q36) (Tropic.Step.cmp_z _ _ _ _ q37)
     (Tropic.Mag.rootMark q6 (Scale.v t.h)) :); have q58 := (Tropic.Mag.plus _ _ _ _ q57 _ (@Tropic.Mag.plus q6 q14 _ _ (@Tropic.Mag.weak q6 q14 _ q30 q8 _ (Tropic.spot_intro q6 q14 2 q8 33 rfl rfl) q10 _
     (Tropic.spot_intro q6 q14 3 q10 33 rfl rfl) (Classical.byContradiction q40) q38 (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q14 _ q30 q10 _ (Tropic.spot_intro q6 q14 3 q10 33 rfl rfl) q12 _
     (Tropic.spot_intro q6 q14 0 q12 33 rfl rfl) q55 q56 (@Tropic.Mag.twoMark q6 _))) :); have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q14 0 q12 33 rfl rfl) _ _ (Tropic.spot_intro q6 q14 1 q13 33 rfl rfl) q37
     (Tropic.Step.cmp_link _ q30 _ _ q55 q56) _ q58 q59 :); (Tropic.Mag.finish _ _ q60 :)
   exact Classical.byContradiction q61)

theorem d_graphOver_upper (U : X.Sub) (k : t.Speed := t.fast) :
    (a ×ᵥ b).d (f.graphOver U) k ≤ₐ[t.h.v] a.d U k := by
  have h := (a.arrow_fst b).push_d (f.graphOver U) k
  have e : f.graphOver U ⊓ (Hom.fst ..).ker = ⊥ := by
    ext x
    by_cases hx : x.fst = 0
    · simp [El.ext_iff, hx, eq_comm]
    · simp [El.ext_iff,hx]
  simpa [e] using h

theorem pole_nonneg (k : t.Speed := t.fast) :
    0 ≤ₐ[t.h.v] a.pole b f k := by
  have h := a.d_graphOver_upper b f ⊤ k
  rw [Hom.graphOver_top, d_top _ k] at h
  unfold pole
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := d (prod a b) f.graph k
   let q3 := Scale.R.val (vol a k - q2)
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := 0 - q3
   let q8 := max q7 0
   let q9 := Tropic.Step.zero q6
   let q10 := Tropic.Op.sub q6 q8 q9
   let q11 := max (Scale.R.val q2 - Scale.R.val (vol a k)) 0
   let q12 := Tropic.Step.one q6
   let q13 := Scale.R.val (vol a k) - Scale.R.val q2
   let q14 : (Tropic.Basis q6) := { base := 23, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q11) (Tropic.fork q6 1 (fun h => q12) fun h => q8)) (Tropic.fork q6 3 (fun h => q10) (Tropic.fork q6 4 (fun h => q13)
                                      fun h => Scale.R.val q2))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => Scale.R.val (vol a k)) (Tropic.fork q6 7 (fun h => q7) fun h => q9)) (Tropic.fork q6 9 (fun h => Tropic.Op.sub q6 q8 q7)
     (Tropic.fork q6 10 (fun h => Scale.R.val q2 - Scale.R.val (vol a k)) fun h => Tropic.Op.sub q6 q11 (Scale.R.val q2 - Scale.R.val (vol a k))))) }
   have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q14 7 q7 23 rfl rfl) _ _ (Tropic.spot_intro q6 q14 4 q13 23 rfl rfl) _ _ (Tropic.spot_intro q6 q14 8 q9 23 rfl rfl) (Tropic.Op.subRow q6 q9 q13)
   have q16 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q6 q14 9 _ 23 rfl rfl) _ _ (Tropic.spot_intro q6 q14 7 q7 23 rfl rfl) _ _ (Tropic.spot_intro q6 q14 2 q8 23 rfl rfl) (Tropic.Op.subRow q6 q8 q7)
   have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ q16
   have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 4 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 5 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 6 _ 23 rfl rfl) (@Tropic.Op.subRow q6 _ _)) _ q17
   have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q14 _ _ (@Tropic.spot_intro q6 q14 10 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q14 6 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q14 5 _ 23 rfl rfl) (@Tropic.Op.subRow q6 _ _)) _
     (@Tropic.Lin.rzNeg q6 q14 _ (@Tropic.Lin.radd q6 q14 _ _ (@Tropic.spot_intro q6 q14 11 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q14 10 _ 23 rfl rfl) q11 _ (@Tropic.spot_intro q6 q14 0 q11 23 rfl rfl) (@Tropic.Op.subRow q6 q11 _)))
   have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q14 _ (@Tropic.Lin.radd q6 q14 q10 _ (@Tropic.spot_intro q6 q14 3 q10 23 rfl rfl) q9 _ (Tropic.spot_intro q6 q14 8 q9 23 rfl rfl) q8 _ (Tropic.spot_intro q6 q14 2 q8 23 rfl rfl)
     (@Tropic.Op.subRow q6 q8 q9))) _ q19
   have q21 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q20)
   let q24 := Tropic.Step.two q6
   have q25 := Tropic.Lin.ofZero _ _ false q8 _ (@Tropic.Lin.rzNeg q6 q14 _ (@Tropic.Lin.radd q6 q14 q10 _ (@Tropic.spot_intro q6 q14 3 q10 23 rfl rfl) q9 _ (Tropic.spot_intro q6 q14 8 q9 23 rfl rfl) q8 _
     (Tropic.spot_intro q6 q14 2 q8 23 rfl rfl) (@Tropic.Op.subRow q6 q8 q9)))
   have q26 := Tropic.Lin.ofGood _ _ false q8 false _ _ (Tropic.spot_intro q6 q14 8 q9 23 rfl rfl) rfl
   have q31 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v t.h) q12 q11) (@Iff.refl _) h
   have q41 := Tropic.Lin.ofGood _ _ true q10 false _ _ (@Tropic.spot_intro q6 q14 11 _ 23 rfl rfl) (@Tropic.Op.maxX q6 _ q9)
   have q53 := Tropic.checked q6 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))))))) 23 rfl rfl
   have q55 := fun (q1 : ¬AlmostLE (Scale.v t.h) 0 q3) => have q30 := (fun (q29 : ¬Tropic.Cmp q6 (Scale.v t.h) q12 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q29) :); have q32 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30)
     (Tropic.Step.cmp_z _ _ _ _ q31) :); have q34 := (fun (q23 : ¬Tropic.Cmp q6 q24 q8 q10) => have q27 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q14 3 q10 23 rfl rfl) q23 :); have q28 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 23 8)) q26 (Tropic.Pack.spot (Nat.pow 23 3)) q27 :); (Tropic.Lin.finish q6 q14 false q8 false (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q6 q14 2 q8 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot
     (Nat.pow 23 3)))) (Tropic.Lin.plus _ _ _ _ _ q25 _ q28) 0 (@Tropic.checked q6 q14 _ 23 rfl rfl) q32 :) :); have q36 := (fun (q22 : ¬Tropic.Good q6 false false (Tropic.Op.sub q6 q8 q7)) => Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q34) q32 (Tropic.Op.maxComp q6 q7 q9 q22) :); have q37 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q36) :); have q38 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _
     (@Tropic.spot_intro q6 q14 9 _ 23 rfl rfl) q37 :); have q39 := (Tropic.Lin.plus _ _ _ _ _ q21 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) q38 :); have q46 := (fun (q43 : Tropic.Good q6 true true q10) =>
     have q44 := (Tropic.Step.sign_zero _ q10 (Tropic.Op.maxY q6 q7 q9) q43 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) q32 q44 :) :); have q48 := (fun (q4 : ¬Tropic.Promo q6 true q10 q11) =>
     have q40 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q14 0 q11 23 rfl rfl) q4 :); have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q40 (Tropic.Pack.spot (Nat.pow 23 11)) q41 :);
     (Tropic.Lin.finish q6 q14 true q10 true (Tropic.Pack.spot (Nat.pow 23 3)) (@Tropic.spot_intro q6 _ 3 q10 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7))
     (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))
     (Tropic.Pack.spot (Nat.pow 23 11)))) (Tropic.Lin.plus _ _ _ _ _ q39 _ q42) 0 (@Tropic.checked q6 q14 _ 23 rfl rfl) q46 :) :); have q49 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q48) :);
     have q50 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) q32 :); have q51 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q14 1 q12 23 rfl rfl) _ _ (Tropic.spot_intro q6 q14 2 q8 23 rfl rfl)
     (Classical.byContradiction q30) (Tropic.Step.cmp_z _ _ _ _ q31) (Tropic.Mag.rootMark q6 (Scale.v t.h)) :); have q52 := (Tropic.Mag.plus _ _ _ _ q51 _ (@Tropic.Mag.plus q6 q14 _ _ (@Tropic.Mag.weak q6 q14 _ q24 q8 _
     (Tropic.spot_intro q6 q14 2 q8 23 rfl rfl) q10 _ (Tropic.spot_intro q6 q14 3 q10 23 rfl rfl) (Classical.byContradiction q34) q32 (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q14 _ q24 q10 _
     (Tropic.spot_intro q6 q14 3 q10 23 rfl rfl) q11 _ (Tropic.spot_intro q6 q14 0 q11 23 rfl rfl) q49 q50 (@Tropic.Mag.twoMark q6 _))) :); have q54 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q14 0 q11 23 rfl rfl) _ _
     (Tropic.spot_intro q6 q14 1 q12 23 rfl rfl) q31 (Tropic.Step.cmp_link _ q24 _ _ q49 q50) _ q52 q53 :); (Tropic.Mag.finish _ _ q54 :)
   exact Classical.byContradiction q55)

omit [C.Compact] [W.Graded] in
private theorem graph_cuts (U : X.Sub) (V : Y.Sub) :
    (Hom.snd X Y).stop (f.graphOver U) V = f.graphOver (f.stop U V) ∧
    (Hom.snd X Y).pass (f.graphOver U) V = f.pass U V := by
  constructor
  · ext x
    by_cases h : f x.fst = x.snd <;> simp [h]
  · simp [Hom.pass]

/-- Grading inequality for general maps. The cost is controlled by pole. -/
theorem grade (U : X.Sub) (V : Y.Sub) (k : t.Speed := t.fast) :
    a.d U k + b.d V k ≤ₐ[t.h.v]
      a.d (f.stop U V) k + b.d (f.pass U V) k + a.pole b f k := by
  have h := (a.arrow_snd b).grade (f.graphOver U) V k
  rw [(graph_cuts f U V).1,(graph_cuts f U V).2] at h
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := Scale.R.val (d a (Hom.stop f U V) k)
   let q3 := Scale.R.val (d b (Hom.pass f U V) k)
   let q4 := q2 + q3
   let q5 := q4 + Scale.R.val (pole a b f k)
   have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
   let q9 := Scale.R.val (d a U k) + Scale.R.val (d b V k) - q5
   let q10 := max q9 0
   let q11 := Tropic.Step.zero q8
   let q12 := Tropic.Op.sub q8 q10 q11
   let q13 := Scale.R.val (d (prod a b) (Hom.graphOver f (Hom.stop f U V)) k)
   let q14 := max (q13 - q2) 0
   let q15 := Tropic.Step.one q8
   let q16 : (Tropic.Basis q8) := { base := 55, env := Tropic.fork q8 13 (Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q14) (Tropic.fork q8 1 (fun h => q15) fun h => q10)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => q12)
                                      fun h => Scale.R.val (d a U k)) (Tropic.fork q8 5 (fun h => Scale.R.val (d b V k)) fun h => Scale.R.val (d a U k) + Scale.R.val (d b V k)))) (Tropic.fork q8 9 (Tropic.fork q8 7 (fun h => q2)
                                      (Tropic.fork q8 8 (fun h => q3) fun h => q4)) (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => Scale.R.val (pole a b f k)) fun h => q5) (Tropic.fork q8 12 (fun h => q9) fun h =>
                                      Tropic.Op.sub q8 q10 q9)))) (Tropic.fork q8 20 (Tropic.fork q8 16 (Tropic.fork q8 14 (fun h => q11) (Tropic.fork q8 15 (fun h => Scale.R.val (d (prod a b) (Hom.graphOver f U) k)) fun h => Scale.R.val (d
     (prod a b) (Hom.graphOver f U) k) + Scale.R.val (d b V k))) (Tropic.fork q8 18 (Tropic.fork q8 17 (fun h => q13) fun h => q13 + q3) (Tropic.fork q8 19 (fun h => Scale.R.val (d (prod a b) (Hom.graphOver f U) k) + Scale.R.val
     (d b V k) - (q13 + q3)) fun h => Tropic.Op.sub q8 (max (Scale.R.val (d (prod a b) (Hom.graphOver f U) k) + Scale.R.val (d b V k) - (q13 + q3)) 0) (Scale.R.val (d (prod a b) (Hom.graphOver f U) k) + Scale.R.val
     (d b V k) - (q13 + q3))))) (Tropic.fork q8 23 (Tropic.fork q8 21 (fun h => max (Scale.R.val (d (prod a b) (Hom.graphOver f U) k) + Scale.R.val (d b V k) - (q13 + q3)) 0) (Tropic.fork q8 22 (fun h => Scale.R.val (d a U k) - Scale.R.val
     (pole a b f k)) fun h => Scale.R.val (d a U k) - Scale.R.val (pole a b f k) - Scale.R.val (d (prod a b) (Hom.graphOver f U) k))) (Tropic.fork q8 25 (Tropic.fork q8 24 (fun h => Tropic.Op.sub q8 (max (Scale.R.val (d a U k) - Scale.R.val
     (pole a b f k) - Scale.R.val (d (prod a b) (Hom.graphOver f U) k)) 0) (Scale.R.val (d a U k) - Scale.R.val (pole a b f k) - Scale.R.val (d (prod a b) (Hom.graphOver f U) k))) fun h => max (Scale.R.val (d a U k) - Scale.R.val
     (pole a b f k) - Scale.R.val (d (prod a b) (Hom.graphOver f U) k)) 0) (Tropic.fork q8 26 (fun h => q13 - q2) fun h => Tropic.Op.sub q8 q14 (q13 - q2))))) }
   have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q16 7 q2 55 rfl rfl) _ _ (Tropic.spot_intro q8 q16 8 q3 55 rfl rfl) _ _ (Tropic.spot_intro q8 q16 9 q4 55 rfl rfl) (@Eq.refl (Hy ℝ) q4)
   have q18 := Tropic.spot_intro q8 q16 10 (Scale.R.val (pole a b f k)) 55 rfl rfl
   have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q16 9 q4 55 rfl rfl) _ _ q18 _ _ (Tropic.spot_intro q8 q16 11 q5 55 rfl rfl) rfl
   have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q17) _ (Tropic.Lin.rzNeg _ _ _ q19)
   have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 _ _ _ (@Tropic.spot_intro q8 _ 4 _ 55 rfl rfl) _ _ (@Tropic.spot_intro q8 _ 5 _ 55 rfl rfl) _ _ (@Tropic.spot_intro q8 _ 6 _ 55 rfl rfl) rfl) _ q20
   have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q16 _ (@Tropic.Lin.radd q8 q16 q9 _ (@Tropic.spot_intro q8 q16 12 q9 55 rfl rfl) q5 _ (Tropic.spot_intro q8 q16 11 q5 55 rfl rfl) _ _ (@Tropic.spot_intro q8 q16 6 _ 55 rfl rfl)
     (@Tropic.Op.subRow q8 _ q5))) _ (@Tropic.Lin.radd q8 q16 _ _ (@Tropic.spot_intro q8 q16 13 _ 55 rfl rfl) q9 _ (@Tropic.spot_intro q8 q16 12 q9 55 rfl rfl) q10 _ (@Tropic.spot_intro q8 q16 2 q10 55 rfl rfl)
     (@Tropic.Op.subRow q8 q10 q9))
   have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q16 _ (@Tropic.Lin.radd q8 q16 q12 _ (@Tropic.spot_intro q8 q16 3 q12 55 rfl rfl) q11 _ (@Tropic.spot_intro q8 q16 14 q11 55 rfl rfl) q10 _
     (@Tropic.spot_intro q8 q16 2 q10 55 rfl rfl) (@Tropic.Op.subRow q8 q10 q11))) _ (@Tropic.Lin.rzNeg q8 q16 _ (@Tropic.Lin.radd q8 q16 _ _ (@Tropic.spot_intro q8 q16 15 _ 55 rfl rfl) _ _ (@Tropic.spot_intro q8 q16 5 _ 55 rfl rfl) _ _
     (@Tropic.spot_intro q8 q16 16 _ 55 rfl rfl) rfl))
   have q24 := Tropic.Lin.rzPlus _ _ _ q21 _ (Tropic.Lin.rzPlus _ _ _ q22 _ q23)
   have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q16 _ (@Tropic.Lin.radd q8 q16 _ _ (@Tropic.spot_intro q8 q16 20 _ 55 rfl rfl) _ _ (@Tropic.spot_intro q8 q16 19 _ 55 rfl rfl) _ _ (@Tropic.spot_intro q8 q16 21 _ 55 rfl rfl)
     (@Tropic.Op.subRow q8 _ _))) _ (@Tropic.Lin.radd q8 q16 _ _ (@Tropic.spot_intro q8 q16 22 _ 55 rfl rfl) _ _ q18 _ _ (@Tropic.spot_intro q8 q16 4 _ 55 rfl rfl) (@Tropic.Op.subRow q8 _ _))
   have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q8 q16 _ (@Tropic.Lin.radd q8 q16 q13 _ (@Tropic.spot_intro q8 q16 17 q13 55 rfl rfl) q3 _ (Tropic.spot_intro q8 q16 8 q3 55 rfl rfl) _ _
     (@Tropic.spot_intro q8 q16 18 _ 55 rfl rfl) rfl) _ (@Tropic.Lin.radd q8 q16 _ _ (@Tropic.spot_intro q8 q16 19 _ 55 rfl rfl) _ _ (@Tropic.spot_intro q8 q16 18 _ 55 rfl rfl) _ _ (@Tropic.spot_intro q8 q16 16 _ 55 rfl rfl)
     (@Tropic.Op.subRow q8 _ _))) _ q25
   have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q16 _ _ (@Tropic.spot_intro q8 q16 23 _ 55 rfl rfl) _ _ (@Tropic.spot_intro q8 q16 15 _ 55 rfl rfl) _ _ (@Tropic.spot_intro q8 q16 22 _ 55 rfl rfl) (@Tropic.Op.subRow q8 _ _)) _
     (@Tropic.Lin.rzNeg q8 q16 _ (@Tropic.Lin.radd q8 q16 _ _ (@Tropic.spot_intro q8 q16 24 _ 55 rfl rfl) _ _ (@Tropic.spot_intro q8 q16 23 _ 55 rfl rfl) _ _ (@Tropic.spot_intro q8 q16 25 _ 55 rfl rfl) (@Tropic.Op.subRow q8 _ _)))
   have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q16 _ _ (@Tropic.spot_intro q8 q16 26 _ 55 rfl rfl) q2 _ (Tropic.spot_intro q8 q16 7 q2 55 rfl rfl) q13 _ (@Tropic.spot_intro q8 q16 17 q13 55 rfl rfl)
     (@Tropic.Op.subRow q8 q13 q2)) _ (@Tropic.Lin.rzNeg q8 q16 _ (@Tropic.Lin.radd q8 q16 _ _ (@Tropic.spot_intro q8 q16 27 _ 55 rfl rfl) _ _ (@Tropic.spot_intro q8 q16 26 _ 55 rfl rfl) q14 _ (@Tropic.spot_intro q8 q16 0 q14 55 rfl rfl)
     (@Tropic.Op.subRow q8 q14 _)))
   have q29 := Tropic.Lin.rzPlus _ _ _ q26 _ (Tropic.Lin.rzPlus _ _ _ q27 _ q28)
   have q30 := Tropic.Lin.ofZero _ _ true q12 _ (Tropic.Lin.rzPlus _ _ _ q24 _ q29)
   have q31 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q11)
   have q32 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q8 q16 14 q11 55 rfl rfl) q31
   have q33 := Tropic.Lin.plus _ _ _ _ _ q30 (Tropic.Pack.spot (Nat.pow 55 14)) q32
   let q36 := Tropic.Step.two q8
   have q37 := Tropic.Lin.ofZero _ _ false q10 _ (@Tropic.Lin.rzNeg q8 q16 _ (@Tropic.Lin.radd q8 q16 q12 _ (@Tropic.spot_intro q8 q16 3 q12 55 rfl rfl) q11 _ (Tropic.spot_intro q8 q16 14 q11 55 rfl rfl) q10 _
     (Tropic.spot_intro q8 q16 2 q10 55 rfl rfl) (@Tropic.Op.subRow q8 q10 q11)))
   have q38 := Tropic.Lin.ofGood _ _ false q10 false _ _ (Tropic.spot_intro q8 q16 14 q11 55 rfl rfl) rfl
   have q43 := @d_graphOver_upper _ _ _ _ _ _ _ X Y X' Y' a b qi1 qi2 f (Hom.stop f U V) k
   have q44 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v t.h) q15 q14) (@Iff.refl _) q43
   have q64 := Tropic.Lin.ofGood _ _ true q12 false _ _ (@Tropic.spot_intro q8 q16 20 _ 55 rfl rfl) (@Tropic.Op.maxX q8 _ q11)
   have q67 := Tropic.Lin.ofGood _ _ true q12 false _ _ (@Tropic.spot_intro q8 q16 27 _ 55 rfl rfl) (@Tropic.Op.maxX q8 _ q11)
   have q69 := Tropic.Lin.ofGood _ _ true q12 false _ _ (@Tropic.spot_intro q8 q16 24 _ 55 rfl rfl) (@Tropic.Op.maxX q8 _ q11)
   have q81 := Tropic.checked q8 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 3))))))) 55 rfl rfl
   have q83 := fun (q1 : ¬AlmostLE (Scale.v t.h) (Scale.R.val (d a U k) + Scale.R.val (d b V k)) q5) => have q42 := (fun (q41 : ¬Tropic.Cmp q8 (Scale.v t.h) q15 q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q41) :);
     have q45 := (Tropic.Step.cmp_link q8 (Scale.v t.h) q15 q10 (Classical.byContradiction q42) (Tropic.Step.cmp_z _ _ _ _ q44) :); have q47 := (fun (q35 : ¬Tropic.Cmp q8 q36 q10 q12) => have q39 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q8 q16 3 q12 55 rfl rfl) q35 :); have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 55 14)) q38 (Tropic.Pack.spot (Nat.pow 55 3)) q39 :); (Tropic.Lin.finish q8 q16 false q10 false (Tropic.Pack.spot
     (Nat.pow 55 2)) (Tropic.spot_intro q8 q16 2 q10 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 3)) (Tropic.Pack.spot (Nat.pow 55 14))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 55 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 14)) (Tropic.Pack.spot (Nat.pow 55 3)))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q40) 0 (@Tropic.checked q8 q16 _ 55 rfl rfl) q45 :) :); have q49 := (fun
     (q34 : ¬Tropic.Good q8 false false (Tropic.Op.sub q8 q10 q9)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q47) q45 (Tropic.Op.maxComp q8 q9 q11 q34) :); have q50 := (Tropic.Step.of_zero _ _ true
     (Classical.byContradiction q49) :); have q51 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ (@Tropic.spot_intro q8 q16 13 _ 55 rfl rfl) q50 :); have q53 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q16 1 q15 55 rfl rfl) _ _
     (Tropic.spot_intro q8 q16 2 q10 55 rfl rfl) (Classical.byContradiction q42) (Tropic.Step.cmp_z _ _ _ _ q44) (Tropic.Mag.rootMark q8 (Scale.v t.h)) :); have q56 := (fun (q52 : Tropic.Promo q8 true q12 (max (Scale.R.val (d (prod a b)
     (Hom.graphOver f U) k) + Scale.R.val (d b V k) - (q13 + q3)) 0)) => have q54 := (Tropic.Mag.plus _ _ _ _ q53 _ (@Tropic.Mag.plus q8 q16 _ _ (@Tropic.Mag.weak q8 q16 _ q36 q10 _ (Tropic.spot_intro q8 q16 2 q10 55 rfl rfl) q12 _
     (Tropic.spot_intro q8 q16 3 q12 55 rfl rfl) (Classical.byContradiction q47) q45 (@Tropic.Mag.twoMark q8 _)) _ (@Tropic.Mag.weak q8 q16 _ q36 q12 _ (Tropic.spot_intro q8 q16 3 q12 55 rfl rfl) _ _
     (@Tropic.spot_intro q8 q16 21 _ 55 rfl rfl) (@Tropic.Step.promo_cmp q8 q12 _ _ q52) (@Tropic.Step.cmp_link q8 q36 q10 q12 (Classical.byContradiction q47) q45) (@Tropic.Mag.twoMark q8 _))) :);
     have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 q16 21 _ 55 rfl rfl) _ _ (Tropic.spot_intro q8 q16 1 q15 55 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h) (@Tropic.Step.cmp_link q8 q36 q12 _
     (@Tropic.Step.promo_cmp q8 q12 _ _ q52) (@Tropic.Step.cmp_link q8 q36 q10 q12 (Classical.byContradiction q47) q45)) _ q54 (@Tropic.checked q8 q16 _ 55 rfl rfl) :); (Tropic.Mag.finish _ _ q55 :) :);
     have q57 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q8 q16 21 _ 55 rfl rfl) q56 :); have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 13))) q51 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 21))) q57 :); have q62 := (fun (q59 : Tropic.Promo q8 true q12 (max (Scale.R.val (d a U k) - Scale.R.val (pole a b f k) - Scale.R.val (d (prod a b) (Hom.graphOver f U) k)) 0)) => have q60 := (Tropic.Mag.plus _ _ _ _ q53 _
     (@Tropic.Mag.plus q8 q16 _ _ (@Tropic.Mag.weak q8 q16 _ q36 q10 _ (Tropic.spot_intro q8 q16 2 q10 55 rfl rfl) q12 _ (Tropic.spot_intro q8 q16 3 q12 55 rfl rfl) (Classical.byContradiction q47) q45 (@Tropic.Mag.twoMark q8 _)) _
     (@Tropic.Mag.weak q8 q16 _ q36 q12 _ (Tropic.spot_intro q8 q16 3 q12 55 rfl rfl) _ _ (@Tropic.spot_intro q8 q16 25 _ 55 rfl rfl) (@Tropic.Step.promo_cmp q8 q12 _ _ q59) (@Tropic.Step.cmp_link q8 q36 q10 q12
     (Classical.byContradiction q47) q45) (@Tropic.Mag.twoMark q8 _))) :); have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 q16 25 _ 55 rfl rfl) _ _ (Tropic.spot_intro q8 q16 1 q15 55 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
     (@d_graphOver_lower G κC C κH H t W X Y X' Y' a b qi1 qi2 f U k)) (@Tropic.Step.cmp_link q8 q36 q12 _ (@Tropic.Step.promo_cmp q8 q12 _ _ q59) (@Tropic.Step.cmp_link q8 q36 q10 q12 (Classical.byContradiction q47) q45)) _ q60
     (@Tropic.checked q8 q16 _ 55 rfl rfl) :); (Tropic.Mag.finish _ _ q61 :) :); have q63 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q8 q16 25 _ 55 rfl rfl) q62 :); have q65 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 55 20)) q64 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 25))) q63 :); have q75 := (fun (q72 : Tropic.Good q8 true true q12) => have q73 := (Tropic.Step.sign_zero _ q12 (Tropic.Op.maxY q8 q9 q11) q72 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q47) q45 q73 :) :); have q77 := (fun (q6 : ¬Tropic.Promo q8 true q12 q14) => have q66 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q16 0 q14 55 rfl rfl) q6 :);
     have q68 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 0))) q66 (Tropic.Pack.spot (Nat.pow 55 27)) q67 :); have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 55 24)) q69 _ q68 :);
     have q71 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q33 _ q58) _ (Tropic.Lin.plus _ _ _ _ _ q65 _ q70) :); (Tropic.Lin.finish q8 q16 true q12 true (Tropic.Pack.spot (Nat.pow 55 3))
     (@Tropic.spot_intro q8 _ 3 q12 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 4))
     (Tropic.Pack.spot (Nat.pow 55 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 7)) (Tropic.Pack.spot (Nat.pow 55 8)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 9))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 9)) (Tropic.Pack.spot (Nat.pow 55 10))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 11))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 12)) (Tropic.Pack.spot (Nat.pow 55 11))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 13)) (Tropic.Pack.spot (Nat.pow 55 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 3)) (Tropic.Pack.spot (Nat.pow 55 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 15))
     (Tropic.Pack.spot (Nat.pow 55 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 16)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 17))
     (Tropic.Pack.spot (Nat.pow 55 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 18)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 19)) (Tropic.Pack.spot (Nat.pow 55 18))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 16))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 20)) (Tropic.Pack.spot (Nat.pow 55 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 21)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 22)) (Tropic.Pack.spot (Nat.pow 55 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 55 23)) (Tropic.Pack.spot (Nat.pow 55 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 22)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 24)) (Tropic.Pack.spot
     (Nat.pow 55 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 25)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 26)) (Tropic.Pack.spot (Nat.pow 55 7))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 17)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 27)) (Tropic.Pack.spot (Nat.pow 55 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 0))))))))) (Tropic.Pack.spot
     (Nat.pow 55 14))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 21))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 20)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 55 25)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 24)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 0))) (Tropic.Pack.spot (Nat.pow 55 27)))))) q71 0
     (@Tropic.checked q8 q16 _ 55 rfl rfl) q75 :) :); have q78 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q77) :); have q79 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q47) q45 :);
     have q80 := (Tropic.Mag.plus _ _ _ _ q53 _ (@Tropic.Mag.plus q8 q16 _ _ (@Tropic.Mag.weak q8 q16 _ q36 q10 _ (Tropic.spot_intro q8 q16 2 q10 55 rfl rfl) q12 _ (Tropic.spot_intro q8 q16 3 q12 55 rfl rfl)
     (Classical.byContradiction q47) q45 (@Tropic.Mag.twoMark q8 _)) _ (@Tropic.Mag.weak q8 q16 _ q36 q12 _ (Tropic.spot_intro q8 q16 3 q12 55 rfl rfl) q14 _ (Tropic.spot_intro q8 q16 0 q14 55 rfl rfl) q78 q79
     (@Tropic.Mag.twoMark q8 _))) :); have q82 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q16 0 q14 55 rfl rfl) _ _ (Tropic.spot_intro q8 q16 1 q15 55 rfl rfl) q44 (Tropic.Step.cmp_link _ q36 _ _ q78 q79) _ q80 q81 :);
     (Tropic.Mag.finish _ _ q82 :)
   exact Classical.byContradiction q83)

/-- Grade including rebate for affordable inputs. -/
theorem grade_rebate (U : X.Sub) (V : Y.Sub)
    (uu : t.r.Mod (a.d U)) (vv : t.r.Mod (b.d V)) (pp : t.r.Mod (a.pole b f)) :
    a.d U + b.d V + a.rebate b f U V ≤ₐ[t.r.v]
      a.d (f.stop U V) + b.d (f.pass U V) + a.pole b f := by
  have low := a.d_graphOver_lower b f U
  have h := (a.arrow_snd b).grade_rebate (f.graphOver U) V (by (set_option backward.isDefEq.respectTransparency false in
                                                                rename_i qi1 qi2
                                                                let q2 := Scale.R.val (d (prod a b) (Hom.graphOver f U))
                                                                have q3 := @mod_cap _ _ _ _ _ _ _ X X' a qi1 (@Graded.toSound _ _ _ _ _ _ _ qi2)
                                                                have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                let q7 := Scale.R.val (d a U)
                                                                let q8 := Tropic.Op.sub q6 q7 (Scale.R.val (cap a))
                                                                let q11 := Tropic.Step.two q6
                                                                let q12 := Scale.R.val (cap (prod a b))
                                                                let q13 := Tropic.Op.sub q6 q2 q12
                                                                let q14 : (Tropic.Basis q6) := { base := 23, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) (Tropic.fork q6 1 (fun h => q2) fun h =>
                                                                                                   Scale.R.val (cap a))) (Tropic.fork q6 3 (fun h => q13) (Tropic.fork q6 4 (fun h => q8) fun h => q7))) (Tropic.fork q6 8 (Tropic.fork q6 6
                                                                  (fun h => q7 - Scale.R.val (pole a b f)) (Tropic.fork q6 7 (fun h => Scale.R.val (pole a b f)) fun h => q7 - Scale.R.val (pole a b f) - q2)) (Tropic.fork q6 9 (fun h =>
                                                                  Tropic.Op.sub q6 (max (q7 - Scale.R.val (pole a b f) - q2) 0) (q7 - Scale.R.val (pole a b f) - q2)) (Tropic.fork q6 10 (fun h => max (q7 - Scale.R.val (pole a b f) - q2) 0)
                                                                  fun h => q12))) }
                                                                have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q14 3 q13 23 rfl rfl) _ _ (Tropic.spot_intro q6 q14 11 q12 23 rfl rfl) _ _ (Tropic.spot_intro q6 q14 1 q2 23 rfl rfl)
                                                                  (Tropic.Op.subRow q6 q2 q12)
                                                                have q16 := Tropic.spot_intro q6 q14 2 (Scale.R.val (cap a)) 23 rfl rfl
                                                                have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q14 4 q8 23 rfl rfl) _ _ q16 _ _ (Tropic.spot_intro q6 q14 5 q7 23 rfl rfl) (Tropic.Op.subRow q6 q7 (Scale.R.val
                                                                  (cap a)))
                                                                have q18 := Tropic.Lin.rzPlus _ _ _ q15 _ (Tropic.Lin.rzNeg _ _ _ q17)
                                                                have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 _ _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 9 _ 23 rfl rfl) _ _
                                                                  (@Tropic.spot_intro q6 _ 8 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 10 _ 23 rfl rfl) (@Tropic.Op.subRow q6 _ _))) _ q18
                                                                have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q6 _ _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 6 _ 23 rfl rfl) _ _
                                                                  (@Tropic.spot_intro q6 _ 7 _ 23 rfl rfl) q7 _ (@Tropic.spot_intro q6 _ 5 q7 23 rfl rfl) (@Tropic.Op.subRow q6 q7 _)) _ (@Tropic.Lin.radd q6 _ _ _
                                                                  (@Tropic.spot_intro q6 _ 8 _ 23 rfl rfl) q2 _ (@Tropic.spot_intro q6 _ 1 q2 23 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 6 _ 23 rfl rfl) (@Tropic.Op.subRow q6 _ q2))) _ q19
                                                                have q21 := Tropic.spot_intro q6 q14 7 (Scale.R.val (pole a b f)) 23 rfl rfl
                                                                have q23 := Tropic.spot_intro q6 q14 0 (Tropic.Step.one q6) 23 rfl rfl
                                                                have q26 := @mod_cap _ _ _ _ _ _ _ (Obj.prod X Y) (fun p => Obj.prod (X' p) (Y' p)) (prod a b) qi1 (@Graded.toSound _ _ _ _ _ _ _ qi2)
                                                                have q59 := Tropic.Lin.ofGood _ _ true q13 false _ _ (@Tropic.spot_intro q6 q14 9 _ 23 rfl rfl) (@Tropic.Op.maxX q6 _ _)
                                                                have q81 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v t.h) (Tropic.Step.one q6) (max (q7 - Scale.R.val (pole a b f) - q2) 0)) (@Iff.refl _) low
                                                                have q82 := Tropic.checked q6 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus
                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                  (Nat.pow 23 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.swap
                                                                  (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))))) 23 rfl rfl
                                                                have q97 := Tropic.checked q6 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus
                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                  (Nat.pow 23 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.swap
                                                                  (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))))) 23 rfl rfl
                                                                have q99 := fun (q1 : ¬Scale.Mod t.r q2) => have q27 := (Tropic.Step.cmp_z q6 (Scale.v t.r) q2 (Tropic.Step.one q6) q1 :); have q31 := (fun (q25 : Tropic.Cmp q6 q11 q2 q12) =>
                                                                  have q28 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q14 11 q12 23 rfl rfl) _ _ q23 q26 (Tropic.Step.cmp_link _ _ _ _ q25 q27) (Tropic.Mag.rootMark q6
                                                                  (Scale.v t.r)) :); have q29 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q14 1 q2 23 rfl rfl) _ _ (Tropic.spot_intro q6 q14 11 q12 23 rfl rfl) q25 q27
                                                                  (Tropic.Mag.twoMark q6 (Scale.v t.r)) :); have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ q23 _ _ (Tropic.spot_intro q6 q14 1 q2 23 rfl rfl) q1 (@Tropic.Step.cmp_z q6 _ _ _
                                                                  (@Iff.mp _ _ (@Iff.refl _) low)) _ (Tropic.Mag.plus _ _ _ _ q28 _ q29) (@Tropic.checked q6 q14 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q30 :) :);
                                                                  have q32 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q14 11 q12 23 rfl rfl) q31 :); have q37 := (fun (q24 : ¬Tropic.Cmp q6 q11 q2 q13) =>
                                                                  have q33 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q14 3 q13 23 rfl rfl) q24 :); have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                  (Tropic.Pack.spot (Nat.pow 23 11))) q32 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) q33 :); have q35 := (Tropic.Lin.plus _ _ _ _ _
                                                                  (@Tropic.Lin.ofZero q6 q14 _ q2 _ q15) _ q34 :); (Tropic.Lin.finish q6 q14 false q2 true (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.spot_intro q6 q14 1 q2 23 rfl rfl)
                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                  (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))))) q35 0
                                                                  (@Tropic.checked q6 q14 _ 23 rfl rfl) q27 :) :); have q38 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) q27 :); have q43 := (fun
                                                                  (q22 : Tropic.Promo q6 true q13 (Scale.R.val (pole a b f))) => have q39 := (Tropic.Step.cmp_link _ q11 _ _ (Tropic.Step.promo_cmp _ _ _ _ q22) q38 :);
                                                                  have q40 := (Tropic.Mag.weak _ _ _ _ _ _ q21 _ _ q23 pp q39 (Tropic.Mag.rootMark q6 (Scale.v t.r)) :); have q41 := (Tropic.Mag.plus _ _ _ _ q40 _ (@Tropic.Mag.plus q6 q14 _ _
                                                                  (@Tropic.Mag.weak q6 q14 _ q11 q2 _ (Tropic.spot_intro q6 q14 1 q2 23 rfl rfl) q13 _ (Tropic.spot_intro q6 q14 3 q13 23 rfl rfl) (Classical.byContradiction q37) q27
                                                                  (Tropic.Mag.twoMark q6 (Scale.v t.r))) _ (@Tropic.Mag.weak q6 q14 _ q11 q13 _ (Tropic.spot_intro q6 q14 3 q13 23 rfl rfl) _ _ q21 (Tropic.Step.promo_cmp _ _ _ _ q22) q38
                                                                  (Tropic.Mag.twoMark q6 (Scale.v t.r)))) :); have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _ q23 _ _ (Tropic.spot_intro q6 q14 1 q2 23 rfl rfl) q1 (@Tropic.Step.cmp_z q6 _ _ _
                                                                  (@Iff.mp _ _ (@Iff.refl _) low)) _ q41 (@Tropic.checked q6 q14 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q42 :) :); have q45 := (Tropic.Mag.strong _ _
                                                                  (Scale.v t.h) _ _ _ q23 _ _ (Tropic.spot_intro q6 q14 1 q2 23 rfl rfl) q1 (@Tropic.Step.cmp_z q6 _ _ _ (@Iff.mp _ _ (@Iff.refl _) low)) :); have q48 := (fun
                                                                  (q44 : Tropic.Promo q6 true q13 (max (q7 - Scale.R.val (pole a b f) - q2) 0)) => have q46 := (Tropic.Mag.plus _ _ _ _ q45 _ (@Tropic.Mag.plus q6 q14 _ _
                                                                  (@Tropic.Mag.weak q6 q14 _ q11 q2 _ (Tropic.spot_intro q6 q14 1 q2 23 rfl rfl) q13 _ (Tropic.spot_intro q6 q14 3 q13 23 rfl rfl) (Classical.byContradiction q37) q27
                                                                  (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q14 _ q11 q13 _ (Tropic.spot_intro q6 q14 3 q13 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q14 10 _ 23 rfl rfl)
                                                                  (@Tropic.Step.promo_cmp q6 q13 _ _ q44) q38 (@Tropic.Mag.twoMark q6 _))) :); have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 q14 10 _ 23 rfl rfl) _ _ q23
                                                                  (@Iff.mp _ _ (@Iff.refl _) low) (@Tropic.Step.cmp_link q6 q11 q13 _ (@Tropic.Step.promo_cmp q6 q13 _ _ q44) q38) _ q46 (@Tropic.checked q6 q14 _ 23 rfl rfl) :);
                                                                  (Tropic.Mag.finish _ _ q47 :) :); have q49 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q6 q14 10 _ 23 rfl rfl) q48 :); have q50 := (Tropic.Lin.plus _ _ _ _
                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q21 q43) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) q49 :);
                                                                  have q51 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q20) _ q50 :); have q57 := (fun (q52 : Tropic.Promo q6 true q13 q12) =>
                                                                  have q53 := (Tropic.Step.cmp_link _ q11 _ _ (Tropic.Step.promo_cmp _ _ _ _ q52) q38 :); have q54 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                  (Tropic.spot_intro q6 q14 11 q12 23 rfl rfl) _ _ q23 q26 q53 (Tropic.Mag.rootMark q6 (Scale.v t.r)) :); have q55 := (Tropic.Mag.plus _ _ _ _ q54 _
                                                                  (@Tropic.Mag.plus q6 q14 _ _ (@Tropic.Mag.weak q6 q14 _ q11 q2 _ (Tropic.spot_intro q6 q14 1 q2 23 rfl rfl) q13 _ (Tropic.spot_intro q6 q14 3 q13 23 rfl rfl)
                                                                  (Classical.byContradiction q37) q27 (Tropic.Mag.twoMark q6 (Scale.v t.r))) _ (@Tropic.Mag.weak q6 q14 _ q11 q13 _ (Tropic.spot_intro q6 q14 3 q13 23 rfl rfl) q12 _
                                                                  (Tropic.spot_intro q6 q14 11 q12 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q52) q38 (Tropic.Mag.twoMark q6 (Scale.v t.r)))) :);
                                                                  have q56 := (Tropic.Mag.forceOut _ _ _ _ _ _ q23 _ _ (Tropic.spot_intro q6 q14 1 q2 23 rfl rfl) q1 (@Tropic.Step.cmp_z q6 _ _ _ (@Iff.mp _ _ (@Iff.refl _) low)) _ q55
                                                                  (@Tropic.checked q6 q14 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q56 :) :); have q58 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                  (Tropic.spot_intro q6 q14 11 q12 23 rfl rfl) q57 :); have q60 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 9)) q59 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                  (Nat.pow 23 11))) q58 :); have q66 := (fun (q61 : Tropic.Promo q6 false q13 (Scale.R.val (cap a))) => have q62 := (Tropic.Step.cmp_link _ q11 _ _
                                                                  (Tropic.Step.promo_cmp _ _ _ _ q61) q38 :); have q63 := (Tropic.Mag.weak _ _ _ _ _ _ q16 _ _ q23 q3 q62 (Tropic.Mag.rootMark q6 (Scale.v t.r)) :);
                                                                  have q64 := (Tropic.Mag.plus _ _ _ _ q63 _ (@Tropic.Mag.plus q6 q14 _ _ (@Tropic.Mag.weak q6 q14 _ q11 q2 _ (Tropic.spot_intro q6 q14 1 q2 23 rfl rfl) q13 _
                                                                  (Tropic.spot_intro q6 q14 3 q13 23 rfl rfl) (Classical.byContradiction q37) q27 (Tropic.Mag.twoMark q6 (Scale.v t.r))) _ (@Tropic.Mag.weak q6 q14 _ q11 q13 _
                                                                  (Tropic.spot_intro q6 q14 3 q13 23 rfl rfl) _ _ q16 (Tropic.Step.promo_cmp _ _ _ _ q61) q38 (Tropic.Mag.twoMark q6 (Scale.v t.r)))) :);
                                                                  have q65 := (Tropic.Mag.forceOut _ _ _ _ _ _ q23 _ _ (Tropic.spot_intro q6 q14 1 q2 23 rfl rfl) q1 (@Tropic.Step.cmp_z q6 _ _ _ (@Iff.mp _ _ (@Iff.refl _) low)) _ q64
                                                                  (@Tropic.checked q6 q14 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q65 :) :); have q73 := (fun (q70 : Tropic.Good q6 true false q13) =>
                                                                  have q71 := (Tropic.Step.sign_zero _ _ q70 (@Iff.mp _ _ (@Tropic.Op.leSub q6 q2 q12) (@Iff.mp _ _ (@RTrop.le G _ _) (@d_le_cap G κC C κH H t W _ _ _ qi1
                                                                  (@Graded.toSound _ _ _ _ _ _ _ qi2) _ _))) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) q27 q71 :) :); have q75 := (fun
                                                                  (q10 : ¬Tropic.Cmp q6 q11 q13 q8) => have q67 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q6 q14 4 q8 23 rfl rfl) q10 :);
                                                                  have q68 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q16 q66) (Tropic.Pack.spot (Nat.pow 23 4)) q67 :);
                                                                  have q69 := (Tropic.Lin.plus _ _ _ _ _ q51 _ (Tropic.Lin.plus _ _ _ _ _ q60 _ q68) :); (Tropic.Lin.finish q6 q14 true q13 false (Tropic.Pack.spot (Nat.pow 23 3))
                                                                  (@Tropic.spot_intro q6 _ 3 q13 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                  (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8))
                                                                  (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.swap
                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))))))
                                                                  (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot
                                                                  (Nat.pow 23 4))))) q69 0 (@Tropic.checked q6 q14 _ 23 rfl rfl) q73 :) :); have q76 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q75) q38 :);
                                                                  have q79 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q14 1 q2 23 rfl rfl) _ _ (Tropic.spot_intro q6 q14 3 q13 23 rfl rfl) (Classical.byContradiction q37) q27
                                                                  (Tropic.Mag.twoMark q6 (Scale.v t.r)) :); have q84 := (fun (q9 : Tropic.Promo q6 false q8 q7) => have q77 := (Tropic.Step.cmp_link _ q11 _ _
                                                                  (Tropic.Step.promo_cmp _ _ _ _ q9) q76 :); have q78 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q14 5 q7 23 rfl rfl) _ _ q23 uu q77 (Tropic.Mag.rootMark q6
                                                                  (Scale.v t.r)) :); have q80 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q78 _ q79) _ (@Tropic.Mag.plus q6 q14 _ _ (@Tropic.Mag.weak q6 q14 _ q11 q13 _
                                                                  (Tropic.spot_intro q6 q14 3 q13 23 rfl rfl) q8 _ (Tropic.spot_intro q6 q14 4 q8 23 rfl rfl) (Classical.byContradiction q75) q38 (Tropic.Mag.twoMark q6 (Scale.v t.r))) _
                                                                  (@Tropic.Mag.weak q6 q14 _ q11 q8 _ (Tropic.spot_intro q6 q14 4 q8 23 rfl rfl) q7 _ (Tropic.spot_intro q6 q14 5 q7 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q9) q76
                                                                  (Tropic.Mag.twoMark q6 (Scale.v t.r)))) :); have q83 := (Tropic.Mag.forceOut _ _ _ _ _ _ q23 _ _ (Tropic.spot_intro q6 q14 1 q2 23 rfl rfl) q1
                                                                  (Tropic.Step.cmp_z _ _ _ _ q81) _ q80 q82 :); (Tropic.Mag.finish _ _ q83 :) :); have q85 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                  (Tropic.spot_intro q6 q14 5 q7 23 rfl rfl) q84 :); have q91 := (fun (q88 : Tropic.Good q6 true false q8) => have q89 := (Tropic.Step.sign_zero _ _ q88 (@Iff.mp _ _
                                                                  (@Tropic.Op.leSub q6 q7 _) (@Iff.mp _ _ (@RTrop.le G _ _) (@d_le_cap G κC C κH H t W X X' a qi1 (@Graded.toSound _ _ _ _ _ _ _ qi2) U _))) :); (Tropic.Step.cmp_link _ _ _ _
                                                                  (Classical.byContradiction q75) q38 q89 :) :); have q93 := (fun (q4 : ¬Tropic.Promo q6 true q8 (Scale.R.val (cap a))) => have q86 := (Tropic.Lin.plus _ _ _ _
                                                                  (Tropic.Pack.spot (Nat.pow 23 5)) q85 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q16 q4) :);
                                                                  have q87 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 _ _ q8 _ (@Tropic.Lin.radd q6 _ q8 _ (@Tropic.spot_intro q6 _ 4 q8 23 rfl rfl) _ _
                                                                  (@Tropic.spot_intro q6 _ 2 _ 23 rfl rfl) q7 _ (@Tropic.spot_intro q6 _ 5 q7 23 rfl rfl) (@Tropic.Op.subRow q6 q7 _))) _ q86 :); (Tropic.Lin.finish q6 q14 true q8 false
                                                                  (Tropic.Pack.spot (Nat.pow 23 4)) (@Tropic.spot_intro q6 _ 4 q8 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4))
                                                                  (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.swap
                                                                  (Tropic.Pack.spot (Nat.pow 23 2))))) q87 0 (@Tropic.checked q6 q14 _ 23 rfl rfl) q91 :) :); have q94 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q93) :);
                                                                  have q95 := (Tropic.Mag.weak _ _ _ _ _ _ q16 _ _ q23 q3 (Tropic.Step.cmp_link _ q11 _ _ q94 q76) (Tropic.Mag.rootMark q6 (Scale.v t.r)) :);
                                                                  have q96 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q95 _ q79) _ (@Tropic.Mag.plus q6 q14 _ _ (@Tropic.Mag.weak q6 q14 _ q11 q13 _
                                                                  (Tropic.spot_intro q6 q14 3 q13 23 rfl rfl) q8 _ (Tropic.spot_intro q6 q14 4 q8 23 rfl rfl) (Classical.byContradiction q75) q38 (Tropic.Mag.twoMark q6 (Scale.v t.r))) _
                                                                  (@Tropic.Mag.weak q6 q14 _ q11 q8 _ (Tropic.spot_intro q6 q14 4 q8 23 rfl rfl) _ _ q16 q94 q76 (Tropic.Mag.twoMark q6 (Scale.v t.r)))) :);
                                                                  have q98 := (Tropic.Mag.forceOut _ _ _ _ _ _ q23 _ _ (Tropic.spot_intro q6 q14 1 q2 23 rfl rfl) q1 (Tropic.Step.cmp_z _ _ _ _ q81) _ q96 q97 :); (Tropic.Mag.finish _ _ q98 :)
                                                                exact Classical.byContradiction q99)) vv
  rw [(graph_cuts f U V).1,(graph_cuts f U V).2, rebate_graphOver] at h
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := Scale.R.val (d a U) + Scale.R.val (d b V) + Scale.R.val (rebate a b f U V)
   let q3 := Scale.R.val (d a (Hom.stop f U V))
   let q4 := Scale.R.val (d b (Hom.pass f U V))
   let q5 := q3 + q4
   let q6 := q5 + Scale.R.val (pole a b f)
   have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
   let q10 := q2 - q6
   let q11 := max q10 0
   let q12 := Tropic.Step.zero q9
   let q13 := Tropic.Op.sub q9 q11 q12
   let q14 := Scale.R.val (d (prod a b) (Hom.graphOver f (Hom.stop f U V)))
   let q15 := max (q14 - q3) 0
   let q16 := Tropic.Step.one q9
   let q17 := Scale.R.val (d (prod a b) (Hom.graphOver f U))
   let q18 : (Tropic.Basis q9) := { base := 61, env := Tropic.fork q9 15 (Tropic.fork q9 7 (Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q15) fun h => q16) (Tropic.fork q9 2 (fun h => q11) fun h => q13)) (Tropic.fork q9 5
                                      (Tropic.fork q9 4 (fun h => Scale.v t.h) fun h => Tropic.Step.cost q9 (Scale.v t.h)) (Tropic.fork q9 6 (fun h => Scale.R.val (d a U)) fun h => Scale.R.val (d b V)))) (Tropic.fork q9 11 (Tropic.fork q9 9
                                      (Tropic.fork q9 8 (fun h => Scale.R.val (d a U) + Scale.R.val (d b V)) fun h => Scale.R.val (rebate a b f U V)) (Tropic.fork q9 10 (fun h => q2) fun h => q3)) (Tropic.fork q9 13 (Tropic.fork q9 12
                                      (fun h => q4) fun h => q5) (Tropic.fork q9 14 (fun h => Scale.R.val (pole a b f)) fun h => q6)))) (Tropic.fork q9 23 (Tropic.fork q9 19 (Tropic.fork q9 17 (Tropic.fork q9 16 (fun h => q10) fun h =>
     Tropic.Op.sub q9 q11 q10) (Tropic.fork q9 18 (fun h => q12) fun h => Scale.R.val (d a U) - Scale.R.val (pole a b f))) (Tropic.fork q9 21 (Tropic.fork q9 20 (fun h => Scale.R.val (d a U) - Scale.R.val (pole a b f) - q17) fun h => q17)
     (Tropic.fork q9 22 (fun h => Tropic.Op.sub q9 (max (Scale.R.val (d a U) - Scale.R.val (pole a b f) - q17) 0) (Scale.R.val (d a U) - Scale.R.val (pole a b f) - q17)) fun h => max (Scale.R.val (d a U) - Scale.R.val
     (pole a b f) - q17) 0))) (Tropic.fork q9 27 (Tropic.fork q9 25 (Tropic.fork q9 24 (fun h => q17 + Scale.R.val (d b V)) fun h => q17 + Scale.R.val (d b V) + Scale.R.val (rebate a b f U V)) (Tropic.fork q9 26 (fun h => q14) fun h =>
     q14 + q4)) (Tropic.fork q9 29 (Tropic.fork q9 28 (fun h => q17 + Scale.R.val (d b V) + Scale.R.val (rebate a b f U V) - (q14 + q4)) fun h => Tropic.Op.sub q9 (max (q17 + Scale.R.val (d b V) + Scale.R.val
     (rebate a b f U V) - (q14 + q4)) 0) (q17 + Scale.R.val (d b V) + Scale.R.val (rebate a b f U V) - (q14 + q4))) (Tropic.fork q9 30 (fun h => max (q17 + Scale.R.val (d b V) + Scale.R.val (rebate a b f U V) - (q14 + q4)) 0)
     (Tropic.fork q9 31 (fun h => q14 - q3) fun h => Tropic.Op.sub q9 q15 (q14 - q3)))))) }
   have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q18 11 q3 61 rfl rfl) _ _ (Tropic.spot_intro q9 q18 12 q4 61 rfl rfl) _ _ (Tropic.spot_intro q9 q18 13 q5 61 rfl rfl) (@Eq.refl (Hy ℝ) q5)
   have q20 := Tropic.spot_intro q9 q18 14 (Scale.R.val (pole a b f)) 61 rfl rfl
   have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q18 13 q5 61 rfl rfl) _ _ q20 _ _ (Tropic.spot_intro q9 q18 15 q6 61 rfl rfl) rfl
   have q22 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q19) _ (Tropic.Lin.rzNeg _ _ _ q21)
   have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q9 _ _ (@Tropic.Lin.radd q9 _ _ _ (@Tropic.spot_intro q9 _ 6 _ 61 rfl rfl) _ _ (@Tropic.spot_intro q9 _ 7 _ 61 rfl rfl) _ _ (@Tropic.spot_intro q9 _ 8 _ 61 rfl rfl) rfl) _
     (@Tropic.Lin.radd q9 _ _ _ (@Tropic.spot_intro q9 _ 8 _ 61 rfl rfl) _ _ (@Tropic.spot_intro q9 _ 9 _ 61 rfl rfl) q2 _ (@Tropic.spot_intro q9 _ 10 q2 61 rfl rfl) rfl)) _ q22
   have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q18 _ (@Tropic.Lin.radd q9 q18 q10 _ (@Tropic.spot_intro q9 q18 16 q10 61 rfl rfl) q6 _ (Tropic.spot_intro q9 q18 15 q6 61 rfl rfl) q2 _
     (@Tropic.spot_intro q9 q18 10 q2 61 rfl rfl) (@Tropic.Op.subRow q9 q2 q6))) _ (@Tropic.Lin.radd q9 q18 _ _ (@Tropic.spot_intro q9 q18 17 _ 61 rfl rfl) q10 _ (@Tropic.spot_intro q9 q18 16 q10 61 rfl rfl) q11 _
     (@Tropic.spot_intro q9 q18 2 q11 61 rfl rfl) (@Tropic.Op.subRow q9 q11 q10))
   have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q18 _ (@Tropic.Lin.radd q9 q18 q13 _ (@Tropic.spot_intro q9 q18 3 q13 61 rfl rfl) q12 _ (@Tropic.spot_intro q9 q18 18 q12 61 rfl rfl) q11 _
     (@Tropic.spot_intro q9 q18 2 q11 61 rfl rfl) (@Tropic.Op.subRow q9 q11 q12))) _ (@Tropic.Lin.radd q9 q18 _ _ (@Tropic.spot_intro q9 q18 19 _ 61 rfl rfl) _ _ q20 _ _ (@Tropic.spot_intro q9 q18 6 _ 61 rfl rfl) (@Tropic.Op.subRow q9 _ _))
   have q26 := Tropic.Lin.rzPlus _ _ _ q23 _ (Tropic.Lin.rzPlus _ _ _ q24 _ q25)
   have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q18 _ _ (@Tropic.spot_intro q9 q18 20 _ 61 rfl rfl) q17 _ (@Tropic.spot_intro q9 q18 21 q17 61 rfl rfl) _ _ (@Tropic.spot_intro q9 q18 19 _ 61 rfl rfl)
     (@Tropic.Op.subRow q9 _ q17)) _ (@Tropic.Lin.rzNeg q9 q18 _ (@Tropic.Lin.radd q9 q18 _ _ (@Tropic.spot_intro q9 q18 22 _ 61 rfl rfl) _ _ (@Tropic.spot_intro q9 q18 20 _ 61 rfl rfl) _ _ (@Tropic.spot_intro q9 q18 23 _ 61 rfl rfl)
     (@Tropic.Op.subRow q9 _ _)))
   have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q18 _ (@Tropic.Lin.radd q9 q18 q17 _ (@Tropic.spot_intro q9 q18 21 q17 61 rfl rfl) _ _ (@Tropic.spot_intro q9 q18 7 _ 61 rfl rfl) _ _
     (@Tropic.spot_intro q9 q18 24 _ 61 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q9 q18 _ (@Tropic.Lin.radd q9 q18 _ _ (@Tropic.spot_intro q9 q18 24 _ 61 rfl rfl) _ _ (@Tropic.spot_intro q9 q18 9 _ 61 rfl rfl) _ _
     (@Tropic.spot_intro q9 q18 25 _ 61 rfl rfl) rfl))
   have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q18 _ _ (@Tropic.spot_intro q9 q18 31 _ 61 rfl rfl) q3 _ (Tropic.spot_intro q9 q18 11 q3 61 rfl rfl) q14 _ (@Tropic.spot_intro q9 q18 26 q14 61 rfl rfl)
     (@Tropic.Op.subRow q9 q14 q3)) _ (@Tropic.Lin.rzNeg q9 q18 _ (@Tropic.Lin.radd q9 q18 _ _ (@Tropic.spot_intro q9 q18 32 _ 61 rfl rfl) _ _ (@Tropic.spot_intro q9 q18 31 _ 61 rfl rfl) q15 _ (@Tropic.spot_intro q9 q18 0 q15 61 rfl rfl)
     (@Tropic.Op.subRow q9 q15 _)))
   have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q18 _ (@Tropic.Lin.radd q9 q18 _ _ (@Tropic.spot_intro q9 q18 29 _ 61 rfl rfl) _ _ (@Tropic.spot_intro q9 q18 28 _ 61 rfl rfl) _ _ (@Tropic.spot_intro q9 q18 30 _ 61 rfl rfl)
     (@Tropic.Op.subRow q9 _ _))) _ q29
   have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q9 q18 _ (@Tropic.Lin.radd q9 q18 q14 _ (@Tropic.spot_intro q9 q18 26 q14 61 rfl rfl) q4 _ (Tropic.spot_intro q9 q18 12 q4 61 rfl rfl) _ _
     (@Tropic.spot_intro q9 q18 27 _ 61 rfl rfl) rfl) _ (@Tropic.Lin.radd q9 q18 _ _ (@Tropic.spot_intro q9 q18 28 _ 61 rfl rfl) _ _ (@Tropic.spot_intro q9 q18 27 _ 61 rfl rfl) _ _ (@Tropic.spot_intro q9 q18 25 _ 61 rfl rfl)
     (@Tropic.Op.subRow q9 _ _))) _ q30
   have q32 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q27 _ q28) _ q31
   have q33 := Tropic.Lin.ofZero _ _ true q13 _ (Tropic.Lin.rzPlus _ _ _ q26 _ q32)
   have q34 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q12)
   have q35 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q9 q18 18 q12 61 rfl rfl) q34
   have q36 := Tropic.Lin.plus _ _ _ _ _ q33 (Tropic.Pack.spot (Nat.pow 61 18)) q35
   have q38 := Tropic.Lin.ofZero _ _ false q11 _ (@Tropic.Lin.rzNeg q9 q18 _ (@Tropic.Lin.radd q9 q18 q13 _ (@Tropic.spot_intro q9 q18 3 q13 61 rfl rfl) q12 _ (Tropic.spot_intro q9 q18 18 q12 61 rfl rfl) q11 _
     (Tropic.spot_intro q9 q18 2 q11 61 rfl rfl) (@Tropic.Op.subRow q9 q11 q12)))
   have q39 := Tropic.Lin.ofGood _ _ false q11 false _ _ (Tropic.spot_intro q9 q18 18 q12 61 rfl rfl) rfl
   have q44 := @d_graphOver_upper _ _ _ _ _ _ _ X Y X' Y' a b qi1 qi2 f (Hom.stop f U V) (Roof.fast t)
   have q45 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v t.h) q16 q15) (@Iff.refl _) q44
   let q55 := Tropic.Step.two q9
   have q60 := Tropic.checked q9 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 3)) (Tropic.Pack.spot (Nat.pow 61 18))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 61 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 18)) (Tropic.Pack.spot (Nat.pow 61 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 61 2)) 1))) 61 rfl rfl
   have q63 := Tropic.Mag.twoMark q9 (Tropic.Mag.join q9 (Scale.v t.h) (Scale.v t.r))
   have q68 := Tropic.spot_intro q9 q18 4 (Scale.v t.h) 61 rfl rfl
   have q69 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v t.r) (Scale.v t.h) q16) (@Iff.refl _) (And.left (And.right (@Roof.gaps G t)))
   have q70 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q9 q18 _ _ _ (@Tropic.spot_intro q9 q18 5 _ 61 rfl rfl) (@Tropic.Mag.leftMark q9 _ _ _ (@Tropic.Mag.rootMark q9 _))) _ (@Tropic.Mag.weak q9 q18 _ q55 _ _ q68 _ _
     (@Tropic.spot_intro q9 q18 5 _ 61 rfl rfl) (@Tropic.Step.cost_lb q9 _) (@Tropic.Step.cmp_z q9 _ _ q16 q69) q63)
   have q71 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q18 _ _ (@Tropic.Mag.ofOne q9 q18 _ (Tropic.spot_intro q9 q18 1 q16 61 rfl rfl))) _ q70
   have q72 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q18 1 q16 61 rfl rfl) _ _ q68 q69 (Tropic.Step.cmp_z _ _ _ _ q45) _ q71 (@Tropic.checked q9 q18 _ 61 rfl rfl)
   have q83 := Tropic.Lin.ofGood _ _ true q13 false _ _ (@Tropic.spot_intro q9 q18 22 _ 61 rfl rfl) (@Tropic.Op.maxX q9 _ q12)
   have q86 := Tropic.Lin.ofGood _ _ true q13 false _ _ (@Tropic.spot_intro q9 q18 32 _ 61 rfl rfl) (@Tropic.Op.maxX q9 _ q12)
   have q88 := Tropic.Lin.ofGood _ _ true q13 false _ _ (@Tropic.spot_intro q9 q18 29 _ 61 rfl rfl) (@Tropic.Op.maxX q9 _ q12)
   have q101 := Tropic.checked q9 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 3))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 2))))))) 61 rfl rfl
   have q104 := fun (q1 : ¬AlmostLE (Scale.v t.r) q2 q6) => have q43 := (fun (q42 : ¬Tropic.Cmp q9 (Scale.v t.r) q16 q11) => q1 (@Iff.mpr _ _ (@Iff.refl _) q42) :); have q46 := (Tropic.Step.cmp_link q9 (Scale.v t.r) q16 q11
     (Classical.byContradiction q43) (Tropic.Step.cmp_z _ _ _ _ q45) :); have q48 := (fun (q37 : ¬Tropic.Good q9 false false (Tropic.Op.sub q9 q11 q10)) => have q40 := (Tropic.Lin.ofGood _ _ false q11 false _ _
     (Tropic.spot_intro q9 q18 3 q13 61 rfl rfl) (Tropic.Op.maxComp q9 q10 q12 q37) :); have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 61 18)) q39 (Tropic.Pack.spot (Nat.pow 61 3)) q40 :);
     (Tropic.Lin.finish q9 q18 false q11 false (Tropic.Pack.spot (Nat.pow 61 2)) (Tropic.spot_intro q9 q18 2 q11 61 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 3))
     (Tropic.Pack.spot (Nat.pow 61 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 18)) (Tropic.Pack.spot (Nat.pow 61 3)))) (Tropic.Lin.plus _ _ _ _ _ q38 _ q41) 0
     (@Tropic.checked q9 q18 _ 61 rfl rfl) q46 :) :); have q49 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q48) :); have q50 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ (@Tropic.spot_intro q9 q18 17 _ 61 rfl rfl) q49 :);
     have q54 := (fun (q52 : Tropic.Good q9 false false q13) => Tropic.Lin.finish q9 q18 false q11 false (Tropic.Pack.spot (Nat.pow 61 2)) (Tropic.spot_intro q9 q18 2 q11 61 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 3)) (Tropic.Pack.spot (Nat.pow 61 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 18)) (Tropic.Pack.spot (Nat.pow 61 3))))
     (@Tropic.Lin.plus q9 q18 _ q11 _ q38 _ (@Tropic.Lin.plus q9 q18 _ q11 _ q39 _ (@Tropic.Lin.ofGood q9 q18 _ q11 _ q13 _ (Tropic.spot_intro q9 q18 3 q13 61 rfl rfl) q52))) 0 (@Tropic.checked q9 q18 _ 61 rfl rfl) q46 :); have q62 := (fun
     (q57 : ¬Tropic.Cmp q9 q55 q11 q13) => have q58 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q18 3 q13 61 rfl rfl) q57 :); have q59 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 61 18)) q39
     (Tropic.Pack.spot (Nat.pow 61 3)) q58 :); (Tropic.Lin.finish q9 q18 false q11 false (Tropic.Pack.spot (Nat.pow 61 2)) (Tropic.spot_intro q9 q18 2 q11 61 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 61 3)) (Tropic.Pack.spot (Nat.pow 61 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 18)) (Tropic.Pack.spot (Nat.pow 61 3))))
     (Tropic.Lin.plus _ _ _ _ _ q38 _ q59) 0 q60 q46 :) :); have q64 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q18 2 q11 61 rfl rfl) _ _ (Tropic.spot_intro q9 q18 3 q13 61 rfl rfl) (Classical.byContradiction q62) q46 q63 :);
     have q74 := (fun (q51 : Tropic.Promo q9 true q13 (max (Scale.R.val (d a U) - Scale.R.val (pole a b f) - q17) 0)) => have q56 := (Tropic.Step.cmp_link _ q55 _ _ (@Tropic.Step.promo_cmp q9 q13 _ _ q51) q54 :);
     have q65 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q9 q18 _ q55 q13 _ (Tropic.spot_intro q9 q18 3 q13 61 rfl rfl) _ _ (@Tropic.spot_intro q9 q18 23 _ 61 rfl rfl) (@Tropic.Step.promo_cmp q9 q13 _ _ q51) q54
     (@Tropic.Mag.twoMark q9 _)) _ q64 :); have q66 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q9 q18 _ _ q16 _ (Tropic.spot_intro q9 q18 1 q16 61 rfl rfl) q11 _ (Tropic.spot_intro q9 q18 2 q11 61 rfl rfl) (Classical.byContradiction q43)
     (Tropic.Step.cmp_z _ _ _ _ q45) (@Tropic.Mag.rightMark q9 _ _ _ (@Tropic.Mag.rootMark q9 _))) _ q65 :); have q67 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q9 q18 23 _ 61 rfl rfl) _ _
     (Tropic.spot_intro q9 q18 1 q16 61 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) low) q56 _ q66 (@Tropic.checked q9 q18 _ 61 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q67 q72) :) :);
     have q75 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q9 q18 23 _ 61 rfl rfl) q74 :); have q76 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 17))) q50 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 61 23))) q75 :); have q78 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q18 1 q16 61 rfl rfl) _ _ (Tropic.spot_intro q9 q18 2 q11 61 rfl rfl) (Classical.byContradiction q43) (Tropic.Step.cmp_z _ _ _ _ q45)
     (Tropic.Mag.rootMark q9 (Scale.v t.r)) :); have q81 := (fun (q77 : Tropic.Promo q9 true q13 (max (q17 + Scale.R.val (d b V) + Scale.R.val (rebate a b f U V) - (q14 + q4)) 0)) => have q79 := (Tropic.Mag.plus _ _ _ _ q78 _
     (@Tropic.Mag.plus q9 q18 _ _ (@Tropic.Mag.weak q9 q18 _ q55 q13 _ (Tropic.spot_intro q9 q18 3 q13 61 rfl rfl) _ _ (@Tropic.spot_intro q9 q18 30 _ 61 rfl rfl) (@Tropic.Step.promo_cmp q9 q13 _ _ q77) q54 (@Tropic.Mag.twoMark q9 _)) _
     (@Tropic.Mag.weak q9 q18 _ q55 q11 _ (Tropic.spot_intro q9 q18 2 q11 61 rfl rfl) q13 _ (Tropic.spot_intro q9 q18 3 q13 61 rfl rfl) (Classical.byContradiction q62) q46 (@Tropic.Mag.twoMark q9 _))) :);
     have q80 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q9 q18 30 _ 61 rfl rfl) _ _ (Tropic.spot_intro q9 q18 1 q16 61 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h) (@Tropic.Step.cmp_link q9 q55 q13 _
     (@Tropic.Step.promo_cmp q9 q13 _ _ q77) q54) _ q79 (@Tropic.checked q9 q18 _ 61 rfl rfl) :); (Tropic.Mag.finish _ _ q80 :) :); have q82 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q9 q18 30 _ 61 rfl rfl) q81 :);
     have q84 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 61 22)) q83 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 30))) q82 :); have q96 := (fun (q91 : Tropic.Good q9 true true q13) => have q92 := (Tropic.Step.sign_zero _ q13
     (Tropic.Op.maxY q9 q10 q12) q91 :); have q93 := (Tropic.Lin.ofGood _ _ false q11 false _ _ (Tropic.spot_intro q9 q18 3 q13 61 rfl rfl) q92 :); have q94 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 61 18)) q39
     (Tropic.Pack.spot (Nat.pow 61 3)) q93 :); (Tropic.Lin.finish q9 q18 false q11 false (Tropic.Pack.spot (Nat.pow 61 2)) (Tropic.spot_intro q9 q18 2 q11 61 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 61 3)) (Tropic.Pack.spot (Nat.pow 61 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 18)) (Tropic.Pack.spot (Nat.pow 61 3))))
     (Tropic.Lin.plus _ _ _ _ _ q38 _ q94) 0 q60 q46 :) :); have q98 := (fun (q7 : ¬Tropic.Promo q9 true q13 q15) => have q85 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q18 0 q15 61 rfl rfl) q7 :);
     have q87 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 0))) q85 (Tropic.Pack.spot (Nat.pow 61 32)) q86 :); have q89 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 61 29)) q88 _ q87 :);
     have q90 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q36 _ q76) _ (Tropic.Lin.plus _ _ _ _ _ q84 _ q89) :); (Tropic.Lin.finish q9 q18 true q13 true (Tropic.Pack.spot (Nat.pow 61 3))
     (@Tropic.spot_intro q9 _ 3 q13 61 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 61 6)) (Tropic.Pack.spot (Nat.pow 61 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 8)) (Tropic.Pack.spot (Nat.pow 61 9))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 61 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 11)) (Tropic.Pack.spot (Nat.pow 61 12))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 61 13))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 13)) (Tropic.Pack.spot (Nat.pow 61 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 15))))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 16)) (Tropic.Pack.spot (Nat.pow 61 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 10))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 61 17)) (Tropic.Pack.spot (Nat.pow 61 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 3))
     (Tropic.Pack.spot (Nat.pow 61 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 19)) (Tropic.Pack.spot (Nat.pow 61 14))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 61 6))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 20)) (Tropic.Pack.spot (Nat.pow 61 21))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 61 19)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 22)) (Tropic.Pack.spot (Nat.pow 61 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 23)))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 21)) (Tropic.Pack.spot (Nat.pow 61 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 24))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 61 24)) (Tropic.Pack.spot (Nat.pow 61 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 25))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 26))
     (Tropic.Pack.spot (Nat.pow 61 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 27)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 28)) (Tropic.Pack.spot (Nat.pow 61 27))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 61 25))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 29)) (Tropic.Pack.spot (Nat.pow 61 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 30)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 31)) (Tropic.Pack.spot (Nat.pow 61 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 26)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 61 32)) (Tropic.Pack.spot (Nat.pow 61 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 0)))))))))) (Tropic.Pack.spot (Nat.pow 61 18))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 61 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 23))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 22)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 30)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 61 29)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 0))) (Tropic.Pack.spot (Nat.pow 61 32)))))) q90 0 (@Tropic.checked q9 q18 _ 61 rfl rfl) q96 :) :); have q99 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q98) :); have q100 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q9 q18 _ _ q16 _ (Tropic.spot_intro q9 q18 1 q16 61 rfl rfl) q11 _ (Tropic.spot_intro q9 q18 2 q11 61 rfl rfl) (Classical.byContradiction q43)
     (Tropic.Step.cmp_z _ _ _ _ q45) (@Tropic.Mag.rightMark q9 _ _ _ (@Tropic.Mag.rootMark q9 _))) _ (@Tropic.Mag.plus q9 q18 _ _ (@Tropic.Mag.weak q9 q18 _ q55 q13 _ (Tropic.spot_intro q9 q18 3 q13 61 rfl rfl) q15 _
     (Tropic.spot_intro q9 q18 0 q15 61 rfl rfl) q99 q54 q63) _ q64) :); have q102 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q18 0 q15 61 rfl rfl) _ _ (Tropic.spot_intro q9 q18 1 q16 61 rfl rfl) q45
     (Tropic.Step.cmp_link _ q55 _ _ q99 q54) _ q100 q101 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q102 q72) :)
   exact Classical.byContradiction q104)

theorem push_d (U : X.Sub) (k : t.Speed := t.fast) :
    a.d U k ≤ₐ[t.h.v] a.d (U ⊓ f.ker) k + b.d (f.image U) k + a.pole b f k := by
  simpa using a.grade b f U ⊥ k

theorem push_inj (hi : f.Injective) (U : X.Sub) (k : t.Speed := t.fast) :
    a.d U k ≤ₐ[t.h.v] b.d (f.image U) k + a.pole b f k := by
  simpa [hi.ker] using a.push_d b f U k

end
end Curve.Bundle
end OAI.NumberTheory.RankCircuits.Square
