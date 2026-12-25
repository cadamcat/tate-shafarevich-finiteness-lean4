-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Preparation
public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Triform

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open Real Stage

variable {K : Type} [Field K] {Ω : Type}

namespace Resolution

variable (r : Resolution)

abbrev FenceIndex := r.coarse.I × r.coarse.I × Bool
abbrev FineIndex := r.fine.I × r.fine.I × r.fine.I
abbrev RowIndex := r.FenceIndex × r.FineIndex

lemma fence_size : Fintype.card r.FenceIndex ≤ exp (2000*r.p) := by
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Fintype.card (Mesh.I (coarse r))
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1998)
   let q4 := 2000 * r.p
   let q5 := rexp q4
   let q7 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q8 : ℝ := Nat.cast q2
   let q9 := Cash.Proof.pre q8 1 Cash.Proof.eps
   let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
   let q11 := Cash.Proof.pre (Cash.L.Lg q10) 1 Cash.Proof.eps
   let q12 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
   have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 598)
   let q14 := rexp (600 * r.p)
   let q15 := Cash.Proof.pre (log q14) 1 Cash.Proof.eps
   let q16 := Cash.Proof.leaf ⟨0, 1, 0⟩ q15
   let q17 := Cash.Proof.node q12 q16
   have q19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q7) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q8) q19 (@Cash.Proof.azr ℝ q7 q10)
   have q21 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q20 (@Cash.Rules.natNonneg ℝ q7 q2)
   let q23 := Cash.Proof.pre q8 2 Cash.Proof.eps
   let q24 := Cash.Proof.leaf ⟨1, 0, 0⟩ q23
   have q25 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q5 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q5) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q7) (@Cash.Proof.azl ℝ q7 Cash.Proof.z))
     (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp q4))
   have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q9) rfl
   have q27 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q8) (@Cash.Proof.normNat ℝ q7 2) q26
   have q28 := Cash.Proof.preB q8 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
   have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q28 rfl
   have q30 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q8) (Eq.trans (@Cash.Rules.castNatMul ℝ q7 q2 2) q27) q29
   let q31 := Cash.Proof.pre q5 1 Cash.Proof.eps
   have q32 := @Cash.Proof.cLeaf ℝ q7 q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q33 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q5) q32
   let q34 := Cash.Proof.leaf ⟨2, 0, 0⟩ q23
   let q35 := Cash.Proof.leaf ⟨0, 1, 0⟩ q31
   have q36 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.castNatMul ℝ _ q2 _) q30) q33 (@Cash.Proof.aj ℝ q7 q34 q35)
   have q38 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q23) rfl
   have q39 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q31) (@Eq.refl Bool true)
   let q40 := Cash.Proof.leaf ⟨0, 1, 1⟩ q31
   have q41 := Cash.Proof.mulL _ _ _ _ _ _ q38 q39 (@Cash.Proof.aj ℝ q7 q24 q40)
   have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q23) rfl
   have q44 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q31) rfl
   have q45 := @Cash.Proof.mulL ℝ _ q24 q40 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q34 q35 (Cash.Proof.node q34 q35) q43 q44 (@Cash.Proof.aj ℝ q7 q34 q35)
   have q47 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q7 q5) (@Cash.Proof.normAtom ℝ _ _)
   have q48 := @Cash.Proof.cLeaf ℝ q7 q31 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q49 := @Cash.Proof.left1 ℝ _ q34 q35 (Cash.Proof.leaf ⟨1, 0, 0⟩ q31) Cash.Proof.z q34 q48 (@Cash.Proof.azr ℝ q7 q34)
   let q50 := Cash.Proof.pre (log q5) 1 Cash.Proof.eps
   have q51 := @Cash.Proof.cLeaf ℝ q7 q50 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q52 := Cash.Proof.pre (Cash.L.Lg q34) 1 Cash.Proof.eps
   let q53 := Cash.Proof.leaf ⟨1, 0, 0⟩ q52
   have q54 := Cash.Proof.left1 _ _ _ _ _ q51 (@Cash.Proof.azr ℝ q7 q53)
   let q56 := Cash.Proof.leaf ⟨0, 1, 0⟩ q50
   let q57 := Cash.Proof.node q53 q56
   have q62 := @Cash.Proof.cLeaf ℝ q7 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q63 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q8) q62
   let q64 := Cash.Proof.pre q14 1 Cash.Proof.eps
   let q65 := Cash.Proof.leaf ⟨1, 0, 0⟩ q64
   let q66 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
   have q67 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q14) q63 (@Cash.Proof.ajs ℝ q7 q65 q66)
   have q68 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q67 (coarse_size r)
   have q69 := @Cash.Proof.cLeaf ℝ q7 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q70 := @Cash.Proof.cLeaf ℝ q7 q64 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q71 := @Cash.Proof.both ℝ _ q66 q65 q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ q64) Cash.Proof.z Cash.Proof.z Cash.Proof.z q69 q70 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q74 := @Cash.Proof.cLeaf ℝ q7 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q75 := @Cash.Proof.cLeaf ℝ q7 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q76 := Cash.Proof.both _ _ _ _ _ _ _ q74 q75 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   let q77 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
   have q79 := @Cash.Proof.hpos ℝ q7 (⟨100000000, 0, 69314718⟩) rfl
   have q80 := @Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
   have q81 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q82 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
   have q83 := Cash.L.log2Upper _ _ q80 (Cash.Proof.left1 _ _ _ _ _ q81 q82)
   have q84 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q85 := @Cash.Proof.epsR ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q86 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q85 rfl
   have q87 := Cash.Proof.mulL _ _ _ _ _ _ q84 q86 (@Cash.Proof.aj ℝ _ _ _)
   have q88 := Cash.L.posScaleD _ _ _ 1 q79 q87 (Cash.L.packD _ _ q83)
   have q89 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q88
   have q90 := @Cash.Proof.hpos ℝ q7 (⟨88720438054899632879, 0, 99999999⟩) rfl
   have q91 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨88720438054899632879, 0, 99999999⟩) (⟨88720438054899632879, 0, 99999999⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q92 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨88720438054899632879, 0, 99999999⟩) (⟨0, 1279965342641, 0⟩) q85 rfl
   have q93 := Cash.Proof.mulL _ _ _ _ _ _ q91 q92 (@Cash.Proof.aj ℝ _ _ _)
   have q94 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
   let q95 := Cash.Proof.pre r.p 1 Cash.Proof.eps
   have q96 := @Cash.Proof.cLeaf ℝ q7 q95 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q97 := Cash.Proof.both _ _ _ _ _ _ _ q94 q96 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q98 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
   have q99 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q7 32) q98
   let q100 := Cash.Proof.leaf ⟨1, 0, 0⟩ q95
   have q101 := @Cash.Proof.ajs ℝ q7 q100 (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
   have q102 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 r.p) q99 q101
   have q103 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q102 (big r)
   have q104 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q105 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 31⟩) (⟨0, 1, 31⟩) (@Cash.Proof.epsR ℝ q7 q95) rfl
   have q106 := Cash.Proof.mulL _ _ _ _ _ _ q104 q105 (@Cash.Proof.aj ℝ _ _ _)
   have q107 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 31⟩) rfl) q106 (Cash.L.negD _ _ 5 q97 (Cash.L.packD _ _ q103))
   have q108 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q109 := @Cash.Proof.cLeaf ℝ q7 q95 (⟨0, 1, 31⟩) (⟨1, 0, 31⟩) rfl
   have q110 := Cash.Proof.both _ _ _ _ _ _ _ q108 q109 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q111 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 31⟩ q95)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q110 q107)
   have q112 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨12800, 0, 0⟩) (⟨0, 12800, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q113 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 31⟩) (⟨12800, 0, 0⟩) (⟨400, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q95) rfl
   have q114 := Cash.Proof.mulL _ _ _ _ _ _ q112 q113 (@Cash.Proof.aj ℝ _ _ _)
   have q115 := Cash.Proof.hmul _ _ _ _ _ q111 (@Cash.Proof.hpos ℝ q7 (⟨12800, 0, 0⟩) rfl) q114
   have q116 := @Cash.Proof.aLeaf ℝ q7 Cash.Proof.eps (⟨88720438054899632879, 0, 99999999⟩) (⟨0, 12800, 0⟩) (⟨88720436774899632879, 0, 99999999⟩) rfl
   have q117 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨88720436774899632879, 0, 99999999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨400, 0, 0⟩ q95)
   have q118 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨88720436774899632879, 0, 99999999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨400, 0, 0⟩ q95)) (Cash.Proof.leaf ⟨0, 1279965342641, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q119 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q116 q117) q118
   have q120 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q89 q90 q93) q115 q119
   have q122 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) q43 (@Cash.L.topD ℝ q7 q24)
   have q126 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q7 q52) rfl
   have q127 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q50) rfl
   have q128 := Cash.Proof.mulL _ _ _ _ _ _ q126 q127 (@Cash.Proof.aj ℝ _ _ _)
   have q130 := Cash.Proof.mLeaf _ _ _ (⟨600, 0, 0⟩) (⟨1, 0, 0⟩) (⟨600, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q95) rfl
   have q131 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q7 600) (@Cash.Proof.normAtom ℝ q7 r.p) q130
   have q132 := @Cash.Proof.cLeaf ℝ q7 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q133 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 (log q14)) q132
   let q134 := Cash.Proof.leaf ⟨600, 0, 0⟩ q95
   have q135 := Cash.Proof.normSub _ _ _ _ _ q131 q133 (@Cash.Proof.aj ℝ q7 q134 q16)
   have q136 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q135 (And.right (Cash.L.Rules.exp (600 * r.p)))
   have q137 := Cash.Proof.mLeaf _ _ _ (⟨600, 0, 0⟩) (⟨1, 0, 599⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q95) rfl
   have q138 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 599⟩) (⟨0, 1, 599⟩) (@Cash.Proof.epsR ℝ q7 q15) rfl
   have q139 := Cash.Proof.mulL _ _ _ _ _ _ q137 q138 (@Cash.Proof.aj ℝ _ q100 _)
   have q140 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 599⟩) rfl) q139 (Cash.L.packD _ _ q136)
   have q141 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q100 (Cash.Proof.leaf ⟨0, 1, 599⟩ q15)) Cash.Proof.Kind.eq q140
   have q142 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨600, 0, 0⟩) (⟨600, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q95) rfl
   have q143 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 599⟩) (⟨600, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q15) rfl
   have q144 := Cash.Proof.mulL _ _ _ _ _ _ q142 q143 (@Cash.Proof.aj ℝ q7 q134 q16)
   let q147 := Cash.Proof.leaf ⟨2, 0, 0⟩ q9
   let q148 := Cash.Proof.pre (Cash.L.Lg q147) 1 Cash.Proof.eps
   let q149 := Cash.Proof.leaf ⟨1, 0, 0⟩ q148
   let q150 := Cash.Proof.node (Cash.Proof.node q12 (Cash.Proof.leaf ⟨0, 1, 0⟩ q52)) q149
   have q151 := @Cash.Proof.cLeaf ℝ q7 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q152 := @Cash.Proof.left0 ℝ _ q77 q53 q12 Cash.Proof.z q53 q151 (@Cash.Proof.azl ℝ q7 q53)
   have q153 := @Cash.Proof.cLeaf ℝ q7 q148 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q154 := @Cash.Proof.both ℝ _ (Cash.Proof.node q77 q53) (Cash.Proof.leaf ⟨0, 1, 0⟩ q148) q12 q149 q53 Cash.Proof.z q53 q152 q153 (@Cash.Proof.azr ℝ q7 q53)
   have q155 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q10) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q147) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q34) q29 (@Cash.Proof.aj ℝ q7 q12 q149) q154
   have q158 := @Cash.Proof.cLeaf ℝ q7 q148 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q159 := @Cash.Proof.cLeaf ℝ q7 q52 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q160 := Cash.Proof.both _ _ _ _ _ _ _ q74 q159 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q161 := Cash.Proof.both _ _ _ _ _ _ _ q160 q158 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q165 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q7 q148) rfl
   have q166 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q7 q11) rfl
   have q167 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q52) rfl
   have q168 := Cash.Proof.mulL _ _ _ _ _ _ q166 q167 (@Cash.Proof.aj ℝ _ _ _)
   let q169 := Cash.Proof.leaf ⟨1, 0, 1⟩ q11
   let q170 := Cash.Proof.leaf ⟨1, 0, 1⟩ q148
   have q171 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q169 (Cash.Proof.leaf ⟨0, 1, 1⟩ q52)) q170
   have q173 := @Cash.Proof.cLeaf ℝ q7 q52 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   let q174 := Cash.Proof.node q169 q16
   have q175 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q7 q16 q169) q173 (@Cash.Proof.azr ℝ q7 q174)
   have q176 := Cash.Proof.left1 _ _ _ _ _ q175 (@Cash.Proof.aj ℝ q7 q134 q174)
   let q177 := Cash.Proof.leaf ⟨0, 1, 1⟩ q50
   have q178 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q134 q174) (Cash.Proof.node q170 q177)
   have q179 := Cash.Proof.both _ _ _ _ _ _ _ q176 (@Cash.Proof.ajs ℝ q7 q177 q170) q178
   have q181 := @Cash.Proof.aLeaf ℝ q7 q95 (⟨400, 0, 0⟩) (⟨600, 0, 0⟩) (⟨1000, 0, 0⟩) rfl
   have q182 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨88720436774899632879, 0, 99999999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1000, 0, 0⟩ q95)
   let q183 := Cash.Proof.node (Cash.Proof.leaf ⟨88720436774899632879, 0, 99999999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1000, 0, 0⟩ q95)
   have q184 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q181 q182) (@Cash.Proof.aj ℝ q7 q183 q174)
   have q185 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 1279965342641, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q177
   let q186 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1279965342641, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q177
   have q187 := Cash.Proof.right1 _ _ _ _ _ q185 (@Cash.Proof.aj ℝ q7 q170 q186)
   let q188 := Cash.Proof.node q183 q174
   let q189 := Cash.Proof.node q170 q186
   have q190 := Cash.Proof.both _ _ _ _ _ _ _ q184 q187 (@Cash.Proof.aj ℝ q7 q188 q189)
   let q193 := Cash.Proof.node q12 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q148) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
   have q194 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q10) q80 (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q147) q26 (@Cash.Proof.aj ℝ _ q12 _) (@Cash.Proof.both ℝ _ q77 _ q12 _ _ q149 q149 q151
     (@Cash.Proof.left1 ℝ _ q149 _ _ _ q149 q81 (@Cash.Proof.azr ℝ _ q149)) (@Cash.Proof.azl ℝ _ q149))
   have q197 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q198 := Cash.Proof.both _ _ _ _ _ _ _ q153 q197 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q199 := Cash.Proof.both _ _ _ _ _ _ _ q74 q198 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q203 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q148) rfl
   have q204 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q85 rfl
   have q205 := Cash.Proof.mulL _ _ _ _ _ _ q203 q204 (@Cash.Proof.aj ℝ _ _ _)
   let q206 := Cash.Proof.leaf ⟨0, 1, 1⟩ q148
   have q207 := @Cash.Proof.aj ℝ q7 q169 (Cash.Proof.node q206 (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
   have q209 := @Cash.Proof.hpos ℝ q7 (⟨50000000, 0, 34657358⟩) rfl
   have q210 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
   have q211 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q212 := Cash.L.log2Lower _ _ q80 (Cash.Proof.left0 _ _ _ _ _ q210 q211)
   have q213 := Cash.Proof.both _ _ _ _ _ _ _ q210 q197 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q214 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q215 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q85 rfl
   have q216 := Cash.Proof.mulL _ _ _ _ _ _ q214 q215 (@Cash.Proof.aj ℝ _ _ _)
   have q217 := Cash.L.posScaleD _ _ _ 2 q209 q216 (Cash.L.negD _ _ 1 q213 (Cash.L.packD _ _ q212))
   have q218 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
   have q219 := Cash.Proof.both _ _ _ _ _ _ _ q108 q218 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q220 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q219 q217)
   have q221 := @Cash.Proof.hpos ℝ q7 (⟨88720436774899632879, 0, 99999999⟩) rfl
   have q222 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨88720436774899632879, 0, 99999999⟩) (⟨0, 88720436774899632879, 99999999⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q223 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨88720436774899632879, 0, 99999999⟩) (⟨2559930685281, 0, 1⟩) q85 rfl
   have q224 := Cash.Proof.mulL _ _ _ _ _ _ q222 q223 (@Cash.Proof.aj ℝ _ _ _)
   have q225 := Cash.Proof.mLeaf _ _ _ (⟨2000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2000, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q95) rfl
   have q226 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q7 2000) (@Cash.Proof.normAtom ℝ q7 r.p) q225
   have q227 := @Cash.Proof.cLeaf ℝ q7 q50 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q228 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ _ _) q227
   have q229 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨2000, 0, 0⟩ q95) q56
   have q230 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q226 q228 q229) (And.right (Cash.L.Rules.exp q4))
   have q231 := Cash.Proof.mLeaf _ _ _ (⟨2000, 0, 0⟩) (⟨1, 0, 1999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q95) rfl
   have q232 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1999⟩) (⟨0, 1, 1999⟩) (@Cash.Proof.epsR ℝ q7 q50) rfl
   have q233 := Cash.Proof.mulL _ _ _ _ _ _ q231 q232 (@Cash.Proof.aj ℝ _ q100 _)
   have q234 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1999⟩) rfl) q233 (Cash.L.packD _ _ q230)
   have q235 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q100 (Cash.Proof.leaf ⟨0, 1, 1999⟩ q50)) Cash.Proof.Kind.eq q234
   have q236 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1000, 0⟩) (⟨0, 1000, 0⟩) (@Cash.Proof.epsR ℝ q7 q95) rfl
   have q237 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1999⟩) (⟨0, 1000, 0⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q7 q50) rfl
   have q238 := Cash.Proof.mulL _ _ _ _ _ _ q236 q237 (@Cash.Proof.aj ℝ _ _ _)
   have q239 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q220 q221 q224) (Cash.Proof.heqMul _ _ _ q235 q238) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)
     (@Cash.Proof.aj ℝ _ _ _))
   let q240 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 88720436774899632879, 99999999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1000, 0⟩ q95)
   have q241 := @Cash.Proof.aLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 1⟩) (⟨2559930685281, 0, 1⟩) (⟨1279965342641, 0, 0⟩) rfl
   let q242 := Cash.Proof.leaf ⟨1, 0, 1⟩ q50
   have q243 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1279965342641, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q242
   let q244 := Cash.Proof.node (Cash.Proof.leaf ⟨1279965342641, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q242
   have q245 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q241 q243) (@Cash.Proof.aj ℝ q7 q206 q244)
   let q246 := Cash.Proof.node q240 q169
   let q247 := Cash.Proof.node q206 q244
   have q248 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q7 q169 q240) q245 (@Cash.Proof.aj ℝ q7 q246 q247)
   have q250 := @Cash.Proof.aLeaf ℝ q7 q11 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
   have q251 := @Cash.Proof.left0 ℝ _ q169 q16 q169 q12 q17 q250 (@Cash.Proof.aj ℝ q7 q12 q16)
   have q252 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨88720436774899632879, 0, 99999999⟩) (⟨0, 88720436774899632879, 99999999⟩) rfl
   have q253 := @Cash.Proof.cLeaf ℝ q7 q95 (⟨1000, 0, 0⟩) (⟨0, 1000, 0⟩) rfl
   have q254 := Cash.Proof.both _ _ _ _ _ _ _ q252 q253 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q255 := Cash.Proof.both _ _ _ _ _ _ _ q254 q251 (@Cash.Proof.azl ℝ q7 q17)
   have q256 := @Cash.Proof.cLeaf ℝ q7 q148 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q257 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1279965342641, 0⟩) (⟨1279965342641, 0, 0⟩) rfl
   have q258 := @Cash.Proof.cLeaf ℝ q7 q50 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q259 := Cash.Proof.both _ _ _ _ _ _ _ q257 q258 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q260 := Cash.Proof.both _ _ _ _ _ _ _ q256 q259 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q261 := @Cash.Proof.both ℝ _ q188 q189 q246 q247 q17 Cash.Proof.z q17 q255 q260 (@Cash.Proof.azr ℝ q7 q17)
   have q264 := fun (q1 : ¬Nat.cast (q2 * (q2 * 2)) ≤ q5) => have q37 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q36 (@Cash.Proof.negLE ℝ _ _ q5 q1) :); have q42 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) q41
     (Cash.L.packD _ _ q37) :); have q46 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) q45 q42 :); have q59 := (fun (q22 : Cash.L.D q24 6) => have q55 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q7
     (⟨2, 0, 0⟩) rfl) q43 q22 :); (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q34) q47 q49 q54 _ 1 _ _ q55 (Cash.L.packD _ _ q25) q46 (@Cash.L.topD ℝ q7 q57) (@Eq.refl Bool true) :) :); have q61 := (fun
     (q18 : Cash.L.D q10 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ q9 q9 _ _ _ _ (@Cash.Proof.preB ℝ _ q8 _ _ _ 1 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ 5 _ q18 (Cash.L.packD _ _ q21) (Cash.L.refute _ _ q59) rfl :);
     have q73 := (fun (q6 : Cash.L.D q17 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q10) (@Cash.L.linkGiven ℝ _ _ q14 _ _ (@Cash.Proof.normAtom ℝ _ q14) (@Cash.Proof.normAtom ℝ _ _))
     (@Cash.Proof.left1 ℝ _ q10 _ _ _ q10 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ q10)) (@Cash.Proof.left1 ℝ _ q12 q16 _ _ q12 (@Cash.Proof.cLeaf ℝ _ q15 _ _ rfl) (@Cash.Proof.azr ℝ _ q12)) _ _ 6 _ (Cash.L.refute _ _ q61)
     (@Cash.L.topD ℝ _ _) (Cash.L.negD _ _ 5 q71 (Cash.L.packD _ _ q68)) q6 rfl :); have q78 := (@Cash.L.unpackD ℝ q7 (Cash.Proof.node q77 (Cash.Proof.leaf ⟨1, 0, 0⟩ q15)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q76
     (Cash.L.refute _ _ q73)) :); have q124 := (fun (q121 : Cash.L.D q57 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q34) q47 q49 q54 _ 1 _ _ q122 (Cash.L.packD _ _ q25) q46 q121 rfl :);
     have q125 := (@Cash.L.unpackD ℝ q7 q57 Cash.Proof.Kind.gt (Cash.L.refute _ _ q124) :); have q129 := (Cash.Proof.hmul _ _ _ _ _ q125 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) q128 :);
     have q145 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q129 (Cash.Proof.heqMul _ _ _ q141 q144) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ q134 q16 _ _ _ (@Cash.Proof.ajs ℝ _ _ q16) (@Cash.Proof.aj ℝ _ q134 _))
     (@Cash.Proof.aj ℝ _ _ _)) :); have q156 := (@Cash.L.weaken ℝ _ q24 1 3 rfl (Cash.L.refute _ _ q59) :); have q157 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) q43 q156 :); have q163 := (fun
     (q146 : Cash.L.D q150 3) => Cash.L.orClash _ _ _ _ q155 q157 (Cash.L.negD _ _ _ q161 q146) :); have q164 := (@Cash.L.unpackD ℝ q7 q150 Cash.Proof.Kind.eq (Cash.L.refute _ _ q163) :); have q172 := (Cash.Proof.heqMul _ _ _ q164
     (Cash.Proof.mulL _ _ _ _ _ _ q168 q165 q171) :); have q180 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q145 q172 q179 :); have q191 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q120 q180 q190 :);
     have q195 := (@Cash.L.weaken ℝ _ q10 1 3 rfl (Cash.L.refute _ _ q61) :); have q196 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) q26 q195 :); have q201 := (fun (q192 : Cash.L.D q193 3) =>
     Cash.L.orClash _ _ _ _ q194 q196 (Cash.L.negD _ _ _ q199 q192) :); have q202 := (@Cash.L.unpackD ℝ q7 q193 Cash.Proof.Kind.eq (Cash.L.refute _ _ q201) :); have q208 := (Cash.Proof.heqMul _ _ _ q202
     (Cash.Proof.mulL _ _ _ _ _ _ q166 q205 q207) :); have q249 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q208 q239 q248 :); have q262 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q191 q249 q261 :);
     have q263 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q78 q262 (@Cash.Proof.both ℝ _ q77 _ q12 q16 _ _ _ q151 q132 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) :); (Cash.Proof.hfalse q263 :)
   exact Classical.byContradiction q264)

lemma fine_index_size : Fintype.card r.FineIndex ≤ exp (3*10^10*r.p) := by
  rw [Fintype.card_prod,Fintype.card_prod]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Fintype.card (Mesh.I (fine r))
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   let q5 := 3 * 10 ^ 10 * r.p
   let q6 := rexp q5
   let q7 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q8 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q7 10)
   have q9 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q10 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q11 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q8 q9) q10
   have q12 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100000, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q13 := Cash.Proof.powSucc _ _ _ _ _ q11 (@Cash.Proof.normNat ℝ q7 10) q12
   have q14 := Cash.Proof.mLeaf _ _ _ (⟨100000, 0, 0⟩) (⟨100000, 0, 0⟩) (⟨10000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q15 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨10000000000, 0, 0⟩) (⟨30000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q16 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q7 3) (Cash.Proof.powDouble _ _ _ _ q13 q14) q15
   let q17 := Cash.Proof.pre r.p 1 Cash.Proof.eps
   have q18 := Cash.Proof.mLeaf _ _ _ (⟨30000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨30000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q17) rfl
   have q19 := Cash.Proof.normMul _ _ _ _ _ q16 (@Cash.Proof.normAtom ℝ q7 r.p) q18
   let q20 := log q6
   let q21 := Cash.Proof.pre q20 1 Cash.Proof.eps
   have q22 := @Cash.Proof.cLeaf ℝ q7 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q20) q22
   let q24 := Cash.Proof.leaf ⟨30000000000, 0, 0⟩ q17
   let q25 := Cash.Proof.leaf ⟨0, 1, 0⟩ q21
   have q26 := Cash.Proof.normSub _ _ _ _ _ q19 q23 (@Cash.Proof.ajs ℝ q7 q24 q25)
   have q27 := @And.right (0 < q6) (q20 = q5) (Cash.L.Rules.exp q5)
   have q28 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q26 q27
   have q29 := @Cash.Proof.cLeaf ℝ q7 q21 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q30 := @Cash.Proof.cLeaf ℝ q7 q17 (⟨30000000000, 0, 0⟩) (⟨0, 30000000000, 0⟩) rfl
   have q31 := Cash.Proof.both _ _ _ _ _ _ _ q29 q30 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q32 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q21) (Cash.Proof.leaf ⟨0, 30000000000, 0⟩ q17)) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q31 (Cash.L.packD _ _ q28))
   let q33 : ℝ := Nat.cast q2
   let q34 := Cash.Proof.pre q33 1 Cash.Proof.eps
   let q35 := Cash.Proof.leaf ⟨1, 0, 0⟩ q34
   let q36 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q33 2 Cash.Proof.eps)
   have q37 := Cash.Proof.preB q33 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
   have q38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q37 rfl
   let q39 := Cash.Proof.pre (Cash.L.Lg q35) 1 Cash.Proof.eps
   have q40 := @Cash.Proof.aLeaf ℝ q7 q39 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q41 := @Cash.Proof.cLeaf ℝ q7 q39 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q42 := Cash.Proof.pre (Cash.L.Lg q36) 1 Cash.Proof.eps
   let q43 := Cash.Proof.leaf ⟨1, 0, 0⟩ q42
   have q44 := Cash.Proof.left0 _ _ _ _ _ q41 (@Cash.Proof.azl ℝ q7 q43)
   have q45 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q35) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q36) q38 q40 q44
   have q46 := @Cash.Proof.cLeaf ℝ q7 q42 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q47 := Cash.Proof.both _ _ _ _ _ _ _ q41 q46 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q48 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q39) rfl
   have q49 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q42) rfl
   have q50 := Cash.Proof.mulL _ _ _ _ _ _ q48 q49 (@Cash.Proof.aj ℝ _ _ _)
   have q51 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) q50 (Cash.L.negD _ _ 4 q47 (Cash.L.packD _ _ q45))
   let q52 := Cash.Proof.leaf ⟨1, 0, 0⟩ q39
   have q53 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q52 (Cash.Proof.leaf ⟨0, 1, 1⟩ q42)) Cash.Proof.Kind.eq q51
   have q54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q39) rfl
   have q55 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q42) rfl
   have q56 := Cash.Proof.mulL _ _ _ _ _ _ q54 q55 (@Cash.Proof.aj ℝ _ _ _)
   let q58 := rexp (10 ^ 10 * r.p)
   let q59 := Cash.Proof.pre (log q58) 1 Cash.Proof.eps
   let q60 := Cash.Proof.leaf ⟨0, 1, 0⟩ q59
   let q63 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q33 3 Cash.Proof.eps)
   have q64 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q6 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q6) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q7 Cash.Proof.z))
     (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp q5))
   have q65 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q33) (@Cash.Proof.normAtom ℝ q7 q33) q38
   have q66 := Cash.Proof.preB q33 _ _ _ 1 2 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
   have q67 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q66 rfl
   have q68 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q33) (Eq.trans (@Cash.Rules.castNatMul ℝ q7 q2 q2) q65) q67
   let q69 := Cash.Proof.pre q6 1 Cash.Proof.eps
   have q70 := @Cash.Proof.cLeaf ℝ q7 q69 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q71 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q6) q70
   have q72 := @Cash.Proof.aj ℝ q7 q63 (Cash.Proof.leaf ⟨0, 1, 0⟩ q69)
   have q73 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.castNatMul ℝ _ q2 _) q68) q71 q72
   have q79 := @Cash.Proof.cLeaf ℝ q7 q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q80 := Cash.Proof.leaf ⟨0, 1, 0⟩ q34
   have q81 := @Cash.Proof.normNeg ℝ _ q33 q35 q80 (@Cash.Proof.normAtom ℝ q7 q33) q79
   let q82 := Cash.Proof.pre q58 1 Cash.Proof.eps
   let q83 := Cash.Proof.leaf ⟨1, 0, 0⟩ q82
   have q84 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q58) q81 (@Cash.Proof.aj ℝ q7 q83 q80)
   have q85 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q84 (fine_size r)
   have q86 := @Cash.Proof.cLeaf ℝ q7 q82 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q87 := @Cash.Proof.cLeaf ℝ q7 q34 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q88 := @Cash.Proof.both ℝ _ q83 q80 (Cash.Proof.leaf ⟨0, 1, 0⟩ q82) q35 Cash.Proof.z Cash.Proof.z Cash.Proof.z q86 q87 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q91 := @Cash.Proof.cLeaf ℝ q7 q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q92 := @Cash.Proof.cLeaf ℝ q7 q59 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q93 := Cash.Proof.both _ _ _ _ _ _ _ q91 q92 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   let q94 := Cash.Proof.leaf ⟨0, 1, 0⟩ q39
   let q95 := Cash.Proof.leaf ⟨1, 0, 0⟩ q59
   have q97 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) (@Cash.Proof.epsR ℝ q7 q39) rfl
   have q98 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q59) rfl
   have q99 := Cash.Proof.mulL _ _ _ _ _ _ q97 q98 (@Cash.Proof.aj ℝ _ _ _)
   have q101 := @Cash.Proof.aLeaf ℝ q7 q39 (⟨2, 0, 0⟩) (⟨0, 3, 0⟩) (⟨0, 1, 0⟩) rfl
   let q102 := Cash.Proof.leaf ⟨3, 0, 0⟩ q59
   have q103 := Cash.Proof.right0 _ _ _ _ _ q101 (@Cash.Proof.aj ℝ q7 q94 q102)
   let q104 := Cash.Proof.leaf ⟨0, 1, 0⟩ q42
   have q105 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q94 q102) q104
   let q108 := Cash.Proof.pre (Cash.L.Lg q63) 1 Cash.Proof.eps
   let q109 := Cash.Proof.leaf ⟨1, 0, 0⟩ q108
   let q110 := Cash.Proof.node q109 q25
   let q116 := Cash.Proof.node (Cash.Proof.node q52 (Cash.Proof.leaf ⟨0, 1, 0⟩ q108)) q43
   have q117 := @Cash.Proof.cLeaf ℝ q7 q39 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q118 := @Cash.Proof.left0 ℝ _ q94 q109 q52 Cash.Proof.z q109 q117 (@Cash.Proof.azl ℝ q7 q109)
   have q119 := @Cash.Proof.cLeaf ℝ q7 q42 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q120 := @Cash.Proof.both ℝ _ (Cash.Proof.node q94 q109) q104 q52 q43 q109 Cash.Proof.z q109 q118 q119 (@Cash.Proof.azr ℝ q7 q109)
   have q121 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q35) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q36) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q63) q67 (@Cash.Proof.aj ℝ q7 q52 q43) q120
   have q123 := @Cash.Proof.cLeaf ℝ q7 q108 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q124 := Cash.Proof.both _ _ _ _ _ _ _ q91 q123 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q125 := Cash.Proof.both _ _ _ _ _ _ _ q124 q46 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q129 := Cash.Proof.mLeaf _ _ _ (⟨10000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q17) rfl
   have q130 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q13 q14) (@Cash.Proof.normAtom ℝ q7 r.p) q129
   have q131 := @Cash.Proof.cLeaf ℝ q7 q59 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q132 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ _ _) q131
   have q133 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.leaf ⟨10000000000, 0, 0⟩ q17) q60
   have q134 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q130 q132 q133) (And.right (Cash.L.Rules.exp (10 ^ 10 * r.p)))
   have q135 := @Cash.Proof.cLeaf ℝ q7 q17 (⟨10000000000, 0, 0⟩) (⟨0, 10000000000, 0⟩) rfl
   have q136 := Cash.Proof.both _ _ _ _ _ _ _ q92 q135 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q137 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q95 (Cash.Proof.leaf ⟨0, 10000000000, 0⟩ q17)) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q136 (Cash.L.packD _ _ q134))
   have q138 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 3, 0⟩) (⟨0, 3, 0⟩) (@Cash.Proof.epsR ℝ q7 q59) rfl
   have q139 := Cash.Proof.mLeaf _ _ _ (⟨0, 10000000000, 0⟩) (⟨0, 3, 0⟩) (⟨30000000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q17) rfl
   have q140 := Cash.Proof.mulL _ _ _ _ _ _ q138 q139 (@Cash.Proof.aj ℝ _ _ q24)
   have q142 := @Cash.Proof.cLeaf ℝ q7 q108 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q143 := @Cash.Proof.cLeaf ℝ q7 q59 (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
   have q144 := Cash.Proof.both _ _ _ _ _ _ _ q117 q143 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q145 := Cash.Proof.both _ _ _ _ _ _ _ q144 q142 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q146 := Cash.Proof.both _ _ _ _ _ _ _ q119 (@Cash.Proof.aj ℝ q7 q25 q24) (@Cash.Proof.azl ℝ q7 (Cash.Proof.node q25 q24))
   have q147 := Cash.Proof.both _ _ _ _ _ _ _ q145 q146 (@Cash.Proof.azl ℝ q7 (Cash.Proof.node q25 q24))
   have q150 := fun (q1 : ¬Nat.cast (q2 * (q2 * q2)) ≤ q6) => have q74 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q73 (@Cash.Proof.negLE ℝ _ _ q6 q1) :); have q76 := (fun (q62 : Cash.L.D q63 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _
     (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q63) (@Cash.L.linkGiven ℝ _ _ q6 _ _ (@Cash.Proof.normAtom ℝ _ q6) (@Cash.Proof.normAtom ℝ q7 q20)) (@Cash.Proof.left1 ℝ _ q63 _ _ _ q63 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
     (@Cash.Proof.azr ℝ _ q63)) (@Cash.Proof.left1 ℝ _ _ q25 _ _ _ q29 (@Cash.Proof.azr ℝ _ _)) _ 1 1 _ q62 (Cash.L.packD _ _ q64) (Cash.L.packD _ _ q74) (@Cash.L.topD ℝ _ _) rfl :); have q78 := (fun (q61 : Cash.L.D q35 6) =>
     Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ q34 _ _ _ _ _ (@Cash.Proof.preB ℝ _ q33 _ _ _ 1 2 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)) rfl) _ 5 _ q61 (Cash.L.packD _ _ (Cash.Proof.hsq _ _ q38)) (Cash.L.refute _ _ q76) rfl :);
     have q90 := (fun (q57 : Cash.L.D (Cash.Proof.node q52 q60) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q35) (@Cash.L.linkGiven ℝ _ _ q58 _ _ (@Cash.Proof.normAtom ℝ _ q58)
     (@Cash.Proof.normAtom ℝ _ _)) (@Cash.Proof.left0 ℝ _ _ q35 _ _ q35 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ q35)) (@Cash.Proof.left1 ℝ _ q52 q60 _ _ q52 (@Cash.Proof.cLeaf ℝ _ q59 _ _ rfl)
     (@Cash.Proof.azr ℝ _ q52)) _ _ 6 _ (Cash.L.refute _ _ q78) (@Cash.L.topD ℝ _ _) (Cash.L.negD _ _ 5 q88 (Cash.L.packD _ _ q85)) q57 rfl :); have q96 := (@Cash.L.unpackD ℝ q7 (Cash.Proof.node q94 q95) Cash.Proof.Kind.ge
     (Cash.L.negD _ _ _ q93 (Cash.L.refute _ _ q90)) :); have q100 := (Cash.Proof.hmul _ _ _ _ _ q96 (@Cash.Proof.hpos ℝ q7 (⟨3, 0, 0⟩) rfl) q99 :); have q106 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _
     (Cash.Proof.heqMul _ _ _ q53 q56) q100 (Cash.Proof.left0 _ _ _ _ _ q103 q105) :); have q112 := (fun (q107 : Cash.L.D q110 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q63)
     (@Cash.L.linkGiven ℝ _ _ q6 _ _ (@Cash.Proof.normAtom ℝ q7 q6) (@Cash.Proof.normAtom ℝ q7 q20)) (@Cash.Proof.left1 ℝ _ q63 _ _ _ q63 (@Cash.Proof.cLeaf ℝ _ q69 _ _ rfl) (@Cash.Proof.azr ℝ _ q63))
     (@Cash.Proof.left1 ℝ _ q109 q25 _ _ q109 q29 (@Cash.Proof.azr ℝ _ q109)) _ 1 1 _ (@Cash.L.topD ℝ q7 q63) (Cash.L.packD _ _ q64) (Cash.L.packD _ _ q74) q107 rfl :); have q113 := (@Cash.L.unpackD ℝ q7 q110 Cash.Proof.Kind.gt
     (Cash.L.refute _ _ q112) :); have q114 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q106 q113 (@Cash.Proof.both ℝ _ _ q104 q109 q25 _ _ _ (@Cash.Proof.aj ℝ _ _ q109) (@Cash.Proof.aj ℝ _ q104 q25) (@Cash.Proof.aj ℝ _ _ _)) :);
     have q122 := (@Cash.L.weaken ℝ _ q63 1 3 rfl (Cash.L.refute _ _ q76) :); have q127 := (fun (q115 : Cash.L.D q116 3) => Cash.L.orClash _ _ _ _ q121 q122 (Cash.L.negD _ _ _ q125 q115) :);
     have q128 := (@Cash.L.unpackD ℝ q7 q116 Cash.Proof.Kind.eq (Cash.L.refute _ _ q127) :); have q141 := (Cash.Proof.hadd _ _ _ _ _ q128 (Cash.Proof.heqMul _ _ _ q137 q140) (@Cash.Proof.both ℝ _ _ q43 _ q24 _ _ _
     (@Cash.Proof.left0 ℝ _ q52 _ _ _ _ (@Cash.Proof.aj ℝ _ q52 _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ q43 q24) (@Cash.Proof.aj ℝ _ _ _)) :);
     have q148 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q114 q141 q147 :); have q149 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q32 q148 (@Cash.Proof.both ℝ _ _ _ q25 q24 _ _ _ q22
     (@Cash.Proof.cLeaf ℝ _ q17 _ _ rfl) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) :); (Cash.Proof.hfalse q149 :)
   exact Classical.byContradiction q150)

lemma row_size : Fintype.card r.RowIndex ≤ exp (10^11*r.p) := by
  rw [Fintype.card_prod]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Fintype.card (FenceIndex r)
   let q3 := Fintype.card (FineIndex r)
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   let q5 := r.p
   let q6 := rexp (10 ^ 11 * q5)
   let q8 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1998)
   let q10 := rexp (2000 * q5)
   let q11 := Cash.Proof.pre (log q10) 1 Cash.Proof.eps
   let q12 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
   let q13 : ℝ := Nat.cast q2
   let q14 := Cash.Proof.pre q13 1 Cash.Proof.eps
   let q15 := Cash.Proof.leaf ⟨1, 0, 0⟩ q14
   let q16 := Cash.Proof.pre (Cash.L.Lg q15) 1 Cash.Proof.eps
   let q17 := Cash.Proof.leaf ⟨0, 1, 0⟩ q16
   let q18 := Cash.Proof.node q12 q17
   have q20 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
     (@Cash.Rules.natNonneg ℝ q8 q3)
   let q22 : ℝ := Nat.cast q3
   let q23 := Cash.Proof.pre q22 1 Cash.Proof.eps
   let q24 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q13 1 q23)
   have q25 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q6 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q6) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
     (And.left (Cash.L.Rules.exp (10 ^ 11 * q5)))
   have q26 := @Cash.Proof.preL ℝ _ q13 Cash.Proof.eps q23 q23 1 (@Cash.Proof.epsL ℝ q8 q23)
   have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q26 (@Eq.refl Bool true)
   have q28 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q13) (@Cash.Proof.normAtom ℝ q8 q22) q27
   let q29 := Cash.Proof.pre q6 1 Cash.Proof.eps
   have q30 := @Cash.Proof.cLeaf ℝ q8 q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q31 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q6) q30
   let q32 := Cash.Proof.leaf ⟨0, 1, 0⟩ q29
   have q33 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.castNatMul ℝ q8 q2 q3) q28) q31 (@Cash.Proof.aj ℝ q8 q24 q32)
   have q35 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q8 q6) (@Cash.Proof.normAtom ℝ _ _)
   have q36 := @Cash.Proof.cLeaf ℝ q8 q29 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q37 := @Cash.Proof.left1 ℝ _ q24 q32 (Cash.Proof.leaf ⟨1, 0, 0⟩ q29) Cash.Proof.z q24 q36 (@Cash.Proof.azr ℝ q8 q24)
   let q38 := Cash.Proof.pre (log q6) 1 Cash.Proof.eps
   have q39 := @Cash.Proof.cLeaf ℝ q8 q38 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q40 := Cash.Proof.pre (Cash.L.Lg q24) 1 Cash.Proof.eps
   let q41 := Cash.Proof.leaf ⟨1, 0, 0⟩ q40
   have q42 := Cash.Proof.left1 _ _ _ _ _ q39 (@Cash.Proof.azr ℝ q8 q41)
   let q43 := Cash.Proof.leaf ⟨0, 1, 0⟩ q38
   let q44 := Cash.Proof.node q41 q43
   have q49 := @Cash.Proof.cLeaf ℝ q8 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q50 := Cash.Proof.leaf ⟨0, 1, 0⟩ q14
   have q51 := @Cash.Proof.normNeg ℝ _ q13 q15 q50 (@Cash.Proof.normAtom ℝ q8 q13) q49
   let q52 := Cash.Proof.pre q10 1 Cash.Proof.eps
   let q53 := Cash.Proof.leaf ⟨1, 0, 0⟩ q52
   have q54 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q10) q51 (@Cash.Proof.ajs ℝ q8 q53 q50)
   have q55 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q54 (fence_size r)
   have q56 := @Cash.Proof.cLeaf ℝ q8 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q57 := @Cash.Proof.cLeaf ℝ q8 q52 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q58 := Cash.Proof.leaf ⟨0, 1, 0⟩ q52
   have q59 := @Cash.Proof.both ℝ _ q50 q53 q15 q58 Cash.Proof.z Cash.Proof.z Cash.Proof.z q56 q57 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q60 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q8 q10) (@Cash.Proof.normAtom ℝ _ _)
   have q61 := @Cash.Proof.cLeaf ℝ q8 q52 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q62 := @Cash.Proof.left1 ℝ _ q15 q58 q53 Cash.Proof.z q15 q61 (@Cash.Proof.azr ℝ q8 q15)
   have q63 := @Cash.Proof.cLeaf ℝ q8 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q64 := Cash.Proof.leaf ⟨1, 0, 0⟩ q16
   have q65 := Cash.Proof.left0 _ _ _ _ _ q63 (@Cash.Proof.azl ℝ q8 q64)
   have q66 := @Cash.Proof.cLeaf ℝ q8 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q67 := @Cash.Proof.cLeaf ℝ q8 q16 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q68 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
   have q69 := @Cash.Proof.both ℝ _ q12 q17 q68 q64 Cash.Proof.z Cash.Proof.z Cash.Proof.z q66 q67 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q73 := @Cash.Proof.hpos ℝ q8 (⟨100000000, 0, 69314718⟩) rfl
   have q74 := @Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
   have q75 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q76 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
   have q77 := Cash.L.log2Upper _ _ q74 (Cash.Proof.left1 _ _ _ _ _ q75 q76)
   have q78 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
   have q79 := @Cash.Proof.epsR ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q80 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q79 rfl
   have q81 := Cash.Proof.mulL _ _ _ _ _ _ q78 q80 (@Cash.Proof.aj ℝ _ _ _)
   have q82 := Cash.L.posScaleD _ _ _ 1 q73 q81 (Cash.L.packD _ _ q77)
   have q83 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q82
   have q84 := @Cash.Proof.hpos ℝ q8 (⟨155264966123857984000, 0, 0⟩) rfl
   have q85 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨155264966123857984000, 0, 0⟩) (⟨155264966123857984000, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
   have q86 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨155264966123857984000, 0, 0⟩) (⟨0, 223999993600000000000, 0⟩) q79 rfl
   have q87 := Cash.Proof.mulL _ _ _ _ _ _ q85 q86 (@Cash.Proof.aj ℝ _ _ _)
   have q93 := @Cash.Proof.hpos ℝ q8 (⟨50000000, 0, 34657358⟩) rfl
   have q94 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
   have q95 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q96 := Cash.L.log2Lower _ _ q74 (Cash.Proof.left0 _ _ _ _ _ q94 q95)
   have q97 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q98 := Cash.Proof.both _ _ _ _ _ _ _ q94 q97 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q99 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
   have q100 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q79 rfl
   have q101 := Cash.Proof.mulL _ _ _ _ _ _ q99 q100 (@Cash.Proof.aj ℝ _ _ _)
   have q102 := Cash.L.posScaleD _ _ _ 2 q93 q101 (Cash.L.negD _ _ 1 q98 (Cash.L.packD _ _ q96))
   have q103 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q104 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
   have q105 := Cash.Proof.both _ _ _ _ _ _ _ q103 q104 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q106 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q105 q102)
   have q107 := @Cash.Proof.hpos ℝ q8 (⟨155264963883858048000, 0, 0⟩) rfl
   have q108 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨155264963883858048000, 0, 0⟩) (⟨0, 155264963883858048000, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
   have q109 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨155264963883858048000, 0, 0⟩) (⟨223999993600000000000, 0, 0⟩) q79 rfl
   have q110 := Cash.Proof.mulL _ _ _ _ _ _ q108 q109 (@Cash.Proof.aj ℝ _ _ _)
   let q112 := Cash.Proof.leaf ⟨1, 0, 0⟩ q23
   let q113 := Cash.Proof.pre (Cash.L.Lg q112) 1 Cash.Proof.eps
   let q114 := Cash.Proof.leaf ⟨0, 1, 0⟩ q113
   let q115 := Cash.Proof.node (Cash.Proof.node q41 q114) q17
   have q116 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q15) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q112) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q24) q27 (@Cash.Proof.ajs ℝ _ q64 _)
     (@Cash.Proof.both ℝ _ _ q17 _ q64 q41 _ q41 (@Cash.Proof.left1 ℝ _ q41 q114 _ _ q41 (@Cash.Proof.cLeaf ℝ _ q113 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ q8 q41)) q67 (@Cash.Proof.azr ℝ q8 q41))
   have q120 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q16) (@Eq.refl Bool true)
   have q121 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q40) (@Eq.refl Bool true)
   have q122 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q113) rfl
   let q123 := Cash.Proof.leaf ⟨0, 1, 0⟩ q40
   let q124 := Cash.Proof.leaf ⟨1, 0, 0⟩ q113
   have q125 := Cash.Proof.mulL _ _ _ _ _ _ q121 q122 (@Cash.Proof.aj ℝ q8 q123 q124)
   have q126 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q123 q124) q64
   have q129 := @Cash.Proof.aLeaf ℝ q8 Cash.Proof.eps (⟨155264966123857984000, 0, 0⟩) (⟨0, 155264963883858048000, 0⟩) (⟨2239999936000, 0, 0⟩) rfl
   have q130 := @Cash.Proof.cLeaf ℝ q8 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q131 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨2239999936000, 0, 0⟩ Cash.Proof.eps)
   have q132 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨155264966123857984000, 0, 0⟩ Cash.Proof.eps) q41 (Cash.Proof.leaf ⟨0, 155264963883858048000, 0⟩ Cash.Proof.eps) q123 (Cash.Proof.leaf ⟨2239999936000, 0, 0⟩ Cash.Proof.eps) Cash.Proof.z
     (Cash.Proof.leaf ⟨2239999936000, 0, 0⟩ Cash.Proof.eps) q129 q130 q131
   have q133 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨2239999936000, 0, 0⟩ Cash.Proof.eps) q124
   let q134 := Cash.Proof.node (Cash.Proof.leaf ⟨2239999936000, 0, 0⟩ Cash.Proof.eps) q124
   have q135 := @Cash.Proof.right0 ℝ _ (Cash.Proof.node (Cash.Proof.leaf ⟨0, 155264963883858048000, 0⟩ Cash.Proof.eps) q123) q124 (Cash.Proof.node (Cash.Proof.leaf ⟨155264966123857984000, 0, 0⟩ Cash.Proof.eps) q41) (Cash.Proof.leaf
     ⟨2239999936000, 0, 0⟩ Cash.Proof.eps) q134 q132 q133
   have q136 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 223999993600000000000, 0⟩) (⟨223999993600000000000, 0, 0⟩) rfl
   let q137 := Cash.Proof.node q43 q64
   have q138 := Cash.Proof.both _ _ _ _ _ _ _ q136 (@Cash.Proof.aj ℝ q8 q43 q64) (@Cash.Proof.azl ℝ q8 q137)
   have q139 := Cash.Proof.both _ _ _ _ _ _ _ q135 q138 (@Cash.Proof.aj ℝ q8 q134 q137)
   let q141 := Cash.Proof.pre q5 1 Cash.Proof.eps
   have q142 := Cash.Proof.mLeaf _ _ _ (⟨2000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2000, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q141) rfl
   have q143 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q8 2000) (@Cash.Proof.normAtom ℝ q8 q5) q142
   have q144 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ _ _) q66
   have q145 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.leaf ⟨2000, 0, 0⟩ q141) q68
   have q146 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q143 q144 q145) (And.right (Cash.L.Rules.exp (2000 * q5)))
   have q147 := @Cash.Proof.cLeaf ℝ q8 q141 (⟨2000, 0, 0⟩) (⟨0, 2000, 0⟩) rfl
   have q148 := Cash.Proof.both _ _ _ _ _ _ _ q63 q147 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q149 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q12 (Cash.Proof.leaf ⟨0, 2000, 0⟩ q141)) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q148 (Cash.L.packD _ _ q146))
   have q150 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q11) (@Eq.refl Bool true)
   have q151 := Cash.Proof.mLeaf _ _ _ (⟨0, 2000, 0⟩) (⟨0, 1, 0⟩) (⟨2000, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q141) rfl
   have q152 := @Cash.Proof.aj ℝ q8 q68 (Cash.Proof.leaf ⟨2000, 0, 0⟩ q141)
   have q153 := Cash.Proof.heqMul _ _ _ q149 (Cash.Proof.mulL _ _ _ _ _ _ q150 q151 q152)
   have q154 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q8 10)
   have q155 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
   have q156 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
   have q157 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q154 q155) q156
   have q158 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100000, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
   have q159 := Cash.Proof.powSucc _ _ _ _ _ q157 (@Cash.Proof.normNat ℝ q8 10) q158
   have q160 := Cash.Proof.mLeaf _ _ _ (⟨100000, 0, 0⟩) (⟨100000, 0, 0⟩) (⟨10000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
   have q161 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨10000000000, 0, 0⟩) (⟨30000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
   have q162 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q8 3) (Cash.Proof.powDouble _ _ _ _ q159 q160) q161
   have q163 := Cash.Proof.mLeaf _ _ _ (⟨30000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨30000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q141) rfl
   have q164 := Cash.Proof.normMul _ _ _ _ _ q162 (@Cash.Proof.normAtom ℝ q8 q5) q163
   have q165 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
   let q166 := 3 * 10 ^ 10 * q5
   let q167 := rexp q166
   let q168 := log q167
   let q169 := Cash.Proof.pre q168 1 Cash.Proof.eps
   have q170 := @Cash.Proof.cLeaf ℝ q8 q169 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q171 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q168) q170
   let q172 := Cash.Proof.leaf ⟨0, 1, 0⟩ q169
   have q173 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.leaf ⟨30000000000, 0, 0⟩ q141) q172
   have q174 := @And.right (0 < q167) (q168 = q166) (Cash.L.Rules.exp q166)
   have q175 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q164 q171 q173) q174
   have q176 := @Cash.Proof.cLeaf ℝ q8 q169 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q177 := @Cash.Proof.cLeaf ℝ q8 q141 (⟨30000000000, 0, 0⟩) (⟨0, 30000000000, 0⟩) rfl
   have q178 := Cash.Proof.both _ _ _ _ _ _ _ q176 q177 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   let q179 := Cash.Proof.leaf ⟨1, 0, 0⟩ q169
   have q180 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q179 (Cash.Proof.leaf ⟨0, 30000000000, 0⟩ q141)) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q178 (Cash.L.packD _ _ q175))
   have q181 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q169) rfl
   have q182 := Cash.Proof.mLeaf _ _ _ (⟨0, 30000000000, 0⟩) (⟨0, 1, 0⟩) (⟨30000000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q141) rfl
   have q183 := Cash.Proof.mulL _ _ _ _ _ _ q181 q182 (@Cash.Proof.aj ℝ _ q172 _)
   have q184 := @Cash.Proof.aLeaf ℝ q8 q141 (⟨2000, 0, 0⟩) (⟨30000000000, 0, 0⟩) (⟨30000002000, 0, 0⟩) rfl
   let q185 := Cash.Proof.leaf ⟨30000002000, 0, 0⟩ q141
   have q186 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q68 q172) q185
   have q187 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q68 q172) q184 q186
   have q188 := Cash.Proof.hadd _ _ _ _ _ q153 (Cash.Proof.heqMul _ _ _ q180 q183) q187
   have q189 := Cash.Proof.mLeaf _ _ _ (⟨10000000000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
   have q190 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q159 q160) (@Cash.Proof.normNat ℝ q8 10) q189
   have q191 := Cash.Proof.mLeaf _ _ _ (⟨100000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q141) rfl
   have q192 := Cash.Proof.normMul _ _ _ _ _ q190 (@Cash.Proof.normAtom ℝ q8 q5) q191
   have q193 := @Cash.Proof.cLeaf ℝ q8 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q194 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ _ _) q193
   have q195 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.leaf ⟨100000000000, 0, 0⟩ q141) q43
   have q196 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q192 q194 q195) (And.right (Cash.L.Rules.exp (10 ^ 11 * q5)))
   have q197 := @Cash.Proof.cLeaf ℝ q8 q141 (⟨100000000000, 0, 0⟩) (⟨0, 100000000000, 0⟩) rfl
   have q198 := Cash.Proof.both _ _ _ _ _ _ _ q39 q197 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   let q199 := Cash.Proof.leaf ⟨1, 0, 0⟩ q38
   have q200 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q199 (Cash.Proof.leaf ⟨0, 100000000000, 0⟩ q141)) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q198 (Cash.L.packD _ _ q196))
   have q201 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
   have q202 := @Cash.Proof.cLeaf ℝ q8 q141 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q203 := Cash.Proof.both _ _ _ _ _ _ _ q201 q202 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q204 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
   have q205 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q8 32) q204
   have q206 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q141) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
   have q207 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q5) q205 q206
   have q208 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q207 (big r)
   have q209 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
   have q210 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 31⟩) (⟨0, 1, 31⟩) (@Cash.Proof.epsR ℝ q8 q141) rfl
   have q211 := Cash.Proof.mulL _ _ _ _ _ _ q209 q210 (@Cash.Proof.aj ℝ _ _ _)
   have q212 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 31⟩) rfl) q211 (Cash.L.negD _ _ 5 q203 (Cash.L.packD _ _ q208))
   have q213 := @Cash.Proof.cLeaf ℝ q8 q141 (⟨0, 1, 31⟩) (⟨1, 0, 31⟩) rfl
   have q214 := Cash.Proof.both _ _ _ _ _ _ _ q103 q213 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q215 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 31⟩ q141)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q214 q212)
   have q216 := @Cash.Proof.hpos ℝ q8 (⟨2239999936000, 0, 0⟩) rfl
   have q217 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2239999936000, 0, 0⟩) (⟨0, 2239999936000, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
   have q218 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 31⟩) (⟨2239999936000, 0, 0⟩) (⟨69999998000, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q141) rfl
   have q219 := Cash.Proof.mulL _ _ _ _ _ _ q217 q218 (@Cash.Proof.aj ℝ _ _ _)
   have q220 := @Cash.Proof.cLeaf ℝ q8 q113 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q221 := Cash.Proof.both _ _ _ _ _ _ _ q220 q176 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   let q223 := Cash.Proof.node q124 q172
   have q224 := @Cash.Proof.left1 ℝ _ q124 q172 q179 Cash.Proof.z q124 q176 (@Cash.Proof.azr ℝ q8 q124)
   have q228 := @Cash.Proof.cLeaf ℝ q8 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q229 := Cash.Proof.leaf ⟨0, 1, 0⟩ q23
   have q230 := @Cash.Proof.normNeg ℝ _ q22 q112 q229 (@Cash.Proof.normAtom ℝ q8 q22) q228
   let q231 := Cash.Proof.pre q167 1 Cash.Proof.eps
   let q232 := Cash.Proof.leaf ⟨1, 0, 0⟩ q231
   have q233 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q167) q230 (@Cash.Proof.ajs ℝ q8 q232 q229)
   have q234 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q233 (fine_index_size r)
   have q235 := @Cash.Proof.cLeaf ℝ q8 q23 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q236 := @Cash.Proof.cLeaf ℝ q8 q231 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q237 := Cash.Proof.leaf ⟨0, 1, 0⟩ q231
   have q238 := @Cash.Proof.both ℝ _ q229 q232 q112 q237 Cash.Proof.z Cash.Proof.z Cash.Proof.z q235 q236 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q239 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q8 q167) (@Cash.Proof.normAtom ℝ q8 q168)
   have q240 := @Cash.Proof.cLeaf ℝ q8 q231 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q241 := @Cash.Proof.left1 ℝ _ q112 q237 q232 Cash.Proof.z q112 q240 (@Cash.Proof.azr ℝ q8 q112)
   let q244 := Cash.Proof.node q114 q179
   have q248 := @Cash.Proof.aLeaf ℝ q8 q141 (⟨0, 100000000000, 0⟩) (⟨69999998000, 0, 0⟩) (⟨0, 30000002000, 0⟩) rfl
   let q249 := Cash.Proof.leaf ⟨0, 30000002000, 0⟩ q141
   have q250 := Cash.Proof.left1 _ _ _ _ _ q248 (@Cash.Proof.aj ℝ q8 q199 q249)
   let q251 := Cash.Proof.node q199 q249
   have q252 := Cash.Proof.right1 _ _ _ _ _ q250 (@Cash.Proof.aj ℝ q8 q179 q251)
   let q253 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 2239999936000, 0⟩ Cash.Proof.eps) q114
   have q254 := @Cash.Proof.aj ℝ q8 q253 (Cash.Proof.node q179 q251)
   have q256 := @Cash.Proof.left1 ℝ _ q68 q172 q179 Cash.Proof.z q68 q176 (@Cash.Proof.azr ℝ q8 q68)
   have q257 := @Cash.Proof.cLeaf ℝ q8 q141 (⟨30000002000, 0, 0⟩) (⟨0, 30000002000, 0⟩) rfl
   have q258 := @Cash.Proof.right1 ℝ _ q199 q249 q185 Cash.Proof.z q199 q257 (@Cash.Proof.azr ℝ q8 q199)
   have q259 := @Cash.Proof.both ℝ _ (Cash.Proof.node q68 q172) q185 q179 q251 q68 q199 (Cash.Proof.node q68 q199) q256 q258 (@Cash.Proof.aj ℝ q8 q68 q199)
   have q260 := @Cash.Proof.aj ℝ q8 q253 (Cash.Proof.node q68 q199)
   have q264 := fun (q1 : ¬Nat.cast (q2 * q3) ≤ q6) => have q34 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q33 (@Cash.Proof.negLE ℝ _ _ q6 q1) :); have q46 := (fun (q21 : Cash.L.D q24 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _
     (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q24) q35 q37 q42 _ 1 1 _ q21 (Cash.L.packD _ _ q25) (Cash.L.packD _ _ q34) (@Cash.L.topD ℝ q8 q44) (@Eq.refl Bool true) :); have q48 := (fun (q19 : Cash.L.D q15 6) =>
     Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ q14 _ _ _ _ _ (@Cash.Proof.preL ℝ _ q13 _ _ _ 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ 5 _ q19 (Cash.L.packD _ _ q20) (Cash.L.refute _ _ q46) rfl :); have q71 := (fun
     (q7 : Cash.L.D q18 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q15) q60 q62 q65 _ _ 6 1 (Cash.L.refute _ _ q48) (@Cash.L.topD ℝ q8 q53) (Cash.L.negD _ _ 5 q59 (Cash.L.packD _ _ q55))
     (Cash.L.negD _ _ _ q69 q7) (@Eq.refl Bool true) :); have q72 := (@Cash.L.unpackD ℝ q8 q18 Cash.Proof.Kind.ge (Cash.L.refute _ _ q71) :); have q90 := (fun (q88 : Cash.L.D q44 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _
     (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q24) q35 q37 q42 _ 1 1 _ (@Cash.L.topD ℝ q8 q24) (Cash.L.packD _ _ q25) (Cash.L.packD _ _ q34) q88 rfl :); have q91 := (@Cash.L.unpackD ℝ q8 q44 Cash.Proof.Kind.gt (Cash.L.refute _ _ q90) :);
     have q92 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q83 q84 q87) q91 (@Cash.Proof.both ℝ _ _ _ q41 q43 _ _ _ (@Cash.Proof.aj ℝ _ _ q41) (@Cash.Proof.aj ℝ _ _ q43) (@Cash.Proof.aj ℝ _ _ _)) :);
     have q117 := (@Cash.L.weaken ℝ _ q24 1 3 rfl (Cash.L.refute _ _ q46) :); have q118 := (fun (q111 : Cash.L.D q115 3) => Cash.L.orClash _ _ _ _ q116 q117 q111 :); have q119 := (@Cash.L.unpackD ℝ q8 q115 Cash.Proof.Kind.eq
     (Cash.L.refute _ _ q118) :); have q127 := (Cash.Proof.heqMul _ _ _ q119 (Cash.Proof.mulL _ _ _ _ _ _ q125 q120 q126) :); have q128 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q106 q107 q110) q127
     (@Cash.Proof.both ℝ _ _ _ _ q64 _ _ _ (@Cash.Proof.right0 ℝ _ q123 q124 _ _ _ (@Cash.Proof.aj ℝ _ _ q123) (@Cash.Proof.aj ℝ _ _ q124)) (@Cash.Proof.aj ℝ _ _ q64) (@Cash.Proof.aj ℝ _ _ _)) :);
     have q140 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q92 q128 q139 :); have q227 := (fun (q225 : Cash.L.D q112 6) => Cash.L.Product.conflict _ _ _ q27 _ _ _ (Cash.L.refute _ _ q48) q225
     (Cash.L.refute _ _ q46) rfl :); have q243 := (fun (q222 : Cash.L.D q223 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q112) q239 q241 q224 _ _ 6 _ (Cash.L.refute _ _ q227)
     (@Cash.L.topD ℝ q8 q232) (Cash.L.negD _ _ 5 q238 (Cash.L.packD _ _ q234)) q222 (@Eq.refl Bool true) :); have q245 := (@Cash.L.negD ℝ _ q223 q244 6 q221 (Cash.L.refute _ _ q243) :);
     have q246 := (@Cash.L.unpackD ℝ q8 q244 Cash.Proof.Kind.ge q245 :); have q247 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q215 q216 q219) q246 (@Cash.Proof.both ℝ _ _ _ q114 q179 _ _ _
     (@Cash.Proof.aj ℝ _ _ q114) (@Cash.Proof.ajs ℝ _ _ q179) (@Cash.Proof.aj ℝ _ _ _)) :); have q255 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q200 q247 (Cash.Proof.right1 _ _ _ _ _ q252 q254) :);
     have q261 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ q188 q255 (Cash.Proof.right1 _ _ _ _ _ q259 q260) :); have q262 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q140 q261
     (@Cash.Proof.both ℝ _ q134 q137 q253 _ _ _ _ (@Cash.Proof.both ℝ _ _ q124 _ q114 _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) q220 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) (@Cash.Proof.right1 ℝ _ q68 q199 q137 q64 _
     (@Cash.Proof.left0 ℝ _ q43 q64 q199 _ q64 q39 (@Cash.Proof.azl ℝ q8 q64)) (@Cash.Proof.aj ℝ _ q68 q64)) (@Cash.Proof.azl ℝ _ _)) :); have q263 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q72 q262 q69 :); (Cash.Proof.hfalse q263 :)
   exact Classical.byContradiction q264)

/-- A line with bounded labels. -/
structure Stencil (axis : Axis) where
  l : Line
  axis_eq : l.axis = axis
  s : Trio ℝ
  bound j : |s j| ≤ 3*r.radius

/-- One row of slope data, pieces and cutting words. -/
structure Row (K Ω : Type) (axis : Axis) extends r.Stencil axis where
  x : Trio (Ω → K)
  cut : Trio Cuts
  over j : (cut j).Over axis

variable {r : Resolution} {axis : Axis}

def Stencil.Near (c : r.Stencil axis) (ε : ℝ)
    (w : Watch K Ω) (X : Trio (Ω → K)) :=
  ∀ j, w.R.Near c.l ε (c.s j) (w.e (X j))

namespace Row

structure Spec (c : r.Row K Ω axis) (a b cost : ℝ) (n : ℕ) : Prop where
  separation : (a+b)*(c.s 2 + r.gap) ≤ a*c.s 0 + b*c.s 1
  int j : Integer cost (c.x j)
  length j : (c.cut j).length = n

/-- Coarse fencing. -/
structure Fence (c : r.Row K Ω axis) (w : Watch K Ω) (X : Trio (Ω → K)) : Prop where
  read j : w.Reads (c.cut j) (X j) (c.x j)
  small j : w.R.Bounded c.l r.radius (w.e (c.x j))
  lo0 : w.Slope c.l (c.s 0) (c.x 0)
  lo1 : w.Slope c.l (c.s 1) (c.x 1)
  hi2 : w.Slope (-c.l) (-c.s 2) (c.x 2)

/-- Final bounds. -/
structure Sound (c : r.Row K Ω axis) (w : Watch K Ω) (X : Trio (Ω → K)) : Prop where
  read j : w.Reads (c.cut j) (X j) (c.x j)
  near : c.Near r.eta w c.x

end Row

/-- Recomposition for a finite list of triples. -/
def Total {I : Type} [Fintype I] (X : Trio (Ω → K)) (Y : I → Trio (Ω → K)) :=
  ∀ w : Watch K Ω, ∀ n p, (∑ i, w.tri n p (Y i)) = w.tri n p X

lemma Total.trans {I J : Type} [Fintype I] [Fintype J] {X : Trio (Ω → K)}
    {Y : I → Trio (Ω → K)} {Z : I → J → Trio (Ω → K)}
    (h : Total X Y) (h' : ∀ i, Total (Y i) (Z i)) :
    Total X (fun ij : I × J => Z ij.1 ij.2) := by
  intro w n p
  rw [Fintype.sum_prod_type]
  exact (Finset.sum_congr rfl fun i _ => h' i w n p).trans (h w n p)

/-! ## Coarse slope fences -/

/-- Chosen lower bound after orienting a coarse bin. -/
def shelf (u : Bool) (i : r.coarse.I) :=
  (if u then -r.coarse.label i else r.coarse.label i) - r.gap

lemma shelf_bound (u : Bool) (i : r.coarse.I) :
    |shelf u i| ≤ 3*r.radius := by
  unfold shelf
  split <;> (first
             | (set_option backward.isDefEq.respectTransparency false in
                let q2 := Mesh.label (coarse r) i
                let q3 := -q2 - gap r
                let q4 := |q3|
                have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                let q7 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                let q8 := |q3|
                let q9 := Cash.Proof.pre q2 1 Cash.Proof.eps
                have q10 := @Cash.Proof.cLeaf ℝ q7 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q2) q10
                let q12 := Cash.Proof.pre (gap r) 1 Cash.Proof.eps
                have q13 := @Cash.Proof.cLeaf ℝ q7 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 (gap r)) q13
                let q15 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
                let q16 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
                have q17 := Cash.Proof.normSub _ _ _ _ _ q11 q14 (@Cash.Proof.aj ℝ q7 q15 q16)
                let q18 := Cash.Proof.pre q4 1 Cash.Proof.eps
                have q19 := @Cash.Proof.cLeaf ℝ q7 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q4) q19
                let q21 := Cash.Proof.leaf ⟨0, 1, 0⟩ q18
                let q22 := Cash.Proof.node q15 q21
                have q23 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q15 q21) (@Cash.Proof.aj ℝ q7 q22 q16)
                have q25 := fun (q6 : q8 = q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q17 q20 q23) q6
                have q27 := @Cash.Proof.cLeaf ℝ q7 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q28 := @Cash.Proof.cLeaf ℝ q7 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q29 := Cash.Proof.both _ _ _ _ _ _ _ q27 q28 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                let q30 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                let q31 := Cash.Proof.node q30 q21
                let q32 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
                have q33 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q30 q21) (@Cash.Proof.aj ℝ q7 q31 q32)
                have q34 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q17 q29) q20 q33
                have q36 := fun (q26 : q8 = -q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q34 q26
                have q37 := And.right (And.right (@Cash.Rules.abs_rule ℝ q7 q3))
                let q39 := Cash.Proof.pre (coarse r).rad 1 Cash.Proof.eps
                have q40 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q39) rfl
                have q41 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q7 3) (@Cash.Proof.normAtom ℝ q7 ((coarse r).rad)) q40
                let q42 := Cash.Proof.pre |q2| 1 Cash.Proof.eps
                have q43 := @Cash.Proof.cLeaf ℝ q7 q42 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q44 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 (|q2|)) q43
                have q45 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.leaf ⟨3, 0, 0⟩ q39) (Cash.Proof.leaf ⟨0, 1, 0⟩ q42)
                have q46 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q41 q44 q45) (Mesh.bound (coarse r) i)
                have q47 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨204, 0, 0⟩) (⟨204, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                have q48 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q7 (⟨204, 0, 0⟩) rfl) q47
                have q49 := And.right (And.right (@Cash.Rules.abs_rule ℝ q7 q2))
                have q50 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ q30 _ (@Cash.Proof.normAtom ℝ q7 (|q2|)) (@Cash.Proof.normNeg ℝ _ _ q15 q30 q11 q27) (@Cash.Proof.aj ℝ _ _ q30)) (And.left q49)
                have q51 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q48 q50 (@Cash.Proof.right0 ℝ _ _ q30 _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ q30))
                let q52 := Cash.Proof.pre (radius r) 1 Cash.Proof.eps
                have q53 := @Cash.Proof.cLeaf ℝ q7 q52 (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
                have q54 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normNat ℝ q7 3) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.epsL ℝ _ _) rfl)) q53
                have q55 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q4) q54 (@Cash.Proof.aj ℝ _ _ _)
                have q59 := Cash.Proof.normAdd _ _ _ _ _ q41 (@Cash.Proof.normNat ℝ q7 4) (@Cash.Proof.ajs ℝ _ _ _)
                have q60 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                have q61 := @Cash.Proof.cLeaf ℝ q7 q39 (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
                have q62 := Cash.Proof.both _ _ _ _ _ _ _ q60 q61 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                let q63 := Cash.Proof.leaf ⟨0, 3, 0⟩ q39
                have q64 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q52) q63
                have q65 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 4, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q52) q63)
                have q66 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (radius r)) (Cash.Proof.normNeg _ _ _ q59 q62) (Cash.Proof.right1 _ _ _ _ _ q64 q65)
                have q67 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q66 (room r)
                have q68 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨100, 0, 0⟩) (⟨0, 100, 0⟩) rfl
                have q69 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q7 100) q68
                have q70 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (radius r)) q69 (@Cash.Proof.ajs ℝ _ _ _)
                have q71 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q70 (radius_big r)
                have q72 := Cash.Proof.mLeaf _ _ _ (⟨0, 100, 0⟩) (⟨2, 0, 0⟩) (⟨0, 200, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                have q73 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q52) rfl
                have q74 := Cash.Proof.mulL _ _ _ _ _ _ q72 q73 (@Cash.Proof.aj ℝ _ _ _)
                have q75 := Cash.Proof.hmul _ _ _ _ _ q71 (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) q74
                have q76 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q7) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                have q77 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (gap r)) q76 (@Cash.Proof.azr ℝ q7 q32)
                have q78 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q77 (gap_pos r)
                have q79 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q75 q78 (@Cash.Proof.left1 ℝ _ _ _ q32 _ _ (@Cash.Proof.aj ℝ _ _ q32) (@Cash.Proof.aj ℝ _ _ _))
                have q80 := @Cash.Proof.aLeaf ℝ q7 Cash.Proof.eps (⟨0, 4, 0⟩) (⟨0, 200, 0⟩) (⟨0, 204, 0⟩) rfl
                have q81 := @Cash.Proof.aLeaf ℝ q7 q52 (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                let q82 := Cash.Proof.node q63 q32
                have q83 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨3, 0, 0⟩ q52) q82
                have q84 := Cash.Proof.both _ _ _ _ _ _ _ q81 (@Cash.Proof.aj ℝ q7 q63 q32) q83
                have q85 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 204, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨3, 0, 0⟩ q52) q82)
                have q86 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q67 q79 (Cash.Proof.both _ _ _ _ _ _ _ q80 q84 q85)
                have q87 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨204, 0, 0⟩) (⟨0, 204, 0⟩) rfl
                let q88 := Cash.Proof.leaf ⟨1, 0, 0⟩ q42
                have q89 := Cash.Proof.left0 _ _ _ _ _ q87 (@Cash.Proof.azl ℝ q7 q88)
                have q90 := @Cash.Proof.cLeaf ℝ q7 q52 (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
                have q91 := @Cash.Proof.right1 ℝ _ q63 q32 q16 Cash.Proof.z q63 q28 (@Cash.Proof.azr ℝ q7 q63)
                have q92 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 3, 0⟩ q52) q16 (Cash.Proof.leaf ⟨3, 0, 0⟩ q52) q82 Cash.Proof.z q63 q63 q90 q91 (@Cash.Proof.azl ℝ q7 q63)
                have q93 := Cash.Proof.both _ _ _ _ _ _ _ q89 q92 (@Cash.Proof.aj ℝ q7 q88 q63)
                have q98 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨203, 0, 0⟩) (⟨203, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                have q99 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q7 (⟨203, 0, 0⟩) rfl) q98
                have q100 := And.left (And.right (@Cash.Rules.abs_rule ℝ q7 q2))
                have q101 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ q2 q88 q15 _ (@Cash.Proof.normAtom ℝ q7 (|q2|)) q11 (@Cash.Proof.aj ℝ _ q88 q15)) q100
                have q102 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q99 q101 (@Cash.Proof.right0 ℝ _ q88 q15 _ _ _ (@Cash.Proof.aj ℝ _ _ q88) (@Cash.Proof.aj ℝ _ _ q15))
                have q105 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q67 (@Cash.Proof.hadd ℝ _ _ _ _ _ _ q75 q46 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)))
                  (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q80 (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.both ℝ _ _ q63 _ _ _ _ _ q81 (@Cash.Proof.cLeaf ℝ _ q39 _ _ rfl) (@Cash.Proof.azr ℝ _ _))
                  (@Cash.Proof.aj ℝ _ _ _))
                have q106 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q32
                have q107 := @Cash.Proof.aLeaf ℝ q7 Cash.Proof.eps (⟨203, 0, 0⟩) (⟨0, 204, 0⟩) (⟨0, 1, 0⟩) rfl
                have q108 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                have q109 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 3, 0⟩ q52) q32 (Cash.Proof.leaf ⟨3, 0, 0⟩ q52) Cash.Proof.z q32 q90 (@Cash.Proof.azl ℝ q7 q32)
                have q110 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q107 q43 q108) q109 q106
                have q112 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q113 := Cash.Proof.both _ _ _ _ _ _ _ q112 q28 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                have q114 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ q16 _ (@Cash.Proof.normOne ℝ _) q14 (@Cash.Proof.aj ℝ _ _ q16)) (gap_le r)
                have q118 := fun (q1 : ¬q4 ≤ 3 * radius r) => have q56 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q55 (Cash.Proof.negLE _ _ _ q1) :); have q96 := (fun (q38 : Cash.Proof.Holds Cash.Proof.Kind.eq
                  (Cash.Proof.node q22 q16)) => have q57 := (Cash.Proof.hadd _ _ _ _ _ q38 q56 (@Cash.Proof.both ℝ _ q22 q16 _ _ q15 _ _ (@Cash.Proof.left1 ℝ _ q15 q21 _ _ q15 (@Cash.Proof.cLeaf ℝ _ q18 _ _ rfl) (@Cash.Proof.azr ℝ _ q15))
                  (@Cash.Proof.ajs ℝ _ q16 _) (@Cash.Proof.aj ℝ _ q15 _)) :); have q58 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q51 q57 (@Cash.Proof.right0 ℝ _ q15 _ _ _ _ (@Cash.Proof.left1 ℝ _ _ q30 q15 _ _ q10
                  (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q94 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q58 q86 q93 :); have q95 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q46 q94
                  (@Cash.Proof.both ℝ _ _ _ q88 q63 _ _ _ (@Cash.Proof.cLeaf ℝ _ q42 _ _ rfl) q61 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) :); (Cash.Proof.hfalse q95 :) :); have q116 := (fun (q97 : Cash.Proof.Holds Cash.Proof.Kind.eq
                  (Cash.Proof.node q31 q32)) => have q103 := (Cash.Proof.hadd _ _ _ _ _ q97 q56 (@Cash.Proof.both ℝ _ q31 q32 _ _ q30 _ _ (@Cash.Proof.left1 ℝ _ q30 q21 _ _ q30 (@Cash.Proof.cLeaf ℝ _ q18 _ _ rfl) (@Cash.Proof.azr ℝ _ q30))
                  (@Cash.Proof.ajs ℝ _ q32 _) (@Cash.Proof.aj ℝ _ q30 _)) :); have q104 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q102 q103 (@Cash.Proof.right0 ℝ _ q30 _ _ _ _ (@Cash.Proof.left1 ℝ _ _ q15 q30 _ _ q27
                  (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q111 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q104 q105 q110 :);
                  have q115 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q114 q111 q113 :); (Cash.Proof.hfalse q115 :) :); (Or.elim (Or.imp q25 q36 (And.right q37)) q96 q116 :)
                exact Classical.byContradiction q118)
             | (set_option backward.isDefEq.respectTransparency false in
                let q2 := Mesh.label (coarse r) i
                let q3 := q2 - gap r
                let q4 := |q3|
                have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                let q7 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                let q8 := |q3|
                let q9 := Cash.Proof.pre (gap r) 1 Cash.Proof.eps
                have q10 := @Cash.Proof.cLeaf ℝ q7 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 (gap r)) q10
                let q12 := Cash.Proof.pre q2 1 Cash.Proof.eps
                let q13 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
                let q14 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
                have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q2) q11 (@Cash.Proof.aj ℝ q7 q13 q14)
                let q16 := Cash.Proof.pre q4 1 Cash.Proof.eps
                have q17 := @Cash.Proof.cLeaf ℝ q7 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q4) q17
                let q19 := Cash.Proof.leaf ⟨0, 1, 0⟩ q16
                let q20 := Cash.Proof.node q13 q19
                have q21 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q13 q19) (@Cash.Proof.aj ℝ q7 q20 q14)
                have q23 := fun (q6 : q8 = q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q15 q18 q21) q6
                have q25 := @Cash.Proof.cLeaf ℝ q7 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q26 := @Cash.Proof.cLeaf ℝ q7 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q27 := Cash.Proof.both _ _ _ _ _ _ _ q25 q26 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                let q28 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
                let q29 := Cash.Proof.node q28 q19
                let q30 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                have q31 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q28 q19) (@Cash.Proof.aj ℝ q7 q29 q30)
                have q32 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q15 q27) q18 q31
                have q34 := fun (q24 : q8 = -q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q32 q24
                have q35 := And.right (And.right (@Cash.Rules.abs_rule ℝ q7 q3))
                let q37 := Cash.Proof.pre (coarse r).rad 1 Cash.Proof.eps
                have q38 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q37) rfl
                have q39 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q7 3) (@Cash.Proof.normAtom ℝ q7 ((coarse r).rad)) q38
                let q40 := |q2|
                let q41 := Cash.Proof.pre q40 1 Cash.Proof.eps
                have q42 := @Cash.Proof.cLeaf ℝ q7 q41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q43 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q40) q42
                have q44 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.leaf ⟨3, 0, 0⟩ q37) (Cash.Proof.leaf ⟨0, 1, 0⟩ q41)
                have q45 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q39 q43 q44) (Mesh.bound (coarse r) i)
                have q46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨204, 0, 0⟩) (⟨204, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                have q47 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q7 (⟨204, 0, 0⟩) rfl) q46
                have q48 := And.left (And.right (@Cash.Rules.abs_rule ℝ q7 q2))
                have q49 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q40 q2 _ q28 _ (@Cash.Proof.normAtom ℝ q7 q40) (@Cash.Proof.normNeg ℝ _ q2 q13 q28 (@Cash.Proof.normAtom ℝ q7 q2) q25)
                  (@Cash.Proof.aj ℝ _ _ q28)) q48
                have q50 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q47 q49 (@Cash.Proof.right0 ℝ _ _ q28 _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ q28))
                let q51 := Cash.Proof.pre (radius r) 1 Cash.Proof.eps
                have q52 := @Cash.Proof.cLeaf ℝ q7 q51 (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
                have q53 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normNat ℝ q7 3) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.epsL ℝ _ _) rfl)) q52
                have q54 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q4) q53 (@Cash.Proof.aj ℝ _ _ _)
                have q58 := Cash.Proof.normAdd _ _ _ _ _ q39 (@Cash.Proof.normNat ℝ q7 4) (@Cash.Proof.ajs ℝ _ _ _)
                have q59 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                have q60 := @Cash.Proof.cLeaf ℝ q7 q37 (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
                have q61 := Cash.Proof.both _ _ _ _ _ _ _ q59 q60 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                let q62 := Cash.Proof.leaf ⟨0, 3, 0⟩ q37
                have q63 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q51) q62
                have q64 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 4, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q51) q62)
                have q65 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (radius r)) (Cash.Proof.normNeg _ _ _ q58 q61) (Cash.Proof.right1 _ _ _ _ _ q63 q64)
                have q66 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q65 (room r)
                have q67 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨100, 0, 0⟩) (⟨0, 100, 0⟩) rfl
                have q68 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q7 100) q67
                have q69 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (radius r)) q68 (@Cash.Proof.ajs ℝ _ _ _)
                have q70 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q69 (radius_big r)
                have q71 := Cash.Proof.mLeaf _ _ _ (⟨0, 100, 0⟩) (⟨2, 0, 0⟩) (⟨0, 200, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                have q72 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q51) rfl
                have q73 := Cash.Proof.mulL _ _ _ _ _ _ q71 q72 (@Cash.Proof.aj ℝ _ _ _)
                have q74 := Cash.Proof.hmul _ _ _ _ _ q70 (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) q73
                have q75 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q7) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                have q76 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (gap r)) q75 (@Cash.Proof.azr ℝ q7 q30)
                have q77 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q76 (gap_pos r)
                have q78 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q74 q77 (@Cash.Proof.left1 ℝ _ _ _ q30 _ _ (@Cash.Proof.aj ℝ _ _ q30) (@Cash.Proof.aj ℝ _ _ _))
                have q79 := @Cash.Proof.aLeaf ℝ q7 Cash.Proof.eps (⟨0, 4, 0⟩) (⟨0, 200, 0⟩) (⟨0, 204, 0⟩) rfl
                have q80 := @Cash.Proof.aLeaf ℝ q7 q51 (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                let q81 := Cash.Proof.leaf ⟨3, 0, 0⟩ q51
                let q82 := Cash.Proof.node q62 q30
                have q83 := Cash.Proof.both _ _ _ _ _ _ _ q80 (@Cash.Proof.aj ℝ q7 q62 q30) (@Cash.Proof.aj ℝ q7 q81 q82)
                have q84 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 204, 0⟩ Cash.Proof.eps) (Cash.Proof.node q81 q82)
                have q85 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q66 q78 (Cash.Proof.both _ _ _ _ _ _ _ q79 q83 q84)
                have q86 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨204, 0, 0⟩) (⟨0, 204, 0⟩) rfl
                let q87 := Cash.Proof.leaf ⟨1, 0, 0⟩ q41
                have q88 := Cash.Proof.left0 _ _ _ _ _ q86 (@Cash.Proof.azl ℝ q7 q87)
                have q89 := @Cash.Proof.cLeaf ℝ q7 q51 (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
                have q90 := @Cash.Proof.right1 ℝ _ q62 q30 q14 Cash.Proof.z q62 q26 (@Cash.Proof.azr ℝ q7 q62)
                have q91 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 3, 0⟩ q51) q14 q81 q82 Cash.Proof.z q62 q62 q89 q90 (@Cash.Proof.azl ℝ q7 q62)
                have q92 := Cash.Proof.both _ _ _ _ _ _ _ q88 q91 (@Cash.Proof.aj ℝ q7 q87 q62)
                have q97 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨203, 0, 0⟩) (⟨203, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                have q98 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q7 (⟨203, 0, 0⟩) rfl) q97
                have q99 := And.right (And.right (@Cash.Rules.abs_rule ℝ q7 q2))
                have q100 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q2) q25
                have q101 := @Cash.Proof.cLeaf ℝ q7 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q102 := @Cash.Proof.normSub ℝ _ q40 (-q2) q87 q13 (Cash.Proof.node q87 q13) (@Cash.Proof.normAtom ℝ q7 q40) (Cash.Proof.normNeg _ _ _ q100 q101) (@Cash.Proof.aj ℝ q7 q87 q13)
                have q103 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q102 (And.left q99)
                have q104 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q98 q103 (@Cash.Proof.right0 ℝ _ q87 q13 _ _ _ (@Cash.Proof.aj ℝ _ _ q87) (@Cash.Proof.aj ℝ _ _ q13))
                have q107 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q66 (@Cash.Proof.hadd ℝ _ _ _ _ _ _ q74 q45 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)))
                  (@Cash.Proof.both ℝ _ _ _ _ _ _ q81 _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q79 (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.both ℝ _ _ q62 _ _ q81 _ q81 q80 (@Cash.Proof.cLeaf ℝ _ q37 _ _ rfl) (@Cash.Proof.azr ℝ _ q81))
                  (@Cash.Proof.aj ℝ _ _ q81))
                have q108 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q30
                have q109 := @Cash.Proof.aLeaf ℝ q7 Cash.Proof.eps (⟨203, 0, 0⟩) (⟨0, 204, 0⟩) (⟨0, 1, 0⟩) rfl
                have q110 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                have q111 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 3, 0⟩ q51) q30 q81 Cash.Proof.z q30 q89 (@Cash.Proof.azl ℝ q7 q30)
                have q112 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q109 q42 q110) q111 q108
                have q114 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q115 := Cash.Proof.both _ _ _ _ _ _ _ q114 q26 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                have q116 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ q14 _ (@Cash.Proof.normOne ℝ _) q11 (@Cash.Proof.aj ℝ _ _ q14)) (gap_le r)
                have q120 := fun (q1 : ¬q4 ≤ 3 * radius r) => have q55 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q54 (Cash.Proof.negLE _ _ _ q1) :); have q95 := (fun (q36 : Cash.Proof.Holds Cash.Proof.Kind.eq
                  (Cash.Proof.node q20 q14)) => have q56 := (Cash.Proof.hadd _ _ _ _ _ q36 q55 (@Cash.Proof.both ℝ _ q20 q14 _ _ q13 _ _ (@Cash.Proof.left1 ℝ _ q13 q19 _ _ q13 (@Cash.Proof.cLeaf ℝ _ q16 _ _ rfl) (@Cash.Proof.azr ℝ _ q13))
                  (@Cash.Proof.ajs ℝ _ q14 _) (@Cash.Proof.aj ℝ _ q13 _)) :); have q57 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q50 q56 (@Cash.Proof.right0 ℝ _ q13 _ _ _ _ (@Cash.Proof.left1 ℝ _ _ q28 q13 _ _
                  (@Cash.Proof.cLeaf ℝ _ q12 _ _ rfl) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q93 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q57 q85 q92 :);
                  have q94 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q45 q93 (@Cash.Proof.both ℝ _ _ _ q87 q62 _ _ _ (@Cash.Proof.cLeaf ℝ _ q41 _ _ rfl) q60 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) :); (Cash.Proof.hfalse q94 :) :);
                  have q118 := (fun (q96 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q29 q30)) => have q105 := (Cash.Proof.hadd _ _ _ _ _ q96 q55 (@Cash.Proof.both ℝ _ q29 q30 _ _ q28 _ _ (@Cash.Proof.left1 ℝ _ q28 q19 _ _ q28
                  (@Cash.Proof.cLeaf ℝ _ q16 _ _ rfl) (@Cash.Proof.azr ℝ _ q28)) (@Cash.Proof.ajs ℝ _ q30 _) (@Cash.Proof.aj ℝ _ q28 _)) :); have q106 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q104 q105
                  (@Cash.Proof.right0 ℝ _ q28 _ _ _ _ (@Cash.Proof.left1 ℝ _ _ q13 q28 _ _ q25 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
                  have q113 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q106 q107 q112 :); have q117 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q116 q113 q115 :); (Cash.Proof.hfalse q117 :) :);
                  (Or.elim (Or.imp q23 q34 (And.right q35)) q95 q118 :)
                exact Classical.byContradiction q120))

lemma orient (a b : ℝ) (i j : r.coarse.I) :
    ∃ u, (a+b)*(-2*r.gap + r.gap) ≤ a*shelf u i + b*shelf u j := by
  by_cases h : 0 ≤ a*r.coarse.label i + b*r.coarse.label j
  · exact ⟨false, by simp only [shelf, Bool.false_eq_true, ↓reduceIte]; (set_option backward.isDefEq.respectTransparency false in
                                                                         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                         let q3 := gap r
                                                                         let q4 := Mesh.label (coarse r) i
                                                                         let q5 := Mesh.label (coarse r) j
                                                                         let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                         have q7 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre q4 1 Cash.Proof.eps)
                                                                         have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL a _ _ _ 1 q7) rfl
                                                                         have q9 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 a) (@Cash.Proof.normAtom ℝ q6 q4) q8
                                                                         have q10 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre q5 1 Cash.Proof.eps)
                                                                         have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL b _ _ _ 1 q10) rfl
                                                                         have q12 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 b) (@Cash.Proof.normAtom ℝ q6 q5) q11
                                                                         have q13 := Cash.Proof.normAdd _ _ _ _ _ q9 q12 (@Cash.Proof.ajs ℝ _ _ _)
                                                                         have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                                         have q15 := Cash.Proof.normSub _ _ _ _ _ q13 q14 (@Cash.Proof.azr ℝ _ _)
                                                                         have q16 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q15 h
                                                                         let q17 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                                                         have q18 := @Cash.Proof.aLeaf ℝ q6 q17 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                         have q19 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                         have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q6 2) q19
                                                                         have q21 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q6 q17) rfl
                                                                         have q22 := Cash.Proof.normMul _ _ _ _ _ q20 (@Cash.Proof.normAtom ℝ q6 q3) q21
                                                                         have q23 := Cash.Proof.normAdd _ _ _ _ _ q22 (@Cash.Proof.normAtom ℝ q6 q3) q18
                                                                         have q24 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q17)
                                                                         have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q24 rfl
                                                                         have q26 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre b 1 Cash.Proof.eps)
                                                                         have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR q3 _ _ _ 1 q26) rfl
                                                                         have q28 := Cash.Proof.mulL _ _ _ _ _ _ q25 q27 (@Cash.Proof.ajs ℝ _ _ _)
                                                                         have q29 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ a b _ _ _ (@Cash.Proof.normAtom ℝ q6 a) (@Cash.Proof.normAtom ℝ q6 b)
                                                                           (@Cash.Proof.aj ℝ _ _ _)) q23 q28
                                                                         have q30 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 a) (@Cash.Proof.normSub ℝ _ q4 q3 _ _ _ (@Cash.Proof.normAtom ℝ q6 q4)
                                                                           (@Cash.Proof.normNeg ℝ _ q3 _ _ (@Cash.Proof.normAtom ℝ q6 q3) (@Cash.Proof.cLeaf ℝ _ q17 _ _ rfl)) (@Cash.Proof.ajs ℝ _ _ _))
                                                                           (@Cash.Proof.mulR ℝ _ _ _ _ _ _ _ q25 q8 (@Cash.Proof.ajs ℝ _ _ _))
                                                                         have q31 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 b) (@Cash.Proof.normSub ℝ _ q5 q3 _ _ _ (@Cash.Proof.normAtom ℝ q6 q5)
                                                                           (@Cash.Proof.normNeg ℝ _ q3 _ _ (@Cash.Proof.normAtom ℝ q6 q3) (@Cash.Proof.cLeaf ℝ _ q17 _ _ rfl)) (@Cash.Proof.ajs ℝ _ _ _))
                                                                           (@Cash.Proof.mulR ℝ _ _ _ _ _ _ _ q27 q11 (@Cash.Proof.ajs ℝ _ _ _))
                                                                         have q32 := Cash.Proof.normAdd _ _ _ _ _ q30 q31 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                                           (@Cash.Proof.aj ℝ _ _ _))
                                                                         have q33 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre b 1 (Cash.Proof.pre q5 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                         have q34 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre a 1 (Cash.Proof.pre q4 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                         have q35 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre q3 1 (Cash.Proof.pre b 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                         have q36 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre a 1 q17) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                         have q37 := Cash.Proof.both _ _ _ _ _ _ _ q35 q36 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                                         have q38 := Cash.Proof.both _ _ _ _ _ _ _ q34 q37 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                                         have q39 := Cash.Proof.both _ _ _ _ _ _ _ q33 q38 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                                         have q40 := Cash.Proof.normSub _ _ _ _ _ q29 (Cash.Proof.normNeg _ _ _ q32 q39) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ q37
                                                                           (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                                         have q43 := fun (q1 : ¬(a + b) * (-2 * q3 + q3) ≤ a * (q4 - q3) + b * (q5 - q3)) => have q41 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q40
                                                                           (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q42 := (Cash.Proof.hadd _ _ _ _ _ q16 q41 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q33 q34
                                                                           (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q42 :)
                                                                         exact Classical.byContradiction q43)⟩
  exact ⟨true, by simp only [shelf, ↓reduceIte]; (set_option backward.isDefEq.respectTransparency false in
                                                  have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                  let q3 := gap r
                                                  let q4 := coarse r
                                                  let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                  let q6 := Cash.Proof.pre (Mesh.label q4 i) 1 Cash.Proof.eps
                                                  have q7 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q6)
                                                  have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q7 rfl
                                                  have q9 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 a) (@Cash.Proof.normAtom ℝ q5 (Mesh.label q4 i)) q8
                                                  let q10 := Cash.Proof.pre (Mesh.label q4 j) 1 Cash.Proof.eps
                                                  have q11 := Cash.Proof.preL b _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q10)
                                                  have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q11 rfl
                                                  have q13 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 b) (@Cash.Proof.normAtom ℝ q5 (Mesh.label q4 j)) q12
                                                  have q14 := Cash.Proof.normAdd _ _ _ _ _ q9 q13 (@Cash.Proof.ajs ℝ _ _ _)
                                                  let q15 := Cash.Proof.pre b 1 q10
                                                  have q16 := @Cash.Proof.cLeaf ℝ q5 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  let q17 := Cash.Proof.pre a 1 q6
                                                  have q18 := @Cash.Proof.cLeaf ℝ q5 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q19 := Cash.Proof.both _ _ _ _ _ _ _ q16 q18 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                  have q20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) (Cash.Proof.normNeg _ _ _ q14 q19) (@Cash.Proof.azl ℝ _ _)
                                                  have q21 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q20 (@Cash.Proof.negLE ℝ _ _ _ h)
                                                  let q22 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                                  have q23 := @Cash.Proof.aLeaf ℝ q5 q22 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q24 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                  have q25 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q5 2) q24
                                                  have q26 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q5 q22) rfl
                                                  have q27 := Cash.Proof.normMul _ _ _ _ _ q25 (@Cash.Proof.normAtom ℝ q5 q3) q26
                                                  have q28 := Cash.Proof.normAdd _ _ _ _ _ q27 (@Cash.Proof.normAtom ℝ q5 q3) q23
                                                  have q29 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q22)
                                                  have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q29 rfl
                                                  have q31 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre b 1 Cash.Proof.eps)
                                                  have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR q3 _ _ _ 1 q31) rfl
                                                  have q33 := Cash.Proof.mulL _ _ _ _ _ _ q30 q32 (@Cash.Proof.ajs ℝ _ _ _)
                                                  have q34 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ a b _ _ _ (@Cash.Proof.normAtom ℝ q5 a) (@Cash.Proof.normAtom ℝ q5 b) (@Cash.Proof.aj ℝ _ _ _)) q28 q33
                                                  have q35 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q36 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (Mesh.label q4 i)) q35
                                                  have q37 := @Cash.Proof.cLeaf ℝ q5 q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q38 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q37
                                                  have q39 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q6) (Cash.Proof.leaf ⟨0, 1, 0⟩ q22)
                                                  have q40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q7 rfl
                                                  have q41 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a 1 q22)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q17)
                                                  have q42 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 a) (Cash.Proof.normSub _ _ _ _ _ q36 q38 q39) (Cash.Proof.mulR _ _ _ _ _ _ q30 q40 q41)
                                                  have q43 := @Cash.Proof.cLeaf ℝ q5 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q44 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (Mesh.label q4 j)) q43
                                                  have q45 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q10) (Cash.Proof.leaf ⟨0, 1, 0⟩ q22)
                                                  have q46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q11 rfl
                                                  have q47 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q3 1 (Cash.Proof.pre b 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ q15)
                                                  have q48 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 b) (Cash.Proof.normSub _ _ _ _ _ q44 q38 q45) (Cash.Proof.mulR _ _ _ _ _ _ q32 q46 q47)
                                                  have q49 := Cash.Proof.normAdd _ _ _ _ _ q42 q48 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                    (@Cash.Proof.aj ℝ _ _ _))
                                                  have q50 := @Cash.Proof.cLeaf ℝ q5 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                  have q51 := @Cash.Proof.cLeaf ℝ q5 q17 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                  have q52 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre q3 1 (Cash.Proof.pre b 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                  have q53 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre a 1 q22) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                  have q54 := Cash.Proof.both _ _ _ _ _ _ _ q52 q53 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                  have q55 := Cash.Proof.both _ _ _ _ _ _ _ q51 q54 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                  have q56 := Cash.Proof.both _ _ _ _ _ _ _ q50 q55 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                  have q57 := Cash.Proof.normSub _ _ _ _ _ q34 (Cash.Proof.normNeg _ _ _ q49 q56) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ q54 (@Cash.Proof.azr ℝ _ _))
                                                    (@Cash.Proof.aj ℝ _ _ _))
                                                  have q60 := fun (q1 : ¬(a + b) * (-2 * q3 + q3) ≤ a * (-Mesh.label q4 i - q3) + b * (-Mesh.label q4 j - q3)) => have q58 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q57
                                                    (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q59 := (Cash.Proof.hadd _ _ _ _ _ q21 q58 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q50 q51 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :);
                                                    (Cash.Proof.hfalse q59 :)
                                                  exact Classical.byContradiction q60)⟩

lemma above_shelf {w : Watch K Ω} {x y : Ω → K} {l : Line} {i : r.coarse.I}
    (h : w.Box l (r.coarse.label i) (r.coarse.right i) x y) (u v : Bool) :
    w.Slope ((l.turn u).meet v) (shelf u i) y := by
  have near := r.coarse.near h
  cases u
  · exact near.lo.fork (l.fork_meet v)
  · exact near.flip.lo.fork ((-l).fork_meet v)

open Game

variable (G : Game K) [G.Live] {q : ℝ}

set_option maxHeartbeats 4000000 in
/-- Build coarse fences. The first two slots are binned on a fixed
line; orient jointly; the third splits along the two remaining rays. -/
lemma fence (r : Resolution) (hq : 10^10*r.p ≤ q)
    {X : Trio G.Signal} (hx : ∀ j, Integer q (X j)) (axis : Axis) (a b : ℝ) :
    G.Get (2*q) (fun U => ∃ c : r.FenceIndex → r.Row K G.Ω axis,
      Total X (fun i => (c i).x) ∧
      (∀ i, (c i).Spec a b (1000*q) 1) ∧
      ∀ w ∈ U, (∀ j, r.Prepared axis (w.e (X j))) →
        ∀ i, (c i).Fence w X) := by
  have hr := r.big
  have q4 : 1 ≤ 4*q := by (set_option backward.isDefEq.respectTransparency false in
                           have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                           let qq3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                           let qq4 := Cash.Proof.pre q 1 Cash.Proof.eps
                           have qq5 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 qq4) rfl
                           have qq6 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq3 4) (@Cash.Proof.normAtom ℝ qq3 q) qq5
                           have qq7 := @Cash.Proof.cLeaf ℝ qq3 qq4 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                           have qq8 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 4, 0⟩ qq4)
                           have qq9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ qq3) (Cash.Proof.normNeg _ _ _ qq6 qq7) qq8
                           have qq11 := @Cash.Proof.hpos ℝ qq3 (⟨1279999999999, 0, 0⟩) rfl
                           have qq12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1279999999999, 0, 0⟩) (⟨1279999999999, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                           have qq13 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ qq3 (⟨1, 0, 0⟩) rfl) qq11 qq12
                           have qq14 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                           have qq15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ qq3 32) qq14
                           let qq16 := Cash.Proof.pre r.p 1 Cash.Proof.eps
                           have qq17 := @Cash.Proof.ajs ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq16) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                           have qq18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 r.p) qq15 qq17
                           have qq19 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq18 hr
                           have qq20 := Cash.Proof.mLeaf _ _ _ (⟨0, 32, 0⟩) (⟨40000000000, 0, 0⟩) (⟨0, 1280000000000, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                           have qq21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨40000000000, 0, 0⟩) (⟨40000000000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq16) rfl
                           have qq22 := Cash.Proof.mulL _ _ _ _ _ _ qq20 qq21 (@Cash.Proof.aj ℝ _ _ _)
                           have qq23 := Cash.Proof.hmul _ _ _ _ _ qq19 (@Cash.Proof.hpos ℝ qq3 (⟨40000000000, 0, 0⟩) rfl) qq22
                           have qq24 := @Cash.Proof.aLeaf ℝ qq3 Cash.Proof.eps (⟨1279999999999, 0, 0⟩) (⟨0, 1280000000000, 0⟩) (⟨0, 1, 0⟩) rfl
                           have qq25 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨40000000000, 0, 0⟩ qq16)
                           have qq26 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq13 qq23 (Cash.Proof.right0 _ _ _ _ _ qq24 qq25)
                           have qq27 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ qq3 10)
                           have qq28 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                           have qq29 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                           have qq30 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq27 qq28) qq29
                           have qq31 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                           have qq32 := Cash.Proof.powSucc _ _ _ _ _ qq30 (@Cash.Proof.normNat ℝ qq3 10) qq31
                           have qq33 := Cash.Proof.mLeaf _ _ _ (⟨100000, 0, 0⟩) (⟨100000, 0, 0⟩) (⟨10000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                           have qq34 := Cash.Proof.mLeaf _ _ _ (⟨10000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 qq16) rfl
                           have qq35 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq32 qq33) (@Cash.Proof.normAtom ℝ qq3 r.p) qq34
                           have qq36 := @Cash.Proof.cLeaf ℝ qq3 qq16 (⟨10000000000, 0, 0⟩) (⟨0, 10000000000, 0⟩) rfl
                           have qq37 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 q) (Cash.Proof.normNeg _ _ _ qq35 qq36) (@Cash.Proof.ajs ℝ _ _ _)
                           have qq38 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq37 hq
                           have qq39 := Cash.Proof.mLeaf _ _ _ (⟨0, 10000000000, 0⟩) (⟨4, 0, 0⟩) (⟨0, 40000000000, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq16) rfl
                           have qq40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq4) rfl
                           have qq41 := Cash.Proof.mulL _ _ _ _ _ _ qq39 qq40 (@Cash.Proof.aj ℝ _ _ _)
                           have qq42 := Cash.Proof.hmul _ _ _ _ _ qq38 (@Cash.Proof.hpos ℝ qq3 (⟨4, 0, 0⟩) rfl) qq41
                           have qq43 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq26 qq42 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ qq16 _ _ rfl) (@Cash.Proof.azr ℝ _ _))
                             (@Cash.Proof.aj ℝ _ _ _))
                           have qq44 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have qq45 := @Cash.Proof.cLeaf ℝ qq3 qq4 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                           have qq46 := Cash.Proof.both _ _ _ _ _ _ _ qq44 qq45 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                           have qq48 := fun (qq1 : ¬1 ≤ 4 * q) => have qq10 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq9 (Cash.Proof.negLE _ _ _ qq1) :); have qq47 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq10 qq43 qq46 :);
                             (Cash.Proof.hfalse qq47 :)
                           exact Classical.byContradiction qq48)
  let l := Line.base axis
  have bin j := G.mesh r.coarse q4 (by (set_option backward.isDefEq.respectTransparency false in
                                        let qq2 : ℝ := Nat.cast (Fintype.card (Mesh.I (coarse r)))
                                        have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                        let qq4 := 4 * q
                                        let qq5 := rexp qq4
                                        let qq7 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                        let qq8 := Cash.Proof.pre qq2 1 Cash.Proof.eps
                                        let qq9 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq8
                                        let qq10 := Cash.Proof.pre (Cash.L.Lg qq9) 1 Cash.Proof.eps
                                        let qq11 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq10
                                        have qq12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 598)
                                        let qq13 := rexp (600 * r.p)
                                        let qq14 := Cash.Proof.pre (log qq13) 1 Cash.Proof.eps
                                        let qq15 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq14
                                        let qq16 := Cash.Proof.node qq11 qq15
                                        have qq18 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ qq5 _ _ _ _ (@Cash.Proof.normAtom ℝ _ qq5) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                          (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp qq4))
                                        let qq19 := Cash.Proof.pre qq5 1 Cash.Proof.eps
                                        have qq20 := @Cash.Proof.cLeaf ℝ qq7 qq19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq5) qq20
                                        have qq22 := @Cash.Proof.aj ℝ qq7 qq9 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq19)
                                        have qq23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq2) qq21 qq22
                                        have qq25 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq5) (@Cash.Proof.normAtom ℝ qq7 (log qq5))
                                        have qq26 := @Cash.Proof.cLeaf ℝ qq7 qq19 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have qq27 := Cash.Proof.left1 _ _ _ _ _ qq26 (@Cash.Proof.azr ℝ qq7 qq9)
                                        let qq28 := Cash.Proof.pre (log qq5) 1 Cash.Proof.eps
                                        have qq29 := @Cash.Proof.cLeaf ℝ qq7 qq28 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have qq30 := Cash.Proof.left0 _ _ _ _ _ qq29 (@Cash.Proof.azl ℝ qq7 qq11)
                                        have qq31 := @Cash.Proof.cLeaf ℝ qq7 qq28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq32 := @Cash.Proof.cLeaf ℝ qq7 qq10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        let qq33 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq28
                                        let qq34 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq10
                                        let qq35 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq28
                                        have qq36 := @Cash.Proof.both ℝ _ qq33 qq34 qq35 qq11 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq31 qq32 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                        let qq37 := Cash.Proof.node qq33 qq34
                                        have qq40 := @Cash.Proof.cLeaf ℝ qq7 qq8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        let qq41 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq8
                                        have qq42 := @Cash.Proof.normNeg ℝ _ qq2 qq9 qq41 (@Cash.Proof.normAtom ℝ qq7 qq2) qq40
                                        let qq43 := Cash.Proof.pre qq13 1 Cash.Proof.eps
                                        let qq44 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq43
                                        have qq45 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq13) qq42 (@Cash.Proof.aj ℝ qq7 qq44 qq41)
                                        have qq46 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq45 (coarse_size r)
                                        have qq47 := @Cash.Proof.cLeaf ℝ qq7 qq43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq48 := @Cash.Proof.cLeaf ℝ qq7 qq8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have qq49 := @Cash.Proof.both ℝ _ qq44 qq41 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq43) qq9 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq47 qq48 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                        have qq52 := @Cash.Proof.cLeaf ℝ qq7 qq10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq53 := @Cash.Proof.cLeaf ℝ qq7 qq14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have qq54 := Cash.Proof.both _ _ _ _ _ _ _ qq52 qq53 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                        let qq55 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq14
                                        have qq57 := @Cash.Proof.hpos ℝ qq7 (⟨100000000, 0, 69314718⟩) rfl
                                        have qq58 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                        have qq59 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have qq60 := @Cash.Proof.azr ℝ qq7 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                        have qq61 := Cash.L.log2Upper _ _ qq58 (Cash.Proof.left1 _ _ _ _ _ qq59 qq60)
                                        have qq62 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps) rfl
                                        have qq63 := @Cash.Proof.epsR ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                        have qq64 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) qq63 rfl
                                        have qq65 := Cash.Proof.mulL _ _ _ _ _ _ qq62 qq64 (@Cash.Proof.aj ℝ _ _ _)
                                        have qq66 := Cash.L.posScaleD _ _ _ 1 qq57 qq65 (Cash.L.packD _ _ qq61)
                                        have qq67 := @Cash.L.unpackD ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                          ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt qq66
                                        have qq68 := @Cash.Proof.hpos ℝ qq7 (⟨88722838989157395200, 0, 0⟩) rfl
                                        have qq69 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨88722838989157395200, 0, 0⟩) (⟨88722838989157395200, 0, 0⟩) (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps) rfl
                                        have qq70 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨88722838989157395200, 0, 0⟩) (⟨0, 127999998080000000000, 0⟩) qq63 rfl
                                        have qq71 := Cash.Proof.mulL _ _ _ _ _ _ qq69 qq70 (@Cash.Proof.aj ℝ _ _ _)
                                        let qq72 := Cash.Proof.pre q 1 Cash.Proof.eps
                                        have qq73 := @Cash.Proof.cLeaf ℝ qq7 qq72 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                        have qq74 := Cash.Proof.both _ _ _ _ _ _ _ qq29 qq73 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                        have qq75 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ qq7 qq72) rfl
                                        have qq76 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq7 4) (@Cash.Proof.normAtom ℝ qq7 q) qq75
                                        have qq77 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq7 (log qq5)) qq31
                                        let qq78 := Cash.Proof.leaf ⟨4, 0, 0⟩ qq72
                                        have qq79 := Cash.Proof.normSub _ _ _ _ _ qq76 qq77 (@Cash.Proof.ajs ℝ qq7 qq78 qq35)
                                        have qq80 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq79 (And.right (Cash.L.Rules.exp qq4))
                                        let qq81 := Cash.Proof.node qq33 (Cash.Proof.leaf ⟨0, 4, 0⟩ qq72)
                                        have qq82 := @Cash.L.negD ℝ _ (Cash.Proof.node qq35 qq78) qq81 4 qq74 (Cash.L.packD _ _ qq80)
                                        have qq83 := @Cash.L.unpackD ℝ qq7 qq81 Cash.Proof.Kind.eq qq82
                                        have qq84 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq67 qq68 qq71) qq83 (@Cash.Proof.both ℝ _ _ _ qq33 _ _ _ _ (@Cash.Proof.aj ℝ _ _ qq33) (@Cash.Proof.aj ℝ _ _ _)
                                          (@Cash.Proof.aj ℝ _ _ _))
                                        have qq89 := @Cash.Proof.hpos ℝ qq7 (⟨50000000, 0, 34657358⟩) rfl
                                        have qq90 := @Cash.Proof.cLeaf ℝ qq7 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                        have qq91 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        have qq92 := Cash.L.log2Lower _ _ qq58 (Cash.Proof.left0 _ _ _ _ _ qq90 qq91)
                                        have qq93 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq94 := Cash.Proof.both _ _ _ _ _ _ _ qq90 qq93 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                        have qq95 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps) rfl
                                        have qq96 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) qq63 rfl
                                        have qq97 := Cash.Proof.mulL _ _ _ _ _ _ qq95 qq96 (@Cash.Proof.aj ℝ _ _ _)
                                        have qq98 := Cash.L.posScaleD _ _ _ 2 qq89 qq97 (Cash.L.negD _ _ 1 qq94 (Cash.L.packD _ _ qq92))
                                        have qq99 := @Cash.Proof.cLeaf ℝ qq7 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq100 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                        have qq101 := Cash.Proof.both _ _ _ _ _ _ _ qq99 qq100 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                        have qq102 := @Cash.L.unpackD ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                          ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ qq101 qq98)
                                        have qq103 := @Cash.Proof.hpos ℝ qq7 (⟨88722837709157414400, 0, 0⟩) rfl
                                        have qq104 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨88722837709157414400, 0, 0⟩) (⟨0, 88722837709157414400, 0⟩) (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps) rfl
                                        have qq105 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨88722837709157414400, 0, 0⟩) (⟨127999998080000000000, 0, 0⟩) qq63 rfl
                                        have qq106 := Cash.Proof.mulL _ _ _ _ _ _ qq104 qq105 (@Cash.Proof.aj ℝ _ _ _)
                                        have qq108 := @Cash.Proof.cLeaf ℝ qq7 qq14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq109 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq7 (log qq13)) qq108
                                        let qq110 := Cash.Proof.pre r.p 1 Cash.Proof.eps
                                        have qq111 := Cash.Proof.mLeaf _ _ _ (⟨600, 0, 0⟩) (⟨1, 0, 0⟩) (⟨600, 0, 0⟩) (@Cash.Proof.epsL ℝ qq7 qq110) rfl
                                        have qq112 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq7 600) (@Cash.Proof.normAtom ℝ qq7 r.p) qq111
                                        have qq113 := @Cash.Proof.ajs ℝ qq7 (Cash.Proof.leaf ⟨600, 0, 0⟩ qq110) qq15
                                        have qq114 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq112 qq109 qq113) (And.right (Cash.L.Rules.exp (600 * r.p)))
                                        have qq115 := @Cash.Proof.cLeaf ℝ qq7 qq110 (⟨600, 0, 0⟩) (⟨0, 600, 0⟩) rfl
                                        have qq116 := Cash.Proof.both _ _ _ _ _ _ _ qq53 qq115 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                        let qq117 := Cash.Proof.leaf ⟨0, 600, 0⟩ qq110
                                        have qq118 := @Cash.L.unpackD ℝ qq7 (Cash.Proof.node qq55 qq117) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 qq116 (Cash.L.packD _ _ qq114))
                                        have qq119 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq14) rfl
                                        have qq120 := Cash.Proof.mLeaf _ _ _ (⟨0, 600, 0⟩) (⟨0, 1, 0⟩) (⟨600, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq110) rfl
                                        have qq121 := Cash.Proof.mulL _ _ _ _ _ _ qq119 qq120 (@Cash.Proof.aj ℝ _ qq15 _)
                                        have qq122 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ qq7 10)
                                        have qq123 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps) rfl
                                        have qq124 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps) rfl
                                        have qq125 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq122 qq123) qq124
                                        have qq126 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps) rfl
                                        have qq127 := Cash.Proof.powSucc _ _ _ _ _ qq125 (@Cash.Proof.normNat ℝ qq7 10) qq126
                                        have qq128 := Cash.Proof.mLeaf _ _ _ (⟨100000, 0, 0⟩) (⟨100000, 0, 0⟩) (⟨10000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps) rfl
                                        have qq129 := Cash.Proof.mLeaf _ _ _ (⟨10000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq7 qq110) rfl
                                        have qq130 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq127 qq128) (@Cash.Proof.normAtom ℝ qq7 r.p) qq129
                                        have qq131 := @Cash.Proof.cLeaf ℝ qq7 qq110 (⟨10000000000, 0, 0⟩) (⟨0, 10000000000, 0⟩) rfl
                                        have qq132 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 q) (Cash.Proof.normNeg _ _ _ qq130 qq131) (@Cash.Proof.aj ℝ _ _ _)
                                        have qq133 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq132 hq
                                        have qq134 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq72) rfl
                                        have qq135 := Cash.Proof.mLeaf _ _ _ (⟨0, 10000000000, 0⟩) (⟨4, 0, 0⟩) (⟨0, 40000000000, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq110) rfl
                                        have qq136 := Cash.Proof.mulL _ _ _ _ _ _ qq134 qq135 (@Cash.Proof.aj ℝ _ qq78 _)
                                        have qq137 := Cash.Proof.hmul _ _ _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq133)) (@Cash.Proof.hpos ℝ qq7 (⟨4, 0, 0⟩) rfl) qq136
                                        have qq138 := @Cash.Proof.cLeaf ℝ qq7 Cash.Proof.eps (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                        have qq139 := @Cash.Proof.cLeaf ℝ qq7 qq110 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq140 := Cash.Proof.both _ _ _ _ _ _ _ qq138 qq139 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                        have qq141 := @Cash.Proof.cLeaf ℝ qq7 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                        have qq142 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ qq7 32) qq141
                                        have qq143 := @Cash.Proof.ajs ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq110) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                        have qq144 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 r.p) qq142 qq143
                                        have qq145 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq144 hr
                                        have qq146 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps) rfl
                                        have qq147 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 31⟩) (⟨0, 1, 31⟩) (@Cash.Proof.epsR ℝ qq7 qq110) rfl
                                        have qq148 := Cash.Proof.mulL _ _ _ _ _ _ qq146 qq147 (@Cash.Proof.aj ℝ _ _ _)
                                        have qq149 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ qq7 (⟨1, 0, 31⟩) rfl) qq148 (Cash.L.negD _ _ 5 qq140 (Cash.L.packD _ _ qq145))
                                        have qq150 := @Cash.Proof.cLeaf ℝ qq7 qq110 (⟨0, 1, 31⟩) (⟨1, 0, 31⟩) rfl
                                        have qq151 := Cash.Proof.both _ _ _ _ _ _ _ qq99 qq150 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                        have qq152 := @Cash.L.unpackD ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 31⟩ qq110)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ qq151 qq149)
                                        have qq153 := @Cash.Proof.hpos ℝ qq7 (⟨1279999980800, 0, 0⟩) rfl
                                        have qq154 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1279999980800, 0, 0⟩) (⟨0, 1279999980800, 0⟩) (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps) rfl
                                        have qq155 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 31⟩) (⟨1279999980800, 0, 0⟩) (⟨39999999400, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq110) rfl
                                        have qq156 := Cash.Proof.mulL _ _ _ _ _ _ qq154 qq155 (@Cash.Proof.aj ℝ _ _ _)
                                        have qq157 := @Cash.Proof.aLeaf ℝ qq7 qq110 (⟨0, 40000000000, 0⟩) (⟨39999999400, 0, 0⟩) (⟨0, 600, 0⟩) rfl
                                        let qq158 := Cash.Proof.node qq78 qq117
                                        have qq159 := @Cash.Proof.left1 ℝ _ qq78 (Cash.Proof.leaf ⟨0, 40000000000, 0⟩ qq110) (Cash.Proof.leaf ⟨39999999400, 0, 0⟩ qq110) qq117 qq158 qq157 (@Cash.Proof.aj ℝ qq7 qq78 qq117)
                                        have qq160 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 1279999980800, 0⟩ Cash.Proof.eps) qq158
                                        have qq161 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ qq137 (Cash.Proof.hmul _ _ _ _ _ qq152 qq153 qq156) (Cash.Proof.right1 _ _ _ _ _ qq159 qq160)
                                        have qq162 := Cash.Proof.right1 _ _ _ _ _ qq115 (@Cash.Proof.azr ℝ qq7 qq78)
                                        have qq163 := Cash.Proof.left1 _ _ _ _ _ qq162 (@Cash.Proof.aj ℝ qq7 qq15 qq78)
                                        let qq164 := Cash.Proof.node qq15 qq78
                                        have qq165 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 1279999980800, 0⟩ Cash.Proof.eps) qq164
                                        have qq166 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.Proof.heqMul _ _ _ qq118 qq121) qq161 (Cash.Proof.right1 _ _ _ _ _ qq163 qq165)
                                        have qq167 := @Cash.Proof.aLeaf ℝ qq7 Cash.Proof.eps (⟨0, 88722837709157414400, 0⟩) (⟨0, 1279999980800, 0⟩) (⟨0, 88722838989157395200, 0⟩) rfl
                                        have qq168 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 88722838989157395200, 0⟩ Cash.Proof.eps) qq35
                                        let qq169 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 88722838989157395200, 0⟩ Cash.Proof.eps) qq35
                                        have qq170 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 88722837709157414400, 0⟩ Cash.Proof.eps) qq35 (Cash.Proof.leaf ⟨0, 1279999980800, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                          ⟨0, 88722838989157395200, 0⟩ Cash.Proof.eps) qq169 qq167 qq168
                                        let qq171 := Cash.Proof.node qq11 (Cash.Proof.leaf ⟨127999998080000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        have qq172 := @Cash.Proof.aj ℝ qq7 qq169 (Cash.Proof.node qq171 qq164)
                                        have qq173 := Cash.Proof.both _ _ _ _ _ _ _ qq170 (@Cash.Proof.aj ℝ qq7 qq171 qq164) qq172
                                        have qq175 := @Cash.Proof.cLeaf ℝ qq7 Cash.Proof.eps (⟨88722838989157395200, 0, 0⟩) (⟨0, 88722838989157395200, 0⟩) rfl
                                        have qq176 := Cash.Proof.both _ _ _ _ _ _ _ qq175 qq31 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                        have qq177 := @Cash.Proof.cLeaf ℝ qq7 qq72 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                        have qq178 := @Cash.Proof.right1 ℝ _ qq15 qq78 (Cash.Proof.leaf ⟨0, 4, 0⟩ qq72) Cash.Proof.z qq15 qq177 (@Cash.Proof.azr ℝ qq7 qq15)
                                        have qq179 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 127999998080000000000, 0⟩) (⟨127999998080000000000, 0, 0⟩) rfl
                                        have qq180 := Cash.Proof.right1 _ _ _ _ _ qq179 (@Cash.Proof.azr ℝ qq7 qq11)
                                        have qq181 := Cash.Proof.both _ _ _ _ _ _ _ qq180 qq178 (@Cash.Proof.aj ℝ qq7 qq11 qq15)
                                        have qq182 := Cash.Proof.both _ _ _ _ _ _ _ qq176 qq181 (@Cash.Proof.azl ℝ qq7 qq16)
                                        have qq184 := Cash.Proof.both _ _ _ _ _ _ _ qq32 qq108 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                        have qq186 := fun (qq1 : ¬qq2 ≤ qq5) => have qq24 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq23 (Cash.Proof.negLE _ _ _ qq1) :); have qq39 := (fun (qq17 : Cash.L.D qq9 6) =>
                                          Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq9) qq25 qq27 qq30 _ 1 1 7 qq17 (Cash.L.packD _ _ qq18) (Cash.L.packD _ _ qq24) (Cash.L.negD _ _ _ qq36
                                          (@Cash.L.topD ℝ qq7 qq37)) (@Eq.refl Bool true) :); have qq51 := (fun (qq6 : Cash.L.D qq16 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq9)
                                          (@Cash.L.linkGiven ℝ _ _ qq13 _ _ (@Cash.Proof.normAtom ℝ _ qq13) (@Cash.Proof.normAtom ℝ _ _)) (@Cash.Proof.left0 ℝ _ _ qq9 _ _ qq9 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ qq9))
                                          (@Cash.Proof.left1 ℝ _ qq11 qq15 _ _ qq11 (@Cash.Proof.cLeaf ℝ _ qq14 _ _ rfl) (@Cash.Proof.azr ℝ _ qq11)) _ _ 6 _ (Cash.L.refute _ _ qq39) (@Cash.L.topD ℝ _ _) (Cash.L.negD _ _ 5 qq49
                                          (Cash.L.packD _ _ qq46)) qq6 rfl :); have qq56 := (@Cash.L.unpackD ℝ qq7 (Cash.Proof.node qq34 qq55) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ qq54 (Cash.L.refute _ _ qq51)) :); have qq87 := (fun
                                          (qq85 : Cash.L.D qq37 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq9) qq25 qq27 qq30 _ 1 1 6 (@Cash.L.topD ℝ qq7 qq9) (Cash.L.packD _ _ qq18)
                                          (Cash.L.packD _ _ qq24) (@Cash.L.negD ℝ _ qq37 _ 5 qq36 qq85) rfl :); have qq88 := (@Cash.L.unpackD ℝ qq7 (Cash.Proof.node qq35 qq11) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ qq36
                                          (Cash.L.refute _ _ qq87)) :); have qq107 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq88 (Cash.Proof.hmul _ _ _ _ _ qq102 qq103 qq106) (@Cash.Proof.both ℝ _ qq35 qq11 _ _ _ _ _
                                          (@Cash.Proof.ajs ℝ _ qq35 _) (@Cash.Proof.aj ℝ _ qq11 _) (@Cash.Proof.aj ℝ _ _ _)) :); have qq174 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq107 qq166 qq173 :);
                                          have qq183 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq84 qq174 qq182 :); have qq185 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq56 qq183 qq184 :);
                                          (Cash.Proof.hfalse qq185 :)
                                        exact Classical.byContradiction qq186)) ((hx j).mono (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                  have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                                                                                  let qq3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                                                  let qq4 := Cash.Proof.pre q 1 Cash.Proof.eps
                                                                                                  have qq5 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 qq4) rfl
                                                                                                  have qq6 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq3 4) (@Cash.Proof.normAtom ℝ qq3 q) qq5
                                                                                                  have qq7 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                  have qq8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ qq3) qq7
                                                                                                  have qq9 := @Cash.Proof.ajs ℝ qq3 (Cash.Proof.leaf ⟨4, 0, 0⟩ qq4) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                                                  have qq10 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq6 qq8 qq9) q4
                                                                                                  have qq11 := @Cash.Proof.cLeaf ℝ qq3 qq4 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                                                                                  have qq12 := @Cash.Proof.aLeaf ℝ qq3 qq4 (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 3, 0⟩) rfl
                                                                                                  have qq13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 q) (Cash.Proof.normNeg _ _ _ qq6 qq11) qq12
                                                                                                  have qq15 := Cash.Proof.mLeaf _ _ _ (⟨0, 3, 0⟩) (⟨4, 0, 2⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq4) rfl
                                                                                                  have qq17 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 4, 0⟩ qq4)
                                                                                                  have qq19 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                  have qq20 := Cash.Proof.both _ _ _ _ _ _ _ qq19 qq11 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                                                                                  have qq22 := fun (qq1 : ¬q ≤ 4 * q) => have qq14 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq13 (Cash.Proof.negLE _ _ _ qq1) :);
                                                                                                    have qq16 := (Cash.Proof.hmul _ _ _ _ _ qq14 (@Cash.Proof.hpos ℝ qq3 (⟨4, 0, 2⟩) rfl) qq15 :);
                                                                                                    have qq18 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.hpos ℝ qq3 (⟨1, 0, 0⟩) rfl) qq16 qq17 :);
                                                                                                    have qq21 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq10 qq18 qq20 :); (Cash.Proof.hfalse qq21 :)
                                                                                                  exact Classical.byContradiction qq22))) l
  have bins := (bin 0).both (bin 1) (c := 3*q) (by (set_option backward.isDefEq.respectTransparency false in
                                                    have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                                                    have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                                    let qq4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                    have qq5 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ qq4 10)
                                                    have qq6 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps) rfl
                                                    have qq7 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps) rfl
                                                    have qq8 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq5 qq6) qq7
                                                    have qq9 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps) rfl
                                                    have qq10 := Cash.Proof.powSucc _ _ _ _ _ qq8 (@Cash.Proof.normNat ℝ qq4 10) qq9
                                                    have qq11 := Cash.Proof.mLeaf _ _ _ (⟨100000, 0, 0⟩) (⟨100000, 0, 0⟩) (⟨10000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps) rfl
                                                    let qq12 := Cash.Proof.pre r.p 1 Cash.Proof.eps
                                                    have qq13 := Cash.Proof.mLeaf _ _ _ (⟨10000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 qq12) rfl
                                                    have qq14 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq10 qq11) (@Cash.Proof.normAtom ℝ qq4 r.p) qq13
                                                    have qq15 := @Cash.Proof.cLeaf ℝ qq4 qq12 (⟨10000000000, 0, 0⟩) (⟨0, 10000000000, 0⟩) rfl
                                                    have qq16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 q) (Cash.Proof.normNeg _ _ _ qq14 qq15) (@Cash.Proof.ajs ℝ _ _ _)
                                                    have qq17 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq16 hq
                                                    let qq18 := Cash.Proof.pre q 1 Cash.Proof.eps
                                                    have qq19 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 qq18) rfl
                                                    have qq20 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq4 3) (@Cash.Proof.normAtom ℝ qq4 q) qq19
                                                    have qq21 := @Cash.Proof.ajs ℝ qq4 (Cash.Proof.leaf ⟨3, 0, 0⟩ qq18) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                    have qq22 := Cash.Proof.normAdd _ _ _ _ _ qq20 (@Cash.Proof.normOne ℝ qq4) qq21
                                                    have qq23 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 qq18) rfl
                                                    have qq24 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq4 4) (@Cash.Proof.normAtom ℝ qq4 q) qq23
                                                    have qq25 := @Cash.Proof.cLeaf ℝ qq4 qq18 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                                    have qq26 := @Cash.Proof.aLeaf ℝ qq4 qq18 (⟨3, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    let qq27 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq18
                                                    have qq28 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq27
                                                    have qq29 := Cash.Proof.normSub _ _ _ _ _ qq22 (Cash.Proof.normNeg _ _ _ qq24 qq25) (Cash.Proof.left1 _ _ _ _ _ qq26 qq28)
                                                    have qq31 := @Cash.Proof.hpos ℝ qq4 (⟨1279999999999, 0, 2⟩) rfl
                                                    have qq32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1279999999999, 0, 2⟩) (⟨1279999999999, 0, 2⟩) (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps) rfl
                                                    have qq33 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1279999999999, 0, 2⟩) (⟨0, 1279999999999, 2⟩) (@Cash.Proof.epsR ℝ qq4 qq18) rfl
                                                    let qq34 := Cash.Proof.leaf ⟨0, 1279999999999, 2⟩ qq18
                                                    have qq35 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨1279999999999, 0, 2⟩ Cash.Proof.eps) qq34
                                                    have qq37 := @Cash.Proof.cLeaf ℝ qq4 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                                    have qq38 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ qq4 32) qq37
                                                    have qq39 := @Cash.Proof.ajs ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq12) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                                    have qq40 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 r.p) qq38 qq39
                                                    have qq41 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq40 hr
                                                    have qq42 := Cash.Proof.mLeaf _ _ _ (⟨0, 32, 0⟩) (⟨10000000000, 0, 0⟩) (⟨0, 320000000000, 0⟩) (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps) rfl
                                                    have qq43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10000000000, 0, 0⟩) (⟨10000000000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq12) rfl
                                                    have qq44 := Cash.Proof.mulL _ _ _ _ _ _ qq42 qq43 (@Cash.Proof.aj ℝ _ _ _)
                                                    have qq45 := Cash.Proof.hmul _ _ _ _ _ qq41 (@Cash.Proof.hpos ℝ qq4 (⟨10000000000, 0, 0⟩) rfl) qq44
                                                    have qq46 := @Cash.Proof.aLeaf ℝ qq4 Cash.Proof.eps (⟨1279999999999, 0, 2⟩) (⟨0, 320000000000, 0⟩) (⟨319999999999, 0, 2⟩) rfl
                                                    let qq47 := Cash.Proof.leaf ⟨10000000000, 0, 0⟩ qq12
                                                    have qq48 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨319999999999, 0, 2⟩ Cash.Proof.eps) qq47
                                                    let qq49 := Cash.Proof.node (Cash.Proof.leaf ⟨319999999999, 0, 2⟩ Cash.Proof.eps) qq47
                                                    have qq50 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq46 qq48) (@Cash.Proof.aj ℝ qq4 qq49 qq34)
                                                    have qq52 := @Cash.Proof.cLeaf ℝ qq4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have qq53 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ qq4) qq52
                                                    have qq54 := @Cash.Proof.ajs ℝ qq4 (Cash.Proof.leaf ⟨4, 0, 0⟩ qq18) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                    have qq55 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq24 qq53 qq54) q4
                                                    have qq56 := @Cash.Proof.hpos ℝ qq4 (⟨319999999999, 0, 2⟩) rfl
                                                    have qq57 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨319999999999, 0, 2⟩) (⟨0, 319999999999, 2⟩) (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps) rfl
                                                    have qq58 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨319999999999, 0, 2⟩) (⟨1279999999996, 0, 2⟩) (@Cash.Proof.epsR ℝ qq4 qq18) rfl
                                                    have qq59 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨0, 319999999999, 2⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1279999999996, 0, 2⟩ qq18)
                                                    have qq60 := Cash.Proof.hmul _ _ _ _ _ qq55 qq56 (Cash.Proof.mulL _ _ _ _ _ _ qq57 qq58 qq59)
                                                    have qq61 := @Cash.Proof.cLeaf ℝ qq4 Cash.Proof.eps (⟨319999999999, 0, 2⟩) (⟨0, 319999999999, 2⟩) rfl
                                                    have qq62 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨319999999999, 0, 2⟩ Cash.Proof.eps) qq47 (Cash.Proof.leaf ⟨0, 319999999999, 2⟩ Cash.Proof.eps) Cash.Proof.z qq47 qq61
                                                      (@Cash.Proof.azl ℝ qq4 qq47)
                                                    have qq63 := @Cash.Proof.aLeaf ℝ qq4 qq18 (⟨0, 1279999999999, 2⟩) (⟨1279999999996, 0, 2⟩) (⟨0, 1, 0⟩) rfl
                                                    have qq64 := @Cash.Proof.both ℝ _ qq49 qq34 (Cash.Proof.leaf ⟨0, 319999999999, 2⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1279999999996, 0, 2⟩ qq18) qq47 qq27
                                                      (Cash.Proof.node qq47 qq27) qq62 qq63 (@Cash.Proof.aj ℝ qq4 qq47 qq27)
                                                    have qq67 := fun (qq1 : ¬3 * q + 1 ≤ 4 * q) => have qq30 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq29 (Cash.Proof.negLE _ _ _ qq1) :);
                                                      have qq36 := (Cash.Proof.hmul _ _ _ _ _ qq30 qq31 (Cash.Proof.mulL _ _ _ _ _ _ qq32 qq33 qq35) :);
                                                      have qq51 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq36 qq45 qq50 :); have qq65 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq51 qq60 qq64 :);
                                                      have qq66 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq17 qq65 (@Cash.Proof.both ℝ _ _ _ qq47 qq27 _ _ _ (@Cash.Proof.cLeaf ℝ _ qq12 _ _ rfl) (@Cash.Proof.cLeaf ℝ _ qq18 _ _ rfl)
                                                      (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse qq66 :)
                                                    exact Classical.byContradiction qq67)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                                                                                                have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                                                                                let qq4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                                                have qq5 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ qq4 10)
                                                                                                have qq6 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps) rfl
                                                                                                have qq7 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps) rfl
                                                                                                have qq8 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq5 qq6) qq7
                                                                                                have qq9 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps) rfl
                                                                                                have qq10 := Cash.Proof.powSucc _ _ _ _ _ qq8 (@Cash.Proof.normNat ℝ qq4 10) qq9
                                                                                                have qq11 := Cash.Proof.mLeaf _ _ _ (⟨100000, 0, 0⟩) (⟨100000, 0, 0⟩) (⟨10000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps) rfl
                                                                                                let qq12 := Cash.Proof.pre r.p 1 Cash.Proof.eps
                                                                                                have qq13 := Cash.Proof.mLeaf _ _ _ (⟨10000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 qq12) rfl
                                                                                                have qq14 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq10 qq11) (@Cash.Proof.normAtom ℝ qq4 r.p) qq13
                                                                                                have qq15 := @Cash.Proof.cLeaf ℝ qq4 qq12 (⟨10000000000, 0, 0⟩) (⟨0, 10000000000, 0⟩) rfl
                                                                                                have qq16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 q) (Cash.Proof.normNeg _ _ _ qq14 qq15) (@Cash.Proof.ajs ℝ _ _ _)
                                                                                                have qq17 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq16 hq
                                                                                                let qq18 := Cash.Proof.pre q 1 Cash.Proof.eps
                                                                                                have qq19 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 qq18) rfl
                                                                                                have qq20 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq4 3) (@Cash.Proof.normAtom ℝ qq4 q) qq19
                                                                                                have qq21 := @Cash.Proof.ajs ℝ qq4 (Cash.Proof.leaf ⟨3, 0, 0⟩ qq18) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                                                                have qq22 := Cash.Proof.normAdd _ _ _ _ _ qq20 (@Cash.Proof.normOne ℝ qq4) qq21
                                                                                                have qq23 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 qq18) rfl
                                                                                                have qq24 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq4 4) (@Cash.Proof.normAtom ℝ qq4 q) qq23
                                                                                                have qq25 := @Cash.Proof.cLeaf ℝ qq4 qq18 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                                                                                have qq26 := @Cash.Proof.aLeaf ℝ qq4 qq18 (⟨3, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                let qq27 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq18
                                                                                                have qq28 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq27
                                                                                                have qq29 := Cash.Proof.normSub _ _ _ _ _ qq22 (Cash.Proof.normNeg _ _ _ qq24 qq25) (Cash.Proof.left1 _ _ _ _ _ qq26 qq28)
                                                                                                have qq31 := @Cash.Proof.hpos ℝ qq4 (⟨1279999999999, 0, 2⟩) rfl
                                                                                                have qq32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1279999999999, 0, 2⟩) (⟨1279999999999, 0, 2⟩) (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps) rfl
                                                                                                have qq33 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1279999999999, 0, 2⟩) (⟨0, 1279999999999, 2⟩) (@Cash.Proof.epsR ℝ qq4 qq18) rfl
                                                                                                let qq34 := Cash.Proof.leaf ⟨0, 1279999999999, 2⟩ qq18
                                                                                                have qq35 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨1279999999999, 0, 2⟩ Cash.Proof.eps) qq34
                                                                                                have qq37 := @Cash.Proof.cLeaf ℝ qq4 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                                                                                have qq38 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ qq4 32) qq37
                                                                                                have qq39 := @Cash.Proof.ajs ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq12) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                                                                                have qq40 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 r.p) qq38 qq39
                                                                                                have qq41 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq40 hr
                                                                                                have qq42 := Cash.Proof.mLeaf _ _ _ (⟨0, 32, 0⟩) (⟨10000000000, 0, 0⟩) (⟨0, 320000000000, 0⟩) (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps) rfl
                                                                                                have qq43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10000000000, 0, 0⟩) (⟨10000000000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq12) rfl
                                                                                                have qq44 := Cash.Proof.mulL _ _ _ _ _ _ qq42 qq43 (@Cash.Proof.aj ℝ _ _ _)
                                                                                                have qq45 := Cash.Proof.hmul _ _ _ _ _ qq41 (@Cash.Proof.hpos ℝ qq4 (⟨10000000000, 0, 0⟩) rfl) qq44
                                                                                                have qq46 := @Cash.Proof.aLeaf ℝ qq4 Cash.Proof.eps (⟨1279999999999, 0, 2⟩) (⟨0, 320000000000, 0⟩) (⟨319999999999, 0, 2⟩) rfl
                                                                                                let qq47 := Cash.Proof.leaf ⟨10000000000, 0, 0⟩ qq12
                                                                                                have qq48 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨319999999999, 0, 2⟩ Cash.Proof.eps) qq47
                                                                                                let qq49 := Cash.Proof.node (Cash.Proof.leaf ⟨319999999999, 0, 2⟩ Cash.Proof.eps) qq47
                                                                                                have qq50 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq46 qq48) (@Cash.Proof.aj ℝ qq4 qq49 qq34)
                                                                                                have qq52 := @Cash.Proof.cLeaf ℝ qq4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                have qq53 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ qq4) qq52
                                                                                                have qq54 := @Cash.Proof.ajs ℝ qq4 (Cash.Proof.leaf ⟨4, 0, 0⟩ qq18) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                                                have qq55 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq24 qq53 qq54) q4
                                                                                                have qq56 := @Cash.Proof.hpos ℝ qq4 (⟨319999999999, 0, 2⟩) rfl
                                                                                                have qq57 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨319999999999, 0, 2⟩) (⟨0, 319999999999, 2⟩) (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps) rfl
                                                                                                have qq58 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨319999999999, 0, 2⟩) (⟨1279999999996, 0, 2⟩) (@Cash.Proof.epsR ℝ qq4 qq18) rfl
                                                                                                have qq59 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨0, 319999999999, 2⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1279999999996, 0, 2⟩ qq18)
                                                                                                have qq60 := Cash.Proof.hmul _ _ _ _ _ qq55 qq56 (Cash.Proof.mulL _ _ _ _ _ _ qq57 qq58 qq59)
                                                                                                have qq61 := @Cash.Proof.cLeaf ℝ qq4 Cash.Proof.eps (⟨319999999999, 0, 2⟩) (⟨0, 319999999999, 2⟩) rfl
                                                                                                have qq62 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨319999999999, 0, 2⟩ Cash.Proof.eps) qq47 (Cash.Proof.leaf
                                                                                                  ⟨0, 319999999999, 2⟩ Cash.Proof.eps) Cash.Proof.z qq47 qq61 (@Cash.Proof.azl ℝ qq4 qq47)
                                                                                                have qq63 := @Cash.Proof.aLeaf ℝ qq4 qq18 (⟨0, 1279999999999, 2⟩) (⟨1279999999996, 0, 2⟩) (⟨0, 1, 0⟩) rfl
                                                                                                have qq64 := @Cash.Proof.both ℝ _ qq49 qq34 (Cash.Proof.leaf ⟨0, 319999999999, 2⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                                                                                  ⟨1279999999996, 0, 2⟩ qq18) qq47 qq27 (Cash.Proof.node qq47 qq27) qq62 qq63 (@Cash.Proof.aj ℝ qq4 qq47 qq27)
                                                                                                have qq67 := fun (qq1 : ¬3 * q + 1 ≤ 4 * q) => have qq30 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq29 (Cash.Proof.negLE _ _ _ qq1) :);
                                                                                                  have qq36 := (Cash.Proof.hmul _ _ _ _ _ qq30 qq31 (Cash.Proof.mulL _ _ _ _ _ _ qq32 qq33 qq35) :);
                                                                                                  have qq51 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq36 qq45 qq50 :);
                                                                                                  have qq65 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq51 qq60 qq64 :);
                                                                                                  have qq66 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq17 qq65 (@Cash.Proof.both ℝ _ _ _ qq47 qq27 _ _ _
                                                                                                  (@Cash.Proof.cLeaf ℝ _ qq12 _ _ rfl) (@Cash.Proof.cLeaf ℝ _ qq18 _ _ rfl) (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse qq66 :)
                                                                                                exact Classical.byContradiction qq67))
  have sign := Get.pair (fun u => G.scatter q4 ((hx 2).mono (by (set_option backward.isDefEq.respectTransparency false in
                                                                 have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                                                 let qq3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                 let qq4 := Cash.Proof.pre q 1 Cash.Proof.eps
                                                                 have qq5 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 qq4) rfl
                                                                 have qq6 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq3 4) (@Cash.Proof.normAtom ℝ qq3 q) qq5
                                                                 have qq7 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                 have qq8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ qq3) qq7
                                                                 have qq9 := @Cash.Proof.ajs ℝ qq3 (Cash.Proof.leaf ⟨4, 0, 0⟩ qq4) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                 have qq10 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq6 qq8 qq9) q4
                                                                 have qq11 := @Cash.Proof.cLeaf ℝ qq3 qq4 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                                                 have qq12 := @Cash.Proof.aLeaf ℝ qq3 qq4 (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 3, 0⟩) rfl
                                                                 have qq13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 q) (Cash.Proof.normNeg _ _ _ qq6 qq11) qq12
                                                                 have qq15 := Cash.Proof.mLeaf _ _ _ (⟨0, 3, 0⟩) (⟨4, 0, 2⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq4) rfl
                                                                 have qq17 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 4, 0⟩ qq4)
                                                                 have qq19 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                 have qq20 := Cash.Proof.both _ _ _ _ _ _ _ qq19 qq11 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                                                 have qq22 := fun (qq1 : ¬q ≤ 4 * q) => have qq14 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq13 (Cash.Proof.negLE _ _ _ qq1) :);
                                                                   have qq16 := (Cash.Proof.hmul _ _ _ _ _ qq14 (@Cash.Proof.hpos ℝ qq3 (⟨4, 0, 2⟩) rfl) qq15 :); have qq18 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _
                                                                   (@Cash.Proof.hpos ℝ qq3 (⟨1, 0, 0⟩) rfl) qq16 qq17 :); have qq21 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq10 qq18 qq20 :); (Cash.Proof.hfalse qq21 :)
                                                                 exact Classical.byContradiction qq22))) (l.turn u).other)
  refine (bins.both sign (by (set_option backward.isDefEq.respectTransparency false in
                              have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                              have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                              let qq4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                              have qq5 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ qq4 10)
                              have qq6 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps) rfl
                              have qq7 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps) rfl
                              have qq8 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq5 qq6) qq7
                              have qq9 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps) rfl
                              have qq10 := Cash.Proof.powSucc _ _ _ _ _ qq8 (@Cash.Proof.normNat ℝ qq4 10) qq9
                              have qq11 := Cash.Proof.mLeaf _ _ _ (⟨100000, 0, 0⟩) (⟨100000, 0, 0⟩) (⟨10000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps) rfl
                              let qq12 := Cash.Proof.pre r.p 1 Cash.Proof.eps
                              have qq13 := Cash.Proof.mLeaf _ _ _ (⟨10000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 qq12) rfl
                              have qq14 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq10 qq11) (@Cash.Proof.normAtom ℝ qq4 r.p) qq13
                              have qq15 := @Cash.Proof.cLeaf ℝ qq4 qq12 (⟨10000000000, 0, 0⟩) (⟨0, 10000000000, 0⟩) rfl
                              have qq16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 q) (Cash.Proof.normNeg _ _ _ qq14 qq15) (@Cash.Proof.ajs ℝ _ _ _)
                              have qq17 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq16 hq
                              let qq18 := Cash.Proof.pre q 1 Cash.Proof.eps
                              have qq19 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 qq18) rfl
                              have qq20 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq4 2) (@Cash.Proof.normAtom ℝ qq4 q) qq19
                              have qq21 := @Cash.Proof.ajs ℝ qq4 (Cash.Proof.leaf ⟨2, 0, 0⟩ qq18) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                              have qq22 := Cash.Proof.normAdd _ _ _ _ _ qq20 (@Cash.Proof.normOne ℝ qq4) qq21
                              have qq23 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 qq18) rfl
                              have qq24 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq4 3) (@Cash.Proof.normAtom ℝ qq4 q) qq23
                              have qq25 := @Cash.Proof.cLeaf ℝ qq4 qq18 (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
                              have qq26 := @Cash.Proof.aLeaf ℝ qq4 qq18 (⟨2, 0, 0⟩) (⟨0, 3, 0⟩) (⟨0, 1, 0⟩) rfl
                              let qq27 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq18
                              have qq28 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq27
                              have qq29 := Cash.Proof.normSub _ _ _ _ _ qq22 (Cash.Proof.normNeg _ _ _ qq24 qq25) (Cash.Proof.left1 _ _ _ _ _ qq26 qq28)
                              have qq31 := @Cash.Proof.hpos ℝ qq4 (⟨1279999999999, 0, 2⟩) rfl
                              have qq32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1279999999999, 0, 2⟩) (⟨1279999999999, 0, 2⟩) (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps) rfl
                              have qq33 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1279999999999, 0, 2⟩) (⟨0, 1279999999999, 2⟩) (@Cash.Proof.epsR ℝ qq4 qq18) rfl
                              let qq34 := Cash.Proof.leaf ⟨0, 1279999999999, 2⟩ qq18
                              have qq35 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨1279999999999, 0, 2⟩ Cash.Proof.eps) qq34
                              have qq37 := @Cash.Proof.cLeaf ℝ qq4 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                              have qq38 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ qq4 32) qq37
                              have qq39 := @Cash.Proof.ajs ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq12) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                              have qq40 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 r.p) qq38 qq39
                              have qq41 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq40 hr
                              have qq42 := Cash.Proof.mLeaf _ _ _ (⟨0, 32, 0⟩) (⟨10000000000, 0, 0⟩) (⟨0, 320000000000, 0⟩) (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps) rfl
                              have qq43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10000000000, 0, 0⟩) (⟨10000000000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq12) rfl
                              have qq44 := Cash.Proof.mulL _ _ _ _ _ _ qq42 qq43 (@Cash.Proof.aj ℝ _ _ _)
                              have qq45 := Cash.Proof.hmul _ _ _ _ _ qq41 (@Cash.Proof.hpos ℝ qq4 (⟨10000000000, 0, 0⟩) rfl) qq44
                              have qq46 := @Cash.Proof.aLeaf ℝ qq4 Cash.Proof.eps (⟨1279999999999, 0, 2⟩) (⟨0, 320000000000, 0⟩) (⟨319999999999, 0, 2⟩) rfl
                              let qq47 := Cash.Proof.leaf ⟨10000000000, 0, 0⟩ qq12
                              have qq48 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨319999999999, 0, 2⟩ Cash.Proof.eps) qq47
                              let qq49 := Cash.Proof.node (Cash.Proof.leaf ⟨319999999999, 0, 2⟩ Cash.Proof.eps) qq47
                              have qq50 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq46 qq48) (@Cash.Proof.aj ℝ qq4 qq49 qq34)
                              have qq52 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 qq18) rfl
                              have qq53 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq4 4) (@Cash.Proof.normAtom ℝ qq4 q) qq52
                              have qq54 := @Cash.Proof.cLeaf ℝ qq4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have qq55 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ qq4) qq54
                              have qq56 := @Cash.Proof.ajs ℝ qq4 (Cash.Proof.leaf ⟨4, 0, 0⟩ qq18) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                              have qq57 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq53 qq55 qq56) q4
                              have qq58 := @Cash.Proof.hpos ℝ qq4 (⟨319999999999, 0, 2⟩) rfl
                              have qq59 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨319999999999, 0, 2⟩) (⟨0, 319999999999, 2⟩) (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps) rfl
                              have qq60 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨319999999999, 0, 2⟩) (⟨1279999999996, 0, 2⟩) (@Cash.Proof.epsR ℝ qq4 qq18) rfl
                              have qq61 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨0, 319999999999, 2⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1279999999996, 0, 2⟩ qq18)
                              have qq62 := Cash.Proof.hmul _ _ _ _ _ qq57 qq58 (Cash.Proof.mulL _ _ _ _ _ _ qq59 qq60 qq61)
                              have qq63 := @Cash.Proof.cLeaf ℝ qq4 Cash.Proof.eps (⟨319999999999, 0, 2⟩) (⟨0, 319999999999, 2⟩) rfl
                              have qq64 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨319999999999, 0, 2⟩ Cash.Proof.eps) qq47 (Cash.Proof.leaf ⟨0, 319999999999, 2⟩ Cash.Proof.eps) Cash.Proof.z qq47 qq63 (@Cash.Proof.azl ℝ qq4 qq47)
                              have qq65 := @Cash.Proof.aLeaf ℝ qq4 qq18 (⟨0, 1279999999999, 2⟩) (⟨1279999999996, 0, 2⟩) (⟨0, 1, 0⟩) rfl
                              have qq66 := @Cash.Proof.both ℝ _ qq49 qq34 (Cash.Proof.leaf ⟨0, 319999999999, 2⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1279999999996, 0, 2⟩ qq18) qq47 qq27 (Cash.Proof.node qq47 qq27) qq64 qq65
                                (@Cash.Proof.aj ℝ qq4 qq47 qq27)
                              have qq69 := fun (qq1 : ¬2 * q + 1 ≤ 3 * q) => have qq30 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq29 (Cash.Proof.negLE _ _ _ qq1) :); have qq36 := (Cash.Proof.hmul _ _ _ _ _ qq30 qq31
                                (Cash.Proof.mulL _ _ _ _ _ _ qq32 qq33 qq35) :); have qq51 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq36 qq45 qq50 :);
                                have qq67 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq51 qq62 qq66 :); have qq68 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq17 qq67 (@Cash.Proof.both ℝ _ _ _ qq47 qq27 _ _ _
                                (@Cash.Proof.cLeaf ℝ _ qq12 _ _ rfl) (@Cash.Proof.cLeaf ℝ _ qq18 _ _ rfl) (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse qq68 :)
                              exact Classical.byContradiction qq69)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                          have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                          have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                                                          let qq4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                          let qq5 := Cash.Proof.pre q 1 Cash.Proof.eps
                                                                          have qq6 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 qq5) rfl
                                                                          have qq7 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq4 2) (@Cash.Proof.normAtom ℝ qq4 q) qq6
                                                                          have qq8 := @Cash.Proof.ajs ℝ qq4 (Cash.Proof.leaf ⟨2, 0, 0⟩ qq5) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                                          have qq9 := Cash.Proof.normAdd _ _ _ _ _ qq7 (@Cash.Proof.normOne ℝ qq4) qq8
                                                                          have qq10 := @Cash.Proof.cLeaf ℝ qq4 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                          have qq11 := @Cash.Proof.cLeaf ℝ qq4 qq5 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                                                          have qq12 := Cash.Proof.both _ _ _ _ _ _ _ qq10 qq11 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
                                                                          have qq13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normMul ℝ _ _ q _ _ _ (@Cash.Proof.normNat ℝ _ 4) (@Cash.Proof.normAtom ℝ qq4 q)
                                                                            (@Cash.Proof.mLeaf ℝ _ _ qq5 qq5 _ _ _ (@Cash.Proof.epsL ℝ qq4 qq5) rfl)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ qq4)
                                                                            (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.ajs ℝ _ _ _)) qq12
                                                                          have qq14 := @Cash.Proof.aLeaf ℝ qq4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                          have qq15 := @Cash.Proof.aLeaf ℝ qq4 qq5 (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                          have qq16 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 2, 0⟩ qq5)
                                                                          have qq17 := Cash.Proof.normSub _ _ _ _ _ qq9 qq13 (Cash.Proof.both _ _ _ _ _ _ _ qq14 qq15 qq16)
                                                                          have qq19 := @Cash.Proof.hpos ℝ qq4 (⟨639999999998, 0, 0⟩) rfl
                                                                          have qq20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨639999999998, 0, 0⟩) (⟨639999999998, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps) rfl
                                                                          have qq21 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ qq4 (⟨1, 0, 0⟩) rfl) qq19 qq20
                                                                          have qq22 := @Cash.Proof.cLeaf ℝ qq4 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                                                          have qq23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ qq4 32) qq22
                                                                          let qq24 := Cash.Proof.pre r.p 1 Cash.Proof.eps
                                                                          have qq25 := @Cash.Proof.ajs ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq24) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                                                          have qq26 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 r.p) qq23 qq25
                                                                          have qq27 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq26 hr
                                                                          have qq28 := Cash.Proof.mLeaf _ _ _ (⟨0, 32, 0⟩) (⟨20000000000, 0, 0⟩) (⟨0, 640000000000, 0⟩) (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps) rfl
                                                                          have qq29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20000000000, 0, 0⟩) (⟨20000000000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq24) rfl
                                                                          have qq30 := Cash.Proof.mulL _ _ _ _ _ _ qq28 qq29 (@Cash.Proof.aj ℝ _ _ _)
                                                                          have qq31 := Cash.Proof.hmul _ _ _ _ _ qq27 (@Cash.Proof.hpos ℝ qq4 (⟨20000000000, 0, 0⟩) rfl) qq30
                                                                          have qq32 := @Cash.Proof.aLeaf ℝ qq4 Cash.Proof.eps (⟨639999999998, 0, 0⟩) (⟨0, 640000000000, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                          have qq33 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨20000000000, 0, 0⟩ qq24)
                                                                          have qq34 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq21 qq31 (Cash.Proof.right0 _ _ _ _ _ qq32 qq33)
                                                                          have qq35 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ qq4 10)
                                                                          have qq36 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps) rfl
                                                                          have qq37 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps) rfl
                                                                          have qq38 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq35 qq36) qq37
                                                                          have qq39 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps) rfl
                                                                          have qq40 := Cash.Proof.powSucc _ _ _ _ _ qq38 (@Cash.Proof.normNat ℝ qq4 10) qq39
                                                                          have qq41 := Cash.Proof.mLeaf _ _ _ (⟨100000, 0, 0⟩) (⟨100000, 0, 0⟩) (⟨10000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps) rfl
                                                                          have qq42 := Cash.Proof.mLeaf _ _ _ (⟨10000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 qq24) rfl
                                                                          have qq43 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq40 qq41) (@Cash.Proof.normAtom ℝ qq4 r.p) qq42
                                                                          have qq44 := @Cash.Proof.cLeaf ℝ qq4 qq24 (⟨10000000000, 0, 0⟩) (⟨0, 10000000000, 0⟩) rfl
                                                                          have qq45 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 q) (Cash.Proof.normNeg _ _ _ qq43 qq44) (@Cash.Proof.ajs ℝ _ _ _)
                                                                          have qq46 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq45 hq
                                                                          have qq47 := Cash.Proof.mLeaf _ _ _ (⟨0, 10000000000, 0⟩) (⟨2, 0, 0⟩) (⟨0, 20000000000, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq24) rfl
                                                                          have qq48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq5) rfl
                                                                          have qq49 := Cash.Proof.mulL _ _ _ _ _ _ qq47 qq48 (@Cash.Proof.aj ℝ _ _ _)
                                                                          have qq50 := Cash.Proof.hmul _ _ _ _ _ qq46 (@Cash.Proof.hpos ℝ qq4 (⟨2, 0, 0⟩) rfl) qq49
                                                                          have qq51 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq34 qq50 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _
                                                                            (@Cash.Proof.cLeaf ℝ _ qq24 _ _ rfl) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                                          have qq52 := @Cash.Proof.cLeaf ℝ qq4 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                          have qq53 := @Cash.Proof.cLeaf ℝ qq4 qq5 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                          have qq54 := Cash.Proof.both _ _ _ _ _ _ _ qq52 qq53 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
                                                                          have qq56 := fun (qq1 : ¬2 * q + 1 ≤ 4 * q - 1) => have qq18 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq17 (Cash.Proof.negLE _ _ _ qq1) :);
                                                                            have qq55 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq18 qq51 qq54 :); (Cash.Proof.hfalse qq55 :)
                                                                          exact Classical.byContradiction qq56))).map ?_
  rintro U ⟨⟨⟨x,ex,xs,xc⟩,⟨y,ey,ys,yc⟩⟩,h⟩
  choose z ez zs zc using h
  choose turn sep using orient (r := r) a b
  let cut i := Cuts.box l (r.coarse.label i) (r.coarse.right i)
  have ax u v : ((l.turn u).away v).axis = axis := by simp [l]
  let row i j v : r.Row K G.Ω axis :=
    let u := turn i j
    { l := (l.turn u).meet v
      axis_eq := by simp [l]
      s := tray (shelf u i) (shelf u j) (-2*r.gap)
      bound := three (shelf_bound u i) (shelf_bound u j)
        (by rw [tray2]; (set_option backward.isDefEq.respectTransparency false in
                         have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                         let qq3 := -2 * gap r
                         let qq4 := |qq3|
                         have qq5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                         let qq6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                         let qq7 := Cash.Proof.pre (gap r) 1 Cash.Proof.eps
                         have qq8 := @Cash.Proof.cLeaf ℝ qq6 qq7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have qq9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq6 (gap r)) qq8
                         have qq10 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq7)
                         have qq11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ qq6) qq9 qq10
                         have qq12 := @Cash.Proof.certify _ qq6 Cash.Proof.Kind.ge _ _ _ qq11 (gap_le r)
                         have qq13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨149, 0, 0⟩) (⟨149, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                         have qq14 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq6 (⟨149, 0, 0⟩) rfl) qq13
                         have qq16 := @Cash.Proof.cLeaf ℝ qq6 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                         have qq17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ qq6 2) qq16
                         have qq18 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ qq6 qq7) rfl
                         have qq19 := Cash.Proof.normMul _ _ _ _ _ qq17 (@Cash.Proof.normAtom ℝ qq6 (gap r)) qq18
                         let qq20 := Cash.Proof.pre qq4 1 Cash.Proof.eps
                         have qq21 := @Cash.Proof.cLeaf ℝ qq6 qq20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have qq22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq4) qq21
                         let qq23 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq20
                         have qq24 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq7) qq23
                         have qq26 := fun (qq15 : |qq3| = qq3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq19 qq22 qq24) qq15
                         have qq28 := @Cash.Proof.cLeaf ℝ qq6 qq7 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                         have qq29 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨2, 0, 0⟩ qq7) qq23
                         have qq30 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ qq19 qq28) qq22 qq29
                         have qq32 := fun (qq27 : |qq3| = -qq3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq30 qq27
                         have qq33 := And.right (And.right (@Cash.Rules.abs_rule ℝ qq6 qq3))
                         have qq35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨150, 0, 0⟩) (⟨150, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                         have qq36 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq6 (⟨150, 0, 0⟩) rfl) qq35
                         have qq37 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 (gap r)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
                           (@Cash.Proof.azr ℝ _ _)) (gap_pos r)
                         have qq38 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq36 qq37 (@Cash.Proof.aj ℝ _ _ _)
                         let qq39 := Cash.Proof.pre (radius r) 1 Cash.Proof.eps
                         have qq40 := @Cash.Proof.cLeaf ℝ qq6 qq39 (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
                         have qq41 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normNat ℝ _ 3) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.epsL ℝ _ _) rfl)) qq40
                         have qq42 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq4) qq41 (@Cash.Proof.aj ℝ _ _ _)
                         have qq44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ qq6 qq20) (@Eq.refl Bool true)
                         have qq45 := Cash.Proof.mLeaf _ _ _ (⟨0, 3, 0⟩) (⟨1, 0, 1⟩) (⟨0, 3, 1⟩) (@Cash.Proof.epsR ℝ qq6 qq39) rfl
                         let qq46 := Cash.Proof.leaf ⟨1, 0, 1⟩ qq20
                         have qq47 := @Cash.Proof.aj ℝ qq6 qq46 (Cash.Proof.leaf ⟨0, 3, 1⟩ qq39)
                         have qq50 := @Cash.Proof.cLeaf ℝ qq6 Cash.Proof.eps (⟨100, 0, 0⟩) (⟨0, 100, 0⟩) rfl
                         have qq51 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ qq6 100) qq50
                         have qq52 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 (radius r)) qq51 (@Cash.Proof.ajs ℝ _ _ _)
                         have qq53 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq52 (radius_big r)
                         have qq54 := Cash.Proof.mLeaf _ _ _ (⟨0, 100, 0⟩) (⟨3, 0, 1⟩) (⟨0, 150, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                         have qq55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 1⟩) (⟨3, 0, 1⟩) (@Cash.Proof.epsR ℝ qq6 qq39) rfl
                         have qq56 := Cash.Proof.mulL _ _ _ _ _ _ qq54 qq55 (@Cash.Proof.aj ℝ _ _ _)
                         have qq57 := Cash.Proof.hmul _ _ _ _ _ qq53 (@Cash.Proof.hpos ℝ qq6 (⟨3, 0, 1⟩) rfl) qq56
                         have qq58 := @Cash.Proof.cLeaf ℝ qq6 qq39 (⟨0, 3, 1⟩) (⟨3, 0, 1⟩) rfl
                         have qq59 := @Cash.Proof.cLeaf ℝ qq6 Cash.Proof.eps (⟨150, 0, 0⟩) (⟨0, 150, 0⟩) rfl
                         let qq60 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq7
                         have qq61 := Cash.Proof.left0 _ _ _ _ _ qq59 (@Cash.Proof.azl ℝ qq6 qq60)
                         have qq62 := Cash.Proof.left0 _ _ _ _ _ qq61 (@Cash.Proof.aj ℝ qq6 qq60 qq46)
                         have qq63 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.node qq60 qq46)
                         have qq65 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq7) rfl
                         have qq66 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq20) rfl
                         have qq67 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨2, 0, 0⟩ qq7) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq20)
                         have qq72 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq7) rfl
                         have qq73 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq6 qq20) rfl
                         have qq74 := @Cash.Proof.aj ℝ qq6 qq60 (Cash.Proof.leaf ⟨0, 1, 1⟩ qq20)
                         have qq78 := @Cash.Proof.aLeaf ℝ qq6 Cash.Proof.eps (⟨149, 0, 0⟩) (⟨0, 150, 0⟩) (⟨0, 1, 0⟩) rfl
                         have qq79 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq60
                         have qq80 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨149, 0, 0⟩ Cash.Proof.eps) qq60 (Cash.Proof.leaf ⟨0, 150, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf
                           ⟨0, 1, 0⟩ Cash.Proof.eps) qq60) qq78 qq79
                         have qq81 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq60)
                         have qq84 := fun (qq1 : ¬qq4 ≤ 3 * radius r) => have qq43 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq42 (Cash.Proof.negLE _ _ _ qq1) :); have qq48 := (Cash.Proof.hmul _ _ _ _ _ qq43 (@Cash.Proof.hpos ℝ qq6
                           (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq44 qq45 qq47) :); have qq49 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq38 qq48 (@Cash.Proof.right0 ℝ _ qq46 _ _ _ _
                           (@Cash.Proof.aj ℝ _ _ qq46) (@Cash.Proof.aj ℝ _ _ _)) :); have qq64 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq49 qq57 (Cash.Proof.both _ _ _ _ _ _ _ qq62 qq58 qq63) :);
                           have qq68 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ qq64 (@Cash.Proof.hpos ℝ qq6 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq65 qq66 qq67) :); have qq70 := (fun (qq34 : Cash.Proof.Holds Cash.Proof.Kind.eq
                           (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ qq7) qq23)) => have qq69 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq34 qq68 (@Cash.Proof.both ℝ _ _ qq23 _ _ _ _ _ qq28 (@Cash.Proof.cLeaf ℝ _ qq20 _ _
                           (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse qq69 :) :); have qq71 := (Or.resolve_left (Or.imp qq26 qq32 (And.right qq33)) qq70 :); have qq75 := (Cash.Proof.heqMul _ _ _ qq71
                           (Cash.Proof.mulL _ _ _ _ _ _ qq72 qq73 qq74) :); have qq76 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq14 qq75 (@Cash.Proof.right0 ℝ _ qq60 _ _ _ _ (@Cash.Proof.aj ℝ _ _ qq60) (@Cash.Proof.aj ℝ _ _ _)) :);
                           have qq77 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq76 qq48 (@Cash.Proof.right0 ℝ _ qq46 _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ qq46 _ _ (@Cash.Proof.cLeaf ℝ _ qq20 _ _ (@Eq.refl Bool true))
                           (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have qq82 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq77 qq57 (Cash.Proof.both _ _ _ _ _ _ _ qq80 qq58 qq81) :);
                           have qq83 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq12 qq82 (@Cash.Proof.both ℝ _ _ _ _ qq60 _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ qq7 _ _ (@Eq.refl Bool true))
                           (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse qq83 :)
                         exact Classical.byContradiction qq84))
      x := tray (x i) (y j) (z u v)
      cut := tray (cut i) (cut j) (.high ((l.turn u).away v) 0)
      over := three rfl rfl (ax u v) }
  refine ⟨fun t => row t.1 t.2.1 t.2.2, ?_, ?_, ?_⟩
  · exact fun w n p => w.tri_sum n p (X := X) (x := x) (y := y)
      (z := fun i j => z (turn i j)) ex ey (fun i j => ez (turn i j))
  · rintro ⟨i,j,v⟩
    exact ⟨sep i j, three ((xs i).mono (by (set_option backward.isDefEq.respectTransparency false in
                                            have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 63)
                                            have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                            have qq4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 998)
                                            let qq5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                            let qq6 := Cash.Proof.pre q 1 Cash.Proof.eps
                                            have qq7 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 qq6) rfl
                                            have qq8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq5 4) (@Cash.Proof.normAtom ℝ qq5 q) qq7
                                            have qq9 := @Cash.Proof.cLeaf ℝ qq5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have qq10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ qq5) qq9
                                            have qq11 := @Cash.Proof.ajs ℝ qq5 (Cash.Proof.leaf ⟨4, 0, 0⟩ qq6) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                            have qq12 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq8 qq10 qq11) q4
                                            have qq13 := Cash.Proof.mLeaf _ _ _ (⟨65, 0, 0⟩) (⟨4, 0, 0⟩) (⟨260, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 qq6) rfl
                                            have qq14 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq5 65) qq8 qq13
                                            have qq15 := Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 qq6) rfl
                                            have qq16 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq5 1000) (@Cash.Proof.normAtom ℝ qq5 q) qq15
                                            have qq17 := @Cash.Proof.cLeaf ℝ qq5 qq6 (⟨1000, 0, 0⟩) (⟨0, 1000, 0⟩) rfl
                                            have qq18 := @Cash.Proof.aLeaf ℝ qq5 qq6 (⟨260, 0, 0⟩) (⟨0, 1000, 0⟩) (⟨0, 740, 0⟩) rfl
                                            have qq19 := Cash.Proof.normSub _ _ _ _ _ qq14 (Cash.Proof.normNeg _ _ _ qq16 qq17) qq18
                                            have qq21 := Cash.Proof.mLeaf _ _ _ (⟨0, 740, 0⟩) (⟨1, 0, 184⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq6) rfl
                                            have qq23 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 4, 0⟩ qq6)
                                            have qq25 := @Cash.Proof.cLeaf ℝ qq5 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have qq26 := @Cash.Proof.cLeaf ℝ qq5 qq6 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                            have qq27 := Cash.Proof.both _ _ _ _ _ _ _ qq25 qq26 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                            have qq29 := fun (qq1 : ¬65 * (4 * q) ≤ 1000 * q) => have qq20 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq19 (Cash.Proof.negLE _ _ _ qq1) :); have qq22 := (Cash.Proof.hmul _ _ _ _ _ qq20
                                              (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 184⟩) rfl) qq21 :); have qq24 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 0⟩) rfl) qq22 qq23 :);
                                              have qq28 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq12 qq24 qq27 :); (Cash.Proof.hfalse qq28 :)
                                            exact Classical.byContradiction qq29))) ((ys j).mono (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                      have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 63)
                                                                                                      have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                                                                                      have qq4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 998)
                                                                                                      let qq5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                                                      let qq6 := Cash.Proof.pre q 1 Cash.Proof.eps
                                                                                                      have qq7 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 qq6) rfl
                                                                                                      have qq8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq5 4) (@Cash.Proof.normAtom ℝ qq5 q) qq7
                                                                                                      have qq9 := @Cash.Proof.cLeaf ℝ qq5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                      have qq10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ qq5) qq9
                                                                                                      have qq11 := @Cash.Proof.ajs ℝ qq5 (Cash.Proof.leaf ⟨4, 0, 0⟩ qq6) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                                                      have qq12 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq8 qq10 qq11) q4
                                                                                                      have qq13 := Cash.Proof.mLeaf _ _ _ (⟨65, 0, 0⟩) (⟨4, 0, 0⟩) (⟨260, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 qq6) rfl
                                                                                                      have qq14 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq5 65) qq8 qq13
                                                                                                      have qq15 := Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 qq6) rfl
                                                                                                      have qq16 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq5 1000) (@Cash.Proof.normAtom ℝ qq5 q) qq15
                                                                                                      have qq17 := @Cash.Proof.cLeaf ℝ qq5 qq6 (⟨1000, 0, 0⟩) (⟨0, 1000, 0⟩) rfl
                                                                                                      have qq18 := @Cash.Proof.aLeaf ℝ qq5 qq6 (⟨260, 0, 0⟩) (⟨0, 1000, 0⟩) (⟨0, 740, 0⟩) rfl
                                                                                                      have qq19 := Cash.Proof.normSub _ _ _ _ _ qq14 (Cash.Proof.normNeg _ _ _ qq16 qq17) qq18
                                                                                                      have qq21 := Cash.Proof.mLeaf _ _ _ (⟨0, 740, 0⟩) (⟨1, 0, 184⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq6) rfl
                                                                                                      have qq23 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 4, 0⟩ qq6)
                                                                                                      have qq25 := @Cash.Proof.cLeaf ℝ qq5 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                      have qq26 := @Cash.Proof.cLeaf ℝ qq5 qq6 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                                                                                      have qq27 := Cash.Proof.both _ _ _ _ _ _ _ qq25 qq26 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                                                      have qq29 := fun (qq1 : ¬65 * (4 * q) ≤ 1000 * q) => have qq20 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq19
                                                                                                        (Cash.Proof.negLE _ _ _ qq1) :); have qq22 := (Cash.Proof.hmul _ _ _ _ _ qq20 (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 184⟩) rfl) qq21 :);
                                                                                                        have qq24 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 0⟩) rfl) qq22 qq23 :);
                                                                                                        have qq28 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq12 qq24 qq27 :); (Cash.Proof.hfalse qq28 :)
                                                                                                      exact Classical.byContradiction qq29)))
      ((zs (turn i j) v).mono (by (set_option backward.isDefEq.respectTransparency false in
                                   have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 30)
                                   have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                   have qq4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 998)
                                   let qq5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                   let qq6 := Cash.Proof.pre q 1 Cash.Proof.eps
                                   have qq7 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 qq6) rfl
                                   have qq8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq5 4) (@Cash.Proof.normAtom ℝ qq5 q) qq7
                                   have qq9 := @Cash.Proof.cLeaf ℝ qq5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have qq10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ qq5) qq9
                                   have qq11 := @Cash.Proof.ajs ℝ qq5 (Cash.Proof.leaf ⟨4, 0, 0⟩ qq6) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                   have qq12 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq8 qq10 qq11) q4
                                   have qq13 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨4, 0, 0⟩) (⟨128, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 qq6) rfl
                                   have qq14 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq5 32) qq8 qq13
                                   have qq15 := Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 qq6) rfl
                                   have qq16 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq5 1000) (@Cash.Proof.normAtom ℝ qq5 q) qq15
                                   have qq17 := @Cash.Proof.cLeaf ℝ qq5 qq6 (⟨1000, 0, 0⟩) (⟨0, 1000, 0⟩) rfl
                                   have qq18 := @Cash.Proof.aLeaf ℝ qq5 qq6 (⟨128, 0, 0⟩) (⟨0, 1000, 0⟩) (⟨0, 872, 0⟩) rfl
                                   have qq19 := Cash.Proof.normSub _ _ _ _ _ qq14 (Cash.Proof.normNeg _ _ _ qq16 qq17) qq18
                                   have qq21 := Cash.Proof.mLeaf _ _ _ (⟨0, 872, 0⟩) (⟨1, 0, 217⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq6) rfl
                                   have qq23 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 4, 0⟩ qq6)
                                   have qq25 := @Cash.Proof.cLeaf ℝ qq5 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have qq26 := @Cash.Proof.cLeaf ℝ qq5 qq6 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                   have qq27 := Cash.Proof.both _ _ _ _ _ _ _ qq25 qq26 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                   have qq29 := fun (qq1 : ¬32 * (4 * q) ≤ 1000 * q) => have qq20 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq19 (Cash.Proof.negLE _ _ _ qq1) :); have qq22 := (Cash.Proof.hmul _ _ _ _ _ qq20
                                     (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 217⟩) rfl) qq21 :); have qq24 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 0⟩) rfl) qq22 qq23 :);
                                     have qq28 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq12 qq24 qq27 :); (Cash.Proof.hfalse qq28 :)
                                   exact Classical.byContradiction qq29))), three rfl rfl rfl⟩

  rintro w hw prep ⟨i,j,v⟩
  let u := turn i j
  have bx := xc w hw (prep 0).first i
  have by' := yc w hw (prep 1).first j
  have bz : w.Take ((l.turn u).away v) 0 (X 2) (z u v) := (zc u w hw v).1
  obtain ⟨gap,small⟩ := (prep 2).sign _ (ax u v)
  have hi := ((after_iff bz).mp gap).fork ((l.turn u).fork_away v)
  have e := (row i j v).axis_eq
  refine ⟨three bx by' bz, three (((prep 0).bin i).bound bx e)
    (((prep 1).bin j).bound by' e) (small.bound bz e),
    above_shelf bx u v, above_shelf by' u v, ?_⟩
  change w.Slope _ (-(-2*r.gap)) _
  rw [neg_mul,neg_neg]
  exact hi

/-! ## Fine binning -/

variable {a b : ℝ}

/-- Clip a label to a previously known bound (lower for the first
two slots, upper for the third slot). -/
def clip (j : Fin 3) (x y : ℝ) :=
  if j = 2 then min x y else max x y

lemma clip_bound (j) {x y B : ℝ} (hx : |x| ≤ B) (hy : |y| ≤ B) :
    |clip j x y| ≤ B := by
  unfold clip; split <;> (first
                          | (set_option backward.isDefEq.respectTransparency false in
                             let q2 := min x y
                             let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                             let q5 := Cash.Proof.pre |q2| 1 Cash.Proof.eps
                             have q6 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (|q2|)) q6
                             let q8 := Cash.Proof.pre q2 1 Cash.Proof.eps
                             let q9 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                             let q10 := Cash.Proof.leaf ⟨0, 1, 0⟩ q5
                             have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q7 (@Cash.Proof.ajs ℝ q4 q9 q10)
                             have q13 := fun (q3 : |q2| = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q11 q3
                             have q15 := @Cash.Proof.cLeaf ℝ q4 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q15
                             let q17 := Cash.Proof.leaf ⟨0, 1, 0⟩ q8
                             have q18 := Cash.Proof.normSub _ _ _ _ _ q16 q7 (@Cash.Proof.ajs ℝ q4 q17 q10)
                             have q20 := fun (q14 : |q2| = -q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q18 q14
                             have q21 := And.right (And.right (@Cash.Rules.abs_rule ℝ q4 q2))
                             have q23 := And.left (And.right (@Cash.Rules.abs_rule ℝ q4 x))
                             let q24 := Cash.Proof.pre x 1 Cash.Proof.eps
                             have q25 := @Cash.Proof.cLeaf ℝ q4 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q26 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 x) q25
                             have q27 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |x| 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q24)
                             have q28 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (|x|)) q26 q27
                             have q29 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q28 q23
                             have q30 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre |x| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q31 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (|x|)) q30
                             let q32 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre B 1 Cash.Proof.eps)
                             have q33 := @Cash.Proof.ajs ℝ q4 q32 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |x| 1 Cash.Proof.eps))
                             have q34 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 B) q31 q33
                             have q35 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q34 hx
                             have q36 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre B 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q37 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 B) q36
                             have q38 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (|q2|)) q37 (@Cash.Proof.aj ℝ _ _ _)
                             have q41 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ x q2 _ q17 _ (@Cash.Proof.normAtom ℝ q4 x) q16 (@Cash.Proof.aj ℝ _ _ q17)) (And.left (@Cash.Rules.min_rule ℝ q4 x y))
                             have q44 := @Cash.Proof.cLeaf ℝ q4 q24 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q45 := Cash.Proof.both _ _ _ _ _ _ _ q30 q44 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                             have q51 := fun (q49 : min x y = x) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ x q2 _ q17 _ (@Cash.Proof.normAtom ℝ q4 x) q16 (@Cash.Proof.aj ℝ _ _ q17)) q49
                             have q54 := fun (q52 : min x y = y) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ y q2 _ q17 _ (@Cash.Proof.normAtom ℝ _ y) q16 (@Cash.Proof.aj ℝ _ _ q17)) q52
                             have q55 := And.right (And.right (@Cash.Rules.min_rule ℝ q4 x y))
                             have q57 := And.right (And.right (@Cash.Rules.abs_rule ℝ q4 x))
                             have q58 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (|x|)) (@Cash.Proof.normNeg ℝ _ _ _ _ q26 q44) (@Cash.Proof.aj ℝ _ _ _)) (And.left q57)
                             have q59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q24) rfl
                             have q60 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q8) rfl
                             have q61 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q24) q9
                             have q65 := Cash.Proof.both _ _ _ _ _ _ _ q30 q25 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                             let q69 := Cash.Proof.pre y 1 Cash.Proof.eps
                             have q70 := @Cash.Proof.cLeaf ℝ q4 q69 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q71 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 y) q70
                             have q72 := @Cash.Proof.cLeaf ℝ q4 q69 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q73 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |y| 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q69)
                             have q74 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (|y|)) (Cash.Proof.normNeg _ _ _ q71 q72) q73
                             have q75 := And.right (And.right (@Cash.Rules.abs_rule ℝ q4 y))
                             have q76 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q74 (And.left q75)
                             have q77 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q69) rfl
                             let q78 := Cash.Proof.leaf ⟨0, 1, 0⟩ q69
                             have q79 := Cash.Proof.mulL _ _ _ _ _ _ q77 q60 (@Cash.Proof.aj ℝ q4 q78 q9)
                             have q80 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre |y| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q81 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (|y|)) q80
                             let q82 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |y| 1 Cash.Proof.eps)
                             have q83 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 B) q81 (@Cash.Proof.aj ℝ q4 q32 q82)
                             have q84 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q83 hy
                             let q86 := Cash.Proof.node q32 q82
                             have q87 := Cash.Proof.right0 _ _ _ _ _ q15 (@Cash.Proof.azl ℝ q4 q86)
                             have q88 := Cash.Proof.left1 _ _ _ _ _ q87 (@Cash.Proof.aj ℝ q4 q78 q86)
                             have q89 := @Cash.Proof.aj ℝ q4 q10 (Cash.Proof.node q78 q86)
                             have q91 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre B 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q92 := Cash.Proof.right0 _ _ _ _ _ q91 (@Cash.Proof.azl ℝ q4 q82)
                             have q93 := Cash.Proof.right1 _ _ _ _ _ q92 (@Cash.Proof.aj ℝ q4 q78 q82)
                             have q94 := Cash.Proof.both _ _ _ _ _ _ _ q6 q93 (@Cash.Proof.azl ℝ q4 (Cash.Proof.node q78 q82))
                             have q96 := Cash.Proof.both _ _ _ _ _ _ _ q70 q80 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                             have q100 := fun (q1 : ¬|q2| ≤ B) => have q39 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q38 (Cash.Proof.negLE _ _ _ q1) :); have q40 := (Cash.Proof.hadd _ _ _ _ _ q35 q39
                               (@Cash.Proof.both ℝ _ _ q32 _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) q36 (@Cash.Proof.azr ℝ _ _)) :); have q47 := (fun (q22 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q10 q9)) =>
                               have q42 := (Cash.Proof.hadd _ _ _ _ _ q41 q22 (@Cash.Proof.right1 ℝ _ q10 q9 _ _ _ (@Cash.Proof.left1 ℝ _ _ q17 q9 _ _ (@Cash.Proof.cLeaf ℝ _ q8 _ _ rfl) (@Cash.Proof.azr ℝ _ _))
                               (@Cash.Proof.aj ℝ _ q10 _)) :); have q43 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q40 q42 (@Cash.Proof.right0 ℝ _ q10 _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ q10 _ _ q6
                               (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q46 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q29 q43 q45 :); (Cash.Proof.hfalse q46 :) :); have q99 := (fun
                               (q48 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q10 q17)) => have q67 := (fun (q56 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q24) q17)) =>
                               have q62 := (Cash.Proof.heqMul _ _ _ q56 (Cash.Proof.mulL _ _ _ _ _ _ q59 q60 q61) :); have q63 := (Cash.Proof.hadd _ _ _ _ _ q62 q48 (@Cash.Proof.right1 ℝ _ q10 q17 _ _ _
                               (@Cash.Proof.left1 ℝ _ _ q9 q17 _ _ q15 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ q10 _)) :); have q64 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q40 q63
                               (@Cash.Proof.right0 ℝ _ q10 _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ q10 _ _ q6 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q66 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q58 q64 q65 :);
                               (Cash.Proof.hfalse q66 :) :); have q85 := (Cash.Proof.hadd _ _ _ _ _ q48 q84 (@Cash.Proof.left1 ℝ _ q10 q17 _ _ _ (@Cash.Proof.aj ℝ _ q17 _) (@Cash.Proof.aj ℝ _ q10 _)) :); have q98 := (fun
                               (q68 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q69) q17)) => have q90 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.Proof.heqMul _ _ _ q68 q79) q85
                               (Cash.Proof.right1 _ _ _ _ _ q88 q89) :); have q95 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q39 q90 q94 :); have q97 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q76 q95 q96 :);
                               (Cash.Proof.hfalse q97 :) :); (Or.elim (Or.imp q51 q54 q55) q67 q98 :) :); (Or.elim (Or.imp q13 q20 (And.right q21)) q47 q99 :)
                             exact Classical.byContradiction q100)
                          | (set_option backward.isDefEq.respectTransparency false in
                             let q2 := max x y
                             let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                             have q5 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre |q2| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (|q2|)) q5
                             let q7 := Cash.Proof.pre q2 1 Cash.Proof.eps
                             let q8 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |q2| 1 Cash.Proof.eps)
                             have q9 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q7) q8
                             have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q6 q9
                             have q12 := fun (q3 : |q2| = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q10 q3
                             have q14 := @Cash.Proof.cLeaf ℝ q4 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q14
                             let q16 := Cash.Proof.leaf ⟨0, 1, 0⟩ q7
                             have q17 := Cash.Proof.normSub _ _ _ _ _ q15 q6 (@Cash.Proof.ajs ℝ q4 q16 q8)
                             have q19 := fun (q13 : |q2| = -q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q17 q13
                             have q20 := And.right (And.right (@Cash.Rules.abs_rule ℝ q4 q2))
                             have q24 := fun (q22 : max x y = x) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ x q2 _ q16 _ (@Cash.Proof.normAtom ℝ _ x) q15 (@Cash.Proof.aj ℝ _ _ q16)) q22
                             have q27 := fun (q25 : max x y = y) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ y q2 _ q16 _ (@Cash.Proof.normAtom ℝ _ y) q15 (@Cash.Proof.aj ℝ _ _ q16)) q25
                             have q28 := And.right (And.right (@Cash.Rules.max_rule ℝ q4 x y))
                             let q30 := Cash.Proof.pre x 1 Cash.Proof.eps
                             let q31 := Cash.Proof.pre |x| 1 Cash.Proof.eps
                             have q32 := @Cash.Proof.cLeaf ℝ q4 q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q33 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (|x|)) q32
                             have q34 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre B 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q31)
                             have q35 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 B) q33 q34
                             have q36 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q35 hx
                             have q37 := And.left (And.right (@Cash.Rules.abs_rule ℝ q4 x))
                             have q38 := @Cash.Proof.cLeaf ℝ q4 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q39 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 x) q38
                             have q40 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q31) (Cash.Proof.leaf ⟨0, 1, 0⟩ q30)
                             have q41 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (|x|)) q39 q40
                             have q42 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q41 q37
                             have q43 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre B 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q44 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 B) q43
                             have q45 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (|q2|)) q44 (@Cash.Proof.aj ℝ _ _ _)
                             have q50 := @Cash.Proof.cLeaf ℝ q4 q31 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q51 := Cash.Proof.both _ _ _ _ _ _ _ q50 q43 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                             let q55 := Cash.Proof.pre |y| 1 Cash.Proof.eps
                             have q56 := @Cash.Proof.cLeaf ℝ q4 q55 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q57 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (|y|)) q56
                             have q58 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre B 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q55)
                             have q59 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 B) q57 q58
                             have q60 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q59 hy
                             have q61 := And.left (And.right (@Cash.Rules.abs_rule ℝ q4 y))
                             have q62 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre y 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q63 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 y) q62
                             let q64 := Cash.Proof.leaf ⟨1, 0, 0⟩ q55
                             have q65 := @Cash.Proof.ajs ℝ q4 q64 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre y 1 Cash.Proof.eps))
                             have q66 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (|y|)) q63 q65
                             have q67 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q66 q61
                             have q69 := @Cash.Proof.cLeaf ℝ q4 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q70 := Cash.Proof.right0 _ _ _ _ _ q69 (@Cash.Proof.azl ℝ q4 q64)
                             have q71 := Cash.Proof.both _ _ _ _ _ _ _ q62 q70 (@Cash.Proof.azl ℝ q4 q64)
                             have q72 := Cash.Proof.right1 _ _ _ _ _ q71 (@Cash.Proof.aj ℝ q4 q8 q64)
                             have q75 := @Cash.Proof.cLeaf ℝ q4 q55 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q76 := Cash.Proof.both _ _ _ _ _ _ _ q43 q75 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                             have q81 := And.right (And.right (@Cash.Rules.abs_rule ℝ q4 x))
                             have q82 := @Cash.Proof.cLeaf ℝ q4 q30 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q83 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q31) (Cash.Proof.leaf ⟨1, 0, 0⟩ q30)
                             have q84 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (|x|)) (Cash.Proof.normNeg _ _ _ q39 q82) q83
                             have q85 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q84 (And.left q81)
                             have q87 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q2 x _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q39 (@Cash.Proof.ajs ℝ _ _ _)) (And.left (@Cash.Rules.max_rule ℝ q4 x y))
                             have q92 := fun (q1 : ¬|q2| ≤ B) => have q46 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q45 (Cash.Proof.negLE _ _ _ q1) :); have q47 := (Cash.Proof.hadd _ _ _ _ _ q42 q46 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                               (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) :); have q79 := (fun (q21 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q7))) =>
                               have q53 := (fun (q29 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q30) q16)) => have q48 := (Cash.Proof.hadd _ _ _ _ _ q29 q21 (@Cash.Proof.right1 ℝ _ q8 _ _ _ _
                               (@Cash.Proof.left1 ℝ _ _ q16 _ _ _ (@Cash.Proof.cLeaf ℝ _ q7 _ _ rfl) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ q8 _)) :); have q49 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q47 q48
                               (@Cash.Proof.both ℝ _ _ _ q8 _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ q8 _ _ q5 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q30 _ _ rfl) (@Cash.Proof.azl ℝ _ _))
                               (@Cash.Proof.aj ℝ _ _ _)) :); have q52 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q36 q49 q51 :); (Cash.Proof.hfalse q52 :) :); have q68 := (Cash.Proof.hadd _ _ _ _ _ q21 q67
                               (@Cash.Proof.left1 ℝ _ q8 _ _ _ _ (@Cash.Proof.right1 ℝ _ _ q64 _ _ _ (@Cash.Proof.aj ℝ _ _ q64) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ q8 _)) :); have q78 := (fun
                               (q54 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre y 1 Cash.Proof.eps)) q16)) => have q73 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q54 q68 q72 :);
                               have q74 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q46 q73 (@Cash.Proof.both ℝ _ _ _ q8 q64 _ _ _ q5 (@Cash.Proof.aj ℝ _ _ q64) (@Cash.Proof.azl ℝ _ _)) :);
                               have q77 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q60 q74 q76 :); (Cash.Proof.hfalse q77 :) :); (Or.elim (Or.imp q24 q27 q28) q53 q78 :) :); have q86 := (Cash.Proof.hadd _ _ _ _ _ q85 q46
                               (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) :); have q91 := (fun (q80 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q8 q16)) =>
                               have q88 := (Cash.Proof.hadd _ _ _ _ _ q87 q80 (@Cash.Proof.right1 ℝ _ q8 q16 _ _ _ (@Cash.Proof.left1 ℝ _ _ _ q16 _ _ q14 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ q8 _)) :);
                               have q89 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q86 q88 (@Cash.Proof.both ℝ _ _ _ q8 _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ q8 _ _ q5 (@Cash.Proof.azr ℝ _ _))
                               (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q38 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q90 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q36 q89 q51 :); (Cash.Proof.hfalse q90 :) :);
                               (Or.elim (Or.imp q12 q19 (And.right q20)) q79 q91 :)
                             exact Classical.byContradiction q92))

lemma clip_third {R : Stage K} {l : Line} {ε} {x : R.A}
    (hx : R.Near l ε a x) (h : R.Slope (-l) (-b) x) (he : 0 ≤ ε) :
    R.Near l ε (clip 2 a b) x := by
  simpa [clip,show -max (-a) (-b) = min a b by (set_option backward.isDefEq.respectTransparency false in
                                                let q2 := max (-a) (-b)
                                                let q3 := -q2
                                                let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                let q6 := Cash.Proof.pre q2 1 Cash.Proof.eps
                                                have q7 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNeg ℝ _ q2 _ _ (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) q7
                                                let q9 := Cash.Proof.pre (min a b) 1 Cash.Proof.eps
                                                let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                                                let q11 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                                                have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (min a b)) q8 (@Cash.Proof.aj ℝ q5 q10 q11)
                                                have q13 := fun (q4 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 (min a b)) => Cash.Proof.certify _ _ _ _ q12 q4
                                                have q15 := @Cash.Proof.cLeaf ℝ q5 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (min a b)) q15
                                                have q17 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) q17
                                                let q19 := Cash.Proof.leaf ⟨0, 1, 0⟩ q6
                                                let q20 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
                                                have q21 := Cash.Proof.normSub _ _ _ _ _ q18 q16 (@Cash.Proof.ajs ℝ q5 q19 q20)
                                                have q22 := fun (q14 : Cash.Proof.cmp Cash.Proof.Kind.gt (min a b) q3) => Cash.Proof.certify _ _ _ _ q21 q14
                                                have q24 := And.left (And.right (@Cash.Rules.min_rule ℝ q5 a b))
                                                have q25 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ b _ _ q20 _ (@Cash.Proof.normAtom ℝ _ b) q16 (@Cash.Proof.ajs ℝ _ _ q20)) q24
                                                let q27 := Cash.Proof.pre a 1 Cash.Proof.eps
                                                have q28 := @Cash.Proof.cLeaf ℝ q5 q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q29 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 a) q28
                                                let q30 := Cash.Proof.leaf ⟨0, 1, 0⟩ q27
                                                have q31 := Cash.Proof.normSub _ _ _ _ _ q29 q18 (@Cash.Proof.ajs ℝ q5 q30 q19)
                                                have q33 := fun (q26 : max (-a) (-b) = -a) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q31 q26
                                                let q35 := Cash.Proof.pre b 1 Cash.Proof.eps
                                                have q36 := @Cash.Proof.cLeaf ℝ q5 q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q37 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 b) q36
                                                have q38 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q35) q19
                                                have q40 := fun (q34 : max (-a) (-b) = -b) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q37 q18 q38) q34
                                                have q41 := And.right (And.right (@Cash.Rules.max_rule ℝ q5 (-a) (-b)))
                                                have q43 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ a _ _ q20 _ (@Cash.Proof.normAtom ℝ q5 a) q16 (@Cash.Proof.ajs ℝ _ _ q20)) (And.left
                                                  (@Cash.Rules.min_rule ℝ q5 a b))
                                                have q45 := @Cash.Proof.cLeaf ℝ q5 q27 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q46 := Cash.Proof.both _ _ _ _ _ _ _ q7 q45 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                have q50 := @Cash.Proof.cLeaf ℝ q5 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q51 := Cash.Proof.both _ _ _ _ _ _ _ q50 q36 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                have q53 := fun (q23 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q10 q11)) => have q44 := (Cash.Proof.hadd _ _ _ _ _ q23 q43 (@Cash.Proof.both ℝ _ q10 q11 q20 _ _ _ _ q15
                                                  (@Cash.Proof.aj ℝ _ q11 _) (@Cash.Proof.azl ℝ _ _)) :); have q48 := (fun (q42 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q19 q30)) =>
                                                  have q47 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q42 q44 q46 :); (Cash.Proof.hfalse q47 :) :); have q49 := (Cash.Proof.hadd _ _ _ _ _ q23 (Or.resolve_left (Or.imp q33 q40 q41) q48)
                                                  (@Cash.Proof.left1 ℝ _ q10 q11 _ _ _ (@Cash.Proof.right0 ℝ _ q19 _ q11 _ _ q17 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ q10 _)) :);
                                                  have q52 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q25 q49 q51 :); (Cash.Proof.hfalse q52 :)
                                                have q57 := fun (q55 : min a b = a) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ a _ _ q20 _ (@Cash.Proof.normAtom ℝ q5 a) q16 (@Cash.Proof.ajs ℝ _ _ q20)) q55
                                                have q60 := fun (q58 : min a b = b) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ b _ _ q20 _ (@Cash.Proof.normAtom ℝ q5 b) q16 (@Cash.Proof.ajs ℝ _ _ q20)) q58
                                                have q61 := And.right (And.right (@Cash.Rules.min_rule ℝ q5 a b))
                                                have q63 := @Cash.Proof.aj ℝ q5 q11 (Cash.Proof.leaf ⟨1, 0, 0⟩ q27)
                                                have q64 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) (Cash.Proof.normNeg _ _ _ q29 q45) q63
                                                have q65 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q64 (And.left (@Cash.Rules.max_rule ℝ q5 (-a) (-b)))
                                                have q66 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q9) rfl
                                                have q67 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q27) rfl
                                                have q68 := Cash.Proof.mulL _ _ _ _ _ _ q66 q67 (@Cash.Proof.aj ℝ q5 q10 q30)
                                                have q70 := Cash.Proof.both _ _ _ _ _ _ _ q17 q28 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                have q74 := And.left (And.right (@Cash.Rules.max_rule ℝ q5 (-a) (-b)))
                                                have q75 := @Cash.Proof.cLeaf ℝ q5 q35 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q76 := @Cash.Proof.aj ℝ q5 q11 (Cash.Proof.leaf ⟨1, 0, 0⟩ q35)
                                                have q77 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) (Cash.Proof.normNeg _ _ _ q37 q75) q76
                                                have q78 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q77 q74
                                                have q79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q35) rfl
                                                have q80 := @Cash.Proof.aj ℝ q5 q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ q35)
                                                have q83 := Cash.Proof.both _ _ _ _ _ _ _ q17 q36 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                have q86 := fun (q54 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q20 q19)) => have q72 := (fun (q62 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q20 (Cash.Proof.leaf
                                                  ⟨1, 0, 0⟩ q27))) => have q69 := (Cash.Proof.hadd _ _ _ _ _ q54 (Cash.Proof.heqMul _ _ _ q62 q68) (@Cash.Proof.both ℝ _ q20 q19 q10 q30 _ _ _ q50 (@Cash.Proof.aj ℝ _ q19 q30)
                                                  (@Cash.Proof.azl ℝ _ _)) :); have q71 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q65 q69 q70 :); (Cash.Proof.hfalse q71 :) :); have q85 := (fun (q73 : Cash.Proof.Holds Cash.Proof.Kind.eq
                                                  (Cash.Proof.node q20 (Cash.Proof.leaf ⟨1, 0, 0⟩ q35))) => have q81 := (Cash.Proof.heqMul _ _ _ q73 (Cash.Proof.mulL _ _ _ _ _ _ q66 q79 q80) :);
                                                  have q82 := (Cash.Proof.hadd _ _ _ _ _ q54 q81 (@Cash.Proof.both ℝ _ q20 q19 q10 _ _ _ _ q50 (@Cash.Proof.aj ℝ _ q19 _) (@Cash.Proof.azl ℝ _ _)) :);
                                                  have q84 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q78 q82 q83 :); (Cash.Proof.hfalse q84 :) :); (Or.elim (Or.imp q57 q60 q61) q72 q85 :)
                                                have q88 := fun (q1 : ¬q3 = min a b) => Or.elim (Or.imp q13 q22 (Cash.Proof.neCases _ _ _ q1)) q53 q86
                                                exact Classical.byContradiction q88)] using (hx.flip.clip h he).flip

lemma clip_separated {s t : Trio ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : (a+b)*(s 2 + r.gap) ≤ a*s 0 + b*s 1) :
    (a+b)*(clip 2 (t 2) (s 2) + r.gap) ≤
      a*clip 0 (t 0) (s 0) + b*clip 1 (t 1) (s 1) := by
  simp [clip]; (set_option backward.isDefEq.respectTransparency false in
                have q2 := @Nat.instNeZeroSucc 2
                let q3 := @min Real instMin (t (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 2)))) (s
                  (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 2))))
                let q4 := @max Real instMax (t (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 0)))) (s
                  (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 0))))
                let q5 := @max Real instMax (t (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 1)))) (s
                  (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 1))))
                let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                have q8 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
                have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 a) q7 q8
                have q10 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q9 ha
                have q11 := @Cash.Rules.max_rule ℝ q6 (t (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 0))))
                  (s (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 0))))
                have q12 := @Cash.Proof.normAtom ℝ q6 (s (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 0))))
                let q13 := @Cash.Proof.pre Real q6 (s (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 0))))
                  (nat_lit 1) (@Cash.Proof.eps Real q6)
                have q14 := @Cash.Proof.cLeaf ℝ q6 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                let q15 := Cash.Proof.pre q4 (nat_lit 1) Cash.Proof.eps
                have q16 := @Cash.Proof.aj ℝ q6 (@Cash.Proof.leaf Real q6 { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q15) (@Cash.Proof.leaf Real q6 { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q13)
                have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) (Cash.Proof.normNeg _ _ _ q12 q14) q16
                have q18 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q17 (And.left (And.right q11))
                have q19 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q13)
                have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q19 rfl
                have q21 := @Cash.Proof.preL ℝ _ a Cash.Proof.eps q15 q15 1 (@Cash.Proof.epsL ℝ q6 q15)
                have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q21 (@Eq.refl Bool true)
                let q23 := Cash.Proof.pre a (nat_lit 1) q15
                let q24 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q23
                have q25 := @Cash.Proof.ajs ℝ q6 q24 (@Cash.Proof.leaf Real q6 { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } (@Cash.Proof.pre Real q6 a (nat_lit 1) q13))
                have q26 := Cash.Proof.hmul _ _ _ _ _ q10 q18 (Cash.Proof.mulR _ _ _ _ _ _ q22 q20 q25)
                have q27 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps))
                have q28 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 b) q7 q27
                have q29 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q28 hb
                have q30 := @Cash.Rules.max_rule ℝ q6 (t (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 1))))
                  (s (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 1))))
                have q31 := @Cash.Proof.normAtom ℝ q6 (s (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 1))))
                let q32 := @Cash.Proof.pre Real q6 (s (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 1))))
                  (nat_lit 1) (@Cash.Proof.eps Real q6)
                have q33 := @Cash.Proof.cLeaf ℝ q6 q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                let q34 := Cash.Proof.pre q5 (nat_lit 1) Cash.Proof.eps
                have q35 := @Cash.Proof.ajs ℝ q6 (@Cash.Proof.leaf Real q6 { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q34) (@Cash.Proof.leaf Real q6 { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q32)
                have q36 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q5) (Cash.Proof.normNeg _ _ _ q31 q33) q35
                have q37 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q36 (And.left (And.right q30))
                have q38 := Cash.Proof.preL b _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q32)
                have q39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q38 rfl
                have q40 := @Cash.Proof.preL ℝ _ b Cash.Proof.eps q34 q34 1 (@Cash.Proof.epsL ℝ q6 q34)
                have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q40 (@Eq.refl Bool true)
                let q42 := Cash.Proof.pre b (nat_lit 1) q32
                let q43 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q42
                let q44 := Cash.Proof.pre b (nat_lit 1) q34
                let q45 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q44
                have q46 := Cash.Proof.mulR _ _ _ _ _ _ q39 q41 (@Cash.Proof.aj ℝ q6 q43 q45)
                let q47 := Cash.Proof.pre (gap r) 1 Cash.Proof.eps
                have q48 := Cash.Proof.preL b _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q47)
                have q49 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q48 rfl
                let q50 := @Cash.Proof.pre Real q6 (s (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 2))))
                  (nat_lit 1) (@Cash.Proof.eps Real q6)
                have q51 := Cash.Proof.preL b _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q50)
                have q52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q51 rfl
                have q53 := Cash.Proof.mulR _ _ _ _ _ _ q49 q52 (@Cash.Proof.aj ℝ _ _ _)
                have q54 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q47)
                have q55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q54 rfl
                have q56 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q50)
                have q57 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q56 rfl
                have q58 := Cash.Proof.mulR _ _ _ _ _ _ q55 q57 (@Cash.Proof.ajs ℝ _ _ _)
                let q59 := Cash.Proof.pre b 1 q47
                let q60 := Cash.Proof.leaf ⟨1, 0, 0⟩ q59
                let q61 := Cash.Proof.pre a (nat_lit 1) q50
                let q62 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q61
                let q63 := Cash.Proof.pre b (nat_lit 1) q50
                let q64 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q63
                let q65 := Cash.Proof.pre a 1 q47
                let q66 := Cash.Proof.leaf ⟨1, 0, 0⟩ q65
                have q67 := @Cash.Proof.aj ℝ q6 (@Cash.Proof.node Real q6 q62 q60) (@Cash.Proof.node Real q6 q66 q64)
                have q68 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q60 q62) (@Cash.Proof.ajs ℝ q6 q64 q66) q67
                have q69 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ a b _ _ _ (@Cash.Proof.normAtom ℝ q6 a) (@Cash.Proof.normAtom ℝ q6 b) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normAdd ℝ _ _ _ _ _ _
                  (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.ajs ℝ _ _ _)) (Cash.Proof.mulL _ _ _ _ _ _ q53 q58 q68)
                have q70 := @Cash.Proof.cLeaf ℝ q6 q61 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q71 := @Cash.Proof.cLeaf ℝ q6 q59 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q72 := Cash.Proof.both _ _ _ _ _ _ _ q70 q71 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                have q73 := @Cash.Proof.cLeaf ℝ q6 q65 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q74 := @Cash.Proof.cLeaf ℝ q6 q63 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q75 := Cash.Proof.both _ _ _ _ _ _ _ q73 q74 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                have q76 := Cash.Proof.both _ _ _ _ _ _ _ q72 q75 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                have q77 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q19 rfl
                have q78 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 a) q12 q77
                have q79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q38 rfl
                have q80 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 b) q31 q79
                let q81 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } (Cash.Proof.pre a (nat_lit 1) q13)
                let q82 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q42
                have q83 := Cash.Proof.normAdd _ _ _ _ _ q78 q80 (@Cash.Proof.aj ℝ q6 q81 q82)
                let q84 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q61
                let q85 := Cash.Proof.leaf ⟨0, 1, 0⟩ q59
                let q86 := Cash.Proof.node q84 q85
                let q87 := Cash.Proof.leaf ⟨0, 1, 0⟩ q65
                let q88 := Cash.Proof.node q82 q87
                let q89 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q63
                have q90 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q82 q87) (@Cash.Proof.aj ℝ q6 q88 q89)
                have q91 := @Cash.Proof.aj ℝ q6 (@Cash.Proof.node Real q6 q81 q86) (@Cash.Proof.node Real q6 q88 q89)
                have q92 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q81 q86) q90 q91
                have q93 := Cash.Proof.normSub _ _ _ _ _ q83 (Cash.Proof.normNeg _ _ _ q69 q76) q92
                have q94 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q93 h
                let q95 := Cash.Proof.pre q3 (nat_lit 1) Cash.Proof.eps
                have q96 := Cash.Proof.preL b _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q95)
                have q97 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q96 (@Eq.refl Bool true)
                let q98 := Cash.Proof.pre b (nat_lit 1) q95
                let q99 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q98
                have q100 := Cash.Proof.mulR _ _ _ _ _ _ q49 q97 (@Cash.Proof.aj ℝ q6 q60 q99)
                have q101 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q95)
                have q102 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q101 rfl
                let q103 := Cash.Proof.pre a (nat_lit 1) q95
                let q104 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q103
                have q105 := Cash.Proof.mulR _ _ _ _ _ _ q55 q102 (@Cash.Proof.ajs ℝ q6 q66 q104)
                let q106 := Cash.Proof.node q60 q104
                have q107 := @Cash.Proof.aj ℝ q6 q106 (@Cash.Proof.node Real q6 q66 q99)
                have q108 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q60 q104) (@Cash.Proof.ajs ℝ q6 q99 q66) q107
                have q109 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ a b _ _ _ (@Cash.Proof.normAtom ℝ q6 a) (@Cash.Proof.normAtom ℝ q6 b) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normAdd ℝ _ q3 _ _ _ _
                  (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.ajs ℝ _ _ _)) (Cash.Proof.mulL _ _ _ _ _ _ q100 q105 q108)
                have q110 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normMul ℝ _ a q4 _ _ q24 (@Cash.Proof.normAtom ℝ q6 a) (@Cash.Proof.normAtom ℝ q6 q4) q22) (@Cash.Proof.normMul ℝ _ b q5 _ _ q45 (@Cash.Proof.normAtom ℝ q6 b)
                  (@Cash.Proof.normAtom ℝ q6 q5) q41) (@Cash.Proof.aj ℝ q6 q24 q45)
                have q111 := @Cash.Proof.cLeaf ℝ q6 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q112 := @Cash.Proof.cLeaf ℝ q6 q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                let q113 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q23
                let q114 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q44
                have q115 := @Cash.Proof.both ℝ _ q24 q45 q113 q114 Cash.Proof.z Cash.Proof.z Cash.Proof.z q111 q112 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                let q116 := Cash.Proof.node q66 q113
                let q117 := Cash.Proof.node q114 q99
                have q118 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q66 q113) (@Cash.Proof.ajs ℝ q6 q99 q114) (@Cash.Proof.aj ℝ q6 q116 q117)
                have q119 := @Cash.Proof.aj ℝ q6 q106 (@Cash.Proof.node Real q6 q116 q117)
                have q120 := Cash.Proof.normSub _ _ _ _ _ q109 (Cash.Proof.normNeg _ _ _ q110 q115) (Cash.Proof.left1 _ _ _ _ _ q118 q119)
                have q122 := @Cash.Proof.cLeaf ℝ q6 q59 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q123 := @Cash.Proof.right0 ℝ _ q60 q104 q85 Cash.Proof.z q104 q122 (@Cash.Proof.azl ℝ q6 q104)
                let q124 := Cash.Proof.node q84 q104
                have q125 := @Cash.Proof.left1 ℝ _ q84 q85 q106 q104 q124 q123 (@Cash.Proof.aj ℝ q6 q84 q104)
                have q126 := Cash.Proof.left1 _ _ _ _ _ q125 (@Cash.Proof.aj ℝ q6 q81 q124)
                have q127 := @Cash.Proof.cLeaf ℝ q6 q65 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q128 := @Cash.Proof.left1 ℝ _ q82 q87 q66 Cash.Proof.z q82 q127 (@Cash.Proof.azr ℝ q6 q82)
                let q129 := Cash.Proof.node q82 q113
                have q130 := @Cash.Proof.right0 ℝ _ q66 q113 q88 q82 q129 q128 (@Cash.Proof.aj ℝ q6 q82 q113)
                have q131 := @Cash.Proof.aj ℝ q6 q129 (@Cash.Proof.node Real q6 q117 q89)
                have q132 := Cash.Proof.both _ _ _ _ _ _ _ q130 (@Cash.Proof.ajs ℝ q6 q89 q117) q131
                have q133 := Cash.Proof.both _ _ _ _ _ _ _ q126 q132 (@Cash.Proof.aj ℝ _ _ _)
                have q134 := @Cash.Proof.cLeaf ℝ q6 q42 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q135 := @Cash.Proof.right0 ℝ _ q82 q113 q43 Cash.Proof.z q113 q134 (@Cash.Proof.azl ℝ q6 q113)
                have q136 := @Cash.Proof.right0 ℝ _ q114 q99 q45 Cash.Proof.z q99 q112 (@Cash.Proof.azl ℝ q6 q99)
                let q137 := Cash.Proof.node q99 q89
                have q138 := @Cash.Proof.right0 ℝ _ q117 q89 q45 q99 q137 q136 (@Cash.Proof.aj ℝ q6 q99 q89)
                have q139 := Cash.Proof.both _ _ _ _ _ _ _ q135 q138 (@Cash.Proof.aj ℝ q6 q113 q137)
                have q140 := @Cash.Proof.aj ℝ q6 (@Cash.Proof.node Real q6 q81 q124) (@Cash.Proof.node Real q6 q113 q137)
                have q142 := @Cash.Rules.min_rule ℝ q6 (t (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 2))))
                  (s (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 2))))
                have q143 := @Cash.Proof.normAtom ℝ q6 (s (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 2))))
                have q144 := @Cash.Proof.cLeaf ℝ q6 q95 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                let q145 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q95
                have q146 := @Cash.Proof.normNeg ℝ _ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q95) q145 (@Cash.Proof.normAtom ℝ q6 q3) q144
                have q147 := @Cash.Proof.aj ℝ q6 (@Cash.Proof.leaf Real q6 { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q50) q145
                have q148 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q143 q146 q147) (And.left (And.right q142))
                have q149 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
                have q150 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q96 rfl
                let q151 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q98
                have q152 := Cash.Proof.mulR _ _ _ _ _ _ q52 q150 (@Cash.Proof.ajs ℝ q6 q64 q151)
                have q153 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q101 rfl
                let q154 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q103
                have q155 := Cash.Proof.mulR _ _ _ _ _ _ q57 q153 (@Cash.Proof.aj ℝ q6 q62 q154)
                let q156 := Cash.Proof.node q151 q64
                let q157 := Cash.Proof.node q62 q154
                have q158 := Cash.Proof.mulL _ _ _ _ _ _ q152 q155 (@Cash.Proof.ajs ℝ q6 q156 q157)
                have q159 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hadd _ _ _ _ _ q29 q10 q149) q148 q158
                have q160 := @Cash.Proof.cLeaf ℝ q6 q61 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q161 := @Cash.Proof.cLeaf ℝ q6 q103 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q162 := @Cash.Proof.both ℝ _ q84 q104 q62 q154 Cash.Proof.z Cash.Proof.z Cash.Proof.z q160 q161 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                have q163 := @Cash.Proof.left1 ℝ _ q81 q124 q157 Cash.Proof.z q81 q162 (@Cash.Proof.azr ℝ q6 q81)
                have q164 := @Cash.Proof.cLeaf ℝ q6 q98 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q165 := @Cash.Proof.cLeaf ℝ q6 q63 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q166 := @Cash.Proof.both ℝ _ q99 q89 q151 q64 Cash.Proof.z Cash.Proof.z Cash.Proof.z q164 q165 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                have q167 := @Cash.Proof.left1 ℝ _ q113 q137 q156 Cash.Proof.z q113 q166 (@Cash.Proof.azr ℝ q6 q113)
                have q168 := @Cash.Proof.both ℝ _ (@Cash.Proof.node Real q6 q81 q124) (@Cash.Proof.node Real q6 q113 q137) q157 q156 q81 q113 (Cash.Proof.node q81 q113) q163 q167 (@Cash.Proof.aj ℝ q6 q81 q113)
                have q171 := fun (q1 : Not (@LE.le Real instLE (@HMul.hMul Real Real Real (@instHMul Real instMul) (@HAdd.hAdd Real Real Real (@instHAdd Real instAdd) a b) (@HAdd.hAdd Real Real Real (@instHAdd Real instAdd) q3 (gap r)))
                  (@HAdd.hAdd Real Real Real (@instHAdd Real instAdd) (@HMul.hMul Real Real Real (@instHMul Real instMul) a q4) (@HMul.hMul Real Real Real (@instHMul Real instMul) b q5)))) =>
                  have q121 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q120 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q141 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q29 q37 q46)
                  (Cash.Proof.hadd _ _ _ _ _ q94 q121 q133) (Cash.Proof.right1 _ _ _ _ _ q139 q140) :); have q169 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q141 q159 q168 :);
                  have q170 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q26 q169 (@Cash.Proof.both ℝ _ _ q24 q81 q113 _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) q111 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) :);
                  (Cash.Proof.hfalse q170 :)
                exact Classical.byContradiction q171)

lemma total_cube {I : Type} [Fintype I] {X : Trio (Ω → K)}
    {f : Trio (I → Ω → K)} (h : ∀ j, ∑ i, f j i = X j) :
    Total X (fun i : I × I × I => fun j => f j (tray i.1 i.2.1 i.2.2 j)) := by
  intro w n p
  have e := w.tri_sum n p (X := X) (x := f 0) (y := f 1) (z := fun _ _ => f 2)
    (h 0) (h 1) (fun _ _ => h 2)
  refine (Finset.sum_congr rfl fun i _ => ?_).trans e
  congr 1
  exact (tray_eta _).symm

set_option maxHeartbeats 4000000 in
/-- Refine one coarse row by fine binning; clip labels. -/
lemma refine_row (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 10^10*r.p ≤ q)
    {c : r.Row K G.Ω axis} (hc : c.Spec a b (1000*q) 1) :
    G.Get (3*q) (fun U => ∃ d : r.FineIndex → r.Row K G.Ω axis,
      Total c.x (fun i => (d i).x) ∧
      (∀ i, (d i).Spec a b (10^6*q) 2) ∧
      ∀ w ∈ U, ∀ X, c.Fence w X → ∀ i, (d i).Sound w X) := by
  have hr := r.big
  refine (Get.batch (fun j => G.mesh r.fine (by (set_option backward.isDefEq.respectTransparency false in
                                                 have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 998)
                                                 let qq3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                 let qq4 := Cash.Proof.pre q 1 Cash.Proof.eps
                                                 have qq5 := Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 qq4) rfl
                                                 have qq6 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq3 1000) (@Cash.Proof.normAtom ℝ qq3 q) qq5
                                                 have qq7 := @Cash.Proof.cLeaf ℝ qq3 qq4 (⟨1000, 0, 0⟩) (⟨0, 1000, 0⟩) rfl
                                                 have qq8 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1000, 0⟩ qq4)
                                                 have qq9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ qq3) (Cash.Proof.normNeg _ _ _ qq6 qq7) qq8
                                                 have qq11 := @Cash.Proof.hpos ℝ qq3 (⟨319999999999999, 0, 0⟩) rfl
                                                 have qq12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨319999999999999, 0, 0⟩) (⟨319999999999999, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                                 have qq13 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ qq3 (⟨1, 0, 0⟩) rfl) qq11 qq12
                                                 have qq14 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                                 have qq15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ qq3 32) qq14
                                                 let qq16 := Cash.Proof.pre r.p 1 Cash.Proof.eps
                                                 have qq17 := @Cash.Proof.ajs ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq16) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                                 have qq18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 r.p) qq15 qq17
                                                 have qq19 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq18 hr
                                                 have qq20 := @Cash.Proof.hpos ℝ qq3 (⟨10000000000000, 0, 0⟩) rfl
                                                 have qq21 := Cash.Proof.mLeaf _ _ _ (⟨0, 32, 0⟩) (⟨10000000000000, 0, 0⟩) (⟨0, 320000000000000, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                                 have qq22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10000000000000, 0, 0⟩) (⟨10000000000000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq16) rfl
                                                 have qq23 := Cash.Proof.mulL _ _ _ _ _ _ qq21 qq22 (@Cash.Proof.aj ℝ _ _ _)
                                                 have qq24 := @Cash.Proof.aLeaf ℝ qq3 Cash.Proof.eps (⟨319999999999999, 0, 0⟩) (⟨0, 320000000000000, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have qq25 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨10000000000000, 0, 0⟩ qq16)
                                                 have qq26 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq13 (Cash.Proof.hmul _ _ _ _ _ qq19 qq20 qq23) (Cash.Proof.right0 _ _ _ _ _ qq24 qq25)
                                                 have qq27 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ qq3 10)
                                                 have qq28 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                                 have qq29 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                                 have qq30 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq27 qq28) qq29
                                                 have qq31 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                                 have qq32 := Cash.Proof.powSucc _ _ _ _ _ qq30 (@Cash.Proof.normNat ℝ qq3 10) qq31
                                                 have qq33 := Cash.Proof.mLeaf _ _ _ (⟨100000, 0, 0⟩) (⟨100000, 0, 0⟩) (⟨10000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                                 have qq34 := Cash.Proof.mLeaf _ _ _ (⟨10000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 qq16) rfl
                                                 have qq35 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq32 qq33) (@Cash.Proof.normAtom ℝ qq3 r.p) qq34
                                                 have qq36 := @Cash.Proof.cLeaf ℝ qq3 qq16 (⟨10000000000, 0, 0⟩) (⟨0, 10000000000, 0⟩) rfl
                                                 have qq37 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 q) (Cash.Proof.normNeg _ _ _ qq35 qq36) (@Cash.Proof.ajs ℝ _ _ _)
                                                 have qq38 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq37 hq
                                                 have qq39 := Cash.Proof.mLeaf _ _ _ (⟨0, 10000000000, 0⟩) (⟨1000, 0, 0⟩) (⟨0, 10000000000000, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq16) rfl
                                                 have qq40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq4) rfl
                                                 have qq41 := Cash.Proof.mulL _ _ _ _ _ _ qq39 qq40 (@Cash.Proof.aj ℝ _ _ _)
                                                 have qq42 := Cash.Proof.hmul _ _ _ _ _ qq38 (@Cash.Proof.hpos ℝ qq3 (⟨1000, 0, 0⟩) rfl) qq41
                                                 have qq43 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq26 qq42 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ qq16 _ _ rfl)
                                                   (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                 have qq44 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have qq45 := @Cash.Proof.cLeaf ℝ qq3 qq4 (⟨0, 1000, 0⟩) (⟨1000, 0, 0⟩) rfl
                                                 have qq46 := Cash.Proof.both _ _ _ _ _ _ _ qq44 qq45 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                                 have qq48 := fun (qq1 : ¬1 ≤ 1000 * q) => have qq10 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq9 (Cash.Proof.negLE _ _ _ qq1) :);
                                                   have qq47 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq10 qq43 qq46 :); (Cash.Proof.hfalse qq47 :)
                                                 exact Classical.byContradiction qq48)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                             let qq2 : ℝ := Nat.cast (Fintype.card (Mesh.I (fine r)))
                                                                                             have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 998)
                                                                                             let qq4 := rexp (1000 * q)
                                                                                             let qq6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                                             let qq7 := Cash.Proof.pre qq2 1 Cash.Proof.eps
                                                                                             let qq8 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq7
                                                                                             let qq9 := Cash.Proof.pre (Cash.L.Lg qq8) 1 Cash.Proof.eps
                                                                                             let qq10 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq9
                                                                                             have qq11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                                                             let qq12 := rexp (10 ^ 10 * r.p)
                                                                                             let qq13 := Cash.Proof.pre (log qq12) 1 Cash.Proof.eps
                                                                                             let qq14 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq13
                                                                                             have qq16 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ qq4 _ _ _ _ (@Cash.Proof.normAtom ℝ _ qq4)
                                                                                               (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp
                                                                                               (1000 * q)))
                                                                                             let qq17 := Cash.Proof.pre qq4 1 Cash.Proof.eps
                                                                                             have qq18 := @Cash.Proof.cLeaf ℝ qq6 qq17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                             have qq19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq4) qq18
                                                                                             let qq20 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq17
                                                                                             have qq21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq2) qq19 (@Cash.Proof.aj ℝ qq6 qq8 qq20)
                                                                                             have qq23 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq4) (@Cash.Proof.normAtom ℝ qq6 (log qq4))
                                                                                             have qq24 := @Cash.Proof.cLeaf ℝ qq6 qq17 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                             have qq25 := @Cash.Proof.left1 ℝ _ qq8 qq20 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq17) Cash.Proof.z qq8 qq24 (@Cash.Proof.azr ℝ qq6 qq8)
                                                                                             let qq26 := Cash.Proof.pre (log qq4) 1 Cash.Proof.eps
                                                                                             have qq27 := @Cash.Proof.cLeaf ℝ qq6 qq26 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                             have qq28 := Cash.Proof.left1 _ _ _ _ _ qq27 (@Cash.Proof.azr ℝ qq6 qq10)
                                                                                             let qq29 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq26
                                                                                             let qq30 := Cash.Proof.node qq10 qq29
                                                                                             have qq33 := @Cash.Proof.cLeaf ℝ qq6 qq7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                             let qq34 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq7
                                                                                             have qq35 := @Cash.Proof.normNeg ℝ _ qq2 qq8 qq34 (@Cash.Proof.normAtom ℝ qq6 qq2) qq33
                                                                                             let qq36 := Cash.Proof.pre qq12 1 Cash.Proof.eps
                                                                                             let qq37 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq36
                                                                                             have qq38 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq12) qq35 (@Cash.Proof.aj ℝ qq6 qq37 qq34)
                                                                                             have qq39 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq38 (fine_size r)
                                                                                             have qq40 := @Cash.Proof.cLeaf ℝ qq6 qq36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                             have qq41 := @Cash.Proof.cLeaf ℝ qq6 qq7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                             have qq42 := @Cash.Proof.both ℝ _ qq37 qq34 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq36) qq8 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq40 qq41
                                                                                               (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                                             have qq45 := @Cash.Proof.cLeaf ℝ qq6 qq9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                             have qq46 := @Cash.Proof.cLeaf ℝ qq6 qq13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                             have qq47 := Cash.Proof.both _ _ _ _ _ _ _ qq45 qq46 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                                             let qq48 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq13
                                                                                             have qq50 := @Cash.Proof.hpos ℝ qq6 (⟨100000000, 0, 69314718⟩) rfl
                                                                                             have qq51 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                                                             have qq52 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩)
                                                                                               (⟨1, 0, 0⟩) rfl
                                                                                             have qq53 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                                                                             have qq54 := Cash.L.log2Upper _ _ qq51 (Cash.Proof.left1 _ _ _ _ _ qq52 qq53)
                                                                                             have qq55 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                                                                             have qq56 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                                                             have qq57 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) qq56 rfl
                                                                                             have qq58 := Cash.Proof.mulL _ _ _ _ _ _ qq55 qq57 (@Cash.Proof.aj ℝ _ _ _)
                                                                                             have qq59 := Cash.L.posScaleD _ _ _ 1 qq50 qq58 (Cash.L.packD _ _ qq54)
                                                                                             have qq60 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩
                                                                                               (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt qq59
                                                                                             have qq61 := @Cash.Proof.hpos ℝ qq6 (⟨22158529369920000000000, 0, 0⟩) rfl
                                                                                             have qq62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨22158529369920000000000, 0, 0⟩) (⟨22158529369920000000000, 0, 0⟩)
                                                                                               (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                                                                             have qq63 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨22158529369920000000000, 0, 0⟩) (⟨0, 31968000000000000000000, 0⟩) qq56 rfl
                                                                                             have qq64 := Cash.Proof.mulL _ _ _ _ _ _ qq62 qq63 (@Cash.Proof.aj ℝ _ _ _)
                                                                                             have qq65 := @Cash.Proof.hpos ℝ qq6 (⟨50000000, 0, 34657358⟩) rfl
                                                                                             have qq66 := @Cash.Proof.cLeaf ℝ qq6 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                                                                             have qq67 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                               ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                                             have qq68 := Cash.L.log2Lower _ _ qq51 (Cash.Proof.left0 _ _ _ _ _ qq66 qq67)
                                                                                             have qq69 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩)
                                                                                               (⟨0, 1, 0⟩) rfl
                                                                                             have qq70 := Cash.Proof.both _ _ _ _ _ _ _ qq66 qq69 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                                             have qq71 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                                                                             have qq72 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) qq56 rfl
                                                                                             have qq73 := Cash.Proof.mulL _ _ _ _ _ _ qq71 qq72 (@Cash.Proof.aj ℝ _ _ _)
                                                                                             have qq74 := Cash.L.posScaleD _ _ _ 2 qq65 qq73 (Cash.L.negD _ _ 1 qq70 (Cash.L.packD _ _ qq68))
                                                                                             have qq75 := @Cash.Proof.cLeaf ℝ qq6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                             have qq76 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                                                               (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                                                                             have qq77 := Cash.Proof.both _ _ _ _ _ _ _ qq75 qq76 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                                             have qq78 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩
                                                                                               (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ qq77 qq74)
                                                                                             have qq79 := @Cash.Proof.hpos ℝ qq6 (⟨22158529050240000000000, 0, 0⟩) rfl
                                                                                             have qq80 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨22158529050240000000000, 0, 0⟩) (⟨0, 22158529050240000000000, 0⟩)
                                                                                               (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                                                                             have qq81 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨22158529050240000000000, 0, 0⟩) (⟨31968000000000000000000, 0, 0⟩) qq56 rfl
                                                                                             have qq82 := Cash.Proof.mulL _ _ _ _ _ _ qq80 qq81 (@Cash.Proof.aj ℝ _ _ _)
                                                                                             have qq88 := @Cash.Proof.aLeaf ℝ qq6 Cash.Proof.eps (⟨22158529369920000000000, 0, 0⟩) (⟨0, 22158529050240000000000, 0⟩)
                                                                                               (⟨319680000000000, 0, 0⟩) rfl
                                                                                             have qq89 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨319680000000000, 0, 0⟩ Cash.Proof.eps) qq10
                                                                                             have qq90 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                                                               (⟨0, 31968000000000000000000, 0⟩) (⟨31968000000000000000000, 0, 0⟩) rfl
                                                                                             have qq91 := Cash.Proof.right0 _ _ _ _ _ qq90 (@Cash.Proof.azl ℝ qq6 qq10)
                                                                                             have qq92 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨319680000000000, 0, 0⟩ Cash.Proof.eps) qq10) qq29
                                                                                             have qq93 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ qq88 qq91 qq89) qq92
                                                                                             let qq95 := Cash.Proof.pre q 1 Cash.Proof.eps
                                                                                             have qq96 := Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 qq95) rfl
                                                                                             have qq97 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq6 1000) (@Cash.Proof.normAtom ℝ qq6 q) qq96
                                                                                             let qq98 := Cash.Proof.leaf ⟨1000, 0, 0⟩ qq95
                                                                                             have qq99 := @Cash.Proof.cLeaf ℝ qq6 qq26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                             have qq100 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq6 (log qq4)) qq99
                                                                                             have qq101 := Cash.Proof.normSub _ _ _ _ _ qq97 qq100 (@Cash.Proof.ajs ℝ qq6 qq98 qq29)
                                                                                             have qq102 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq101 (And.right (Cash.L.Rules.exp (1000 * q)))
                                                                                             have qq103 := @Cash.Proof.cLeaf ℝ qq6 qq95 (⟨1000, 0, 0⟩) (⟨0, 1000, 0⟩) rfl
                                                                                             have qq104 := Cash.Proof.both _ _ _ _ _ _ _ qq27 qq103 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                                             let qq105 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq26
                                                                                             have qq106 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node qq105 (Cash.Proof.leaf ⟨0, 1000, 0⟩ qq95)) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 qq104
                                                                                               (Cash.L.packD _ _ qq102))
                                                                                             have qq107 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ qq6 10)
                                                                                             have qq108 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                                                                             have qq109 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                                                                             have qq110 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq107 qq108) qq109
                                                                                             have qq111 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                                                                             have qq112 := Cash.Proof.powSucc _ _ _ _ _ qq110 (@Cash.Proof.normNat ℝ qq6 10) qq111
                                                                                             have qq113 := Cash.Proof.mLeaf _ _ _ (⟨100000, 0, 0⟩) (⟨100000, 0, 0⟩) (⟨10000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                                                                             let qq114 := Cash.Proof.pre r.p 1 Cash.Proof.eps
                                                                                             have qq115 := Cash.Proof.mLeaf _ _ _ (⟨10000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 qq114) rfl
                                                                                             have qq116 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq112 qq113) (@Cash.Proof.normAtom ℝ qq6 r.p) qq115
                                                                                             have qq117 := @Cash.Proof.cLeaf ℝ qq6 qq13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                             have qq118 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ _ _) qq117
                                                                                             have qq119 := @Cash.Proof.ajs ℝ qq6 (Cash.Proof.leaf ⟨10000000000, 0, 0⟩ qq114) qq14
                                                                                             have qq120 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq116 qq118 qq119) (And.right (Cash.L.Rules.exp
                                                                                               (10 ^ 10 * r.p)))
                                                                                             have qq121 := @Cash.Proof.cLeaf ℝ qq6 qq114 (⟨10000000000, 0, 0⟩) (⟨0, 10000000000, 0⟩) rfl
                                                                                             have qq122 := Cash.Proof.both _ _ _ _ _ _ _ qq46 qq121 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                                             let qq123 := Cash.Proof.leaf ⟨0, 10000000000, 0⟩ qq114
                                                                                             have qq124 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node qq48 qq123) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 qq122 (Cash.L.packD _ _ qq120))
                                                                                             have qq125 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq13) rfl
                                                                                             have qq126 := Cash.Proof.mLeaf _ _ _ (⟨0, 10000000000, 0⟩) (⟨0, 1, 0⟩) (⟨10000000000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq114) rfl
                                                                                             have qq127 := Cash.Proof.mulL _ _ _ _ _ _ qq125 qq126 (@Cash.Proof.aj ℝ _ qq14 _)
                                                                                             have qq128 := Cash.Proof.hadd _ _ _ _ _ qq106 (Cash.Proof.heqMul _ _ _ qq124 qq127) (@Cash.Proof.both ℝ _ qq105 _ qq14 _ _ _ _
                                                                                               (@Cash.Proof.aj ℝ _ qq105 qq14) (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                                                             have qq129 := @Cash.Proof.cLeaf ℝ qq6 Cash.Proof.eps (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                                                                             have qq130 := @Cash.Proof.cLeaf ℝ qq6 qq114 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                             have qq131 := Cash.Proof.both _ _ _ _ _ _ _ qq129 qq130 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                                             have qq132 := @Cash.Proof.cLeaf ℝ qq6 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                                                                             have qq133 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ qq6 32) qq132
                                                                                             have qq134 := @Cash.Proof.ajs ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq114) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                                                                             have qq135 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 r.p) qq133 qq134
                                                                                             have qq136 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq135 hr
                                                                                             have qq137 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                                                                             have qq138 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 31⟩) (⟨0, 1, 31⟩) (@Cash.Proof.epsR ℝ qq6 qq114) rfl
                                                                                             have qq139 := Cash.Proof.mulL _ _ _ _ _ _ qq137 qq138 (@Cash.Proof.aj ℝ _ _ _)
                                                                                             have qq140 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 31⟩) rfl) qq139 (Cash.L.negD _ _ 5 qq131 (Cash.L.packD _ _ qq136))
                                                                                             have qq141 := @Cash.Proof.cLeaf ℝ qq6 qq114 (⟨0, 1, 31⟩) (⟨1, 0, 31⟩) rfl
                                                                                             have qq142 := Cash.Proof.both _ _ _ _ _ _ _ qq75 qq141 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                                             have qq143 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                                                                               ⟨1, 0, 31⟩ qq114)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ qq142 qq140)
                                                                                             have qq144 := @Cash.Proof.hpos ℝ qq6 (⟨319680000000000, 0, 0⟩) rfl
                                                                                             have qq145 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨319680000000000, 0, 0⟩) (⟨0, 319680000000000, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                                                                             have qq146 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 31⟩) (⟨319680000000000, 0, 0⟩) (⟨9990000000000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq114) rfl
                                                                                             have qq147 := Cash.Proof.mulL _ _ _ _ _ _ qq145 qq146 (@Cash.Proof.aj ℝ _ _ _)
                                                                                             have qq148 := @Cash.Proof.cLeaf ℝ qq6 qq95 (⟨0, 1, 9999999999⟩) (⟨1, 0, 9999999999⟩) rfl
                                                                                             have qq149 := Cash.Proof.both _ _ _ _ _ _ _ qq130 qq148 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                                             have qq150 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q _ _ qq123 _ (@Cash.Proof.normAtom ℝ qq6 q)
                                                                                               (@Cash.Proof.normNeg ℝ _ _ _ qq123 qq116 qq121) (@Cash.Proof.ajs ℝ _ _ qq123)) hq
                                                                                             have qq151 := @Cash.Proof.cLeaf ℝ qq6 qq114 (⟨0, 10000000000, 0⟩) (⟨10000000000, 0, 0⟩) rfl
                                                                                             have qq152 := @Cash.Proof.cLeaf ℝ qq6 qq95 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                             have qq153 := Cash.Proof.both _ _ _ _ _ _ _ qq151 qq152 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                                             have qq154 := Cash.Proof.mLeaf _ _ _ (⟨10000000000, 0, 0⟩) (⟨1, 0, 9999999999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq114) rfl
                                                                                             have qq155 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 9999999999⟩) (⟨0, 1, 9999999999⟩) (@Cash.Proof.epsR ℝ qq6 qq95) rfl
                                                                                             have qq156 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq114) (Cash.Proof.leaf ⟨0, 1, 9999999999⟩ qq95)
                                                                                             have qq157 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 9999999999⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq154 qq155 qq156)
                                                                                               (Cash.L.negD _ _ 5 qq153 (Cash.L.packD _ _ qq150))
                                                                                             have qq158 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq114) (Cash.Proof.leaf
                                                                                               ⟨1, 0, 9999999999⟩ qq95)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ qq149 qq157)
                                                                                             have qq159 := @Cash.Proof.hpos ℝ qq6 (⟨10000000000000, 0, 0⟩) rfl
                                                                                             have qq160 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10000000000000, 0, 0⟩) (⟨0, 10000000000000, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq114) rfl
                                                                                             have qq161 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9999999999⟩) (⟨10000000000000, 0, 0⟩) (⟨1000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq95) rfl
                                                                                             have qq162 := Cash.Proof.mulL _ _ _ _ _ _ qq160 qq161 (@Cash.Proof.aj ℝ _ _ qq98)
                                                                                             have qq163 := @Cash.Proof.aLeaf ℝ qq6 qq114 (⟨9990000000000, 0, 0⟩) (⟨0, 10000000000000, 0⟩) (⟨0, 10000000000, 0⟩) rfl
                                                                                             let qq164 := Cash.Proof.node qq123 qq98
                                                                                             have qq165 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨0, 10000000000000, 0⟩ qq114) qq98 (Cash.Proof.leaf
                                                                                               ⟨9990000000000, 0, 0⟩ qq114) qq123 qq164 qq163 (@Cash.Proof.aj ℝ qq6 qq123 qq98)
                                                                                             have qq166 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 319680000000000, 0⟩ Cash.Proof.eps) qq164
                                                                                             have qq167 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq143 qq144 qq147)
                                                                                               (Cash.Proof.hmul _ _ _ _ _ qq158 qq159 qq162) (Cash.Proof.left1 _ _ _ _ _ qq165 qq166)
                                                                                             have qq168 := @Cash.Proof.cLeaf ℝ qq6 qq95 (⟨0, 1000, 0⟩) (⟨1000, 0, 0⟩) rfl
                                                                                             have qq169 := Cash.Proof.both _ _ _ _ _ _ _ qq121 qq168 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                                             let qq170 := Cash.Proof.node qq105 qq14
                                                                                             have qq171 := Cash.Proof.left1 _ _ _ _ _ qq169 (@Cash.Proof.azr ℝ qq6 qq170)
                                                                                             have qq172 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 319680000000000, 0⟩ Cash.Proof.eps) qq170
                                                                                             have qq173 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ qq128 qq167 (Cash.Proof.right1 _ _ _ _ _ qq171 qq172)
                                                                                             have qq176 := fun (qq1 : ¬qq2 ≤ qq4) => have qq22 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq21 (Cash.Proof.negLE _ _ _ qq1) :);
                                                                                               have qq32 := (fun (qq15 : Cash.L.D qq8 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                                                                                               (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq8) qq23 qq25 qq28 _ 1 1 _ qq15 (Cash.L.packD _ _ qq16) (Cash.L.packD _ _ qq22)
                                                                                               (@Cash.L.topD ℝ qq6 qq30) (@Eq.refl Bool true) :); have qq44 := (fun (qq5 : Cash.L.D (Cash.Proof.node qq10 qq14) 1) =>
                                                                                               Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq8) (@Cash.L.linkGiven ℝ _ _ qq12 _ _
                                                                                               (@Cash.Proof.normAtom ℝ _ qq12) (@Cash.Proof.normAtom ℝ _ _)) (@Cash.Proof.left0 ℝ _ _ qq8 _ _ qq8 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                                                                               (@Cash.Proof.azl ℝ _ qq8)) (@Cash.Proof.left1 ℝ _ qq10 qq14 _ _ qq10 (@Cash.Proof.cLeaf ℝ _ qq13 _ _ rfl) (@Cash.Proof.azr ℝ _ qq10)) _ _ 6 _
                                                                                               (Cash.L.refute _ _ qq32) (@Cash.L.topD ℝ _ _) (Cash.L.negD _ _ 5 qq42 (Cash.L.packD _ _ qq39)) qq5 rfl :); have qq49 := (@Cash.L.unpackD ℝ qq6
                                                                                               (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq9) qq48) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ qq47 (Cash.L.refute _ _ qq44)) :); have qq85 := (fun
                                                                                               (qq83 : Cash.L.D qq30 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq8) qq23 qq25 qq28 _ 1 1 _
                                                                                               (@Cash.L.topD ℝ qq6 qq8) (Cash.L.packD _ _ qq16) (Cash.L.packD _ _ qq22) qq83 rfl :); have qq86 := (@Cash.L.unpackD ℝ qq6 qq30 Cash.Proof.Kind.gt
                                                                                               (Cash.L.refute _ _ qq85) :); have qq87 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq78 qq79 qq82) qq86
                                                                                               (@Cash.Proof.right0 ℝ _ qq10 qq29 _ _ _ (@Cash.Proof.left1 ℝ _ _ _ qq10 _ _ (@Cash.Proof.aj ℝ _ _ qq10) (@Cash.Proof.aj ℝ _ _ _))
                                                                                               (@Cash.Proof.aj ℝ _ _ qq29)) :); have qq94 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _
                                                                                               (Cash.Proof.hmul _ _ _ _ _ qq60 qq61 qq64) qq87 qq93 :); have qq174 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq94 qq173
                                                                                               (@Cash.Proof.both ℝ _ _ qq29 _ qq170 qq10 qq14 _ (@Cash.Proof.left0 ℝ _ _ qq10 _ _ qq10 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
                                                                                               (@Cash.Proof.azl ℝ qq6 qq10)) (@Cash.Proof.right0 ℝ _ qq105 qq14 qq29 _ qq14 qq27 (@Cash.Proof.azl ℝ _ qq14)) (@Cash.Proof.aj ℝ _ qq10 qq14)) :);
                                                                                               have qq175 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq49 qq174 (@Cash.Proof.both ℝ _ _ qq48 qq10 qq14 _ _ _ (@Cash.Proof.cLeaf ℝ _ qq9 _ _
                                                                                               (@Eq.refl Bool true)) qq117 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)) :); (Cash.Proof.hfalse qq175 :)
                                                                                             exact Classical.byContradiction qq176))
    (hc.int j) c.l) (3*q) (by rw [Fintype.card_fin]; (set_option backward.isDefEq.respectTransparency false in
                                                      have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 998)
                                                      have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                                                      let qq4 := rexp (1000 * q - 3 * q)
                                                      let qq6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                      let qq7 := Cash.Proof.pre (log qq4) 1 Cash.Proof.eps
                                                      have qq8 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)
                                                      have qq9 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ qq4 _ _ _ _ (@Cash.Proof.normAtom ℝ _ qq4) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                        (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (1000 * q - 3 * q)))
                                                      have qq10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                                      have qq11 := @Cash.L.topD ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                      have qq12 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ qq6 (⟨3, 0, 0⟩) rfl) qq10 qq11
                                                      have qq13 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre qq4 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have qq14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq4) qq13
                                                      have qq15 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq4 1 Cash.Proof.eps))
                                                      have qq16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNat ℝ qq6 3) qq14 qq15
                                                      have qq18 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                                      have qq19 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre qq4 1 Cash.Proof.eps)
                                                      have qq20 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 2⟩) (⟨0, 1, 2⟩) qq19 (@Eq.refl Bool true)
                                                      have qq21 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 2⟩ (Cash.Proof.pre qq4 1 Cash.Proof.eps))
                                                      have qq23 := @Cash.Proof.cLeaf ℝ qq6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have qq24 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre qq4 1 Cash.Proof.eps) (⟨0, 1, 2⟩) (⟨1, 0, 2⟩) rfl
                                                      have qq25 := Cash.Proof.both _ _ _ _ _ _ _ qq23 qq24 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                      have qq26 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                                      have qq27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 2⟩) (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) qq19 rfl
                                                      have qq28 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 3, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq4 1 Cash.Proof.eps))
                                                      have qq32 := @Cash.Proof.cLeaf ℝ qq6 qq7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have qq33 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      have qq34 := Cash.Proof.both _ _ _ _ _ _ _ qq32 qq33 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                      have qq36 := @Cash.Proof.hpos ℝ qq6 (⟨100000000, 0, 69314718⟩) rfl
                                                      have qq37 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                      have qq38 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      have qq39 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                                      have qq40 := Cash.L.log2Upper _ _ qq37 (Cash.Proof.left1 _ _ _ _ _ qq38 qq39)
                                                      have qq41 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                                      have qq42 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                      have qq43 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) qq42 rfl
                                                      have qq44 := Cash.Proof.mulL _ _ _ _ _ _ qq41 qq43 (@Cash.Proof.aj ℝ _ _ _)
                                                      have qq45 := Cash.L.posScaleD _ _ _ 1 qq36 qq44 (Cash.L.packD _ _ qq40)
                                                      have qq46 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                        ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt qq45
                                                      have qq47 := @Cash.Proof.hpos ℝ qq6 (⟨138213549685999524060836050165620359, 0, 6249999999999⟩) rfl
                                                      have qq48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨138213549685999524060836050165620359, 0, 6249999999999⟩) (⟨138213549685999524060836050165620359, 0, 6249999999999⟩)
                                                        (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                                      have qq49 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨138213549685999524060836050165620359, 0, 6249999999999⟩) (⟨0, 1993999999999993133649377561, 62499⟩) qq42 rfl
                                                      have qq50 := Cash.Proof.mulL _ _ _ _ _ _ qq48 qq49 (@Cash.Proof.aj ℝ _ _ _)
                                                      have qq51 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ qq6 10)
                                                      have qq52 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                                      have qq53 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                                      have qq54 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq51 qq52) qq53
                                                      have qq55 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                                      have qq56 := Cash.Proof.powSucc _ _ _ _ _ qq54 (@Cash.Proof.normNat ℝ qq6 10) qq55
                                                      have qq57 := Cash.Proof.mLeaf _ _ _ (⟨100000, 0, 0⟩) (⟨100000, 0, 0⟩) (⟨10000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                                      let qq58 := Cash.Proof.pre r.p 1 Cash.Proof.eps
                                                      have qq59 := Cash.Proof.mLeaf _ _ _ (⟨10000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 qq58) rfl
                                                      have qq60 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq56 qq57) (@Cash.Proof.normAtom ℝ qq6 r.p) qq59
                                                      have qq61 := @Cash.Proof.cLeaf ℝ qq6 qq58 (⟨10000000000, 0, 0⟩) (⟨0, 10000000000, 0⟩) rfl
                                                      have qq62 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 q) (Cash.Proof.normNeg _ _ _ qq60 qq61) (@Cash.Proof.aj ℝ _ _ _)
                                                      have qq63 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq62 hq
                                                      have qq64 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre q 1 Cash.Proof.eps)
                                                      have qq65 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨997, 0, 0⟩) (⟨997, 0, 0⟩) qq64 rfl
                                                      have qq66 := Cash.Proof.mLeaf _ _ _ (⟨0, 10000000000, 0⟩) (⟨997, 0, 0⟩) (⟨0, 9970000000000, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq58) rfl
                                                      have qq67 := Cash.Proof.mulL _ _ _ _ _ _ qq65 qq66 (@Cash.Proof.aj ℝ _ _ _)
                                                      have qq68 := Cash.Proof.hmul _ _ _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq63)) (@Cash.Proof.hpos ℝ qq6 (⟨997, 0, 0⟩) rfl) qq67
                                                      have qq69 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq46 qq47 qq50) qq68 (@Cash.Proof.left0 ℝ _ _ _ _ _ _
                                                        (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                      have qq70 := @Cash.Proof.epsL ℝ qq6 (Cash.Proof.pre q 1 Cash.Proof.eps)
                                                      have qq71 := Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1000, 0, 0⟩) qq70 rfl
                                                      have qq72 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq6 1000) (@Cash.Proof.normAtom ℝ qq6 q) qq71
                                                      have qq73 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) qq70 rfl
                                                      have qq74 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq6 3) (@Cash.Proof.normAtom ℝ qq6 q) qq73
                                                      have qq75 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre q 1 Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
                                                      have qq76 := @Cash.Proof.aLeaf ℝ qq6 (Cash.Proof.pre q 1 Cash.Proof.eps) (⟨1000, 0, 0⟩) (⟨0, 3, 0⟩) (⟨997, 0, 0⟩) rfl
                                                      have qq77 := Cash.Proof.normSub _ _ _ _ _ qq72 (Cash.Proof.normNeg _ _ _ qq74 qq75) qq76
                                                      have qq78 := Cash.Proof.normSub _ _ _ _ _ qq77 (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) qq32) (@Cash.Proof.aj ℝ _ _ _)
                                                      have qq79 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq78 (And.right (Cash.L.Rules.exp (1000 * q - 3 * q)))
                                                      have qq80 := Cash.Proof.mLeaf _ _ _ (⟨997, 0, 0⟩) (⟨1, 0, 996⟩) (⟨1, 0, 0⟩) qq64 rfl
                                                      have qq81 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 996⟩) (⟨0, 1, 996⟩) (@Cash.Proof.epsR ℝ qq6 qq7) rfl
                                                      have qq82 := Cash.Proof.mulL _ _ _ _ _ _ qq80 qq81 (@Cash.Proof.aj ℝ _ _ _)
                                                      have qq83 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 996⟩) rfl) qq82 (Cash.L.packD _ _ qq79)
                                                      have qq84 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 996⟩ qq7)) Cash.Proof.Kind.eq qq83
                                                      have qq85 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 997, 0⟩) (⟨0, 997, 0⟩) qq64 rfl
                                                      have qq86 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 996⟩) (⟨0, 997, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq7) rfl
                                                      have qq87 := Cash.Proof.mulL _ _ _ _ _ _ qq85 qq86 (@Cash.Proof.aj ℝ _ _ _)
                                                      have qq88 := @Cash.Proof.cLeaf ℝ qq6 Cash.Proof.eps (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                                      have qq89 := @Cash.Proof.cLeaf ℝ qq6 qq58 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have qq90 := Cash.Proof.both _ _ _ _ _ _ _ qq88 qq89 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                      have qq91 := @Cash.Proof.cLeaf ℝ qq6 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                                      have qq92 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ qq6 32) qq91
                                                      have qq93 := @Cash.Proof.ajs ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq58) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                                      have qq94 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 r.p) qq92 qq93
                                                      have qq95 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq94 hr
                                                      have qq96 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                                      have qq97 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 31⟩) (⟨0, 1, 31⟩) (@Cash.Proof.epsR ℝ qq6 qq58) rfl
                                                      have qq98 := Cash.Proof.mulL _ _ _ _ _ _ qq96 qq97 (@Cash.Proof.aj ℝ _ _ _)
                                                      have qq99 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 31⟩) rfl) qq98 (Cash.L.negD _ _ 5 qq90 (Cash.L.packD _ _ qq95))
                                                      have qq100 := @Cash.Proof.cLeaf ℝ qq6 qq58 (⟨0, 1, 31⟩) (⟨1, 0, 31⟩) rfl
                                                      have qq101 := Cash.Proof.both _ _ _ _ _ _ _ qq23 qq100 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                      have qq102 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 31⟩ qq58)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ qq101 qq99)
                                                      have qq103 := @Cash.Proof.hpos ℝ qq6 (⟨319040000000000, 0, 0⟩) rfl
                                                      have qq104 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨319040000000000, 0, 0⟩) (⟨0, 319040000000000, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                                      have qq105 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 31⟩) (⟨319040000000000, 0, 0⟩) (⟨9970000000000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq58) rfl
                                                      have qq106 := Cash.Proof.mulL _ _ _ _ _ _ qq104 qq105 (@Cash.Proof.aj ℝ _ _ _)
                                                      have qq107 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.Proof.heqMul _ _ _ qq84 qq87) (Cash.Proof.hmul _ _ _ _ _ qq102 qq103 qq106) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                                        (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                      have qq108 := @Cash.Proof.aLeaf ℝ qq6 Cash.Proof.eps (⟨138213549685999524060836050165620359, 0, 6249999999999⟩) (⟨0, 319040000000000, 0⟩)
                                                        (⟨138213547691999524060836050165620359, 0, 6249999999999⟩) rfl
                                                      have qq109 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre q 1 Cash.Proof.eps) (⟨997, 0, 0⟩) (⟨0, 997, 0⟩) rfl
                                                      have qq110 := Cash.Proof.both _ _ _ _ _ _ _ qq108 qq109 (@Cash.Proof.azr ℝ _ _)
                                                      have qq111 := @Cash.Proof.cLeaf ℝ qq6 qq58 (⟨0, 9970000000000, 0⟩) (⟨9970000000000, 0, 0⟩) rfl
                                                      have qq112 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq7)
                                                      have qq113 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨138213547691999524060836050165620359, 0, 6249999999999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq7)
                                                      have qq114 := Cash.Proof.both _ _ _ _ _ _ _ qq110 (Cash.Proof.right1 _ _ _ _ _ qq111 qq112) qq113
                                                      have qq115 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨138213547691999524060836050165620359, 0, 6249999999999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq7))
                                                        (Cash.Proof.leaf ⟨0, 1993999999999993133649377561, 62499⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                      have qq116 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq69 qq107 (Cash.Proof.left0 _ _ _ _ _ qq114 qq115)
                                                      have qq117 := @Cash.Proof.epsL ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                      have qq118 := Cash.Proof.mLeaf _ _ _ (⟨125000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨125000, 0, 0⟩) qq117 rfl
                                                      have qq119 := @Cash.Proof.epsL ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                      have qq120 := Cash.Proof.mLeaf _ _ _ (⟨198121, 0, 0⟩) (⟨1, 0, 0⟩) (⟨198121, 0, 0⟩) qq119 rfl
                                                      have qq121 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 125000, 0⟩) (⟨125000, 0, 0⟩) rfl
                                                      have qq122 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨198121, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                      have qq123 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ qq8 qq37 (@Cash.Proof.hpos ℝ qq6 (⟨3, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq6 (⟨2, 0, 0⟩) rfl) qq118 qq120
                                                        (Cash.Proof.left1 _ _ _ _ _ qq121 qq122) (@Eq.refl Bool true)
                                                      have qq124 := Cash.Proof.mLeaf _ _ _ (⟨198121, 0, 0⟩) (⟨1, 0, 198120⟩) (⟨1, 0, 0⟩) qq42 rfl
                                                      have qq125 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                      have qq126 := Cash.Proof.mLeaf _ _ _ (⟨0, 125000, 0⟩) (⟨1, 0, 198120⟩) (⟨0, 125000, 198120⟩) qq125 rfl
                                                      have qq127 := Cash.Proof.mulL _ _ _ _ _ _ qq124 qq126 (@Cash.Proof.aj ℝ _ _ _)
                                                      have qq128 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 198120⟩) rfl) qq127 (Cash.L.packD _ _ qq123)
                                                      have qq129 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                        ⟨0, 125000, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt qq128
                                                      have qq130 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨198121, 0, 124999⟩) (⟨198121, 0, 124999⟩) qq42 rfl
                                                      have qq131 := Cash.Proof.mLeaf _ _ _ (⟨0, 125000, 198120⟩) (⟨198121, 0, 124999⟩) (⟨0, 1, 0⟩) qq125 rfl
                                                      have qq132 := Cash.Proof.mulL _ _ _ _ _ _ qq130 qq131 (@Cash.Proof.aj ℝ _ _ _)
                                                      have qq133 := Cash.Proof.hmul _ _ _ _ _ qq129 (@Cash.Proof.hpos ℝ qq6 (⟨198121, 0, 124999⟩) rfl) qq132
                                                      have qq134 := @Cash.Proof.hpos ℝ qq6 (⟨50000000, 0, 34657358⟩) rfl
                                                      have qq135 := @Cash.Proof.cLeaf ℝ qq6 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                                      have qq136 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                      have qq137 := Cash.L.log2Lower _ _ qq37 (Cash.Proof.left0 _ _ _ _ _ qq135 qq136)
                                                      have qq138 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have qq139 := Cash.Proof.both _ _ _ _ _ _ _ qq135 qq138 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                      have qq140 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                                      have qq141 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) qq42 rfl
                                                      have qq142 := Cash.Proof.mulL _ _ _ _ _ _ qq140 qq141 (@Cash.Proof.aj ℝ _ _ _)
                                                      have qq143 := Cash.L.posScaleD _ _ _ 2 qq134 qq142 (Cash.L.negD _ _ 1 qq139 (Cash.L.packD _ _ qq137))
                                                      have qq144 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                                      have qq145 := Cash.Proof.both _ _ _ _ _ _ _ qq23 qq144 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                      have qq146 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                        ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ qq145 qq143)
                                                      have qq147 := @Cash.Proof.hpos ℝ qq6 (⟨138213547691999524060836050165620359, 0, 6249999999999⟩) rfl
                                                      have qq148 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨138213547691999524060836050165620359, 0, 6249999999999⟩) (⟨0, 138213547691999524060836050165620359, 6249999999999⟩)
                                                        (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                                      have qq149 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨138213547691999524060836050165620359, 0, 6249999999999⟩) (⟨3987999999999986267298557001, 0, 124999⟩) qq42 rfl
                                                      have qq150 := Cash.Proof.mulL _ _ _ _ _ _ qq148 qq149 (@Cash.Proof.aj ℝ _ _ _)
                                                      have qq151 := @Cash.Proof.aLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨198121, 0, 124999⟩)
                                                        (⟨3987999999999986267298557001, 0, 124999⟩) (⟨1993999999999993133649377561, 0, 62499⟩) rfl
                                                      have qq152 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨1993999999999993133649377561, 0, 62499⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                        (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                      have qq153 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 138213547691999524060836050165620359, 6249999999999⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf
                                                        ⟨1993999999999993133649377561, 0, 62499⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg
                                                        (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                      have qq154 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq151 qq152) qq153
                                                      have qq155 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq133 (Cash.Proof.hmul _ _ _ _ _ qq146 qq147 qq150) qq154
                                                      have qq156 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq116 qq155 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _
                                                        (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                      have qq158 := fun (qq1 : ¬Nat.cast 3 ≤ qq4) => have qq17 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq16 (Cash.Proof.negLE _ _ _ qq1) :); have qq22 := (Cash.L.posScaleD _ _ _ 1
                                                        (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 2⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq18 qq20 qq21) (Cash.L.packD _ _ qq17) :); have qq29 := (Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ qq6
                                                        (⟨3, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq26 qq27 qq28) (Cash.L.negD _ _ _ qq25 qq22) :); have qq31 := (fun (qq5 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq7)
                                                        (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                                                        (@Cash.L.linkGiven ℝ _ _ qq4 _ _ (@Cash.Proof.normAtom ℝ _ qq4) (@Cash.Proof.normAtom ℝ _ _)) qq8 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                                        (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) 1 _ _ _ (Cash.L.packD _ _ qq9) qq12 qq29 qq5 rfl :);
                                                        have qq35 := (@Cash.L.unpackD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq7) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                        ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ qq34 (Cash.L.refute _ _ qq31)) :);
                                                        have qq157 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq35 qq156 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ qq7 _ _ (@Eq.refl Bool true))
                                                        (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)) :); (Cash.Proof.hfalse qq157 :)
                                                      exact Classical.byContradiction qq158))).map ?_
  intro U h
  choose f e fs fc using h
  let cut i := Cuts.box c.l (r.fine.label i) (r.fine.right i)

  let k (i : r.FineIndex) := tray i.1 i.2.1 i.2.2
  let s i j := r.fine.label (k i j)
  let d (i : r.FineIndex) : r.Row K G.Ω axis :=
    { l := c.l, axis_eq := c.axis_eq
      s := fun j => clip j (s i j) (c.s j)
      bound := fun j => clip_bound j (r.fine.bound _) (c.bound j)
      x := fun j => f j (k i j)
      cut := fun j => (c.cut j).thenDo (cut (k i j))
      over := fun j => ⟨c.over j, c.axis_eq⟩ }
  refine ⟨d,total_cube (f := f) e,fun i => ?_,?_⟩
  · exact ⟨clip_separated (t := s i) ha hb hc.separation,
      fun j => (fs j _).mono (by (set_option backward.isDefEq.respectTransparency false in
                                  have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 63)
                                  have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 998)
                                  have qq4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                  let qq5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                  have qq6 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ qq5 10)
                                  have qq7 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps) rfl
                                  have qq8 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps) rfl
                                  have qq9 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq6 qq7) qq8
                                  have qq10 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps) rfl
                                  have qq11 := Cash.Proof.powSucc _ _ _ _ _ qq9 (@Cash.Proof.normNat ℝ qq5 10) qq10
                                  have qq12 := Cash.Proof.mLeaf _ _ _ (⟨100000, 0, 0⟩) (⟨100000, 0, 0⟩) (⟨10000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps) rfl
                                  let qq13 := Cash.Proof.pre r.p 1 Cash.Proof.eps
                                  have qq14 := Cash.Proof.mLeaf _ _ _ (⟨10000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 qq13) rfl
                                  have qq15 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq11 qq12) (@Cash.Proof.normAtom ℝ qq5 r.p) qq14
                                  have qq16 := @Cash.Proof.cLeaf ℝ qq5 qq13 (⟨10000000000, 0, 0⟩) (⟨0, 10000000000, 0⟩) rfl
                                  have qq17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 q) (Cash.Proof.normNeg _ _ _ qq15 qq16) (@Cash.Proof.ajs ℝ _ _ _)
                                  have qq18 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq17 hq
                                  have qq19 := @Cash.Proof.hpos ℝ qq5 (⟨320000000000, 0, 0⟩) rfl
                                  have qq20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨320000000000, 0, 0⟩) (⟨320000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps) rfl
                                  have qq21 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 0⟩) rfl) qq19 qq20
                                  have qq22 := @Cash.Proof.cLeaf ℝ qq5 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                  have qq23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ qq5 32) qq22
                                  have qq24 := @Cash.Proof.ajs ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq13) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                  have qq25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 r.p) qq23 qq24
                                  have qq26 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq25 hr
                                  have qq27 := Cash.Proof.mLeaf _ _ _ (⟨0, 32, 0⟩) (⟨10000000000, 0, 0⟩) (⟨0, 320000000000, 0⟩) (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps) rfl
                                  have qq28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10000000000, 0, 0⟩) (⟨10000000000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq13) rfl
                                  have qq29 := Cash.Proof.mulL _ _ _ _ _ _ qq27 qq28 (@Cash.Proof.aj ℝ _ _ _)
                                  have qq30 := Cash.Proof.hmul _ _ _ _ _ qq26 (@Cash.Proof.hpos ℝ qq5 (⟨10000000000, 0, 0⟩) rfl) qq29
                                  have qq31 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq21 qq30 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _))
                                  have qq32 := @Cash.Proof.epsL ℝ qq5 (Cash.Proof.pre q 1 Cash.Proof.eps)
                                  have qq33 := Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1000, 0, 0⟩) qq32 rfl
                                  have qq34 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq5 1000) (@Cash.Proof.normAtom ℝ qq5 q) qq33
                                  have qq35 := Cash.Proof.mLeaf _ _ _ (⟨65, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨65000, 0, 0⟩) qq32 rfl
                                  have qq36 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq5 65) qq34 qq35
                                  have qq37 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps) rfl
                                  have qq38 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq6 qq7) (@Cash.Proof.normNat ℝ qq5 10) qq37
                                  have qq39 := Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps) rfl
                                  have qq40 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) qq32 rfl
                                  have qq41 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq38 qq39) (@Cash.Proof.normAtom ℝ qq5 q) qq40
                                  have qq42 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre q 1 Cash.Proof.eps) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
                                  have qq43 := @Cash.Proof.aLeaf ℝ qq5 (Cash.Proof.pre q 1 Cash.Proof.eps) (⟨65000, 0, 0⟩) (⟨0, 1000000, 0⟩) (⟨0, 935000, 0⟩) rfl
                                  have qq44 := Cash.Proof.normSub _ _ _ _ _ qq36 (Cash.Proof.normNeg _ _ _ qq41 qq42) qq43
                                  have qq46 := @Cash.Proof.epsR ℝ qq5 (Cash.Proof.pre q 1 Cash.Proof.eps)
                                  have qq47 := Cash.Proof.mLeaf _ _ _ (⟨0, 935000, 0⟩) (⟨1, 0, 934999⟩) (⟨0, 1, 0⟩) qq46 rfl
                                  have qq51 := fun (qq1 : ¬65 * (1000 * q) ≤ 10 ^ 6 * q) => have qq45 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq44 (Cash.Proof.negLE _ _ _ qq1) :); have qq48 := (Cash.Proof.hmul _ _ _ _ _ qq45
                                    (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 934999⟩) rfl) qq47 :); have qq49 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq31 qq48 (@Cash.Proof.aj ℝ _ _ _) :);
                                    have qq50 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq18 qq49 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ qq13 _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) :);
                                    (Cash.Proof.hfalse qq50 :)
                                  exact Classical.byContradiction qq51)), fun j => by simp [d,cut,Cuts.length,hc.length]⟩
  intro w hw X fence i
  have g j := fc j w hw (fence.small j) (k i j)
  have n j := r.fine.near (g j)
  have pos := r.fine.pos.le
  exact
    { read := fun j => (fence.read j).chain (v := cut (k i j)) (g j)
      near := three
        ((n 0).clip ((g 0).keep (.refl _) fence.lo0) pos)
        ((n 1).clip ((g 1).keep (.refl _) fence.lo1) pos)
        (clip_third (n 2) ((g 2).keep ((Line.Compatible.refl _).neg) fence.hi2) pos) }

/-- One-axis separation lemma. -/
theorem separate (r : Resolution) (hq : 10^10*r.p ≤ q)
    {X : Trio G.Signal} (hx : ∀ j, Integer q (X j)) (axis : Axis)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    G.Get q (fun U => ∃ c : r.RowIndex → r.Row K G.Ω axis,
      Total X (fun i => (c i).x) ∧
      (∀ i, (c i).Spec a b (10^6*q) 2) ∧
      ∀ w ∈ U, (∀ j, r.Prepared axis (w.e (X j))) →
        ∀ i, (c i).Sound w X) := by
  have hr := r.big
  refine (fence G r hq hx axis a b).bind (by (set_option backward.isDefEq.respectTransparency false in
                                              have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                              let qq3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                              let qq4 := Cash.Proof.pre q 1 Cash.Proof.eps
                                              have qq5 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 qq4) rfl
                                              have qq6 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq3 2) (@Cash.Proof.normAtom ℝ qq3 q) qq5
                                              have qq7 := @Cash.Proof.cLeaf ℝ qq3 qq4 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                              have qq8 := @Cash.Proof.ajs ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq4) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                              have qq9 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 q) (@Cash.Proof.normOne ℝ qq3) qq8
                                              have qq10 := @Cash.Proof.aLeaf ℝ qq3 qq4 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have qq11 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq4)
                                              have qq12 := Cash.Proof.normSub _ _ _ _ _ qq9 (Cash.Proof.normNeg _ _ _ qq6 qq7) (Cash.Proof.left1 _ _ _ _ _ qq10 qq11)
                                              have qq14 := @Cash.Proof.hpos ℝ qq3 (⟨319999999999, 0, 0⟩) rfl
                                              have qq15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨319999999999, 0, 0⟩) (⟨319999999999, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                              have qq16 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ qq3 (⟨1, 0, 0⟩) rfl) qq14 qq15
                                              have qq17 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                              have qq18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ qq3 32) qq17
                                              let qq19 := Cash.Proof.pre r.p 1 Cash.Proof.eps
                                              have qq20 := @Cash.Proof.ajs ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq19) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                              have qq21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 r.p) qq18 qq20
                                              have qq22 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq21 hr
                                              have qq23 := Cash.Proof.mLeaf _ _ _ (⟨0, 32, 0⟩) (⟨10000000000, 0, 0⟩) (⟨0, 320000000000, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                              have qq24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10000000000, 0, 0⟩) (⟨10000000000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq19) rfl
                                              have qq25 := Cash.Proof.mulL _ _ _ _ _ _ qq23 qq24 (@Cash.Proof.aj ℝ _ _ _)
                                              have qq26 := Cash.Proof.hmul _ _ _ _ _ qq22 (@Cash.Proof.hpos ℝ qq3 (⟨10000000000, 0, 0⟩) rfl) qq25
                                              have qq27 := @Cash.Proof.aLeaf ℝ qq3 Cash.Proof.eps (⟨319999999999, 0, 0⟩) (⟨0, 320000000000, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have qq28 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨10000000000, 0, 0⟩ qq19)
                                              have qq29 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq16 qq26 (Cash.Proof.right0 _ _ _ _ _ qq27 qq28)
                                              have qq30 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ qq3 10)
                                              have qq31 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                              have qq32 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                              have qq33 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq30 qq31) qq32
                                              have qq34 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                              have qq35 := Cash.Proof.powSucc _ _ _ _ _ qq33 (@Cash.Proof.normNat ℝ qq3 10) qq34
                                              have qq36 := Cash.Proof.mLeaf _ _ _ (⟨100000, 0, 0⟩) (⟨100000, 0, 0⟩) (⟨10000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                              have qq37 := Cash.Proof.mLeaf _ _ _ (⟨10000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 qq19) rfl
                                              have qq38 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq35 qq36) (@Cash.Proof.normAtom ℝ qq3 r.p) qq37
                                              have qq39 := @Cash.Proof.cLeaf ℝ qq3 qq19 (⟨10000000000, 0, 0⟩) (⟨0, 10000000000, 0⟩) rfl
                                              have qq40 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 q) (Cash.Proof.normNeg _ _ _ qq38 qq39) (@Cash.Proof.ajs ℝ _ _ _)
                                              have qq41 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq40 hq
                                              have qq42 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq29 qq41 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ qq39 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                              have qq43 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have qq44 := @Cash.Proof.cLeaf ℝ qq3 qq4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                              have qq45 := Cash.Proof.both _ _ _ _ _ _ _ qq43 qq44 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                              have qq47 := fun (qq1 : ¬q + 1 ≤ 2 * q) => have qq13 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq12 (Cash.Proof.negLE _ _ _ qq1) :);
                                                have qq46 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq13 qq42 qq45 :); (Cash.Proof.hfalse qq46 :)
                                              exact Classical.byContradiction qq47)) ?_
  rintro U ⟨c,t,hc,h⟩
  refine (Get.batch (fun i => refine_row G ha hb hq (hc i)) _ (by (set_option backward.isDefEq.respectTransparency false in
                                                                   let qq2 : ℝ := Nat.cast (Fintype.card (FenceIndex r))
                                                                   have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                                                                   let qq4 := rexp (3 * q - (q + 1))
                                                                   let qq6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                   have qq7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1998)
                                                                   let qq8 := rexp (2000 * r.p)
                                                                   let qq9 := Cash.Proof.pre (log qq8) 1 Cash.Proof.eps
                                                                   let qq10 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq9
                                                                   let qq11 := Cash.Proof.pre qq2 1 Cash.Proof.eps
                                                                   let qq12 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq11
                                                                   let qq13 := Cash.Proof.pre (Cash.L.Lg qq12) 1 Cash.Proof.eps
                                                                   let qq14 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq13
                                                                   let qq15 := Cash.Proof.node qq10 qq14
                                                                   have qq17 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ qq4 _ _ _ _ (@Cash.Proof.normAtom ℝ _ qq4) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                                     (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (3 * q - (q + 1))))
                                                                   let qq18 := Cash.Proof.pre qq4 1 Cash.Proof.eps
                                                                   have qq19 := @Cash.Proof.cLeaf ℝ qq6 qq18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have qq20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq4) qq19
                                                                   let qq21 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq18
                                                                   have qq22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq2) qq20 (@Cash.Proof.aj ℝ qq6 qq12 qq21)
                                                                   have qq24 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq4) (@Cash.Proof.normAtom ℝ _ _)
                                                                   have qq25 := @Cash.Proof.cLeaf ℝ qq6 qq18 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have qq26 := @Cash.Proof.left1 ℝ _ qq12 qq21 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq18) Cash.Proof.z qq12 qq25 (@Cash.Proof.azr ℝ qq6 qq12)
                                                                   let qq27 := Cash.Proof.pre (log qq4) 1 Cash.Proof.eps
                                                                   have qq28 := @Cash.Proof.cLeaf ℝ qq6 qq27 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   let qq29 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq13
                                                                   have qq30 := Cash.Proof.left0 _ _ _ _ _ qq28 (@Cash.Proof.azl ℝ qq6 qq29)
                                                                   have qq31 := @Cash.Proof.cLeaf ℝ qq6 qq27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have qq32 := @Cash.Proof.cLeaf ℝ qq6 qq13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have qq33 := Cash.Proof.both _ _ _ _ _ _ _ qq31 qq32 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                   let qq34 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq27
                                                                   let qq35 := Cash.Proof.node qq34 qq14
                                                                   have qq38 := @Cash.Proof.cLeaf ℝ qq6 qq11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   let qq39 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq11
                                                                   have qq40 := @Cash.Proof.normNeg ℝ _ qq2 qq12 qq39 (@Cash.Proof.normAtom ℝ qq6 qq2) qq38
                                                                   let qq41 := Cash.Proof.pre qq8 1 Cash.Proof.eps
                                                                   let qq42 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq41
                                                                   have qq43 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq8) qq40 (@Cash.Proof.aj ℝ qq6 qq42 qq39)
                                                                   have qq44 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq43 (fence_size r)
                                                                   have qq45 := @Cash.Proof.cLeaf ℝ qq6 qq41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have qq46 := @Cash.Proof.cLeaf ℝ qq6 qq11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   let qq47 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq41
                                                                   have qq48 := @Cash.Proof.both ℝ _ qq42 qq39 qq47 qq12 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq45 qq46 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                   have qq49 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq8) (@Cash.Proof.normAtom ℝ _ _)
                                                                   have qq50 := @Cash.Proof.cLeaf ℝ qq6 qq41 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have qq51 := @Cash.Proof.left0 ℝ _ qq47 qq12 qq42 Cash.Proof.z qq12 qq50 (@Cash.Proof.azl ℝ qq6 qq12)
                                                                   have qq52 := @Cash.Proof.cLeaf ℝ qq6 qq9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   let qq53 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq9
                                                                   have qq54 := @Cash.Proof.left0 ℝ _ qq53 qq29 qq10 Cash.Proof.z qq29 qq52 (@Cash.Proof.azl ℝ qq6 qq29)
                                                                   have qq55 := @Cash.Proof.cLeaf ℝ qq6 qq9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have qq56 := @Cash.Proof.both ℝ _ qq10 qq14 qq53 qq29 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq55 qq32 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                   let qq57 := Cash.Proof.node qq53 qq29
                                                                   have qq61 := @Cash.Proof.hpos ℝ qq6 (⟨100000000, 0, 69314718⟩) rfl
                                                                   have qq62 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                                   have qq63 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have qq64 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                                                   have qq65 := Cash.L.log2Upper _ _ qq62 (Cash.Proof.left1 _ _ _ _ _ qq63 qq64)
                                                                   have qq66 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                                                   have qq67 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                                   have qq68 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) qq67 rfl
                                                                   have qq69 := Cash.Proof.mulL _ _ _ _ _ _ qq66 qq68 (@Cash.Proof.aj ℝ _ _ _)
                                                                   have qq70 := Cash.L.posScaleD _ _ _ 1 qq61 qq69 (Cash.L.packD _ _ qq65)
                                                                   have qq71 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg
                                                                     (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt qq70
                                                                   have qq72 := @Cash.Proof.hpos ℝ qq6 (⟨44361415723788669281, 0, 0⟩) rfl
                                                                   have qq73 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨44361415723788669281, 0, 0⟩) (⟨44361415723788669281, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                                                   have qq74 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨44361415723788669281, 0, 0⟩) (⟨0, 63999993599900000000, 0⟩) qq67 rfl
                                                                   have qq75 := Cash.Proof.mulL _ _ _ _ _ _ qq73 qq74 (@Cash.Proof.aj ℝ _ _ _)
                                                                   have qq76 := @Cash.Proof.hpos ℝ qq6 (⟨50000000, 0, 34657358⟩) rfl
                                                                   have qq77 := @Cash.Proof.cLeaf ℝ qq6 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                                                   have qq78 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                   have qq79 := Cash.L.log2Lower _ _ qq62 (Cash.Proof.left0 _ _ _ _ _ qq77 qq78)
                                                                   have qq80 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have qq81 := Cash.Proof.both _ _ _ _ _ _ _ qq77 qq80 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                   have qq82 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                                                   have qq83 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) qq67 rfl
                                                                   have qq84 := Cash.Proof.mulL _ _ _ _ _ _ qq82 qq83 (@Cash.Proof.aj ℝ _ _ _)
                                                                   have qq85 := Cash.L.posScaleD _ _ _ 2 qq76 qq84 (Cash.L.negD _ _ 1 qq81 (Cash.L.packD _ _ qq79))
                                                                   have qq86 := @Cash.Proof.cLeaf ℝ qq6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have qq87 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩)
                                                                     (⟨50000000, 0, 34657358⟩) rfl
                                                                   have qq88 := Cash.Proof.both _ _ _ _ _ _ _ qq86 qq87 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                   have qq89 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg
                                                                     (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ qq88 qq85)
                                                                   have qq90 := @Cash.Proof.hpos ℝ qq6 (⟨44361415083788733282, 0, 0⟩) rfl
                                                                   have qq91 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨44361415083788733282, 0, 0⟩) (⟨0, 44361415083788733282, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                                                   have qq92 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨44361415083788733282, 0, 0⟩) (⟨63999993599900000000, 0, 0⟩) qq67 rfl
                                                                   have qq93 := Cash.Proof.mulL _ _ _ _ _ _ qq91 qq92 (@Cash.Proof.aj ℝ _ _ _)
                                                                   have qq94 := @Cash.Proof.aLeaf ℝ qq6 Cash.Proof.eps (⟨44361415723788669281, 0, 0⟩) (⟨0, 44361415083788733282, 0⟩) (⟨639999935999, 0, 0⟩) rfl
                                                                   have qq95 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 63999993599900000000, 0⟩)
                                                                     (⟨63999993599900000000, 0, 0⟩) rfl
                                                                   have qq96 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨639999935999, 0, 0⟩ Cash.Proof.eps)
                                                                   have qq97 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq71 qq72 qq75) (Cash.Proof.hmul _ _ _ _ _ qq89 qq90 qq93)
                                                                     (Cash.Proof.both _ _ _ _ _ _ _ qq94 qq95 qq96)
                                                                   let qq98 := Cash.Proof.pre q 1 Cash.Proof.eps
                                                                   have qq99 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 qq98) rfl
                                                                   have qq100 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq6 3) (@Cash.Proof.normAtom ℝ qq6 q) qq99
                                                                   have qq101 := @Cash.Proof.cLeaf ℝ qq6 qq98 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have qq102 := Cash.Proof.both _ _ _ _ _ _ _ qq86 qq101 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                   have qq103 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ q _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 q) (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ _ _)) qq102
                                                                   have qq104 := @Cash.Proof.aLeaf ℝ qq6 qq98 (⟨3, 0, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   let qq105 := Cash.Proof.leaf ⟨2, 0, 0⟩ qq98
                                                                   have qq106 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq105
                                                                   have qq107 := Cash.Proof.normSub _ _ _ _ _ qq100 qq103 (Cash.Proof.right1 _ _ _ _ _ qq104 qq106)
                                                                   have qq108 := Cash.Proof.normSub _ _ _ _ _ qq107 (@Cash.Proof.normNeg ℝ _ _ qq34 _ (@Cash.Proof.normAtom ℝ _ _) qq31) (@Cash.Proof.left1 ℝ _ _ qq105 _ _ _
                                                                     (@Cash.Proof.ajs ℝ _ qq105 _) (@Cash.Proof.aj ℝ _ _ _))
                                                                   have qq109 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq108 (And.right (Cash.L.Rules.exp (3 * q - (q + 1))))
                                                                   have qq110 := @Cash.Proof.cLeaf ℝ qq6 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have qq111 := @Cash.Proof.cLeaf ℝ qq6 qq98 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                   have qq112 := Cash.Proof.both _ _ _ _ _ _ _ qq28 qq111 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                   have qq113 := Cash.Proof.both _ _ _ _ _ _ _ qq110 qq112 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                   have qq114 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node qq34 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq98))) Cash.Proof.Kind.eq
                                                                     (Cash.L.negD _ _ 4 qq113 (Cash.L.packD _ _ qq109))
                                                                   let qq115 := Cash.Proof.pre r.p 1 Cash.Proof.eps
                                                                   have qq116 := Cash.Proof.mLeaf _ _ _ (⟨2000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 qq115) rfl
                                                                   have qq117 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq6 2000) (@Cash.Proof.normAtom ℝ qq6 r.p) qq116
                                                                   have qq118 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ _ _) qq55
                                                                   have qq119 := @Cash.Proof.ajs ℝ qq6 (Cash.Proof.leaf ⟨2000, 0, 0⟩ qq115) qq53
                                                                   have qq120 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq117 qq118 qq119) (And.right (Cash.L.Rules.exp (2000 * r.p)))
                                                                   have qq121 := @Cash.Proof.cLeaf ℝ qq6 qq115 (⟨2000, 0, 0⟩) (⟨0, 2000, 0⟩) rfl
                                                                   have qq122 := Cash.Proof.both _ _ _ _ _ _ _ qq52 qq121 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                   let qq123 := Cash.Proof.leaf ⟨0, 2000, 0⟩ qq115
                                                                   have qq124 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node qq10 qq123) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 qq122 (Cash.L.packD _ _ qq120))
                                                                   have qq125 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq9) (@Eq.refl Bool true)
                                                                   have qq126 := Cash.Proof.mLeaf _ _ _ (⟨0, 2000, 0⟩) (⟨0, 1, 0⟩) (⟨2000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq115) rfl
                                                                   have qq127 := @Cash.Proof.aj ℝ qq6 qq53 (Cash.Proof.leaf ⟨2000, 0, 0⟩ qq115)
                                                                   have qq128 := Cash.Proof.heqMul _ _ _ qq124 (Cash.Proof.mulL _ _ _ _ _ _ qq125 qq126 qq127)
                                                                   have qq129 := Cash.Proof.hadd _ _ _ _ _ qq114 qq128 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ qq34 _ qq53 _ _ _ _ (@Cash.Proof.aj ℝ _ qq34 qq53)
                                                                     (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                                   have qq130 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ qq6 10)
                                                                   have qq131 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                                                   have qq132 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                                                   have qq133 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq130 qq131) qq132
                                                                   have qq134 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                                                   have qq135 := Cash.Proof.powSucc _ _ _ _ _ qq133 (@Cash.Proof.normNat ℝ qq6 10) qq134
                                                                   have qq136 := Cash.Proof.mLeaf _ _ _ (⟨100000, 0, 0⟩) (⟨100000, 0, 0⟩) (⟨10000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                                                   have qq137 := Cash.Proof.mLeaf _ _ _ (⟨10000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 qq115) rfl
                                                                   have qq138 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq135 qq136) (@Cash.Proof.normAtom ℝ qq6 r.p) qq137
                                                                   have qq139 := @Cash.Proof.cLeaf ℝ qq6 qq115 (⟨10000000000, 0, 0⟩) (⟨0, 10000000000, 0⟩) rfl
                                                                   have qq140 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 q) (Cash.Proof.normNeg _ _ _ qq138 qq139) (@Cash.Proof.aj ℝ _ _ _)
                                                                   have qq141 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq140 hq
                                                                   have qq142 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq98) rfl
                                                                   have qq143 := Cash.Proof.mLeaf _ _ _ (⟨0, 10000000000, 0⟩) (⟨2, 0, 0⟩) (⟨0, 20000000000, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq115) rfl
                                                                   have qq144 := Cash.Proof.mulL _ _ _ _ _ _ qq142 qq143 (@Cash.Proof.aj ℝ _ qq105 _)
                                                                   have qq145 := Cash.Proof.hmul _ _ _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq141)) (@Cash.Proof.hpos ℝ qq6 (⟨2, 0, 0⟩) rfl) qq144
                                                                   have qq146 := @Cash.Proof.cLeaf ℝ qq6 Cash.Proof.eps (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                                                   have qq147 := @Cash.Proof.cLeaf ℝ qq6 qq115 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have qq148 := Cash.Proof.both _ _ _ _ _ _ _ qq146 qq147 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                   have qq149 := @Cash.Proof.cLeaf ℝ qq6 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                                                   have qq150 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ qq6 32) qq149
                                                                   have qq151 := @Cash.Proof.ajs ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq115) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                                                   have qq152 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 r.p) qq150 qq151
                                                                   have qq153 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq152 hr
                                                                   have qq154 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                                                   have qq155 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 31⟩) (⟨0, 1, 31⟩) (@Cash.Proof.epsR ℝ qq6 qq115) rfl
                                                                   have qq156 := Cash.Proof.mulL _ _ _ _ _ _ qq154 qq155 (@Cash.Proof.aj ℝ _ _ _)
                                                                   have qq157 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 31⟩) rfl) qq156 (Cash.L.negD _ _ 5 qq148 (Cash.L.packD _ _ qq153))
                                                                   have qq158 := @Cash.Proof.cLeaf ℝ qq6 qq115 (⟨0, 1, 31⟩) (⟨1, 0, 31⟩) rfl
                                                                   have qq159 := Cash.Proof.both _ _ _ _ _ _ _ qq86 qq158 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                   have qq160 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 31⟩ qq115)) Cash.Proof.Kind.ge
                                                                     (Cash.L.negD _ _ _ qq159 qq157)
                                                                   have qq161 := @Cash.Proof.hpos ℝ qq6 (⟨639999936000, 0, 0⟩) rfl
                                                                   have qq162 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨639999936000, 0, 0⟩) (⟨0, 639999936000, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                                                   have qq163 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 31⟩) (⟨639999936000, 0, 0⟩) (⟨19999998000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq115) rfl
                                                                   have qq164 := Cash.Proof.mulL _ _ _ _ _ _ qq162 qq163 (@Cash.Proof.aj ℝ _ _ _)
                                                                   let qq168 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq27
                                                                   have qq171 := @Cash.Proof.aLeaf ℝ qq6 qq115 (⟨0, 20000000000, 0⟩) (⟨19999998000, 0, 0⟩) (⟨0, 2000, 0⟩) rfl
                                                                   let qq172 := Cash.Proof.node qq123 qq29
                                                                   have qq173 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨19999998000, 0, 0⟩ qq115) qq29 (Cash.Proof.leaf ⟨0, 20000000000, 0⟩ qq115) qq123 qq172 qq171
                                                                     (@Cash.Proof.aj ℝ qq6 qq123 qq29)
                                                                   have qq174 := Cash.Proof.left1 _ _ _ _ _ qq173 (@Cash.Proof.aj ℝ qq6 qq105 qq172)
                                                                   let qq175 := Cash.Proof.node qq105 qq172
                                                                   have qq176 := Cash.Proof.right1 _ _ _ _ _ qq174 (@Cash.Proof.aj ℝ qq6 qq168 qq175)
                                                                   have qq177 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 639999936000, 0⟩ Cash.Proof.eps) (Cash.Proof.node qq168 qq175)
                                                                   have qq179 := @Cash.Proof.aLeaf ℝ qq6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 639999936000, 0⟩) (⟨0, 639999935999, 0⟩) rfl
                                                                   have qq180 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 639999935999, 0⟩ Cash.Proof.eps) qq57
                                                                   have qq181 := @Cash.Proof.left0 ℝ _ qq34 qq53 qq168 Cash.Proof.z qq53 qq31 (@Cash.Proof.azl ℝ qq6 qq53)
                                                                   have qq182 := @Cash.Proof.cLeaf ℝ qq6 qq98 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   have qq183 := Cash.Proof.both _ _ _ _ _ _ _ qq182 (@Cash.Proof.right0 ℝ _ qq123 qq29 _ _ qq29 qq121 (@Cash.Proof.azl ℝ qq6 qq29)) (@Cash.Proof.azl ℝ qq6 qq29)
                                                                   have qq184 := Cash.Proof.both _ _ _ _ _ _ _ qq181 qq183 (@Cash.Proof.aj ℝ qq6 qq53 qq29)
                                                                   have qq186 := @Cash.Proof.cLeaf ℝ qq6 Cash.Proof.eps (⟨639999935999, 0, 0⟩) (⟨0, 639999935999, 0⟩) rfl
                                                                   have qq187 := Cash.Proof.right0 _ _ _ _ _ qq186 (@Cash.Proof.azl ℝ qq6 qq57)
                                                                   have qq190 := fun (qq1 : ¬qq2 ≤ qq4) => have qq23 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq22 (Cash.Proof.negLE _ _ _ qq1) :); have qq37 := (fun
                                                                     (qq16 : Cash.L.D qq12 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq12) qq24 qq26 qq30 _ 1 1 7 qq16 (Cash.L.packD _ _ qq17)
                                                                     (Cash.L.packD _ _ qq23) (Cash.L.negD _ _ _ qq33 (@Cash.L.topD ℝ qq6 qq35)) (@Eq.refl Bool true) :); have qq59 := (fun (qq5 : Cash.L.D qq15 2) =>
                                                                     Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq12) qq49 qq51 qq54 _ _ 6 1 (Cash.L.refute _ _ qq37) (@Cash.L.topD ℝ qq6 qq42)
                                                                     (Cash.L.negD _ _ 5 qq48 (Cash.L.packD _ _ qq44)) (@Cash.L.negD ℝ _ qq15 qq57 2 qq56 qq5) (@Eq.refl Bool true) :);
                                                                     have qq60 := (@Cash.L.unpackD ℝ qq6 qq15 Cash.Proof.Kind.ge (Cash.L.refute _ _ qq59) :); have qq167 := (fun (qq165 : Cash.L.D qq35 5) =>
                                                                     Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq12) qq24 qq26 qq30 _ 1 1 6 (@Cash.L.topD ℝ qq6 qq12) (Cash.L.packD _ _ qq17)
                                                                     (Cash.L.packD _ _ qq23) (@Cash.L.negD ℝ _ qq35 _ 5 qq33 qq165) rfl :); have qq169 := (@Cash.L.unpackD ℝ qq6 (Cash.Proof.node qq168 qq29) Cash.Proof.Kind.gt
                                                                     (Cash.L.negD _ _ _ qq33 (Cash.L.refute _ _ qq167)) :); have qq170 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq160 qq161 qq164) qq169
                                                                     (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ qq168 qq29 _ _ _ (@Cash.Proof.aj ℝ _ _ qq29) (@Cash.Proof.aj ℝ _ qq168 _)) (@Cash.Proof.aj ℝ _ _ _)) :);
                                                                     have qq178 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq145 qq170 (Cash.Proof.right1 _ _ _ _ _ qq176 qq177) :);
                                                                     have qq185 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ qq129 qq178 (Cash.Proof.both _ _ _ _ _ _ _ qq179 qq184 qq180) :);
                                                                     have qq188 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq97 qq185 qq187 :);
                                                                     have qq189 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq60 qq188 qq56 :); (Cash.Proof.hfalse qq189 :)
                                                                   exact Classical.byContradiction qq190))).map ?_
  intro V f sub
  choose d u hd g using f
  exact ⟨fun i => d i.1 i.2,
    t.trans (Z := fun i j => (d i j).x) u, fun _ => hd _ _,
    fun w hw prep i => g i.1 w hw X (h w (sub hw) prep i.1) i.2⟩

end Resolution
end OAI.NumberTheory.RankCircuits.Sharp
