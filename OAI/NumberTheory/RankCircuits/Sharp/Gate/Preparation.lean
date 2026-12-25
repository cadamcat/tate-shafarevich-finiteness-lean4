-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Gate.CutWord
public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Binning

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open Stage Real

variable {K : Type} [Field K]

/-- Resolution and grid parameters for the simplex construction. -/
structure Resolution where
  p : ℝ
  big : 32 ≤ p

namespace Resolution

variable (r : Resolution)

/-- Separation margin. -/
def gap := exp (-256*r.p)

/-- Radius for final slot slopes. -/
def radius := exp (10^7 * r.p)

/-- Label accuracy. -/
def eta := exp (-(10^9)*r.p)

lemma gap_pos : 0 < r.gap := exp_pos _
lemma eta_pos : 0 < r.eta := exp_pos _
lemma eta_small : r.eta ≤ r.gap := by (set_option backward.isDefEq.respectTransparency false in
                                       let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                       have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 254)
                                       let q5 := rexp (-256 * r.p)
                                       let q6 := Cash.Proof.pre (log q5) 1 Cash.Proof.eps
                                       let q7 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                                       have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                       let q9 := -10 ^ 9 * r.p
                                       let q10 := rexp q9
                                       let q11 := log q10
                                       let q12 := Cash.Proof.pre q11 1 Cash.Proof.eps
                                       let q13 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
                                       let q14 := Cash.Proof.node q7 q13
                                       have q15 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q5 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q5) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                         (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (-256 * r.p)))
                                       let q16 := Cash.Proof.pre q5 1 Cash.Proof.eps
                                       have q17 := @Cash.Proof.cLeaf ℝ q3 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 q5) q17
                                       let q19 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q10 1 Cash.Proof.eps)
                                       let q20 := Cash.Proof.leaf ⟨0, 1, 0⟩ q16
                                       have q21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q10) q18 (@Cash.Proof.aj ℝ q3 q19 q20)
                                       have q23 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q3 q10) (@Cash.Proof.normAtom ℝ q3 q11)
                                       have q24 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q3 q5) (@Cash.Proof.normAtom ℝ _ _)
                                       have q25 := @Cash.Proof.cLeaf ℝ q3 q16 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q26 := @Cash.Proof.left1 ℝ _ q19 q20 (Cash.Proof.leaf ⟨1, 0, 0⟩ q16) Cash.Proof.z q19 q25 (@Cash.Proof.azr ℝ q3 q19)
                                       have q27 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       let q28 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
                                       have q29 := Cash.Proof.left0 _ _ _ _ _ q27 (@Cash.Proof.azl ℝ q3 q28)
                                       have q30 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q31 := @Cash.Proof.cLeaf ℝ q3 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q32 := Cash.Proof.both _ _ _ _ _ _ _ q30 q31 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                       let q35 := Cash.Proof.leaf ⟨0, 1, 0⟩ q6
                                       have q37 := @Cash.Proof.hpos ℝ q3 (⟨100000000, 0, 69314718⟩) rfl
                                       have q38 := @Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                       have q39 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q40 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                       have q41 := Cash.L.log2Upper _ _ q38 (Cash.Proof.left1 _ _ _ _ _ q39 q40)
                                       have q42 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                       have q43 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                       have q44 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q43 rfl
                                       have q45 := Cash.Proof.mulL _ _ _ _ _ _ q42 q44 (@Cash.Proof.aj ℝ _ _ _)
                                       have q46 := Cash.L.posScaleD _ _ _ 1 q37 q45 (Cash.L.packD _ _ q41)
                                       have q47 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q46
                                       have q48 := @Cash.Proof.hpos ℝ q3 (⟨2218070440173821952, 0, 0⟩) rfl
                                       have q49 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2218070440173821952, 0, 0⟩) (⟨2218070440173821952, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                       have q50 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨2218070440173821952, 0, 0⟩) (⟨0, 3199999180800000000, 0⟩) q43 rfl
                                       have q51 := Cash.Proof.mulL _ _ _ _ _ _ q49 q50 (@Cash.Proof.aj ℝ _ _ _)
                                       have q52 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                       let q53 := Cash.Proof.pre r.p 1 Cash.Proof.eps
                                       have q54 := @Cash.Proof.cLeaf ℝ q3 q53 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q55 := Cash.Proof.both _ _ _ _ _ _ _ q52 q54 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                       have q56 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                       have q57 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 32) q56
                                       let q58 := Cash.Proof.leaf ⟨1, 0, 0⟩ q53
                                       have q59 := @Cash.Proof.ajs ℝ q3 q58 (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                       have q60 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 r.p) q57 q59
                                       have q61 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q60 (big r)
                                       have q62 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                       have q63 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 31⟩) (⟨0, 1, 31⟩) (@Cash.Proof.epsR ℝ q3 q53) rfl
                                       have q64 := Cash.Proof.mulL _ _ _ _ _ _ q62 q63 (@Cash.Proof.aj ℝ _ _ _)
                                       have q65 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 31⟩) rfl) q64 (Cash.L.negD _ _ 5 q55 (Cash.L.packD _ _ q61))
                                       have q66 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q67 := @Cash.Proof.cLeaf ℝ q3 q53 (⟨0, 1, 31⟩) (⟨1, 0, 31⟩) rfl
                                       have q68 := Cash.Proof.both _ _ _ _ _ _ _ q66 q67 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                       have q69 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 31⟩ q53)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q68 q65)
                                       have q70 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨31999991808, 0, 0⟩) (⟨0, 31999991808, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                       have q71 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 31⟩) (⟨31999991808, 0, 0⟩) (⟨999999744, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q53) rfl
                                       have q72 := Cash.Proof.mulL _ _ _ _ _ _ q70 q71 (@Cash.Proof.aj ℝ _ _ _)
                                       have q73 := Cash.Proof.hmul _ _ _ _ _ q69 (@Cash.Proof.hpos ℝ q3 (⟨31999991808, 0, 0⟩) rfl) q72
                                       have q74 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨2218070440173821952, 0, 0⟩) (⟨0, 31999991808, 0⟩) (⟨2218070408173830144, 0, 0⟩) rfl
                                       have q75 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨2218070408173830144, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨999999744, 0, 0⟩ q53)
                                       have q76 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨2218070408173830144, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨999999744, 0, 0⟩ q53)) (Cash.Proof.leaf ⟨0, 3199999180800000000, 0⟩
                                         (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                       have q77 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q74 q75) q76
                                       have q78 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q47 q48 q51) q73 q77
                                       have q79 := @Cash.Proof.hpos ℝ q3 (⟨50000000, 0, 34657358⟩) rfl
                                       have q80 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                       have q81 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                       have q82 := Cash.L.log2Lower _ _ q38 (Cash.Proof.left0 _ _ _ _ _ q80 q81)
                                       have q83 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q84 := Cash.Proof.both _ _ _ _ _ _ _ q80 q83 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                       have q85 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                       have q86 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q43 rfl
                                       have q87 := Cash.Proof.mulL _ _ _ _ _ _ q85 q86 (@Cash.Proof.aj ℝ _ _ _)
                                       have q88 := Cash.L.posScaleD _ _ _ 2 q79 q87 (Cash.L.negD _ _ 1 q84 (Cash.L.packD _ _ q82))
                                       have q89 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                       have q90 := Cash.Proof.both _ _ _ _ _ _ _ q66 q89 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                       have q91 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q90 q88)
                                       have q92 := @Cash.Proof.hpos ℝ q3 (⟨2218070408173830144, 0, 0⟩) rfl
                                       have q93 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2218070408173830144, 0, 0⟩) (⟨0, 2218070408173830144, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                       have q94 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨2218070408173830144, 0, 0⟩) (⟨3199999180800000000, 0, 0⟩) q43 rfl
                                       have q95 := Cash.Proof.mulL _ _ _ _ _ _ q93 q94 (@Cash.Proof.aj ℝ _ _ _)
                                       have q96 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q78 (Cash.Proof.hmul _ _ _ _ _ q91 q92 q95) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _
                                         (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _))
                                       have q97 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨256, 0, 0⟩) (⟨0, 256, 0⟩) rfl
                                       have q98 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 256) q97
                                       have q99 := Cash.Proof.mLeaf _ _ _ (⟨0, 256, 0⟩) (⟨1, 0, 0⟩) (⟨0, 256, 0⟩) (@Cash.Proof.epsL ℝ q3 q53) rfl
                                       have q100 := Cash.Proof.normMul _ _ _ _ _ q98 (@Cash.Proof.normAtom ℝ q3 r.p) q99
                                       have q101 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ _ _) q30
                                       have q102 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 256, 0⟩ q53) q35
                                       have q103 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q100 q101 q102) (And.right (Cash.L.Rules.exp (-256 * r.p)))
                                       have q104 := @Cash.Proof.cLeaf ℝ q3 q53 (⟨0, 256, 0⟩) (⟨256, 0, 0⟩) rfl
                                       have q105 := Cash.Proof.both _ _ _ _ _ _ _ q104 q27 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                       have q106 := Cash.Proof.mLeaf _ _ _ (⟨256, 0, 0⟩) (⟨1, 0, 255⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q53) rfl
                                       have q107 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 255⟩) (⟨1, 0, 255⟩) (@Cash.Proof.epsR ℝ q3 q6) rfl
                                       have q108 := Cash.Proof.mulL _ _ _ _ _ _ q106 q107 (@Cash.Proof.aj ℝ _ q58 _)
                                       have q109 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 255⟩) rfl) q108 (Cash.L.negD _ _ 4 q105 (Cash.L.packD _ _ q103))
                                       have q110 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node q58 (Cash.Proof.leaf ⟨1, 0, 255⟩ q6)) Cash.Proof.Kind.eq q109
                                       have q111 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨256, 0, 0⟩) (⟨256, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q53) rfl
                                       have q112 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 255⟩) (⟨256, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q6) rfl
                                       have q113 := Cash.Proof.mulL _ _ _ _ _ _ q111 q112 (@Cash.Proof.aj ℝ _ _ q7)
                                       have q114 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q3 10)
                                       have q115 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                       have q116 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                       have q117 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q114 q115) q116
                                       have q118 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨10000, 0, 0⟩) (⟨100000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                       have q119 := Cash.Proof.mLeaf _ _ _ (⟨100000000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                       have q120 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q117 q118) (@Cash.Proof.normNat ℝ q3 10) q119
                                       have q121 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1000000000, 0, 0⟩) (⟨0, 1000000000, 0⟩) rfl
                                       have q122 := Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1000000000, 0⟩) (@Cash.Proof.epsL ℝ q3 q53) rfl
                                       have q123 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q120 q121) (@Cash.Proof.normAtom ℝ q3 r.p) q122
                                       have q124 := @Cash.Proof.cLeaf ℝ q3 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q125 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 q11) q124
                                       have q126 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1000000000, 0⟩ q53) q13
                                       have q127 := @And.right (0 < q10) (q11 = q9) (Cash.L.Rules.exp q9)
                                       have q128 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q123 q125 q126) q127
                                       have q129 := @Cash.Proof.cLeaf ℝ q3 q53 (⟨0, 1000000000, 0⟩) (⟨1000000000, 0, 0⟩) rfl
                                       have q130 := Cash.Proof.both _ _ _ _ _ _ _ q129 q31 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                       have q131 := Cash.Proof.mLeaf _ _ _ (⟨1000000000, 0, 0⟩) (⟨1, 0, 999999999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q53) rfl
                                       have q132 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999⟩) (⟨1, 0, 999999999⟩) (@Cash.Proof.epsR ℝ q3 q12) rfl
                                       have q133 := Cash.Proof.mulL _ _ _ _ _ _ q131 q132 (@Cash.Proof.aj ℝ _ q58 _)
                                       have q134 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 999999999⟩) rfl) q133 (Cash.L.negD _ _ 4 q130 (Cash.L.packD _ _ q128))
                                       have q135 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node q58 (Cash.Proof.leaf ⟨1, 0, 999999999⟩ q12)) Cash.Proof.Kind.eq q134
                                       have q136 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1000000000, 0⟩) (⟨0, 1000000000, 0⟩) (@Cash.Proof.epsR ℝ q3 q53) rfl
                                       have q137 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999999⟩) (⟨0, 1000000000, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q12) rfl
                                       have q138 := Cash.Proof.heqMul _ _ _ q135 (Cash.Proof.mulL _ _ _ _ _ _ q136 q137 q126)
                                       have q139 := @Cash.Proof.aLeaf ℝ q3 q53 (⟨256, 0, 0⟩) (⟨0, 1000000000, 0⟩) (⟨0, 999999744, 0⟩) rfl
                                       have q140 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 999999744, 0⟩ q53) q14
                                       have q141 := Cash.Proof.both _ _ _ _ _ _ _ q139 (@Cash.Proof.aj ℝ q3 q7 q13) q140
                                       have q142 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q110 q113) q138 q141
                                       have q143 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q96 q142 (@Cash.Proof.right0 ℝ _ _ q14 _ _ q14 (@Cash.Proof.cLeaf ℝ _ q53 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ q14))
                                       have q144 := Cash.Proof.both _ _ _ _ _ _ _ q27 q124 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                       have q146 := fun (q1 : ¬eta r ≤ gap r) => have q22 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q21 (Cash.Proof.negLE _ _ _ q1) :); have q34 := (fun (q2 : Cash.L.D q14 5) =>
                                         Cash.L.OrderBox.conflict _ _ _ _ _ _ q23 q24 q26 q29 _ 1 1 6 (@Cash.L.topD ℝ q3 q19) (Cash.L.packD _ _ q15) (Cash.L.packD _ _ q22) (Cash.L.negD _ _ _ q32 q2) (@Eq.refl Bool true) :);
                                         have q36 := (@Cash.L.unpackD ℝ q3 (Cash.Proof.node q35 q28) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q32 (Cash.L.refute _ _ q34)) :);
                                         have q145 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q36 q143 q144 :); (Cash.Proof.hfalse q145 :)
                                       exact Classical.byContradiction q146)
lemma gap_le : r.gap ≤ 1 := by (set_option backward.isDefEq.respectTransparency false in
                                let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                let q3 := Cash.Proof.pre r.p 1 Cash.Proof.eps
                                have q4 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨256, 0, 0⟩) (⟨0, 256, 0⟩) (@Cash.Proof.epsR ℝ q2 q3) rfl
                                have q5 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                let q7 := Cash.Proof.leaf ⟨1, 0, 0⟩ q3
                                have q8 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                have q9 := @Cash.Proof.aLeaf ℝ q2 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                                have q10 := Cash.L.assemble _ _ _ _ _ _ (@Cash.L.assemble ℝ _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkAtom ℝ _ _ _) (@Cash.Proof.hpos ℝ _ _ rfl) (@Cash.Proof.hpos ℝ _ _ rfl)
                                  (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.epsL ℝ _ _) rfl) (@Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) (@Cash.L.assemble ℝ _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkAtom ℝ _ _ _)
                                  (@Cash.Proof.hpos ℝ _ _ rfl) (@Cash.Proof.hpos ℝ _ _ rfl) (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.epsL ℝ _ _) rfl) (@Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) (@Cash.Proof.hpos ℝ q2 (⟨4, 0, 0⟩) rfl)
                                  (@Cash.Proof.hpos ℝ q2 (⟨4, 0, 0⟩) rfl) q8 q9
                                have q11 := @Cash.L.linkAtom ℝ q2 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                have q12 := Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨2, 0, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                have q13 := @Cash.Proof.aLeaf ℝ q2 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) rfl
                                have q14 := Cash.L.assemble _ _ _ _ _ _ q10 q11 (@Cash.Proof.hpos ℝ q2 (⟨16, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl) q12 q13
                                have q15 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                have q16 := Cash.Proof.left0 _ _ _ _ _ q15 (@Cash.Proof.azl ℝ q2 q7)
                                have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                have q18 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl)
                                have q19 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q2 (⟨32, 0, 0⟩) rfl) q17 q18
                                have q20 := Cash.Proof.both _ _ _ _ _ _ _ q15 q5 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                have q21 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                have q22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q2 32) q21
                                have q23 := @Cash.Proof.ajs ℝ q2 q7 (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 r.p) q22 q23
                                have q25 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q24 (big r)
                                have q26 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                have q27 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 31⟩) (⟨0, 1, 31⟩) (@Cash.Proof.epsR ℝ q2 q3) rfl
                                have q28 := Cash.Proof.mulL _ _ _ _ _ _ q26 q27 (@Cash.Proof.aj ℝ _ _ _)
                                have q29 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 31⟩) rfl) q28 (Cash.L.negD _ _ 5 q20 (Cash.L.packD _ _ q25))
                                have q30 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q31 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨0, 1, 31⟩) (⟨1, 0, 31⟩) rfl
                                have q32 := Cash.Proof.both _ _ _ _ _ _ _ q30 q31 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                have q33 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 31⟩) (⟨32, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q3) rfl
                                have q35 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps) q7
                                have q36 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q2 (⟨32, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q33 q34 q35) (Cash.L.negD _ _ _ q32 q29)
                                have q37 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                have q38 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨5, 0, 0⟩) (⟨0, 5, 0⟩) q37 rfl
                                let q39 := Cash.Proof.pre (Cash.L.Lg q7) 1 Cash.Proof.eps
                                have q40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 4⟩) (⟨5, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q39) (@Eq.refl Bool true)
                                have q41 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 5, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q39)
                                have q42 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q43 := @Cash.Proof.cLeaf ℝ q2 q39 (⟨0, 1, 4⟩) (⟨1, 0, 4⟩) rfl
                                let q44 := Cash.Proof.leaf ⟨0, 1, 4⟩ q39
                                have q45 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q44 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg
                                  (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 4⟩ q39) Cash.Proof.z Cash.Proof.z Cash.Proof.z q42 q43 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                have q46 := @Cash.L.topD ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q44)
                                have q47 := Cash.L.posScaleD _ _ _ 7 (@Cash.Proof.hpos ℝ q2 (⟨5, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q38 q40 q41) (Cash.L.negD _ _ _ q45 q46)
                                have q49 := fun (q6 : Cash.L.D q7 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q2 Cash.L.Rules.realLaw q7) q14 q16 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                  (@Cash.Proof.azl ℝ _ _)) _ _ _ _ q6 q19 q36 q47 rfl
                                have q50 := Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q2 (⟨256, 0, 0⟩) rfl) q4 (Cash.L.negD _ _ _ q5 (Cash.L.refute _ _ q49))
                                have q52 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 254)
                                let q53 := rexp (-256 * r.p)
                                let q54 := Cash.Proof.pre (log q53) 1 Cash.Proof.eps
                                let q55 := Cash.Proof.leaf ⟨1, 0, 0⟩ q54
                                have q56 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q30
                                have q57 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 q53) q56 (@Cash.Proof.ajs ℝ _ _ _)
                                have q59 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                let q60 := Cash.Proof.pre q53 1 Cash.Proof.eps
                                have q61 := @Cash.Proof.cLeaf ℝ q2 q60 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q62 := Cash.Proof.both _ _ _ _ _ _ _ q59 q61 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                have q63 := @Cash.Proof.cLeaf ℝ q2 q60 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                let q64 := Cash.Proof.leaf ⟨1, 0, 0⟩ q60
                                have q65 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q60) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q64 Cash.Proof.z Cash.Proof.z Cash.Proof.z q30 q63
                                  (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                have q67 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q2 q53) (@Cash.Proof.normAtom ℝ _ _)
                                have q68 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q64 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) Cash.Proof.z q64 q59 (@Cash.Proof.azl ℝ q2 q64)
                                have q71 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨256, 0, 0⟩) (⟨0, 256, 0⟩) rfl
                                have q72 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q2 256) q71
                                have q73 := Cash.Proof.mLeaf _ _ _ (⟨0, 256, 0⟩) (⟨1, 0, 0⟩) (⟨0, 256, 0⟩) (@Cash.Proof.epsL ℝ q2 q3) rfl
                                have q74 := Cash.Proof.normMul _ _ _ _ _ q72 (@Cash.Proof.normAtom ℝ q2 r.p) q73
                                have q75 := @Cash.Proof.cLeaf ℝ q2 q54 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q76 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (log q53)) q75
                                let q77 := Cash.Proof.leaf ⟨0, 256, 0⟩ q3
                                let q78 := Cash.Proof.leaf ⟨0, 1, 0⟩ q54
                                have q79 := Cash.Proof.normSub _ _ _ _ _ q74 q76 (@Cash.Proof.ajs ℝ q2 q77 q78)
                                have q80 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q79 (And.right (Cash.L.Rules.exp (-256 * r.p)))
                                have q81 := @Cash.Proof.cLeaf ℝ q2 q54 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q82 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨0, 256, 0⟩) (⟨256, 0, 0⟩) rfl
                                have q83 := @Cash.Proof.both ℝ _ q78 q77 q55 (Cash.Proof.leaf ⟨256, 0, 0⟩ q3) Cash.Proof.z Cash.Proof.z Cash.Proof.z q81 q82 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                have q84 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨256, 0, 0⟩) (⟨0, 256, 0⟩) rfl
                                have q85 := Cash.Proof.both _ _ _ _ _ _ _ q75 q84 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                have q86 := Cash.L.negD _ _ 4 q85 (Cash.L.negD _ _ 4 q83 (Cash.L.packD _ _ q80))
                                have q87 := @Cash.Proof.left0 ℝ _ q78 q77 q55 Cash.Proof.z q77 q81 (@Cash.Proof.azl ℝ q2 q77)
                                let q88 := Cash.Proof.pre (Cash.L.Lg q55) 1 Cash.Proof.eps
                                have q89 := @Cash.Proof.cLeaf ℝ q2 q88 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                let q90 := Cash.Proof.pre (Cash.L.Lg q77) 1 Cash.Proof.eps
                                let q91 := Cash.Proof.leaf ⟨1, 0, 0⟩ q90
                                have q92 := Cash.Proof.left0 _ _ _ _ _ q89 (@Cash.Proof.azl ℝ q2 q91)
                                have q93 := @Cash.Proof.cLeaf ℝ q2 q88 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q94 := @Cash.Proof.cLeaf ℝ q2 q90 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                let q95 := Cash.Proof.leaf ⟨1, 0, 0⟩ q88
                                let q96 := Cash.Proof.leaf ⟨0, 1, 0⟩ q90
                                have q97 := @Cash.Proof.both ℝ _ q95 q96 (Cash.Proof.leaf ⟨0, 1, 0⟩ q88) q91 Cash.Proof.z Cash.Proof.z Cash.Proof.z q93 q94 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                have q98 := Cash.L.negD _ _ _ q97 (@Cash.L.topD ℝ q2 (Cash.Proof.node q95 q96))
                                have q100 := fun (q1 : ¬gap r ≤ 1) => have q58 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q57 (Cash.Proof.negLE _ _ _ q1) :); have q66 := (Cash.L.negD _ _ 2 q65 (Cash.L.negD _ _ 1 q62
                                  (Cash.L.packD _ _ q58)) :); have q70 := (fun (q51 : Cash.L.D q55 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q67 (@Cash.L.linkOne ℝ q2 Cash.L.Rules.realLaw) q68 (@Cash.Proof.azr ℝ q2 q55) _ 1 1 _
                                  (@Cash.L.topD ℝ q2 q64) q18 q66 q51 (@Eq.refl Bool true) :);
                                  (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q2 Cash.L.Rules.realLaw q77) (@Cash.L.linkAtom ℝ q2 Cash.L.Rules.realLaw q55) q87 q92 _ _ 4 7 q50 (Cash.L.refute _ _ q70) q86 q98
                                     (@Eq.refl Bool true) :)
                                exact Classical.byContradiction q100)
lemma radius_big : 100 ≤ r.radius := by (set_option backward.isDefEq.respectTransparency false in
                                         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
                                         let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                         have q4 := @Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)
                                         have q5 := @Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                         have q6 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                         have q7 := Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 0⟩) (⟨1, 0, 0⟩) (⟨83333, 0, 0⟩) q6 rfl
                                         have q8 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                         have q9 := Cash.Proof.mLeaf _ _ _ (⟨193494, 0, 0⟩) (⟨1, 0, 0⟩) (⟨193494, 0, 0⟩) q8 rfl
                                         have q10 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 83333, 0⟩) (⟨83333, 0, 0⟩) rfl
                                         have q11 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨193494, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                         have q12 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q4 q5 (@Cash.Proof.hpos ℝ q3 (⟨5, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) q7 q9 (Cash.Proof.left1 _ _ _ _ _ q10 q11) (@Eq.refl Bool true)
                                         have q13 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                         have q14 := Cash.Proof.mLeaf _ _ _ (⟨193494, 0, 0⟩) (⟨1, 0, 193493⟩) (⟨1, 0, 0⟩) q13 rfl
                                         have q15 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                         have q16 := Cash.Proof.mLeaf _ _ _ (⟨0, 83333, 0⟩) (⟨1, 0, 193493⟩) (⟨0, 83333, 193493⟩) q15 rfl
                                         have q17 := Cash.Proof.mulL _ _ _ _ _ _ q14 q16 (@Cash.Proof.aj ℝ _ _ _)
                                         have q18 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 193493⟩) rfl) q17 (Cash.L.packD _ _ q12)
                                         have q19 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                           ⟨0, 83333, 193493⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q18
                                         have q20 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q3 10)
                                         have q21 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                         have q22 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                         have q23 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q20 q21) (@Cash.Proof.normNat ℝ q3 10) q22
                                         have q24 := Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                         have q25 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                         have q26 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q23 q24) (@Cash.Proof.normNat ℝ q3 10) q25
                                         let q27 := Cash.Proof.pre r.p 1 Cash.Proof.eps
                                         have q28 := Cash.Proof.mLeaf _ _ _ (⟨10000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q27) rfl
                                         have q29 := Cash.Proof.normMul _ _ _ _ _ q26 (@Cash.Proof.normAtom ℝ q3 r.p) q28
                                         have q30 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                         have q31 := @Cash.Proof.normAtom ℝ q3 (log (rexp (10 ^ 7 * r.p)))
                                         let q32 := Cash.Proof.pre (log (rexp (10 ^ 7 * r.p))) 1 Cash.Proof.eps
                                         have q33 := @Cash.Proof.cLeaf ℝ q3 q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q34 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨10000000, 0, 0⟩ q27) (Cash.Proof.leaf ⟨0, 1, 0⟩ q32)
                                         have q35 := Cash.Proof.normSub _ _ _ _ _ q29 (Cash.Proof.normNeg _ _ _ q31 q33) q34
                                         have q36 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q35 (And.right (Cash.L.Rules.exp (10 ^ 7 * r.p)))
                                         have q37 := @Cash.Proof.cLeaf ℝ q3 q32 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q38 := @Cash.Proof.cLeaf ℝ q3 q27 (⟨10000000, 0, 0⟩) (⟨0, 10000000, 0⟩) rfl
                                         have q39 := Cash.Proof.both _ _ _ _ _ _ _ q37 q38 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                         let q40 := Cash.Proof.leaf ⟨1, 0, 0⟩ q32
                                         have q41 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node q40 (Cash.Proof.leaf ⟨0, 10000000, 0⟩ q27)) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q39 (Cash.L.packD _ _ q36))
                                         have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨83333, 0, 386987⟩) (⟨83333, 0, 386987⟩) (@Cash.Proof.epsR ℝ q3 q32) rfl
                                         have q43 := Cash.Proof.mLeaf _ _ _ (⟨0, 10000000, 0⟩) (⟨83333, 0, 386987⟩) (⟨0, 208332500000, 96746⟩) (@Cash.Proof.epsR ℝ q3 q27) rfl
                                         have q44 := Cash.Proof.mulL _ _ _ _ _ _ q42 q43 (@Cash.Proof.aj ℝ _ _ _)
                                         have q45 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                         have q46 := @Cash.Proof.cLeaf ℝ q3 q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q47 := Cash.Proof.both _ _ _ _ _ _ _ q45 q46 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                         have q48 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                         have q49 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 32) q48
                                         have q50 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q27) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                         have q51 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 r.p) q49 q50
                                         have q52 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q51 (big r)
                                         have q53 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                         have q54 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 31⟩) (⟨0, 1, 31⟩) (@Cash.Proof.epsR ℝ q3 q27) rfl
                                         have q55 := Cash.Proof.mulL _ _ _ _ _ _ q53 q54 (@Cash.Proof.aj ℝ _ _ _)
                                         have q56 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 31⟩) rfl) q55 (Cash.L.negD _ _ 5 q47 (Cash.L.packD _ _ q52))
                                         have q57 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q58 := @Cash.Proof.cLeaf ℝ q3 q27 (⟨0, 1, 31⟩) (⟨1, 0, 31⟩) rfl
                                         have q59 := Cash.Proof.both _ _ _ _ _ _ _ q57 q58 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                         have q60 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 31⟩ q27)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q59 q56)
                                         have q61 := @Cash.Proof.hpos ℝ q3 (⟨6666640000000, 0, 96746⟩) rfl
                                         have q62 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨6666640000000, 0, 96746⟩) (⟨0, 6666640000000, 96746⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                         have q63 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 31⟩) (⟨6666640000000, 0, 96746⟩) (⟨208332500000, 0, 96746⟩) (@Cash.Proof.epsR ℝ q3 q27) rfl
                                         have q64 := Cash.Proof.mulL _ _ _ _ _ _ q62 q63 (@Cash.Proof.aj ℝ _ _ _)
                                         have q65 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.Proof.heqMul _ _ _ q41 q44) (Cash.Proof.hmul _ _ _ _ _ q60 q61 q64) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _)
                                           (@Cash.Proof.cLeaf ℝ _ q27 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _))
                                         have q66 := @Cash.Proof.hpos ℝ q3 (⟨100000000, 0, 69314718⟩) rfl
                                         have q67 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q68 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                         have q69 := Cash.L.log2Upper _ _ q5 (Cash.Proof.left1 _ _ _ _ _ q67 q68)
                                         have q70 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                         have q71 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q13 rfl
                                         have q72 := Cash.Proof.mulL _ _ _ _ _ _ q70 q71 (@Cash.Proof.aj ℝ _ _ _)
                                         have q73 := Cash.L.posScaleD _ _ _ 1 q66 q72 (Cash.L.packD _ _ q69)
                                         have q74 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q73
                                         have q75 := @Cash.Proof.hpos ℝ q3 (⟨46209627162404159060670994933, 0, 9674699999999⟩) rfl
                                         have q76 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨46209627162404159060670994933, 0, 9674699999999⟩) (⟨46209627162404159060670994933, 0, 9674699999999⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                         have q77 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨46209627162404159060670994933, 0, 9674699999999⟩) (⟨0, 666663990405907280107, 96746⟩) q13 rfl
                                         have q78 := Cash.Proof.mulL _ _ _ _ _ _ q76 q77 (@Cash.Proof.aj ℝ _ _ _)
                                         have q79 := @Cash.Proof.hpos ℝ q3 (⟨50000000, 0, 34657358⟩) rfl
                                         have q80 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                         have q81 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                         have q82 := Cash.L.log2Lower _ _ q5 (Cash.Proof.left0 _ _ _ _ _ q80 q81)
                                         have q83 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q84 := Cash.Proof.both _ _ _ _ _ _ _ q80 q83 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                         have q85 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                         have q86 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q13 rfl
                                         have q87 := Cash.Proof.mulL _ _ _ _ _ _ q85 q86 (@Cash.Proof.aj ℝ _ _ _)
                                         have q88 := Cash.L.posScaleD _ _ _ 2 q79 q87 (Cash.L.negD _ _ 1 q84 (Cash.L.packD _ _ q82))
                                         have q89 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                         have q90 := Cash.Proof.both _ _ _ _ _ _ _ q57 q89 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                         have q91 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q90 q88)
                                         have q92 := @Cash.Proof.hpos ℝ q3 (⟨2200458404559055193365285473, 0, 460699999999⟩) rfl
                                         have q93 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2200458404559055193365285473, 0, 460699999999⟩) (⟨0, 2200458404559055193365285473, 460699999999⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                         have q94 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨2200458404559055193365285473, 0, 460699999999⟩) (⟨63491808610086394447, 0, 9213⟩) q13 rfl
                                         have q95 := Cash.Proof.mulL _ _ _ _ _ _ q93 q94 (@Cash.Proof.aj ℝ _ _ _)
                                         have q97 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                           (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (10 ^ 7 * r.p)))
                                         have q98 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                         have q99 := @Cash.L.topD ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                         have q100 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨100, 0, 0⟩) rfl) q98 q99
                                         have q101 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (rexp (10 ^ 7 * r.p)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q102 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (rexp (10 ^ 7 * r.p))) q101
                                         have q103 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨100, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (rexp (10 ^ 7 * r.p)) 1 Cash.Proof.eps))
                                         have q104 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 100) q102 q103
                                         have q106 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                         have q107 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (rexp (10 ^ 7 * r.p)) 1 Cash.Proof.eps)
                                         have q108 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 99⟩) (⟨0, 1, 99⟩) q107 (@Eq.refl Bool true)
                                         have q109 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 99⟩ (Cash.Proof.pre (rexp (10 ^ 7 * r.p)) 1 Cash.Proof.eps))
                                         have q111 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (rexp (10 ^ 7 * r.p)) 1 Cash.Proof.eps) (⟨0, 1, 99⟩) (⟨1, 0, 99⟩) rfl
                                         have q112 := Cash.Proof.both _ _ _ _ _ _ _ q57 q111 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                         have q113 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100, 0, 0⟩) (⟨0, 100, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                         have q114 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 99⟩) (⟨100, 0, 0⟩) (⟨1, 0, 0⟩) q107 rfl
                                         have q115 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 100, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp (10 ^ 7 * r.p)) 1 Cash.Proof.eps))
                                         have q117 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q3 (rexp (10 ^ 7 * r.p))) q31
                                         have q118 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨25, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                         have q119 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                         have q120 := @Cash.Proof.aLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q121 := Cash.L.assemble _ _ _ _ _ _ q5 q5 (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) q119 q120
                                         have q122 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (⟨25, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                         have q123 := @Cash.Proof.aLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q124 := Cash.L.assemble _ _ _ _ _ _ q4 q4 (@Cash.Proof.hpos ℝ q3 (⟨5, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨5, 0, 0⟩) rfl) q122 q123
                                         have q125 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre
                                           (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                         have q126 := Cash.L.assemble _ _ _ _ _ _ q121 q124 (@Cash.Proof.hpos ℝ q3 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨25, 0, 0⟩) rfl) q118 q125
                                         have q127 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 100, 0⟩) (⟨100, 0, 0⟩) rfl
                                         have q128 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp (10 ^ 7 * r.p)) 1 Cash.Proof.eps))
                                         have q129 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q130 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q131 := Cash.Proof.both _ _ _ _ _ _ _ q129 q130 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                         have q132 := Cash.Proof.left1 _ _ _ _ _ q131 (@Cash.Proof.azr ℝ q3 q40)
                                         have q135 := Cash.Proof.both _ _ _ _ _ _ _ q33 q131 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                         have q137 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨83333, 0, 386987⟩) (⟨0, 83333, 386987⟩) (@Cash.Proof.epsR ℝ q3 q32) rfl
                                         have q138 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨83333, 0, 386987⟩) (⟨83333, 0, 193493⟩) q13 rfl
                                         have q139 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨83333, 0, 386987⟩) (⟨83333, 0, 193493⟩) q15 rfl
                                         have q140 := Cash.Proof.mulL _ _ _ _ _ _ q138 q139 (@Cash.Proof.aj ℝ _ _ _)
                                         have q141 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 83333, 386987⟩ q32) (Cash.Proof.node (Cash.Proof.leaf ⟨83333, 0, 193493⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨83333, 0, 193493⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                         have q143 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 2200458404559055193365285473, 460699999999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 83333, 386987⟩ q32)
                                         have q144 := @Cash.Proof.aLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨63491808610086394447, 0, 9213⟩) (⟨83333, 0, 193493⟩)
                                           (⟨666663990405907183360, 0, 96746⟩) rfl
                                         have q145 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨666663990405907183360, 0, 96746⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                           ⟨83333, 0, 193493⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                         have q146 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2200458404559055193365285473, 460699999999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 83333, 386987⟩ q32)) (Cash.Proof.node
                                           (Cash.Proof.leaf ⟨666663990405907183360, 0, 96746⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨83333, 0, 193493⟩ (Cash.Proof.pre
                                           (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                         have q147 := Cash.Proof.both _ _ _ _ _ _ _ q143 (Cash.Proof.right0 _ _ _ _ _ q144 q145) q146
                                         have q149 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨46209627162404159060670994933, 0, 9674699999999⟩) (⟨0, 2200458404559055193365285473, 460699999999⟩) (⟨6666640000000, 0, 96746⟩) rfl
                                         have q150 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨6666640000000, 0, 96746⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 83333, 386987⟩ q32)
                                         have q151 := @Cash.Proof.aLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 666663990405907280107, 96746⟩) (⟨666663990405907183360, 0, 96746⟩)
                                           (⟨0, 1, 0⟩) rfl
                                         have q152 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨83333, 0, 193493⟩
                                           (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                         have q153 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨6666640000000, 0, 96746⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 83333, 386987⟩ q32)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩
                                           (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨83333, 0, 193493⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                           ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                         have q154 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q149 q150) (Cash.Proof.right0 _ _ _ _ _ q151 q152) q153
                                         have q158 := fun (q1 : ¬100 ≤ radius r) => have q105 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q104 (Cash.Proof.negLE _ _ _ q1) :); have q110 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q3
                                           (⟨1, 0, 99⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q106 q108 q109) (Cash.L.packD _ _ q105) :); have q116 := (Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q3 (⟨100, 0, 0⟩) rfl)
                                           (Cash.Proof.mulL _ _ _ _ _ _ q113 q114 q115) (Cash.L.negD _ _ _ q112 q110) :); have q134 := (fun (q96 : Cash.L.D (Cash.Proof.node q40 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre
                                           (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                           ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))) 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q117 q126 (Cash.Proof.left0 _ _ _ _ _ q127 q128) q132 1 _ _ _ (Cash.L.packD _ _ q97) q100 q116 q96
                                           (@Eq.refl Bool true) :); have q136 := (@Cash.L.unpackD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q32) (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))) Cash.Proof.Kind.gt
                                           (Cash.L.negD _ _ _ q135 (Cash.L.refute _ _ q134)) :); have q142 := (Cash.Proof.hmul _ _ _ _ _ q136 (@Cash.Proof.hpos ℝ q3 (⟨83333, 0, 386987⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q137 q140 q141) :);
                                           have q148 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q91 q92 q95) q142 q147 :);
                                           have q155 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q74 q75 q78) q148 q154 :);
                                           have q156 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q65 q155 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _
                                           (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q32 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (@Cash.Proof.azl ℝ _ _)) :);
                                           have q157 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q19 q156 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q83 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :);
                                           (Cash.Proof.hfalse q157 :)
                                         exact Classical.byContradiction q158)

def coarse : Mesh := ⟨r.gap, exp (256*r.p), r.gap_pos, by (set_option backward.isDefEq.respectTransparency false in
                                                           have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 254)
                                                           let q3 := 256 * r.p
                                                           let q4 := rexp q3
                                                           let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                           let q7 := Cash.Proof.pre (log q4) 1 Cash.Proof.eps
                                                           let q8 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                                                           let q9 := rexp (-256 * r.p)
                                                           let q10 := Cash.Proof.pre (log q9) 1 Cash.Proof.eps
                                                           let q11 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
                                                           let q12 := Cash.Proof.node q8 q11
                                                           have q13 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q4) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                             (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp q3))
                                                           let q14 := Cash.Proof.pre q4 1 Cash.Proof.eps
                                                           have q15 := @Cash.Proof.cLeaf ℝ q6 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q15
                                                           let q17 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q9 1 Cash.Proof.eps)
                                                           have q18 := @Cash.Proof.aj ℝ q6 q17 (Cash.Proof.leaf ⟨0, 1, 0⟩ q14)
                                                           have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q9) q16 q18
                                                           have q21 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q6 q9) (@Cash.Proof.normAtom ℝ _ _)
                                                           have q22 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) (@Cash.Proof.normAtom ℝ q6 (log q4))
                                                           have q23 := @Cash.Proof.cLeaf ℝ q6 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                           have q24 := @Cash.Proof.left1 ℝ _ q17 (Cash.Proof.leaf ⟨0, 1, 0⟩ q14) (Cash.Proof.leaf ⟨1, 0, 0⟩ q14) Cash.Proof.z q17 q23 (@Cash.Proof.azr ℝ q6 q17)
                                                           have q25 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                           let q26 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
                                                           have q27 := Cash.Proof.left0 _ _ _ _ _ q25 (@Cash.Proof.azl ℝ q6 q26)
                                                           have q28 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have q29 := @Cash.Proof.cLeaf ℝ q6 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                           have q30 := Cash.Proof.both _ _ _ _ _ _ _ q28 q29 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                           let q33 := Cash.Proof.leaf ⟨0, 1, 0⟩ q7
                                                           have q35 := @Cash.Proof.hpos ℝ q6 (⟨100000000, 0, 69314718⟩) rfl
                                                           have q36 := @Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                           have q37 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                           have q38 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                                           have q39 := Cash.L.log2Upper _ _ q36 (Cash.Proof.left1 _ _ _ _ _ q37 q38)
                                                           have q40 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                                           have q41 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                           have q42 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q41 rfl
                                                           have q43 := Cash.Proof.mulL _ _ _ _ _ _ q40 q42 (@Cash.Proof.aj ℝ _ _ _)
                                                           have q44 := Cash.L.posScaleD _ _ _ 1 q35 q43 (Cash.L.packD _ _ q39)
                                                           have q45 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                             ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q44
                                                           have q46 := @Cash.Proof.hpos ℝ q6 (⟨1135652356096, 0, 0⟩) rfl
                                                           have q47 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1135652356096, 0, 0⟩) (⟨1135652356096, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                                           have q48 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨1135652356096, 0, 0⟩) (⟨0, 1638400000000, 0⟩) q41 rfl
                                                           have q49 := Cash.Proof.mulL _ _ _ _ _ _ q47 q48 (@Cash.Proof.aj ℝ _ _ _)
                                                           have q50 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                                           let q51 := Cash.Proof.pre r.p 1 Cash.Proof.eps
                                                           have q52 := @Cash.Proof.cLeaf ℝ q6 q51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have q53 := Cash.Proof.both _ _ _ _ _ _ _ q50 q52 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                           have q54 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                                           have q55 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q6 32) q54
                                                           let q56 := Cash.Proof.leaf ⟨1, 0, 0⟩ q51
                                                           have q57 := @Cash.Proof.ajs ℝ q6 q56 (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                                           have q58 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 r.p) q55 q57
                                                           have q59 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q58 (big r)
                                                           have q60 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                                           have q61 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 31⟩) (⟨0, 1, 31⟩) (@Cash.Proof.epsR ℝ q6 q51) rfl
                                                           have q62 := Cash.Proof.mulL _ _ _ _ _ _ q60 q61 (@Cash.Proof.aj ℝ _ _ _)
                                                           have q63 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 31⟩) rfl) q62 (Cash.L.negD _ _ 5 q53 (Cash.L.packD _ _ q59))
                                                           have q64 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have q65 := @Cash.Proof.cLeaf ℝ q6 q51 (⟨0, 1, 31⟩) (⟨1, 0, 31⟩) rfl
                                                           have q66 := Cash.Proof.both _ _ _ _ _ _ _ q64 q65 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                           have q67 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 31⟩ q51)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q66 q63)
                                                           have q68 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨16384, 0, 0⟩) (⟨0, 16384, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                                           have q69 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 31⟩) (⟨16384, 0, 0⟩) (⟨512, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q51) rfl
                                                           have q70 := Cash.Proof.mulL _ _ _ _ _ _ q68 q69 (@Cash.Proof.aj ℝ _ _ _)
                                                           have q71 := Cash.Proof.hmul _ _ _ _ _ q67 (@Cash.Proof.hpos ℝ q6 (⟨16384, 0, 0⟩) rfl) q70
                                                           have q72 := @Cash.Proof.aLeaf ℝ q6 Cash.Proof.eps (⟨1135652356096, 0, 0⟩) (⟨0, 16384, 0⟩) (⟨1135652339712, 0, 0⟩) rfl
                                                           have q73 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1135652339712, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨512, 0, 0⟩ q51)
                                                           have q74 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1135652339712, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨512, 0, 0⟩ q51)) (Cash.Proof.leaf ⟨0, 1638400000000, 0⟩
                                                             (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                           have q75 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q72 q73) q74
                                                           have q76 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q45 q46 q49) q71 q75
                                                           have q77 := @Cash.Proof.hpos ℝ q6 (⟨50000000, 0, 34657358⟩) rfl
                                                           have q78 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                                           have q79 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                           have q80 := Cash.L.log2Lower _ _ q36 (Cash.Proof.left0 _ _ _ _ _ q78 q79)
                                                           have q81 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have q82 := Cash.Proof.both _ _ _ _ _ _ _ q78 q81 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                           have q83 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                                           have q84 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q41 rfl
                                                           have q85 := Cash.Proof.mulL _ _ _ _ _ _ q83 q84 (@Cash.Proof.aj ℝ _ _ _)
                                                           have q86 := Cash.L.posScaleD _ _ _ 2 q77 q85 (Cash.L.negD _ _ 1 q82 (Cash.L.packD _ _ q80))
                                                           have q87 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                                           have q88 := Cash.Proof.both _ _ _ _ _ _ _ q64 q87 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                           have q89 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                             ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q88 q86)
                                                           have q90 := @Cash.Proof.hpos ℝ q6 (⟨1135652339712, 0, 0⟩) rfl
                                                           have q91 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1135652339712, 0, 0⟩) (⟨0, 1135652339712, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                                           have q92 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨1135652339712, 0, 0⟩) (⟨1638400000000, 0, 0⟩) q41 rfl
                                                           have q93 := Cash.Proof.mulL _ _ _ _ _ _ q91 q92 (@Cash.Proof.aj ℝ _ _ _)
                                                           have q94 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q76 (Cash.Proof.hmul _ _ _ _ _ q89 q90 q93) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                                             (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
                                                             (@Cash.Proof.azr ℝ _ _))
                                                           have q95 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (log q4)) q28
                                                           have q96 := Cash.Proof.mLeaf _ _ _ (⟨256, 0, 0⟩) (⟨1, 0, 0⟩) (⟨256, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q51) rfl
                                                           have q97 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 256) (@Cash.Proof.normAtom ℝ q6 r.p) q96
                                                           have q98 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨256, 0, 0⟩ q51) q33
                                                           have q99 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q97 q95 q98) (And.right (Cash.L.Rules.exp q3))
                                                           have q100 := Cash.Proof.mLeaf _ _ _ (⟨256, 0, 0⟩) (⟨1, 0, 255⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q51) rfl
                                                           have q101 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 255⟩) (⟨0, 1, 255⟩) (@Cash.Proof.epsR ℝ q6 q7) rfl
                                                           have q102 := Cash.Proof.mulL _ _ _ _ _ _ q100 q101 (@Cash.Proof.aj ℝ _ q56 _)
                                                           have q103 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 255⟩) rfl) q102 (Cash.L.packD _ _ q99)
                                                           have q104 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q56 (Cash.Proof.leaf ⟨0, 1, 255⟩ q7)) Cash.Proof.Kind.eq q103
                                                           have q105 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 256, 0⟩) (⟨0, 256, 0⟩) (@Cash.Proof.epsR ℝ q6 q51) rfl
                                                           have q106 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 255⟩) (⟨0, 256, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q7) rfl
                                                           have q107 := Cash.Proof.mulL _ _ _ _ _ _ q105 q106 (@Cash.Proof.aj ℝ _ _ q8)
                                                           have q108 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨256, 0, 0⟩) (⟨0, 256, 0⟩) rfl
                                                           have q109 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q6 256) q108
                                                           have q110 := Cash.Proof.mLeaf _ _ _ (⟨0, 256, 0⟩) (⟨1, 0, 0⟩) (⟨0, 256, 0⟩) (@Cash.Proof.epsL ℝ q6 q51) rfl
                                                           have q111 := Cash.Proof.normMul _ _ _ _ _ q109 (@Cash.Proof.normAtom ℝ q6 r.p) q110
                                                           have q112 := @Cash.Proof.cLeaf ℝ q6 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have q113 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ _ _) q112
                                                           have q114 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 256, 0⟩ q51) q11
                                                           have q115 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q111 q113 q114) (And.right (Cash.L.Rules.exp (-256 * r.p)))
                                                           have q116 := @Cash.Proof.cLeaf ℝ q6 q51 (⟨0, 256, 0⟩) (⟨256, 0, 0⟩) rfl
                                                           have q117 := Cash.Proof.both _ _ _ _ _ _ _ q116 q29 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                           have q118 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 255⟩) (⟨1, 0, 255⟩) (@Cash.Proof.epsR ℝ q6 q10) rfl
                                                           have q119 := Cash.Proof.mulL _ _ _ _ _ _ q100 q118 (@Cash.Proof.aj ℝ _ q56 _)
                                                           have q120 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 255⟩) rfl) q119 (Cash.L.negD _ _ 4 q117 (Cash.L.packD _ _ q115))
                                                           have q121 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q56 (Cash.Proof.leaf ⟨1, 0, 255⟩ q10)) Cash.Proof.Kind.eq q120
                                                           have q122 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 255⟩) (⟨0, 256, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q10) rfl
                                                           have q123 := Cash.Proof.heqMul _ _ _ q121 (Cash.Proof.mulL _ _ _ _ _ _ q105 q122 q114)
                                                           have q124 := @Cash.Proof.aLeaf ℝ q6 q51 (⟨0, 256, 0⟩) (⟨0, 256, 0⟩) (⟨0, 512, 0⟩) rfl
                                                           have q125 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 512, 0⟩ q51) q12
                                                           have q126 := Cash.Proof.both _ _ _ _ _ _ _ q124 (@Cash.Proof.aj ℝ q6 q8 q11) q125
                                                           have q127 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q104 q107) q123 q126
                                                           have q128 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q94 q127 (@Cash.Proof.right0 ℝ _ _ q12 _ _ q12 (@Cash.Proof.cLeaf ℝ _ q51 _ _ (@Eq.refl Bool true))
                                                             (@Cash.Proof.azl ℝ _ q12))
                                                           have q129 := Cash.Proof.both _ _ _ _ _ _ _ q25 q112 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                           have q131 := fun (q1 : ¬gap r ≤ q4) => have q20 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q19 (Cash.Proof.negLE _ _ _ q1) :); have q32 := (fun (q5 : Cash.L.D q12 5) =>
                                                             Cash.L.OrderBox.conflict _ _ _ _ _ _ q21 q22 q24 q27 _ 1 1 6 (@Cash.L.topD ℝ q6 q17) (Cash.L.packD _ _ q13) (Cash.L.packD _ _ q20) (Cash.L.negD _ _ _ q30 q5)
                                                             (@Eq.refl Bool true) :); have q34 := (@Cash.L.unpackD ℝ q6 (Cash.Proof.node q33 q26) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q30 (Cash.L.refute _ _ q32)) :);
                                                             have q130 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q34 q128 q129 :); (Cash.Proof.hfalse q130 :)
                                                           exact Classical.byContradiction q131)⟩
set_option maxHeartbeats 4000000 in
def fine : Mesh := ⟨r.eta, r.radius, r.eta_pos, by (set_option backward.isDefEq.respectTransparency false in
                                                    let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                    have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                    let q5 := rexp (10 ^ 7 * r.p)
                                                    let q6 := Cash.Proof.pre (log q5) 1 Cash.Proof.eps
                                                    let q7 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                                                    let q8 := -10 ^ 9 * r.p
                                                    let q9 := rexp q8
                                                    let q10 := log q9
                                                    let q11 := Cash.Proof.pre q10 1 Cash.Proof.eps
                                                    let q12 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
                                                    let q13 := Cash.Proof.node q7 q12
                                                    have q14 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q5 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q5) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                      (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (10 ^ 7 * r.p)))
                                                    let q15 := Cash.Proof.pre q5 1 Cash.Proof.eps
                                                    have q16 := @Cash.Proof.cLeaf ℝ q3 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 q5) q16
                                                    let q18 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q9 1 Cash.Proof.eps)
                                                    let q19 := Cash.Proof.leaf ⟨0, 1, 0⟩ q15
                                                    have q20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q9) q17 (@Cash.Proof.aj ℝ q3 q18 q19)
                                                    have q22 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q3 q9) (@Cash.Proof.normAtom ℝ q3 q10)
                                                    have q23 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q3 q5) (@Cash.Proof.normAtom ℝ _ _)
                                                    have q24 := @Cash.Proof.cLeaf ℝ q3 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have q25 := @Cash.Proof.left1 ℝ _ q18 q19 (Cash.Proof.leaf ⟨1, 0, 0⟩ q15) Cash.Proof.z q18 q24 (@Cash.Proof.azr ℝ q3 q18)
                                                    have q26 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    let q27 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
                                                    have q28 := Cash.Proof.left0 _ _ _ _ _ q26 (@Cash.Proof.azl ℝ q3 q27)
                                                    have q29 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q30 := @Cash.Proof.cLeaf ℝ q3 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have q31 := Cash.Proof.both _ _ _ _ _ _ _ q29 q30 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                    have q35 := @Cash.Proof.hpos ℝ q3 (⟨100000000, 0, 69314718⟩) rfl
                                                    have q36 := @Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                    have q37 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have q38 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                                    have q39 := Cash.L.log2Upper _ _ q36 (Cash.Proof.left1 _ _ _ _ _ q37 q38)
                                                    have q40 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                    have q41 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                    have q42 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q41 rfl
                                                    have q43 := Cash.Proof.mulL _ _ _ _ _ _ q40 q42 (@Cash.Proof.aj ℝ _ _ _)
                                                    have q44 := Cash.L.posScaleD _ _ _ 1 q35 q43 (Cash.L.packD _ _ q39)
                                                    have q45 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                      ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q44
                                                    have q46 := @Cash.Proof.hpos ℝ q3 (⟨2240251718080000000, 0, 0⟩) rfl
                                                    have q47 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2240251718080000000, 0, 0⟩) (⟨2240251718080000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                    have q48 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨2240251718080000000, 0, 0⟩) (⟨0, 3232000000000000000, 0⟩) q41 rfl
                                                    have q49 := Cash.Proof.mulL _ _ _ _ _ _ q47 q48 (@Cash.Proof.aj ℝ _ _ _)
                                                    have q50 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                                    let q51 := Cash.Proof.pre r.p 1 Cash.Proof.eps
                                                    have q52 := @Cash.Proof.cLeaf ℝ q3 q51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q53 := Cash.Proof.both _ _ _ _ _ _ _ q50 q52 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                    have q54 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                                    have q55 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 32) q54
                                                    let q56 := Cash.Proof.leaf ⟨1, 0, 0⟩ q51
                                                    have q57 := @Cash.Proof.ajs ℝ q3 q56 (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                                    have q58 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 r.p) q55 q57
                                                    have q59 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q58 (big r)
                                                    have q60 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                    have q61 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 31⟩) (⟨0, 1, 31⟩) (@Cash.Proof.epsR ℝ q3 q51) rfl
                                                    have q62 := Cash.Proof.mulL _ _ _ _ _ _ q60 q61 (@Cash.Proof.aj ℝ _ _ _)
                                                    have q63 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 31⟩) rfl) q62 (Cash.L.negD _ _ 5 q53 (Cash.L.packD _ _ q59))
                                                    have q64 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q65 := @Cash.Proof.cLeaf ℝ q3 q51 (⟨0, 1, 31⟩) (⟨1, 0, 31⟩) rfl
                                                    have q66 := Cash.Proof.both _ _ _ _ _ _ _ q64 q65 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                    have q67 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 31⟩ q51)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q66 q63)
                                                    have q68 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨32320000000, 0, 0⟩) (⟨0, 32320000000, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                    have q69 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 31⟩) (⟨32320000000, 0, 0⟩) (⟨1010000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q51) rfl
                                                    have q70 := Cash.Proof.mulL _ _ _ _ _ _ q68 q69 (@Cash.Proof.aj ℝ _ _ _)
                                                    have q71 := Cash.Proof.hmul _ _ _ _ _ q67 (@Cash.Proof.hpos ℝ q3 (⟨32320000000, 0, 0⟩) rfl) q70
                                                    have q72 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨2240251718080000000, 0, 0⟩) (⟨0, 32320000000, 0⟩) (⟨2240251685760000000, 0, 0⟩) rfl
                                                    have q73 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨2240251685760000000, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1010000000, 0, 0⟩ q51)
                                                    have q74 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨2240251685760000000, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1010000000, 0, 0⟩ q51)) (Cash.Proof.leaf
                                                      ⟨0, 3232000000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                    have q75 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q72 q73) q74
                                                    have q76 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q45 q46 q49) q71 q75
                                                    have q77 := @Cash.Proof.hpos ℝ q3 (⟨50000000, 0, 34657358⟩) rfl
                                                    have q78 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                                    have q79 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                    have q80 := Cash.L.log2Lower _ _ q36 (Cash.Proof.left0 _ _ _ _ _ q78 q79)
                                                    have q81 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q82 := Cash.Proof.both _ _ _ _ _ _ _ q78 q81 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                    have q83 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                    have q84 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q41 rfl
                                                    have q85 := Cash.Proof.mulL _ _ _ _ _ _ q83 q84 (@Cash.Proof.aj ℝ _ _ _)
                                                    have q86 := Cash.L.posScaleD _ _ _ 2 q77 q85 (Cash.L.negD _ _ 1 q82 (Cash.L.packD _ _ q80))
                                                    have q87 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                                    have q88 := Cash.Proof.both _ _ _ _ _ _ _ q64 q87 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                    have q89 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                      ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q88 q86)
                                                    have q90 := @Cash.Proof.hpos ℝ q3 (⟨2240251685760000000, 0, 0⟩) rfl
                                                    have q91 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2240251685760000000, 0, 0⟩) (⟨0, 2240251685760000000, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                    have q92 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨2240251685760000000, 0, 0⟩) (⟨3232000000000000000, 0, 0⟩) q41 rfl
                                                    have q93 := Cash.Proof.mulL _ _ _ _ _ _ q91 q92 (@Cash.Proof.aj ℝ _ _ _)
                                                    have q94 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q76 (Cash.Proof.hmul _ _ _ _ _ q89 q90 q93) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _
                                                      (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _))
                                                    have q95 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q3 10)
                                                    have q96 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                    have q97 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                    have q98 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q95 q96) (@Cash.Proof.normNat ℝ q3 10) q97
                                                    have q99 := Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                    have q100 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                    have q101 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q98 q99) (@Cash.Proof.normNat ℝ q3 10) q100
                                                    have q102 := Cash.Proof.mLeaf _ _ _ (⟨10000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q51) rfl
                                                    have q103 := Cash.Proof.normMul _ _ _ _ _ q101 (@Cash.Proof.normAtom ℝ q3 r.p) q102
                                                    have q104 := Cash.Proof.normSub _ _ _ _ _ q103 (@Cash.Proof.normNeg ℝ _ _ q7 _ (@Cash.Proof.normAtom ℝ _ _) q29) (@Cash.Proof.aj ℝ _ _ _)
                                                    have q105 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q104 (And.right (Cash.L.Rules.exp (10 ^ 7 * r.p)))
                                                    have q106 := Cash.Proof.mLeaf _ _ _ (⟨10000000, 0, 0⟩) (⟨1, 0, 9999999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q51) rfl
                                                    have q107 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 9999999⟩) (⟨0, 1, 9999999⟩) (@Cash.Proof.epsR ℝ q3 q6) rfl
                                                    have q108 := Cash.Proof.mulL _ _ _ _ _ _ q106 q107 (@Cash.Proof.aj ℝ _ q56 _)
                                                    have q109 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 9999999⟩) rfl) q108 (Cash.L.packD _ _ q105)
                                                    have q110 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node q56 (Cash.Proof.leaf ⟨0, 1, 9999999⟩ q6)) Cash.Proof.Kind.eq q109
                                                    have q111 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10000000, 0⟩) (⟨0, 10000000, 0⟩) (@Cash.Proof.epsR ℝ q3 q51) rfl
                                                    have q112 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 9999999⟩) (⟨0, 10000000, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q6) rfl
                                                    have q113 := Cash.Proof.mulL _ _ _ _ _ _ q111 q112 (@Cash.Proof.aj ℝ _ _ q7)
                                                    have q114 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                    have q115 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q95 q96) q114
                                                    have q116 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨10000, 0, 0⟩) (⟨100000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                    have q117 := Cash.Proof.mLeaf _ _ _ (⟨100000000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                    have q118 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q115 q116) (@Cash.Proof.normNat ℝ q3 10) q117
                                                    have q119 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1000000000, 0, 0⟩) (⟨0, 1000000000, 0⟩) rfl
                                                    have q120 := Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1000000000, 0⟩) (@Cash.Proof.epsL ℝ q3 q51) rfl
                                                    have q121 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q118 q119) (@Cash.Proof.normAtom ℝ q3 r.p) q120
                                                    have q122 := @Cash.Proof.cLeaf ℝ q3 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q123 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 q10) q122
                                                    have q124 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1000000000, 0⟩ q51) q12
                                                    have q125 := @And.right (0 < q9) (q10 = q8) (Cash.L.Rules.exp q8)
                                                    have q126 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q121 q123 q124) q125
                                                    have q127 := @Cash.Proof.cLeaf ℝ q3 q51 (⟨0, 1000000000, 0⟩) (⟨1000000000, 0, 0⟩) rfl
                                                    have q128 := Cash.Proof.both _ _ _ _ _ _ _ q127 q30 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                    have q129 := Cash.Proof.mLeaf _ _ _ (⟨1000000000, 0, 0⟩) (⟨1, 0, 999999999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q51) rfl
                                                    have q130 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999⟩) (⟨1, 0, 999999999⟩) (@Cash.Proof.epsR ℝ q3 q11) rfl
                                                    have q131 := Cash.Proof.mulL _ _ _ _ _ _ q129 q130 (@Cash.Proof.aj ℝ _ q56 _)
                                                    have q132 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 999999999⟩) rfl) q131 (Cash.L.negD _ _ 4 q128 (Cash.L.packD _ _ q126))
                                                    have q133 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node q56 (Cash.Proof.leaf ⟨1, 0, 999999999⟩ q11)) Cash.Proof.Kind.eq q132
                                                    have q134 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1000000000, 0⟩) (⟨0, 1000000000, 0⟩) (@Cash.Proof.epsR ℝ q3 q51) rfl
                                                    have q135 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999999⟩) (⟨0, 1000000000, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q11) rfl
                                                    have q136 := Cash.Proof.heqMul _ _ _ q133 (Cash.Proof.mulL _ _ _ _ _ _ q134 q135 q124)
                                                    have q137 := @Cash.Proof.aLeaf ℝ q3 q51 (⟨0, 10000000, 0⟩) (⟨0, 1000000000, 0⟩) (⟨0, 1010000000, 0⟩) rfl
                                                    have q138 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1010000000, 0⟩ q51) q13
                                                    have q139 := Cash.Proof.both _ _ _ _ _ _ _ q137 (@Cash.Proof.aj ℝ q3 q7 q12) q138
                                                    have q140 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q110 q113) q136 q139
                                                    have q141 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q94 q140 (@Cash.Proof.right0 ℝ _ _ q13 _ _ q13 (@Cash.Proof.cLeaf ℝ _ q51 _ _ (@Eq.refl Bool true))
                                                      (@Cash.Proof.azl ℝ _ q13))
                                                    have q143 := fun (q1 : ¬eta r ≤ radius r) => have q21 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q20 (Cash.Proof.negLE _ _ _ q1) :); have q33 := (fun (q2 : Cash.L.D q13 5) =>
                                                      Cash.L.OrderBox.conflict _ _ _ _ _ _ q22 q23 q25 q28 _ 1 1 6 (@Cash.L.topD ℝ q3 q18) (Cash.L.packD _ _ q14) (Cash.L.packD _ _ q21) (Cash.L.negD _ _ _ q31 q2) (@Eq.refl Bool true) :);
                                                      have q34 := (@Cash.L.unpackD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q6) q27) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q31 (Cash.L.refute _ _ q33)) :);
                                                      have q142 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q34 q141 (@Cash.Proof.both ℝ _ _ q27 q7 q12 _ _ _ q26 q122 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q142 :)
                                                    exact Classical.byContradiction q143)⟩
set_option maxHeartbeats 4000000 in
def out : Mesh := ⟨r.eta, 8*r.radius, r.eta_pos, by (set_option backward.isDefEq.respectTransparency false in
                                                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
                                                     let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                     have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                     let q6 := rexp (10 ^ 7 * r.p)
                                                     let q7 := Cash.Proof.pre q6 1 Cash.Proof.eps
                                                     let q8 := Cash.Proof.leaf ⟨8, 0, 0⟩ q7
                                                     let q9 := Cash.Proof.pre (Cash.L.Lg q8) 1 Cash.Proof.eps
                                                     let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                                                     let q11 := -10 ^ 9 * r.p
                                                     let q12 := rexp q11
                                                     let q13 := log q12
                                                     let q14 := Cash.Proof.pre q13 1 Cash.Proof.eps
                                                     let q15 := Cash.Proof.leaf ⟨0, 1, 0⟩ q14
                                                     let q16 := Cash.Proof.node q10 q15
                                                     have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q7) (@Eq.refl Bool true)
                                                     have q18 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q6 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q6) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                       (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (10 ^ 7 * r.p)))
                                                     let q19 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                                                     have q20 := @Cash.L.posScaleD ℝ _ q19 q8 (Cash.Proof.leaf ⟨8, 0, 0⟩ Cash.Proof.eps) 1 (@Cash.Proof.hpos ℝ q4 (⟨8, 0, 0⟩) rfl) q17 (Cash.L.packD _ _ q18)
                                                     have q21 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q7) (@Eq.refl Bool true)
                                                     have q22 := @Cash.Proof.normMul ℝ _ 8 q6 (Cash.Proof.leaf ⟨8, 0, 0⟩ Cash.Proof.eps) q19 q8 (@Cash.Proof.normNat ℝ q4 8) (@Cash.Proof.normAtom ℝ q4 q6) q21
                                                     have q23 := @Cash.Proof.cLeaf ℝ q4 q7 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                                                     let q24 := Cash.Proof.leaf ⟨0, 8, 0⟩ q7
                                                     let q25 := Cash.Proof.pre q12 1 Cash.Proof.eps
                                                     let q26 := Cash.Proof.leaf ⟨1, 0, 0⟩ q25
                                                     have q27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q12) (@Cash.Proof.normNeg ℝ _ (8 * q6) q8 q24 q22 q23) (@Cash.Proof.aj ℝ q4 q26 q24)
                                                     have q29 := @Cash.Proof.cLeaf ℝ q4 q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q30 := @Cash.Proof.cLeaf ℝ q4 q7 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                                                     have q31 := @Cash.Proof.both ℝ _ q26 q24 (Cash.Proof.leaf ⟨0, 1, 0⟩ q25) q8 Cash.Proof.z Cash.Proof.z Cash.Proof.z q29 q30 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                     have q34 := @Cash.Proof.cLeaf ℝ q4 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q35 := @Cash.Proof.cLeaf ℝ q4 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                     have q36 := Cash.Proof.both _ _ _ _ _ _ _ q34 q35 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                     have q38 := @Cash.Proof.hpos ℝ q4 (⟨100000000, 0, 69314718⟩) rfl
                                                     have q39 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                     have q40 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                     have q41 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                                     have q42 := Cash.L.log2Upper _ _ q39 (Cash.Proof.left1 _ _ _ _ _ q40 q41)
                                                     have q43 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                     have q44 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                     have q45 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q44 rfl
                                                     have q46 := Cash.Proof.mulL _ _ _ _ _ _ q43 q45 (@Cash.Proof.aj ℝ _ _ _)
                                                     have q47 := Cash.L.posScaleD _ _ _ 1 q38 q46 (Cash.L.packD _ _ q42)
                                                     have q48 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                       ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q47
                                                     have q49 := @Cash.Proof.hpos ℝ q4 (⟨112012585911206795301101363, 0, 49999999⟩) rfl
                                                     have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨112012585911206795301101363, 0, 49999999⟩) (⟨112012585911206795301101363, 0, 49999999⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                     have q51 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨112012585911206795301101363, 0, 49999999⟩) (⟨0, 3232000000207944154, 0⟩) q44 rfl
                                                     have q52 := Cash.Proof.mulL _ _ _ _ _ _ q50 q51 (@Cash.Proof.aj ℝ _ _ _)
                                                     have q53 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                                     let q54 := Cash.Proof.pre r.p 1 Cash.Proof.eps
                                                     have q55 := @Cash.Proof.cLeaf ℝ q4 q54 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q56 := Cash.Proof.both _ _ _ _ _ _ _ q53 q55 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                     have q57 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                                     have q58 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q4 32) q57
                                                     let q59 := Cash.Proof.leaf ⟨1, 0, 0⟩ q54
                                                     have q60 := @Cash.Proof.ajs ℝ q4 q59 (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                                     have q61 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 r.p) q58 q60
                                                     have q62 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q61 (big r)
                                                     have q63 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                     have q64 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 31⟩) (⟨0, 1, 31⟩) (@Cash.Proof.epsR ℝ q4 q54) rfl
                                                     have q65 := Cash.Proof.mulL _ _ _ _ _ _ q63 q64 (@Cash.Proof.aj ℝ _ _ _)
                                                     have q66 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 31⟩) rfl) q65 (Cash.L.negD _ _ 5 q56 (Cash.L.packD _ _ q62))
                                                     have q67 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q68 := @Cash.Proof.cLeaf ℝ q4 q54 (⟨0, 1, 31⟩) (⟨1, 0, 31⟩) rfl
                                                     have q69 := Cash.Proof.both _ _ _ _ _ _ _ q67 q68 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                     have q70 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 31⟩ q54)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q69 q66)
                                                     have q71 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨32320000000, 0, 0⟩) (⟨0, 32320000000, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                     have q72 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 31⟩) (⟨32320000000, 0, 0⟩) (⟨1010000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q54) rfl
                                                     have q73 := Cash.Proof.mulL _ _ _ _ _ _ q71 q72 (@Cash.Proof.aj ℝ _ _ _)
                                                     have q74 := Cash.Proof.hmul _ _ _ _ _ q70 (@Cash.Proof.hpos ℝ q4 (⟨32320000000, 0, 0⟩) rfl) q73
                                                     have q75 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨112012585911206795301101363, 0, 49999999⟩) (⟨0, 32320000000, 0⟩) (⟨112012584295206795301101363, 0, 49999999⟩) rfl
                                                     let q76 := Cash.Proof.leaf ⟨1010000000, 0, 0⟩ q54
                                                     have q77 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨112012584295206795301101363, 0, 49999999⟩ Cash.Proof.eps) q76
                                                     have q78 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨112012584295206795301101363, 0, 49999999⟩ Cash.Proof.eps) q76) (Cash.Proof.leaf ⟨0, 3232000000207944154, 0⟩
                                                       (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                     have q79 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q75 q77) q78
                                                     have q80 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q48 q49 q52) q74 q79
                                                     have q81 := @Cash.Proof.hpos ℝ q4 (⟨50000000, 0, 34657358⟩) rfl
                                                     have q82 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                                     have q83 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                     have q84 := Cash.L.log2Lower _ _ q39 (Cash.Proof.left0 _ _ _ _ _ q82 q83)
                                                     have q85 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q86 := Cash.Proof.both _ _ _ _ _ _ _ q82 q85 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                     have q87 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                     have q88 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q44 rfl
                                                     have q89 := Cash.Proof.mulL _ _ _ _ _ _ q87 q88 (@Cash.Proof.aj ℝ _ _ _)
                                                     have q90 := Cash.L.posScaleD _ _ _ 2 q81 q89 (Cash.L.negD _ _ 1 q86 (Cash.L.packD _ _ q84))
                                                     have q91 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                                     have q92 := Cash.Proof.both _ _ _ _ _ _ _ q67 q91 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                     have q93 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                       ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q92 q90)
                                                     have q94 := @Cash.Proof.hpos ℝ q4 (⟨112012584295206795301101363, 0, 49999999⟩) rfl
                                                     have q95 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨112012584295206795301101363, 0, 49999999⟩) (⟨0, 112012584295206795301101363, 49999999⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                     have q96 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨112012584295206795301101363, 0, 49999999⟩) (⟨3232000000207944157, 0, 0⟩) q44 rfl
                                                     have q97 := Cash.Proof.mulL _ _ _ _ _ _ q95 q96 (@Cash.Proof.aj ℝ _ _ _)
                                                     have q98 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 3232000000207944154, 0⟩) (⟨3232000000207944157, 0, 0⟩)
                                                       (⟨3, 0, 0⟩) rfl
                                                     have q99 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨112012584295206795301101363, 0, 49999999⟩) (⟨0, 112012584295206795301101363, 49999999⟩) rfl
                                                     have q100 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨112012584295206795301101363, 0, 49999999⟩ Cash.Proof.eps) q76 (Cash.Proof.leaf
                                                       ⟨0, 112012584295206795301101363, 49999999⟩ Cash.Proof.eps) Cash.Proof.z q76 q99 (@Cash.Proof.azl ℝ q4 q76)
                                                     have q101 := @Cash.Proof.aj ℝ q4 q76 (Cash.Proof.leaf ⟨3, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                     have q102 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q80 (Cash.Proof.hmul _ _ _ _ _ q93 q94 q97) (Cash.Proof.both _ _ _ _ _ _ _ q100 q98 q101)
                                                     let q104 := Cash.Proof.pre (log q6) 1 Cash.Proof.eps
                                                     let q105 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf
                                                       ⟨0, 1, 2⟩ q9) (Cash.Proof.leaf ⟨1, 0, 2⟩ q104))
                                                     have q106 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                     have q107 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                                     have q108 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                     have q109 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                     have q110 := Cash.L.assemble _ _ _ _ _ _ q39 q39 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q108 q109
                                                     have q111 := Cash.L.assemble _ _ _ _ _ _ q110 q39 (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q106 q107
                                                     have q112 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q4 q6) (@Cash.Proof.normAtom ℝ _ _)
                                                     let q113 := Cash.Proof.leaf ⟨1, 0, 0⟩ q104
                                                     have q114 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨3, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q113
                                                     have q115 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
                                                     have q116 := @Cash.Proof.cLeaf ℝ q4 q104 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                     let q117 := Cash.Proof.leaf ⟨0, 1, 0⟩ q104
                                                     have q118 := @Cash.Proof.left1 ℝ _ q10 q117 q113 Cash.Proof.z q10 q116 (@Cash.Proof.azr ℝ q4 q10)
                                                     have q119 := Cash.Proof.both _ _ _ _ _ _ _ q115 q118 (@Cash.Proof.azl ℝ q4 q10)
                                                     have q120 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q111 q112 (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q8) q21 q114 q119
                                                     have q121 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨8, 0, 0⟩) rfl) q17 (Cash.L.weaken _ 1 3 rfl (Cash.L.packD _ _ q18))
                                                     have q122 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) q44 rfl
                                                     have q123 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 2⟩) (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q9) rfl
                                                     have q124 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 2⟩) (⟨3, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q104) rfl
                                                     have q125 := Cash.Proof.mulL _ _ _ _ _ _ q123 q124 (@Cash.Proof.aj ℝ q4 q10 q117)
                                                     have q126 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 3, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node q10 q117)
                                                     have q127 := @Cash.Proof.cLeaf ℝ q4 q9 (⟨0, 1, 2⟩) (⟨1, 0, 2⟩) rfl
                                                     have q128 := @Cash.Proof.cLeaf ℝ q4 q104 (⟨1, 0, 2⟩) (⟨0, 1, 2⟩) rfl
                                                     have q129 := Cash.Proof.both _ _ _ _ _ _ _ q127 q128 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                     have q130 := Cash.Proof.both _ _ _ _ _ _ _ q85 q129 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                     have q132 := fun (q103 : Cash.L.D q105 3) => have q131 := (Cash.L.posScaleD _ _ _ 3 (@Cash.Proof.hpos ℝ q4 (⟨3, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q122 q125 q126)
                                                       (Cash.L.negD _ _ _ q130 q103) :); (Cash.L.orClash _ _ _ _ q120 q121 q131 :)
                                                     have q133 := @Cash.L.unpackD ℝ q4 q105 Cash.Proof.Kind.eq (Cash.L.refute _ _ q132)
                                                     have q134 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 3, 0⟩) (⟨0, 3, 0⟩) q44 rfl
                                                     have q135 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 2⟩) (⟨0, 3, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q9) rfl
                                                     have q136 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 2⟩) (⟨0, 3, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q104) rfl
                                                     have q137 := Cash.Proof.mulL _ _ _ _ _ _ q135 q136 (@Cash.Proof.aj ℝ q4 q10 q117)
                                                     have q138 := Cash.Proof.heqMul _ _ _ q133 (Cash.Proof.mulL _ _ _ _ _ _ q134 q137 q126)
                                                     have q139 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q4 10)
                                                     have q140 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                     have q141 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                     have q142 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q139 q140) (@Cash.Proof.normNat ℝ q4 10) q141
                                                     have q143 := Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                     have q144 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                     have q145 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q142 q143) (@Cash.Proof.normNat ℝ q4 10) q144
                                                     have q146 := Cash.Proof.mLeaf _ _ _ (⟨10000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q54) rfl
                                                     have q147 := Cash.Proof.normMul _ _ _ _ _ q145 (@Cash.Proof.normAtom ℝ q4 r.p) q146
                                                     have q148 := @Cash.Proof.cLeaf ℝ q4 q104 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q149 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ _ _) q148
                                                     have q150 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨10000000, 0, 0⟩ q54) q117
                                                     have q151 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q147 q149 q150) (And.right (Cash.L.Rules.exp (10 ^ 7 * r.p)))
                                                     have q152 := Cash.Proof.mLeaf _ _ _ (⟨10000000, 0, 0⟩) (⟨1, 0, 9999999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q54) rfl
                                                     have q153 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 9999999⟩) (⟨0, 1, 9999999⟩) (@Cash.Proof.epsR ℝ q4 q104) rfl
                                                     have q154 := Cash.Proof.mulL _ _ _ _ _ _ q152 q153 (@Cash.Proof.aj ℝ _ q59 _)
                                                     have q155 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 9999999⟩) rfl) q154 (Cash.L.packD _ _ q151)
                                                     have q156 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node q59 (Cash.Proof.leaf ⟨0, 1, 9999999⟩ q104)) Cash.Proof.Kind.eq q155
                                                     have q157 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10000000, 0⟩) (⟨0, 10000000, 0⟩) (@Cash.Proof.epsR ℝ q4 q54) rfl
                                                     have q158 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 9999999⟩) (⟨0, 10000000, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q104) rfl
                                                     have q159 := Cash.Proof.mulL _ _ _ _ _ _ q157 q158 (@Cash.Proof.aj ℝ _ _ q113)
                                                     have q160 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                     have q161 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q139 q140) q160
                                                     have q162 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨10000, 0, 0⟩) (⟨100000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                     have q163 := Cash.Proof.mLeaf _ _ _ (⟨100000000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                     have q164 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q161 q162) (@Cash.Proof.normNat ℝ q4 10) q163
                                                     have q165 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1000000000, 0, 0⟩) (⟨0, 1000000000, 0⟩) rfl
                                                     have q166 := Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1000000000, 0⟩) (@Cash.Proof.epsL ℝ q4 q54) rfl
                                                     have q167 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q164 q165) (@Cash.Proof.normAtom ℝ q4 r.p) q166
                                                     have q168 := @Cash.Proof.cLeaf ℝ q4 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q169 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q13) q168
                                                     have q170 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1000000000, 0⟩ q54) q15
                                                     have q171 := @And.right (0 < q12) (q13 = q11) (Cash.L.Rules.exp q11)
                                                     have q172 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q167 q169 q170) q171
                                                     have q173 := @Cash.Proof.cLeaf ℝ q4 q54 (⟨0, 1000000000, 0⟩) (⟨1000000000, 0, 0⟩) rfl
                                                     have q174 := Cash.Proof.both _ _ _ _ _ _ _ q173 q35 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                     have q175 := Cash.Proof.mLeaf _ _ _ (⟨1000000000, 0, 0⟩) (⟨1, 0, 999999999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q54) rfl
                                                     have q176 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999⟩) (⟨1, 0, 999999999⟩) (@Cash.Proof.epsR ℝ q4 q14) rfl
                                                     have q177 := Cash.Proof.mulL _ _ _ _ _ _ q175 q176 (@Cash.Proof.aj ℝ _ q59 _)
                                                     have q178 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 999999999⟩) rfl) q177 (Cash.L.negD _ _ 4 q174 (Cash.L.packD _ _ q172))
                                                     have q179 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node q59 (Cash.Proof.leaf ⟨1, 0, 999999999⟩ q14)) Cash.Proof.Kind.eq q178
                                                     have q180 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1000000000, 0⟩) (⟨0, 1000000000, 0⟩) (@Cash.Proof.epsR ℝ q4 q54) rfl
                                                     have q181 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999999⟩) (⟨0, 1000000000, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q14) rfl
                                                     have q182 := Cash.Proof.heqMul _ _ _ q179 (Cash.Proof.mulL _ _ _ _ _ _ q180 q181 q170)
                                                     have q183 := @Cash.Proof.aLeaf ℝ q4 q54 (⟨0, 10000000, 0⟩) (⟨0, 1000000000, 0⟩) (⟨0, 1010000000, 0⟩) rfl
                                                     let q184 := Cash.Proof.leaf ⟨0, 1010000000, 0⟩ q54
                                                     let q185 := Cash.Proof.node q113 q15
                                                     have q186 := Cash.Proof.both _ _ _ _ _ _ _ q183 (@Cash.Proof.aj ℝ q4 q113 q15) (@Cash.Proof.aj ℝ q4 q184 q185)
                                                     have q187 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q156 q159) q182 q186
                                                     have q188 := @Cash.Proof.right0 ℝ _ q113 q15 q117 Cash.Proof.z q15 q116 (@Cash.Proof.azl ℝ q4 q15)
                                                     have q189 := @Cash.Proof.left1 ℝ _ q10 q117 q185 q15 q16 q188 (@Cash.Proof.aj ℝ q4 q10 q15)
                                                     have q190 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨0, 3, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q184
                                                     have q191 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q184 (Cash.Proof.leaf ⟨0, 3, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q16
                                                     have q192 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q138 q187 (Cash.Proof.both _ _ _ _ _ _ _ q190 q189 q191)
                                                     have q193 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q102 q192 (@Cash.Proof.right0 ℝ _ _ q16 _ _ q16 (@Cash.Proof.both ℝ _ q76 _ q184 _ _ _ _
                                                       (@Cash.Proof.cLeaf ℝ _ q54 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azl ℝ _ q16))
                                                     have q195 := fun (q1 : ¬eta r ≤ 8 * radius r) => have q28 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q27 (Cash.Proof.negLE _ _ _ q1) :); have q33 := (fun (q3 : Cash.L.D q16 5) =>
                                                       Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q8) (@Cash.L.linkGiven ℝ _ _ q12 _ _ (@Cash.Proof.normAtom ℝ _ q12) (@Cash.Proof.normAtom ℝ _ q13))
                                                       (@Cash.Proof.left0 ℝ _ _ q8 _ _ q8 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ q8)) (@Cash.Proof.left1 ℝ _ q10 q15 _ _ q10 (@Cash.Proof.cLeaf ℝ _ q14 _ _ rfl)
                                                       (@Cash.Proof.azr ℝ _ q10)) _ _ 2 _ q20 (@Cash.L.topD ℝ _ _) (Cash.L.negD _ _ 1 q31 (Cash.L.packD _ _ q28)) q3 rfl :); have q37 := (@Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf
                                                       ⟨0, 1, 0⟩ q9) (Cash.Proof.leaf ⟨1, 0, 0⟩ q14)) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q36 (Cash.L.refute _ _ q33)) :); have q194 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q37 q193
                                                       (@Cash.Proof.both ℝ _ _ _ q10 q15 _ _ _ (@Cash.Proof.cLeaf ℝ _ q9 _ _ (@Eq.refl Bool true)) q168 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q194 :)
                                                     exact Classical.byContradiction q195)⟩

set_option maxHeartbeats 4000000 in
lemma room : 3*r.coarse.rad + 4 ≤ r.radius := by
  change 3*exp (256*r.p) + _ ≤ _
  have a : 1 ≤ exp (256*r.p) := by (set_option backward.isDefEq.respectTransparency false in
                                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 254)
                                    let q3 := 256 * r.p
                                    let q4 := rexp q3
                                    let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                    let q6 := Cash.Proof.pre r.p 1 Cash.Proof.eps
                                    have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨256, 0, 0⟩) (⟨256, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q6) rfl
                                    let q9 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                                    have q10 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                    have q11 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                                    have q12 := Cash.L.assemble _ _ _ _ _ _ (@Cash.L.assemble ℝ _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkAtom ℝ _ _ _) (@Cash.Proof.hpos ℝ _ _ rfl) (@Cash.Proof.hpos ℝ _ _ rfl)
                                      (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.epsL ℝ _ _) rfl) (@Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) (@Cash.L.assemble ℝ _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkAtom ℝ _ _ _)
                                      (@Cash.Proof.hpos ℝ _ _ rfl) (@Cash.Proof.hpos ℝ _ _ rfl) (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.epsL ℝ _ _) rfl) (@Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) (@Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl)
                                      (@Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl) q10 q11
                                    have q13 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                    have q14 := Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨2, 0, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                    have q15 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) rfl
                                    have q16 := Cash.L.assemble _ _ _ _ _ _ q12 q13 (@Cash.Proof.hpos ℝ q5 (⟨16, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q14 q15
                                    have q17 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                    have q18 := Cash.Proof.left0 _ _ _ _ _ q17 (@Cash.Proof.azl ℝ q5 q9)
                                    have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                    have q20 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl)
                                    have q21 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q5 (⟨32, 0, 0⟩) rfl) q19 q20
                                    have q22 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q23 := Cash.Proof.both _ _ _ _ _ _ _ q17 q22 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                    have q24 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                    have q25 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q5 32) q24
                                    have q26 := @Cash.Proof.ajs ℝ q5 q9 (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                    have q27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 r.p) q25 q26
                                    have q28 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q27 (big r)
                                    have q29 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                    have q30 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 31⟩) (⟨0, 1, 31⟩) (@Cash.Proof.epsR ℝ q5 q6) rfl
                                    have q31 := Cash.Proof.mulL _ _ _ _ _ _ q29 q30 (@Cash.Proof.aj ℝ _ _ _)
                                    have q32 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 31⟩) rfl) q31 (Cash.L.negD _ _ 5 q23 (Cash.L.packD _ _ q28))
                                    have q33 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q34 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 1, 31⟩) (⟨1, 0, 31⟩) rfl
                                    have q35 := Cash.Proof.both _ _ _ _ _ _ _ q33 q34 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                    have q36 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                    have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 31⟩) (⟨32, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q6) rfl
                                    have q38 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps) q9
                                    have q39 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q5 (⟨32, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q36 q37 q38) (Cash.L.negD _ _ _ q35 q32)
                                    have q40 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                    have q41 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨5, 0, 0⟩) (⟨0, 5, 0⟩) q40 rfl
                                    let q42 := Cash.Proof.pre (Cash.L.Lg q9) 1 Cash.Proof.eps
                                    have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 4⟩) (⟨5, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q42) (@Eq.refl Bool true)
                                    have q44 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 5, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q42)
                                    have q45 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q46 := @Cash.Proof.cLeaf ℝ q5 q42 (⟨0, 1, 4⟩) (⟨1, 0, 4⟩) rfl
                                    let q47 := Cash.Proof.leaf ⟨0, 1, 4⟩ q42
                                    have q48 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q47 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
                                      (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 4⟩ q42) Cash.Proof.z Cash.Proof.z Cash.Proof.z q45 q46 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                    have q49 := @Cash.L.topD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q47)
                                    have q50 := Cash.L.posScaleD _ _ _ 7 (@Cash.Proof.hpos ℝ q5 (⟨5, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q41 q43 q44) (Cash.L.negD _ _ _ q48 q49)
                                    have q52 := fun (q8 : Cash.L.D q9 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q9) q16 q18 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                      (@Cash.Proof.azl ℝ _ _)) _ _ _ _ q8 q21 q39 q50 rfl
                                    have q53 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨256, 0, 0⟩) rfl) q7 (Cash.L.refute _ _ q52)
                                    let q55 := log q4
                                    let q56 := Cash.Proof.pre q55 1 Cash.Proof.eps
                                    let q57 := Cash.Proof.leaf ⟨1, 0, 0⟩ q56
                                    have q58 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q4) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                      (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp q3))
                                    have q59 := @Cash.L.topD ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                    let q60 := Cash.Proof.pre q4 1 Cash.Proof.eps
                                    have q61 := @Cash.Proof.cLeaf ℝ q5 q60 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q62 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q4) q61
                                    let q63 := Cash.Proof.leaf ⟨0, 1, 0⟩ q60
                                    have q64 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q63
                                    have q65 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) q62 q64
                                    have q67 := @Cash.Proof.cLeaf ℝ q5 q60 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    let q68 := Cash.Proof.leaf ⟨1, 0, 0⟩ q60
                                    have q69 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q63 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q68 Cash.Proof.z Cash.Proof.z Cash.Proof.z q33 q67
                                      (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                    have q70 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q5 q4) (@Cash.Proof.normAtom ℝ q5 q55)
                                    have q71 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q72 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q68 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) Cash.Proof.z q68 q71 (@Cash.Proof.azl ℝ q5 q68)
                                    have q75 := Cash.Proof.mLeaf _ _ _ (⟨256, 0, 0⟩) (⟨1, 0, 0⟩) (⟨256, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q6) rfl
                                    have q76 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 256) (@Cash.Proof.normAtom ℝ q5 r.p) q75
                                    have q77 := @Cash.Proof.cLeaf ℝ q5 q56 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    let q78 := Cash.Proof.leaf ⟨0, 1, 0⟩ q56
                                    have q79 := @Cash.Proof.normNeg ℝ _ q55 q57 q78 (@Cash.Proof.normAtom ℝ q5 q55) q77
                                    let q80 := Cash.Proof.leaf ⟨256, 0, 0⟩ q6
                                    have q81 := Cash.Proof.normSub _ _ _ _ _ q76 q79 (@Cash.Proof.ajs ℝ q5 q80 q78)
                                    have q82 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q81 (And.right (Cash.L.Rules.exp q3))
                                    have q83 := @Cash.Proof.cLeaf ℝ q5 q56 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q84 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨256, 0, 0⟩) (⟨0, 256, 0⟩) rfl
                                    have q85 := @Cash.Proof.both ℝ _ q78 q80 q57 (Cash.Proof.leaf ⟨0, 256, 0⟩ q6) Cash.Proof.z Cash.Proof.z Cash.Proof.z q83 q84 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                    have q86 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 256, 0⟩) (⟨256, 0, 0⟩) rfl
                                    have q87 := Cash.Proof.both _ _ _ _ _ _ _ q77 q86 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                    have q88 := Cash.L.negD _ _ 4 q87 (Cash.L.negD _ _ 4 q85 (Cash.L.packD _ _ q82))
                                    have q89 := @Cash.Proof.left0 ℝ _ q78 q80 q57 Cash.Proof.z q80 q83 (@Cash.Proof.azl ℝ q5 q80)
                                    let q90 := Cash.Proof.pre (Cash.L.Lg q57) 1 Cash.Proof.eps
                                    have q91 := @Cash.Proof.cLeaf ℝ q5 q90 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    let q92 := Cash.Proof.pre (Cash.L.Lg q80) 1 Cash.Proof.eps
                                    let q93 := Cash.Proof.leaf ⟨1, 0, 0⟩ q92
                                    have q94 := Cash.Proof.left0 _ _ _ _ _ q91 (@Cash.Proof.azl ℝ q5 q93)
                                    have q95 := @Cash.Proof.cLeaf ℝ q5 q90 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q96 := @Cash.Proof.cLeaf ℝ q5 q92 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    let q97 := Cash.Proof.leaf ⟨1, 0, 0⟩ q90
                                    let q98 := Cash.Proof.leaf ⟨0, 1, 0⟩ q92
                                    have q99 := @Cash.Proof.both ℝ _ q97 q98 (Cash.Proof.leaf ⟨0, 1, 0⟩ q90) q93 Cash.Proof.z Cash.Proof.z Cash.Proof.z q95 q96 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                    have q100 := Cash.L.negD _ _ _ q99 (@Cash.L.topD ℝ q5 (Cash.Proof.node q97 q98))
                                    have q102 := fun (q1 : ¬1 ≤ q4) => have q66 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q65 (Cash.Proof.negLE _ _ _ q1) :); have q74 := (fun (q54 : Cash.L.D q57 5) =>
                                      Cash.L.OrderBox.conflict _ _ _ _ _ _ q70 (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) q72 (@Cash.Proof.azr ℝ q5 q57) 1 _ 2 _ (Cash.L.packD _ _ q58) q59 (Cash.L.negD _ _ 1 q69 (Cash.L.packD _ _ q66)) q54
                                      (@Eq.refl Bool true) :); (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q80) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q57) q89 q94 _ _ 4 7 q53
                                                                  (Cash.L.refute _ _ q74) q88 q100 (@Eq.refl Bool true) :)
                                    exact Classical.byContradiction q102)
  have b : 8*exp (256*r.p) ≤ r.radius := by (set_option backward.isDefEq.respectTransparency false in
                                             have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
                                             have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 254)
                                             let q4 := rexp (256 * r.p)
                                             let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                             let q7 := Cash.Proof.pre q4 1 Cash.Proof.eps
                                             let q8 := Cash.Proof.leaf ⟨8, 0, 0⟩ q7
                                             let q9 := Cash.Proof.pre (Cash.L.Lg q8) 1 Cash.Proof.eps
                                             let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                                             have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                             let q12 := rexp (10 ^ 7 * r.p)
                                             let q13 := Cash.Proof.pre (log q12) 1 Cash.Proof.eps
                                             let q14 := Cash.Proof.leaf ⟨0, 1, 0⟩ q13
                                             let q15 := Cash.Proof.node q10 q14
                                             have q16 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q12 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q12) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                               (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (10 ^ 7 * r.p)))
                                             have q17 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q7) (@Eq.refl Bool true)
                                             let q18 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                                             have q19 := @Cash.Proof.normMul ℝ _ 8 q4 (Cash.Proof.leaf ⟨8, 0, 0⟩ Cash.Proof.eps) q18 q8 (@Cash.Proof.normNat ℝ q6 8) (@Cash.Proof.normAtom ℝ q6 q4) q17
                                             let q20 := Cash.Proof.pre q12 1 Cash.Proof.eps
                                             have q21 := @Cash.Proof.cLeaf ℝ q6 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have q22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q12) q21
                                             let q23 := Cash.Proof.leaf ⟨0, 1, 0⟩ q20
                                             have q24 := Cash.Proof.normSub _ _ _ _ _ q19 q22 (@Cash.Proof.aj ℝ q6 q8 q23)
                                             have q26 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q7) (@Eq.refl Bool true)
                                             have q27 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) (@Cash.Proof.epsR ℝ q6 q20) (@Eq.refl Bool true)
                                             let q28 := Cash.Proof.leaf ⟨0, 1, 7⟩ q20
                                             have q29 := Cash.Proof.mulL _ _ _ _ _ _ q26 q27 (@Cash.Proof.aj ℝ q6 q18 q28)
                                             have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q7) rfl
                                             have q32 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 7⟩) (⟨8, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q20) rfl
                                             have q33 := @Cash.Proof.mulL ℝ _ q18 q28 (Cash.Proof.leaf ⟨8, 0, 0⟩ Cash.Proof.eps) q8 q23 (Cash.Proof.node q8 q23) q31 q32 (@Cash.Proof.aj ℝ q6 q8 q23)
                                             have q35 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q6 q12) (@Cash.Proof.normAtom ℝ _ _)
                                             have q36 := @Cash.Proof.cLeaf ℝ q6 q20 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                             have q37 := @Cash.Proof.left1 ℝ _ q8 q23 (Cash.Proof.leaf ⟨1, 0, 0⟩ q20) Cash.Proof.z q8 q36 (@Cash.Proof.azr ℝ q6 q8)
                                             have q38 := @Cash.Proof.cLeaf ℝ q6 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                             let q39 := Cash.Proof.leaf ⟨1, 0, 0⟩ q13
                                             have q40 := @Cash.Proof.left1 ℝ _ q10 q14 q39 Cash.Proof.z q10 q38 (@Cash.Proof.azr ℝ q6 q10)
                                             have q41 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨8, 0, 0⟩) rfl) q31 (@Cash.L.topD ℝ q6 q18)
                                             have q45 := @Cash.Proof.hpos ℝ q6 (⟨100000000, 0, 69314718⟩) rfl
                                             have q46 := @Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                             have q47 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                             have q48 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                             have q49 := Cash.L.log2Upper _ _ q46 (Cash.Proof.left1 _ _ _ _ _ q47 q48)
                                             have q50 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                             have q51 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                             have q52 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q51 rfl
                                             have q53 := Cash.Proof.mulL _ _ _ _ _ _ q50 q52 (@Cash.Proof.aj ℝ _ _ _)
                                             have q54 := Cash.L.posScaleD _ _ _ 1 q45 q53 (Cash.L.packD _ _ q49)
                                             have q55 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                               ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q54
                                             have q56 := @Cash.Proof.hpos ℝ q6 (⟨1109007105484302298898637, 0, 49999999⟩) rfl
                                             have q57 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1109007105484302298898637, 0, 49999999⟩) (⟨1109007105484302298898637, 0, 49999999⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                             have q58 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨1109007105484302298898637, 0, 49999999⟩) (⟨0, 31999180592055846, 0⟩) q51 rfl
                                             have q59 := Cash.Proof.mulL _ _ _ _ _ _ q57 q58 (@Cash.Proof.aj ℝ _ _ _)
                                             have q60 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                             let q61 := Cash.Proof.pre r.p 1 Cash.Proof.eps
                                             have q62 := @Cash.Proof.cLeaf ℝ q6 q61 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have q63 := Cash.Proof.both _ _ _ _ _ _ _ q60 q62 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                             have q64 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                             have q65 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q6 32) q64
                                             let q66 := Cash.Proof.leaf ⟨1, 0, 0⟩ q61
                                             have q67 := @Cash.Proof.ajs ℝ q6 q66 (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                             have q68 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 r.p) q65 q67
                                             have q69 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q68 (big r)
                                             have q70 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                             have q71 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 31⟩) (⟨0, 1, 31⟩) (@Cash.Proof.epsR ℝ q6 q61) rfl
                                             have q72 := Cash.Proof.mulL _ _ _ _ _ _ q70 q71 (@Cash.Proof.aj ℝ _ _ _)
                                             have q73 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 31⟩) rfl) q72 (Cash.L.negD _ _ 5 q63 (Cash.L.packD _ _ q69))
                                             have q74 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have q75 := @Cash.Proof.cLeaf ℝ q6 q61 (⟨0, 1, 31⟩) (⟨1, 0, 31⟩) rfl
                                             have q76 := Cash.Proof.both _ _ _ _ _ _ _ q74 q75 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                             have q77 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 31⟩ q61)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q76 q73)
                                             have q78 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨319991808, 0, 0⟩) (⟨0, 319991808, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                             have q79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 31⟩) (⟨319991808, 0, 0⟩) (⟨9999744, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q61) rfl
                                             have q80 := Cash.Proof.mulL _ _ _ _ _ _ q78 q79 (@Cash.Proof.aj ℝ _ _ _)
                                             have q81 := Cash.Proof.hmul _ _ _ _ _ q77 (@Cash.Proof.hpos ℝ q6 (⟨319991808, 0, 0⟩) rfl) q80
                                             have q82 := @Cash.Proof.aLeaf ℝ q6 Cash.Proof.eps (⟨1109007105484302298898637, 0, 49999999⟩) (⟨0, 319991808, 0⟩) (⟨1109007089484711898898637, 0, 49999999⟩) rfl
                                             let q83 := Cash.Proof.leaf ⟨9999744, 0, 0⟩ q61
                                             have q84 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1109007089484711898898637, 0, 49999999⟩ Cash.Proof.eps) q83
                                             have q85 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1109007089484711898898637, 0, 49999999⟩ Cash.Proof.eps) q83) (Cash.Proof.leaf ⟨0, 31999180592055846, 0⟩ (Cash.Proof.pre
                                               (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                             have q86 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q82 q84) q85
                                             have q87 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q55 q56 q59) q81 q86
                                             have q88 := @Cash.Proof.hpos ℝ q6 (⟨50000000, 0, 34657358⟩) rfl
                                             have q89 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                             have q90 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                             have q91 := Cash.L.log2Lower _ _ q46 (Cash.Proof.left0 _ _ _ _ _ q89 q90)
                                             have q92 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have q93 := Cash.Proof.both _ _ _ _ _ _ _ q89 q92 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                             have q94 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                             have q95 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q51 rfl
                                             have q96 := Cash.Proof.mulL _ _ _ _ _ _ q94 q95 (@Cash.Proof.aj ℝ _ _ _)
                                             have q97 := Cash.L.posScaleD _ _ _ 2 q88 q96 (Cash.L.negD _ _ 1 q93 (Cash.L.packD _ _ q91))
                                             have q98 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                             have q99 := Cash.Proof.both _ _ _ _ _ _ _ q74 q98 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                             have q100 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                               ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q99 q97)
                                             have q101 := @Cash.Proof.hpos ℝ q6 (⟨1109007089484711898898637, 0, 49999999⟩) rfl
                                             have q102 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1109007089484711898898637, 0, 49999999⟩) (⟨0, 1109007089484711898898637, 49999999⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                             have q103 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨1109007089484711898898637, 0, 49999999⟩) (⟨31999180592055843, 0, 0⟩) q51 rfl
                                             have q104 := Cash.Proof.mulL _ _ _ _ _ _ q102 q103 (@Cash.Proof.aj ℝ _ _ _)
                                             have q105 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 31999180592055846, 0⟩) (⟨31999180592055843, 0, 0⟩)
                                               (⟨0, 3, 0⟩) rfl
                                             have q106 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨1109007089484711898898637, 0, 49999999⟩) (⟨0, 1109007089484711898898637, 49999999⟩) rfl
                                             have q107 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨1109007089484711898898637, 0, 49999999⟩ Cash.Proof.eps) q83 (Cash.Proof.leaf
                                               ⟨0, 1109007089484711898898637, 49999999⟩ Cash.Proof.eps) Cash.Proof.z q83 q106 (@Cash.Proof.azl ℝ q6 q83)
                                             have q108 := @Cash.Proof.aj ℝ q6 q83 (Cash.Proof.leaf ⟨0, 3, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                             have q109 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q87 (Cash.Proof.hmul _ _ _ _ _ q100 q101 q104) (Cash.Proof.both _ _ _ _ _ _ _ q107 q105 q108)
                                             let q111 := Cash.Proof.pre (log q4) 1 Cash.Proof.eps
                                             let q112 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 2⟩ q9)
                                               (Cash.Proof.leaf ⟨1, 0, 2⟩ q111))
                                             have q113 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                             have q114 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                             have q115 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                             have q116 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                             have q117 := Cash.L.assemble _ _ _ _ _ _ q46 q46 (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q115 q116
                                             have q118 := Cash.L.assemble _ _ _ _ _ _ q117 q46 (@Cash.Proof.hpos ℝ q6 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q113 q114
                                             have q119 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) (@Cash.Proof.normAtom ℝ q6 (log q4))
                                             let q120 := Cash.Proof.leaf ⟨1, 0, 0⟩ q111
                                             have q121 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨3, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q120
                                             have q122 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
                                             have q123 := @Cash.Proof.cLeaf ℝ q6 q111 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                             have q124 := Cash.Proof.left1 _ _ _ _ _ q123 (@Cash.Proof.azr ℝ q6 q10)
                                             have q125 := Cash.Proof.both _ _ _ _ _ _ _ q122 q124 (@Cash.Proof.azl ℝ q6 q10)
                                             have q126 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q118 q119 (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q8) q17 q121 q125
                                             have q127 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                             have q128 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q127 (@Cash.Proof.azr ℝ q6 q18)
                                             have q129 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q128 (And.left (Cash.L.Rules.exp (256 * r.p)))
                                             have q130 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨8, 0, 0⟩) rfl) q31 (Cash.L.weaken _ 1 3 rfl (Cash.L.packD _ _ q129))
                                             have q131 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) q51 rfl
                                             have q132 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 2⟩) (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q9) rfl
                                             have q133 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 2⟩) (⟨3, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q111) rfl
                                             have q134 := Cash.Proof.mulL _ _ _ _ _ _ q132 q133 (@Cash.Proof.aj ℝ _ q10 _)
                                             let q135 := Cash.Proof.leaf ⟨0, 1, 0⟩ q111
                                             have q136 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 3, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node q10 q135)
                                             have q137 := @Cash.Proof.cLeaf ℝ q6 q9 (⟨0, 1, 2⟩) (⟨1, 0, 2⟩) rfl
                                             have q138 := @Cash.Proof.cLeaf ℝ q6 q111 (⟨1, 0, 2⟩) (⟨0, 1, 2⟩) rfl
                                             have q139 := Cash.Proof.both _ _ _ _ _ _ _ q137 q138 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                             have q140 := Cash.Proof.both _ _ _ _ _ _ _ q92 q139 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                             have q142 := fun (q110 : Cash.L.D q112 3) => have q141 := (Cash.L.posScaleD _ _ _ 3 (@Cash.Proof.hpos ℝ q6 (⟨3, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q131 q134 q136)
                                               (Cash.L.negD _ _ _ q140 q110) :); (Cash.L.orClash _ _ _ _ q126 q130 q141 :)
                                             have q143 := @Cash.L.unpackD ℝ q6 q112 Cash.Proof.Kind.eq (Cash.L.refute _ _ q142)
                                             have q144 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) q51 rfl
                                             have q145 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 2⟩) (⟨3, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q9) rfl
                                             have q146 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 2⟩) (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q111) rfl
                                             have q147 := Cash.Proof.mulL _ _ _ _ _ _ q145 q146 (@Cash.Proof.aj ℝ _ _ q120)
                                             let q148 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
                                             have q149 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨3, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node q148 q120)
                                             have q150 := Cash.Proof.heqMul _ _ _ q143 (Cash.Proof.mulL _ _ _ _ _ _ q144 q147 q149)
                                             have q151 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q6 10)
                                             have q152 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                             have q153 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                             have q154 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q151 q152) (@Cash.Proof.normNat ℝ q6 10) q153
                                             have q155 := Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                             have q156 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                             have q157 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q154 q155) (@Cash.Proof.normNat ℝ q6 10) q156
                                             have q158 := Cash.Proof.mLeaf _ _ _ (⟨10000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q61) rfl
                                             have q159 := Cash.Proof.normMul _ _ _ _ _ q157 (@Cash.Proof.normAtom ℝ q6 r.p) q158
                                             have q160 := @Cash.Proof.cLeaf ℝ q6 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have q161 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ _ _) q160
                                             have q162 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨10000000, 0, 0⟩ q61) q14
                                             have q163 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q159 q161 q162) (And.right (Cash.L.Rules.exp (10 ^ 7 * r.p)))
                                             have q164 := Cash.Proof.mLeaf _ _ _ (⟨10000000, 0, 0⟩) (⟨1, 0, 9999999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q61) rfl
                                             have q165 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 9999999⟩) (⟨0, 1, 9999999⟩) (@Cash.Proof.epsR ℝ q6 q13) rfl
                                             have q166 := Cash.Proof.mulL _ _ _ _ _ _ q164 q165 (@Cash.Proof.aj ℝ _ q66 _)
                                             have q167 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 9999999⟩) rfl) q166 (Cash.L.packD _ _ q163)
                                             have q168 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q66 (Cash.Proof.leaf ⟨0, 1, 9999999⟩ q13)) Cash.Proof.Kind.eq q167
                                             have q169 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10000000, 0⟩) (⟨0, 10000000, 0⟩) (@Cash.Proof.epsR ℝ q6 q61) rfl
                                             have q170 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 9999999⟩) (⟨0, 10000000, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q13) rfl
                                             have q171 := Cash.Proof.mulL _ _ _ _ _ _ q169 q170 (@Cash.Proof.aj ℝ _ _ q39)
                                             have q172 := @Cash.Proof.cLeaf ℝ q6 q111 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have q173 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (log q4)) q172
                                             have q174 := Cash.Proof.mLeaf _ _ _ (⟨256, 0, 0⟩) (⟨1, 0, 0⟩) (⟨256, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q61) rfl
                                             have q175 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 256) (@Cash.Proof.normAtom ℝ q6 r.p) q174
                                             have q176 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨256, 0, 0⟩ q61) q135
                                             have q177 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q175 q173 q176) (And.right (Cash.L.Rules.exp (256 * r.p)))
                                             have q178 := Cash.Proof.mLeaf _ _ _ (⟨256, 0, 0⟩) (⟨1, 0, 255⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q61) rfl
                                             have q179 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 255⟩) (⟨0, 1, 255⟩) (@Cash.Proof.epsR ℝ q6 q111) rfl
                                             have q180 := Cash.Proof.mulL _ _ _ _ _ _ q178 q179 (@Cash.Proof.aj ℝ _ q66 _)
                                             have q181 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 255⟩) rfl) q180 (Cash.L.packD _ _ q177)
                                             have q182 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q66 (Cash.Proof.leaf ⟨0, 1, 255⟩ q111)) Cash.Proof.Kind.eq q181
                                             have q183 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨256, 0, 0⟩) (⟨256, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q61) rfl
                                             have q184 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 255⟩) (⟨256, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q111) rfl
                                             have q185 := Cash.Proof.heqMul _ _ _ q182 (Cash.Proof.mulL _ _ _ _ _ _ q183 q184 q176)
                                             have q186 := @Cash.Proof.aLeaf ℝ q6 q61 (⟨0, 10000000, 0⟩) (⟨256, 0, 0⟩) (⟨0, 9999744, 0⟩) rfl
                                             let q187 := Cash.Proof.leaf ⟨0, 9999744, 0⟩ q61
                                             let q188 := Cash.Proof.node q39 q135
                                             have q189 := Cash.Proof.both _ _ _ _ _ _ _ q186 (@Cash.Proof.aj ℝ q6 q39 q135) (@Cash.Proof.aj ℝ q6 q187 q188)
                                             have q190 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q168 q171) q185 q189
                                             have q191 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨3, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q187
                                             have q192 := @Cash.Proof.right1 ℝ _ q39 q135 q120 Cash.Proof.z q39 q172 (@Cash.Proof.azr ℝ q6 q39)
                                             let q193 := Cash.Proof.node q148 q39
                                             have q194 := @Cash.Proof.left1 ℝ _ q148 q120 q188 q39 q193 q192 (@Cash.Proof.aj ℝ q6 q148 q39)
                                             have q195 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q187 (Cash.Proof.leaf ⟨3, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q193
                                             have q196 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q150 q190 (Cash.Proof.both _ _ _ _ _ _ _ q191 q194 q195)
                                             have q197 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q109 q196 (@Cash.Proof.right0 ℝ _ _ q193 _ _ q193 (@Cash.Proof.both ℝ _ q83 _ q187 _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q61 _ _
                                               (@Eq.refl Bool true)) q122 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.azl ℝ _ q193))
                                             have q198 := @Cash.Proof.cLeaf ℝ q6 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have q199 := Cash.Proof.both _ _ _ _ _ _ _ q198 q38 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                             have q201 := fun (q1 : ¬8 * q4 ≤ radius r) => have q25 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q24 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q30 := (Cash.L.posScaleD _ _ _ 1
                                               (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 7⟩) rfl) q29 (Cash.L.packD _ _ q25) :); have q34 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨8, 0, 0⟩) rfl) q33 q30 :); have q43 := (fun
                                               (q5 : Cash.L.D q15 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q8) q35 q37 q40 _ 1 _ _ q41 (Cash.L.packD _ _ q16) q34 q5 (@Eq.refl Bool true) :);
                                               have q44 := (@Cash.L.unpackD ℝ q6 q15 Cash.Proof.Kind.gt (Cash.L.refute _ _ q43) :); have q200 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q44 q197 q199 :); (Cash.Proof.hfalse q200 :)
                                             exact Classical.byContradiction q201)
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 254)
   let q4 := rexp (256 * r.p)
   have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
   let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q7 := Cash.Proof.pre q4 1 Cash.Proof.eps
   have q8 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q7) (@Eq.refl Bool true)
   have q9 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 3) (@Cash.Proof.normAtom ℝ q6 q4) q8
   let q10 := Cash.Proof.leaf ⟨3, 0, 0⟩ q7
   have q11 := @Cash.Proof.ajs ℝ q6 q10 (Cash.Proof.leaf ⟨4, 0, 0⟩ Cash.Proof.eps)
   have q12 := Cash.Proof.normAdd _ _ _ _ _ q9 (@Cash.Proof.normNat ℝ q6 4) q11
   let q13 := Cash.Proof.pre (radius r) 1 Cash.Proof.eps
   have q14 := @Cash.Proof.cLeaf ℝ q6 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (radius r)) q14
   have q16 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨4, 0, 0⟩ Cash.Proof.eps) q10) (Cash.Proof.leaf ⟨0, 1, 0⟩ q13)
   have q18 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q6) q18
   have q20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q19 (@Cash.Proof.ajs ℝ _ _ _)
   have q21 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q20 a
   have q22 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨5, 0, 0⟩) (⟨0, 5, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q7) (@Eq.refl Bool true)
   let q24 := Cash.Proof.leaf ⟨5, 0, 0⟩ q7
   have q25 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 5, 0⟩ Cash.Proof.eps) q24
   have q26 := Cash.Proof.hmul _ _ _ _ _ q21 (@Cash.Proof.hpos ℝ q6 (⟨5, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q22 q23 q25)
   have q27 := @Cash.Proof.aLeaf ℝ q6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 5, 0⟩) (⟨0, 4, 0⟩) rfl
   have q28 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 4, 0⟩ Cash.Proof.eps) q24
   have q29 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨0, 5, 0⟩ Cash.Proof.eps) q24 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 4, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf
     ⟨0, 4, 0⟩ Cash.Proof.eps) q24) q27 q28
   have q30 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 0⟩) rfl) q26 q29
   have q31 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
   have q32 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q7) rfl
   have q33 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
   have q34 := @Cash.Proof.normMul ℝ _ 8 q4 (Cash.Proof.leaf ⟨8, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q7) (Cash.Proof.leaf ⟨8, 0, 0⟩ q7) (@Cash.Proof.normNat ℝ q6 8) (@Cash.Proof.normAtom ℝ q6 q4) q32
   have q35 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q13) (Cash.Proof.leaf ⟨0, 8, 0⟩ q7)
   have q36 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (radius r)) (Cash.Proof.normNeg _ _ _ q34 q31) q35
   have q37 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q36 b
   have q38 := @Cash.Proof.aLeaf ℝ q6 q7 (⟨5, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 3, 0⟩) rfl
   let q39 := Cash.Proof.leaf ⟨0, 3, 0⟩ q7
   have q40 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 4, 0⟩ Cash.Proof.eps) q39
   have q41 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 4, 0⟩ Cash.Proof.eps) q39) (Cash.Proof.leaf ⟨1, 0, 0⟩ q13)
   have q42 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q38 q40) q41
   have q43 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q30 q37 q42
   have q45 := fun (q1 : ¬3 * q4 + 4 ≤ radius r) => have q17 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q12 q15 q16) (@Cash.Proof.negLE ℝ _ _ _ q1) :);
     have q44 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q17 q43 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ q10 _ q39 _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q7 _ _
     (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.cLeaf ℝ _ q13 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q44 :)
   exact Classical.byContradiction q45)

set_option maxHeartbeats 4000000 in
lemma coarse_size : Fintype.card r.coarse.I ≤ exp (600*r.p) := by
  refine r.coarse.short.trans ?_
  dsimp only [coarse]
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 4)
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 254)
   let q4 := r.p
   let q5 := rexp (256 * q4)
   let q6 := 6 * (q5 / gap r)
   have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 598)
   let q8 := 600 * q4
   let q9 := rexp q8
   let q10 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q11 := @Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)
   have q12 := @Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
   have q13 := @Cash.Proof.epsL ℝ q10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q14 := Cash.Proof.mLeaf _ _ _ (⟨125000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨125000, 0, 0⟩) q13 rfl
   have q15 := @Cash.Proof.epsL ℝ q10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q16 := Cash.Proof.mLeaf _ _ _ (⟨198121, 0, 0⟩) (⟨1, 0, 0⟩) (⟨198121, 0, 0⟩) q15 rfl
   have q17 := @Cash.Proof.cLeaf ℝ q10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 125000, 0⟩) (⟨125000, 0, 0⟩) rfl
   have q18 := @Cash.Proof.azr ℝ q10 (Cash.Proof.leaf ⟨198121, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q19 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q11 q12 (@Cash.Proof.hpos ℝ q10 (⟨3, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q10 (⟨2, 0, 0⟩) rfl) q14 q16 (Cash.Proof.left1 _ _ _ _ _ q17 q18) (@Eq.refl Bool true)
   have q20 := @Cash.Proof.epsR ℝ q10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q21 := Cash.Proof.mLeaf _ _ _ (⟨198121, 0, 0⟩) (⟨1, 0, 198120⟩) (⟨1, 0, 0⟩) q20 rfl
   have q22 := @Cash.Proof.epsR ℝ q10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q23 := Cash.Proof.mLeaf _ _ _ (⟨0, 125000, 0⟩) (⟨1, 0, 198120⟩) (⟨0, 125000, 198120⟩) q22 rfl
   have q24 := Cash.Proof.mulL _ _ _ _ _ _ q21 q23 (@Cash.Proof.aj ℝ _ _ _)
   have q25 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q10 (⟨1, 0, 198120⟩) rfl) q24 (Cash.L.packD _ _ q19)
   have q26 := @Cash.L.unpackD ℝ q10 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 125000, 198120⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q25
   have q27 := @Cash.Proof.hpos ℝ q10 (⟨100000000, 0, 69314718⟩) rfl
   have q28 := @Cash.Proof.cLeaf ℝ q10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q29 := @Cash.Proof.azr ℝ q10 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
   have q30 := Cash.L.log2Upper _ _ q12 (Cash.Proof.left1 _ _ _ _ _ q28 q29)
   have q31 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps) rfl
   have q32 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q20 rfl
   have q33 := Cash.Proof.mulL _ _ _ _ _ _ q31 q32 (@Cash.Proof.aj ℝ _ _ _)
   have q34 := Cash.L.posScaleD _ _ _ 1 q27 q33 (Cash.L.packD _ _ q30)
   have q35 := @Cash.L.unpackD ℝ q10 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q34
   have q36 := @Cash.Proof.hpos ℝ q10 (⟨15833283533746808772667, 0, 128649999999⟩) rfl
   have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨15833283533746808772667, 0, 128649999999⟩) (⟨15833283533746808772667, 0, 128649999999⟩) (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps) rfl
   have q38 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨15833283533746808772667, 0, 128649999999⟩) (⟨0, 456851986480586, 2572⟩) q20 rfl
   have q39 := Cash.Proof.mulL _ _ _ _ _ _ q37 q38 (@Cash.Proof.aj ℝ _ _ _)
   have q40 := @Cash.Proof.hpos ℝ q10 (⟨50000000, 0, 34657358⟩) rfl
   have q41 := @Cash.Proof.cLeaf ℝ q10 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
   have q42 := @Cash.Proof.azl ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q43 := Cash.L.log2Lower _ _ q12 (Cash.Proof.left0 _ _ _ _ _ q41 q42)
   have q44 := @Cash.Proof.cLeaf ℝ q10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q45 := Cash.Proof.both _ _ _ _ _ _ _ q41 q44 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   have q46 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps) rfl
   have q47 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q20 rfl
   have q48 := Cash.Proof.mulL _ _ _ _ _ _ q46 q47 (@Cash.Proof.aj ℝ _ _ _)
   have q49 := Cash.L.posScaleD _ _ _ 2 q40 q48 (Cash.L.negD _ _ 1 q45 (Cash.L.packD _ _ q43))
   have q50 := @Cash.Proof.cLeaf ℝ q10 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q51 := @Cash.Proof.cLeaf ℝ q10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
   have q52 := Cash.Proof.both _ _ _ _ _ _ _ q50 q51 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   have q53 := @Cash.L.unpackD ℝ q10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q52 q49)
   have q54 := @Cash.Proof.hpos ℝ q10 (⟨110832983136227661408669, 0, 900549999999⟩) rfl
   have q55 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨110832983136227661408669, 0, 900549999999⟩) (⟨0, 110832983136227661408669, 900549999999⟩) (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps) rfl
   have q56 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨110832983136227661408669, 0, 900549999999⟩) (⟨35177602958682001, 0, 198120⟩) q20 rfl
   have q57 := Cash.Proof.mulL _ _ _ _ _ _ q55 q56 (@Cash.Proof.aj ℝ _ _ _)
   let q58 := Cash.Proof.pre q4 1 Cash.Proof.eps
   have q59 := Cash.Proof.mLeaf _ _ _ (⟨600, 0, 0⟩) (⟨1, 0, 0⟩) (⟨600, 0, 0⟩) (@Cash.Proof.epsL ℝ q10 q58) rfl
   have q60 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q10 600) (@Cash.Proof.normAtom ℝ q10 q4) q59
   let q61 := Cash.Proof.pre (log q9) 1 Cash.Proof.eps
   have q62 := @Cash.Proof.cLeaf ℝ q10 q61 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q63 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q10 (log q9)) q62
   let q64 := Cash.Proof.leaf ⟨0, 1, 0⟩ q61
   have q65 := @Cash.Proof.ajs ℝ q10 (Cash.Proof.leaf ⟨600, 0, 0⟩ q58) q64
   have q66 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q60 q63 q65) (And.right (Cash.L.Rules.exp q8))
   have q67 := @Cash.Proof.cLeaf ℝ q10 q61 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q68 := @Cash.Proof.cLeaf ℝ q10 q58 (⟨600, 0, 0⟩) (⟨0, 600, 0⟩) rfl
   have q69 := Cash.Proof.both _ _ _ _ _ _ _ q67 q68 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   let q70 := Cash.Proof.leaf ⟨1, 0, 0⟩ q61
   have q71 := @Cash.L.unpackD ℝ q10 (Cash.Proof.node q70 (Cash.Proof.leaf ⟨0, 600, 0⟩ q58)) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q69 (Cash.L.packD _ _ q66))
   have q72 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨125000, 0, 198120⟩) (⟨125000, 0, 198120⟩) (@Cash.Proof.epsR ℝ q10 q61) rfl
   have q73 := Cash.Proof.mLeaf _ _ _ (⟨0, 600, 0⟩) (⟨125000, 0, 198120⟩) (⟨0, 75000000, 198120⟩) (@Cash.Proof.epsR ℝ q10 q58) rfl
   have q74 := Cash.Proof.mulL _ _ _ _ _ _ q72 q73 (@Cash.Proof.aj ℝ _ _ _)
   have q75 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q53 q54 q57) (Cash.Proof.heqMul _ _ _ q71 q74) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _)
     (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   let q77 := rexp (-256 * q4)
   let q78 := Cash.Proof.pre q77⁻¹ 1 Cash.Proof.eps
   let q79 := Cash.Proof.pre q5 1 q78
   let q80 := Cash.Proof.leaf ⟨6, 0, 0⟩ q79
   let q81 := Cash.Proof.pre (Cash.L.Lg q80) 1 Cash.Proof.eps
   let q82 := Cash.Proof.leaf ⟨0, 1, 0⟩ q81
   let q83 := Cash.Proof.leaf ⟨1, 0, 0⟩ q79
   let q84 := Cash.Proof.pre (Cash.L.Lg q83) 1 Cash.Proof.eps
   let q85 := Cash.Proof.leaf ⟨1, 0, 0⟩ q84
   let q86 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node q82 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))) q85
   have q87 := Cash.Proof.mLeaf _ _ _ (⟨6, 0, 0⟩) (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) (@Cash.Proof.epsL ℝ q10 q79) rfl
   have q88 := @Cash.Proof.cLeaf ℝ q10 q84 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q89 := @Cash.Proof.cLeaf ℝ q10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q90 := Cash.Proof.leaf ⟨1, 0, 0⟩ q81
   have q91 := Cash.Proof.left1 _ _ _ _ _ q89 (@Cash.Proof.azr ℝ q10 q90)
   have q92 := Cash.Proof.both _ _ _ _ _ _ _ q28 q91 (@Cash.Proof.azl ℝ q10 q90)
   have q93 := Cash.Proof.both _ _ _ _ _ _ _ q92 q88 (@Cash.Proof.azr ℝ q10 q90)
   have q94 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps) rfl
   have q95 := Cash.L.assemble _ _ _ _ _ _ q12 q11 (@Cash.Proof.hpos ℝ q10 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q10 (⟨3, 0, 0⟩) rfl) q94 (@Cash.Proof.aj ℝ _ _ _)
   have q96 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q85
   have q97 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q95 (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q83) (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q80) q87 q96 q93
   have q98 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) (⟨6, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q79) rfl
   have q100 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q5 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q5) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q10 Cash.Proof.z))
     (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (256 * q4)))
   have q102 := And.right (And.right (@Cash.Rules.inv_rule ℝ q10 q77))
   let q108 := Cash.Proof.pre q77 1 Cash.Proof.eps
   have q109 := @Cash.Proof.cLeaf ℝ q10 q108 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q110 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q10 q77) q109
   have q111 := @Cash.Proof.azl ℝ q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ q108)
   have q112 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q10) q110 q111
   have q114 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q77 _ _ _ _ (@Cash.Proof.normAtom ℝ q10 q77) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q10) (@Cash.Proof.azl ℝ q10 Cash.Proof.z))
     (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (-256 * q4)))
   have q116 := fun (q107 : q77 ≤ 0) => have q113 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q112 q107 :); have q115 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q113) (Cash.L.negD _ _ 1 q109 (Cash.L.packD _ _ q114)) :);
     (Cash.L.botD _ q115 :)
   have q117 := fun (q101 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q78) 6) => have q106 := (fun (q103 : 0 < q77⁻¹) => have q104 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _)
     (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q10 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q103 :); have q105 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q104) q101 :); (Cash.L.botD _ q105 :) :);
     (Or.elim (And.left q102) q106 q116 :)
   have q118 := Cash.Proof.preL q5 _ _ _ 1 (@Cash.Proof.epsL ℝ q10 q78)
   have q119 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q118 rfl
   have q121 := fun (q99 : Cash.L.D q83 6) => Cash.L.Product.conflict _ _ _ q119 1 _ _ (Cash.L.packD _ _ q100) (Cash.L.refute _ _ q117) q99 (@Eq.refl Bool true)
   have q122 := @Cash.L.weaken ℝ _ q83 1 3 rfl (Cash.L.refute _ _ q121)
   have q123 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q10 (⟨6, 0, 0⟩) rfl) q98 q122
   have q124 := @Cash.Proof.cLeaf ℝ q10 q84 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q125 := @Cash.Proof.cLeaf ℝ q10 q81 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q126 := @Cash.Proof.cLeaf ℝ q10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q127 := Cash.Proof.both _ _ _ _ _ _ _ q125 q126 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   have q128 := Cash.Proof.both _ _ _ _ _ _ _ q44 q127 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   have q129 := Cash.Proof.both _ _ _ _ _ _ _ q128 q124 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   have q131 := fun (q76 : Cash.L.D q86 3) => Cash.L.orClash _ _ _ _ q97 q123 (Cash.L.negD _ _ _ q129 q76)
   have q132 := @Cash.L.unpackD ℝ q10 q86 Cash.Proof.Kind.eq (Cash.L.refute _ _ q131)
   have q133 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨125000, 0, 198120⟩) (⟨125000, 0, 198120⟩) q20 rfl
   have q134 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨125000, 0, 198120⟩) (⟨0, 125000, 198120⟩) (@Cash.Proof.epsR ℝ q10 q81) rfl
   have q135 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨125000, 0, 198120⟩) (⟨125000, 0, 198120⟩) q22 rfl
   have q136 := Cash.Proof.mulL _ _ _ _ _ _ q134 q135 (@Cash.Proof.aj ℝ _ _ _)
   have q137 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨125000, 0, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 125000, 198120⟩ q81) (Cash.Proof.leaf
     ⟨125000, 0, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
   have q138 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨125000, 0, 198120⟩) (⟨125000, 0, 198120⟩) (@Cash.Proof.epsR ℝ q10 q84) rfl
   have q139 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q133 q136 q137) q138 (@Cash.Proof.aj ℝ _ _ _)
   have q140 := Cash.Proof.both _ _ _ _ _ _ _ q62 q125 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   have q142 := Cash.Proof.left0 _ _ _ _ _ q67 (@Cash.Proof.azl ℝ q10 q90)
   have q143 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q10 (⟨6, 0, 0⟩) rfl) q98 (@Cash.L.topD ℝ q10 q83)
   have q144 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q9 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q9) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q10) (@Cash.Proof.azl ℝ q10 Cash.Proof.z))
     (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp q8))
   have q145 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q10 6) (@Eq.trans ℝ _ _ q83 (@Cash.Rules.div_rule ℝ _ q5 q77) (@Cash.Proof.normMul ℝ _ q5 _ _ _ q83 (@Cash.Proof.normAtom ℝ _ q5) (@Cash.Proof.normAtom ℝ _ _) q119)) q87
   let q146 := Cash.Proof.pre q9 1 Cash.Proof.eps
   have q147 := @Cash.Proof.cLeaf ℝ q10 q146 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q148 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q10 q9) q147
   let q149 := Cash.Proof.leaf ⟨0, 1, 0⟩ q146
   have q150 := Cash.Proof.normSub q6 _ _ _ _ q145 q148 (@Cash.Proof.aj ℝ q10 q80 q149)
   have q152 := Cash.Proof.mLeaf _ _ _ (⟨6, 0, 0⟩) (⟨1, 0, 5⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q10 q79) rfl
   have q153 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 5⟩) (⟨0, 1, 5⟩) (@Cash.Proof.epsR ℝ q10 q146) (@Eq.refl Bool true)
   let q154 := Cash.Proof.leaf ⟨0, 1, 5⟩ q146
   have q155 := Cash.Proof.mulL _ _ _ _ _ _ q152 q153 (@Cash.Proof.aj ℝ q10 q83 q154)
   have q157 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 5⟩) (⟨6, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q10 q146) rfl
   have q158 := @Cash.Proof.mulL ℝ _ q83 q154 (Cash.Proof.leaf ⟨6, 0, 0⟩ Cash.Proof.eps) q80 q149 (Cash.Proof.node q80 q149) q98 q157 (@Cash.Proof.aj ℝ q10 q80 q149)
   have q160 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q10 q9) (@Cash.Proof.normAtom ℝ q10 (log q9))
   have q161 := @Cash.Proof.cLeaf ℝ q10 q146 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q162 := @Cash.Proof.left1 ℝ _ q80 q149 (Cash.Proof.leaf ⟨1, 0, 0⟩ q146) Cash.Proof.z q80 q161 (@Cash.Proof.azr ℝ q10 q80)
   have q166 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨125000, 0, 198120⟩) (⟨0, 125000, 198120⟩) (@Cash.Proof.epsR ℝ q10 q61) rfl
   have q167 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨125000, 0, 198120⟩) (⟨125000, 0, 198120⟩) (@Cash.Proof.epsR ℝ q10 q81) rfl
   have q168 := Cash.Proof.mulL _ _ _ _ _ _ q166 q167 (@Cash.Proof.aj ℝ _ _ _)
   let q170 := Cash.Proof.leaf ⟨0, 125000, 198120⟩ q61
   have q171 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨125000, 0, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q170
   have q172 := @Cash.Proof.cLeaf ℝ q10 q81 (⟨0, 125000, 198120⟩) (⟨125000, 0, 198120⟩) rfl
   have q173 := @Cash.Proof.azl ℝ q10 (Cash.Proof.leaf ⟨125000, 0, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   let q174 := Cash.Proof.node (Cash.Proof.leaf ⟨125000, 0, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q170
   have q175 := @Cash.Proof.aj ℝ q10 q174 (Cash.Proof.leaf ⟨125000, 0, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q176 := Cash.Proof.both _ _ _ _ _ _ _ q171 (Cash.Proof.left0 _ _ _ _ _ q172 q173) q175
   let q177 := Cash.Proof.leaf ⟨125000, 0, 198120⟩ q84
   have q178 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q174 (Cash.Proof.leaf ⟨125000, 0, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q177
   have q180 := @Cash.Proof.aLeaf ℝ q10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨35177602958682001, 0, 198120⟩) (⟨125000, 0, 198120⟩) (⟨456851986478013, 0, 2572⟩) rfl
   have q181 := @Cash.Proof.cLeaf ℝ q10 q61 (⟨125000, 0, 198120⟩) (⟨0, 125000, 198120⟩) rfl
   have q182 := Cash.Proof.both _ _ _ _ _ _ _ q180 q181 (@Cash.Proof.azr ℝ _ _)
   have q183 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨456851986478013, 0, 2572⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨125000, 0, 198120⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q184 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨0, 110832983136227661408669, 900549999999⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨456851986478013, 0, 2572⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨125000, 0, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
   have q185 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q182 q183) q184
   let q186 := Cash.Proof.leaf ⟨0, 75000000, 198120⟩ q58
   let q187 := Cash.Proof.node q186 q177
   have q188 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 110832983136227661408669, 900549999999⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨456851986478013, 0, 2572⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨125000, 0, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))) q187
   have q189 := Cash.Proof.both _ _ _ _ _ _ _ q185 (@Cash.Proof.aj ℝ q10 q186 q177) q188
   have q191 := @Cash.Proof.aLeaf ℝ q10 Cash.Proof.eps (⟨15833283533746808772667, 0, 128649999999⟩) (⟨0, 110832983136227661408669, 900549999999⟩) (⟨32000000, 0, 18010⟩) rfl
   have q192 := @Cash.Proof.aLeaf ℝ q10 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 456851986480586, 2572⟩) (⟨456851986478013, 0, 2572⟩) (⟨0, 1, 0⟩) rfl
   have q193 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨125000, 0, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q194 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨32000000, 0, 18010⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     (Cash.Proof.leaf ⟨125000, 0, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
   have q195 := Cash.Proof.both _ _ _ _ _ _ _ q191 (Cash.Proof.right0 _ _ _ _ _ q192 q193) q194
   have q196 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node (Cash.Proof.leaf ⟨32000000, 0, 18010⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨125000, 0, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))) q187
   have q198 := @Cash.Proof.cLeaf ℝ q10 Cash.Proof.eps (⟨256, 0, 0⟩) (⟨0, 256, 0⟩) rfl
   have q199 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q10 256) q198
   have q200 := Cash.Proof.mLeaf _ _ _ (⟨0, 256, 0⟩) (⟨1, 0, 0⟩) (⟨0, 256, 0⟩) (@Cash.Proof.epsL ℝ q10 q58) rfl
   have q201 := Cash.Proof.normMul _ _ _ _ _ q199 (@Cash.Proof.normAtom ℝ q10 q4) q200
   let q202 := Cash.Proof.pre (log q77) 1 Cash.Proof.eps
   have q203 := @Cash.Proof.cLeaf ℝ q10 q202 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q204 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q10 (log q77)) q203
   let q205 := Cash.Proof.leaf ⟨0, 256, 0⟩ q58
   let q206 := Cash.Proof.leaf ⟨0, 1, 0⟩ q202
   have q207 := Cash.Proof.normSub _ _ _ _ _ q201 q204 (@Cash.Proof.ajs ℝ q10 q205 q206)
   have q208 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q207 (And.right (Cash.L.Rules.exp (-256 * q4)))
   have q209 := @Cash.Proof.cLeaf ℝ q10 q202 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q210 := @Cash.Proof.cLeaf ℝ q10 q58 (⟨0, 256, 0⟩) (⟨256, 0, 0⟩) rfl
   let q211 := Cash.Proof.leaf ⟨1, 0, 0⟩ q202
   let q212 := Cash.Proof.leaf ⟨256, 0, 0⟩ q58
   have q213 := @Cash.Proof.both ℝ _ q206 q205 q211 q212 Cash.Proof.z Cash.Proof.z Cash.Proof.z q209 q210 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   have q214 := @Cash.L.unpackD ℝ q10 (Cash.Proof.node q211 q212) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q213 (Cash.L.packD _ _ q208))
   have q215 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨125000, 0, 198120⟩) (⟨125000, 0, 198120⟩) (@Cash.Proof.epsR ℝ q10 q202) (@Eq.refl Bool true)
   have q216 := Cash.Proof.mLeaf _ _ _ (⟨256, 0, 0⟩) (⟨125000, 0, 198120⟩) (⟨32000000, 0, 198120⟩) (@Cash.Proof.epsR ℝ q10 q58) rfl
   let q217 := Cash.Proof.leaf ⟨32000000, 0, 198120⟩ q58
   have q218 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨125000, 0, 198120⟩ q202) q217
   have q219 := Cash.Proof.heqMul _ _ _ q214 (Cash.Proof.mulL _ _ _ _ _ _ q215 q216 q218)
   let q220 := log q77⁻¹
   let q221 := Cash.Proof.pre q220 1 Cash.Proof.eps
   have q222 := @Cash.Proof.cLeaf ℝ q10 q221 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q223 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q10 q220) q222
   let q224 := Cash.Proof.leaf ⟨0, 1, 0⟩ q221
   have q225 := Cash.Proof.normSub _ _ _ _ _ q204 q223 (@Cash.Proof.aj ℝ q10 q206 q224)
   have q226 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q225 (And.right (And.right (Cash.L.Rules.inv q77)))
   have q227 := @Cash.Proof.cLeaf ℝ q10 q221 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q228 := Cash.Proof.leaf ⟨1, 0, 0⟩ q221
   have q229 := @Cash.Proof.both ℝ _ q206 q224 q211 q228 Cash.Proof.z Cash.Proof.z Cash.Proof.z q209 q227 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   have q230 := @Cash.L.unpackD ℝ q10 (Cash.Proof.node q211 q228) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q229 (Cash.L.packD _ _ q226))
   have q231 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 125000, 198120⟩) (⟨0, 125000, 198120⟩) (@Cash.Proof.epsR ℝ q10 q202) rfl
   have q232 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 125000, 198120⟩) (⟨0, 125000, 198120⟩) (@Cash.Proof.epsR ℝ q10 q221) (@Eq.refl Bool true)
   have q233 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨0, 125000, 198120⟩ q202) (Cash.Proof.leaf ⟨0, 125000, 198120⟩ q221)
   have q234 := Cash.Proof.heqMul _ _ _ q230 (Cash.Proof.mulL _ _ _ _ _ _ q231 q232 q233)
   have q235 := Cash.Proof.hadd _ _ _ _ _ q219 q234 (@Cash.Proof.left0 ℝ _ _ q217 _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q202 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ q217))
   have q236 := Cash.Proof.mLeaf _ _ _ (⟨256, 0, 0⟩) (⟨1, 0, 0⟩) (⟨256, 0, 0⟩) (@Cash.Proof.epsL ℝ q10 q58) rfl
   have q237 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q10 256) (@Cash.Proof.normAtom ℝ q10 q4) q236
   let q238 := Cash.Proof.pre (log q5) 1 Cash.Proof.eps
   have q239 := @Cash.Proof.cLeaf ℝ q10 q238 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q240 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q10 (log q5)) q239
   let q241 := Cash.Proof.leaf ⟨0, 1, 0⟩ q238
   have q242 := Cash.Proof.normSub _ _ _ _ _ q237 q240 (@Cash.Proof.ajs ℝ q10 q212 q241)
   have q243 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q242 (And.right (Cash.L.Rules.exp (256 * q4)))
   have q244 := @Cash.Proof.cLeaf ℝ q10 q238 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q245 := @Cash.Proof.cLeaf ℝ q10 q58 (⟨256, 0, 0⟩) (⟨0, 256, 0⟩) rfl
   let q246 := Cash.Proof.leaf ⟨1, 0, 0⟩ q238
   have q247 := @Cash.Proof.both ℝ _ q241 q212 q246 q205 Cash.Proof.z Cash.Proof.z Cash.Proof.z q244 q245 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   have q248 := @Cash.L.unpackD ℝ q10 (Cash.Proof.node q246 q205) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q247 (Cash.L.packD _ _ q243))
   have q249 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 125000, 198120⟩) (⟨0, 125000, 198120⟩) (@Cash.Proof.epsR ℝ q10 q238) (@Eq.refl Bool true)
   have q250 := Cash.Proof.mLeaf _ _ _ (⟨0, 256, 0⟩) (⟨0, 125000, 198120⟩) (⟨32000000, 0, 198120⟩) (@Cash.Proof.epsR ℝ q10 q58) rfl
   have q251 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨0, 125000, 198120⟩ q238) q217
   have q252 := Cash.Proof.heqMul _ _ _ q248 (Cash.Proof.mulL _ _ _ _ _ _ q249 q250 q251)
   have q253 := @Cash.Proof.cLeaf ℝ q10 Cash.Proof.eps (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
   have q254 := @Cash.Proof.cLeaf ℝ q10 q58 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q255 := Cash.Proof.both _ _ _ _ _ _ _ q253 q254 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   have q256 := @Cash.Proof.cLeaf ℝ q10 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
   have q257 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q10 32) q256
   have q258 := @Cash.Proof.ajs ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q58) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
   have q259 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 q4) q257 q258
   have q260 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q259 (big r)
   have q261 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps) rfl
   have q262 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 31⟩) (⟨0, 1, 31⟩) (@Cash.Proof.epsR ℝ q10 q58) rfl
   have q263 := Cash.Proof.mulL _ _ _ _ _ _ q261 q262 (@Cash.Proof.aj ℝ _ _ _)
   have q264 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q10 (⟨1, 0, 31⟩) rfl) q263 (Cash.L.negD _ _ 5 q255 (Cash.L.packD _ _ q260))
   have q265 := @Cash.Proof.cLeaf ℝ q10 q58 (⟨0, 1, 31⟩) (⟨1, 0, 31⟩) rfl
   have q266 := Cash.Proof.both _ _ _ _ _ _ _ q50 q265 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   have q267 := @Cash.L.unpackD ℝ q10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 31⟩ q58)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q266 q264)
   have q268 := @Cash.Proof.hpos ℝ q10 (⟨32000000, 0, 18010⟩) rfl
   have q269 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨32000000, 0, 18010⟩) (⟨0, 32000000, 18010⟩) (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps) rfl
   have q270 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 31⟩) (⟨32000000, 0, 18010⟩) (⟨1000000, 0, 18010⟩) (@Cash.Proof.epsR ℝ q10 q58) rfl
   have q271 := Cash.Proof.mulL _ _ _ _ _ _ q269 q270 (@Cash.Proof.aj ℝ _ _ _)
   let q273 := Cash.Proof.node q228 (Cash.Proof.node q246 (Cash.Proof.leaf ⟨0, 1, 0⟩ q84))
   have q274 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkGiven ℝ _ _ q5 _ q246 (@Cash.Proof.normAtom ℝ _ q5) (@Cash.Proof.normAtom ℝ q10 (log q5))) (@Cash.L.linkGiven ℝ _ _ _ _ q228 (@Cash.Proof.invOther ℝ _ q77 q77 _ _
     (@Cash.Proof.normAtom ℝ q10 q77) (@Cash.Proof.normAtom ℝ q10 q77) (@Cash.Proof.normAtom ℝ _ _)) (@Cash.Proof.normAtom ℝ q10 q220)) (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q83) q119 (@Cash.Proof.ajs ℝ q10 q246 q228)
     (@Cash.Proof.both ℝ _ q224 _ q228 q246 _ q85 q85 q227 (@Cash.Proof.left0 ℝ _ q241 q85 q246 _ q85 q244 (@Cash.Proof.azl ℝ _ q85)) (@Cash.Proof.azl ℝ _ q85))
   have q276 := fun (q272 : Cash.L.D q273 3) => Cash.L.orClash _ _ _ _ q274 q122 (@Cash.L.negD ℝ _ q273 _ 3 (@Cash.Proof.both ℝ _ q228 _ q224 _ _ _ _ q222 (@Cash.Proof.both ℝ _ q246 _ q241 q85 _ _ _ q239 q88
     (@Cash.Proof.azl ℝ q10 Cash.Proof.z)) (@Cash.Proof.azl ℝ q10 Cash.Proof.z)) q272)
   have q277 := @Cash.L.unpackD ℝ q10 q273 Cash.Proof.Kind.eq (Cash.L.refute _ _ q276)
   have q278 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨125000, 0, 198120⟩) (⟨125000, 0, 198120⟩) (@Cash.Proof.epsR ℝ q10 q221) rfl
   have q279 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨125000, 0, 198120⟩) (⟨125000, 0, 198120⟩) (@Cash.Proof.epsR ℝ q10 q238) rfl
   have q280 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨125000, 0, 198120⟩) (⟨0, 125000, 198120⟩) (@Cash.Proof.epsR ℝ q10 q84) rfl
   let q281 := Cash.Proof.leaf ⟨125000, 0, 198120⟩ q238
   let q282 := Cash.Proof.leaf ⟨0, 125000, 198120⟩ q84
   have q283 := Cash.Proof.mulL _ _ _ _ _ _ q279 q280 (@Cash.Proof.aj ℝ q10 q281 q282)
   let q284 := Cash.Proof.leaf ⟨125000, 0, 198120⟩ q221
   have q285 := @Cash.Proof.aj ℝ q10 q284 (Cash.Proof.node q281 q282)
   have q286 := Cash.Proof.heqMul _ _ _ q277 (Cash.Proof.mulL _ _ _ _ _ _ q278 q283 q285)
   let q287 := Cash.Proof.leaf ⟨1000000, 0, 18010⟩ q58
   let q288 := Cash.Proof.node q287 q282
   have q289 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q287 q282) (@Cash.Proof.aj ℝ q10 q281 q288)
   let q290 := Cash.Proof.node q281 q288
   have q291 := Cash.Proof.right1 _ _ _ _ _ q289 (@Cash.Proof.aj ℝ q10 q284 q290)
   have q292 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨0, 32000000, 18010⟩ Cash.Proof.eps) (Cash.Proof.node q284 q290)
   have q293 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q267 q268 q271) q286 (Cash.Proof.left1 _ _ _ _ _ q291 q292)
   have q294 := @Cash.Proof.cLeaf ℝ q10 q238 (⟨0, 125000, 198120⟩) (⟨125000, 0, 198120⟩) rfl
   have q295 := @Cash.Proof.aLeaf ℝ q10 q58 (⟨32000000, 0, 198120⟩) (⟨1000000, 0, 18010⟩) (⟨43000000, 0, 198120⟩) rfl
   let q296 := Cash.Proof.leaf ⟨43000000, 0, 198120⟩ q58
   have q297 := Cash.Proof.right0 _ _ _ _ _ q295 (@Cash.Proof.aj ℝ q10 q296 q282)
   let q298 := Cash.Proof.node q296 q282
   have q299 := Cash.Proof.both _ _ _ _ _ _ _ q294 q297 (@Cash.Proof.azl ℝ q10 q298)
   have q300 := Cash.Proof.right1 _ _ _ _ _ q299 (@Cash.Proof.aj ℝ q10 q284 q298)
   have q301 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨0, 32000000, 18010⟩ Cash.Proof.eps) (Cash.Proof.node q284 q298)
   have q302 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q252 q293 (Cash.Proof.right1 _ _ _ _ _ q300 q301)
   have q303 := @Cash.Proof.cLeaf ℝ q10 q221 (⟨0, 125000, 198120⟩) (⟨125000, 0, 198120⟩) rfl
   have q304 := @Cash.Proof.aLeaf ℝ q10 q58 (⟨32000000, 0, 198120⟩) (⟨43000000, 0, 198120⟩) (⟨75000000, 0, 198120⟩) rfl
   let q305 := Cash.Proof.leaf ⟨75000000, 0, 198120⟩ q58
   have q306 := Cash.Proof.right0 _ _ _ _ _ q304 (@Cash.Proof.aj ℝ q10 q305 q282)
   let q307 := Cash.Proof.node q305 q282
   have q308 := Cash.Proof.both _ _ _ _ _ _ _ q303 q306 (@Cash.Proof.azl ℝ q10 q307)
   have q309 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨0, 32000000, 18010⟩ Cash.Proof.eps) q307
   have q310 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ q235 q302 (Cash.Proof.right1 _ _ _ _ _ q308 q309)
   have q313 := fun (q1 : ¬q6 ≤ q9) => have q151 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q150 (Cash.Proof.negLE _ _ _ q1) :); have q156 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q10 (⟨1, 0, 5⟩) rfl) q155
     (Cash.L.packD _ _ q151) :); have q159 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q10 (⟨6, 0, 0⟩) rfl) q158 q156 :); have q164 := (fun (q141 : Cash.L.D (Cash.Proof.node q70 q82) 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _
     (@Cash.L.linkAtom ℝ q10 Cash.L.Rules.realLaw q80) q160 q162 q142 _ 1 _ 6 q143 (Cash.L.packD _ _ q144) q159 (Cash.L.negD _ _ _ q140 q141) (@Eq.refl Bool true) :); have q165 := (@Cash.L.unpackD ℝ q10
     (Cash.Proof.node q64 q90) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q140 (Cash.L.refute _ _ q164)) :); have q169 := (Cash.Proof.hmul _ _ _ _ _ q165 (@Cash.Proof.hpos ℝ q10 (⟨125000, 0, 198120⟩) rfl) q168 :);
     have q179 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q132 q139) q169 (Cash.Proof.left0 _ _ _ _ _ q176 q178) :); have q190 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q75 q179 q189 :);
     have q197 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q35 q36 q39) q190 (Cash.Proof.right0 _ _ _ _ _ q195 q196) :);
     have q311 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q197 q310 (@Cash.Proof.both ℝ _ _ q187 _ q307 _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _))
     (@Cash.Proof.both ℝ _ q186 q177 q305 q282 _ _ _ (@Cash.Proof.cLeaf ℝ _ q58 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q84 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q10 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) :);
     have q312 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q26 q311 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q44 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q10 Cash.Proof.z)) :); (Cash.Proof.hfalse q312 :)
   exact Classical.byContradiction q313)

set_option maxHeartbeats 4000000 in
lemma fine_size : Fintype.card r.fine.I ≤ exp (10^10*r.p) := by
  refine r.fine.short.trans ?_
  dsimp only [fine]
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 4)
   let q3 := 6 * (radius r / eta r)
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   let q5 := r.p
   let q6 := rexp (10 ^ 10 * q5)
   let q7 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q8 := @Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)
   have q9 := @Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
   have q10 := @Cash.Proof.epsL ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q11 := Cash.Proof.mLeaf _ _ _ (⟨125000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨125000, 0, 0⟩) q10 rfl
   have q12 := @Cash.Proof.epsL ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q13 := Cash.Proof.mLeaf _ _ _ (⟨198121, 0, 0⟩) (⟨1, 0, 0⟩) (⟨198121, 0, 0⟩) q12 rfl
   have q14 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 125000, 0⟩) (⟨125000, 0, 0⟩) rfl
   have q15 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨198121, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q16 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q8 q9 (@Cash.Proof.hpos ℝ q7 (⟨3, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) q11 q13 (Cash.Proof.left1 _ _ _ _ _ q14 q15) (@Eq.refl Bool true)
   have q17 := @Cash.Proof.epsR ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q18 := Cash.Proof.mLeaf _ _ _ (⟨198121, 0, 0⟩) (⟨1, 0, 198120⟩) (⟨1, 0, 0⟩) q17 rfl
   have q19 := @Cash.Proof.epsR ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q20 := Cash.Proof.mLeaf _ _ _ (⟨0, 125000, 0⟩) (⟨1, 0, 198120⟩) (⟨0, 125000, 198120⟩) q19 rfl
   have q21 := Cash.Proof.mulL _ _ _ _ _ _ q18 q20 (@Cash.Proof.aj ℝ _ _ _)
   have q22 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 198120⟩) rfl) q21 (Cash.L.packD _ _ q16)
   have q23 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 125000, 198120⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q22
   have q24 := @Cash.Proof.hpos ℝ q7 (⟨100000000, 0, 69314718⟩) rfl
   have q25 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q26 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
   have q27 := Cash.L.log2Upper _ _ q9 (Cash.Proof.left1 _ _ _ _ _ q25 q26)
   have q28 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q29 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q17 rfl
   have q30 := Cash.Proof.mulL _ _ _ _ _ _ q28 q29 (@Cash.Proof.aj ℝ _ _ _)
   have q31 := Cash.L.posScaleD _ _ _ 1 q24 q30 (Cash.L.packD _ _ q27)
   have q32 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q31
   have q33 := @Cash.Proof.hpos ℝ q7 (⟨124627864761223777698504275495359, 0, 9906049999999⟩) rfl
   have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨124627864761223777698504275495359, 0, 9906049999999⟩) (⟨124627864761223777698504275495359, 0, 9906049999999⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q35 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨124627864761223777698504275495359, 0, 9906049999999⟩) (⟨0, 3595999999977602959005122, 198120⟩) q17 rfl
   have q36 := Cash.Proof.mulL _ _ _ _ _ _ q34 q35 (@Cash.Proof.aj ℝ _ _ _)
   have q37 := @Cash.Proof.hpos ℝ q7 (⟨50000000, 0, 34657358⟩) rfl
   have q38 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
   have q39 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q40 := Cash.L.log2Lower _ _ q9 (Cash.Proof.left0 _ _ _ _ _ q38 q39)
   have q41 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q42 := Cash.Proof.both _ _ _ _ _ _ _ q38 q41 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q43 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q44 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q17 rfl
   have q45 := Cash.Proof.mulL _ _ _ _ _ _ q43 q44 (@Cash.Proof.aj ℝ _ _ _)
   have q46 := Cash.L.posScaleD _ _ _ 2 q37 q45 (Cash.L.negD _ _ 1 q42 (Cash.L.packD _ _ q40))
   have q47 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q48 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
   have q49 := Cash.Proof.both _ _ _ _ _ _ _ q47 q48 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q50 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q49 q46)
   have q51 := @Cash.Proof.hpos ℝ q7 (⟨11329805723929434336227661408669, 0, 900549999999⟩) rfl
   have q52 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨11329805723929434336227661408669, 0, 900549999999⟩) (⟨0, 11329805723929434336227661408669, 900549999999⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q53 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨11329805723929434336227661408669, 0, 900549999999⟩) (⟨3595999999977602958682001, 0, 198120⟩) q17 rfl
   have q54 := Cash.Proof.mulL _ _ _ _ _ _ q52 q53 (@Cash.Proof.aj ℝ _ _ _)
   have q55 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q7 10)
   have q56 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q57 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q58 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q55 q56) q57
   have q59 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100000, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q60 := Cash.Proof.powSucc _ _ _ _ _ q58 (@Cash.Proof.normNat ℝ q7 10) q59
   have q61 := Cash.Proof.mLeaf _ _ _ (⟨100000, 0, 0⟩) (⟨100000, 0, 0⟩) (⟨10000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   let q62 := Cash.Proof.pre q5 1 Cash.Proof.eps
   have q63 := Cash.Proof.mLeaf _ _ _ (⟨10000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q62) rfl
   have q64 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q60 q61) (@Cash.Proof.normAtom ℝ q7 q5) q63
   let q65 := log q6
   let q66 := Cash.Proof.pre q65 1 Cash.Proof.eps
   have q67 := @Cash.Proof.cLeaf ℝ q7 q66 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q68 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q65) q67
   let q69 := Cash.Proof.leaf ⟨0, 1, 0⟩ q66
   have q70 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.leaf ⟨10000000000, 0, 0⟩ q62) q69
   have q71 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q64 q68 q70) (And.right (Cash.L.Rules.exp (10 ^ 10 * q5)))
   have q72 := @Cash.Proof.cLeaf ℝ q7 q66 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q73 := @Cash.Proof.cLeaf ℝ q7 q62 (⟨10000000000, 0, 0⟩) (⟨0, 10000000000, 0⟩) rfl
   have q74 := Cash.Proof.both _ _ _ _ _ _ _ q72 q73 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   let q75 := Cash.Proof.leaf ⟨1, 0, 0⟩ q66
   have q76 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q75 (Cash.Proof.leaf ⟨0, 10000000000, 0⟩ q62)) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q74 (Cash.L.packD _ _ q71))
   have q77 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨125000, 0, 198120⟩) (⟨125000, 0, 198120⟩) (@Cash.Proof.epsR ℝ q7 q66) rfl
   have q78 := Cash.Proof.mLeaf _ _ _ (⟨0, 10000000000, 0⟩) (⟨125000, 0, 198120⟩) (⟨0, 1250000000000000, 198120⟩) (@Cash.Proof.epsR ℝ q7 q62) rfl
   have q79 := Cash.Proof.mulL _ _ _ _ _ _ q77 q78 (@Cash.Proof.aj ℝ _ _ _)
   have q80 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q50 q51 q54) (Cash.Proof.heqMul _ _ _ q76 q79) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _)
     (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   let q82 := rexp (10 ^ 7 * q5)
   let q83 := -10 ^ 9 * q5
   let q84 := rexp q83
   let q85 := q84⁻¹
   let q86 := Cash.Proof.pre q85 1 Cash.Proof.eps
   let q87 := Cash.Proof.pre q82 1 q86
   let q88 := Cash.Proof.leaf ⟨6, 0, 0⟩ q87
   let q89 := Cash.Proof.pre (Cash.L.Lg q88) 1 Cash.Proof.eps
   let q90 := Cash.Proof.leaf ⟨0, 1, 0⟩ q89
   let q91 := Cash.Proof.leaf ⟨1, 0, 0⟩ q87
   let q92 := Cash.Proof.pre (Cash.L.Lg q91) 1 Cash.Proof.eps
   let q93 := Cash.Proof.leaf ⟨1, 0, 0⟩ q92
   let q94 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q93
   let q95 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q90) q94
   have q96 := Cash.Proof.mLeaf _ _ _ (⟨6, 0, 0⟩) (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q87) rfl
   have q97 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q98 := Cash.L.assemble _ _ _ _ _ _ q9 q8 (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q7 (⟨3, 0, 0⟩) rfl) q97 (@Cash.Proof.aj ℝ _ _ _)
   have q99 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q93
   have q100 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q94
   let q101 := Cash.Proof.leaf ⟨1, 0, 0⟩ q89
   have q102 := Cash.Proof.left0 _ _ _ _ _ q25 (@Cash.Proof.azl ℝ q7 q101)
   have q103 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q104 := @Cash.Proof.cLeaf ℝ q7 q92 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q105 := Cash.Proof.both _ _ _ _ _ _ _ q103 q104 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q106 := Cash.Proof.both _ _ _ _ _ _ _ q102 q105 (@Cash.Proof.azr ℝ q7 q101)
   have q107 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q98 (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q91) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q88) q96 (Cash.Proof.left1 _ _ _ _ _ q99 q100) q106
   have q108 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) (⟨6, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q87) rfl
   have q110 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q82 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q82) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q7 Cash.Proof.z))
     (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (10 ^ 7 * q5)))
   have q112 := And.right (And.right (@Cash.Rules.inv_rule ℝ q7 q84))
   let q118 := Cash.Proof.pre q84 1 Cash.Proof.eps
   have q119 := @Cash.Proof.cLeaf ℝ q7 q118 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q120 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q84) q119
   have q121 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q118)
   have q122 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q7) q120 q121
   let q124 := log q84
   have q125 := @And.left (0 < q84) (q124 = q83) (Cash.L.Rules.exp q83)
   have q126 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q84 _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q84) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q7) (@Cash.Proof.azl ℝ q7 Cash.Proof.z))
     (@Cash.Proof.azr ℝ _ _)) q125
   have q128 := fun (q117 : q84 ≤ 0) => have q123 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q122 q117 :); have q127 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q123) (Cash.L.negD _ _ 1 q119 (Cash.L.packD _ _ q126)) :);
     (Cash.L.botD _ q127 :)
   have q129 := fun (q111 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q86) 6) => have q116 := (fun (q113 : 0 < q85) => have q114 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q85 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q85)
     (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q113 :); have q115 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q114) q111 :); (Cash.L.botD _ q115 :) :);
     (Or.elim (And.left q112) q116 q128 :)
   have q130 := Cash.Proof.preL q82 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q86)
   have q131 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q130 rfl
   have q133 := fun (q109 : Cash.L.D q91 6) => Cash.L.Product.conflict _ _ _ q131 1 _ _ (Cash.L.packD _ _ q110) (Cash.L.refute _ _ q129) q109 (@Eq.refl Bool true)
   have q134 := @Cash.L.weaken ℝ _ q91 1 3 rfl (Cash.L.refute _ _ q133)
   have q135 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨6, 0, 0⟩) rfl) q108 q134
   have q136 := @Cash.Proof.cLeaf ℝ q7 q89 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q137 := Cash.Proof.both _ _ _ _ _ _ _ q41 q136 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q138 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q139 := @Cash.Proof.cLeaf ℝ q7 q92 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q140 := Cash.Proof.both _ _ _ _ _ _ _ q138 q139 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q141 := Cash.Proof.both _ _ _ _ _ _ _ q137 q140 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q143 := fun (q81 : Cash.L.D q95 3) => Cash.L.orClash _ _ _ _ q107 q135 (Cash.L.negD _ _ _ q141 q81)
   have q144 := @Cash.L.unpackD ℝ q7 q95 Cash.Proof.Kind.eq (Cash.L.refute _ _ q143)
   have q145 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨125000, 0, 198120⟩) (⟨125000, 0, 198120⟩) q17 rfl
   have q146 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨125000, 0, 198120⟩) (⟨0, 125000, 198120⟩) (@Cash.Proof.epsR ℝ q7 q89) rfl
   have q147 := Cash.Proof.mulL _ _ _ _ _ _ q145 q146 (@Cash.Proof.aj ℝ _ _ _)
   have q148 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨125000, 0, 198120⟩) (⟨125000, 0, 198120⟩) q19 rfl
   have q149 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨125000, 0, 198120⟩) (⟨125000, 0, 198120⟩) (@Cash.Proof.epsR ℝ q7 q92) rfl
   have q150 := Cash.Proof.mulL _ _ _ _ _ _ q148 q149 (@Cash.Proof.aj ℝ _ _ _)
   let q151 := Cash.Proof.leaf ⟨0, 125000, 198120⟩ q89
   let q152 := Cash.Proof.leaf ⟨125000, 0, 198120⟩ q92
   have q153 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨125000, 0, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q151) (Cash.Proof.node (Cash.Proof.leaf ⟨125000, 0, 198120⟩
     (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q152)
   have q154 := Cash.Proof.heqMul _ _ _ q144 (Cash.Proof.mulL _ _ _ _ _ _ q147 q150 q153)
   have q155 := @Cash.Proof.aLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨3595999999977602958682001, 0, 198120⟩) (⟨125000, 0, 198120⟩) (⟨3595999999977602958807001, 0, 198120⟩) rfl
   let q156 := Cash.Proof.leaf ⟨125000, 0, 198120⟩ q66
   have q157 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨3595999999977602958807001, 0, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q156
   let q158 := Cash.Proof.node (Cash.Proof.leaf ⟨3595999999977602958807001, 0, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q156
   have q159 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q155 q157) (@Cash.Proof.aj ℝ q7 q158 q151)
   let q160 := Cash.Proof.node q158 q151
   have q161 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 11329805723929434336227661408669, 900549999999⟩ Cash.Proof.eps) q160
   let q162 := Cash.Proof.leaf ⟨0, 1250000000000000, 198120⟩ q62
   let q163 := Cash.Proof.node q162 q152
   have q164 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨125000, 0, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q163
   have q165 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q162 q152) q164
   let q166 := Cash.Proof.node (Cash.Proof.leaf ⟨125000, 0, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q163
   have q167 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 11329805723929434336227661408669, 900549999999⟩ Cash.Proof.eps) q160) q166
   have q168 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q159 q161) q165 q167
   have q169 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q80 q154 q168
   have q170 := @Cash.Proof.aLeaf ℝ q7 Cash.Proof.eps (⟨124627864761223777698504275495359, 0, 9906049999999⟩) (⟨0, 11329805723929434336227661408669, 900549999999⟩) (⟨1160000000000000, 0, 6390⟩) rfl
   have q171 := @Cash.Proof.aLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 3595999999977602959005122, 198120⟩) (⟨3595999999977602958807001, 0, 198120⟩) (⟨0, 1, 0⟩) rfl
   have q172 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q156
   let q173 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q156
   have q174 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q171 q172) (@Cash.Proof.aj ℝ q7 q173 q151)
   let q175 := Cash.Proof.node q173 q151
   have q176 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1160000000000000, 0, 6390⟩ Cash.Proof.eps) q175
   have q177 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨1160000000000000, 0, 6390⟩ Cash.Proof.eps) q175) q166
   have q178 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q170 q174 q176) q177
   have q179 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q32 q33 q36) q169 q178
   have q180 := Cash.Proof.both _ _ _ _ _ _ _ q67 q136 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q182 := Cash.Proof.left0 _ _ _ _ _ q72 (@Cash.Proof.azl ℝ q7 q101)
   have q183 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨6, 0, 0⟩) rfl) q108 (@Cash.L.topD ℝ q7 q91)
   have q184 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q6 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q6) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q7) (@Cash.Proof.azl ℝ q7 Cash.Proof.z))
     (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (10 ^ 10 * q5)))
   have q185 := Eq.trans (@Cash.Rules.div_rule ℝ q7 (radius r) q84) (@Cash.Proof.normMul ℝ _ q82 q85 _ _ q91 (@Cash.Proof.normAtom ℝ _ q82) (@Cash.Proof.normAtom ℝ _ q85) q131)
   have q186 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q7 6) q185 q96
   let q187 := Cash.Proof.pre q6 1 Cash.Proof.eps
   have q188 := @Cash.Proof.cLeaf ℝ q7 q187 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q189 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q6) q188
   let q190 := Cash.Proof.leaf ⟨0, 1, 0⟩ q187
   have q191 := Cash.Proof.normSub q3 _ _ _ _ q186 q189 (@Cash.Proof.aj ℝ q7 q88 q190)
   have q193 := Cash.Proof.mLeaf _ _ _ (⟨6, 0, 0⟩) (⟨1, 0, 5⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q87) rfl
   have q194 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 5⟩) (⟨0, 1, 5⟩) (@Cash.Proof.epsR ℝ q7 q187) (@Eq.refl Bool true)
   let q195 := Cash.Proof.leaf ⟨0, 1, 5⟩ q187
   have q196 := Cash.Proof.mulL _ _ _ _ _ _ q193 q194 (@Cash.Proof.aj ℝ q7 q91 q195)
   have q198 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 5⟩) (⟨6, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q187) rfl
   have q199 := @Cash.Proof.mulL ℝ _ q91 q195 (Cash.Proof.leaf ⟨6, 0, 0⟩ Cash.Proof.eps) q88 q190 (Cash.Proof.node q88 q190) q108 q198 (@Cash.Proof.aj ℝ q7 q88 q190)
   have q201 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q7 q6) (@Cash.Proof.normAtom ℝ q7 q65)
   have q202 := @Cash.Proof.cLeaf ℝ q7 q187 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q203 := @Cash.Proof.left1 ℝ _ q88 q190 (Cash.Proof.leaf ⟨1, 0, 0⟩ q187) Cash.Proof.z q88 q202 (@Cash.Proof.azr ℝ q7 q88)
   have q207 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨125000, 0, 198120⟩) (⟨0, 125000, 198120⟩) (@Cash.Proof.epsR ℝ q7 q66) rfl
   have q208 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨125000, 0, 198120⟩) (⟨125000, 0, 198120⟩) (@Cash.Proof.epsR ℝ q7 q89) rfl
   have q209 := Cash.Proof.mulL _ _ _ _ _ _ q207 q208 (@Cash.Proof.aj ℝ _ _ _)
   have q211 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨10000, 0, 0⟩) (⟨100000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q212 := Cash.Proof.mLeaf _ _ _ (⟨100000000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q213 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q58 q211) (@Cash.Proof.normNat ℝ q7 10) q212
   have q214 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨1000000000, 0, 0⟩) (⟨0, 1000000000, 0⟩) rfl
   have q215 := Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1000000000, 0⟩) (@Cash.Proof.epsL ℝ q7 q62) rfl
   have q216 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q213 q214) (@Cash.Proof.normAtom ℝ q7 q5) q215
   let q217 := Cash.Proof.pre q124 1 Cash.Proof.eps
   have q218 := @Cash.Proof.cLeaf ℝ q7 q217 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q219 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q124) q218
   let q220 := Cash.Proof.leaf ⟨0, 1, 0⟩ q217
   have q221 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.leaf ⟨0, 1000000000, 0⟩ q62) q220
   have q222 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q216 q219 q221) (And.right (Cash.L.Rules.exp q83))
   have q223 := @Cash.Proof.cLeaf ℝ q7 q217 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q224 := @Cash.Proof.cLeaf ℝ q7 q62 (⟨0, 1000000000, 0⟩) (⟨1000000000, 0, 0⟩) rfl
   let q225 := Cash.Proof.leaf ⟨1, 0, 0⟩ q217
   have q226 := @Cash.Proof.both ℝ _ q220 (Cash.Proof.leaf ⟨0, 1000000000, 0⟩ q62) q225 (Cash.Proof.leaf ⟨1000000000, 0, 0⟩ q62) Cash.Proof.z Cash.Proof.z Cash.Proof.z q223 q224 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q227 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q225 (Cash.Proof.leaf ⟨1000000000, 0, 0⟩ q62)) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q226 (Cash.L.packD _ _ q222))
   have q228 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨125000, 0, 198120⟩) (⟨125000, 0, 198120⟩) (@Cash.Proof.epsR ℝ q7 q217) (@Eq.refl Bool true)
   have q229 := Cash.Proof.mLeaf _ _ _ (⟨1000000000, 0, 0⟩) (⟨125000, 0, 198120⟩) (⟨125000000000000, 0, 198120⟩) (@Cash.Proof.epsR ℝ q7 q62) rfl
   have q230 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨125000, 0, 198120⟩ q217) (Cash.Proof.leaf ⟨125000000000000, 0, 198120⟩ q62)
   have q231 := Cash.Proof.heqMul _ _ _ q227 (Cash.Proof.mulL _ _ _ _ _ _ q228 q229 q230)
   let q232 := log q84⁻¹
   let q233 := Cash.Proof.pre q232 1 Cash.Proof.eps
   have q234 := @Cash.Proof.cLeaf ℝ q7 q233 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q235 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q232) q234
   let q236 := Cash.Proof.leaf ⟨0, 1, 0⟩ q233
   have q237 := Cash.Proof.normSub _ _ _ _ _ q219 q235 (@Cash.Proof.aj ℝ q7 q220 q236)
   have q238 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q237 (And.right (And.right (Cash.L.Rules.inv q84)))
   have q239 := @Cash.Proof.cLeaf ℝ q7 q233 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q240 := Cash.Proof.leaf ⟨1, 0, 0⟩ q233
   have q241 := @Cash.Proof.both ℝ _ q220 q236 q225 q240 Cash.Proof.z Cash.Proof.z Cash.Proof.z q223 q239 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q242 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q225 q240) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q241 (Cash.L.packD _ _ q238))
   have q243 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 125000, 198120⟩) (⟨0, 125000, 198120⟩) (@Cash.Proof.epsR ℝ q7 q217) rfl
   have q244 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 125000, 198120⟩) (⟨0, 125000, 198120⟩) (@Cash.Proof.epsR ℝ q7 q233) (@Eq.refl Bool true)
   have q245 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 125000, 198120⟩ q217) (Cash.Proof.leaf ⟨0, 125000, 198120⟩ q233)
   have q246 := Cash.Proof.heqMul _ _ _ q242 (Cash.Proof.mulL _ _ _ _ _ _ q243 q244 q245)
   have q247 := Cash.Proof.hadd _ _ _ _ _ q231 q246 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q217 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have q249 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q250 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q55 q56) (@Cash.Proof.normNat ℝ q7 10) q249
   have q251 := Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q252 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q253 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q250 q251) (@Cash.Proof.normNat ℝ q7 10) q252
   have q254 := Cash.Proof.mLeaf _ _ _ (⟨10000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q62) rfl
   have q255 := Cash.Proof.normMul _ _ _ _ _ q253 (@Cash.Proof.normAtom ℝ q7 q5) q254
   let q256 := log q82
   let q257 := Cash.Proof.pre q256 1 Cash.Proof.eps
   have q258 := @Cash.Proof.cLeaf ℝ q7 q257 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q259 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q256) q258
   let q260 := Cash.Proof.leaf ⟨0, 1, 0⟩ q257
   have q261 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.leaf ⟨10000000, 0, 0⟩ q62) q260
   have q262 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q255 q259 q261) (And.right (Cash.L.Rules.exp (10 ^ 7 * q5)))
   have q263 := @Cash.Proof.cLeaf ℝ q7 q257 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q264 := @Cash.Proof.cLeaf ℝ q7 q62 (⟨10000000, 0, 0⟩) (⟨0, 10000000, 0⟩) rfl
   let q265 := Cash.Proof.leaf ⟨1, 0, 0⟩ q257
   have q266 := @Cash.Proof.both ℝ _ q260 (Cash.Proof.leaf ⟨10000000, 0, 0⟩ q62) q265 (Cash.Proof.leaf ⟨0, 10000000, 0⟩ q62) Cash.Proof.z Cash.Proof.z Cash.Proof.z q263 q264 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q267 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q265 (Cash.Proof.leaf ⟨0, 10000000, 0⟩ q62)) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q266 (Cash.L.packD _ _ q262))
   have q268 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 125000, 198120⟩) (⟨0, 125000, 198120⟩) (@Cash.Proof.epsR ℝ q7 q257) (@Eq.refl Bool true)
   have q269 := Cash.Proof.mLeaf _ _ _ (⟨0, 10000000, 0⟩) (⟨0, 125000, 198120⟩) (⟨1250000000000, 0, 198120⟩) (@Cash.Proof.epsR ℝ q7 q62) rfl
   have q270 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 125000, 198120⟩ q257) (Cash.Proof.leaf ⟨1250000000000, 0, 198120⟩ q62)
   have q271 := Cash.Proof.heqMul _ _ _ q267 (Cash.Proof.mulL _ _ _ _ _ _ q268 q269 q270)
   have q272 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
   have q273 := @Cash.Proof.cLeaf ℝ q7 q62 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q274 := Cash.Proof.both _ _ _ _ _ _ _ q272 q273 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q275 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
   have q276 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q7 32) q275
   have q277 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q62) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
   have q278 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q5) q276 q277
   have q279 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q278 (big r)
   have q280 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q281 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 31⟩) (⟨0, 1, 31⟩) (@Cash.Proof.epsR ℝ q7 q62) rfl
   have q282 := Cash.Proof.mulL _ _ _ _ _ _ q280 q281 (@Cash.Proof.aj ℝ _ _ _)
   have q283 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 31⟩) rfl) q282 (Cash.L.negD _ _ 5 q274 (Cash.L.packD _ _ q279))
   have q284 := @Cash.Proof.cLeaf ℝ q7 q62 (⟨0, 1, 31⟩) (⟨1, 0, 31⟩) rfl
   have q285 := Cash.Proof.both _ _ _ _ _ _ _ q47 q284 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q286 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 31⟩ q62)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q285 q283)
   have q287 := @Cash.Proof.hpos ℝ q7 (⟨1160000000000000, 0, 6390⟩) rfl
   have q288 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1160000000000000, 0, 6390⟩) (⟨0, 1160000000000000, 6390⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q289 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 31⟩) (⟨1160000000000000, 0, 6390⟩) (⟨36250000000000, 0, 6390⟩) (@Cash.Proof.epsR ℝ q7 q62) rfl
   have q290 := Cash.Proof.mulL _ _ _ _ _ _ q288 q289 (@Cash.Proof.aj ℝ _ _ _)
   let q292 := Cash.Proof.node q240 (Cash.Proof.node q265 (Cash.Proof.leaf ⟨0, 1, 0⟩ q92))
   have q293 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkGiven ℝ _ _ q82 _ q265 (@Cash.Proof.normAtom ℝ _ q82) (@Cash.Proof.normAtom ℝ q7 q256)) (@Cash.L.linkGiven ℝ _ _ _ _ q240 (@Cash.Proof.invOther ℝ _ q84 q84 _ _
     (@Cash.Proof.normAtom ℝ q7 q84) (@Cash.Proof.normAtom ℝ q7 q84) (@Cash.Proof.normAtom ℝ _ q85)) (@Cash.Proof.normAtom ℝ q7 q232)) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q91) q131 (@Cash.Proof.ajs ℝ q7 q265 q240)
     (@Cash.Proof.both ℝ _ q236 _ q240 q265 _ q93 q93 q239 (@Cash.Proof.left0 ℝ _ q260 q93 q265 _ q93 q263 (@Cash.Proof.azl ℝ _ q93)) (@Cash.Proof.azl ℝ _ q93))
   have q295 := fun (q291 : Cash.L.D q292 3) => Cash.L.orClash _ _ _ _ q293 q134 (@Cash.L.negD ℝ _ q292 _ 3 (@Cash.Proof.both ℝ _ q240 _ q236 _ _ _ _ q234 (@Cash.Proof.both ℝ _ q265 _ q260 q93 _ _ _ q258 q104
     (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) q291)
   have q296 := @Cash.L.unpackD ℝ q7 q292 Cash.Proof.Kind.eq (Cash.L.refute _ _ q295)
   have q297 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨125000, 0, 198120⟩) (⟨125000, 0, 198120⟩) (@Cash.Proof.epsR ℝ q7 q233) rfl
   have q298 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨125000, 0, 198120⟩) (⟨125000, 0, 198120⟩) (@Cash.Proof.epsR ℝ q7 q257) rfl
   have q299 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨125000, 0, 198120⟩) (⟨0, 125000, 198120⟩) (@Cash.Proof.epsR ℝ q7 q92) rfl
   let q300 := Cash.Proof.leaf ⟨125000, 0, 198120⟩ q257
   let q301 := Cash.Proof.leaf ⟨0, 125000, 198120⟩ q92
   have q302 := Cash.Proof.mulL _ _ _ _ _ _ q298 q299 (@Cash.Proof.aj ℝ q7 q300 q301)
   let q303 := Cash.Proof.leaf ⟨125000, 0, 198120⟩ q233
   have q304 := @Cash.Proof.aj ℝ q7 q303 (Cash.Proof.node q300 q301)
   have q305 := Cash.Proof.heqMul _ _ _ q296 (Cash.Proof.mulL _ _ _ _ _ _ q297 q302 q304)
   let q306 := Cash.Proof.leaf ⟨36250000000000, 0, 6390⟩ q62
   let q307 := Cash.Proof.node q306 q301
   have q308 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q306 q301) (@Cash.Proof.aj ℝ q7 q300 q307)
   let q309 := Cash.Proof.node q300 q307
   have q310 := Cash.Proof.right1 _ _ _ _ _ q308 (@Cash.Proof.aj ℝ q7 q303 q309)
   have q311 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 1160000000000000, 6390⟩ Cash.Proof.eps) (Cash.Proof.node q303 q309)
   have q312 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q286 q287 q290) q305 (Cash.Proof.left1 _ _ _ _ _ q310 q311)
   have q313 := @Cash.Proof.cLeaf ℝ q7 q257 (⟨0, 125000, 198120⟩) (⟨125000, 0, 198120⟩) rfl
   have q314 := @Cash.Proof.aLeaf ℝ q7 q62 (⟨1250000000000, 0, 198120⟩) (⟨36250000000000, 0, 6390⟩) (⟨1125000000000000, 0, 198120⟩) rfl
   let q315 := Cash.Proof.leaf ⟨1125000000000000, 0, 198120⟩ q62
   have q316 := Cash.Proof.right0 _ _ _ _ _ q314 (@Cash.Proof.aj ℝ q7 q315 q301)
   let q317 := Cash.Proof.node q315 q301
   have q318 := Cash.Proof.both _ _ _ _ _ _ _ q313 q316 (@Cash.Proof.azl ℝ q7 q317)
   have q319 := Cash.Proof.right1 _ _ _ _ _ q318 (@Cash.Proof.aj ℝ q7 q303 q317)
   have q320 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 1160000000000000, 6390⟩ Cash.Proof.eps) (Cash.Proof.node q303 q317)
   have q321 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q271 q312 (Cash.Proof.right1 _ _ _ _ _ q319 q320)
   let q322 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 125000, 198120⟩ q66) (Cash.Proof.leaf ⟨125000, 0, 198120⟩ q89)
   have q323 := @Cash.Proof.ajs ℝ q7 q322 (Cash.Proof.leaf ⟨0, 1160000000000000, 6390⟩ Cash.Proof.eps)
   have q324 := @Cash.Proof.cLeaf ℝ q7 q233 (⟨0, 125000, 198120⟩) (⟨125000, 0, 198120⟩) rfl
   have q325 := @Cash.Proof.aLeaf ℝ q7 q62 (⟨125000000000000, 0, 198120⟩) (⟨1125000000000000, 0, 198120⟩) (⟨1250000000000000, 0, 198120⟩) rfl
   let q326 := Cash.Proof.leaf ⟨1250000000000000, 0, 198120⟩ q62
   have q327 := Cash.Proof.right0 _ _ _ _ _ q325 (@Cash.Proof.aj ℝ q7 q326 q301)
   let q328 := Cash.Proof.node q326 q301
   have q329 := Cash.Proof.both _ _ _ _ _ _ _ q324 q327 (@Cash.Proof.azl ℝ q7 q328)
   have q330 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1160000000000000, 6390⟩ Cash.Proof.eps) q322) q328
   have q332 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨1160000000000000, 0, 6390⟩) (⟨0, 1160000000000000, 6390⟩) rfl
   have q333 := @Cash.Proof.cLeaf ℝ q7 q89 (⟨0, 125000, 198120⟩) (⟨125000, 0, 198120⟩) rfl
   have q334 := @Cash.Proof.cLeaf ℝ q7 q66 (⟨125000, 0, 198120⟩) (⟨0, 125000, 198120⟩) rfl
   have q335 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q336 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q334 q335) q333 q335
   have q337 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q338 := @Cash.Proof.cLeaf ℝ q7 q62 (⟨0, 1250000000000000, 198120⟩) (⟨1250000000000000, 0, 198120⟩) rfl
   have q339 := @Cash.Proof.cLeaf ℝ q7 q92 (⟨125000, 0, 198120⟩) (⟨0, 125000, 198120⟩) rfl
   have q340 := Cash.Proof.both _ _ _ _ _ _ _ q338 q339 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q341 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨125000, 0, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q342 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨125000, 0, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q343 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q332 q336 q337) (Cash.Proof.left1 _ _ _ _ _ q340 q341) q342
   have q346 := fun (q1 : ¬q3 ≤ q6) => have q192 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q191 (Cash.Proof.negLE _ _ _ q1) :); have q197 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 5⟩) rfl) q196
     (Cash.L.packD _ _ q192) :); have q200 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨6, 0, 0⟩) rfl) q199 q197 :); have q205 := (fun (q181 : Cash.L.D (Cash.Proof.node q75 q90) 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _
     (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q88) q201 q203 q182 _ 1 _ 6 q183 (Cash.L.packD _ _ q184) q200 (Cash.L.negD _ _ _ q180 q181) (@Eq.refl Bool true) :); have q206 := (@Cash.L.unpackD ℝ q7
     (Cash.Proof.node q69 q101) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q180 (Cash.L.refute _ _ q205)) :); have q210 := (Cash.Proof.hmul _ _ _ _ _ q206 (@Cash.Proof.hpos ℝ q7 (⟨125000, 0, 198120⟩) rfl) q209 :);
     have q248 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q210 q247 (@Cash.Proof.aj ℝ _ _ _) :); have q331 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q248 q321
     (Cash.Proof.both _ _ _ _ _ _ _ q323 q329 q330) :); have q344 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q179 q331 q343 :); have q345 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q23 q344
     (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q41 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) :); (Cash.Proof.hfalse q345 :)
   exact Classical.byContradiction q346)

set_option maxHeartbeats 4000000 in
lemma out_size : Fintype.card r.out.I ≤ exp (10^10*r.p) := by
  refine r.out.short.trans ?_
  dsimp only [out]
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 4)
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
   let q4 := 6 * (8 * radius r / eta r)
   have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   let q6 := r.p
   let q7 := rexp (10 ^ 10 * q6)
   let q8 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q9 := @Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)
   have q10 := @Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
   have q11 := @Cash.Proof.epsL ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q12 := Cash.Proof.mLeaf _ _ _ (⟨125000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨125000, 0, 0⟩) q11 rfl
   have q13 := @Cash.Proof.epsL ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q14 := Cash.Proof.mLeaf _ _ _ (⟨198121, 0, 0⟩) (⟨1, 0, 0⟩) (⟨198121, 0, 0⟩) q13 rfl
   have q15 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 125000, 0⟩) (⟨125000, 0, 0⟩) rfl
   have q16 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨198121, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q17 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q9 q10 (@Cash.Proof.hpos ℝ q8 (⟨3, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 0⟩) rfl) q12 q14 (Cash.Proof.left1 _ _ _ _ _ q15 q16) (@Eq.refl Bool true)
   have q18 := @Cash.Proof.epsR ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q19 := Cash.Proof.mLeaf _ _ _ (⟨198121, 0, 0⟩) (⟨1, 0, 198120⟩) (⟨1, 0, 0⟩) q18 rfl
   have q20 := @Cash.Proof.epsR ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q21 := Cash.Proof.mLeaf _ _ _ (⟨0, 125000, 0⟩) (⟨1, 0, 198120⟩) (⟨0, 125000, 198120⟩) q20 rfl
   have q22 := Cash.Proof.mulL _ _ _ _ _ _ q19 q21 (@Cash.Proof.aj ℝ _ _ _)
   have q23 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 198120⟩) rfl) q22 (Cash.L.packD _ _ q17)
   have q24 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 125000, 198120⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q23
   have q25 := @Cash.Proof.hpos ℝ q8 (⟨100000000, 0, 69314718⟩) rfl
   have q26 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q27 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
   have q28 := Cash.L.log2Upper _ _ q10 (Cash.Proof.left1 _ _ _ _ _ q26 q27)
   have q29 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
   have q30 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q18 rfl
   have q31 := Cash.Proof.mulL _ _ _ _ _ _ q29 q30 (@Cash.Proof.aj ℝ _ _ _)
   have q32 := Cash.L.posScaleD _ _ _ 1 q25 q31 (Cash.L.packD _ _ q28)
   have q33 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q32
   have q34 := @Cash.Proof.hpos ℝ q8 (⟨17803980680046132612266657874337, 0, 1415149999999⟩) rfl
   have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨17803980680046132612266657874337, 0, 1415149999999⟩) (⟨17803980680046132612266657874337, 0, 1415149999999⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
   have q36 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨17803980680046132612266657874337, 0, 1415149999999⟩) (⟨0, 513714285707372848536446, 28302⟩) q18 rfl
   have q37 := Cash.Proof.mulL _ _ _ _ _ _ q35 q36 (@Cash.Proof.aj ℝ _ _ _)
   let q39 := rexp (10 ^ 7 * q6)
   let q40 := -10 ^ 9 * q6
   let q41 := rexp q40
   let q42 := q41⁻¹
   let q43 := Cash.Proof.pre q42 1 Cash.Proof.eps
   let q44 := Cash.Proof.pre q39 1 q43
   let q45 := Cash.Proof.leaf ⟨48, 0, 0⟩ q44
   let q46 := Cash.Proof.pre (Cash.L.Lg q45) 1 Cash.Proof.eps
   let q47 := Cash.Proof.leaf ⟨1, 0, 0⟩ q46
   let q48 := Cash.Proof.leaf ⟨8, 0, 0⟩ q44
   let q49 := Cash.Proof.pre (Cash.L.Lg q48) 1 Cash.Proof.eps
   let q50 := Cash.Proof.node q47 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q49) (Cash.Proof.leaf
     ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))))
   have q51 := Cash.Proof.mLeaf _ _ _ (⟨6, 0, 0⟩) (⟨8, 0, 0⟩) (⟨48, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q44) rfl
   have q52 := @Cash.Proof.cLeaf ℝ q8 q49 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q53 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q54 := Cash.Proof.both _ _ _ _ _ _ _ q52 q53 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q55 := Cash.Proof.both _ _ _ _ _ _ _ q26 q54 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q56 := Cash.Proof.left1 _ _ _ _ _ q55 (@Cash.Proof.azr ℝ q8 q47)
   have q57 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
   have q58 := Cash.L.assemble _ _ _ _ _ _ q10 q9 (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q8 (⟨3, 0, 0⟩) rfl) q57 (@Cash.Proof.aj ℝ _ _ _)
   let q59 := Cash.Proof.leaf ⟨1, 0, 0⟩ q49
   have q60 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q59
   have q61 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node q59 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
   have q62 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q58 (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q48) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q45) q51 (Cash.Proof.left1 _ _ _ _ _ q60 q61) q56
   have q63 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨48, 0, 0⟩) (⟨48, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q44) rfl
   let q65 := Cash.Proof.leaf ⟨1, 0, 0⟩ q44
   have q66 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q39 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q39) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q8 Cash.Proof.z))
     (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (10 ^ 7 * q6)))
   have q68 := And.right (And.right (@Cash.Rules.inv_rule ℝ q8 q41))
   let q74 := Cash.Proof.pre q41 1 Cash.Proof.eps
   have q75 := @Cash.Proof.cLeaf ℝ q8 q74 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q76 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q41) q75
   have q77 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q74)
   have q78 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q8) q76 q77
   let q80 := log q41
   have q81 := @And.left (0 < q41) (q80 = q40) (Cash.L.Rules.exp q40)
   have q82 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q41 _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q41) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q8) (@Cash.Proof.azl ℝ q8 Cash.Proof.z))
     (@Cash.Proof.azr ℝ _ _)) q81
   have q84 := fun (q73 : q41 ≤ 0) => have q79 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q78 q73 :); have q83 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q79) (Cash.L.negD _ _ 1 q75 (Cash.L.packD _ _ q82)) :); (Cash.L.botD _ q83 :)
   have q85 := fun (q67 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q43) 6) => have q72 := (fun (q69 : 0 < q42) => have q70 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q42 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q42)
     (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q69 :); have q71 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q70) q67 :); (Cash.L.botD _ q71 :) :);
     (Or.elim (And.left q68) q72 q84 :)
   have q86 := Cash.Proof.preL q39 _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q43)
   have q87 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q86 rfl
   have q89 := fun (q64 : Cash.L.D q65 6) => Cash.L.Product.conflict _ _ _ q87 1 _ _ (Cash.L.packD _ _ q66) (Cash.L.refute _ _ q85) q64 (@Eq.refl Bool true)
   have q90 := @Cash.L.weaken ℝ _ q65 1 3 rfl (Cash.L.refute _ _ q89)
   have q91 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨48, 0, 0⟩) rfl) q63 q90
   have q92 := fun (q38 : Cash.L.D q50 3) => Cash.L.orClash _ _ _ _ q62 q91 q38
   have q93 := @Cash.L.unpackD ℝ q8 q50 Cash.Proof.Kind.eq (Cash.L.refute _ _ q92)
   have q94 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 125000, 198120⟩) (⟨0, 125000, 198120⟩) (@Cash.Proof.epsR ℝ q8 q46) (@Eq.refl Bool true)
   have q95 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 125000, 198120⟩) (⟨125000, 0, 198120⟩) q18 rfl
   have q96 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 125000, 198120⟩) (⟨125000, 0, 198120⟩) (@Cash.Proof.epsR ℝ q8 q49) rfl
   have q97 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 125000, 198120⟩) (⟨125000, 0, 198120⟩) q20 rfl
   have q98 := Cash.Proof.mulL _ _ _ _ _ _ q96 q97 (@Cash.Proof.aj ℝ _ _ _)
   let q99 := Cash.Proof.node (Cash.Proof.leaf ⟨125000, 0, 198120⟩ q49) (Cash.Proof.leaf ⟨125000, 0, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q100 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨125000, 0, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q99
   let q101 := Cash.Proof.leaf ⟨0, 125000, 198120⟩ q46
   have q102 := @Cash.Proof.aj ℝ q8 q101 (Cash.Proof.node (Cash.Proof.leaf ⟨125000, 0, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q99)
   have q103 := Cash.Proof.mulL _ _ _ _ _ _ q94 (Cash.Proof.mulL _ _ _ _ _ _ q95 q98 q100) q102
   have q104 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨17803980680046132612266657874337, 0, 1415149999999⟩ Cash.Proof.eps) q101
   have q105 := @Cash.Proof.aLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 513714285707372848536446, 28302⟩) (⟨125000, 0, 198120⟩) (⟨0, 3595999999951609939630122, 198120⟩) rfl
   have q106 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 3595999999951609939630122, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q99
   have q107 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨17803980680046132612266657874337, 0, 1415149999999⟩ Cash.Proof.eps) q101) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 3595999999951609939630122, 198120⟩ (Cash.Proof.pre
     (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q99)
   have q108 := Cash.Proof.both _ _ _ _ _ _ _ q104 (Cash.Proof.right0 _ _ _ _ _ q105 q106) q107
   have q109 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q33 q34 q37) (Cash.Proof.heqMul _ _ _ q93 q103) q108
   have q110 := @Cash.Proof.hpos ℝ q8 (⟨50000000, 0, 34657358⟩) rfl
   have q111 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
   have q112 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q113 := Cash.L.log2Lower _ _ q10 (Cash.Proof.left0 _ _ _ _ _ q111 q112)
   have q114 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q115 := Cash.Proof.both _ _ _ _ _ _ _ q111 q114 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q116 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
   have q117 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q18 rfl
   have q118 := Cash.Proof.mulL _ _ _ _ _ _ q116 q117 (@Cash.Proof.aj ℝ _ _ _)
   have q119 := Cash.L.posScaleD _ _ _ 2 q110 q118 (Cash.L.negD _ _ 1 q115 (Cash.L.packD _ _ q113))
   have q120 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q121 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
   have q122 := Cash.Proof.both _ _ _ _ _ _ _ q120 q121 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q123 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q122 q119)
   have q124 := @Cash.Proof.hpos ℝ q8 (⟨11329805723847538935078782283669, 0, 900549999999⟩) rfl
   have q125 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨11329805723847538935078782283669, 0, 900549999999⟩) (⟨0, 11329805723847538935078782283669, 900549999999⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
   have q126 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨11329805723847538935078782283669, 0, 900549999999⟩) (⟨3595999999951609939057001, 0, 198120⟩) q18 rfl
   have q127 := Cash.Proof.mulL _ _ _ _ _ _ q125 q126 (@Cash.Proof.aj ℝ _ _ _)
   have q128 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q8 10)
   have q129 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
   have q130 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
   have q131 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q128 q129) q130
   have q132 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100000, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
   have q133 := Cash.Proof.powSucc _ _ _ _ _ q131 (@Cash.Proof.normNat ℝ q8 10) q132
   have q134 := Cash.Proof.mLeaf _ _ _ (⟨100000, 0, 0⟩) (⟨100000, 0, 0⟩) (⟨10000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
   let q135 := Cash.Proof.pre q6 1 Cash.Proof.eps
   have q136 := Cash.Proof.mLeaf _ _ _ (⟨10000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q135) rfl
   have q137 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q133 q134) (@Cash.Proof.normAtom ℝ q8 q6) q136
   let q138 := log q7
   let q139 := Cash.Proof.pre q138 1 Cash.Proof.eps
   have q140 := @Cash.Proof.cLeaf ℝ q8 q139 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q141 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q138) q140
   let q142 := Cash.Proof.leaf ⟨0, 1, 0⟩ q139
   have q143 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.leaf ⟨10000000000, 0, 0⟩ q135) q142
   have q144 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q137 q141 q143) (And.right (Cash.L.Rules.exp (10 ^ 10 * q6)))
   have q145 := @Cash.Proof.cLeaf ℝ q8 q139 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q146 := @Cash.Proof.cLeaf ℝ q8 q135 (⟨10000000000, 0, 0⟩) (⟨0, 10000000000, 0⟩) rfl
   have q147 := Cash.Proof.both _ _ _ _ _ _ _ q145 q146 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q148 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q139) (Cash.Proof.leaf ⟨0, 10000000000, 0⟩ q135)) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q147 (Cash.L.packD _ _ q144))
   have q149 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨125000, 0, 198120⟩) (⟨125000, 0, 198120⟩) (@Cash.Proof.epsR ℝ q8 q139) rfl
   have q150 := Cash.Proof.mLeaf _ _ _ (⟨0, 10000000000, 0⟩) (⟨125000, 0, 198120⟩) (⟨0, 1250000000000000, 198120⟩) (@Cash.Proof.epsR ℝ q8 q135) rfl
   have q151 := Cash.Proof.mulL _ _ _ _ _ _ q149 q150 (@Cash.Proof.aj ℝ _ _ _)
   have q152 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q123 q124 q127) (Cash.Proof.heqMul _ _ _ q148 q151) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _)
     (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   let q154 := Cash.Proof.pre (log q41⁻¹) 1 Cash.Proof.eps
   let q155 := Cash.Proof.leaf ⟨0, 1, 0⟩ q154
   let q156 := Cash.Proof.pre q39 1 Cash.Proof.eps
   let q157 := Cash.Proof.leaf ⟨8, 0, 0⟩ q156
   let q158 := Cash.Proof.pre (Cash.L.Lg q157) 1 Cash.Proof.eps
   let q159 := Cash.Proof.node q59 (Cash.Proof.node q155 (Cash.Proof.leaf ⟨0, 1, 0⟩ q158))
   have q160 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) q86 rfl
   have q161 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ q41 q41 _ _ (@Cash.Proof.normAtom ℝ q8 q41) (@Cash.Proof.normAtom ℝ q8 q41) (@Cash.Proof.normAtom ℝ _ q42)) (@Cash.Proof.normAtom ℝ _ _)
   let q162 := Cash.Proof.leaf ⟨1, 0, 0⟩ q158
   let q163 := Cash.Proof.leaf ⟨1, 0, 0⟩ q154
   have q164 := @Cash.Proof.cLeaf ℝ q8 q154 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q165 := @Cash.Proof.cLeaf ℝ q8 q158 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q166 := Cash.Proof.both _ _ _ _ _ _ _ q164 q165 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q167 := Cash.Proof.left1 _ _ _ _ _ q166 (@Cash.Proof.azr ℝ q8 q59)
   have q168 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q157) q161 (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q48) q160 (@Cash.Proof.ajs ℝ q8 q162 q163) q167
   have q169 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q44) rfl
   have q170 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨8, 0, 0⟩) rfl) q169 q90
   have q172 := fun (q153 : Cash.L.D q159 3) => @Cash.L.orClash ℝ _ q48 q159 Cash.Proof.Kind.eq Cash.Proof.Kind.eq q168 q170 q153
   have q173 := @Cash.L.unpackD ℝ q8 q159 Cash.Proof.Kind.eq (Cash.L.refute _ _ q172)
   have q174 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 125000, 198120⟩) (⟨0, 125000, 198120⟩) (@Cash.Proof.epsR ℝ q8 q49) rfl
   have q175 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 125000, 198120⟩) (⟨125000, 0, 198120⟩) (@Cash.Proof.epsR ℝ q8 q154) rfl
   have q176 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 125000, 198120⟩) (⟨125000, 0, 198120⟩) (@Cash.Proof.epsR ℝ q8 q158) rfl
   have q177 := Cash.Proof.mulL _ _ _ _ _ _ q175 q176 (@Cash.Proof.aj ℝ _ _ _)
   let q178 := Cash.Proof.leaf ⟨0, 125000, 198120⟩ q49
   let q179 := Cash.Proof.leaf ⟨125000, 0, 198120⟩ q154
   let q180 := Cash.Proof.leaf ⟨125000, 0, 198120⟩ q158
   have q181 := @Cash.Proof.aj ℝ q8 q178 (Cash.Proof.node q179 q180)
   have q182 := Cash.Proof.heqMul _ _ _ q173 (Cash.Proof.mulL _ _ _ _ _ _ q174 q177 q181)
   let q184 := Cash.Proof.node q47 q142
   have q185 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨48, 0, 0⟩) rfl) q63 (@Cash.L.topD ℝ q8 q65)
   have q186 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q7 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q7) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q8) (@Cash.Proof.azl ℝ q8 Cash.Proof.z))
     (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (10 ^ 10 * q6)))
   have q187 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q156) (@Eq.refl Bool true)
   have q188 := @Cash.Proof.normMul ℝ _ 8 q39 (Cash.Proof.leaf ⟨8, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q156) q157 (@Cash.Proof.normNat ℝ q8 8) (@Cash.Proof.normAtom ℝ q8 q39) q187
   have q189 := Cash.Proof.normMul _ _ _ _ _ q188 (@Cash.Proof.normAtom ℝ q8 q42) q160
   have q190 := Eq.trans (@Cash.Rules.div_rule ℝ q8 (8 * radius r) q41) q189
   have q191 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q8 6) q190 q51
   let q192 := Cash.Proof.pre q7 1 Cash.Proof.eps
   have q193 := @Cash.Proof.cLeaf ℝ q8 q192 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q194 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q7) q193
   let q195 := Cash.Proof.leaf ⟨0, 1, 0⟩ q192
   have q196 := Cash.Proof.normSub q4 _ _ _ _ q191 q194 (@Cash.Proof.aj ℝ q8 q45 q195)
   have q198 := Cash.Proof.mLeaf _ _ _ (⟨48, 0, 0⟩) (⟨1, 0, 47⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q44) rfl
   have q199 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 47⟩) (⟨0, 1, 47⟩) (@Cash.Proof.epsR ℝ q8 q192) (@Eq.refl Bool true)
   let q200 := Cash.Proof.leaf ⟨0, 1, 47⟩ q192
   have q201 := Cash.Proof.mulL _ _ _ _ _ _ q198 q199 (@Cash.Proof.aj ℝ q8 q65 q200)
   have q203 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 47⟩) (⟨48, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q192) rfl
   have q204 := @Cash.Proof.mulL ℝ _ q65 q200 (Cash.Proof.leaf ⟨48, 0, 0⟩ Cash.Proof.eps) q45 q195 (Cash.Proof.node q45 q195) q63 q203 (@Cash.Proof.aj ℝ q8 q45 q195)
   have q206 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q8 q7) (@Cash.Proof.normAtom ℝ q8 q138)
   have q207 := @Cash.Proof.cLeaf ℝ q8 q192 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q208 := @Cash.Proof.left1 ℝ _ q45 q195 (Cash.Proof.leaf ⟨1, 0, 0⟩ q192) Cash.Proof.z q45 q207 (@Cash.Proof.azr ℝ q8 q45)
   have q209 := Cash.Proof.left1 _ _ _ _ _ q145 (@Cash.Proof.azr ℝ q8 q47)
   have q213 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨125000, 0, 198120⟩) (⟨125000, 0, 198120⟩) (@Cash.Proof.epsR ℝ q8 q46) rfl
   have q214 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨125000, 0, 198120⟩) (⟨0, 125000, 198120⟩) (@Cash.Proof.epsR ℝ q8 q139) rfl
   let q215 := Cash.Proof.leaf ⟨125000, 0, 198120⟩ q46
   have q216 := @Cash.Proof.aj ℝ q8 q215 (Cash.Proof.leaf ⟨0, 125000, 198120⟩ q139)
   have q219 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 11329805723847538935078782283669, 900549999999⟩ Cash.Proof.eps) q215
   have q220 := @Cash.Proof.cLeaf ℝ q8 q139 (⟨125000, 0, 198120⟩) (⟨0, 125000, 198120⟩) rfl
   have q221 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨3595999999951609939057001, 0, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q222 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨3595999999951609939057001, 0, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q178
   have q223 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q220 q221) q222
   let q224 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 11329805723847538935078782283669, 900549999999⟩ Cash.Proof.eps) q215
   let q225 := Cash.Proof.node (Cash.Proof.leaf ⟨3595999999951609939057001, 0, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q178
   have q226 := Cash.Proof.both _ _ _ _ _ _ _ q219 q223 (@Cash.Proof.aj ℝ q8 q224 q225)
   let q227 := Cash.Proof.leaf ⟨0, 1250000000000000, 198120⟩ q135
   let q228 := Cash.Proof.node q227 q180
   have q229 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q227 q180) (@Cash.Proof.aj ℝ q8 q179 q228)
   let q230 := Cash.Proof.node q179 q228
   have q231 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q224 q225) q230
   have q233 := @Cash.Proof.aLeaf ℝ q8 Cash.Proof.eps (⟨17803980680046132612266657874337, 0, 1415149999999⟩) (⟨0, 11329805723847538935078782283669, 900549999999⟩) (⟨1160000000000000, 0, 6390⟩) rfl
   have q234 := @Cash.Proof.cLeaf ℝ q8 q46 (⟨0, 125000, 198120⟩) (⟨125000, 0, 198120⟩) rfl
   have q235 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨1160000000000000, 0, 6390⟩ Cash.Proof.eps)
   have q236 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨17803980680046132612266657874337, 0, 1415149999999⟩ Cash.Proof.eps) q101 (Cash.Proof.leaf ⟨0, 11329805723847538935078782283669, 900549999999⟩ Cash.Proof.eps) q215 (Cash.Proof.leaf
     ⟨1160000000000000, 0, 6390⟩ Cash.Proof.eps) Cash.Proof.z (Cash.Proof.leaf ⟨1160000000000000, 0, 6390⟩ Cash.Proof.eps) q233 q234 q235
   have q237 := @Cash.Proof.aLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 3595999999951609939630122, 198120⟩) (⟨3595999999951609939057001, 0, 198120⟩) (⟨0, 573121, 198120⟩) rfl
   have q238 := @Cash.Proof.cLeaf ℝ q8 q49 (⟨125000, 0, 198120⟩) (⟨0, 125000, 198120⟩) rfl
   have q239 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨125000, 0, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q240 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 573121, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨125000, 0, 198120⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q241 := Cash.Proof.both _ _ _ _ _ _ _ q237 (Cash.Proof.left0 _ _ _ _ _ q238 q239) q240
   have q242 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1160000000000000, 0, 6390⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 573121, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     (Cash.Proof.leaf ⟨125000, 0, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
   have q243 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨1160000000000000, 0, 6390⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 573121, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨125000, 0, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))) q230
   have q244 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q236 q241 q242) q243
   have q246 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨10000, 0, 0⟩) (⟨100000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
   have q247 := Cash.Proof.mLeaf _ _ _ (⟨100000000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
   have q248 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q131 q246) (@Cash.Proof.normNat ℝ q8 10) q247
   have q249 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨1000000000, 0, 0⟩) (⟨0, 1000000000, 0⟩) rfl
   have q250 := Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1000000000, 0⟩) (@Cash.Proof.epsL ℝ q8 q135) rfl
   have q251 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q248 q249) (@Cash.Proof.normAtom ℝ q8 q6) q250
   let q252 := Cash.Proof.pre q80 1 Cash.Proof.eps
   have q253 := @Cash.Proof.cLeaf ℝ q8 q252 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q254 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q80) q253
   let q255 := Cash.Proof.leaf ⟨0, 1, 0⟩ q252
   have q256 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.leaf ⟨0, 1000000000, 0⟩ q135) q255
   have q257 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q251 q254 q256) (And.right (Cash.L.Rules.exp q40))
   have q258 := @Cash.Proof.cLeaf ℝ q8 q252 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q259 := @Cash.Proof.cLeaf ℝ q8 q135 (⟨0, 1000000000, 0⟩) (⟨1000000000, 0, 0⟩) rfl
   let q260 := Cash.Proof.leaf ⟨1, 0, 0⟩ q252
   have q261 := @Cash.Proof.both ℝ _ q255 (Cash.Proof.leaf ⟨0, 1000000000, 0⟩ q135) q260 (Cash.Proof.leaf ⟨1000000000, 0, 0⟩ q135) Cash.Proof.z Cash.Proof.z Cash.Proof.z q258 q259 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q262 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q260 (Cash.Proof.leaf ⟨1000000000, 0, 0⟩ q135)) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q261 (Cash.L.packD _ _ q257))
   have q263 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨125000, 0, 198120⟩) (⟨125000, 0, 198120⟩) (@Cash.Proof.epsR ℝ q8 q252) (@Eq.refl Bool true)
   have q264 := Cash.Proof.mLeaf _ _ _ (⟨1000000000, 0, 0⟩) (⟨125000, 0, 198120⟩) (⟨125000000000000, 0, 198120⟩) (@Cash.Proof.epsR ℝ q8 q135) rfl
   have q265 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨125000, 0, 198120⟩ q252) (Cash.Proof.leaf ⟨125000000000000, 0, 198120⟩ q135)
   have q266 := Cash.Proof.heqMul _ _ _ q262 (Cash.Proof.mulL _ _ _ _ _ _ q263 q264 q265)
   have q267 := Cash.Proof.both _ _ _ _ _ _ _ q258 q164 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q268 := @Cash.Proof.cLeaf ℝ q8 q154 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q269 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ _ _) q268
   have q270 := Cash.Proof.normSub _ _ _ _ _ q254 q269 (@Cash.Proof.aj ℝ q8 q255 q155)
   have q271 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q270 (And.right (And.right (Cash.L.Rules.inv q41)))
   have q272 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q260 q163) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q267 (Cash.L.packD _ _ q271))
   have q273 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 125000, 198120⟩) (⟨0, 125000, 198120⟩) (@Cash.Proof.epsR ℝ q8 q252) rfl
   have q274 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 125000, 198120⟩) (⟨0, 125000, 198120⟩) (@Cash.Proof.epsR ℝ q8 q154) rfl
   let q275 := Cash.Proof.leaf ⟨0, 125000, 198120⟩ q154
   have q276 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 125000, 198120⟩ q252) q275
   have q277 := Cash.Proof.heqMul _ _ _ q272 (Cash.Proof.mulL _ _ _ _ _ _ q273 q274 q276)
   have q278 := Cash.Proof.hadd _ _ _ _ _ q266 q277 (@Cash.Proof.left0 ℝ _ _ _ _ q275 _ (@Cash.Proof.right0 ℝ _ _ q275 _ _ q275 (@Cash.Proof.cLeaf ℝ _ q252 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ q275)) (@Cash.Proof.aj ℝ _ q275 _))
   have q279 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
   have q280 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q128 q129) (@Cash.Proof.normNat ℝ q8 10) q279
   have q281 := Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
   have q282 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
   have q283 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q280 q281) (@Cash.Proof.normNat ℝ q8 10) q282
   have q284 := Cash.Proof.mLeaf _ _ _ (⟨10000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q135) rfl
   have q285 := Cash.Proof.normMul _ _ _ _ _ q283 (@Cash.Proof.normAtom ℝ q8 q6) q284
   let q286 := log q39
   let q287 := Cash.Proof.pre q286 1 Cash.Proof.eps
   have q288 := @Cash.Proof.cLeaf ℝ q8 q287 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q289 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q286) q288
   let q290 := Cash.Proof.leaf ⟨0, 1, 0⟩ q287
   have q291 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.leaf ⟨10000000, 0, 0⟩ q135) q290
   have q292 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q285 q289 q291) (And.right (Cash.L.Rules.exp (10 ^ 7 * q6)))
   have q293 := @Cash.Proof.cLeaf ℝ q8 q287 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q294 := @Cash.Proof.cLeaf ℝ q8 q135 (⟨10000000, 0, 0⟩) (⟨0, 10000000, 0⟩) rfl
   have q295 := Cash.Proof.both _ _ _ _ _ _ _ q293 q294 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   let q296 := Cash.Proof.leaf ⟨1, 0, 0⟩ q287
   have q297 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q296 (Cash.Proof.leaf ⟨0, 10000000, 0⟩ q135)) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q295 (Cash.L.packD _ _ q292))
   have q298 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 125000, 198120⟩) (⟨0, 125000, 198120⟩) (@Cash.Proof.epsR ℝ q8 q287) rfl
   have q299 := Cash.Proof.mLeaf _ _ _ (⟨0, 10000000, 0⟩) (⟨0, 125000, 198120⟩) (⟨1250000000000, 0, 198120⟩) (@Cash.Proof.epsR ℝ q8 q135) rfl
   have q300 := Cash.Proof.mulL _ _ _ _ _ _ q298 q299 (@Cash.Proof.aj ℝ _ _ _)
   have q301 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
   have q302 := @Cash.Proof.cLeaf ℝ q8 q135 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q303 := Cash.Proof.both _ _ _ _ _ _ _ q301 q302 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q304 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
   have q305 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q8 32) q304
   have q306 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q135) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
   have q307 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q6) q305 q306
   have q308 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q307 (big r)
   have q309 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
   have q310 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 31⟩) (⟨0, 1, 31⟩) (@Cash.Proof.epsR ℝ q8 q135) rfl
   have q311 := Cash.Proof.mulL _ _ _ _ _ _ q309 q310 (@Cash.Proof.aj ℝ _ _ _)
   have q312 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 31⟩) rfl) q311 (Cash.L.negD _ _ 5 q303 (Cash.L.packD _ _ q308))
   have q313 := @Cash.Proof.cLeaf ℝ q8 q135 (⟨0, 1, 31⟩) (⟨1, 0, 31⟩) rfl
   have q314 := Cash.Proof.both _ _ _ _ _ _ _ q120 q313 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q315 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 31⟩ q135)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q314 q312)
   have q316 := @Cash.Proof.hpos ℝ q8 (⟨1160000000000000, 0, 6390⟩) rfl
   have q317 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1160000000000000, 0, 6390⟩) (⟨0, 1160000000000000, 6390⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
   have q318 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 31⟩) (⟨1160000000000000, 0, 6390⟩) (⟨36250000000000, 0, 6390⟩) (@Cash.Proof.epsR ℝ q8 q135) rfl
   have q319 := Cash.Proof.mulL _ _ _ _ _ _ q317 q318 (@Cash.Proof.aj ℝ _ _ _)
   let q321 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 2⟩ q287) (Cash.Proof.leaf ⟨0, 1, 2⟩ q158))
   have q322 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
   have q323 := @Cash.Proof.aLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
   have q324 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
   have q325 := @Cash.Proof.aLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q326 := Cash.L.assemble _ _ _ _ _ _ q10 q10 (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 0⟩) rfl) q324 q325
   have q327 := Cash.L.assemble _ _ _ _ _ _ q326 q10 (@Cash.Proof.hpos ℝ q8 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 0⟩) rfl) q322 q323
   have q328 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q8 q39) (@Cash.Proof.normAtom ℝ q8 q286)
   have q329 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨3, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q296
   have q330 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
   have q331 := @Cash.Proof.left0 ℝ _ q290 q162 q296 Cash.Proof.z q162 q293 (@Cash.Proof.azl ℝ q8 q162)
   let q332 := Cash.Proof.node q290 q162
   have q333 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 3, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q332 (Cash.Proof.leaf ⟨3, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q296 Cash.Proof.z q162 q162 q330 q331 (@Cash.Proof.azl ℝ q8 q162)
   have q334 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q327 q328 (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q157) q187 q329 q333
   have q335 := @Cash.Proof.cLeaf ℝ q8 q287 (⟨1, 0, 2⟩) (⟨0, 1, 2⟩) rfl
   have q336 := @Cash.Proof.cLeaf ℝ q8 q158 (⟨0, 1, 2⟩) (⟨1, 0, 2⟩) rfl
   have q337 := Cash.Proof.both _ _ _ _ _ _ _ q335 q336 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q338 := Cash.Proof.both _ _ _ _ _ _ _ q114 q337 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q339 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) q18 rfl
   have q340 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 2⟩) (⟨3, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q287) rfl
   have q341 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 2⟩) (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q158) rfl
   have q342 := Cash.Proof.mulL _ _ _ _ _ _ q340 q341 (@Cash.Proof.aj ℝ q8 q290 q162)
   have q343 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 3, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q332
   have q345 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q156) (@Eq.refl Bool true)
   have q346 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨8, 0, 0⟩) rfl) q345 (Cash.L.weaken _ 1 3 rfl (Cash.L.packD _ _ q66))
   have q347 := fun (q320 : Cash.L.D q321 3) => have q344 := (Cash.L.posScaleD _ _ _ 3 (@Cash.Proof.hpos ℝ q8 (⟨3, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q339 q342 q343) (Cash.L.negD _ _ _ q338 q320) :);
     (Cash.L.orClash _ _ _ _ q334 q346 q344 :)
   have q348 := @Cash.L.unpackD ℝ q8 q321 Cash.Proof.Kind.eq (Cash.L.refute _ _ q347)
   have q349 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨375000, 0, 198120⟩) (⟨375000, 0, 198120⟩) q18 rfl
   have q350 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 2⟩) (⟨375000, 0, 198120⟩) (⟨125000, 0, 198120⟩) (@Cash.Proof.epsR ℝ q8 q287) rfl
   have q351 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 2⟩) (⟨375000, 0, 198120⟩) (⟨0, 125000, 198120⟩) (@Cash.Proof.epsR ℝ q8 q158) rfl
   have q352 := Cash.Proof.mulL _ _ _ _ _ _ q350 q351 (@Cash.Proof.aj ℝ _ _ _)
   let q353 := Cash.Proof.leaf ⟨0, 125000, 198120⟩ q158
   have q354 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨375000, 0, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨125000, 0, 198120⟩ q287) q353)
   have q355 := Cash.Proof.heqMul _ _ _ q348 (Cash.Proof.mulL _ _ _ _ _ _ q349 q352 q354)
   have q356 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q315 q316 q319) q355 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.right1 ℝ _ _ q353 _ _ _ (@Cash.Proof.aj ℝ _ _ q353)
     (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have q357 := @Cash.Proof.cLeaf ℝ q8 q287 (⟨0, 125000, 198120⟩) (⟨125000, 0, 198120⟩) rfl
   have q358 := @Cash.Proof.aLeaf ℝ q8 q135 (⟨1250000000000, 0, 198120⟩) (⟨36250000000000, 0, 6390⟩) (⟨1125000000000000, 0, 198120⟩) rfl
   let q359 := Cash.Proof.leaf ⟨1125000000000000, 0, 198120⟩ q135
   have q360 := Cash.Proof.right0 _ _ _ _ _ q358 (@Cash.Proof.aj ℝ q8 q359 q353)
   let q361 := Cash.Proof.node q359 q353
   have q362 := Cash.Proof.both _ _ _ _ _ _ _ q357 q360 (@Cash.Proof.azl ℝ q8 q361)
   have q363 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1160000000000000, 6390⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨375000, 0, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q361
   have q364 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.Proof.heqMul _ _ _ q297 q300) q356 (Cash.Proof.right1 _ _ _ _ _ q362 q363)
   have q365 := @Cash.Proof.aLeaf ℝ q8 q135 (⟨125000000000000, 0, 198120⟩) (⟨1125000000000000, 0, 198120⟩) (⟨1250000000000000, 0, 198120⟩) rfl
   let q366 := Cash.Proof.leaf ⟨1250000000000000, 0, 198120⟩ q135
   have q367 := Cash.Proof.right0 _ _ _ _ _ q365 (@Cash.Proof.aj ℝ q8 q366 q353)
   let q368 := Cash.Proof.node q366 q353
   have q369 := Cash.Proof.left1 _ _ _ _ _ q367 (@Cash.Proof.aj ℝ q8 q275 q368)
   have q370 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1160000000000000, 6390⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨375000, 0, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.node q275 q368)
   have q371 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ q278 q364 (Cash.Proof.right1 _ _ _ _ _ q369 q370)
   have q372 := @Cash.Proof.cLeaf ℝ q8 q154 (⟨125000, 0, 198120⟩) (⟨0, 125000, 198120⟩) rfl
   have q373 := @Cash.Proof.cLeaf ℝ q8 q135 (⟨0, 1250000000000000, 198120⟩) (⟨1250000000000000, 0, 198120⟩) rfl
   have q374 := @Cash.Proof.cLeaf ℝ q8 q158 (⟨125000, 0, 198120⟩) (⟨0, 125000, 198120⟩) rfl
   have q375 := Cash.Proof.both _ _ _ _ _ _ _ q373 q374 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q376 := @Cash.Proof.both ℝ _ q179 q228 q275 q368 Cash.Proof.z Cash.Proof.z Cash.Proof.z q372 q375 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
   have q377 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨1160000000000000, 0, 6390⟩) (⟨0, 1160000000000000, 6390⟩) rfl
   have q378 := @Cash.Proof.aLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 573121, 198120⟩) (⟨375000, 0, 198120⟩) (⟨0, 1, 0⟩) rfl
   have q379 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨125000, 0, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q380 := @Cash.Proof.azl ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨125000, 0, 198120⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
   have q381 := Cash.Proof.both _ _ _ _ _ _ _ q377 (Cash.Proof.left0 _ _ _ _ _ q378 q379) q380
   have q382 := @Cash.Proof.azr ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨125000, 0, 198120⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
   have q385 := fun (q1 : ¬q4 ≤ q7) => have q197 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q196 (Cash.Proof.negLE _ _ _ q1) :); have q202 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 47⟩) rfl) q201
     (Cash.L.packD _ _ q197) :); have q205 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨48, 0, 0⟩) rfl) q204 q202 :); have q211 := (fun (q183 : Cash.L.D q184 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _
     (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q45) q206 q208 q209 _ 1 _ _ q185 (Cash.L.packD _ _ q186) q205 q183 (@Eq.refl Bool true) :); have q212 := (@Cash.L.unpackD ℝ q8 q184 Cash.Proof.Kind.gt (Cash.L.refute _ _ q211) :);
     have q217 := (Cash.Proof.hmul _ _ _ _ _ q212 (@Cash.Proof.hpos ℝ q8 (⟨125000, 0, 198120⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q213 q214 q216) :); have q218 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q182 q217
     (@Cash.Proof.left0 ℝ _ q178 _ _ _ _ (@Cash.Proof.right1 ℝ _ q215 _ q178 _ _ (@Cash.Proof.ajs ℝ _ q178 _) (@Cash.Proof.aj ℝ _ q215 _)) (@Cash.Proof.aj ℝ _ _ _)) :);
     have q232 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q152 q218 (Cash.Proof.both _ _ _ _ _ _ _ q226 q229 q231) :); have q245 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q109 q232 q244 :);
     have q383 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q245 q371 (Cash.Proof.both _ _ _ _ _ _ _ q381 q376 q382) :); have q384 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q24 q383
     (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q114 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) :); (Cash.Proof.hfalse q384 :)
   exact Classical.byContradiction q385)

variable {R : Stage K}

/-- A bound after projection, on positive slices. -/
def After (f : R.A → R.A) (l : Line) (a : ℝ) (x : R.A) :=
  ∀ p : R.Point, R.Mark l (a*p.r) (f (p.e x))

def Small (axis : Axis) (f : R.A → R.A) (x : R.A) :=
  ∀ m : Line, m.axis = axis → After f m (-r.radius) x

structure Prepared (axis : Axis) (x : R.A) : Prop where
  first : R.Bounded (Line.base axis) r.coarse.rad x
  bin k : r.Small axis (R.box (Line.base axis) (r.coarse.label k) (r.coarse.right k)) x
  sign (l : Line) : l.axis = axis →
    After (R.high l 0) l (2*r.gap) x ∧ r.Small axis (R.high l 0) x

variable {r} {f : R.A → R.A} {l : Line} {a : ℝ} {x y : R.A} {axis : Axis}

lemma after_iff (h : R.Matches f x y) : After f l a x ↔ R.Slope l a y := by
  unfold After Slope; exact forall_congr' fun p => by rw [h p]

lemma Small.bound (g : r.Small axis f x) (h : R.Matches f x y) (hl : l.axis = axis) :
    R.Bounded l r.radius y :=
  ⟨(after_iff h).mp (g _ hl), (after_iff h).mp (g (-l) hl)⟩

lemma After.keep (g : After f l a x) {u : Cuts} {i}
    (h : R.Matches (u.act R) x y) (hu : u.Over i) (hi : l.axis ≠ i)
    (e : Function.Commute f (u.act R)) :
    After f l a y := by
  intro p
  rw [h p,e _]
  exact hu.mark hi (g p)

lemma Prepared.take (g : r.Prepared axis x) {u : Cuts} {i}
    (h : R.Matches (u.act R) x y) (hu : u.Over i) (hi : axis ≠ i) :
    r.Prepared axis y where
  first :=
    ⟨fun p => by rw [h p]; exact hu.mark hi (g.first.lo p),
     fun p => by rw [h p]; exact hu.mark hi (g.first.hi p)⟩
  bin k m hm := (g.bin k m hm).keep h hu (hm ▸ hi) (hu.comm_box hi _ _)
  sign l hl :=
    let e := hu.comm (R := R) (l := l) (hl ▸ hi) 0
    ⟨(g.sign l hl).1.keep h hu (hl ▸ hi) e,
     fun m hm => ((g.sign l hl).2 m hm).keep h hu (hm ▸ hi) e⟩

end Resolution

namespace Game

open Resolution

set_option maxHeartbeats 4000000 in
private lemma lines {G : Game K} {P : Line → G.Scope → Prop} {g}
    (h : ∀ l, G.Get g (P l)) :
    G.Get (g-8) (fun U => ∀ l, P l U) := by
  let := Fintype.ofFinite Line
  refine Get.batch h _ ?_
  have n := Fintype.card_le_of_injective (fun l : Line => (l.axis,l.fst,l.snd))
    (by rintro ⟨i,r,s,h⟩ ⟨j,t,u,f⟩ e; cases e; rfl)
  simp only [Axis,Fintype.card_prod,Fintype.card_fin] at n
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
   let q3 := g - (g - 8)
   let q4 := rexp q3
   let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q6 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨7, 0, 0⟩ Cash.Proof.eps)
   have q7 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
   have q8 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨7, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q9 := Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 0⟩) (⟨1, 0, 0⟩) (⟨83333, 0, 0⟩) q8 rfl
   have q10 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q11 := Cash.Proof.mLeaf _ _ _ (⟨233946, 0, 0⟩) (⟨1, 0, 0⟩) (⟨233946, 0, 0⟩) q10 rfl
   have q12 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨7, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 83333, 0⟩) (⟨83333, 0, 0⟩) rfl
   have q13 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨233946, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q14 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q6 q7 (@Cash.Proof.hpos ℝ q5 (⟨7, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q9 q11 (Cash.Proof.left1 _ _ _ _ _ q12 q13) (@Eq.refl Bool true)
   have q15 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q16 := Cash.Proof.mLeaf _ _ _ (⟨233946, 0, 0⟩) (⟨1, 0, 233945⟩) (⟨1, 0, 0⟩) q15 rfl
   have q17 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨7, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q18 := Cash.Proof.mLeaf _ _ _ (⟨0, 83333, 0⟩) (⟨1, 0, 233945⟩) (⟨0, 83333, 233945⟩) q17 rfl
   have q19 := Cash.Proof.mulL _ _ _ _ _ _ q16 q18 (@Cash.Proof.aj ℝ _ _ _)
   have q20 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 233945⟩) rfl) q19 (Cash.L.packD _ _ q14)
   have q21 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 83333, 233945⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨7, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q20
   have q22 := @Cash.Proof.hpos ℝ q5 (⟨100000000, 0, 69314718⟩) rfl
   have q23 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q24 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
   have q25 := Cash.L.log2Upper _ _ q7 (Cash.Proof.left1 _ _ _ _ _ q23 q24)
   have q26 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
   have q27 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q15 rfl
   have q28 := Cash.Proof.mulL _ _ _ _ _ _ q26 q27 (@Cash.Proof.aj ℝ _ _ _)
   have q29 := Cash.L.posScaleD _ _ _ 1 q22 q28 (Cash.L.packD _ _ q25)
   have q30 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q29
   have q31 := @Cash.Proof.hpos ℝ q5 (⟨69618629163088046049751547, 0, 731081249999999999⟩) rfl
   have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨69618629163088046049751547, 0, 731081249999999999⟩) (⟨69618629163088046049751547, 0, 731081249999999999⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
   have q33 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨69618629163088046049751547, 0, 731081249999999999⟩) (⟨0, 1004384496791915813, 7310812499⟩) q15 rfl
   have q34 := Cash.Proof.mulL _ _ _ _ _ _ q32 q33 (@Cash.Proof.aj ℝ _ _ _)
   have q35 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
   have q36 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre g 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q37 := Cash.Proof.both _ _ _ _ _ _ _ q35 q36 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q38 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
   have q39 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q5 8) q38
   have q40 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre g 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 8, 0⟩ Cash.Proof.eps)
   have q41 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 g) q39 q40
   have q42 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨8, 0, 0⟩ Cash.Proof.eps)
   have q43 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 g) (Cash.Proof.normNeg _ _ _ q41 q37) (Cash.Proof.right1 _ _ _ _ _ q36 q42)
   let q44 := Cash.Proof.pre (log q4) 1 Cash.Proof.eps
   have q45 := @Cash.Proof.cLeaf ℝ q5 q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q46 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (log q4)) q45
   let q47 := Cash.Proof.leaf ⟨0, 1, 0⟩ q44
   have q48 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨8, 0, 0⟩ Cash.Proof.eps) q47
   have q49 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q43 q46 q48) (And.right (Cash.L.Rules.exp q3))
   have q50 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
   have q51 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) (@Cash.Proof.epsR ℝ q5 q44) rfl
   have q52 := Cash.Proof.mulL _ _ _ _ _ _ q50 q51 (@Cash.Proof.aj ℝ _ _ _)
   have q53 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 7⟩) rfl) q52 (Cash.L.packD _ _ q49)
   have q54 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 7⟩ q44)) Cash.Proof.Kind.eq q53
   have q55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 333332, 116972⟩) (⟨0, 333332, 116972⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
   have q56 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 7⟩) (⟨0, 333332, 116972⟩) (⟨83333, 0, 233945⟩) (@Cash.Proof.epsR ℝ q5 q44) rfl
   have q57 := Cash.Proof.mulL _ _ _ _ _ _ q55 q56 (@Cash.Proof.aj ℝ _ _ _)
   have q58 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨69618629163088046049751547, 0, 731081249999999999⟩) (⟨0, 333332, 116972⟩) (⟨23206209026587682016583849, 0, 243693749999999999⟩) rfl
   let q59 := Cash.Proof.leaf ⟨83333, 0, 233945⟩ q44
   have q60 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨23206209026587682016583849, 0, 243693749999999999⟩ Cash.Proof.eps) q59
   have q61 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨23206209026587682016583849, 0, 243693749999999999⟩ Cash.Proof.eps) q59) (Cash.Proof.leaf ⟨0, 1004384496791915813, 7310812499⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q62 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q58 q60) q61
   have q63 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q30 q31 q34) (Cash.Proof.heqMul _ _ _ q54 q57) q62
   let q65 : ℝ := Cash.Proof.pre (Nat.cast (Fintype.card Line)) 1 Cash.Proof.eps
   let q66 := Cash.Proof.leaf ⟨1, 0, 0⟩ q65
   let q67 := Cash.Proof.pre (Cash.L.Lg q66) 1 Cash.Proof.eps
   let q68 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ q67) (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre
     (Cash.L.Lg (Cash.Proof.leaf ⟨7, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
   have q69 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 63, 0⟩) (⟨63, 0, 0⟩) rfl
   have q70 := Cash.Proof.left0 _ _ _ _ _ q69 (@Cash.Proof.azl ℝ q5 q66)
   have q72 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q4) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q5 Cash.Proof.z))
     (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp q3))
   have q73 := @Cash.Proof.normAtom ℝ q5 (Nat.cast (Fintype.card Line))
   let q74 := Cash.Proof.pre q4 1 Cash.Proof.eps
   have q75 := @Cash.Proof.cLeaf ℝ q5 q74 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q76 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q4) q75
   have q77 := @Cash.Proof.aj ℝ q5 q66 (Cash.Proof.leaf ⟨0, 1, 0⟩ q74)
   have q79 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q5 q4) (@Cash.Proof.normAtom ℝ q5 (log q4))
   have q80 := @Cash.Proof.cLeaf ℝ q5 q74 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q81 := @Cash.Proof.left1 ℝ _ q66 (Cash.Proof.leaf ⟨0, 1, 0⟩ q74) (Cash.Proof.leaf ⟨1, 0, 0⟩ q74) Cash.Proof.z q66 q80 (@Cash.Proof.azr ℝ q5 q66)
   have q82 := @Cash.Proof.cLeaf ℝ q5 q44 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q83 := Cash.Proof.leaf ⟨1, 0, 0⟩ q67
   have q84 := Cash.Proof.left0 _ _ _ _ _ q82 (@Cash.Proof.azl ℝ q5 q83)
   have q85 := @Cash.Proof.cLeaf ℝ q5 q67 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q86 := Cash.Proof.both _ _ _ _ _ _ _ q45 q85 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   let q87 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q44) (Cash.Proof.leaf ⟨0, 1, 0⟩ q67)
   have q90 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨63, 0, 0⟩) (⟨63, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
   have q91 := @Cash.L.topD ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
   have q92 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨63, 0, 0⟩) rfl) q90 q91
   have q93 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨9, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
   have q94 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 3) (@Cash.Proof.normNat ℝ q5 3) q93
   have q95 := Cash.Proof.mLeaf _ _ _ (⟨7, 0, 0⟩) (⟨9, 0, 0⟩) (⟨63, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
   have q96 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 7) (Eq.trans (@Cash.Rules.castNatMul ℝ q5 3 3) q94) q95
   have q97 := Eq.trans (@Cash.Rules.castNatMul ℝ q5 7 (3 * 3)) q96
   have q98 := @Cash.Proof.cLeaf ℝ q5 q65 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q99 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨63, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q65)
   have q100 := Cash.Proof.normSub _ _ _ _ _ q97 (Cash.Proof.normNeg _ _ _ q73 q98) q99
   have q101 := @Cash.Proof.sendCmp ℝ q5 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge (Fintype.card Line) (7 * (3 * 3)) n
   have q102 := Cash.L.packD _ _ (Cash.Proof.certify _ _ _ _ q100 q101)
   have q103 := Cash.Proof.mLeaf _ _ _ (⟨63, 0, 0⟩) (⟨1, 0, 62⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
   have q104 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 62⟩) (⟨0, 1, 62⟩) (@Cash.Proof.epsR ℝ q5 q65) rfl
   have q105 := Cash.Proof.mulL _ _ _ _ _ _ q103 q104 (@Cash.Proof.aj ℝ _ _ _)
   have q106 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 62⟩) rfl) q105 q102
   have q107 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q108 := @Cash.Proof.cLeaf ℝ q5 q65 (⟨0, 1, 62⟩) (⟨1, 0, 62⟩) rfl
   have q109 := Cash.Proof.both _ _ _ _ _ _ _ q107 q108 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q110 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨63, 0, 0⟩) (⟨0, 63, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
   have q111 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 62⟩) (⟨63, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q65) rfl
   have q112 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 63, 0⟩ Cash.Proof.eps) q66
   have q113 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q5 (⟨63, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q110 q111 q112) (Cash.L.negD _ _ _ q109 q106)
   have q114 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q115 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q114 rfl
   have q116 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q67) rfl
   have q117 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) q17 rfl
   have q118 := Cash.Proof.mulL _ _ _ _ _ _ q116 q117 (@Cash.Proof.aj ℝ _ q83 _)
   have q119 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node q83 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨7, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
   have q120 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q121 := @Cash.Proof.cLeaf ℝ q5 q67 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q122 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨7, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q123 := Cash.Proof.both _ _ _ _ _ _ _ q121 q122 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q124 := Cash.Proof.both _ _ _ _ _ _ _ q120 q123 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q126 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)
   have q127 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q128 := Cash.L.assemble _ _ _ _ _ _ q126 q126 (@Cash.Proof.hpos ℝ q5 (⟨3, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨3, 0, 0⟩) rfl) q93 q127
   have q129 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨7, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q130 := Cash.L.assemble _ _ _ _ _ _ q6 q128 (@Cash.Proof.hpos ℝ q5 (⟨7, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨9, 0, 0⟩) rfl) q95 q129
   have q131 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q132 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨7, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q133 := @Cash.Proof.left1 ℝ _ q83 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨7, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨7, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) Cash.Proof.z q83 q132 (@Cash.Proof.azr ℝ q5 q83)
   have q134 := Cash.Proof.both _ _ _ _ _ _ _ q131 q133 (@Cash.Proof.azl ℝ q5 q83)
   have q138 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨83333, 0, 116972⟩) (⟨83333, 0, 116972⟩) q114 rfl
   have q139 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨83333, 0, 116972⟩) (⟨0, 83333, 233945⟩) (@Cash.Proof.epsR ℝ q5 q67) rfl
   have q140 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨83333, 0, 116972⟩) (⟨83333, 0, 233945⟩) q17 rfl
   have q141 := Cash.Proof.mulL _ _ _ _ _ _ q139 q140 (@Cash.Proof.aj ℝ _ _ _)
   have q142 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨83333, 0, 116972⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 83333, 233945⟩ q67) (Cash.Proof.leaf
     ⟨83333, 0, 233945⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨7, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
   have q149 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨83333, 0, 233945⟩) (⟨0, 83333, 233945⟩) (@Cash.Proof.epsR ℝ q5 q44) rfl
   have q150 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨83333, 0, 233945⟩) (⟨83333, 0, 233945⟩) (@Cash.Proof.epsR ℝ q5 q67) rfl
   have q151 := Cash.Proof.mulL _ _ _ _ _ _ q149 q150 (@Cash.Proof.aj ℝ _ _ _)
   have q153 := @Cash.Proof.hpos ℝ q5 (⟨50000000, 0, 34657358⟩) rfl
   have q154 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
   have q155 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q156 := Cash.L.log2Lower _ _ q7 (Cash.Proof.left0 _ _ _ _ _ q154 q155)
   have q157 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q158 := Cash.Proof.both _ _ _ _ _ _ _ q154 q157 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q159 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
   have q160 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q15 rfl
   have q161 := Cash.Proof.mulL _ _ _ _ _ _ q159 q160 (@Cash.Proof.aj ℝ _ _ _)
   have q162 := Cash.L.posScaleD _ _ _ 2 q153 q161 (Cash.L.negD _ _ 1 q158 (Cash.L.packD _ _ q156))
   have q163 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
   have q164 := Cash.Proof.both _ _ _ _ _ _ _ q107 q163 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q165 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q164 q162)
   have q166 := @Cash.Proof.hpos ℝ q5 (⟨23206209026587682016583849, 0, 243693749999999999⟩) rfl
   have q167 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨23206209026587682016583849, 0, 243693749999999999⟩) (⟨0, 23206209026587682016583849, 243693749999999999⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
   have q168 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨23206209026587682016583849, 0, 243693749999999999⟩) (⟨2008768962452189333, 0, 14621624999⟩) q15 rfl
   have q169 := Cash.Proof.mulL _ _ _ _ _ _ q167 q168 (@Cash.Proof.aj ℝ _ _ _)
   have q170 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q171 := Cash.Proof.mLeaf _ _ _ (⟨125000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨125000, 0, 0⟩) q170 rfl
   have q172 := Cash.Proof.mLeaf _ _ _ (⟨198121, 0, 0⟩) (⟨1, 0, 0⟩) (⟨198121, 0, 0⟩) q10 rfl
   have q173 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 125000, 0⟩) (⟨125000, 0, 0⟩) rfl
   have q174 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨198121, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q175 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q126 q7 (@Cash.Proof.hpos ℝ q5 (⟨3, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q171 q172 (Cash.Proof.left0 _ _ _ _ _ q173 q174) (@Eq.refl Bool true)
   have q176 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨198121, 0, 0⟩) (⟨0, 198121, 0⟩) rfl
   have q177 := Cash.Proof.both _ _ _ _ _ _ _ q173 q176 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q178 := Cash.Proof.mLeaf _ _ _ (⟨125000, 0, 0⟩) (⟨1, 0, 124999⟩) (⟨1, 0, 0⟩) q114 rfl
   have q179 := Cash.Proof.mLeaf _ _ _ (⟨0, 198121, 0⟩) (⟨1, 0, 124999⟩) (⟨0, 198121, 124999⟩) q15 rfl
   have q180 := Cash.Proof.mulL _ _ _ _ _ _ q178 q179 (@Cash.Proof.aj ℝ _ _ _)
   have q181 := Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 124999⟩) rfl) q180 (Cash.L.negD _ _ 1 q177 (Cash.L.packD _ _ q175))
   have q182 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 198121, 124999⟩) (⟨198121, 0, 124999⟩) rfl
   have q183 := Cash.Proof.both _ _ _ _ _ _ _ q120 q182 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q184 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨198121, 0, 124999⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q183 q181)
   have q185 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨83333, 0, 116972⟩) (⟨0, 83333, 116972⟩) q114 rfl
   have q186 := Cash.Proof.mLeaf _ _ _ (⟨198121, 0, 124999⟩) (⟨83333, 0, 116972⟩) (⟨16510017293, 0, 14621624999⟩) q15 rfl
   have q187 := Cash.Proof.mulL _ _ _ _ _ _ q185 q186 (@Cash.Proof.aj ℝ _ _ _)
   have q188 := Cash.Proof.hmul _ _ _ _ _ q184 (@Cash.Proof.hpos ℝ q5 (⟨83333, 0, 116972⟩) rfl) q187
   have q189 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2008768962452189333, 0, 14621624999⟩) (⟨16510017293, 0, 14621624999⟩)
     (⟨1004384489481103313, 0, 7310812499⟩) rfl
   have q190 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 23206209026587682016583849, 243693749999999999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 83333, 116972⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q191 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 23206209026587682016583849, 243693749999999999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 83333, 116972⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1004384489481103313, 0, 7310812499⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q192 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q165 q166 q169) q188 (Cash.Proof.both _ _ _ _ _ _ _ q190 q189 q191)
   have q194 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨83333, 0, 116972⟩) (⟨0, 83333, 116972⟩) rfl
   have q195 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨23206209026587682016583849, 0, 243693749999999999⟩) (⟨0, 23206209026587682016583849, 243693749999999999⟩) rfl
   have q196 := @Cash.Proof.cLeaf ℝ q5 q44 (⟨83333, 0, 233945⟩) (⟨0, 83333, 233945⟩) rfl
   have q197 := Cash.Proof.both _ _ _ _ _ _ _ q195 q196 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q198 := Cash.Proof.both _ _ _ _ _ _ _ q197 q194 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q199 := @Cash.Proof.cLeaf ℝ q5 q67 (⟨0, 83333, 233945⟩) (⟨83333, 0, 233945⟩) rfl
   have q200 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1004384496791915813, 7310812499⟩) (⟨1004384489481103313, 0, 7310812499⟩) (⟨0, 1, 0⟩) rfl
   have q201 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨83333, 0, 233945⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨7, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q202 := @Cash.Proof.azl ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨83333, 0, 233945⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨7, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
   have q203 := Cash.Proof.both _ _ _ _ _ _ _ q199 (Cash.Proof.left0 _ _ _ _ _ q200 q201) q202
   have q206 := fun (q1 : ¬Nat.cast (Fintype.card Line) ≤ q4) => have q78 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q73 q76 q77) (Cash.Proof.negLE _ _ _ q1) :); have q89 := (fun (q71 : Cash.L.D q66 6) =>
     Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q66) q79 q81 q84 _ 1 1 7 q71 (Cash.L.packD _ _ q72) (Cash.L.packD _ _ q78) (Cash.L.negD _ _ _ q86 (@Cash.L.topD ℝ q5 q87)) (@Eq.refl Bool true) :);
     have q136 := (fun (q64 : Cash.L.D q68 2) => have q125 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q115 q118 q119) (Cash.L.negD _ _ _ q124 q64) :);
     (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q66) q130 q70 q134 _ _ _ _ (Cash.L.refute _ _ q89) q92 q113 q125 (@Eq.refl Bool true) :) :); have q137 := (@Cash.L.unpackD ℝ q5 q68 Cash.Proof.Kind.ge
     (Cash.L.refute _ _ q136) :); have q143 := (Cash.Proof.hmul _ _ _ _ _ q137 (@Cash.Proof.hpos ℝ q5 (⟨83333, 0, 116972⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q138 q141 q142) :);
     have q144 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q63 q143 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     (@Cash.Proof.aj ℝ _ _ _)) :); have q147 := (fun (q145 : Cash.L.D q87 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q66) q79 q81 q84 _ 1 1 6 (@Cash.L.topD ℝ q5 q66) (Cash.L.packD _ _ q72)
     (Cash.L.packD _ _ q78) (@Cash.L.negD ℝ _ q87 _ 5 q86 q145) rfl :); have q148 := (@Cash.L.unpackD ℝ q5 (Cash.Proof.node q47 q83) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q86 (Cash.L.refute _ _ q147)) :);
     have q152 := (Cash.Proof.hmul _ _ _ _ _ q148 (@Cash.Proof.hpos ℝ q5 (⟨83333, 0, 233945⟩) rfl) q151 :); have q193 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q152 q192 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
     (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) :); have q204 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q144 q193
     (Cash.Proof.both _ _ _ _ _ _ _ q198 q203 q202) :); have q205 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q21 q204 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q157 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
     (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q205 :)
   exact Classical.byContradiction q206)

variable (G : Game K) [G.Live] {r : Resolution} {x : G.Signal}

private lemma bound (hx : Integer (100000*r.p) x) :
    G.Get (50000*r.p) (fun U => ∀ w ∈ U, ∀ l, w.Slope l (-r.radius) x) := by
  have hr := r.big
  refine (lines (Live.compact (by (set_option backward.isDefEq.respectTransparency false in
                                   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 99998)
                                   let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                   have q4 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre r.p 1 Cash.Proof.eps) (⟨100000, 0, 0⟩) (⟨0, 100000, 0⟩) rfl
                                   have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normNat ℝ _ 100000) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.epsL ℝ _ _) rfl)) q4
                                   have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q5 (@Cash.Proof.aj ℝ _ _ _)
                                   have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3199999, 0, 0⟩) (⟨3199999, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                   have q9 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨3199999, 0, 0⟩) rfl) q8
                                   have q10 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                   have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 32) q10
                                   have q12 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre r.p 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                   have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 r.p) q11 q12
                                   have q14 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q13 hr
                                   have q15 := Cash.Proof.mLeaf _ _ _ (⟨0, 32, 0⟩) (⟨100000, 0, 0⟩) (⟨0, 3200000, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                   have q16 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre r.p 1 Cash.Proof.eps)
                                   have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100000, 0, 0⟩) (⟨100000, 0, 0⟩) q16 rfl
                                   have q18 := Cash.Proof.mulL _ _ _ _ _ _ q15 q17 (@Cash.Proof.aj ℝ _ _ _)
                                   have q19 := Cash.Proof.hmul _ _ _ _ _ q14 (@Cash.Proof.hpos ℝ q3 (⟨100000, 0, 0⟩) rfl) q18
                                   have q20 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨3199999, 0, 0⟩) (⟨0, 3200000, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q21 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨100000, 0, 0⟩ (Cash.Proof.pre r.p 1 Cash.Proof.eps))
                                   have q22 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q9 q19 (Cash.Proof.right0 _ _ _ _ _ q20 q21)
                                   have q24 := fun (q1 : ¬1 ≤ 100000 * r.p) => have q7 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q6 (Cash.Proof.negLE _ _ _ q1) :); have q23 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q7 q22
                                     (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q23 :)
                                   exact Classical.byContradiction q24)) hx)).use (by (set_option backward.isDefEq.respectTransparency false in
                                                                                       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 49998)
                                                                                       have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 99998)
                                                                                       have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
                                                                                       let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                                       have q6 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                                                                                       have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q5 8) q6
                                                                                       have q8 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre r.p 1 Cash.Proof.eps)
                                                                                       have q9 := Cash.Proof.mLeaf _ _ _ (⟨100000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100000, 0, 0⟩) q8 rfl
                                                                                       have q10 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 100000) (@Cash.Proof.normAtom ℝ q5 r.p) q9
                                                                                       have q11 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨100000, 0, 0⟩ (Cash.Proof.pre r.p 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 8, 0⟩ Cash.Proof.eps)
                                                                                       have q12 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                                                                                       have q13 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre r.p 1 Cash.Proof.eps) (⟨100000, 0, 0⟩) (⟨0, 100000, 0⟩) rfl
                                                                                       have q14 := Cash.Proof.both _ _ _ _ _ _ _ q12 q13 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                                       have q15 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normSub _ _ _ _ _ q10 q7 q11) q14
                                                                                       have q16 := Cash.Proof.mLeaf _ _ _ (⟨50000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨50000, 0, 0⟩) q8 rfl
                                                                                       have q17 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 50000) (@Cash.Proof.normAtom ℝ q5 r.p) q16
                                                                                       have q18 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre r.p 1 Cash.Proof.eps) (⟨50000, 0, 0⟩) (⟨0, 100000, 0⟩) (⟨0, 50000, 0⟩) rfl
                                                                                       have q19 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨8, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 50000, 0⟩ (Cash.Proof.pre r.p 1 Cash.Proof.eps))
                                                                                       have q20 := Cash.Proof.normSub _ _ _ _ _ q17 q15 (Cash.Proof.right1 _ _ _ _ _ q18 q19)
                                                                                       have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1599992, 0, 0⟩) (⟨1599992, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                                                       have q23 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨1599992, 0, 0⟩) rfl) q22
                                                                                       have q24 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                                                                       have q25 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q5 32) q24
                                                                                       have q26 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre r.p 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                                                                       have q27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 r.p) q25 q26
                                                                                       have q28 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q27 hr
                                                                                       have q29 := Cash.Proof.mLeaf _ _ _ (⟨0, 32, 0⟩) (⟨50000, 0, 0⟩) (⟨0, 1600000, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                                                       have q30 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre r.p 1 Cash.Proof.eps)
                                                                                       have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨50000, 0, 0⟩) (⟨50000, 0, 0⟩) q30 rfl
                                                                                       have q32 := Cash.Proof.mulL _ _ _ _ _ _ q29 q31 (@Cash.Proof.aj ℝ _ _ _)
                                                                                       have q33 := Cash.Proof.hmul _ _ _ _ _ q28 (@Cash.Proof.hpos ℝ q5 (⟨50000, 0, 0⟩) rfl) q32
                                                                                       have q34 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨1599992, 0, 0⟩) (⟨0, 1600000, 0⟩) (⟨0, 8, 0⟩) rfl
                                                                                       have q35 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 8, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000, 0, 0⟩ (Cash.Proof.pre r.p 1 Cash.Proof.eps))
                                                                                       have q36 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q23 q33 (Cash.Proof.right0 _ _ _ _ _ q34 q35)
                                                                                       have q38 := fun (q1 : ¬50000 * r.p ≤ 100000 * r.p - 8) => have q21 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q20 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                                                                                         have q37 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q21 q36 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q6 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                                                                         (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q37 :)
                                                                                       exact Classical.byContradiction q38)) ?_
  exact fun _ h w hw l => (h l w hw).lower (by (set_option backward.isDefEq.respectTransparency false in
                                                have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 30)
                                                have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 99998)
                                                let q4 := 32 * (100000 * r.p)
                                                let q5 := rexp q4
                                                let q7 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                let q8 := Cash.Proof.pre (log q5) 1 Cash.Proof.eps
                                                have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                let q10 := rexp (10 ^ 7 * r.p)
                                                let q11 := Cash.Proof.pre (log q10) 1 Cash.Proof.eps
                                                let q12 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
                                                let q13 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) q12
                                                have q14 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q10 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q10) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                  (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (10 ^ 7 * r.p)))
                                                let q15 := Cash.Proof.pre q10 1 Cash.Proof.eps
                                                have q16 := @Cash.Proof.cLeaf ℝ q7 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q10) q16
                                                let q18 := Cash.Proof.pre q5 1 Cash.Proof.eps
                                                have q19 := @Cash.Proof.cLeaf ℝ q7 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q5) q19
                                                have q21 := @Cash.Proof.cLeaf ℝ q7 q18 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                let q22 := Cash.Proof.leaf ⟨1, 0, 0⟩ q18
                                                have q23 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q15) q22
                                                have q24 := Cash.Proof.normSub _ _ _ _ _ q17 (Cash.Proof.normNeg _ _ _ q20 q21) q23
                                                have q26 := @Cash.Proof.cLeaf ℝ q7 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q27 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q15) q22 (Cash.Proof.leaf ⟨1, 0, 0⟩ q15) (Cash.Proof.leaf ⟨0, 1, 0⟩ q18) Cash.Proof.z Cash.Proof.z Cash.Proof.z q26 q19
                                                  (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                have q28 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q7 q10) (@Cash.Proof.normAtom ℝ _ _)
                                                have q29 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q7 q5) (@Cash.Proof.normAtom ℝ _ _)
                                                have q30 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q15)
                                                have q31 := @Cash.Proof.cLeaf ℝ q7 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                let q32 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
                                                have q33 := Cash.Proof.left0 _ _ _ _ _ q31 (@Cash.Proof.azl ℝ q7 q32)
                                                have q34 := @Cash.Proof.cLeaf ℝ q7 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q35 := @Cash.Proof.cLeaf ℝ q7 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q36 := Cash.Proof.both _ _ _ _ _ _ _ q34 q35 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                have q40 := @Cash.Proof.hpos ℝ q7 (⟨100000000, 0, 69314718⟩) rfl
                                                have q41 := @Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                have q42 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q43 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                                have q44 := Cash.L.log2Upper _ _ q41 (Cash.Proof.left1 _ _ _ _ _ q42 q43)
                                                have q45 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                have q46 := @Cash.Proof.epsR ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                have q47 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q46 rfl
                                                have q48 := Cash.Proof.mulL _ _ _ _ _ _ q45 q47 (@Cash.Proof.aj ℝ _ _ _)
                                                have q49 := Cash.L.posScaleD _ _ _ 1 q40 q48 (Cash.L.packD _ _ q44)
                                                have q50 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q49
                                                have q51 := @Cash.Proof.hpos ℝ q7 (⟨15082882854400000, 0, 0⟩) rfl
                                                have q52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨15082882854400000, 0, 0⟩) (⟨15082882854400000, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                have q53 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨15082882854400000, 0, 0⟩) (⟨0, 21760000000000000, 0⟩) q46 rfl
                                                have q54 := Cash.Proof.mulL _ _ _ _ _ _ q52 q53 (@Cash.Proof.aj ℝ _ _ _)
                                                have q55 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                                let q56 := Cash.Proof.pre r.p 1 Cash.Proof.eps
                                                have q57 := @Cash.Proof.cLeaf ℝ q7 q56 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q58 := Cash.Proof.both _ _ _ _ _ _ _ q55 q57 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                have q59 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                                have q60 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q7 32) q59
                                                let q61 := Cash.Proof.leaf ⟨1, 0, 0⟩ q56
                                                have q62 := @Cash.Proof.ajs ℝ q7 q61 (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                                have q63 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 r.p) q60 q62
                                                have q64 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q63 hr
                                                have q65 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                have q66 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 31⟩) (⟨0, 1, 31⟩) (@Cash.Proof.epsR ℝ q7 q56) rfl
                                                have q67 := Cash.Proof.mulL _ _ _ _ _ _ q65 q66 (@Cash.Proof.aj ℝ _ _ _)
                                                have q68 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 31⟩) rfl) q67 (Cash.L.negD _ _ 5 q58 (Cash.L.packD _ _ q64))
                                                have q69 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q70 := @Cash.Proof.cLeaf ℝ q7 q56 (⟨0, 1, 31⟩) (⟨1, 0, 31⟩) rfl
                                                have q71 := Cash.Proof.both _ _ _ _ _ _ _ q69 q70 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                have q72 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 31⟩ q56)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q71 q68)
                                                have q73 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨217600000, 0, 0⟩) (⟨0, 217600000, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                have q74 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 31⟩) (⟨217600000, 0, 0⟩) (⟨6800000, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q56) rfl
                                                have q75 := Cash.Proof.mulL _ _ _ _ _ _ q73 q74 (@Cash.Proof.aj ℝ _ _ _)
                                                have q76 := Cash.Proof.hmul _ _ _ _ _ q72 (@Cash.Proof.hpos ℝ q7 (⟨217600000, 0, 0⟩) rfl) q75
                                                have q77 := @Cash.Proof.aLeaf ℝ q7 Cash.Proof.eps (⟨15082882854400000, 0, 0⟩) (⟨0, 217600000, 0⟩) (⟨15082882636800000, 0, 0⟩) rfl
                                                have q78 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨15082882636800000, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨6800000, 0, 0⟩ q56)
                                                have q79 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨15082882636800000, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨6800000, 0, 0⟩ q56)) (Cash.Proof.leaf ⟨0, 21760000000000000, 0⟩
                                                  (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                have q80 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q77 q78) q79
                                                have q81 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q50 q51 q54) q76 q80
                                                have q82 := @Cash.Proof.hpos ℝ q7 (⟨50000000, 0, 34657358⟩) rfl
                                                have q83 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                                have q84 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                have q85 := Cash.L.log2Lower _ _ q41 (Cash.Proof.left0 _ _ _ _ _ q83 q84)
                                                have q86 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q87 := Cash.Proof.both _ _ _ _ _ _ _ q83 q86 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                have q88 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                have q89 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q46 rfl
                                                have q90 := Cash.Proof.mulL _ _ _ _ _ _ q88 q89 (@Cash.Proof.aj ℝ _ _ _)
                                                have q91 := Cash.L.posScaleD _ _ _ 2 q82 q90 (Cash.L.negD _ _ 1 q87 (Cash.L.packD _ _ q85))
                                                have q92 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                                have q93 := Cash.Proof.both _ _ _ _ _ _ _ q69 q92 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                have q94 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q93 q91)
                                                have q95 := @Cash.Proof.hpos ℝ q7 (⟨15082882636800000, 0, 0⟩) rfl
                                                have q96 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨15082882636800000, 0, 0⟩) (⟨0, 15082882636800000, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                have q97 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨15082882636800000, 0, 0⟩) (⟨21760000000000000, 0, 0⟩) q46 rfl
                                                have q98 := Cash.Proof.mulL _ _ _ _ _ _ q96 q97 (@Cash.Proof.aj ℝ _ _ _)
                                                have q99 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q81 (Cash.Proof.hmul _ _ _ _ _ q94 q95 q98) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _
                                                  (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _))
                                                have q100 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨100000, 0, 0⟩) (⟨3200000, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q56) rfl
                                                have q101 := Cash.Proof.mLeaf _ _ _ (⟨100000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100000, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q56) rfl
                                                have q102 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q7 100000) (@Cash.Proof.normAtom ℝ q7 r.p) q101
                                                have q103 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q7 32) q102 q100
                                                have q104 := Cash.Proof.normSub _ _ _ _ _ q103 (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) q34) (@Cash.Proof.aj ℝ _ _ _)
                                                have q105 := @And.right (0 < q5) (log q5 = q4) (Cash.L.Rules.exp q4)
                                                have q106 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q104 q105
                                                have q107 := Cash.Proof.mLeaf _ _ _ (⟨3200000, 0, 0⟩) (⟨1, 0, 3199999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q56) rfl
                                                have q108 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3199999⟩) (⟨0, 1, 3199999⟩) (@Cash.Proof.epsR ℝ q7 q8) rfl
                                                have q109 := Cash.Proof.mulL _ _ _ _ _ _ q107 q108 (@Cash.Proof.aj ℝ _ q61 _)
                                                have q110 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 3199999⟩) rfl) q109 (Cash.L.packD _ _ q106)
                                                have q111 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q61 (Cash.Proof.leaf ⟨0, 1, 3199999⟩ q8)) Cash.Proof.Kind.eq q110
                                                have q112 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3200000, 0, 0⟩) (⟨3200000, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q56) rfl
                                                have q113 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 3199999⟩) (⟨3200000, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q8) rfl
                                                have q114 := Cash.Proof.mulL _ _ _ _ _ _ q112 q113 (@Cash.Proof.aj ℝ _ _ _)
                                                have q115 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q7 10)
                                                have q116 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                have q117 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                have q118 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q115 q116) (@Cash.Proof.normNat ℝ q7 10) q117
                                                have q119 := Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                have q120 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                have q121 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q118 q119) (@Cash.Proof.normNat ℝ q7 10) q120
                                                have q122 := Cash.Proof.mLeaf _ _ _ (⟨10000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q56) rfl
                                                have q123 := Cash.Proof.normMul _ _ _ _ _ q121 (@Cash.Proof.normAtom ℝ q7 r.p) q122
                                                have q124 := @Cash.Proof.cLeaf ℝ q7 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q125 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ _ _) q124
                                                have q126 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨10000000, 0, 0⟩ q56) q12
                                                have q127 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q123 q125 q126) (And.right (Cash.L.Rules.exp (10 ^ 7 * r.p)))
                                                have q128 := Cash.Proof.mLeaf _ _ _ (⟨10000000, 0, 0⟩) (⟨1, 0, 9999999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q56) rfl
                                                have q129 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 9999999⟩) (⟨0, 1, 9999999⟩) (@Cash.Proof.epsR ℝ q7 q11) rfl
                                                have q130 := Cash.Proof.mulL _ _ _ _ _ _ q128 q129 (@Cash.Proof.aj ℝ _ q61 _)
                                                have q131 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 9999999⟩) rfl) q130 (Cash.L.packD _ _ q127)
                                                have q132 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q61 (Cash.Proof.leaf ⟨0, 1, 9999999⟩ q11)) Cash.Proof.Kind.eq q131
                                                have q133 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10000000, 0⟩) (⟨0, 10000000, 0⟩) (@Cash.Proof.epsR ℝ q7 q56) rfl
                                                have q134 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 9999999⟩) (⟨0, 10000000, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q11) rfl
                                                have q135 := Cash.Proof.mulL _ _ _ _ _ _ q133 q134 (@Cash.Proof.aj ℝ _ _ q32)
                                                have q136 := @Cash.Proof.aLeaf ℝ q7 q56 (⟨3200000, 0, 0⟩) (⟨0, 10000000, 0⟩) (⟨0, 6800000, 0⟩) rfl
                                                let q137 := Cash.Proof.leaf ⟨0, 1, 0⟩ q8
                                                have q138 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 6800000, 0⟩ q56) (Cash.Proof.node q137 q32)
                                                have q139 := Cash.Proof.both _ _ _ _ _ _ _ q136 (@Cash.Proof.aj ℝ q7 q137 q32) q138
                                                have q140 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q111 q114) (Cash.Proof.heqMul _ _ _ q132 q135) q139
                                                have q141 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q99 q140 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q56 _ _ (@Eq.refl Bool true))
                                                  (@Cash.Proof.azl ℝ _ _))
                                                have q143 := fun (q1 : ¬-radius r ≤ -q5) => have q25 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q24 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q38 := (fun (q6 : Cash.L.D q13 6) =>
                                                  Cash.L.OrderBox.conflict _ _ _ _ _ _ q28 q29 (Cash.Proof.left1 _ _ _ _ _ q21 q30) q33 1 _ 2 5 (Cash.L.packD _ _ q14) (@Cash.L.topD ℝ q7 q22) (Cash.L.negD _ _ 1 q27 (Cash.L.packD _ _ q25))
                                                  (Cash.L.negD _ _ _ q36 q6) (@Eq.refl Bool true) :); have q39 := (@Cash.L.unpackD ℝ q7 q13 Cash.Proof.Kind.gt (Cash.L.refute _ _ q38) :);
                                                  have q142 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q39 q141 q36 :); (Cash.Proof.hfalse q142 :)
                                                exact Classical.byContradiction q143))

set_option maxHeartbeats 4000000 in
private lemma sign (hx : Integer r.p x) (axis) (l : Line) :
    G.Get (3*r.p) (fun U => ∀ w ∈ U,
      After (w.R.high l 0) l (2*r.gap) (w.e x) ∧ r.Small axis (w.R.high l 0) (w.e x)) := by
  have hr := r.big
  refine (G.scatter (show 1 ≤ 4*r.p by (set_option backward.isDefEq.respectTransparency false in
                                        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                        let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                        let q4 := Cash.Proof.pre r.p 1 Cash.Proof.eps
                                        have q5 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q4) rfl
                                        have q6 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 4) (@Cash.Proof.normAtom ℝ q3 r.p) q5
                                        have q7 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                        have q8 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 4, 0⟩ q4)
                                        have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) (Cash.Proof.normNeg _ _ _ q6 q7) q8
                                        have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨127, 0, 0⟩) (⟨127, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                        have q12 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨127, 0, 0⟩) rfl) q11
                                        have q13 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                        have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 32) q13
                                        have q15 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q4) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                        have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 r.p) q14 q15
                                        have q17 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q16 hr
                                        have q18 := Cash.Proof.mLeaf _ _ _ (⟨0, 32, 0⟩) (⟨4, 0, 0⟩) (⟨0, 128, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                        have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q4) rfl
                                        have q20 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 128, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨4, 0, 0⟩ q4)
                                        have q21 := Cash.Proof.hmul _ _ _ _ _ q17 (@Cash.Proof.hpos ℝ q3 (⟨4, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q18 q19 q20)
                                        have q22 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨127, 0, 0⟩) (⟨0, 128, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q23 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨4, 0, 0⟩ q4)
                                        have q24 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q12 q21 (Cash.Proof.right0 _ _ _ _ _ q22 q23)
                                        have q25 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q26 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                        have q27 := Cash.Proof.both _ _ _ _ _ _ _ q25 q26 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                        have q29 := fun (q1 : ¬1 ≤ 4 * r.p) => have q10 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q9 (Cash.Proof.negLE _ _ _ q1) :);
                                          have q28 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q10 q24 q27 :); (Cash.Proof.hfalse q28 :)
                                        exact Classical.byContradiction q29)) (hx.mono (by (set_option backward.isDefEq.respectTransparency false in
                                                                                            have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                                                                            let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                                            have q4 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                                                                            have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 32) q4
                                                                                            let q6 := Cash.Proof.pre r.p 1 Cash.Proof.eps
                                                                                            have q7 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                                                                            have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 r.p) q5 q7
                                                                                            have q9 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ q8 hr
                                                                                            have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                                                            have q11 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨32, 0, 0⟩) rfl) q10
                                                                                            have q12 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q6) rfl
                                                                                            have q13 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 4) (@Cash.Proof.normAtom ℝ q3 r.p) q12
                                                                                            have q14 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                                                                            have q15 := @Cash.Proof.aLeaf ℝ q3 q6 (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 3, 0⟩) rfl
                                                                                            have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 r.p) (Cash.Proof.normNeg _ _ _ q13 q14) q15
                                                                                            have q18 := Cash.Proof.mLeaf _ _ _ (⟨0, 3, 0⟩) (⟨1, 0, 2⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q6) rfl
                                                                                            have q20 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨32, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
                                                                                            have q22 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                                                                            have q23 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                            have q24 := Cash.Proof.both _ _ _ _ _ _ _ q22 q23 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                                            have q26 := fun (q1 : ¬r.p ≤ 4 * r.p) => have q17 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q16 (Cash.Proof.negLE _ _ _ q1) :);
                                                                                              have q19 := (Cash.Proof.hmul _ _ _ _ _ q17 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 2⟩) rfl) q18 :);
                                                                                              have q21 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q11 q19 q20 :);
                                                                                              have q25 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q9 q21 q24 :); (Cash.Proof.hfalse q25 :)
                                                                                            exact Classical.byContradiction q26))) l).bind (by 
                                                                             (set_option backward.isDefEq.respectTransparency false in
                                                                              have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                                                                              have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                                                              let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                              let q5 := Cash.Proof.pre r.p 1 Cash.Proof.eps
                                                                              have q6 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q5) rfl
                                                                              have q7 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 3) (@Cash.Proof.normAtom ℝ q4 r.p) q6
                                                                              have q8 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨3, 0, 0⟩ q5) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                                              have q9 := Cash.Proof.normAdd _ _ _ _ _ q7 (@Cash.Proof.normOne ℝ q4) q8
                                                                              have q10 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q5) rfl
                                                                              have q11 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 4) (@Cash.Proof.normAtom ℝ q4 r.p) q10
                                                                              have q12 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                                                              have q13 := @Cash.Proof.aLeaf ℝ q4 q5 (⟨3, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                              have q14 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
                                                                              have q15 := Cash.Proof.normSub _ _ _ _ _ q9 (Cash.Proof.normNeg _ _ _ q11 q12) (Cash.Proof.left1 _ _ _ _ _ q13 q14)
                                                                              have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨31, 0, 0⟩) (⟨31, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                                              have q18 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨31, 0, 0⟩) rfl) q17
                                                                              have q19 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                                                              have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q4 32) q19
                                                                              have q21 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                                                              have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 r.p) q20 q21
                                                                              have q23 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q22 hr
                                                                              have q24 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨31, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                              have q25 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q5)
                                                                              have q26 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q18 q23 (Cash.Proof.right0 _ _ _ _ _ q24 q25)
                                                                              have q27 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                              have q28 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                              have q29 := Cash.Proof.both _ _ _ _ _ _ _ q27 q28 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                              have q31 := fun (q1 : ¬3 * r.p + 1 ≤ 4 * r.p) => have q16 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q15 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                                                                                have q30 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q16 q26 q29 :); (Cash.Proof.hfalse q30 :)
                                                                              exact Classical.byContradiction q31)) ?_
  rintro U ⟨y,_,hy,h⟩

  refine (G.bound (r := r) ((hy false).mono (by (set_option backward.isDefEq.respectTransparency false in
                                                 have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 30)
                                                 have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                                 have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 99998)
                                                 let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                 have q6 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                                 have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q5 32) q6
                                                 let q8 := Cash.Proof.pre r.p 1 Cash.Proof.eps
                                                 have q9 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                                 have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 r.p) q7 q9
                                                 have q11 := @Cash.Proof.certify _ q5 Cash.Proof.Kind.ge _ _ _ q10 hr
                                                 have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                 have q13 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨32, 0, 0⟩) rfl) q12
                                                 have q14 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q8) rfl
                                                 have q15 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 4) (@Cash.Proof.normAtom ℝ q5 r.p) q14
                                                 have q16 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨4, 0, 0⟩) (⟨128, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q8) rfl
                                                 have q17 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 32) q15 q16
                                                 have q18 := @Cash.Proof.aLeaf ℝ q5 q8 (⟨128, 0, 0⟩) (⟨0, 100000, 0⟩) (⟨0, 99872, 0⟩) rfl
                                                 have q19 := @Cash.Proof.cLeaf ℝ q5 q8 (⟨100000, 0, 0⟩) (⟨0, 100000, 0⟩) rfl
                                                 have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normNat ℝ _ 100000) (@Cash.Proof.normAtom ℝ q5 r.p) (@Cash.Proof.mLeaf ℝ _ _ q8 q8 _ _ _
                                                   (@Cash.Proof.epsL ℝ q5 q8) rfl)) q19
                                                 have q22 := Cash.Proof.mLeaf _ _ _ (⟨0, 99872, 0⟩) (⟨1, 0, 99871⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q8) rfl
                                                 have q24 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨32, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q8)
                                                 have q26 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                                 have q27 := @Cash.Proof.cLeaf ℝ q5 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q28 := Cash.Proof.both _ _ _ _ _ _ _ q26 q27 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                 have q30 := fun (q1 : ¬32 * (4 * r.p) ≤ 100000 * r.p) => have q21 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q17 q20 q18) (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                                                   have q23 := (Cash.Proof.hmul _ _ _ _ _ q21 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 99871⟩) rfl) q22 :); have q25 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q13 q23 q24 :);
                                                   have q29 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q11 q25 q28 :); (Cash.Proof.hfalse q29 :)
                                                 exact Classical.byContradiction q30)))).use (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                  have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                                                                                                  have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 49998)
                                                                                                  let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                                                  have q5 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre r.p 1 Cash.Proof.eps)
                                                                                                  have q6 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) q5 rfl
                                                                                                  have q7 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 3) (@Cash.Proof.normAtom ℝ q4 r.p) q6
                                                                                                  have q8 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨3, 0, 0⟩ (Cash.Proof.pre r.p 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                                                                  have q9 := Cash.Proof.normAdd _ _ _ _ _ q7 (@Cash.Proof.normOne ℝ q4) q8
                                                                                                  have q10 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre r.p 1 Cash.Proof.eps) (⟨50000, 0, 0⟩) (⟨0, 50000, 0⟩) rfl
                                                                                                  have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normNat ℝ _ 50000) (@Cash.Proof.normAtom ℝ q4 r.p)
                                                                                                    (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q5 rfl)) q10
                                                                                                  have q12 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre r.p 1 Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨0, 50000, 0⟩) (⟨0, 49997, 0⟩) rfl
                                                                                                  have q13 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 49997, 0⟩
                                                                                                    (Cash.Proof.pre r.p 1 Cash.Proof.eps))
                                                                                                  have q14 := Cash.Proof.normSub _ _ _ _ _ q9 q11 (Cash.Proof.left1 _ _ _ _ _ q12 q13)
                                                                                                  have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1599903, 0, 0⟩) (⟨1599903, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                                                                  have q17 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨1599903, 0, 0⟩) rfl) q16
                                                                                                  have q18 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                                                                                  have q19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q4 32) q18
                                                                                                  have q20 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre r.p 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                                                                                  have q21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 r.p) q19 q20
                                                                                                  have q22 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q21 hr
                                                                                                  have q23 := Cash.Proof.mLeaf _ _ _ (⟨0, 32, 0⟩) (⟨49997, 0, 0⟩) (⟨0, 1599904, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                                                                  have q24 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre r.p 1 Cash.Proof.eps)
                                                                                                  have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨49997, 0, 0⟩) (⟨49997, 0, 0⟩) q24 rfl
                                                                                                  have q26 := Cash.Proof.mulL _ _ _ _ _ _ q23 q25 (@Cash.Proof.aj ℝ _ _ _)
                                                                                                  have q27 := Cash.Proof.hmul _ _ _ _ _ q22 (@Cash.Proof.hpos ℝ q4 (⟨49997, 0, 0⟩) rfl) q26
                                                                                                  have q28 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨1599903, 0, 0⟩) (⟨0, 1599904, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                  have q29 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨49997, 0, 0⟩
                                                                                                    (Cash.Proof.pre r.p 1 Cash.Proof.eps))
                                                                                                  have q30 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q17 q27 (Cash.Proof.right0 _ _ _ _ _ q28 q29)
                                                                                                  have q32 := fun (q1 : ¬3 * r.p + 1 ≤ 50000 * r.p) => have q15 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q14
                                                                                                    (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q31 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q15 q30 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                                                                                    (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q31 :)
                                                                                                  exact Classical.byContradiction q32)) ?_
  intro V g sub w hw
  obtain ⟨e,s⟩ := h w (sub hw) false
  exact ⟨(after_iff e).mpr (s.lower (by (set_option backward.isDefEq.respectTransparency false in
                                         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                         have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 30)
                                         have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                         let q5 := -32 * (4 * r.p)
                                         let q6 := rexp q5
                                         let q8 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                         have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 254)
                                         let q10 := -256 * r.p
                                         let q11 := rexp q10
                                         let q12 := Cash.Proof.pre q11 1 Cash.Proof.eps
                                         let q13 := Cash.Proof.leaf ⟨2, 0, 0⟩ q12
                                         let q14 := Cash.Proof.pre (Cash.L.Lg q13) 1 Cash.Proof.eps
                                         let q15 := Cash.Proof.leaf ⟨1, 0, 0⟩ q14
                                         let q16 := log q6
                                         let q17 := Cash.Proof.pre q16 1 Cash.Proof.eps
                                         let q18 := Cash.Proof.leaf ⟨0, 1, 0⟩ q17
                                         let q19 := Cash.Proof.node q15 q18
                                         have q20 := @And.left (0 < q6) (q16 = q5) (Cash.L.Rules.exp q5)
                                         have q21 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q6 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q6) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                           (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q20
                                         have q22 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q12) (@Eq.refl Bool true)
                                         let q23 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
                                         have q24 := @Cash.Proof.normMul ℝ _ 2 q11 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q23 q13 (@Cash.Proof.normNat ℝ q8 2) (@Cash.Proof.normAtom ℝ q8 q11) q22
                                         let q25 := Cash.Proof.pre q6 1 Cash.Proof.eps
                                         have q26 := @Cash.Proof.cLeaf ℝ q8 q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q27 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q6) q26
                                         let q28 := Cash.Proof.leaf ⟨0, 1, 0⟩ q25
                                         have q29 := Cash.Proof.normSub _ _ _ _ _ q24 q27 (@Cash.Proof.aj ℝ q8 q13 q28)
                                         have q31 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q12) (@Eq.refl Bool true)
                                         have q32 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q8 q25) (@Eq.refl Bool true)
                                         let q33 := Cash.Proof.leaf ⟨0, 1, 1⟩ q25
                                         have q34 := Cash.Proof.mulL _ _ _ _ _ _ q31 q32 (@Cash.Proof.aj ℝ q8 q23 q33)
                                         have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q12) rfl
                                         have q37 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q25) rfl
                                         have q38 := @Cash.Proof.mulL ℝ _ q23 q33 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q13 q28 (Cash.Proof.node q13 q28) q36 q37 (@Cash.Proof.aj ℝ q8 q13 q28)
                                         have q40 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q8 q6) (@Cash.Proof.normAtom ℝ q8 q16)
                                         have q41 := @Cash.Proof.cLeaf ℝ q8 q25 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q42 := @Cash.Proof.left1 ℝ _ q13 q28 (Cash.Proof.leaf ⟨1, 0, 0⟩ q25) Cash.Proof.z q13 q41 (@Cash.Proof.azr ℝ q8 q13)
                                         have q43 := @Cash.Proof.cLeaf ℝ q8 q17 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         let q44 := Cash.Proof.leaf ⟨1, 0, 0⟩ q17
                                         have q45 := @Cash.Proof.left1 ℝ _ q15 q18 q44 Cash.Proof.z q15 q43 (@Cash.Proof.azr ℝ q8 q15)
                                         have q46 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 0⟩) rfl) q36 (@Cash.L.topD ℝ q8 q23)
                                         have q50 := @Cash.Proof.hpos ℝ q8 (⟨100000000, 0, 69314718⟩) rfl
                                         have q51 := @Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                         have q52 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q53 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                         have q54 := Cash.L.log2Upper _ _ q51 (Cash.Proof.left1 _ _ _ _ _ q52 q53)
                                         have q55 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                         have q56 := @Cash.Proof.epsR ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                         have q57 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q56 rfl
                                         have q58 := Cash.Proof.mulL _ _ _ _ _ _ q55 q57 (@Cash.Proof.aj ℝ _ _ _)
                                         have q59 := Cash.L.posScaleD _ _ _ 1 q50 q58 (Cash.L.packD _ _ q54)
                                         have q60 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q59
                                         have q61 := @Cash.Proof.hpos ℝ q8 (⟨14193252186099632879, 0, 49999999⟩) rfl
                                         have q62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨14193252186099632879, 0, 49999999⟩) (⟨14193252186099632879, 0, 49999999⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                         have q63 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨14193252186099632879, 0, 49999999⟩) (⟨0, 409530685282, 0⟩) q56 rfl
                                         have q64 := Cash.Proof.mulL _ _ _ _ _ _ q62 q63 (@Cash.Proof.aj ℝ _ _ _)
                                         have q65 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                         let q66 := Cash.Proof.pre r.p 1 Cash.Proof.eps
                                         have q67 := @Cash.Proof.cLeaf ℝ q8 q66 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q68 := Cash.Proof.both _ _ _ _ _ _ _ q65 q67 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                         have q69 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                         have q70 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q8 32) q69
                                         let q71 := Cash.Proof.leaf ⟨1, 0, 0⟩ q66
                                         have q72 := @Cash.Proof.ajs ℝ q8 q71 (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                         have q73 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 r.p) q70 q72
                                         have q74 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q73 hr
                                         have q75 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                         have q76 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 31⟩) (⟨0, 1, 31⟩) (@Cash.Proof.epsR ℝ q8 q66) rfl
                                         have q77 := Cash.Proof.mulL _ _ _ _ _ _ q75 q76 (@Cash.Proof.aj ℝ _ _ _)
                                         have q78 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 31⟩) rfl) q77 (Cash.L.negD _ _ 5 q68 (Cash.L.packD _ _ q74))
                                         have q79 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q80 := @Cash.Proof.cLeaf ℝ q8 q66 (⟨0, 1, 31⟩) (⟨1, 0, 31⟩) rfl
                                         have q81 := Cash.Proof.both _ _ _ _ _ _ _ q79 q80 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                         have q82 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 31⟩ q66)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q81 q78)
                                         have q83 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4096, 0, 0⟩) (⟨0, 4096, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                         have q84 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 31⟩) (⟨4096, 0, 0⟩) (⟨128, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q66) rfl
                                         have q85 := Cash.Proof.mulL _ _ _ _ _ _ q83 q84 (@Cash.Proof.aj ℝ _ _ _)
                                         have q86 := Cash.Proof.hmul _ _ _ _ _ q82 (@Cash.Proof.hpos ℝ q8 (⟨4096, 0, 0⟩) rfl) q85
                                         have q87 := @Cash.Proof.aLeaf ℝ q8 Cash.Proof.eps (⟨14193252186099632879, 0, 49999999⟩) (⟨0, 4096, 0⟩) (⟨14193251981299632879, 0, 49999999⟩) rfl
                                         let q88 := Cash.Proof.leaf ⟨128, 0, 0⟩ q66
                                         have q89 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨14193251981299632879, 0, 49999999⟩ Cash.Proof.eps) q88
                                         have q90 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨14193251981299632879, 0, 49999999⟩ Cash.Proof.eps) q88) (Cash.Proof.leaf ⟨0, 409530685282, 0⟩ (Cash.Proof.pre (Cash.L.Lg
                                           (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                         have q91 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q87 q89) q90
                                         have q92 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q60 q61 q64) q86 q91
                                         have q93 := @Cash.Proof.hpos ℝ q8 (⟨50000000, 0, 34657358⟩) rfl
                                         have q94 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                         have q95 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                         have q96 := Cash.L.log2Lower _ _ q51 (Cash.Proof.left0 _ _ _ _ _ q94 q95)
                                         have q97 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q98 := Cash.Proof.both _ _ _ _ _ _ _ q94 q97 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                         have q99 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                         have q100 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q56 rfl
                                         have q101 := Cash.Proof.mulL _ _ _ _ _ _ q99 q100 (@Cash.Proof.aj ℝ _ _ _)
                                         have q102 := Cash.L.posScaleD _ _ _ 2 q93 q101 (Cash.L.negD _ _ 1 q98 (Cash.L.packD _ _ q96))
                                         have q103 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                         have q104 := Cash.Proof.both _ _ _ _ _ _ _ q79 q103 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                         have q105 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q104 q102)
                                         have q106 := @Cash.Proof.hpos ℝ q8 (⟨14193251981299632879, 0, 49999999⟩) rfl
                                         have q107 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨14193251981299632879, 0, 49999999⟩) (⟨0, 14193251981299632879, 49999999⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                         have q108 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨14193251981299632879, 0, 49999999⟩) (⟨409530685281, 0, 0⟩) q56 rfl
                                         have q109 := Cash.Proof.mulL _ _ _ _ _ _ q107 q108 (@Cash.Proof.aj ℝ _ _ _)
                                         have q110 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨14193251981299632879, 0, 49999999⟩) (⟨0, 14193251981299632879, 49999999⟩) rfl
                                         have q111 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨14193251981299632879, 0, 49999999⟩ Cash.Proof.eps) q88 (Cash.Proof.leaf ⟨0, 14193251981299632879, 49999999⟩ Cash.Proof.eps) Cash.Proof.z q88 q110
                                           (@Cash.Proof.azl ℝ q8 q88)
                                         have q112 := @Cash.Proof.aLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 409530685282, 0⟩) (⟨409530685281, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q113 := @Cash.Proof.aj ℝ q8 q88 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                         have q114 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q92 (Cash.Proof.hmul _ _ _ _ _ q105 q106 q109) (Cash.Proof.both _ _ _ _ _ _ _ q111 q112 q113)
                                         let q116 := Cash.Proof.leaf ⟨0, 1, 0⟩ q14
                                         let q117 := Cash.Proof.pre (log q11) 1 Cash.Proof.eps
                                         let q118 := Cash.Proof.leaf ⟨1, 0, 0⟩ q117
                                         let q119 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node q116 q118)
                                         have q120 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q8 q11) (@Cash.Proof.normAtom ℝ _ _)
                                         have q121 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q118
                                         have q122 := @Cash.Proof.cLeaf ℝ q8 q117 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q123 := Cash.Proof.left1 _ _ _ _ _ q122 (@Cash.Proof.azr ℝ q8 q15)
                                         have q124 := Cash.Proof.both _ _ _ _ _ _ _ q52 q123 (@Cash.Proof.azl ℝ q8 q15)
                                         have q125 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q51 q120 (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q13) q22 q121 q124
                                         have q126 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q8) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                         have q127 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q11) q126 (@Cash.Proof.azr ℝ q8 q23)
                                         have q128 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q127 (And.left (Cash.L.Rules.exp q10))
                                         have q129 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 0⟩) rfl) q36 (Cash.L.weaken _ 1 3 rfl (Cash.L.packD _ _ q128))
                                         have q130 := @Cash.Proof.cLeaf ℝ q8 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q131 := @Cash.Proof.cLeaf ℝ q8 q117 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q132 := Cash.Proof.both _ _ _ _ _ _ _ q130 q131 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                         have q133 := Cash.Proof.both _ _ _ _ _ _ _ q97 q132 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                         have q135 := fun (q115 : Cash.L.D q119 3) => Cash.L.orClash _ _ _ _ q125 q129 (Cash.L.negD _ _ _ q133 q115)
                                         have q136 := @Cash.L.unpackD ℝ q8 q119 Cash.Proof.Kind.eq (Cash.L.refute _ _ q135)
                                         have q137 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q66) rfl
                                         have q138 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q8 4) (@Cash.Proof.normAtom ℝ q8 r.p) q137
                                         have q139 := Cash.Proof.mLeaf _ _ _ (⟨0, 32, 0⟩) (⟨4, 0, 0⟩) (⟨0, 128, 0⟩) (@Cash.Proof.epsL ℝ q8 q66) rfl
                                         have q140 := @Cash.Proof.cLeaf ℝ q8 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q141 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q16) q140
                                         let q142 := Cash.Proof.leaf ⟨0, 128, 0⟩ q66
                                         have q143 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q70 q138 q139) q141 (@Cash.Proof.aj ℝ q8 q142 q18)
                                         have q144 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q143 (And.right (Cash.L.Rules.exp q5))
                                         have q145 := @Cash.Proof.cLeaf ℝ q8 q66 (⟨0, 128, 0⟩) (⟨128, 0, 0⟩) rfl
                                         have q146 := Cash.Proof.both _ _ _ _ _ _ _ q145 q43 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                         have q147 := Cash.Proof.mLeaf _ _ _ (⟨128, 0, 0⟩) (⟨1, 0, 127⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q66) rfl
                                         have q148 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 127⟩) (⟨1, 0, 127⟩) (@Cash.Proof.epsR ℝ q8 q17) rfl
                                         have q149 := Cash.Proof.mulL _ _ _ _ _ _ q147 q148 (@Cash.Proof.aj ℝ _ q71 _)
                                         have q150 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 127⟩) rfl) q149 (Cash.L.negD _ _ 4 q146 (Cash.L.packD _ _ q144))
                                         have q151 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q71 (Cash.Proof.leaf ⟨1, 0, 127⟩ q17)) Cash.Proof.Kind.eq q150
                                         have q152 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨128, 0, 0⟩) (⟨128, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q66) rfl
                                         have q153 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 127⟩) (⟨128, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q17) rfl
                                         have q154 := Cash.Proof.mulL _ _ _ _ _ _ q152 q153 (@Cash.Proof.aj ℝ q8 q88 q44)
                                         have q155 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨256, 0, 0⟩) (⟨0, 256, 0⟩) rfl
                                         have q156 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q8 256) q155
                                         have q157 := Cash.Proof.mLeaf _ _ _ (⟨0, 256, 0⟩) (⟨1, 0, 0⟩) (⟨0, 256, 0⟩) (@Cash.Proof.epsL ℝ q8 q66) rfl
                                         have q158 := Cash.Proof.normMul _ _ _ _ _ q156 (@Cash.Proof.normAtom ℝ q8 r.p) q157
                                         have q159 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ _ _) q131
                                         let q160 := Cash.Proof.leaf ⟨0, 1, 0⟩ q117
                                         have q161 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 256, 0⟩ q66) q160
                                         have q162 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q158 q159 q161) (And.right (Cash.L.Rules.exp q10))
                                         have q163 := @Cash.Proof.cLeaf ℝ q8 q66 (⟨0, 256, 0⟩) (⟨256, 0, 0⟩) rfl
                                         have q164 := Cash.Proof.both _ _ _ _ _ _ _ q163 q122 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                         have q165 := Cash.Proof.mLeaf _ _ _ (⟨256, 0, 0⟩) (⟨1, 0, 255⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q66) rfl
                                         have q166 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 255⟩) (⟨1, 0, 255⟩) (@Cash.Proof.epsR ℝ q8 q117) rfl
                                         have q167 := Cash.Proof.mulL _ _ _ _ _ _ q165 q166 (@Cash.Proof.aj ℝ _ q71 _)
                                         have q168 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 255⟩) rfl) q167 (Cash.L.negD _ _ 4 q164 (Cash.L.packD _ _ q162))
                                         have q169 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q71 (Cash.Proof.leaf ⟨1, 0, 255⟩ q117)) Cash.Proof.Kind.eq q168
                                         have q170 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 256, 0⟩) (⟨0, 256, 0⟩) (@Cash.Proof.epsR ℝ q8 q66) rfl
                                         have q171 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 255⟩) (⟨0, 256, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q117) rfl
                                         have q172 := Cash.Proof.heqMul _ _ _ q169 (Cash.Proof.mulL _ _ _ _ _ _ q170 q171 q161)
                                         have q173 := @Cash.Proof.aLeaf ℝ q8 q66 (⟨128, 0, 0⟩) (⟨0, 256, 0⟩) (⟨0, 128, 0⟩) rfl
                                         let q174 := Cash.Proof.node q44 q160
                                         have q175 := Cash.Proof.both _ _ _ _ _ _ _ q173 (@Cash.Proof.aj ℝ q8 q44 q160) (@Cash.Proof.aj ℝ q8 q142 q174)
                                         have q176 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q151 q154) q172 q175
                                         have q177 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q142
                                         have q178 := @Cash.Proof.right1 ℝ _ q44 q160 q118 Cash.Proof.z q44 q131 (@Cash.Proof.azr ℝ q8 q44)
                                         let q179 := Cash.Proof.node q116 q44
                                         have q180 := @Cash.Proof.left1 ℝ _ q116 q118 q174 q44 q179 q178 (@Cash.Proof.aj ℝ q8 q116 q44)
                                         have q181 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q142 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q179
                                         have q182 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q136 q176 (Cash.Proof.both _ _ _ _ _ _ _ q177 q180 q181)
                                         have q183 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q114 q182 (@Cash.Proof.right0 ℝ _ _ q179 _ _ q179 (@Cash.Proof.both ℝ _ q88 _ q142 _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q66 _ _
                                           (@Eq.refl Bool true)) q52 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) (@Cash.Proof.azl ℝ _ q179))
                                         have q184 := @Cash.Proof.cLeaf ℝ q8 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q185 := Cash.Proof.both _ _ _ _ _ _ _ q184 q43 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                         have q187 := fun (q1 : ¬2 * gap r ≤ q6) => have q30 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q29 (Cash.Proof.negLE _ _ _ q1) :); have q35 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q8
                                           (⟨1, 0, 1⟩) rfl) q34 (Cash.L.packD _ _ q30) :); have q39 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 0⟩) rfl) q38 q35 :); have q48 := (fun (q7 : Cash.L.D q19 6) =>
                                           Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q13) q40 q42 q45 _ 1 _ _ q46 (Cash.L.packD _ _ q21) q39 q7 (@Eq.refl Bool true) :);
                                           have q49 := (@Cash.L.unpackD ℝ q8 q19 Cash.Proof.Kind.gt (Cash.L.refute _ _ q48) :); have q186 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q49 q183 q185 :); (Cash.Proof.hfalse q186 :)
                                         exact Classical.byContradiction q187))),
    fun m _ => (after_iff e).mpr (g w hw m)⟩

private lemma cell (hx : Integer r.p x) (axis) (k : r.coarse.I) :
    G.Get (900*r.p) (fun U => ∀ w ∈ U, r.Small axis
      (w.R.box (Line.base axis) (r.coarse.label k) (r.coarse.right k)) (w.e x)) := by
  have hr := r.big
  have h := G.take_int (show 1 ≤ 1000*r.p by (set_option backward.isDefEq.respectTransparency false in
                                              have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 998)
                                              let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                              have q4 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre r.p 1 Cash.Proof.eps) (⟨1000, 0, 0⟩) (⟨0, 1000, 0⟩) rfl
                                              have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normNat ℝ _ 1000) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                (@Cash.Proof.epsL ℝ _ _) rfl)) q4
                                              have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q5 (@Cash.Proof.aj ℝ _ _ _)
                                              have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨31999, 0, 0⟩) (⟨31999, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                              have q9 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨31999, 0, 0⟩) rfl) q8
                                              have q10 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                              have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 32) q10
                                              have q12 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre r.p 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                              have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 r.p) q11 q12
                                              have q14 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q13 hr
                                              have q15 := Cash.Proof.mLeaf _ _ _ (⟨0, 32, 0⟩) (⟨1000, 0, 0⟩) (⟨0, 32000, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                              have q16 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre r.p 1 Cash.Proof.eps)
                                              have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) q16 rfl
                                              have q18 := Cash.Proof.mulL _ _ _ _ _ _ q15 q17 (@Cash.Proof.aj ℝ _ _ _)
                                              have q19 := Cash.Proof.hmul _ _ _ _ _ q14 (@Cash.Proof.hpos ℝ q3 (⟨1000, 0, 0⟩) rfl) q18
                                              have q20 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨31999, 0, 0⟩) (⟨0, 32000, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q21 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1000, 0, 0⟩ (Cash.Proof.pre r.p 1 Cash.Proof.eps))
                                              have q22 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q9 q19 (Cash.Proof.right0 _ _ _ _ _ q20 q21)
                                              have q24 := fun (q1 : ¬1 ≤ 1000 * r.p) => have q7 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q6 (Cash.Proof.negLE _ _ _ q1) :);
                                                have q23 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q7 q22 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                                (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q23 :)
                                              exact Classical.byContradiction q24)) (hx.mono (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                  have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 998)
                                                                                                  let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                                                  have q4 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                                                                                  have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 32) q4
                                                                                                  let q6 := Cash.Proof.pre r.p 1 Cash.Proof.eps
                                                                                                  have q7 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                                                                                  have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 r.p) q5 q7
                                                                                                  have q9 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ q8 hr
                                                                                                  have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                                                                  have q11 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨32, 0, 0⟩) rfl) q10
                                                                                                  have q12 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨1000, 0, 0⟩) (⟨0, 1000, 0⟩) rfl
                                                                                                  have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normNat ℝ _ 1000) (@Cash.Proof.normAtom ℝ q3 r.p)
                                                                                                    (@Cash.Proof.mLeaf ℝ _ _ q6 q6 _ _ _ (@Cash.Proof.epsL ℝ _ q6) rfl)) q12
                                                                                                  have q14 := @Cash.Proof.aLeaf ℝ q3 q6 (⟨1, 0, 0⟩) (⟨0, 1000, 0⟩) (⟨0, 999, 0⟩) rfl
                                                                                                  have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 r.p) q13 q14
                                                                                                  have q17 := Cash.Proof.mLeaf _ _ _ (⟨0, 999, 0⟩) (⟨1, 0, 998⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q6) rfl
                                                                                                  have q19 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨32, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
                                                                                                  have q21 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                                                                                  have q22 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                  have q23 := Cash.Proof.both _ _ _ _ _ _ _ q21 q22 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                                                  have q25 := fun (q1 : ¬r.p ≤ 1000 * r.p) => have q16 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q15 (Cash.Proof.negLE _ _ _ q1) :);
                                                                                                    have q18 := (Cash.Proof.hmul _ _ _ _ _ q16 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 998⟩) rfl) q17 :);
                                                                                                    have q20 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q11 q18 q19 :);
                                                                                                    have q24 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q9 q20 q23 :); (Cash.Proof.hfalse q24 :)
                                                                                                  exact Classical.byContradiction q25))) (Line.base axis)
  refine (h (r.coarse.label k)).bind (by (set_option backward.isDefEq.respectTransparency false in
                                          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 898)
                                          have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 998)
                                          let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                          have q5 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre r.p 1 Cash.Proof.eps)
                                          have q6 := Cash.Proof.mLeaf _ _ _ (⟨900, 0, 0⟩) (⟨1, 0, 0⟩) (⟨900, 0, 0⟩) q5 rfl
                                          have q7 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 900) (@Cash.Proof.normAtom ℝ q4 r.p) q6
                                          have q8 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨900, 0, 0⟩ (Cash.Proof.pre r.p 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                          have q9 := Cash.Proof.normAdd _ _ _ _ _ q7 (@Cash.Proof.normOne ℝ q4) q8
                                          have q10 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre r.p 1 Cash.Proof.eps) (⟨1000, 0, 0⟩) (⟨0, 1000, 0⟩) rfl
                                          have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normNat ℝ _ 1000) (@Cash.Proof.normAtom ℝ q4 r.p) (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q5 rfl)) q10
                                          have q12 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre r.p 1 Cash.Proof.eps) (⟨900, 0, 0⟩) (⟨0, 1000, 0⟩) (⟨0, 100, 0⟩) rfl
                                          have q13 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100, 0⟩ (Cash.Proof.pre r.p 1 Cash.Proof.eps))
                                          have q14 := Cash.Proof.normSub _ _ _ _ _ q9 q11 (Cash.Proof.left1 _ _ _ _ _ q12 q13)
                                          have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3199, 0, 0⟩) (⟨3199, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                          have q17 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨3199, 0, 0⟩) rfl) q16
                                          have q18 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                          have q19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q4 32) q18
                                          have q20 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre r.p 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                          have q21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 r.p) q19 q20
                                          have q22 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q21 hr
                                          have q23 := Cash.Proof.mLeaf _ _ _ (⟨0, 32, 0⟩) (⟨100, 0, 0⟩) (⟨0, 3200, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                          have q24 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre r.p 1 Cash.Proof.eps)
                                          have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) q24 rfl
                                          have q26 := Cash.Proof.mulL _ _ _ _ _ _ q23 q25 (@Cash.Proof.aj ℝ _ _ _)
                                          have q27 := Cash.Proof.hmul _ _ _ _ _ q22 (@Cash.Proof.hpos ℝ q4 (⟨100, 0, 0⟩) rfl) q26
                                          have q28 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨3199, 0, 0⟩) (⟨0, 3200, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q29 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨100, 0, 0⟩ (Cash.Proof.pre r.p 1 Cash.Proof.eps))
                                          have q30 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q17 q27 (Cash.Proof.right0 _ _ _ _ _ q28 q29)
                                          have q32 := fun (q1 : ¬900 * r.p + 1 ≤ 1000 * r.p) => have q15 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q14 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                                            have q31 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q15 q30 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) :);
                                            (Cash.Proof.hfalse q31 :)
                                          exact Classical.byContradiction q32)) ?_
  rintro U ⟨y,hy,f⟩
  refine (h (r.coarse.right k)).bind (by (set_option backward.isDefEq.respectTransparency false in
                                          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 898)
                                          have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 998)
                                          let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                          have q5 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre r.p 1 Cash.Proof.eps)
                                          have q6 := Cash.Proof.mLeaf _ _ _ (⟨900, 0, 0⟩) (⟨1, 0, 0⟩) (⟨900, 0, 0⟩) q5 rfl
                                          have q7 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 900) (@Cash.Proof.normAtom ℝ q4 r.p) q6
                                          have q8 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨900, 0, 0⟩ (Cash.Proof.pre r.p 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                          have q9 := Cash.Proof.normAdd _ _ _ _ _ q7 (@Cash.Proof.normOne ℝ q4) q8
                                          have q10 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q11 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨900, 0, 0⟩ (Cash.Proof.pre r.p 1 Cash.Proof.eps))
                                          have q12 := Cash.Proof.normAdd _ _ _ _ _ q9 (@Cash.Proof.normOne ℝ q4) (Cash.Proof.left0 _ _ _ _ _ q10 q11)
                                          have q13 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre r.p 1 Cash.Proof.eps) (⟨1000, 0, 0⟩) (⟨0, 1000, 0⟩) rfl
                                          have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normNat ℝ _ 1000) (@Cash.Proof.normAtom ℝ q4 r.p) (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q5 rfl)) q13
                                          have q15 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre r.p 1 Cash.Proof.eps) (⟨900, 0, 0⟩) (⟨0, 1000, 0⟩) (⟨0, 100, 0⟩) rfl
                                          have q16 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100, 0⟩ (Cash.Proof.pre r.p 1 Cash.Proof.eps))
                                          have q17 := Cash.Proof.normSub _ _ _ _ _ q12 q14 (Cash.Proof.left1 _ _ _ _ _ q15 q16)
                                          have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3198, 0, 0⟩) (⟨3198, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                          have q20 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨3198, 0, 0⟩) rfl) q19
                                          have q21 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                          have q22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q4 32) q21
                                          have q23 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre r.p 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                          have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 r.p) q22 q23
                                          have q25 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q24 hr
                                          have q26 := Cash.Proof.mLeaf _ _ _ (⟨0, 32, 0⟩) (⟨100, 0, 0⟩) (⟨0, 3200, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                          have q27 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre r.p 1 Cash.Proof.eps)
                                          have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) q27 rfl
                                          have q29 := Cash.Proof.mulL _ _ _ _ _ _ q26 q28 (@Cash.Proof.aj ℝ _ _ _)
                                          have q30 := Cash.Proof.hmul _ _ _ _ _ q25 (@Cash.Proof.hpos ℝ q4 (⟨100, 0, 0⟩) rfl) q29
                                          have q31 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨3198, 0, 0⟩) (⟨0, 3200, 0⟩) (⟨0, 2, 0⟩) rfl
                                          have q32 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨100, 0, 0⟩ (Cash.Proof.pre r.p 1 Cash.Proof.eps))
                                          have q33 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q20 q30 (Cash.Proof.right0 _ _ _ _ _ q31 q32)
                                          have q35 := fun (q1 : ¬900 * r.p + 1 + 1 ≤ 1000 * r.p) => have q18 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q17 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                                            have q34 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q18 q33 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) :);
                                            (Cash.Proof.hfalse q34 :)
                                          exact Classical.byContradiction q35)) ?_
  rintro V ⟨z,hz,g⟩
  refine (G.bound (r := r) ((hy.sub hz).mono (by (set_option backward.isDefEq.respectTransparency false in
                                                  have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 30)
                                                  have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 998)
                                                  have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 99998)
                                                  let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                  have q6 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre r.p 1 Cash.Proof.eps)
                                                  have q7 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨32000, 0, 0⟩) q6 rfl
                                                  have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 32) (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normNat ℝ _ 1000) (@Cash.Proof.normAtom ℝ _ _)
                                                    (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.epsL ℝ _ _) rfl)) q7
                                                  have q9 := Cash.Proof.normAdd _ _ _ _ _ q8 (@Cash.Proof.normOne ℝ q5) (@Cash.Proof.ajs ℝ _ _ _)
                                                  have q10 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre r.p 1 Cash.Proof.eps) (⟨100000, 0, 0⟩) (⟨0, 100000, 0⟩) rfl
                                                  have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normNat ℝ _ 100000) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q6 rfl)) q10
                                                  have q12 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre r.p 1 Cash.Proof.eps) (⟨32000, 0, 0⟩) (⟨0, 100000, 0⟩) (⟨0, 68000, 0⟩) rfl
                                                  have q13 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 68000, 0⟩ (Cash.Proof.pre r.p 1 Cash.Proof.eps))
                                                  have q14 := Cash.Proof.normSub _ _ _ _ _ q9 q11 (Cash.Proof.left1 _ _ _ _ _ q12 q13)
                                                  have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2175999, 0, 0⟩) (⟨2175999, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                  have q17 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨2175999, 0, 0⟩) rfl) q16
                                                  have q18 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                                  have q19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q5 32) q18
                                                  have q20 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre r.p 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                                  have q21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 r.p) q19 q20
                                                  have q22 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q21 hr
                                                  have q23 := Cash.Proof.mLeaf _ _ _ (⟨0, 32, 0⟩) (⟨68000, 0, 0⟩) (⟨0, 2176000, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                  have q24 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre r.p 1 Cash.Proof.eps)
                                                  have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨68000, 0, 0⟩) (⟨68000, 0, 0⟩) q24 rfl
                                                  have q26 := Cash.Proof.mulL _ _ _ _ _ _ q23 q25 (@Cash.Proof.aj ℝ _ _ _)
                                                  have q27 := Cash.Proof.hmul _ _ _ _ _ q22 (@Cash.Proof.hpos ℝ q5 (⟨68000, 0, 0⟩) rfl) q26
                                                  have q28 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨2175999, 0, 0⟩) (⟨0, 2176000, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q29 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨68000, 0, 0⟩ (Cash.Proof.pre r.p 1 Cash.Proof.eps))
                                                  have q30 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q17 q27 (Cash.Proof.right0 _ _ _ _ _ q28 q29)
                                                  have q32 := fun (q1 : ¬32 * (1000 * r.p) + 1 ≤ 100000 * r.p) => have q15 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q14 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                                                    have q31 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q15 q30 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                                    (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q31 :)
                                                  exact Classical.byContradiction q32)))).use (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 898)
                                                                                                   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 49998)
                                                                                                   let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                                                   have q5 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre r.p 1 Cash.Proof.eps)
                                                                                                   have q6 := Cash.Proof.mLeaf _ _ _ (⟨900, 0, 0⟩) (⟨1, 0, 0⟩) (⟨900, 0, 0⟩) q5 rfl
                                                                                                   have q7 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 900) (@Cash.Proof.normAtom ℝ q4 r.p) q6
                                                                                                   have q8 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨900, 0, 0⟩ (Cash.Proof.pre r.p 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                                                                     ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                                                                   have q9 := Cash.Proof.normAdd _ _ _ _ _ q7 (@Cash.Proof.normOne ℝ q4) q8
                                                                                                   have q10 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                                   have q11 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨900, 0, 0⟩
                                                                                                     (Cash.Proof.pre r.p 1 Cash.Proof.eps))
                                                                                                   have q12 := Cash.Proof.normAdd _ _ _ _ _ q9 (@Cash.Proof.normOne ℝ q4) (Cash.Proof.left0 _ _ _ _ _ q10 q11)
                                                                                                   have q13 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre r.p 1 Cash.Proof.eps) (⟨50000, 0, 0⟩) (⟨0, 50000, 0⟩) rfl
                                                                                                   have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normNat ℝ _ 50000) (@Cash.Proof.normAtom ℝ q4 r.p)
                                                                                                     (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q5 rfl)) q13
                                                                                                   have q15 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre r.p 1 Cash.Proof.eps) (⟨900, 0, 0⟩) (⟨0, 50000, 0⟩) (⟨0, 49100, 0⟩) rfl
                                                                                                   have q16 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 49100, 0⟩
                                                                                                     (Cash.Proof.pre r.p 1 Cash.Proof.eps))
                                                                                                   have q17 := Cash.Proof.normSub _ _ _ _ _ q12 q14 (Cash.Proof.left1 _ _ _ _ _ q15 q16)
                                                                                                   have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1571198, 0, 0⟩) (⟨1571198, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                                                                   have q20 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨1571198, 0, 0⟩) rfl) q19
                                                                                                   have q21 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                                                                                   have q22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q4 32) q21
                                                                                                   have q23 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre r.p 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                                                                     ⟨0, 32, 0⟩ Cash.Proof.eps)
                                                                                                   have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 r.p) q22 q23
                                                                                                   have q25 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q24 hr
                                                                                                   have q26 := Cash.Proof.mLeaf _ _ _ (⟨0, 32, 0⟩) (⟨49100, 0, 0⟩) (⟨0, 1571200, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                                                                   have q27 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre r.p 1 Cash.Proof.eps)
                                                                                                   have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨49100, 0, 0⟩) (⟨49100, 0, 0⟩) q27 rfl
                                                                                                   have q29 := Cash.Proof.mulL _ _ _ _ _ _ q26 q28 (@Cash.Proof.aj ℝ _ _ _)
                                                                                                   have q30 := Cash.Proof.hmul _ _ _ _ _ q25 (@Cash.Proof.hpos ℝ q4 (⟨49100, 0, 0⟩) rfl) q29
                                                                                                   have q31 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨1571198, 0, 0⟩) (⟨0, 1571200, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                                   have q32 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨49100, 0, 0⟩
                                                                                                     (Cash.Proof.pre r.p 1 Cash.Proof.eps))
                                                                                                   have q33 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q20 q30 (Cash.Proof.right0 _ _ _ _ _ q31 q32)
                                                                                                   have q35 := fun (q1 : ¬900 * r.p + 1 + 1 ≤ 50000 * r.p) => have q18 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q17
                                                                                                     (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q34 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q18 q33 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                                                                                     (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q34 :)
                                                                                                   exact Classical.byContradiction q35)) ?_
  intro W t sv su w hw m _
  have b := t w hw m
  rw [Watch.Slope, map_sub] at b
  exact (after_iff ((f w (su hw)).diff (g w (sv hw)))).mpr b

set_option maxHeartbeats 4000000 in
/-- Dry preparation for separation that persists independently
of the later width and binning scale. -/
theorem prepare (hx : Integer r.p x) (axis) :
    G.Get (2*r.p) (fun U => ∀ w ∈ U, r.Prepared axis (w.e x)) := by
  have hr := r.big
  have f := lines (Live.compact (G := G) (show 1 ≤ 4*r.p by (set_option backward.isDefEq.respectTransparency false in
                                                             have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                                             let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                             let q4 := Cash.Proof.pre r.p 1 Cash.Proof.eps
                                                             have q5 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q4) rfl
                                                             have q6 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 4) (@Cash.Proof.normAtom ℝ q3 r.p) q5
                                                             have q7 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                                             have q8 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 4, 0⟩ q4)
                                                             have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) (Cash.Proof.normNeg _ _ _ q6 q7) q8
                                                             have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨127, 0, 0⟩) (⟨127, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                             have q12 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨127, 0, 0⟩) rfl) q11
                                                             have q13 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                                             have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 32) q13
                                                             have q15 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q4) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                                             have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 r.p) q14 q15
                                                             have q17 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q16 hr
                                                             have q18 := Cash.Proof.mLeaf _ _ _ (⟨0, 32, 0⟩) (⟨4, 0, 0⟩) (⟨0, 128, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                             have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q4) rfl
                                                             have q20 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 128, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨4, 0, 0⟩ q4)
                                                             have q21 := Cash.Proof.hmul _ _ _ _ _ q17 (@Cash.Proof.hpos ℝ q3 (⟨4, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q18 q19 q20)
                                                             have q22 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨127, 0, 0⟩) (⟨0, 128, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q23 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨4, 0, 0⟩ q4)
                                                             have q24 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q12 q21 (Cash.Proof.right0 _ _ _ _ _ q22 q23)
                                                             have q25 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q26 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                                             have q27 := Cash.Proof.both _ _ _ _ _ _ _ q25 q26 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                             have q29 := fun (q1 : ¬1 ≤ 4 * r.p) => have q10 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q9 (Cash.Proof.negLE _ _ _ q1) :);
                                                               have q28 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q10 q24 q27 :); (Cash.Proof.hfalse q28 :)
                                                             exact Classical.byContradiction q29)) (hx.mono (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                                 have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                                                                                                 let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                                                                 have q4 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                                                                                                 have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 32) q4
                                                                                                                 let q6 := Cash.Proof.pre r.p 1 Cash.Proof.eps
                                                                                                                 have q7 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                                                                                                 have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 r.p) q5 q7
                                                                                                                 have q9 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ q8 hr
                                                                                                                 have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                                                                                 have q11 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨32, 0, 0⟩) rfl) q10
                                                                                                                 have q12 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q6) rfl
                                                                                                                 have q13 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 4) (@Cash.Proof.normAtom ℝ q3 r.p) q12
                                                                                                                 have q14 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                                                                                                 have q15 := @Cash.Proof.aLeaf ℝ q3 q6 (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 3, 0⟩) rfl
                                                                                                                 have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 r.p) (Cash.Proof.normNeg _ _ _ q13 q14) q15
                                                                                                                 have q18 := Cash.Proof.mLeaf _ _ _ (⟨0, 3, 0⟩) (⟨1, 0, 2⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q6) rfl
                                                                                                                 have q20 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨32, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
                                                                                                                 have q22 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                                                                                                 have q23 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                                 have q24 := Cash.Proof.both _ _ _ _ _ _ _ q22 q23 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                                                                 have q26 := fun (q1 : ¬r.p ≤ 4 * r.p) => have q17 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q16
                                                                                                                   (Cash.Proof.negLE _ _ _ q1) :); have q19 := (Cash.Proof.hmul _ _ _ _ _ q17 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 2⟩) rfl) q18 :);
                                                                                                                   have q21 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q11 q19 q20 :);
                                                                                                                   have q25 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q9 q21 q24 :); (Cash.Proof.hfalse q25 :)
                                                                                                                 exact Classical.byContradiction q26))))
  have s := lines (G.sign hx axis)
  have c := Get.batch (G.cell hx axis) (10*r.p) (by (set_option backward.isDefEq.respectTransparency false in
                                                     let q2 : ℝ := Nat.cast (Fintype.card (Mesh.I (coarse r)))
                                                     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 898)
                                                     have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                     let q5 := 900 * r.p - 10 * r.p
                                                     let q6 := rexp q5
                                                     let q8 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                     let q9 := Cash.Proof.pre q2 1 Cash.Proof.eps
                                                     let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                                                     let q11 := Cash.Proof.pre (Cash.L.Lg q10) 1 Cash.Proof.eps
                                                     let q12 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
                                                     have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 598)
                                                     let q14 := rexp (600 * r.p)
                                                     let q15 := Cash.Proof.pre (log q14) 1 Cash.Proof.eps
                                                     let q16 := Cash.Proof.leaf ⟨0, 1, 0⟩ q15
                                                     let q18 := log q6
                                                     have q19 := @And.left (0 < q6) (q18 = q5) (Cash.L.Rules.exp q5)
                                                     have q20 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q6 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q6) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                       (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q19
                                                     let q21 := Cash.Proof.pre q6 1 Cash.Proof.eps
                                                     have q22 := @Cash.Proof.cLeaf ℝ q8 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q6) q22
                                                     let q24 := Cash.Proof.leaf ⟨0, 1, 0⟩ q21
                                                     have q25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q2) q23 (@Cash.Proof.aj ℝ q8 q10 q24)
                                                     have q27 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q8 q6) (@Cash.Proof.normAtom ℝ q8 q18)
                                                     have q28 := @Cash.Proof.cLeaf ℝ q8 q21 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                     have q29 := @Cash.Proof.left1 ℝ _ q10 q24 (Cash.Proof.leaf ⟨1, 0, 0⟩ q21) Cash.Proof.z q10 q28 (@Cash.Proof.azr ℝ q8 q10)
                                                     let q30 := Cash.Proof.pre q18 1 Cash.Proof.eps
                                                     have q31 := @Cash.Proof.cLeaf ℝ q8 q30 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                     have q32 := Cash.Proof.left1 _ _ _ _ _ q31 (@Cash.Proof.azr ℝ q8 q12)
                                                     let q33 := Cash.Proof.leaf ⟨0, 1, 0⟩ q30
                                                     let q34 := Cash.Proof.node q12 q33
                                                     have q37 := @Cash.Proof.cLeaf ℝ q8 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     let q38 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
                                                     have q39 := @Cash.Proof.normNeg ℝ _ q2 q10 q38 (@Cash.Proof.normAtom ℝ q8 q2) q37
                                                     let q40 := Cash.Proof.pre q14 1 Cash.Proof.eps
                                                     let q41 := Cash.Proof.leaf ⟨1, 0, 0⟩ q40
                                                     have q42 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q14) q39 (@Cash.Proof.aj ℝ q8 q41 q38)
                                                     have q43 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q42 (coarse_size r)
                                                     have q44 := @Cash.Proof.cLeaf ℝ q8 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q45 := @Cash.Proof.cLeaf ℝ q8 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                     have q46 := @Cash.Proof.both ℝ _ q41 q38 (Cash.Proof.leaf ⟨0, 1, 0⟩ q40) q10 Cash.Proof.z Cash.Proof.z Cash.Proof.z q44 q45 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                     have q49 := @Cash.Proof.cLeaf ℝ q8 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q50 := @Cash.Proof.cLeaf ℝ q8 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                     have q51 := Cash.Proof.both _ _ _ _ _ _ _ q49 q50 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                     let q52 := Cash.Proof.leaf ⟨1, 0, 0⟩ q15
                                                     have q54 := @Cash.Proof.hpos ℝ q8 (⟨100000000, 0, 69314718⟩) rfl
                                                     have q55 := @Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                     have q56 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                     have q57 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                                     have q58 := Cash.L.log2Upper _ _ q55 (Cash.Proof.left1 _ _ _ _ _ q56 q57)
                                                     have q59 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                                     have q60 := @Cash.Proof.epsR ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                     have q61 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q60 rfl
                                                     have q62 := Cash.Proof.mulL _ _ _ _ _ _ q59 q61 (@Cash.Proof.aj ℝ _ _ _)
                                                     have q63 := Cash.L.posScaleD _ _ _ 1 q54 q62 (Cash.L.packD _ _ q58)
                                                     have q64 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                       ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q63
                                                     have q65 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨643240592320, 0, 0⟩) (⟨643240592320, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                                     have q66 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨643240592320, 0, 0⟩) (⟨0, 928000000000, 0⟩) q60 rfl
                                                     have q67 := Cash.Proof.mulL _ _ _ _ _ _ q65 q66 (@Cash.Proof.aj ℝ _ _ _)
                                                     have q68 := Cash.Proof.hmul _ _ _ _ _ q64 (@Cash.Proof.hpos ℝ q8 (⟨643240592320, 0, 0⟩) rfl) q67
                                                     have q73 := @Cash.Proof.cLeaf ℝ q8 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q74 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 (log q14)) q73
                                                     let q75 := Cash.Proof.pre r.p 1 Cash.Proof.eps
                                                     have q76 := Cash.Proof.mLeaf _ _ _ (⟨600, 0, 0⟩) (⟨1, 0, 0⟩) (⟨600, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q75) rfl
                                                     have q77 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q8 600) (@Cash.Proof.normAtom ℝ q8 r.p) q76
                                                     have q78 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.leaf ⟨600, 0, 0⟩ q75) q16
                                                     have q79 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q77 q74 q78) (And.right (Cash.L.Rules.exp (600 * r.p)))
                                                     have q80 := @Cash.Proof.cLeaf ℝ q8 q75 (⟨600, 0, 0⟩) (⟨0, 600, 0⟩) rfl
                                                     have q81 := Cash.Proof.both _ _ _ _ _ _ _ q50 q80 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                     let q82 := Cash.Proof.leaf ⟨0, 600, 0⟩ q75
                                                     have q83 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q52 q82) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q81 (Cash.L.packD _ _ q79))
                                                     have q84 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q15) rfl
                                                     have q85 := Cash.Proof.mLeaf _ _ _ (⟨0, 600, 0⟩) (⟨0, 1, 0⟩) (⟨600, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q75) rfl
                                                     have q86 := Cash.Proof.mulL _ _ _ _ _ _ q84 q85 (@Cash.Proof.aj ℝ _ q16 _)
                                                     have q89 := @Cash.Proof.hpos ℝ q8 (⟨50000000, 0, 34657358⟩) rfl
                                                     have q90 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                                     have q91 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                     have q92 := Cash.L.log2Lower _ _ q55 (Cash.Proof.left0 _ _ _ _ _ q90 q91)
                                                     have q93 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q94 := Cash.Proof.both _ _ _ _ _ _ _ q90 q93 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                     have q95 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                                     have q96 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q60 rfl
                                                     have q97 := Cash.Proof.mulL _ _ _ _ _ _ q95 q96 (@Cash.Proof.aj ℝ _ _ _)
                                                     have q98 := Cash.L.posScaleD _ _ _ 2 q89 q97 (Cash.L.negD _ _ 1 q94 (Cash.L.packD _ _ q92))
                                                     have q99 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q100 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                                     have q101 := Cash.Proof.both _ _ _ _ _ _ _ q99 q100 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                     have q102 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                       ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q101 q98)
                                                     have q103 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨643240583040, 0, 0⟩) (⟨0, 643240583040, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                                     have q104 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨643240583040, 0, 0⟩) (⟨928000000000, 0, 0⟩) q60 rfl
                                                     have q105 := Cash.Proof.mulL _ _ _ _ _ _ q103 q104 (@Cash.Proof.aj ℝ _ _ _)
                                                     have q106 := Cash.Proof.hmul _ _ _ _ _ q102 (@Cash.Proof.hpos ℝ q8 (⟨643240583040, 0, 0⟩) rfl) q105
                                                     have q107 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                                     have q108 := @Cash.Proof.cLeaf ℝ q8 q75 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q109 := Cash.Proof.both _ _ _ _ _ _ _ q107 q108 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                     have q110 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                                     have q111 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q8 32) q110
                                                     have q112 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q75) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                                     have q113 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 r.p) q111 q112
                                                     have q114 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q113 hr
                                                     have q115 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                                     have q116 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 31⟩) (⟨0, 1, 31⟩) (@Cash.Proof.epsR ℝ q8 q75) rfl
                                                     have q117 := Cash.Proof.mulL _ _ _ _ _ _ q115 q116 (@Cash.Proof.aj ℝ _ _ _)
                                                     have q118 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 31⟩) rfl) q117 (Cash.L.negD _ _ 5 q109 (Cash.L.packD _ _ q114))
                                                     have q119 := @Cash.Proof.cLeaf ℝ q8 q75 (⟨0, 1, 31⟩) (⟨1, 0, 31⟩) rfl
                                                     have q120 := Cash.Proof.both _ _ _ _ _ _ _ q99 q119 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                     have q121 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 31⟩ q75)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q120 q118)
                                                     have q122 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨9280, 0, 0⟩) (⟨0, 9280, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                                     have q123 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 31⟩) (⟨9280, 0, 0⟩) (⟨290, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q75) rfl
                                                     have q124 := Cash.Proof.mulL _ _ _ _ _ _ q122 q123 (@Cash.Proof.aj ℝ _ _ _)
                                                     have q125 := Cash.Proof.hmul _ _ _ _ _ q121 (@Cash.Proof.hpos ℝ q8 (⟨9280, 0, 0⟩) rfl) q124
                                                     have q126 := @Cash.Proof.aLeaf ℝ q8 q75 (⟨900, 0, 0⟩) (⟨0, 10, 0⟩) (⟨890, 0, 0⟩) rfl
                                                     have q127 := Cash.Proof.mLeaf _ _ _ (⟨900, 0, 0⟩) (⟨1, 0, 0⟩) (⟨900, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q75) rfl
                                                     have q128 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q8 900) (@Cash.Proof.normAtom ℝ q8 r.p) q127
                                                     have q129 := @Cash.Proof.cLeaf ℝ q8 q75 (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                                                     have q130 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q75) rfl
                                                     have q131 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q8 10) (@Cash.Proof.normAtom ℝ q8 r.p) q130
                                                     have q132 := Cash.Proof.normSub _ _ _ _ _ q128 (Cash.Proof.normNeg _ _ _ q131 q129) q126
                                                     have q133 := @Cash.Proof.cLeaf ℝ q8 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q134 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q18) q133
                                                     have q135 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨890, 0, 0⟩ q75) q33
                                                     have q136 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q132 q134 q135) (And.right (Cash.L.Rules.exp q5))
                                                     have q137 := Cash.Proof.mLeaf _ _ _ (⟨890, 0, 0⟩) (⟨1, 0, 889⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q75) rfl
                                                     have q138 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 889⟩) (⟨0, 1, 889⟩) (@Cash.Proof.epsR ℝ q8 q30) rfl
                                                     have q139 := Cash.Proof.mulL _ _ _ _ _ _ q137 q138 (@Cash.Proof.aj ℝ _ _ _)
                                                     have q140 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 889⟩) rfl) q139 (Cash.L.packD _ _ q136)
                                                     have q141 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q75) (Cash.Proof.leaf ⟨0, 1, 889⟩ q30)) Cash.Proof.Kind.eq q140
                                                     have q142 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 890, 0⟩) (⟨0, 890, 0⟩) (@Cash.Proof.epsR ℝ q8 q75) rfl
                                                     have q143 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 889⟩) (⟨0, 890, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q30) rfl
                                                     have q144 := Cash.Proof.mulL _ _ _ _ _ _ q142 q143 (@Cash.Proof.aj ℝ _ _ _)
                                                     have q145 := @Cash.Proof.aLeaf ℝ q8 q75 (⟨290, 0, 0⟩) (⟨0, 890, 0⟩) (⟨0, 600, 0⟩) rfl
                                                     let q146 := Cash.Proof.leaf ⟨1, 0, 0⟩ q30
                                                     have q147 := Cash.Proof.right0 _ _ _ _ _ q145 (@Cash.Proof.aj ℝ q8 q82 q146)
                                                     let q148 := Cash.Proof.node q82 q146
                                                     have q149 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 9280, 0⟩ Cash.Proof.eps) q148
                                                     have q150 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q125 (Cash.Proof.heqMul _ _ _ q141 q144) (Cash.Proof.left1 _ _ _ _ _ q147 q149)
                                                     have q151 := @Cash.Proof.aLeaf ℝ q8 Cash.Proof.eps (⟨0, 643240583040, 0⟩) (⟨0, 9280, 0⟩) (⟨0, 643240592320, 0⟩) rfl
                                                     have q152 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨928000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q148
                                                     have q153 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 643240592320, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨928000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                       ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q148)
                                                     have q154 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q106 q150 (Cash.Proof.both _ _ _ _ _ _ _ q151 q152 q153)
                                                     have q157 := fun (q1 : ¬q2 ≤ q6) => have q26 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q25 (Cash.Proof.negLE _ _ _ q1) :); have q36 := (fun (q17 : Cash.L.D q10 6) =>
                                                       Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q10) q27 q29 q32 _ 1 1 _ q17 (Cash.L.packD _ _ q20) (Cash.L.packD _ _ q26) (@Cash.L.topD ℝ q8 q34)
                                                       (@Eq.refl Bool true) :); have q48 := (fun (q7 : Cash.L.D (Cash.Proof.node q12 q16) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q10)
                                                       (@Cash.L.linkGiven ℝ _ _ q14 _ _ (@Cash.Proof.normAtom ℝ _ q14) (@Cash.Proof.normAtom ℝ _ _)) (@Cash.Proof.left0 ℝ _ _ q10 _ _ q10 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                                       (@Cash.Proof.azl ℝ _ q10)) (@Cash.Proof.left1 ℝ _ q12 q16 _ _ q12 (@Cash.Proof.cLeaf ℝ _ q15 _ _ rfl) (@Cash.Proof.azr ℝ _ q12)) _ _ 6 _ (Cash.L.refute _ _ q36) (@Cash.L.topD ℝ _ _)
                                                       (Cash.L.negD _ _ 5 q46 (Cash.L.packD _ _ q43)) q7 rfl :); have q53 := (@Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q11) q52) Cash.Proof.Kind.ge
                                                       (Cash.L.negD _ _ _ q51 (Cash.L.refute _ _ q48)) :); have q71 := (fun (q69 : Cash.L.D q34 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                                                       (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q10) q27 q29 q32 _ 1 1 _ (@Cash.L.topD ℝ q8 q10) (Cash.L.packD _ _ q20) (Cash.L.packD _ _ q26) q69 rfl :);
                                                       have q72 := (@Cash.L.unpackD ℝ q8 q34 Cash.Proof.Kind.gt (Cash.L.refute _ _ q71) :); have q87 := (Cash.Proof.hadd _ _ _ _ _ q72 (Cash.Proof.heqMul _ _ _ q83 q86)
                                                       (@Cash.Proof.both ℝ _ q12 q33 q16 _ _ _ _ (@Cash.Proof.aj ℝ _ q12 q16) (@Cash.Proof.ajs ℝ _ q33 _) (@Cash.Proof.aj ℝ _ _ _)) :);
                                                       have q88 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q68 q87 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)
                                                       (@Cash.Proof.aj ℝ _ _ _)) :); have q155 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q88 q154 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _
                                                       (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.both ℝ _ _ _ _ q148 _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
                                                       (@Cash.Proof.both ℝ _ _ q33 q82 q146 _ _ _ q80 q31 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) :);
                                                       have q156 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q53 q155 (@Cash.Proof.both ℝ _ _ q52 q12 q16 _ _ _ (@Cash.Proof.cLeaf ℝ _ q11 _ _ (@Eq.refl Bool true)) q73
                                                       (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) :); (Cash.Proof.hfalse q156 :)
                                                     exact Classical.byContradiction q157))
  refine (((f.both s (c := 2*r.p+1) (by (set_option backward.isDefEq.respectTransparency false in
                                         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                         have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                         have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
                                         let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                         let q6 := Cash.Proof.pre r.p 1 Cash.Proof.eps
                                         have q7 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q6) rfl
                                         have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 2) (@Cash.Proof.normAtom ℝ q5 r.p) q7
                                         let q9 := Cash.Proof.leaf ⟨2, 0, 0⟩ q6
                                         have q10 := @Cash.Proof.ajs ℝ q5 q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                         have q11 := Cash.Proof.normAdd _ _ _ _ _ q8 (@Cash.Proof.normOne ℝ q5) q10
                                         have q12 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q13 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q9
                                         have q14 := Cash.Proof.normAdd _ _ _ _ _ q11 (@Cash.Proof.normOne ℝ q5) (Cash.Proof.left0 _ _ _ _ _ q12 q13)
                                         have q15 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                                         have q16 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                         have q17 := Cash.Proof.both _ _ _ _ _ _ _ q15 q16 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                         have q18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normNat ℝ _ 4) (@Cash.Proof.normAtom ℝ q5 r.p)
                                           (@Cash.Proof.mLeaf ℝ _ _ q6 q6 _ _ _ (@Cash.Proof.epsL ℝ q5 q6) rfl)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normNat ℝ _ 8) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.ajs ℝ _ _ _)) q17
                                         have q19 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (⟨10, 0, 0⟩) rfl
                                         have q20 := @Cash.Proof.aLeaf ℝ q5 q6 (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 2, 0⟩) rfl
                                         have q21 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨10, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 2, 0⟩ q6)
                                         have q22 := Cash.Proof.normSub _ _ _ _ _ q14 q18 (Cash.Proof.both _ _ _ _ _ _ _ q19 q20 q21)
                                         have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨54, 0, 0⟩) (⟨54, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                         have q25 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨54, 0, 0⟩) rfl) q24
                                         have q26 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                         have q27 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q5 32) q26
                                         have q28 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                         have q29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 r.p) q27 q28
                                         have q30 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q29 hr
                                         have q31 := Cash.Proof.mLeaf _ _ _ (⟨0, 32, 0⟩) (⟨2, 0, 0⟩) (⟨0, 64, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                         have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q6) rfl
                                         have q33 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 64, 0⟩ Cash.Proof.eps) q9
                                         have q34 := Cash.Proof.hmul _ _ _ _ _ q30 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q31 q32 q33)
                                         have q35 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨54, 0, 0⟩) (⟨0, 64, 0⟩) (⟨0, 10, 0⟩) rfl
                                         have q36 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps) q9
                                         have q37 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q25 q34 (Cash.Proof.right0 _ _ _ _ _ q35 q36)
                                         have q38 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                                         have q39 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q40 := Cash.Proof.both _ _ _ _ _ _ _ q38 q39 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                         have q42 := fun (q1 : ¬2 * r.p + 1 + 1 ≤ 4 * r.p - 8) => have q23 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q22 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                                           have q41 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q23 q37 q40 :); (Cash.Proof.hfalse q41 :)
                                         exact Classical.byContradiction q42)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                    have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                                                                                    have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
                                                                                    let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                                    let q6 := Cash.Proof.pre r.p 1 Cash.Proof.eps
                                                                                    have q7 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q6) rfl
                                                                                    have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 2) (@Cash.Proof.normAtom ℝ q5 r.p) q7
                                                                                    have q9 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨2, 0, 0⟩ q6) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                                                    have q10 := Cash.Proof.normAdd _ _ _ _ _ q8 (@Cash.Proof.normOne ℝ q5) q9
                                                                                    have q11 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                    have q12 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨2, 0, 0⟩ q6)
                                                                                    have q13 := Cash.Proof.normAdd _ _ _ _ _ q10 (@Cash.Proof.normOne ℝ q5) (Cash.Proof.left0 _ _ _ _ _ q11 q12)
                                                                                    have q14 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                                                                                    have q15 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
                                                                                    have q16 := Cash.Proof.both _ _ _ _ _ _ _ q14 q15 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                                    have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normNat ℝ _ 3)
                                                                                      (@Cash.Proof.normAtom ℝ q5 r.p) (@Cash.Proof.mLeaf ℝ _ _ q6 q6 _ _ _ (@Cash.Proof.epsL ℝ q5 q6) rfl)) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                                                      (@Cash.Proof.normNat ℝ _ 8) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.ajs ℝ _ _ _)) q16
                                                                                    have q18 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (⟨10, 0, 0⟩) rfl
                                                                                    have q19 := @Cash.Proof.aLeaf ℝ q5 q6 (⟨2, 0, 0⟩) (⟨0, 3, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                    have q20 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨10, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
                                                                                    have q21 := Cash.Proof.normSub _ _ _ _ _ q13 q17 (Cash.Proof.both _ _ _ _ _ _ _ q18 q19 q20)
                                                                                    have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨22, 0, 0⟩) (⟨22, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                                                    have q24 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨22, 0, 0⟩) rfl) q23
                                                                                    have q25 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                                                                    have q26 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q5 32) q25
                                                                                    have q27 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                                                                    have q28 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 r.p) q26 q27
                                                                                    have q29 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q28 hr
                                                                                    have q30 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨22, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 10, 0⟩) rfl
                                                                                    have q31 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q6)
                                                                                    have q32 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q24 q29 (Cash.Proof.right0 _ _ _ _ _ q30 q31)
                                                                                    have q33 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                                                                                    have q34 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                    have q35 := Cash.Proof.both _ _ _ _ _ _ _ q33 q34 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                                    have q37 := fun (q1 : ¬2 * r.p + 1 + 1 ≤ 3 * r.p - 8) => have q22 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q21 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                                                                                      have q36 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q22 q32 q35 :); (Cash.Proof.hfalse q36 :)
                                                                                    exact Classical.byContradiction q37)))).both c le_rfl (by 
                                                                            (set_option backward.isDefEq.respectTransparency false in
                                                                             have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                             have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                                             let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                             let q5 := Cash.Proof.pre r.p 1 Cash.Proof.eps
                                                                             have q6 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q5) rfl
                                                                             have q7 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 2) (@Cash.Proof.normAtom ℝ q4 r.p) q6
                                                                             have q8 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨2, 0, 0⟩ q5) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                                             have q9 := Cash.Proof.normAdd _ _ _ _ _ q7 (@Cash.Proof.normOne ℝ q4) q8
                                                                             have q10 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                                                                             have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normNat ℝ _ 10) (@Cash.Proof.normAtom ℝ q4 r.p)
                                                                               (@Cash.Proof.mLeaf ℝ _ _ q5 q5 _ _ _ (@Cash.Proof.epsL ℝ q4 q5) rfl)) q10
                                                                             have q12 := @Cash.Proof.aLeaf ℝ q4 q5 (⟨2, 0, 0⟩) (⟨0, 10, 0⟩) (⟨0, 8, 0⟩) rfl
                                                                             have q13 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 8, 0⟩ q5)
                                                                             have q14 := Cash.Proof.normSub _ _ _ _ _ q9 q11 (Cash.Proof.left1 _ _ _ _ _ q12 q13)
                                                                             have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨255, 0, 0⟩) (⟨255, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                                             have q17 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨255, 0, 0⟩) rfl) q16
                                                                             have q18 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                                                             have q19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q4 32) q18
                                                                             have q20 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                                                             have q21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 r.p) q19 q20
                                                                             have q22 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q21 hr
                                                                             have q23 := Cash.Proof.mLeaf _ _ _ (⟨0, 32, 0⟩) (⟨8, 0, 0⟩) (⟨0, 256, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                                             have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
                                                                             have q25 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 256, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨8, 0, 0⟩ q5)
                                                                             have q26 := Cash.Proof.hmul _ _ _ _ _ q22 (@Cash.Proof.hpos ℝ q4 (⟨8, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q23 q24 q25)
                                                                             have q27 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨255, 0, 0⟩) (⟨0, 256, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                             have q28 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨8, 0, 0⟩ q5)
                                                                             have q29 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q17 q26 (Cash.Proof.right0 _ _ _ _ _ q27 q28)
                                                                             have q30 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                             have q31 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                                                                             have q32 := Cash.Proof.both _ _ _ _ _ _ _ q30 q31 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                             have q34 := fun (q1 : ¬2 * r.p + 1 ≤ 10 * r.p) => have q15 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q14 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                                                                               have q33 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q15 q29 q32 :); (Cash.Proof.hfalse q33 :)
                                                                             exact Classical.byContradiction q34))).map ?_
  rintro U ⟨⟨first,sg⟩,bin⟩ w hw
  have e' : -r.coarse.rad ≤ -exp (32*(4*r.p)) := by dsimp [coarse]; (set_option backward.isDefEq.respectTransparency false in
                                                                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 254)
                                                                     let q3 := 256 * r.p
                                                                     let q4 := rexp q3
                                                                     have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 30)
                                                                     have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                                                     let q7 := rexp (32 * (4 * r.p))
                                                                     let q9 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                     let q10 := Cash.Proof.pre (log q7) 1 Cash.Proof.eps
                                                                     let q11 := Cash.Proof.pre (log q4) 1 Cash.Proof.eps
                                                                     let q12 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
                                                                     let q13 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q10) q12
                                                                     have q14 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q4) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                                       (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp q3))
                                                                     let q15 := Cash.Proof.pre q4 1 Cash.Proof.eps
                                                                     have q16 := @Cash.Proof.cLeaf ℝ q9 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                     have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q9 q4) q16
                                                                     let q18 := Cash.Proof.pre q7 1 Cash.Proof.eps
                                                                     have q19 := @Cash.Proof.cLeaf ℝ q9 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                     have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q9 q7) q19
                                                                     have q21 := @Cash.Proof.cLeaf ℝ q9 q18 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                     let q22 := Cash.Proof.leaf ⟨1, 0, 0⟩ q18
                                                                     have q23 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ q15) q22
                                                                     have q24 := Cash.Proof.normSub _ _ _ _ _ q17 (Cash.Proof.normNeg _ _ _ q20 q21) q23
                                                                     have q26 := @Cash.Proof.cLeaf ℝ q9 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                     have q27 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q15) q22 (Cash.Proof.leaf ⟨1, 0, 0⟩ q15) (Cash.Proof.leaf
                                                                       ⟨0, 1, 0⟩ q18) Cash.Proof.z Cash.Proof.z Cash.Proof.z q26 q19 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
                                                                     have q28 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q9 q4) (@Cash.Proof.normAtom ℝ q9 (log q4))
                                                                     have q29 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q9 q7) (@Cash.Proof.normAtom ℝ _ _)
                                                                     have q30 := @Cash.Proof.azr ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q15)
                                                                     have q31 := @Cash.Proof.cLeaf ℝ q9 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                     let q32 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
                                                                     have q33 := Cash.Proof.left0 _ _ _ _ _ q31 (@Cash.Proof.azl ℝ q9 q32)
                                                                     have q34 := @Cash.Proof.cLeaf ℝ q9 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                     have q35 := @Cash.Proof.cLeaf ℝ q9 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                     have q36 := Cash.Proof.both _ _ _ _ _ _ _ q34 q35 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
                                                                     have q40 := @Cash.Proof.hpos ℝ q9 (⟨100000000, 0, 69314718⟩) rfl
                                                                     have q41 := @Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                                     have q42 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                     have q43 := @Cash.Proof.azr ℝ q9 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                                                     have q44 := Cash.L.log2Upper _ _ q41 (Cash.Proof.left1 _ _ _ _ _ q42 q43)
                                                                     have q45 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
                                                                     have q46 := @Cash.Proof.epsR ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                                     have q47 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q46 rfl
                                                                     have q48 := Cash.Proof.mulL _ _ _ _ _ _ q45 q47 (@Cash.Proof.aj ℝ _ _ _)
                                                                     have q49 := Cash.L.posScaleD _ _ _ 1 q40 q48 (Cash.L.packD _ _ q44)
                                                                     have q50 := @Cash.L.unpackD ℝ q9 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg
                                                                       (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q49
                                                                     have q51 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨283913089024, 0, 0⟩) (⟨283913089024, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
                                                                     have q52 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨283913089024, 0, 0⟩) (⟨0, 409600000000, 0⟩) q46 rfl
                                                                     have q53 := Cash.Proof.mulL _ _ _ _ _ _ q51 q52 (@Cash.Proof.aj ℝ _ _ _)
                                                                     have q54 := Cash.Proof.hmul _ _ _ _ _ q50 (@Cash.Proof.hpos ℝ q9 (⟨283913089024, 0, 0⟩) rfl) q53
                                                                     have q55 := @Cash.Proof.cLeaf ℝ q9 Cash.Proof.eps (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                                                     let q56 := Cash.Proof.pre r.p 1 Cash.Proof.eps
                                                                     have q57 := @Cash.Proof.cLeaf ℝ q9 q56 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                     have q58 := Cash.Proof.both _ _ _ _ _ _ _ q55 q57 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
                                                                     have q59 := @Cash.Proof.cLeaf ℝ q9 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                                                     have q60 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q9 32) q59
                                                                     let q61 := Cash.Proof.leaf ⟨1, 0, 0⟩ q56
                                                                     have q62 := @Cash.Proof.ajs ℝ q9 q61 (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                                                     have q63 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 r.p) q60 q62
                                                                     have q64 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q63 hr
                                                                     have q65 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
                                                                     have q66 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 31⟩) (⟨0, 1, 31⟩) (@Cash.Proof.epsR ℝ q9 q56) rfl
                                                                     have q67 := Cash.Proof.mulL _ _ _ _ _ _ q65 q66 (@Cash.Proof.aj ℝ _ _ _)
                                                                     have q68 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q9 (⟨1, 0, 31⟩) rfl) q67 (Cash.L.negD _ _ 5 q58 (Cash.L.packD _ _ q64))
                                                                     have q69 := @Cash.Proof.cLeaf ℝ q9 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                     have q70 := @Cash.Proof.cLeaf ℝ q9 q56 (⟨0, 1, 31⟩) (⟨1, 0, 31⟩) rfl
                                                                     have q71 := Cash.Proof.both _ _ _ _ _ _ _ q69 q70 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
                                                                     have q72 := @Cash.L.unpackD ℝ q9 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 31⟩ q56)) Cash.Proof.Kind.ge
                                                                       (Cash.L.negD _ _ _ q71 q68)
                                                                     have q73 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4096, 0, 0⟩) (⟨0, 4096, 0⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
                                                                     have q74 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 31⟩) (⟨4096, 0, 0⟩) (⟨128, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q56) rfl
                                                                     have q75 := Cash.Proof.mulL _ _ _ _ _ _ q73 q74 (@Cash.Proof.aj ℝ _ _ _)
                                                                     have q76 := Cash.Proof.hmul _ _ _ _ _ q72 (@Cash.Proof.hpos ℝ q9 (⟨4096, 0, 0⟩) rfl) q75
                                                                     have q77 := @Cash.Proof.aLeaf ℝ q9 Cash.Proof.eps (⟨283913089024, 0, 0⟩) (⟨0, 4096, 0⟩) (⟨283913084928, 0, 0⟩) rfl
                                                                     have q78 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨283913084928, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨128, 0, 0⟩ q56)
                                                                     have q79 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node (Cash.Proof.leaf ⟨283913084928, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨128, 0, 0⟩ q56)) (Cash.Proof.leaf
                                                                       ⟨0, 409600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                     have q80 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q77 q78) q79
                                                                     have q81 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q54 q76 q80
                                                                     have q82 := @Cash.Proof.hpos ℝ q9 (⟨50000000, 0, 34657358⟩) rfl
                                                                     have q83 := @Cash.Proof.cLeaf ℝ q9 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                                                     have q84 := @Cash.Proof.azl ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                     have q85 := Cash.L.log2Lower _ _ q41 (Cash.Proof.left0 _ _ _ _ _ q83 q84)
                                                                     have q86 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                     have q87 := Cash.Proof.both _ _ _ _ _ _ _ q83 q86 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
                                                                     have q88 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
                                                                     have q89 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q46 rfl
                                                                     have q90 := Cash.Proof.mulL _ _ _ _ _ _ q88 q89 (@Cash.Proof.aj ℝ _ _ _)
                                                                     have q91 := Cash.L.posScaleD _ _ _ 2 q82 q90 (Cash.L.negD _ _ 1 q87 (Cash.L.packD _ _ q85))
                                                                     have q92 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩)
                                                                       (⟨50000000, 0, 34657358⟩) rfl
                                                                     have q93 := Cash.Proof.both _ _ _ _ _ _ _ q69 q92 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
                                                                     have q94 := @Cash.L.unpackD ℝ q9 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg
                                                                       (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q93 q91)
                                                                     have q95 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨283913084928, 0, 0⟩) (⟨0, 283913084928, 0⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
                                                                     have q96 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨283913084928, 0, 0⟩) (⟨409600000000, 0, 0⟩) q46 rfl
                                                                     have q97 := Cash.Proof.mulL _ _ _ _ _ _ q95 q96 (@Cash.Proof.aj ℝ _ _ _)
                                                                     have q98 := Cash.Proof.hmul _ _ _ _ _ q94 (@Cash.Proof.hpos ℝ q9 (⟨283913084928, 0, 0⟩) rfl) q97
                                                                     have q99 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q81 q98 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _
                                                                       (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _))
                                                                     have q100 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 q56) rfl
                                                                     have q101 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q9 4) (@Cash.Proof.normAtom ℝ q9 r.p) q100
                                                                     have q102 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨4, 0, 0⟩) (⟨128, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 q56) rfl
                                                                     have q103 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q9 32) q101 q102
                                                                     have q104 := Cash.Proof.normSub _ _ _ _ _ q103 (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) q34) (@Cash.Proof.aj ℝ _ _ _)
                                                                     have q105 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q104 (And.right (Cash.L.Rules.exp (32 * (4 * r.p))))
                                                                     have q106 := Cash.Proof.mLeaf _ _ _ (⟨128, 0, 0⟩) (⟨1, 0, 127⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q56) rfl
                                                                     have q107 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 127⟩) (⟨0, 1, 127⟩) (@Cash.Proof.epsR ℝ q9 q10) rfl
                                                                     have q108 := Cash.Proof.mulL _ _ _ _ _ _ q106 q107 (@Cash.Proof.aj ℝ _ q61 _)
                                                                     have q109 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q9 (⟨1, 0, 127⟩) rfl) q108 (Cash.L.packD _ _ q105)
                                                                     have q110 := @Cash.L.unpackD ℝ q9 (Cash.Proof.node q61 (Cash.Proof.leaf ⟨0, 1, 127⟩ q10)) Cash.Proof.Kind.eq q109
                                                                     have q111 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨128, 0, 0⟩) (⟨128, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q56) rfl
                                                                     have q112 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 127⟩) (⟨128, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q9 q10) rfl
                                                                     have q113 := Cash.Proof.mulL _ _ _ _ _ _ q111 q112 (@Cash.Proof.aj ℝ _ _ _)
                                                                     have q114 := @Cash.Proof.cLeaf ℝ q9 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                     have q115 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q9 (log q4)) q114
                                                                     have q116 := Cash.Proof.mLeaf _ _ _ (⟨256, 0, 0⟩) (⟨1, 0, 0⟩) (⟨256, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 q56) rfl
                                                                     have q117 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q9 256) (@Cash.Proof.normAtom ℝ q9 r.p) q116
                                                                     have q118 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨256, 0, 0⟩ q56) q12
                                                                     have q119 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q117 q115 q118) (And.right (Cash.L.Rules.exp q3))
                                                                     have q120 := Cash.Proof.mLeaf _ _ _ (⟨256, 0, 0⟩) (⟨1, 0, 255⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q56) rfl
                                                                     have q121 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 255⟩) (⟨0, 1, 255⟩) (@Cash.Proof.epsR ℝ q9 q11) rfl
                                                                     have q122 := Cash.Proof.mulL _ _ _ _ _ _ q120 q121 (@Cash.Proof.aj ℝ _ q61 _)
                                                                     have q123 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q9 (⟨1, 0, 255⟩) rfl) q122 (Cash.L.packD _ _ q119)
                                                                     have q124 := @Cash.L.unpackD ℝ q9 (Cash.Proof.node q61 (Cash.Proof.leaf ⟨0, 1, 255⟩ q11)) Cash.Proof.Kind.eq q123
                                                                     have q125 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 256, 0⟩) (⟨0, 256, 0⟩) (@Cash.Proof.epsR ℝ q9 q56) rfl
                                                                     have q126 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 255⟩) (⟨0, 256, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q11) rfl
                                                                     have q127 := Cash.Proof.mulL _ _ _ _ _ _ q125 q126 (@Cash.Proof.aj ℝ _ _ q32)
                                                                     have q128 := @Cash.Proof.aLeaf ℝ q9 q56 (⟨128, 0, 0⟩) (⟨0, 256, 0⟩) (⟨0, 128, 0⟩) rfl
                                                                     let q129 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
                                                                     have q130 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨0, 128, 0⟩ q56) (Cash.Proof.node q129 q32)
                                                                     have q131 := Cash.Proof.both _ _ _ _ _ _ _ q128 (@Cash.Proof.aj ℝ q9 q129 q32) q130
                                                                     have q132 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q110 q113) (Cash.Proof.heqMul _ _ _ q124 q127) q131
                                                                     have q133 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q99 q132 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q56 _ _ (@Eq.refl Bool true))
                                                                       (@Cash.Proof.azl ℝ _ _))
                                                                     have q135 := fun (q1 : ¬-q4 ≤ -q7) => have q25 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q24 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q38 := (fun
                                                                       (q8 : Cash.L.D q13 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q28 q29 (Cash.Proof.left1 _ _ _ _ _ q21 q30) q33 1 _ 2 5 (Cash.L.packD _ _ q14) (@Cash.L.topD ℝ q9 q22)
                                                                       (Cash.L.negD _ _ 1 q27 (Cash.L.packD _ _ q25)) (Cash.L.negD _ _ _ q36 q8) (@Eq.refl Bool true) :); have q39 := (@Cash.L.unpackD ℝ q9 q13 Cash.Proof.Kind.gt
                                                                       (Cash.L.refute _ _ q38) :); have q134 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q39 q133 q36 :); (Cash.Proof.hfalse q134 :)
                                                                     exact Classical.byContradiction q135)
  exact ⟨⟨(first _ w hw).lower e', (first _ w hw).lower e'⟩,
    fun k => bin k w hw, fun l _ => sg l w hw⟩

end Game
end OAI.NumberTheory.RankCircuits.Sharp
