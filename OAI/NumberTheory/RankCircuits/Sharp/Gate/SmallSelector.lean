-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Recipe
public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Scatter

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

namespace Knife

open Real

variable {K : Type} [Field K] {G : Game K} [G.Live]
         {d : Knife} {x y : G.Signal} {p : ℝ}

private def n (p : ℝ) := ⌈exp (4*p)⌉₊

private lemma count (hp : 32 ≤ p) : 2*(n p:ℝ) ≤ exp (5*p) := by
  have h : 4*exp (4*p) ≤ exp (5*p) := by (set_option backward.isDefEq.respectTransparency false in
                                          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                          let q3 := rexp (4 * p)
                                          have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 3)
                                          let q5 := 5 * p
                                          let q6 := rexp q5
                                          let q8 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                          let q9 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                          let q10 := Cash.Proof.leaf ⟨4, 0, 0⟩ q9
                                          let q11 := Cash.Proof.pre (Cash.L.Lg q10) 1 Cash.Proof.eps
                                          let q12 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
                                          let q13 := Cash.Proof.pre (log q6) 1 Cash.Proof.eps
                                          let q14 := Cash.Proof.leaf ⟨0, 1, 0⟩ q13
                                          let q15 := Cash.Proof.node q12 q14
                                          have q16 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q6 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q6) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                            (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp q5))
                                          have q17 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q9) rfl
                                          have q18 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q8 4) (@Cash.Proof.normAtom ℝ q8 q3) q17
                                          let q19 := Cash.Proof.pre q6 1 Cash.Proof.eps
                                          have q20 := @Cash.Proof.cLeaf ℝ q8 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q6) q20
                                          have q22 := @Cash.Proof.aj ℝ q8 q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ q19)
                                          have q24 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q9) rfl
                                          have q25 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR ℝ q8 q19) rfl
                                          have q26 := Cash.Proof.mulL _ _ _ _ _ _ q24 q25 (@Cash.Proof.aj ℝ _ _ _)
                                          have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q9) rfl
                                          have q29 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 3⟩) (⟨4, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q19) rfl
                                          have q31 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q8 q6) (@Cash.Proof.normAtom ℝ q8 (log q6))
                                          have q32 := @Cash.Proof.cLeaf ℝ q8 q19 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q33 := @Cash.Proof.left1 ℝ _ q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ q19) (Cash.Proof.leaf ⟨1, 0, 0⟩ q19) Cash.Proof.z q10 q32 (@Cash.Proof.azr ℝ q8 q10)
                                          have q34 := @Cash.Proof.cLeaf ℝ q8 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          let q35 := Cash.Proof.leaf ⟨1, 0, 0⟩ q13
                                          have q36 := @Cash.Proof.left1 ℝ _ q12 q14 q35 Cash.Proof.z q12 q34 (@Cash.Proof.azr ℝ q8 q12)
                                          have q37 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨4, 0, 0⟩) rfl) q28 (@Cash.L.topD ℝ _ _)
                                          have q41 := @Cash.Proof.hpos ℝ q8 (⟨100000000, 0, 69314718⟩) rfl
                                          have q42 := @Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                          have q43 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q44 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                          have q45 := Cash.L.log2Upper _ _ q42 (Cash.Proof.left1 _ _ _ _ _ q43 q44)
                                          have q46 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                          have q47 := @Cash.Proof.epsR ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                          have q48 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q47 rfl
                                          have q49 := Cash.Proof.mulL _ _ _ _ _ _ q46 q48 (@Cash.Proof.aj ℝ _ _ _)
                                          have q50 := Cash.L.posScaleD _ _ _ 1 q41 q49 (Cash.L.packD _ _ q45)
                                          have q51 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q50
                                          have q52 := @Cash.Proof.hpos ℝ q8 (⟨53049510099632879, 0, 24999999⟩) rfl
                                          have q53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨53049510099632879, 0, 24999999⟩) (⟨53049510099632879, 0, 24999999⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                          have q54 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨53049510099632879, 0, 24999999⟩) (⟨0, 3061370564, 0⟩) q47 rfl
                                          have q55 := Cash.Proof.mulL _ _ _ _ _ _ q53 q54 (@Cash.Proof.aj ℝ _ _ _)
                                          have q56 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          let q57 := Cash.Proof.pre p 1 Cash.Proof.eps
                                          have q58 := @Cash.Proof.cLeaf ℝ q8 q57 (⟨0, 1, 31⟩) (⟨1, 0, 31⟩) rfl
                                          have q59 := Cash.Proof.both _ _ _ _ _ _ _ q56 q58 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                          have q60 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                          have q61 := @Cash.Proof.cLeaf ℝ q8 q57 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q62 := Cash.Proof.both _ _ _ _ _ _ _ q60 q61 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                          have q63 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                          have q64 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q8 32) q63
                                          let q65 := Cash.Proof.leaf ⟨1, 0, 0⟩ q57
                                          have q66 := @Cash.Proof.ajs ℝ q8 q65 (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                          have q67 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 p) q64 q66
                                          have q68 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q67 hp
                                          have q69 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                          have q70 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 31⟩) (⟨0, 1, 31⟩) (@Cash.Proof.epsR ℝ q8 q57) rfl
                                          have q71 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 31⟩ q57)
                                          have q72 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 31⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q69 q70 q71) (Cash.L.negD _ _ 5 q62 (Cash.L.packD _ _ q68))
                                          have q73 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 31⟩ q57)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q59 q72)
                                          have q74 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                          have q75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 31⟩) (⟨32, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q57) rfl
                                          have q76 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps) q65
                                          have q77 := Cash.Proof.hmul _ _ _ _ _ q73 (@Cash.Proof.hpos ℝ q8 (⟨32, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q74 q75 q76)
                                          have q78 := @Cash.Proof.aLeaf ℝ q8 Cash.Proof.eps (⟨53049510099632879, 0, 24999999⟩) (⟨0, 32, 0⟩) (⟨53049509299632879, 0, 24999999⟩) rfl
                                          have q79 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨53049509299632879, 0, 24999999⟩ Cash.Proof.eps) q65
                                          have q80 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨53049509299632879, 0, 24999999⟩ Cash.Proof.eps) q65) (Cash.Proof.leaf ⟨0, 3061370564, 0⟩ (Cash.Proof.pre (Cash.L.Lg
                                            (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                          have q81 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q78 q79) q80
                                          have q82 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q51 q52 q55) q77 q81
                                          have q83 := @Cash.Proof.hpos ℝ q8 (⟨50000000, 0, 34657358⟩) rfl
                                          have q84 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                          have q85 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                          have q86 := Cash.L.log2Lower _ _ q42 (Cash.Proof.left0 _ _ _ _ _ q84 q85)
                                          have q87 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q88 := Cash.Proof.both _ _ _ _ _ _ _ q84 q87 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                          have q89 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                          have q90 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q47 rfl
                                          have q91 := Cash.Proof.mulL _ _ _ _ _ _ q89 q90 (@Cash.Proof.aj ℝ _ _ _)
                                          have q92 := Cash.L.posScaleD _ _ _ 2 q83 q91 (Cash.L.negD _ _ 1 q88 (Cash.L.packD _ _ q86))
                                          have q93 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                          have q94 := Cash.Proof.both _ _ _ _ _ _ _ q56 q93 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                          have q95 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                            ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q94 q92)
                                          have q96 := @Cash.Proof.hpos ℝ q8 (⟨53049509299632879, 0, 24999999⟩) rfl
                                          have q97 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨53049509299632879, 0, 24999999⟩) (⟨0, 53049509299632879, 24999999⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                          have q98 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨53049509299632879, 0, 24999999⟩) (⟨3061370562, 0, 0⟩) q47 rfl
                                          have q99 := Cash.Proof.mulL _ _ _ _ _ _ q97 q98 (@Cash.Proof.aj ℝ _ _ _)
                                          have q100 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨53049509299632879, 0, 24999999⟩) (⟨0, 53049509299632879, 24999999⟩) rfl
                                          have q101 := Cash.Proof.left0 _ _ _ _ _ q100 (@Cash.Proof.azl ℝ q8 q65)
                                          have q102 := @Cash.Proof.aLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 3061370564, 0⟩) (⟨3061370562, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                          have q103 := Cash.Proof.both _ _ _ _ _ _ _ q101 q102 (@Cash.Proof.aj ℝ _ q65 _)
                                          have q104 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q82 (Cash.Proof.hmul _ _ _ _ _ q95 q96 q99) q103
                                          let q106 := Cash.Proof.pre (log q3) 1 Cash.Proof.eps
                                          let q107 := Cash.Proof.leaf ⟨0, 1, 0⟩ q106
                                          let q108 := Cash.Proof.node q12 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q107)
                                          have q109 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                          have q110 := @Cash.Proof.aLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q111 := Cash.L.assemble _ _ _ _ _ _ q42 q42 (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 0⟩) rfl) q109 q110
                                          have q112 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q8 q3) (@Cash.Proof.normAtom ℝ q8 (log q3))
                                          let q113 := Cash.Proof.leaf ⟨1, 0, 0⟩ q106
                                          have q114 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q113
                                          have q115 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                          have q116 := @Cash.Proof.cLeaf ℝ q8 q106 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q117 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q107 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre
                                            (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q113 Cash.Proof.z Cash.Proof.z Cash.Proof.z q115 q116 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                          have q118 := Cash.Proof.left1 _ _ _ _ _ q117 (@Cash.Proof.azr ℝ q8 q12)
                                          have q119 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q111 q112 (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q10) q17 q114 q118
                                          have q120 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q3) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                            (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (4 * p)))
                                          have q121 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨4, 0, 0⟩) rfl) q28 (Cash.L.weaken _ 1 3 rfl (Cash.L.packD _ _ q120))
                                          have q122 := fun (q105 : Cash.L.D q108 3) => Cash.L.orClash _ _ _ _ q119 q121 q105
                                          have q123 := @Cash.L.unpackD ℝ q8 q108 Cash.Proof.Kind.eq (Cash.L.refute _ _ q122)
                                          have q124 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q11) (@Eq.refl Bool true)
                                          have q125 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q47 rfl
                                          have q126 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q106) (@Eq.refl Bool true)
                                          have q127 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q107 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                            (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q113 (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg
                                            (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q113) q125 q126 q114
                                          let q128 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
                                          have q129 := @Cash.Proof.aj ℝ q8 q128 (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q113)
                                          have q130 := Cash.Proof.heqMul _ _ _ q123 (Cash.Proof.mulL _ _ _ _ _ _ q124 q127 q129)
                                          have q131 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q57) rfl
                                          have q132 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q8 5) (@Cash.Proof.normAtom ℝ q8 p) q131
                                          have q133 := @Cash.Proof.cLeaf ℝ q8 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q134 := @Cash.Proof.normNeg ℝ _ (log q6) q35 q14 (@Cash.Proof.normAtom ℝ q8 (log q6)) q133
                                          have q135 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨5, 0, 0⟩ q57) q14
                                          have q136 := @Cash.Proof.normSub ℝ _ q5 (log q6) (Cash.Proof.leaf ⟨5, 0, 0⟩ q57) q14 (Cash.Proof.node (Cash.Proof.leaf ⟨5, 0, 0⟩ q57) q14) q132 q134 q135
                                          have q137 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q136 (And.right (Cash.L.Rules.exp q5))
                                          have q138 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨1, 0, 4⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q57) rfl
                                          have q139 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 4⟩) (⟨0, 1, 4⟩) (@Cash.Proof.epsR ℝ q8 q13) (@Eq.refl Bool true)
                                          let q140 := Cash.Proof.leaf ⟨0, 1, 4⟩ q13
                                          have q141 := Cash.Proof.mulL _ _ _ _ _ _ q138 q139 (@Cash.Proof.aj ℝ q8 q65 q140)
                                          have q142 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 4⟩) rfl) q141 (Cash.L.packD _ _ q137)
                                          have q143 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q65 q140) Cash.Proof.Kind.eq q142
                                          have q144 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 5, 0⟩) (⟨0, 5, 0⟩) (@Cash.Proof.epsR ℝ q8 q57) rfl
                                          have q145 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 4⟩) (⟨0, 5, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q13) rfl
                                          have q146 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 5, 0⟩ q57) q35
                                          have q147 := @Cash.Proof.mulL ℝ _ q65 q140 (Cash.Proof.leaf ⟨0, 5, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 5, 0⟩ q57) q35 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 5, 0⟩ q57) q35) q144 q145 q146
                                          have q148 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q57) rfl
                                          have q149 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q8 4) (@Cash.Proof.normAtom ℝ q8 p) q148
                                          have q150 := @Cash.Proof.cLeaf ℝ q8 q106 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q151 := @Cash.Proof.normNeg ℝ _ (log q3) q113 q107 (@Cash.Proof.normAtom ℝ q8 (log q3)) q150
                                          have q152 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨4, 0, 0⟩ q57) q107
                                          have q153 := @Cash.Proof.normSub ℝ _ (4 * p) (log q3) (Cash.Proof.leaf ⟨4, 0, 0⟩ q57) q107 (Cash.Proof.node (Cash.Proof.leaf ⟨4, 0, 0⟩ q57) q107) q149 q151 q152
                                          have q154 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q153 (And.right (Cash.L.Rules.exp (4 * p)))
                                          have q155 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q57) rfl
                                          have q156 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR ℝ q8 q106) rfl
                                          let q157 := Cash.Proof.leaf ⟨0, 1, 3⟩ q106
                                          have q158 := Cash.Proof.mulL _ _ _ _ _ _ q155 q156 (@Cash.Proof.aj ℝ q8 q65 q157)
                                          have q159 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 3⟩) rfl) q158 (Cash.L.packD _ _ q154)
                                          have q160 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q65 q157) Cash.Proof.Kind.eq q159
                                          have q161 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q57) rfl
                                          have q162 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 3⟩) (⟨4, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q106) rfl
                                          have q163 := @Cash.Proof.mulL ℝ _ q65 q157 (Cash.Proof.leaf ⟨4, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨4, 0, 0⟩ q57) q107 (Cash.Proof.node (Cash.Proof.leaf ⟨4, 0, 0⟩ q57) q107) q161 q162 q152
                                          have q164 := @Cash.Proof.aLeaf ℝ q8 q57 (⟨0, 5, 0⟩) (⟨4, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q165 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q57) (Cash.Proof.node q35 q107)
                                          have q166 := Cash.Proof.both _ _ _ _ _ _ _ q164 (@Cash.Proof.aj ℝ q8 q35 q107) q165
                                          have q167 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q143 q147) (Cash.Proof.heqMul _ _ _ q160 q163) q166
                                          have q168 := @Cash.Proof.right1 ℝ _ q35 q107 q113 Cash.Proof.z q35 q150 (@Cash.Proof.azr ℝ q8 q35)
                                          have q169 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q35
                                          let q170 := Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q35
                                          have q171 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q168 q169) (@Cash.Proof.aj ℝ q8 q128 q170)
                                          have q172 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q57) (Cash.Proof.node q128 q170)
                                          have q173 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q130 q167 (Cash.Proof.right1 _ _ _ _ _ q171 q172)
                                          have q174 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q35 (Cash.Proof.leaf ⟨0, 2, 0⟩
                                            (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) Cash.Proof.z q35 q115 (@Cash.Proof.azl ℝ q8 q35)
                                          have q175 := Cash.Proof.right1 _ _ _ _ _ q174 (@Cash.Proof.aj ℝ q8 q128 q35)
                                          have q176 := Cash.Proof.both _ _ _ _ _ _ _ q61 q175 (@Cash.Proof.azl ℝ q8 (Cash.Proof.node q128 q35))
                                          have q177 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q104 q173 q176
                                          have q178 := @Cash.Proof.cLeaf ℝ q8 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q179 := Cash.Proof.both _ _ _ _ _ _ _ q178 q34 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                          have q181 := fun (q1 : ¬4 * q3 ≤ q6) => have q23 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q18 q21 q22) (Cash.Proof.negLE _ _ _ q1) :);
                                            have q27 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 3⟩) rfl) q26 (Cash.L.packD _ _ q23) :); have q30 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨4, 0, 0⟩) rfl)
                                            (Cash.Proof.mulL _ _ _ _ _ _ q28 q29 q22) q27 :); have q39 := (fun (q7 : Cash.L.D q15 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                                            (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q10) q31 q33 q36 _ 1 _ _ q37 (Cash.L.packD _ _ q16) q30 q7 (@Eq.refl Bool true) :); have q40 := (@Cash.L.unpackD ℝ q8 q15 Cash.Proof.Kind.gt
                                            (Cash.L.refute _ _ q39) :); have q180 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q40 q177 q179 :); (Cash.Proof.hfalse q180 :)
                                          exact Classical.byContradiction q181)
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 3)
   let q4 := rexp (5 * p)
   let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
   let q7 := rexp (4 * p)
   have q8 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre q7 1 Cash.Proof.eps) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
   have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normNat ℝ _ 4) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.epsL ℝ _ _) rfl)) q8
   have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q4) q9 (@Cash.Proof.ajs ℝ _ _ _)
   have q11 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q10 h
   have q12 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre q7 1 Cash.Proof.eps) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
   let q13 := Cash.Proof.pre q4 1 Cash.Proof.eps
   have q14 := @Cash.Proof.cLeaf ℝ q5 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q15 := Cash.Proof.both _ _ _ _ _ _ _ q12 q14 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q16 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre q7 1 Cash.Proof.eps)
   have q17 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) q16 rfl
   have q18 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR ℝ q5 q13) rfl
   have q19 := Cash.Proof.mulL _ _ _ _ _ _ q17 q18 (@Cash.Proof.aj ℝ _ _ _)
   have q20 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 3⟩) rfl) q19 (Cash.L.negD _ _ 5 q15 (Cash.L.packD _ _ q11))
   have q21 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre q7 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q22 := @Cash.Proof.cLeaf ℝ q5 q13 (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) rfl
   have q23 := Cash.Proof.both _ _ _ _ _ _ _ q21 q22 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q24 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q7 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 3⟩ q13)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q23 q20)
   have q25 := @Cash.Proof.hpos ℝ q5 (⟨100000000, 0, 69314718⟩) rfl
   have q26 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
   have q27 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q28 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
   have q29 := Cash.L.log2Upper _ _ q26 (Cash.Proof.left1 _ _ _ _ _ q27 q28)
   have q30 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
   have q31 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q32 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q31 rfl
   have q33 := Cash.Proof.mulL _ _ _ _ _ _ q30 q32 (@Cash.Proof.aj ℝ _ _ _)
   have q34 := Cash.L.posScaleD _ _ _ 1 q25 q33 (Cash.L.packD _ _ q29)
   have q35 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q34
   have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10882410883, 0, 3⟩) (⟨10882410883, 0, 3⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
   have q37 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨10882410883, 0, 3⟩) (⟨0, 3925000000, 0⟩) q31 rfl
   have q38 := Cash.Proof.mulL _ _ _ _ _ _ q36 q37 (@Cash.Proof.aj ℝ _ _ _)
   have q39 := Cash.Proof.hmul _ _ _ _ _ q35 (@Cash.Proof.hpos ℝ q5 (⟨10882410883, 0, 3⟩) rfl) q38
   have q40 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q7) (@Cash.Proof.normOne ℝ q5) (@Cash.Proof.ajs ℝ _ _ _)
   let q41 : ℝ := Int.cast ⌈q7⌉
   have q42 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre q41 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q43 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q41) q42
   have q44 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q41 1 Cash.Proof.eps))
   have q45 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q40 q43 q44) (And.right (Cash.Rules.realCeil q7))
   have q46 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨10882410883, 0, 3⟩) (⟨1, 0, 0⟩) (⟨10882410887, 0, 3⟩) rfl
   have q47 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨10882410887, 0, 3⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 1 Cash.Proof.eps))
   have q48 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨10882410887, 0, 3⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q41 1 Cash.Proof.eps))
   have q49 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q46 q47) q48
   have q50 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨10882410887, 0, 3⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩
     (Cash.Proof.pre q41 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 3925000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q51 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q39 (Cash.L.unpackD _ _ (Cash.L.packD _ _ q45)) (Cash.Proof.left0 _ _ _ _ _ q49 q50)
   let q53 := max q41 0
   let q54 := Cash.Proof.pre q53 1 Cash.Proof.eps
   let q55 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q41 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q54)
   have q56 := And.right (And.right (@Cash.Rules.max_rule ℝ q5 q41 0))
   have q62 := @Cash.Proof.cLeaf ℝ q5 q54 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q63 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q53) q62
   have q64 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q54)
   have q65 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q63 q64
   let q68 := Cash.Proof.leaf ⟨1, 0, 0⟩ q54
   have q69 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q4) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z))
     (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (5 * p)))
   have q70 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q54) rfl
   have q71 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 2) (@Eq.trans ℝ _ _ q68 (@Cash.Rules.realNCeil q7) (@Eq.trans ℝ _ q53 q68 (@Cash.Rules.castIntToNat ℝ _ _) (@Cash.Proof.normAtom ℝ q5 q53))) q70
   have q72 := Cash.Proof.normSub (2 * Nat.cast (n p)) _ _ _ _ q71 (@Cash.Proof.normNeg ℝ _ q4 _ _ (@Cash.Proof.normAtom ℝ q5 q4) q14) (@Cash.Proof.aj ℝ _ _ _)
   have q74 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q54) rfl
   have q75 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q13) rfl
   have q76 := Cash.Proof.mulL _ _ _ _ _ _ q74 q75 (@Cash.Proof.aj ℝ _ q68 _)
   have q78 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q54) rfl
   have q79 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q13) rfl
   have q80 := Cash.Proof.mulL _ _ _ _ _ _ q78 q79 (@Cash.Proof.aj ℝ _ _ _)
   have q82 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ q54)
   have q83 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q5 q4) (@Cash.Proof.normAtom ℝ q5 (log q4))
   have q84 := @Cash.Proof.cLeaf ℝ q5 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q85 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨2, 0, 0⟩ q54)
   let q86 := Cash.Proof.pre (log q4) 1 Cash.Proof.eps
   have q87 := @Cash.Proof.cLeaf ℝ q5 q86 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q88 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ q54)) 1 Cash.Proof.eps))
   have q90 := @Cash.L.topD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ q54)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q86))
   have q99 := @Cash.Proof.cLeaf ℝ q5 q54 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q100 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q41 1 Cash.Proof.eps))
   have q101 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q41 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ q13)
   have q102 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q99 q100) q101
   have q104 := @Cash.Proof.hpos ℝ q5 (⟨50000000, 0, 34657358⟩) rfl
   have q105 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
   have q106 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q107 := Cash.L.log2Lower _ _ q26 (Cash.Proof.left0 _ _ _ _ _ q105 q106)
   have q108 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q109 := Cash.Proof.both _ _ _ _ _ _ _ q105 q108 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q110 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
   have q111 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q31 rfl
   have q112 := Cash.Proof.mulL _ _ _ _ _ _ q110 q111 (@Cash.Proof.aj ℝ _ _ _)
   have q113 := Cash.L.posScaleD _ _ _ 2 q104 q112 (Cash.L.negD _ _ 1 q109 (Cash.L.packD _ _ q107))
   have q114 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q115 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
   have q116 := Cash.Proof.both _ _ _ _ _ _ _ q114 q115 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q117 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q116 q113)
   have q118 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨5441205363, 0, 1⟩) (⟨0, 5441205363, 1⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
   have q119 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨5441205363, 0, 1⟩) (⟨3925000000, 0, 0⟩) q31 rfl
   have q120 := Cash.Proof.mulL _ _ _ _ _ _ q118 q119 (@Cash.Proof.aj ℝ _ _ _)
   have q121 := Cash.Proof.hmul _ _ _ _ _ q117 (@Cash.Proof.hpos ℝ q5 (⟨5441205363, 0, 1⟩) rfl) q120
   have q123 := @Cash.Proof.cLeaf ℝ q5 q86 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q124 := Cash.Proof.both _ _ _ _ _ _ _ q84 q123 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q125 := Cash.Proof.both _ _ _ _ _ _ _ q114 q124 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q126 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q127 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q13)
   have q128 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q13)
   have q129 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q13)
   have q130 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q87 q128) q129
   have q132 := fun (q122 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q13) (Cash.Proof.leaf ⟨1, 0, 0⟩ q86))) 1) => Cash.L.tangentWeak _ _ _ _ q83
     (Cash.Proof.left0 _ _ _ _ _ q126 q127) q130 (Cash.L.packD _ _ q69) (Cash.L.negD _ _ _ q125 q122)
   have q133 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q13) (Cash.Proof.leaf ⟨0, 1, 0⟩ q86))) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q125
     (Cash.L.refute _ _ q132))
   have q134 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
   have q135 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR ℝ q5 q13) rfl
   have q136 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR ℝ q5 q86) rfl
   have q137 := Cash.Proof.mulL _ _ _ _ _ _ q135 q136 (@Cash.Proof.aj ℝ _ _ _)
   have q138 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 3⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 3⟩ q13) (Cash.Proof.leaf ⟨0, 1, 3⟩ q86))
   have q139 := Cash.Proof.hmul _ _ _ _ _ q133 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 3⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q134 q137 q138)
   let q140 := Cash.Proof.pre p 1 Cash.Proof.eps
   have q141 := @Cash.Proof.cLeaf ℝ q5 q140 (⟨0, 1, 31⟩) (⟨1, 0, 31⟩) rfl
   have q142 := Cash.Proof.both _ _ _ _ _ _ _ q114 q141 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q143 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
   have q144 := @Cash.Proof.cLeaf ℝ q5 q140 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q145 := Cash.Proof.both _ _ _ _ _ _ _ q143 q144 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q146 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
   have q147 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q5 32) q146
   have q148 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q140) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
   have q149 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 p) q147 q148
   have q150 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q149 hp
   have q151 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
   have q152 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 31⟩) (⟨0, 1, 31⟩) (@Cash.Proof.epsR ℝ q5 q140) rfl
   have q153 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 31⟩ q140)
   have q154 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 31⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q151 q152 q153) (Cash.L.negD _ _ 5 q145 (Cash.L.packD _ _ q150))
   have q155 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 31⟩ q140)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q142 q154)
   have q156 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨40, 0, 0⟩) (⟨0, 40, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
   have q157 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 31⟩) (⟨40, 0, 0⟩) (⟨5, 0, 3⟩) (@Cash.Proof.epsR ℝ q5 q140) rfl
   have q158 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 40, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨5, 0, 3⟩ q140)
   have q159 := Cash.Proof.hmul _ _ _ _ _ q155 (@Cash.Proof.hpos ℝ q5 (⟨40, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q156 q157 q158)
   have q160 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q140) rfl
   have q161 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 5) (@Cash.Proof.normAtom ℝ q5 p) q160
   have q162 := Cash.Proof.normSub _ _ _ _ _ q161 (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (log q4)) q123) (@Cash.Proof.aj ℝ _ _ _)
   have q163 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q162 (And.right (Cash.L.Rules.exp (5 * p)))
   have q164 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨1, 0, 4⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q140) rfl
   have q165 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 4⟩) (⟨0, 1, 4⟩) (@Cash.Proof.epsR ℝ q5 q86) rfl
   have q166 := Cash.Proof.mulL _ _ _ _ _ _ q164 q165 (@Cash.Proof.aj ℝ _ _ _)
   have q167 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 4⟩) rfl) q166 (Cash.L.packD _ _ q163)
   have q168 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q140) (Cash.Proof.leaf ⟨0, 1, 4⟩ q86)) Cash.Proof.Kind.eq q167
   have q169 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 5, 3⟩) (⟨0, 5, 3⟩) (@Cash.Proof.epsR ℝ q5 q140) rfl
   have q170 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 4⟩) (⟨0, 5, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR ℝ q5 q86) rfl
   have q171 := Cash.Proof.mulL _ _ _ _ _ _ q169 q170 (@Cash.Proof.aj ℝ _ _ _)
   have q172 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q159 (Cash.Proof.heqMul _ _ _ q168 q171) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q140 _ _ (@Eq.refl Bool true))
     (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have q173 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨0, 1, 3⟩) (⟨0, 40, 0⟩) (⟨0, 161, 3⟩) rfl
   have q174 := @Cash.Proof.cLeaf ℝ q5 q86 (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) rfl
   have q175 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 3⟩ q13)
   have q176 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 161, 3⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 3⟩ q13)
   have q177 := Cash.Proof.both _ _ _ _ _ _ _ q173 (Cash.Proof.left1 _ _ _ _ _ q174 q175) q176
   have q178 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q139 q172 q177
   have q179 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨0, 5441205363, 1⟩) (⟨0, 161, 3⟩) (⟨0, 10882410887, 3⟩) rfl
   have q180 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨3925000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 3⟩ q13)
   have q181 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 10882410887, 3⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨3925000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     (Cash.Proof.leaf ⟨1, 0, 3⟩ q13))
   have q182 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q121 q178 (Cash.Proof.both _ _ _ _ _ _ _ q179 q180 q181)
   have q183 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨10882410887, 0, 3⟩) (⟨0, 10882410887, 3⟩) rfl
   have q184 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 1 Cash.Proof.eps))
   have q185 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 3925000000, 0⟩) (⟨3925000000, 0, 0⟩) rfl
   have q186 := @Cash.Proof.aLeaf ℝ q5 q13 (⟨0, 1, 1⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) rfl
   have q187 := Cash.Proof.both _ _ _ _ _ _ _ q185 q186 (@Cash.Proof.azl ℝ _ _)
   have q188 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 3⟩ q13)
   have q189 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q183 q184) q187 q188
   have q192 := fun (q1 : ¬2 * Nat.cast (n p) ≤ q4) => have q73 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q72 (Cash.Proof.negLE _ _ _ q1) :); have q77 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) q76
     (Cash.L.packD _ _ q73) :); have q81 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q80 q77 :); have q92 := (fun (q67 : Cash.L.D q68 6) => have q89 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5
     (⟨2, 0, 0⟩) rfl) q78 q67 :); (Cash.L.OrderBox.conflict _ _ _ _ _ _ q82 q83 (Cash.Proof.left1 _ _ _ _ _ q84 q85) (Cash.Proof.left1 _ _ _ _ _ q87 q88) _ 1 _ _ q89 (Cash.L.packD _ _ q69) q81 q90 (@Eq.refl Bool true) :) :);
     have q93 := (@Cash.L.weaken ℝ _ q68 1 3 rfl (Cash.L.refute _ _ q92) :); have q95 := (fun (q61 : q53 = 0) => have q66 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q65 q61 :); have q94 := (Cash.L.intersect _ 4 3 (Cash.L.packD _ _ q66)
     (Cash.L.negD _ _ _ q62 q93) :); (Cash.L.botD _ q94 :) :); have q96 := (fun (q52 : Cash.L.D q55 3) => have q60 := (fun (q57 : q53 = q41) => have q58 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _
     (@Cash.Proof.normSub ℝ _ q41 q53 _ _ q55 (@Cash.Proof.normAtom ℝ q5 q41) (@Cash.Proof.normNeg ℝ _ q53 _ _ (@Cash.Proof.normAtom ℝ _ q53) (@Cash.Proof.cLeaf ℝ _ q54 _ _ rfl)) (@Cash.Proof.aj ℝ _ _ _)) q57 :);
     have q59 := (Cash.L.intersect _ 4 _ (Cash.L.packD _ _ q58) q52 :); (Cash.L.botD _ q59 :) :); (Or.elim q56 q60 q95 :) :); have q97 := (@Cash.L.unpackD ℝ q5 q55 Cash.Proof.Kind.eq (Cash.L.refute _ _ q96) :);
     have q98 := (@Cash.L.unpackD ℝ q5 (Cash.Proof.node q68 (Cash.Proof.leaf ⟨0, 1, 1⟩ q13)) Cash.Proof.Kind.gt q77 :); have q103 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q51 (Cash.Proof.hadd _ _ _ _ _ q97 q98 q102)
     (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) :);
     have q190 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q103 q182 q189 :); have q191 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q24 q190 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _
     (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q13 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q191 :)
   exact Classical.byContradiction q192)

private lemma card (hp : 32 ≤ p) : (board (n p)).card ≤ exp (5*p) := by
  rw [board,Int.card_Ico]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : ℤ := Nat.cast (n p)
   let q3 := q2 - -q2
   let q4 := Int.toNat q3
   have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 3)
   let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q7 : ℝ := Cash.Proof.pre (Nat.cast (n p)) 1 Cash.Proof.eps
   have q8 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normNat ℝ _ 2) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.epsL ℝ _ _) rfl)) q8
   have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (rexp (5 * p))) q9 (@Cash.Proof.ajs ℝ _ _ _)
   have q11 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q10 (count hp)
   have q12 := Eq.trans (@Cash.Rules.castIntToNat ℝ q6 q3) (@Cash.Proof.normAtom ℝ _ _)
   have q13 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (rexp (5 * p)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (rexp (5 * p))) q13
   have q15 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (max (Int.cast q3) 0) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (rexp (5 * p)) 1 Cash.Proof.eps))
   have q17 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q18 := Cash.Proof.normNeg _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.castIntNat ℝ _ _) (@Cash.Proof.normAtom ℝ _ _)) q17
   have q19 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q20 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.castIntNeg ℝ q6 q2) q18) q19
   have q21 := @Cash.Proof.aLeaf ℝ q6 q7 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q22 := Cash.Proof.normSub _ _ _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.castIntNat ℝ _ _) (@Cash.Proof.normAtom ℝ _ _)) q20 q21
   have q23 := Eq.trans (@Cash.Rules.castIntSub ℝ q6 q2 (-q2)) q22
   have q24 := Eq.trans (@Cash.Rules.castIntNat ℝ q6 q4) (@Eq.trans ℝ _ _ _ (@Cash.Rules.castIntToNat ℝ q6 q3) (@Cash.Proof.normAtom ℝ _ _))
   have q25 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (max (Int.cast q3) 0) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q26 := Cash.Proof.normSub _ _ _ _ _ q23 (Cash.Proof.normNeg _ _ _ q24 q25) (@Cash.Proof.aj ℝ _ _ _)
   have q28 := Decidable.byContradiction (fun (q27 : ¬0 ≤ q3) => (by omega : False))
   have q29 := @Cash.Proof.sendCmp ℝ q6 ℤ (Cash.embeddingInt ℝ) Cash.Proof.Kind.eq (Nat.cast q4) q3 (Int.toNat_of_nonneg q28)
   have q32 := fun (q1 : ¬Nat.cast q4 ≤ rexp (5 * p)) => have q16 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q12 q14 q15) (Cash.Proof.negLE _ _ _ q1) :); have q30 := (Cash.Proof.hadd _ _ _ _ _ q16
     (Cash.Proof.certify _ _ _ _ q26 q29) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ q25 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q31 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q11 q30
     (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q7 _ _ rfl) q13 (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q31 :)
   exact Classical.byContradiction q32)

set_option maxHeartbeats 4000000 in
private lemma reach (hp : 32 ≤ p) (hd : exp (-p) ≤ d.eta) :
    d.g (-(n p:ℤ)) < exp (-32*(2*p)) ∧ exp (32*(100*p)) < d.g (n p) := by
  have h : 32*(100*p) < (n p)*(d.eta/8) := by
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 30)
     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
     have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
     let q5 := Nat.cast (n p) * (d.eta / 8)
     let q7 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     let q8 := Cash.Proof.pre p 1 Cash.Proof.eps
     let q9 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
     let q10 := Cash.Proof.pre (Cash.L.Lg q9) 1 Cash.Proof.eps
     let q11 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
     let q12 := Cash.Proof.leaf ⟨0, 1, 0⟩ q8
     let q13 := Cash.Proof.node q11 q12
     let q14 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q13
     have q15 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q16 := Cash.Proof.left0 _ _ _ _ _ q15 (@Cash.Proof.azl ℝ q7 q9)
     have q18 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
     have q19 := @Cash.Proof.aLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
     have q20 := Cash.L.assemble _ _ _ _ _ _ (@Cash.L.assemble ℝ _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkAtom ℝ _ _ _) (@Cash.Proof.hpos ℝ _ _ rfl) (@Cash.Proof.hpos ℝ _ _ rfl) (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
       (@Cash.Proof.epsL ℝ _ _) rfl) (@Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) (@Cash.L.assemble ℝ _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkAtom ℝ _ _ _) (@Cash.Proof.hpos ℝ _ _ rfl) (@Cash.Proof.hpos ℝ _ _ rfl)
       (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.epsL ℝ _ _) rfl) (@Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) (@Cash.Proof.hpos ℝ q7 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q7 (⟨4, 0, 0⟩) rfl) q18 q19
     have q21 := @Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
     have q22 := Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨2, 0, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
     have q23 := @Cash.Proof.aLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) rfl
     have q24 := Cash.L.assemble _ _ _ _ _ _ q20 q21 (@Cash.Proof.hpos ℝ q7 (⟨16, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) q22 q23
     have q25 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
     have q26 := Cash.Proof.left0 _ _ _ _ _ q25 (@Cash.Proof.azl ℝ q7 q9)
     have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
     have q28 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 0⟩) rfl)
     have q29 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q7 (⟨32, 0, 0⟩) rfl) q27 q28
     have q30 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q31 := @Cash.Proof.cLeaf ℝ q7 q8 (⟨0, 1, 31⟩) (⟨1, 0, 31⟩) rfl
     have q32 := Cash.Proof.both _ _ _ _ _ _ _ q30 q31 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q33 := @Cash.Proof.cLeaf ℝ q7 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q34 := Cash.Proof.both _ _ _ _ _ _ _ q25 q33 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q35 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
     have q36 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q7 32) q35
     have q37 := @Cash.Proof.ajs ℝ q7 q9 (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
     have q38 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 p) q36 q37
     have q39 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q38 hp
     have q40 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
     have q41 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 31⟩) (⟨0, 1, 31⟩) (@Cash.Proof.epsR ℝ q7 q8) rfl
     have q42 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 31⟩ q8)
     have q43 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 31⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q40 q41 q42) (Cash.L.negD _ _ 5 q34 (Cash.L.packD _ _ q39))
     have q44 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
     have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 31⟩) (⟨32, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q8) rfl
     have q46 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps) q9
     have q47 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q7 (⟨32, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q44 q45 q46) (Cash.L.negD _ _ _ q32 q43)
     have q48 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 5, 0⟩) (⟨5, 0, 0⟩) rfl
     have q49 := Cash.Proof.left1 _ _ _ _ _ q48 (@Cash.Proof.azr ℝ q7 q11)
     let q50 := Cash.Proof.node q11 (Cash.Proof.leaf ⟨0, 5, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q52 := fun (q17 : Cash.L.D q9 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q9) q24 q26 q49 _ _ _ _ q17 q29 q47 (@Cash.L.topD ℝ q7 q50) (@Eq.refl Bool true)
     have q53 := @Cash.Proof.cLeaf ℝ q7 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q54 := @Cash.Proof.cLeaf ℝ q7 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q55 := Cash.Proof.both _ _ _ _ _ _ _ q53 q54 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q56 := Cash.Proof.both _ _ _ _ _ _ _ q30 q55 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q58 := fun (q6 : Cash.L.D q14 1) => Cash.L.tangentWeak _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q9) q16 (@Cash.Proof.left1 ℝ _ _ _ q11 q9 _ (@Cash.Proof.left0 ℝ _ _ q9 q11 _ q9 (@Cash.Proof.cLeaf ℝ _ q10 _ _ rfl)
       (@Cash.Proof.azl ℝ q7 q9)) (@Cash.Proof.aj ℝ _ _ q9)) (Cash.L.refute _ _ q52) (Cash.L.negD _ _ _ q56 q6)
     have q59 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q10) q9)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q56 (Cash.L.refute _ _ q58))
     have q60 := @Cash.Proof.hpos ℝ q7 (⟨100000000, 0, 69314718⟩) rfl
     have q61 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q62 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
     have q63 := Cash.L.log2Upper _ _ q21 (Cash.Proof.left1 _ _ _ _ _ q61 q62)
     have q64 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
     have q65 := @Cash.Proof.epsR ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
     have q66 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q65 rfl
     have q67 := Cash.Proof.mulL _ _ _ _ _ _ q64 q66 (@Cash.Proof.aj ℝ _ _ _)
     have q68 := Cash.L.posScaleD _ _ _ 1 q60 q67 (Cash.L.packD _ _ q63)
     have q69 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
       ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q68
     have q70 := @Cash.Proof.hpos ℝ q7 (⟨9504720146866896573647, 0, 2499999999999⟩) rfl
     have q71 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨9504720146866896573647, 0, 2499999999999⟩) (⟨9504720146866896573647, 0, 2499999999999⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
     have q72 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨9504720146866896573647, 0, 2499999999999⟩) (⟨0, 137124124341713, 24999⟩) q65 rfl
     have q73 := Cash.Proof.mulL _ _ _ _ _ _ q71 q72 (@Cash.Proof.aj ℝ _ _ _)
     let q75 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨100, 0, 0⟩ q8)) 1 Cash.Proof.eps
     let q76 := Cash.Proof.leaf ⟨0, 1, 0⟩ q75
     let q77 := Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q76
     let q78 := Cash.Proof.node (Cash.Proof.node q11 q77) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨25, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q79 := @Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨100, 0, 0⟩ q8)
     have q80 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q8) rfl
     have q81 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨25, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q82 := @Cash.Proof.cLeaf ℝ q7 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q83 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q84 := Cash.Proof.leaf ⟨1, 0, 0⟩ q75
     have q85 := Cash.Proof.left0 _ _ _ _ _ q83 (@Cash.Proof.azl ℝ q7 q84)
     have q86 := Cash.Proof.both _ _ _ _ _ _ _ q82 q85 (@Cash.Proof.azl ℝ q7 q84)
     have q87 := Cash.Proof.both _ _ _ _ _ _ _ q86 q81 (@Cash.Proof.azr ℝ q7 q84)
     have q88 := @Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨25, 0, 0⟩ Cash.Proof.eps)
     have q89 := Cash.Proof.mLeaf _ _ _ (⟨25, 0, 0⟩) (⟨4, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
     have q90 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
     have q91 := @Cash.Proof.aLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q92 := Cash.L.assemble _ _ _ _ _ _ q21 q21 (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) q90 q91
     have q93 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨25, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
       ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q94 := Cash.L.assemble _ _ _ _ _ _ q88 q92 (@Cash.Proof.hpos ℝ q7 (⟨25, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q7 (⟨4, 0, 0⟩) rfl) q89 q93
     have q95 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q11
     have q96 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q11 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg
       (Cash.Proof.leaf ⟨25, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q97 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q94 (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q9) q79 q80 (Cash.Proof.left0 _ _ _ _ _ q95 q96) q87
     have q98 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q8) rfl
     have q99 := @Cash.L.weaken ℝ _ q9 1 3 rfl (Cash.L.refute _ _ q52)
     have q100 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨100, 0, 0⟩) rfl) q98 q99
     have q101 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨25, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q102 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q103 := @Cash.Proof.cLeaf ℝ q7 q75 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q104 := Cash.Proof.both _ _ _ _ _ _ _ q102 q103 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q105 := Cash.Proof.both _ _ _ _ _ _ _ q53 q104 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q106 := Cash.Proof.both _ _ _ _ _ _ _ q105 q101 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q108 := fun (q74 : Cash.L.D q78 3) => Cash.L.orClash _ _ _ _ q97 q100 (Cash.L.negD _ _ _ q106 q74)
     have q109 := @Cash.L.unpackD ℝ q7 q78 Cash.Proof.Kind.eq (Cash.L.refute _ _ q108)
     have q111 := @Cash.L.topD ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
     have q112 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨32, 0, 0⟩) rfl) q27 q111
     let q113 := Cash.Proof.leaf ⟨3, 0, 0⟩ q8
     let q114 := Cash.Proof.node q11 q113
     have q115 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 96, 0⟩ Cash.Proof.eps) q114
     have q116 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q11 q113) q115
     let q117 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 96, 0⟩ Cash.Proof.eps) q114
     have q118 := Cash.Proof.left0 _ _ _ _ _ q116 (@Cash.Proof.aj ℝ q7 q117 q77)
     have q119 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q117 q77) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨25, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     let q120 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 31⟩ q8)
     have q121 := @Cash.L.unpackD ℝ q7 q120 Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q32 q43)
     have q122 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨96, 0, 0⟩) (⟨0, 96, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
     have q123 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 31⟩) (⟨96, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q8) rfl
     have q124 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 96, 0⟩ Cash.Proof.eps) q113
     have q125 := Cash.Proof.hmul _ _ _ _ _ q121 (@Cash.Proof.hpos ℝ q7 (⟨96, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q122 q123 q124)
     have q126 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q109 q125 (Cash.Proof.left0 _ _ _ _ _ q118 q119)
     have q127 := @Cash.Proof.aLeaf ℝ q7 Cash.Proof.eps (⟨14276044594275116323647, 0, 2499999999999⟩) (⟨0, 96, 0⟩) (⟨14276044354275116323647, 0, 2499999999999⟩) rfl
     have q128 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨14276044354275116323647, 0, 2499999999999⟩ Cash.Proof.eps) q114
     have q129 := @Cash.Proof.aLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 205959784591713, 24999⟩) (⟨2, 0, 0⟩) (⟨0, 205959784541713, 24999⟩) rfl
     have q130 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 205959784541713, 24999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q76
     let q131 := Cash.Proof.node (Cash.Proof.leaf ⟨14276044354275116323647, 0, 2499999999999⟩ Cash.Proof.eps) q114
     let q132 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 205959784541713, 24999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q76
     have q133 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q127 q128) (Cash.Proof.right0 _ _ _ _ _ q129 q130) (@Cash.Proof.aj ℝ q7 q131 q132)
     have q134 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q131 q132) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨25, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q135 := @Cash.Proof.hpos ℝ q7 (⟨14276044594275116323647, 0, 2499999999999⟩) rfl
     have q136 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨14276044594275116323647, 0, 2499999999999⟩) (⟨14276044594275116323647, 0, 2499999999999⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
     have q137 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨14276044594275116323647, 0, 2499999999999⟩) (⟨0, 205959784591713, 24999⟩) q65 rfl
     have q138 := Cash.Proof.mulL _ _ _ _ _ _ q136 q137 (@Cash.Proof.aj ℝ _ _ _)
     have q139 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q69 q135 q138) q126 (Cash.Proof.right0 _ _ _ _ _ q133 q134)
     have q140 := @Cash.Proof.epsL ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨25, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
     have q141 := Cash.Proof.mLeaf _ _ _ (⟨50000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨50000, 0, 0⟩) q140 rfl
     have q142 := @Cash.Proof.epsL ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
     have q143 := Cash.Proof.mLeaf _ _ _ (⟨232193, 0, 0⟩) (⟨1, 0, 0⟩) (⟨232193, 0, 0⟩) q142 rfl
     have q144 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨25, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000, 0⟩) (⟨50000, 0, 0⟩) rfl
     have q145 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨232193, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q146 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q88 q21 (@Cash.Proof.hpos ℝ q7 (⟨25, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) q141 q143 (Cash.Proof.left1 _ _ _ _ _ q144 q145) (@Eq.refl Bool true)
     have q147 := Cash.Proof.mLeaf _ _ _ (⟨232193, 0, 0⟩) (⟨1, 0, 232192⟩) (⟨1, 0, 0⟩) q65 rfl
     have q148 := @Cash.Proof.epsR ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨25, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
     have q149 := Cash.Proof.mLeaf _ _ _ (⟨0, 50000, 0⟩) (⟨1, 0, 232192⟩) (⟨0, 50000, 232192⟩) q148 rfl
     have q150 := Cash.Proof.mulL _ _ _ _ _ _ q147 q149 (@Cash.Proof.aj ℝ _ _ _)
     have q151 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 232192⟩) rfl) q150 (Cash.L.packD _ _ q146)
     have q152 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 50000, 232192⟩ (Cash.Proof.pre (Cash.L.Lg
       (Cash.Proof.leaf ⟨25, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q151
     have q153 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨232193, 0, 49999⟩) (⟨232193, 0, 49999⟩) q65 rfl
     have q154 := Cash.Proof.mLeaf _ _ _ (⟨0, 50000, 232192⟩) (⟨232193, 0, 49999⟩) (⟨0, 1, 0⟩) q148 rfl
     have q155 := Cash.Proof.mulL _ _ _ _ _ _ q153 q154 (@Cash.Proof.aj ℝ _ _ _)
     have q156 := Cash.Proof.hmul _ _ _ _ _ q152 (@Cash.Proof.hpos ℝ q7 (⟨232193, 0, 49999⟩) rfl) q155
     have q157 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 p) q33
     let q158 := Cash.Proof.pre (log (rexp (-p))) 1 Cash.Proof.eps
     have q159 := @Cash.Proof.cLeaf ℝ q7 q158 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q160 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 (log (rexp (-p)))) q159
     let q161 := Cash.Proof.leaf ⟨0, 1, 0⟩ q158
     have q162 := Cash.Proof.normSub _ _ _ _ _ q157 q160 (@Cash.Proof.aj ℝ q7 q12 q161)
     have q163 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q162 (And.right (Cash.L.Rules.exp (-p)))
     have q164 := @Cash.Proof.cLeaf ℝ q7 q158 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q165 := Cash.Proof.both _ _ _ _ _ _ _ q54 q164 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     let q166 := Cash.Proof.leaf ⟨1, 0, 0⟩ q158
     have q167 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q9 q166) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q165 (Cash.L.packD _ _ q163))
     let q169 := Cash.Proof.pre d.eta 1 Cash.Proof.eps
     let q170 := Cash.Proof.leaf ⟨1, 0, 0⟩ q169
     let q171 := Cash.Proof.pre (Cash.L.Lg q170) 1 Cash.Proof.eps
     let q172 := Cash.Proof.leaf ⟨0, 1, 0⟩ q171
     have q173 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q7 Cash.Proof.z))
       (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (-p)))
     let q174 := Cash.Proof.pre (rexp (-p)) 1 Cash.Proof.eps
     have q175 := @Cash.Proof.cLeaf ℝ q7 q174 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q176 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 (rexp (-p))) q175
     have q177 := @Cash.Proof.aj ℝ q7 q170 (Cash.Proof.leaf ⟨0, 1, 0⟩ q174)
     have q178 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 d.eta) q176 q177
     have q179 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q178 hd
     have q180 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q7 (rexp (-p))) (@Cash.Proof.normAtom ℝ q7 (log (rexp (-p))))
     have q181 := @Cash.Proof.cLeaf ℝ q7 q174 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q182 := Cash.Proof.left1 _ _ _ _ _ q181 (@Cash.Proof.azr ℝ q7 q170)
     let q183 := Cash.Proof.leaf ⟨1, 0, 0⟩ q171
     have q184 := Cash.Proof.left0 _ _ _ _ _ q164 (@Cash.Proof.azl ℝ q7 q183)
     have q185 := @Cash.Proof.cLeaf ℝ q7 q171 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q186 := Cash.Proof.both _ _ _ _ _ _ _ q159 q185 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q189 := fun (q168 : Cash.L.D (Cash.Proof.node q166 q172) 1) => have q187 := (@Cash.L.negD ℝ _ (Cash.Proof.node q166 q172) (Cash.Proof.node q161 q183) 1 q186 q168 :);
       (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q170) q180 q182 q184 _ 1 5 2 (@Cash.L.topD ℝ q7 q170) (Cash.L.packD _ _ q173) (Cash.L.packD _ _ q179) q187 (@Eq.refl Bool true) :)
     have q190 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q161 q183) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q186 (Cash.L.refute _ _ q189))
     have q191 := Cash.Proof.hadd _ _ _ _ _ q167 q190 (@Cash.Proof.left1 ℝ _ q9 q166 _ q183 _ (@Cash.Proof.right0 ℝ _ q161 q183 q166 _ q183 q159 (@Cash.Proof.azl ℝ q7 q183)) (@Cash.Proof.aj ℝ _ q9 q183))
     have q192 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q156 q191 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ q9 q183 _ _ _ (@Cash.Proof.aj ℝ _ _ q183) (@Cash.Proof.aj ℝ _ q9 _)) (@Cash.Proof.aj ℝ _ _ _))
     have q194 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
     let q195 := 4 * p
     let q196 := rexp q195
     let q197 : ℝ := Int.cast ⌈q196⌉
     let q198 := max q197 0
     let q199 := Cash.Proof.pre q198 1 q169
     let q200 := Cash.Proof.leaf ⟨1, 0, 7⟩ q199
     let q201 := Cash.Proof.pre (Cash.L.Lg q200) 1 Cash.Proof.eps
     let q202 := Cash.Proof.leaf ⟨1, 0, 0⟩ q201
     let q203 := Cash.Proof.pre q198 1 Cash.Proof.eps
     let q204 := Cash.Proof.leaf ⟨1, 0, 0⟩ q203
     let q205 := Cash.Proof.pre (Cash.L.Lg q204) 1 Cash.Proof.eps
     let q206 := Cash.Proof.leaf ⟨0, 1, 0⟩ q205
     let q207 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 7⟩ q169)) 1 Cash.Proof.eps
     let q208 := Cash.Proof.leaf ⟨0, 1, 0⟩ q207
     let q209 := Cash.Proof.node q202 (Cash.Proof.node q206 q208)
     have q210 := @Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 7⟩ q169)
     have q211 := Cash.Proof.preL q198 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q169)
     have q212 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) q211 rfl
     let q213 := Cash.Proof.leaf ⟨1, 0, 0⟩ q205
     let q214 := Cash.Proof.leaf ⟨1, 0, 0⟩ q207
     have q215 := @Cash.Proof.cLeaf ℝ q7 q205 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q216 := @Cash.Proof.cLeaf ℝ q7 q207 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q217 := Cash.Proof.both _ _ _ _ _ _ _ q215 q216 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q218 := @Cash.Proof.left1 ℝ _ q202 (Cash.Proof.node q206 q208) (Cash.Proof.node q213 q214) Cash.Proof.z q202 q217 (@Cash.Proof.azr ℝ q7 q202)
     have q219 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q204) q210 (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q200) q212 (@Cash.Proof.aj ℝ q7 q213 q214) q218
     have q220 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) (@Cash.Proof.epsR ℝ q7 q199) rfl
     let q222 := Cash.Proof.leaf ⟨1, 0, 0⟩ q199
     have q223 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q211 rfl
     let q226 := Cash.Proof.pre q197 1 Cash.Proof.eps
     let q227 := Cash.Proof.leaf ⟨1, 0, 0⟩ q226
     have q228 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q196 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q196) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q7 Cash.Proof.z))
       (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp q195))
     let q229 := Cash.Proof.pre q196 1 Cash.Proof.eps
     have q230 := @Cash.Proof.cLeaf ℝ q7 q229 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q231 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q196) q230
     have q232 := @Cash.Proof.ajs ℝ q7 q227 (Cash.Proof.leaf ⟨0, 1, 0⟩ q229)
     have q233 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q197) q231 q232
     have q234 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q233 (And.left (Cash.Rules.realCeil q196))
     have q235 := @Cash.Proof.cLeaf ℝ q7 q229 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q236 := @Cash.Proof.cLeaf ℝ q7 q226 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q237 := Cash.Proof.both _ _ _ _ _ _ _ q235 q236 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q238 := @Cash.Proof.cLeaf ℝ q7 q226 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q239 := Cash.Proof.both _ _ _ _ _ _ _ q230 q238 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q240 := Cash.L.negD _ _ 6 q239 (Cash.L.negD _ _ 5 q237 (Cash.L.packD _ _ q234))
     have q241 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q7 q196) (@Cash.Proof.normAtom ℝ q7 (log q196))
     have q242 := Cash.Proof.left0 _ _ _ _ _ q235 (@Cash.Proof.azl ℝ q7 q227)
     let q243 := Cash.Proof.pre (log q196) 1 Cash.Proof.eps
     have q244 := @Cash.Proof.cLeaf ℝ q7 q243 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q245 := Cash.Proof.pre (Cash.L.Lg q227) 1 Cash.Proof.eps
     let q246 := Cash.Proof.leaf ⟨1, 0, 0⟩ q245
     have q247 := Cash.Proof.left0 _ _ _ _ _ q244 (@Cash.Proof.azl ℝ q7 q246)
     have q248 := @Cash.Proof.cLeaf ℝ q7 q243 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q249 := @Cash.Proof.cLeaf ℝ q7 q245 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q250 := Cash.Proof.both _ _ _ _ _ _ _ q248 q249 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     let q251 := Cash.Proof.leaf ⟨1, 0, 0⟩ q243
     let q252 := Cash.Proof.leaf ⟨0, 1, 0⟩ q245
     let q253 := Cash.Proof.node q251 q252
     have q255 := fun (q225 : Cash.L.D q227 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q227) q241 q242 q247 _ 1 5 7 q225 (Cash.L.packD _ _ q228) q240 (Cash.L.negD _ _ _ q250
       (@Cash.L.topD ℝ q7 q253)) (@Eq.refl Bool true)
     have q256 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q198 q197 q204 _ _ (@Cash.Proof.normAtom ℝ _ q198) (@Cash.Proof.normNeg ℝ _ q197 q227 _ (@Cash.Proof.normAtom ℝ q7 q197) q236)
       (@Cash.Proof.aj ℝ _ q204 _)) (And.left (@Cash.Rules.max_rule ℝ q7 q197 0))
     have q257 := @Cash.Proof.cLeaf ℝ q7 q203 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q258 := @Cash.Proof.both ℝ _ q204 (Cash.Proof.leaf ⟨0, 1, 0⟩ q226) (Cash.Proof.leaf ⟨0, 1, 0⟩ q203) q227 Cash.Proof.z Cash.Proof.z Cash.Proof.z q257 q238 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q259 := @Cash.Proof.cLeaf ℝ q7 q203 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q260 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q203) q227 q204 Cash.Proof.z q227 q259 (@Cash.Proof.azl ℝ q7 q227)
     have q261 := Cash.Proof.left0 _ _ _ _ _ q215 (@Cash.Proof.azl ℝ q7 q246)
     have q262 := @Cash.Proof.cLeaf ℝ q7 q205 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q263 := Cash.Proof.both _ _ _ _ _ _ _ q262 q249 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     let q264 := Cash.Proof.node q213 q252
     have q266 := fun (q224 : Cash.L.D q204 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q227) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q204) q260 q261 _ _ 6 7 (Cash.L.refute _ _ q255) q224
       (Cash.L.negD _ _ 5 q258 (Cash.L.packD _ _ q256)) (Cash.L.negD _ _ _ q263 (@Cash.L.topD ℝ q7 q264)) (@Eq.refl Bool true)
     have q269 := fun (q267 : Cash.L.D q170 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q170) q180 q182 q184 _ 1 5 7 q267 (Cash.L.packD _ _ q173) (Cash.L.packD _ _ q179)
       (@Cash.L.negD ℝ _ _ _ 7 q186 (@Cash.L.topD ℝ _ _)) rfl
     have q271 := fun (q221 : Cash.L.D q222 6) => Cash.L.Product.conflict _ _ _ q223 _ _ _ (Cash.L.refute _ _ q266) (Cash.L.refute _ _ q269) q221 (@Eq.refl Bool true)
     have q272 := @Cash.L.weaken ℝ _ q222 1 3 rfl (Cash.L.refute _ _ q271)
     have q273 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 7⟩) rfl) q220 q272
     have q274 := fun (q193 : Cash.L.D q209 3) => Cash.L.orClash _ _ _ _ q219 q273 q193
     have q275 := @Cash.L.unpackD ℝ q7 q209 Cash.Proof.Kind.eq (Cash.L.refute _ _ q274)
     let q277 := Cash.Proof.leaf ⟨3200, 0, 0⟩ q8
     let q278 := Cash.Proof.pre (Cash.L.Lg q277) 1 Cash.Proof.eps
     let q279 := Cash.Proof.leaf ⟨0, 1, 0⟩ q278
     have q280 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3200, 0, 0⟩) (⟨3200, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q8) rfl
     have q281 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨3200, 0, 0⟩) rfl) q280 (@Cash.L.topD ℝ q7 q9)
     have q282 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 7⟩) rfl) q220 (Cash.L.refute _ _ q271)
     have q283 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q7 100) (@Cash.Proof.normAtom ℝ q7 p) q80
     have q284 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨100, 0, 0⟩) (⟨3200, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q8) rfl
     have q285 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q7 32) q283 q284
     have q286 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
     have q287 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q7 8) q286
     have q288 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) (@Cash.Proof.epsR ℝ q7 q169) rfl
     have q289 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 d.eta) q287 q288
     have q290 := Eq.trans (@Cash.Rules.div_rule ℝ q7 d.eta 8) q289
     have q291 := Cash.Proof.normMul _ _ _ _ _ (@Eq.trans ℝ _ _ q204 (@Cash.Rules.realNCeil q196) (@Eq.trans ℝ _ q198 q204 (@Cash.Rules.castIntToNat ℝ _ _) (@Cash.Proof.normAtom ℝ _ q198))) q290 q212
     have q292 := @Cash.Proof.cLeaf ℝ q7 q199 (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) rfl
     have q293 := Cash.Proof.normSub _ _ _ _ _ q285 (Cash.Proof.normNeg q5 _ _ q291 q292) (@Cash.Proof.aj ℝ _ q277 _)
     have q295 := Cash.Proof.mLeaf _ _ _ (⟨3200, 0, 0⟩) (⟨1, 0, 3199⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q8) rfl
     have q296 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 7⟩) (⟨1, 0, 3199⟩) (⟨0, 1, 25599⟩) (@Cash.Proof.epsR ℝ q7 q199) rfl
     have q297 := Cash.Proof.mulL _ _ _ _ _ _ q295 q296 (@Cash.Proof.aj ℝ _ q9 _)
     have q299 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 25599⟩) (⟨3200, 0, 0⟩) (⟨0, 1, 7⟩) (@Cash.Proof.epsR ℝ q7 q199) rfl
     have q300 := Cash.Proof.mulL _ _ _ _ _ _ q280 q299 (@Cash.Proof.aj ℝ _ q277 _)
     have q302 := @Cash.Proof.cLeaf ℝ q7 q199 (⟨0, 1, 7⟩) (⟨1, 0, 7⟩) rfl
     have q303 := Cash.Proof.left1 _ _ _ _ _ q302 (@Cash.Proof.azr ℝ q7 q277)
     have q304 := @Cash.Proof.cLeaf ℝ q7 q201 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q305 := Cash.Proof.leaf ⟨1, 0, 0⟩ q278
     have q306 := Cash.Proof.left0 _ _ _ _ _ q304 (@Cash.Proof.azl ℝ q7 q305)
     have q307 := @Cash.Proof.cLeaf ℝ q7 q201 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q308 := @Cash.Proof.cLeaf ℝ q7 q278 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q309 := Cash.Proof.both _ _ _ _ _ _ _ q307 q308 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q315 := @Cash.Proof.aLeaf ℝ q7 q8 (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) rfl
     have q316 := @Cash.Proof.aj ℝ q7 q11 (Cash.Proof.leaf ⟨4, 0, 0⟩ q8)
     let q317 := Cash.Proof.node q11 (Cash.Proof.leaf ⟨4, 0, 0⟩ q8)
     have q318 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨14276044354275116323647, 0, 2499999999999⟩ Cash.Proof.eps) q317
     have q319 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q315 q316) q318
     have q320 := @Cash.Proof.aLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 205959784541713, 24999⟩) (⟨232193, 0, 49999⟩) (⟨0, 411919568851233, 49999⟩) rfl
     let q321 := Cash.Proof.node q76 q183
     have q322 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 411919568851233, 49999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q321
     have q323 := Cash.Proof.both _ _ _ _ _ _ _ q320 (@Cash.Proof.aj ℝ q7 q76 q183) q322
     let q324 := Cash.Proof.node (Cash.Proof.leaf ⟨14276044354275116323647, 0, 2499999999999⟩ Cash.Proof.eps) q317
     let q325 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 411919568851233, 49999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q321
     have q326 := Cash.Proof.both _ _ _ _ _ _ _ q319 q323 (@Cash.Proof.aj ℝ q7 q324 q325)
     have q327 := @Cash.Proof.right1 ℝ _ q206 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨25, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
       ⟨25, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) Cash.Proof.z q206 q101 (@Cash.Proof.azr ℝ q7 q206)
     let q328 := Cash.Proof.node q305 q208
     have q329 := Cash.Proof.right0 _ _ _ _ _ q327 (@Cash.Proof.aj ℝ q7 q206 q328)
     have q330 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q324 q325) (Cash.Proof.node q206 q328)
     have q334 := And.right (And.right (@Cash.Rules.max_rule ℝ q7 q197 0))
     have q342 := fun (q339 : q198 = 0) => have q340 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ q198 _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.normNeg ℝ _ q198 q204 _ (@Cash.Proof.normAtom ℝ _ q198) q257)
       (@Cash.Proof.azl ℝ _ _)) q339 :); have q341 := (Cash.L.intersect _ 4 3 (Cash.L.packD _ _ q340) (@Cash.L.negD ℝ _ q204 _ 3 q257 (@Cash.L.weaken ℝ _ q204 1 3 (@Eq.refl Bool true) (Cash.L.refute _ _ q266))) :); (Cash.L.botD _ q341 :)
     have q343 := fun (q333 : Cash.L.D (Cash.Proof.node q204 (Cash.Proof.leaf ⟨0, 1, 0⟩ q226)) 3) => have q338 := (fun (q335 : q198 = q197) => have q336 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _
       (@Cash.Proof.normSub ℝ _ q197 q198 q227 _ _ (@Cash.Proof.normAtom ℝ q7 q197) (@Cash.Proof.normNeg ℝ _ q198 q204 _ (@Cash.Proof.normAtom ℝ _ q198) q257) (@Cash.Proof.ajs ℝ _ q227 _)) q335 :); have q337 := (Cash.L.intersect _ 4 3
       (Cash.L.packD _ _ q336) (@Cash.L.negD ℝ _ _ _ 3 q258 q333) :); (Cash.L.botD _ q337 :) :); (Or.elim q334 q338 q342 :)
     have q345 := fun (q332 : Cash.L.D q264 3) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q227) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q204) q260 q261 _ _ 4 3 (@Cash.L.topD ℝ q7 q227)
       (@Cash.L.topD ℝ q7 q204) (Cash.L.negD _ _ _ q258 (Cash.L.refute _ _ q343)) (@Cash.L.negD ℝ _ q264 _ 3 q263 q332) rfl
     have q346 := @Cash.L.unpackD ℝ q7 q264 Cash.Proof.Kind.eq (Cash.L.refute _ _ q345)
     have q347 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q8) rfl
     have q348 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q7 4) (@Cash.Proof.normAtom ℝ q7 p) q347
     have q349 := Cash.Proof.normSub _ _ _ _ _ q348 (@Cash.Proof.normNeg ℝ _ _ q251 _ (@Cash.Proof.normAtom ℝ q7 (log q196)) q248) (@Cash.Proof.aj ℝ _ _ _)
     have q350 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q349 (And.right (Cash.L.Rules.exp q195))
     have q351 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q8) rfl
     have q352 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR ℝ q7 q243) rfl
     have q353 := Cash.Proof.mulL _ _ _ _ _ _ q351 q352 (@Cash.Proof.aj ℝ _ q9 _)
     have q354 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 3⟩) rfl) q353 (Cash.L.packD _ _ q350)
     have q355 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q9 (Cash.Proof.leaf ⟨0, 1, 3⟩ q243)) Cash.Proof.Kind.eq q354
     have q356 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q7 q8) rfl
     have q357 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 3⟩) (⟨0, 4, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q243) rfl
     let q358 := Cash.Proof.leaf ⟨0, 4, 0⟩ q8
     have q359 := Cash.Proof.mulL _ _ _ _ _ _ q356 q357 (@Cash.Proof.aj ℝ q7 q358 q251)
     have q360 := @Cash.Proof.hpos ℝ q7 (⟨50000000, 0, 34657358⟩) rfl
     have q361 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
     have q362 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q363 := Cash.L.log2Lower _ _ q21 (Cash.Proof.left0 _ _ _ _ _ q361 q362)
     have q364 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q365 := Cash.Proof.both _ _ _ _ _ _ _ q361 q364 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q366 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
     have q367 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q65 rfl
     have q368 := Cash.Proof.mulL _ _ _ _ _ _ q366 q367 (@Cash.Proof.aj ℝ _ _ _)
     have q369 := Cash.L.posScaleD _ _ _ 2 q360 q368 (Cash.L.negD _ _ 1 q365 (Cash.L.packD _ _ q363))
     have q370 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
     have q371 := Cash.Proof.both _ _ _ _ _ _ _ q30 q370 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q372 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
       ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q371 q369)
     have q373 := @Cash.Proof.hpos ℝ q7 (⟨14276044354275116323647, 0, 2499999999999⟩) rfl
     have q374 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨14276044354275116323647, 0, 2499999999999⟩) (⟨0, 14276044354275116323647, 2499999999999⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
     have q375 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨14276044354275116323647, 0, 2499999999999⟩) (⟨411919568201233, 0, 49999⟩) q65 rfl
     have q376 := Cash.Proof.mulL _ _ _ _ _ _ q374 q375 (@Cash.Proof.aj ℝ _ _ _)
     have q377 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q355 q359) (Cash.Proof.hmul _ _ _ _ _ q372 q373 q376) (@Cash.Proof.left0 ℝ _ q358 q251 _ _ _ (@Cash.Proof.right0 ℝ _ _ _ q358 _ _
       (@Cash.Proof.ajs ℝ _ q358 _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ q251))
     have q378 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q346 q377 (@Cash.Proof.right1 ℝ _ _ q251 q264 _ _ (@Cash.Proof.left0 ℝ _ q213 q252 q251 _ _ (@Cash.Proof.aj ℝ _ q213 q251) (@Cash.Proof.aj ℝ _ _ q252)) (@Cash.Proof.aj ℝ _ _ _))
     let q380 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 4⟩ q75)) (Cash.Proof.leaf ⟨0, 1, 4⟩ q278)
     have q381 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨3200, 0, 0⟩) rfl) q280 q99
     have q382 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 4⟩) (⟨5, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q278) rfl
     have q383 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨5, 0, 0⟩) (⟨0, 5, 0⟩) q65 rfl
     have q384 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 4⟩) (⟨5, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q75) rfl
     have q385 := Cash.Proof.mulL _ _ _ _ _ _ q383 q384 (@Cash.Proof.aj ℝ _ _ q76)
     have q386 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 5, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q76) q305
     have q387 := @Cash.Proof.cLeaf ℝ q7 q278 (⟨0, 1, 4⟩) (⟨1, 0, 4⟩) rfl
     have q388 := @Cash.Proof.cLeaf ℝ q7 q75 (⟨1, 0, 4⟩) (⟨0, 1, 4⟩) rfl
     have q389 := Cash.Proof.both _ _ _ _ _ _ _ q364 q388 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q390 := Cash.Proof.both _ _ _ _ _ _ _ q389 q387 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q393 := fun (q379 : Cash.L.D q380 3) => have q391 := (Cash.L.posScaleD _ _ _ 3 (@Cash.Proof.hpos ℝ q7 (⟨5, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q385 q382 q386) (Cash.L.negD _ _ _ q390 q379) :);
       (Cash.L.orClash _ _ _ _ (@Cash.L.prodLinked ℝ _ _ _ _ q277 _ q84 q305 _ _ q24 q79 (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q277) q284 (@Cash.Proof.aj ℝ _ _ q84) (@Cash.Proof.left0 ℝ _ _ q305 _ _ q305
          (@Cash.Proof.both ℝ _ _ q76 _ q84 _ _ _ q48 q103 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) (@Cash.Proof.azl ℝ q7 q305))) q381 q391 :)
     have q394 := @Cash.L.unpackD ℝ q7 q380 Cash.Proof.Kind.eq (Cash.L.refute _ _ q393)
     have q395 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 4⟩) (⟨5, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q278) rfl
     have q396 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) q65 rfl
     have q397 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 4⟩) (⟨5, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q75) rfl
     have q398 := Cash.Proof.mulL _ _ _ _ _ _ q396 q397 (@Cash.Proof.aj ℝ _ _ q84)
     have q399 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨5, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q84) q279
     have q400 := Cash.Proof.heqMul _ _ _ q394 (Cash.Proof.mulL _ _ _ _ _ _ q398 q395 q399)
     have q403 := fun (q401 : Cash.L.D q253 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q227) q241 q242 q247 _ 1 5 2 (@Cash.L.topD ℝ q7 q227) (Cash.L.packD _ _ q228) q240
       (@Cash.L.negD ℝ _ q253 _ 1 q250 q401) rfl
     let q404 := Cash.Proof.leaf ⟨0, 1, 0⟩ q243
     have q405 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q404 q246) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q250 (Cash.L.refute _ _ q403))
     have q406 := Cash.Proof.hadd _ _ _ _ _ q400 q405 (@Cash.Proof.left1 ℝ _ _ q279 _ _ _ (@Cash.Proof.right1 ℝ _ q404 q246 q279 _ _ (@Cash.Proof.aj ℝ _ q279 q246) (@Cash.Proof.aj ℝ _ q404 _)) (@Cash.Proof.aj ℝ _ _ _))
     let q408 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 2⟩ q171)) (Cash.Proof.leaf ⟨1, 0, 2⟩ q207)
     have q409 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 7⟩) (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
     have q410 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
     have q411 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
     have q412 := @Cash.Proof.aLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
     have q413 := Cash.L.assemble _ _ _ _ _ _ q92 q21 (@Cash.Proof.hpos ℝ q7 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) q411 q412
     have q414 := Cash.L.ratio _ _ _ _ _ _ (@Cash.L.linkOne ℝ q7 Cash.L.Rules.realLaw) q413 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 7⟩) rfl) (@Cash.Proof.hpos ℝ q7 (⟨8, 0, 0⟩) rfl) q409 q410
     have q415 := @Cash.Proof.ajs ℝ q7 q183 (Cash.Proof.leaf ⟨0, 3, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q416 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
     have q417 := Cash.Proof.both _ _ _ _ _ _ _ q416 q185 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q418 := Cash.Proof.left0 _ _ _ _ _ q417 (@Cash.Proof.azl ℝ q7 q214)
     have q419 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q170) q414 q210 q288 q415 q418
     have q420 := @Cash.L.weaken ℝ _ q170 1 3 rfl (Cash.L.refute _ _ q269)
     have q421 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 7⟩) rfl) q288 q420
     have q422 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 2⟩) (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q207) rfl
     have q423 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) q65 rfl
     have q424 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 2⟩) (⟨3, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q171) rfl
     have q425 := Cash.Proof.mulL _ _ _ _ _ _ q423 q424 (@Cash.Proof.aj ℝ _ _ q172)
     have q426 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨3, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q172) q214
     have q428 := fun (q407 : Cash.L.D q408 3) => have q427 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨3, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q425 q422 q426) q407 :); (Cash.L.orClash _ _ _ _ q419 q421 q427 :)
     have q429 := @Cash.L.unpackD ℝ q7 q408 Cash.Proof.Kind.eq (Cash.L.refute _ _ q428)
     have q430 := Cash.Proof.heqMul _ _ _ q429 (Cash.Proof.mulL _ _ _ _ _ _ q425 q422 q426)
     have q431 := @Cash.Proof.aLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨5, 0, 0⟩) (⟨3, 0, 0⟩) (⟨8, 0, 0⟩) rfl
     let q432 := Cash.Proof.node q84 q172
     have q433 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨8, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q432
     have q434 := Cash.Proof.both _ _ _ _ _ _ _ q431 (@Cash.Proof.aj ℝ q7 q84 q172) q433
     let q435 := Cash.Proof.node q279 q246
     let q436 := Cash.Proof.node q435 q214
     have q437 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q435 q214) (@Cash.Proof.aj ℝ q7 q404 q436)
     have q438 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨8, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q432) (Cash.Proof.node q404 q436)
     have q439 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q406 q430 (Cash.Proof.both _ _ _ _ _ _ _ q434 q437 q438)
     have q440 := @Cash.Proof.left1 ℝ _ q213 q251 q404 Cash.Proof.z q213 q248 (@Cash.Proof.azr ℝ q7 q213)
     have q441 := @Cash.Proof.right1 ℝ _ q279 q246 q252 Cash.Proof.z q279 q249 (@Cash.Proof.azr ℝ q7 q279)
     let q442 := Cash.Proof.node q279 q214
     have q443 := @Cash.Proof.right0 ℝ _ q435 q214 q252 q279 q442 q441 (@Cash.Proof.aj ℝ q7 q279 q214)
     have q444 := Cash.Proof.both _ _ _ _ _ _ _ q440 q443 (@Cash.Proof.aj ℝ q7 q213 q442)
     have q445 := @Cash.Proof.aLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨411919568201233, 0, 49999⟩) (⟨8, 0, 0⟩) (⟨411919568601233, 0, 49999⟩) rfl
     have q446 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨411919568601233, 0, 49999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q432
     let q447 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 14276044354275116323647, 2499999999999⟩ Cash.Proof.eps) q358
     let q448 := Cash.Proof.node (Cash.Proof.leaf ⟨411919568601233, 0, 49999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q432
     have q449 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q445 q446) (@Cash.Proof.aj ℝ q7 q447 q448)
     let q450 := Cash.Proof.node q213 q442
     have q451 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q447 q448) q450
     have q452 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q378 q439 (Cash.Proof.both _ _ _ _ _ _ _ q449 q444 q451)
     have q453 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨14276044354275116323647, 0, 2499999999999⟩) (⟨0, 14276044354275116323647, 2499999999999⟩) rfl
     have q454 := @Cash.Proof.cLeaf ℝ q7 q8 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
     have q455 := Cash.Proof.left1 _ _ _ _ _ q454 (@Cash.Proof.azr ℝ q7 q11)
     have q456 := Cash.Proof.both _ _ _ _ _ _ _ q453 q455 (@Cash.Proof.azl ℝ q7 q11)
     have q457 := @Cash.Proof.aLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 411919568851233, 49999⟩) (⟨411919568601233, 0, 49999⟩) (⟨0, 5, 0⟩) rfl
     have q458 := @Cash.Proof.cLeaf ℝ q7 q171 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q459 := Cash.Proof.both _ _ _ _ _ _ _ q103 q458 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q460 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨0, 5, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q461 := @Cash.Proof.aj ℝ q7 q11 (Cash.Proof.leaf ⟨0, 5, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q462 := Cash.Proof.both _ _ _ _ _ _ _ q456 (Cash.Proof.both _ _ _ _ _ _ _ q457 q459 q460) q461
     have q463 := @Cash.Proof.cLeaf ℝ q7 q278 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q464 := Cash.Proof.both _ _ _ _ _ _ _ q463 q216 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q465 := @Cash.Proof.both ℝ _ q206 q328 q213 q442 Cash.Proof.z Cash.Proof.z Cash.Proof.z q215 q464 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q466 := @Cash.Proof.both ℝ _ (Cash.Proof.node q324 q325) (Cash.Proof.node q206 q328) (Cash.Proof.node q447 q448) q450 q50 Cash.Proof.z q50 q462 q465 (@Cash.Proof.azr ℝ q7 q50)
     have q471 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨64, 0, 0⟩) (⟨0, 64, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
     have q472 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 31⟩) (⟨64, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q8) rfl
     let q473 := Cash.Proof.leaf ⟨2, 0, 0⟩ q8
     have q474 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 64, 0⟩ Cash.Proof.eps) q473
     let q476 := Cash.Proof.node q11 q473
     have q477 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 64, 0⟩ Cash.Proof.eps) q476
     have q478 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q11 q473) q477
     let q479 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 64, 0⟩ Cash.Proof.eps) q476
     have q480 := Cash.Proof.left0 _ _ _ _ _ q478 (@Cash.Proof.aj ℝ q7 q479 q77)
     have q481 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q479 q77) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨25, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q483 := @Cash.Proof.aLeaf ℝ q7 Cash.Proof.eps (⟨9504720146866896573647, 0, 2499999999999⟩) (⟨0, 64, 0⟩) (⟨9504719986866896573647, 0, 2499999999999⟩) rfl
     have q484 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨9504719986866896573647, 0, 2499999999999⟩ Cash.Proof.eps) q476
     have q485 := @Cash.Proof.aLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 137124124341713, 24999⟩) (⟨2, 0, 0⟩) (⟨0, 137124124291713, 24999⟩) rfl
     have q486 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 137124124291713, 24999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q76
     let q487 := Cash.Proof.node (Cash.Proof.leaf ⟨9504719986866896573647, 0, 2499999999999⟩ Cash.Proof.eps) q476
     let q488 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 137124124291713, 24999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q76
     have q489 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q483 q484) (Cash.Proof.right0 _ _ _ _ _ q485 q486) (@Cash.Proof.aj ℝ q7 q487 q488)
     have q490 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q487 q488) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨25, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q492 := @Cash.Proof.aLeaf ℝ q7 q8 (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
     have q493 := Cash.Proof.left1 _ _ _ _ _ q492 (@Cash.Proof.aj ℝ q7 q11 q113)
     have q494 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨9504719986866896573647, 0, 2499999999999⟩ Cash.Proof.eps) q114
     have q495 := @Cash.Proof.aLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 137124124291713, 24999⟩) (⟨232193, 0, 49999⟩) (⟨0, 274248248351233, 49999⟩) rfl
     have q496 := Cash.Proof.both _ _ _ _ _ _ _ q495 (@Cash.Proof.aj ℝ q7 q76 q183) (@Cash.Proof.aj ℝ _ _ q321)
     have q497 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨9504719986866896573647, 0, 2499999999999⟩ Cash.Proof.eps) q114) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 274248248351233, 49999⟩ (Cash.Proof.pre (Cash.L.Lg
       (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q321)
     have q498 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q493 q494) q496 q497
     have q499 := Cash.Proof.both _ _ _ _ _ _ _ q498 q329 (@Cash.Proof.aj ℝ _ _ _)
     have q501 := @Cash.Proof.hpos ℝ q7 (⟨9504719984366896573647, 0, 2499999999999⟩) rfl
     have q502 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨9504719984366896573647, 0, 2499999999999⟩) (⟨0, 9504719984366896573647, 2499999999999⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
     have q503 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨9504719984366896573647, 0, 2499999999999⟩) (⟨274248247951233, 0, 49999⟩) q65 rfl
     have q504 := Cash.Proof.mulL _ _ _ _ _ _ q502 q503 (@Cash.Proof.aj ℝ _ _ _)
     have q505 := @Cash.Proof.ajs ℝ q7 q358 (Cash.Proof.leaf ⟨0, 9504719984366896573647, 2499999999999⟩ Cash.Proof.eps)
     let q506 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 9504719984366896573647, 2499999999999⟩ Cash.Proof.eps) q358
     have q507 := @Cash.Proof.aj ℝ q7 q506 (Cash.Proof.leaf ⟨274248247951233, 0, 49999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q508 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q506 (Cash.Proof.leaf ⟨274248247951233, 0, 49999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q251
     have q509 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q505 q507) q508
     have q510 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q355 q359) (Cash.Proof.hmul _ _ _ _ _ q372 q501 q504) q509
     have q511 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q346 q510 (@Cash.Proof.right1 ℝ _ _ q251 q264 _ _ (@Cash.Proof.left0 ℝ _ q213 q252 q251 _ _ (@Cash.Proof.aj ℝ _ q213 q251) (@Cash.Proof.aj ℝ _ _ q252)) (@Cash.Proof.aj ℝ _ _ _))
     have q512 := @Cash.Proof.aLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨274248247951233, 0, 49999⟩) (⟨8, 0, 0⟩) (⟨274248248351233, 0, 49999⟩) rfl
     have q513 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨274248248351233, 0, 49999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q432
     let q514 := Cash.Proof.node (Cash.Proof.leaf ⟨274248248351233, 0, 49999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q432
     have q515 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q512 q513) (@Cash.Proof.aj ℝ q7 q506 q514)
     have q516 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q506 q514) q450
     have q517 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q511 q439 (Cash.Proof.both _ _ _ _ _ _ _ q515 q444 q516)
     have q518 := @Cash.Proof.aLeaf ℝ q7 Cash.Proof.eps (⟨9504719986866896573647, 0, 2499999999999⟩) (⟨0, 9504719984366896573647, 2499999999999⟩) (⟨1, 0, 0⟩) rfl
     have q519 := @Cash.Proof.aLeaf ℝ q7 q8 (⟨3, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 1, 0⟩) rfl
     have q520 := Cash.Proof.left1 _ _ _ _ _ q519 (@Cash.Proof.aj ℝ q7 q11 q12)
     have q521 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q13
     have q522 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨9504719986866896573647, 0, 2499999999999⟩ Cash.Proof.eps) q114 (Cash.Proof.leaf ⟨0, 9504719984366896573647, 2499999999999⟩ Cash.Proof.eps) q358 (Cash.Proof.leaf
       ⟨1, 0, 0⟩ Cash.Proof.eps) q13 q14 q518 q520 q521
     have q523 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 274248248351233, 49999⟩) (⟨274248248351233, 0, 49999⟩) rfl
     have q524 := Cash.Proof.both _ _ _ _ _ _ _ q523 q459 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q525 := Cash.Proof.both _ _ _ _ _ _ _ q522 q524 (@Cash.Proof.azr ℝ q7 q14)
     have q526 := Cash.Proof.both _ _ _ _ _ _ _ q525 q465 (@Cash.Proof.azr ℝ q7 q14)
     have q529 := fun (q1 : ¬32 * (100 * p) < q5) => have q294 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q293 (Cash.Proof.negLT _ _ _ q1) :); have q298 := (Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 3199⟩) rfl) q297
       (Cash.L.packD _ _ q294) :); have q301 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨3200, 0, 0⟩) rfl) q300 q298 :); have q311 := (fun (q276 : Cash.L.D (Cash.Proof.node q202 q279) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _
       (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q277) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q200) q303 q306 _ _ _ 2 q281 q282 q301 (Cash.L.negD _ _ _ q309 q276) (@Eq.refl Bool true) :); have q312 := (@Cash.L.unpackD ℝ q7
       (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q201) q305) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q309 (Cash.L.refute _ _ q311)) :); have q313 := (Cash.Proof.hadd _ _ _ _ _ q275 q312 (@Cash.Proof.both ℝ _ q202 _ _ q305 _ _ _ q307
       (@Cash.Proof.left1 ℝ _ q206 q208 q305 _ _ (@Cash.Proof.ajs ℝ _ q208 q305) (@Cash.Proof.aj ℝ _ q206 _)) (@Cash.Proof.azl ℝ _ _)) :); have q314 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q192 q313
       (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ q206 _ _ _ _ (@Cash.Proof.ajs ℝ _ _ q206) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
       have q331 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q139 q314 (Cash.Proof.both _ _ _ _ _ _ _ q326 q329 q330) :); have q467 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q331 q452 q466 :);
       have q469 := (fun (q110 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 31⟩ q8)) 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _
       (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q9) q24 q26 q49 _ _ _ 1 (Cash.L.refute _ _ q52) q112 (@Cash.L.posScaleD ℝ _ _ _ _ 6 (@Cash.Proof.hpos ℝ q7 (⟨32, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q44 q45 q46)
       (@Cash.L.negD ℝ _ _ _ 5 q32 q110)) (Cash.L.packD _ Cash.Proof.Kind.gt q467) rfl :); have q470 := (@Cash.L.unpackD ℝ q7 q120 Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q32 (Cash.L.refute _ _ q469)) :);
       have q475 := (Cash.Proof.hmul _ _ _ _ _ q470 (@Cash.Proof.hpos ℝ q7 (⟨64, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q471 q472 q474) :); have q482 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q109 q475
       (Cash.Proof.left0 _ _ _ _ _ q480 q481) :); have q491 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q69 q70 q73) q482 (Cash.Proof.right0 _ _ _ _ _ q489 q490) :);
       have q500 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q491 q314 q499 :); have q527 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q500 q517 q526 :);
       have q528 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q59 q527 (@Cash.Proof.both ℝ _ _ _ _ q13 _ _ _ q15 (@Cash.Proof.both ℝ _ _ q9 q11 q12 _ _ _ q82 q33 (@Cash.Proof.azl ℝ q7 Cash.Proof.z))
       (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) :); (Cash.Proof.hfalse q528 :)
     exact Classical.byContradiction q529)
  constructor <;> apply exp_lt_exp.mpr <;> (first
                                            | (set_option backward.isDefEq.respectTransparency false in
                                               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 30)
                                               have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                               let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                               have q5 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                               have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q4 32) q5
                                               have q7 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre p 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                               have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 p) q6 q7
                                               have q9 := @Cash.Proof.certify _ q4 Cash.Proof.Kind.ge _ _ _ q8 hp
                                               have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                               have q11 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨32, 0, 0⟩) rfl) q10
                                               have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
                                               have q13 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                               have q14 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q4 8) q13
                                               have q15 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre d.eta 1 Cash.Proof.eps)
                                               have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) q15 rfl
                                               have q17 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 d.eta) q14 q16
                                               have q18 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre d.eta 1 Cash.Proof.eps)
                                               have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) (Cash.Proof.preL (Nat.cast (n p)) _ _ _ 1 q18) rfl
                                               have q20 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast (n p))) (Eq.trans (@Cash.Rules.div_rule ℝ q4 d.eta 8) q17) q19
                                               have q21 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre p 1 Cash.Proof.eps)
                                               have q22 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) q21 rfl
                                               have q23 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 100) (@Cash.Proof.normAtom ℝ q4 p) q22
                                               have q24 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨100, 0, 0⟩) (⟨3200, 0, 0⟩) q21 rfl
                                               have q25 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 32) q23 q24
                                               have q26 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre p 1 Cash.Proof.eps) (⟨3200, 0, 0⟩) (⟨0, 3200, 0⟩) rfl
                                               have q27 := Cash.Proof.normSub _ _ _ _ _ q20 (Cash.Proof.normNeg _ _ _ q25 q26) (@Cash.Proof.aj ℝ _ _ _)
                                               have q28 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q27 h
                                               have q29 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre p 1 Cash.Proof.eps)
                                               have q30 := Cash.Proof.mLeaf _ _ _ (⟨0, 3200, 0⟩) (⟨1, 0, 3135⟩) (⟨0, 50, 48⟩) q29 rfl
                                               have q31 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (Nat.cast (n p)) 1 (Cash.Proof.pre d.eta 1 Cash.Proof.eps))
                                               have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 7⟩) (⟨1, 0, 3135⟩) (⟨1, 0, 25087⟩) q31 (@Eq.refl Bool true)
                                               have q33 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 25087⟩ (Cash.Proof.pre (Nat.cast (n p)) 1 (Cash.Proof.pre d.eta 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 50, 48⟩
                                                 (Cash.Proof.pre p 1 Cash.Proof.eps))
                                               have q34 := Cash.Proof.hmul _ _ _ _ _ q28 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 3135⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q32 q30 q33)
                                               have q35 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q11 q34 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                               have q36 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Nat.cast (n p)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q37 := Cash.Proof.normNeg _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.castIntNat ℝ _ _) (@Cash.Proof.normAtom ℝ q4 (Nat.cast (n p)))) q36
                                               have q38 := Eq.trans (@Cash.Rules.castIntNeg ℝ q4 (Nat.cast (n p))) q37
                                               have q39 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q4 8) q13
                                               have q40 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 d.eta) q39 q16
                                               have q41 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) (Cash.Proof.preL (Nat.cast (n p)) _ _ _ 1 q18) rfl
                                               have q42 := Cash.Proof.normMul _ _ _ _ _ q38 (Eq.trans (@Cash.Rules.div_rule ℝ q4 d.eta 8) q40) q41
                                               have q43 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q21 rfl
                                               have q44 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 2) (@Cash.Proof.normAtom ℝ q4 p) q43
                                               have q45 := Cash.Proof.mLeaf _ _ _ (⟨0, 32, 0⟩) (⟨2, 0, 0⟩) (⟨0, 64, 0⟩) q21 rfl
                                               have q46 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre p 1 Cash.Proof.eps) (⟨0, 64, 0⟩) (⟨64, 0, 0⟩) rfl
                                               have q47 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normMul _ _ _ _ _ q6 q44 q45) q46
                                               have q48 := Cash.Proof.normSub _ _ _ _ _ q42 q47 (@Cash.Proof.aj ℝ _ _ _)
                                               have q50 := Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨1, 0, 3135⟩) (⟨1, 0, 48⟩) q29 rfl
                                               have q51 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 7⟩) (⟨1, 0, 3135⟩) (⟨0, 1, 25087⟩) q31 rfl
                                               have q52 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 25087⟩ (Cash.Proof.pre (Nat.cast (n p)) 1 (Cash.Proof.pre d.eta 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 48⟩
                                                 (Cash.Proof.pre p 1 Cash.Proof.eps))
                                               have q54 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre p 1 Cash.Proof.eps) (⟨0, 50, 48⟩) (⟨1, 0, 48⟩) (⟨0, 1, 0⟩) rfl
                                               have q55 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨32, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre p 1 Cash.Proof.eps))
                                               have q56 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨32, 0, 0⟩ Cash.Proof.eps)
                                               have q57 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Nat.cast (n p)) 1 (Cash.Proof.pre d.eta 1 Cash.Proof.eps)) (⟨1, 0, 25087⟩) (⟨0, 1, 25087⟩) rfl
                                               have q58 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q57 q56) q54 q55
                                               have q60 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                               have q61 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre p 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q62 := Cash.Proof.both _ _ _ _ _ _ _ q60 q61 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                               have q64 := fun (q1 : ¬Int.cast (-Nat.cast (n p)) * (d.eta / 8) < -32 * (2 * p)) => have q49 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q48 (@Cash.Proof.negLT ℝ _ _ _ q1) :);
                                                 have q53 := (Cash.Proof.hmul _ _ _ _ _ q49 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 3135⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q51 q50 q52) :);
                                                 have q59 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q35 q53 q58 :); have q63 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q9 q59 q62 :); (Cash.Proof.hfalse q63 :)
                                               exact Classical.byContradiction q64)
                                            | (set_option backward.isDefEq.respectTransparency false in
                                               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 30)
                                               have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
                                               have q6 := fun (q1 : ¬32 * (100 * p) < Int.cast (Nat.cast (n p)) * (d.eta / 8)) => have q4 : ((Nat.cast (n p) * (d.eta / 8)) : ℝ) ≤ (32 * (100 * p)) := ((by exact_mod_cast (not_lt.mp q1)) :);
                                                 (lt_irrefl _ (by linear_combination q4 + h : (0 : ℝ) < 0) :)
                                               exact Classical.byContradiction q6))

private lemma makeRange (hp : 32 ≤ p) (hd : exp (-p) ≤ d.eta)
    (hx : Integer (32*(2*p)) x) (l : Line) :
    G.Get (90*p) (fun U =>
      ∃ f : ℤ → G.Signal, (∀ k, Integer (65*(100*p)) (f k)) ∧
        ∀ w ∈ U, w.Slope l (exp (-32*(2*p))) x →
          d.Range (n p) l (w.e x) (fun k => w.e (f k))) := by
  have hn : 0 < n p := by unfold n; positivity
  have hg : 1 ≤ 100*p := by (set_option backward.isDefEq.respectTransparency false in
                             have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
                             have q5 := fun (q1 : ¬1 ≤ 100 * p) => have q3 : ((100 * p) : ℝ) < 1 := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination q3 + 100 * hp : (0 : ℝ) < 0) :)
                             exact Classical.byContradiction q5)
  have hx' : Integer (100*p) x := hx.mono (by (set_option backward.isDefEq.respectTransparency false in
                                               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 30)
                                               have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                               have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
                                               have q7 := fun (q1 : ¬32 * (2 * p) ≤ 100 * p) => have q5 : ((100 * p) : ℝ) < (32 * (2 * p)) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination hg + (25 / 9) * q5 : (0 : ℝ) < 0) :)
                                               exact Classical.byContradiction q7))
  refine ((G.bin hg hx' l d.g d.g_mono.monotone (-(n p:ℤ)) (n p) (by omega)
    (by (set_option backward.isDefEq.respectTransparency false in
         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
         let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
         have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 3)
         let q6 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (rexp (5 * p))) 1 Cash.Proof.eps)
         let q7 : ℝ := Cash.Proof.pre (Nat.cast (n p)) 1 Cash.Proof.eps
         let q8 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ q7)) 1 Cash.Proof.eps
         let q9 := Cash.Proof.leaf ⟨0, 1, 0⟩ q8
         let q10 := Cash.Proof.node q6 q9
         have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q7) rfl
         have q13 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl)
         have q14 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
         have q15 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNatZero ℝ q4) (@Cash.Proof.normOne ℝ q4) q14
         have q16 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q17 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast 0) Cash.Proof.eps) _ _ q15 q16
         have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast (n p))) q17 (@Cash.Proof.ajs ℝ _ _ _)
         have q19 := @Cash.Proof.sendGap ℝ q4 ℕ (Cash.embeddingNat ℝ) 0 (n p) rfl hn
         have q20 := Cash.L.packD _ _ (Cash.Proof.certify _ _ _ _ q18 q19)
         have q21 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have q22 := @Cash.Proof.cLeaf ℝ q4 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q23 := Cash.Proof.both _ _ _ _ _ _ _ q21 q22 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
         have q24 := @Cash.Proof.cLeaf ℝ q4 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have q25 := Cash.Proof.both _ _ _ _ _ _ _ q16 q24 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
         have q26 := Cash.L.negD _ _ 6 q25 (Cash.L.negD _ _ 5 q23 q20)
         have q28 := fun (q12 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q7) 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkOne ℝ q4 Cash.L.Rules.realLaw) (@Cash.Proof.left0 ℝ _ _ _ _ _ _
           (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q12 q13 q26 (@Cash.L.topD ℝ _ _) rfl
         have q29 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q11 (Cash.L.refute _ _ q28)
         have q30 := @Cash.Proof.cLeaf ℝ q4 q7 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
         have q31 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normNat ℝ _ 2) (@Cash.Proof.normAtom ℝ q4 (Nat.cast (n p))) (@Cash.Proof.mLeaf ℝ _ _ q7 q7 _ _ _ (@Cash.Proof.epsL ℝ _ q7) rfl)) q30
         have q32 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp (5 * p))) q31 (@Cash.Proof.aj ℝ _ _ _)
         have q33 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q32 (count hp)
         have q34 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (rexp (5 * p)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q35 := @Cash.Proof.cLeaf ℝ q4 q7 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
         have q36 := Cash.Proof.both _ _ _ _ _ _ _ q34 q35 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
         have q37 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ q7)
         have q38 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp (5 * p))) (@Cash.Proof.normAtom ℝ q4 (log (rexp (5 * p))))
         have q39 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (rexp (5 * p)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have q40 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨2, 0, 0⟩ q7)
         have q41 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (log (rexp (5 * p))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have q42 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8)
         have q43 := @Cash.L.topD ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp (5 * p)) 1 Cash.Proof.eps))
         have q44 := @Cash.Proof.cLeaf ℝ q4 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have q45 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (log (rexp (5 * p))) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q46 := Cash.Proof.both _ _ _ _ _ _ _ q45 q44 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
         have q48 := fun (q3 : Cash.L.D q10 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q37 q38 (Cash.Proof.left0 _ _ _ _ _ q39 q40) (Cash.Proof.left0 _ _ _ _ _ q41 q42) _ _ 6 1 q29 q43 (Cash.L.negD _ _ 5 q36 (Cash.L.packD _ _ q33))
           (Cash.L.negD _ _ _ q46 q3) (@Eq.refl Bool true)
         have q49 := @Cash.L.unpackD ℝ q4 q10 Cash.Proof.Kind.ge (Cash.L.refute _ _ q48)
         have q50 := @Cash.Proof.hpos ℝ q4 (⟨100000000, 0, 69314718⟩) rfl
         have q51 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
         have q52 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have q53 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
         have q54 := Cash.L.log2Upper _ _ q51 (Cash.Proof.left1 _ _ _ _ _ q52 q53)
         have q55 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
         have q56 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
         have q57 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q56 rfl
         have q58 := Cash.Proof.mulL _ _ _ _ _ _ q55 q57 (@Cash.Proof.aj ℝ _ _ _)
         have q59 := Cash.L.posScaleD _ _ _ 1 q50 q58 (Cash.L.packD _ _ q54)
         have q60 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
           ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q59
         have q61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨210716745760, 0, 0⟩) (⟨210716745760, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
         have q62 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨210716745760, 0, 0⟩) (⟨0, 304000000000, 0⟩) q56 rfl
         have q63 := Cash.Proof.mulL _ _ _ _ _ _ q61 q62 (@Cash.Proof.aj ℝ _ _ _)
         have q64 := Cash.Proof.hmul _ _ _ _ _ q60 (@Cash.Proof.hpos ℝ q4 (⟨210716745760, 0, 0⟩) rfl) q63
         have q65 := @Cash.Proof.hpos ℝ q4 (⟨50000000, 0, 34657358⟩) rfl
         have q66 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
         have q67 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
         have q68 := Cash.L.log2Lower _ _ q51 (Cash.Proof.left0 _ _ _ _ _ q66 q67)
         have q69 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q70 := Cash.Proof.both _ _ _ _ _ _ _ q66 q69 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
         have q71 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
         have q72 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q56 rfl
         have q73 := Cash.Proof.mulL _ _ _ _ _ _ q71 q72 (@Cash.Proof.aj ℝ _ _ _)
         have q74 := Cash.L.posScaleD _ _ _ 2 q65 q73 (Cash.L.negD _ _ 1 q70 (Cash.L.packD _ _ q68))
         have q75 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
         have q76 := Cash.Proof.both _ _ _ _ _ _ _ q16 q75 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
         have q77 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
           ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q76 q74)
         have q78 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨210716742720, 0, 0⟩) (⟨0, 210716742720, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
         have q79 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨210716742720, 0, 0⟩) (⟨304000000000, 0, 0⟩) q56 rfl
         have q80 := Cash.Proof.mulL _ _ _ _ _ _ q78 q79 (@Cash.Proof.aj ℝ _ _ _)
         have q81 := Cash.Proof.hmul _ _ _ _ _ q77 (@Cash.Proof.hpos ℝ q4 (⟨210716742720, 0, 0⟩) rfl) q80
         let q83 := Cash.Proof.pre (log (rexp (100 * p))) 1 Cash.Proof.eps
         let q84 := Cash.Proof.leaf ⟨1, 0, 0⟩ q83
         have q85 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q4 Cash.Proof.z))
           (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (100 * p)))
         have q86 := Eq.trans (@Cash.Rules.castIntNeg ℝ q4 (Nat.cast (n p))) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.castIntNat ℝ _ _) (@Cash.Proof.normAtom ℝ q4 (Nat.cast (n p)))) q22)
         have q87 := @Cash.Proof.aLeaf ℝ q4 q7 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
         have q88 := Cash.Proof.normSub _ _ _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.castIntNat ℝ _ _) (@Cash.Proof.normAtom ℝ q4 (Nat.cast (n p)))) (Cash.Proof.normNeg _ _ _ q86 q24) q87
         have q89 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (rexp (100 * p)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q90 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp (100 * p))) q89
         have q91 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨2, 0, 0⟩ q7) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (rexp (100 * p)) 1 Cash.Proof.eps))
         have q93 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q7) rfl
         have q94 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (rexp (100 * p)) 1 Cash.Proof.eps)
         have q95 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) q94 rfl
         have q96 := Cash.Proof.mulL _ _ _ _ _ _ q93 q95 (@Cash.Proof.aj ℝ _ _ _)
         have q98 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) q94 rfl
         have q100 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp (100 * p))) (@Cash.Proof.normAtom ℝ q4 (log (rexp (100 * p))))
         have q101 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (rexp (100 * p)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have q102 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨2, 0, 0⟩ q7)
         have q103 := @Cash.Proof.cLeaf ℝ q4 q83 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have q104 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q11 (@Cash.L.topD ℝ _ _)
         have q105 := @Cash.Proof.cLeaf ℝ q4 q83 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q106 := Cash.Proof.both _ _ _ _ _ _ _ q105 q44 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
         have q111 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨210716745760, 0, 0⟩) (⟨0, 210716742720, 0⟩) (⟨3040, 0, 0⟩) rfl
         have q112 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 304000000000, 0⟩) (⟨304000000000, 0, 0⟩) rfl
         have q113 := @Cash.Proof.azl ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q83) (Cash.Proof.leaf ⟨1, 0, 0⟩ q8))
         have q114 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨3040, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q83) (Cash.Proof.leaf ⟨1, 0, 0⟩ q8))
         have q115 := Cash.Proof.both _ _ _ _ _ _ _ q111 (Cash.Proof.right0 _ _ _ _ _ q112 q113) q114
         let q117 := Cash.Proof.pre p 1 Cash.Proof.eps
         have q118 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q117) rfl
         have q119 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 5) (@Cash.Proof.normAtom ℝ q4 p) q118
         have q120 := Cash.Proof.normSub _ _ _ _ _ q119 (@Cash.Proof.normNeg ℝ _ _ q6 _ (@Cash.Proof.normAtom ℝ q4 (log (rexp (5 * p)))) q45) (@Cash.Proof.ajs ℝ _ _ _)
         have q121 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q120 (And.right (Cash.L.Rules.exp (5 * p)))
         have q122 := @Cash.Proof.cLeaf ℝ q4 q117 (⟨5, 0, 0⟩) (⟨0, 5, 0⟩) rfl
         have q123 := Cash.Proof.both _ _ _ _ _ _ _ q41 q122 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
         have q124 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node q6 (Cash.Proof.leaf ⟨0, 5, 0⟩ q117)) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q123 (Cash.L.packD _ _ q121))
         have q125 := Cash.Proof.mLeaf _ _ _ (⟨0, 5, 0⟩) (⟨0, 1, 0⟩) (⟨5, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q117) rfl
         have q126 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (log (rexp (5 * p))) 1 Cash.Proof.eps)
         have q127 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q126 (@Eq.refl Bool true)
         have q128 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (rexp (5 * p))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨5, 0, 0⟩ q117)
         have q129 := Cash.Proof.heqMul _ _ _ q124 (Cash.Proof.mulL _ _ _ _ _ _ q127 q125 q128)
         have q130 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q117) rfl
         have q131 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 100) (@Cash.Proof.normAtom ℝ q4 p) q130
         have q132 := Cash.Proof.normSub _ _ _ _ _ q131 (@Cash.Proof.normNeg ℝ _ _ q84 _ (@Cash.Proof.normAtom ℝ q4 (log (rexp (100 * p)))) q105) (@Cash.Proof.ajs ℝ _ _ _)
         have q133 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q132 (And.right (Cash.L.Rules.exp (100 * p)))
         have q134 := @Cash.Proof.cLeaf ℝ q4 q117 (⟨100, 0, 0⟩) (⟨0, 100, 0⟩) rfl
         have q135 := Cash.Proof.both _ _ _ _ _ _ _ q103 q134 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
         have q136 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node q84 (Cash.Proof.leaf ⟨0, 100, 0⟩ q117)) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q135 (Cash.L.packD _ _ q133))
         have q137 := @Cash.Proof.cLeaf ℝ q4 q117 (⟨0, 1, 31⟩) (⟨1, 0, 31⟩) rfl
         have q138 := Cash.Proof.both _ _ _ _ _ _ _ q16 q137 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
         have q139 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
         have q140 := @Cash.Proof.cLeaf ℝ q4 q117 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q141 := Cash.Proof.both _ _ _ _ _ _ _ q139 q140 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
         have q142 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
         have q143 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q4 32) q142
         have q144 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q117) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
         have q145 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 p) q143 q144
         have q146 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q145 hp
         have q147 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
         have q148 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 31⟩) (⟨0, 1, 31⟩) (@Cash.Proof.epsR ℝ q4 q117) rfl
         have q149 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 31⟩ q117)
         have q150 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 31⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q147 q148 q149) (Cash.L.negD _ _ 5 q141 (Cash.L.packD _ _ q146))
         have q151 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 31⟩ q117)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q138 q150)
         have q152 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3040, 0, 0⟩) (⟨0, 3040, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
         have q153 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 31⟩) (⟨3040, 0, 0⟩) (⟨95, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q117) rfl
         have q154 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 3040, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨95, 0, 0⟩ q117)
         have q155 := Cash.Proof.hmul _ _ _ _ _ q151 (@Cash.Proof.hpos ℝ q4 (⟨3040, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q152 q153 q154)
         have q156 := @Cash.Proof.aLeaf ℝ q4 q117 (⟨0, 100, 0⟩) (⟨95, 0, 0⟩) (⟨0, 5, 0⟩) rfl
         have q157 := @Cash.Proof.aj ℝ q4 q84 (Cash.Proof.leaf ⟨0, 5, 0⟩ q117)
         have q158 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 3040, 0⟩ Cash.Proof.eps) (Cash.Proof.node q84 (Cash.Proof.leaf ⟨0, 5, 0⟩ q117))
         have q159 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q156 q157) q158
         have q160 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q136 q155 q159
         have q161 := Cash.Proof.right1 _ _ _ _ _ q122 (@Cash.Proof.azr ℝ q4 q84)
         have q162 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (rexp (5 * p))) 1 Cash.Proof.eps)) q84
         have q163 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 3040, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (rexp (5 * p))) 1 Cash.Proof.eps)) q84)
         have q164 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q161 q162) q163
         have q165 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q129 q160 q164
         have q168 := fun (q1 : ¬Int.cast (Nat.cast (n p)) - Int.cast (-Nat.cast (n p)) ≤ rexp (100 * p)) => have q92 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q88 q90 q91)
           (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q97 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) q96 (Cash.L.packD _ _ q92) :); have q99 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl)
           (Cash.Proof.mulL _ _ _ _ _ _ q11 q98 q91) q97 :); have q108 := (fun (q82 : Cash.L.D (Cash.Proof.node q84 q9) 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q37 q100 (Cash.Proof.left1 _ _ _ _ _ q101 q102)
           (Cash.Proof.left0 _ _ _ _ _ q103 q42) _ 1 _ 6 q104 (Cash.L.packD _ _ q85) q99 (Cash.L.negD _ _ _ q106 q82) (@Eq.refl Bool true) :); have q109 := (@Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q83)
           (Cash.Proof.leaf ⟨1, 0, 0⟩ q8)) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q106 (Cash.L.refute _ _ q108)) :); have q110 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q81 q109 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _)
           (@Cash.Proof.aj ℝ _ _ _)) :); have q116 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q64 q110 q115 :); have q166 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q116 q165
           (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.right1 ℝ _ _ q84 _ _ _ (Cash.Proof.left0 _ _ _ _ _ q103 q42) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.azl ℝ _ _)) :);
           have q167 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q49 q166 q46 :); (Cash.Proof.hfalse q167 :)
         exact Classical.byContradiction q168))).both (Game.Live.compact (G := G) hg hx' (-l))
      (by (set_option backward.isDefEq.respectTransparency false in
           have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 88)
           have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
           have q6 := fun (q1 : ¬90 * p + 1 ≤ 100 * p) => have q4 : ((100 * p) : ℝ) < (90 * p + 1) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination hp + (3199 / 90) * q4 + (319 / 90) * hg : (0 : ℝ) < 0) :)
           exact Classical.byContradiction q6)) (by (set_option backward.isDefEq.respectTransparency false in
                                                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 88)
                                                     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
                                                     have q6 := fun (q1 : ¬90 * p + 1 ≤ 100 * p) => have q4 : ((100 * p) : ℝ) < (90 * p + 1) := ((not_le.mp q1) :);
                                                       (lt_irrefl _ (by linear_combination hp + (3199 / 90) * q4 + (319 / 90) * hg : (0 : ℝ) < 0) :)
                                                     exact Classical.byContradiction q6))).map ?_
  rintro U ⟨⟨f,sum,off,size,box⟩,up⟩
  refine ⟨f,size,fun w hw low =>
    ⟨fun _ => w.pos _,fun _ => w.root _,?_,?_,?_⟩⟩
  · exact box w hw _ _ (reach hp hd).1 (by rw [neg_neg]; exact (reach hp hd).2)
      low (up w hw)
  · exact fun k hk => by rw [off k hk,map_zero]
  · rw [← map_sum]; exact congrArg _ sum

private lemma calls (hp : 32 ≤ p)
    (u v : Bool) {f g : ℤ → G.Signal}
    (hf : ∀ k, Integer (65*(100*p)) (f k))
    (hg : ∀ k, Integer (65*(100*p)) (g k))
    (d : Knife) :
    G.Get (1000*p) (fun U =>
      ∀ k ∈ board (n p), ∀ j ∈ board (n p),
        ∃ z, Integer (32*(20000*p)) z ∧
          ∀ w ∈ U, w.Take (line u v) (d.threshold k j) (f k * g j) z) :=
  Game.Get.batchOn (fun k _ => Game.Get.batchOn (fun j _ =>
    G.take_int (show 1 ≤ 20000*p by (set_option backward.isDefEq.respectTransparency false in
                                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 19998)
                                     have q5 := fun (q1 : ¬1 ≤ 20000 * p) => have q3 : ((20000 * p) : ℝ) < 1 := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination q3 + 20000 * hp : (0 : ℝ) < 0) :)
                                     exact Classical.byContradiction q5)) (((hf k).mul (hg j)).mono (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 63)
                                                                                                         have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
                                                                                                         have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 19998)
                                                                                                         have q7 := fun (q1 : ¬65 * (100 * p) + 65 * (100 * p) ≤ 20000 * p) =>
                                                                                                           have q5 : ((20000 * p) : ℝ) < (65 * (100 * p) + 65 * (100 * p)) := ((not_le.mp q1) :);
                                                                                                           (lt_irrefl _ (by linear_combination hp + (1 / 7000) * q5 : (0 : ℝ) < 0) :)
                                                                                                         exact Classical.byContradiction q7))) _ _)
    (2000*p) (by (set_option backward.isDefEq.respectTransparency false in
                  let q2 : ℝ := Nat.cast (Finset.card (board (n p)))
                  have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 19998)
                  have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1998)
                  let q5 := 20000 * p - 2000 * p
                  let q6 := rexp q5
                  let q8 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                  have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 3)
                  let q10 := rexp (5 * p)
                  let q11 := Cash.Proof.pre (log q10) 1 Cash.Proof.eps
                  let q12 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
                  let q13 := Cash.Proof.pre q2 1 Cash.Proof.eps
                  let q14 := Cash.Proof.leaf ⟨1, 0, 0⟩ q13
                  let q15 := Cash.Proof.pre (Cash.L.Lg q14) 1 Cash.Proof.eps
                  let q16 := Cash.Proof.node q12 (Cash.Proof.leaf ⟨0, 1, 0⟩ q15)
                  have q18 := @And.left (0 < q6) (log q6 = q5) (Cash.L.Rules.exp q5)
                  have q19 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q6 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q6) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
                    (@Cash.Proof.azr ℝ _ _)) q18
                  let q20 := Cash.Proof.pre q6 1 Cash.Proof.eps
                  have q21 := @Cash.Proof.cLeaf ℝ q8 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q6) q21
                  have q23 := @Cash.Proof.aj ℝ q8 q14 (Cash.Proof.leaf ⟨0, 1, 0⟩ q20)
                  have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q2) q22 q23
                  have q26 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q8 q6) (@Cash.Proof.normAtom ℝ _ _)
                  have q27 := @Cash.Proof.cLeaf ℝ q8 q20 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q28 := @Cash.Proof.left1 ℝ _ q14 (Cash.Proof.leaf ⟨0, 1, 0⟩ q20) (Cash.Proof.leaf ⟨1, 0, 0⟩ q20) Cash.Proof.z q14 q27 (@Cash.Proof.azr ℝ q8 q14)
                  let q29 := Cash.Proof.pre (log q6) 1 Cash.Proof.eps
                  have q30 := @Cash.Proof.cLeaf ℝ q8 q29 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  let q31 := Cash.Proof.leaf ⟨1, 0, 0⟩ q15
                  have q32 := Cash.Proof.left1 _ _ _ _ _ q30 (@Cash.Proof.azr ℝ q8 q31)
                  let q33 := Cash.Proof.leaf ⟨0, 1, 0⟩ q29
                  let q34 := Cash.Proof.node q31 q33
                  have q37 := @Cash.Proof.cLeaf ℝ q8 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q38 := @Cash.Proof.normNeg ℝ _ q2 q14 (Cash.Proof.leaf ⟨0, 1, 0⟩ q13) (@Cash.Proof.normAtom ℝ q8 q2) q37
                  let q39 := Cash.Proof.pre q10 1 Cash.Proof.eps
                  let q40 := Cash.Proof.leaf ⟨1, 0, 0⟩ q39
                  have q41 := @Cash.Proof.aj ℝ q8 q40 (Cash.Proof.leaf ⟨0, 1, 0⟩ q13)
                  have q42 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q10) q38 q41
                  have q43 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q42 (card hp)
                  have q44 := @Cash.Proof.cLeaf ℝ q8 q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q45 := @Cash.Proof.cLeaf ℝ q8 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q46 := @Cash.Proof.both ℝ _ q40 (Cash.Proof.leaf ⟨0, 1, 0⟩ q13) (Cash.Proof.leaf ⟨0, 1, 0⟩ q39) q14 Cash.Proof.z Cash.Proof.z Cash.Proof.z q44 q45 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                  have q47 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q8 q10) (@Cash.Proof.normAtom ℝ q8 (log q10))
                  have q48 := @Cash.Proof.cLeaf ℝ q8 q39 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q49 := Cash.Proof.left0 _ _ _ _ _ q48 (@Cash.Proof.azl ℝ q8 q14)
                  have q50 := @Cash.Proof.cLeaf ℝ q8 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  let q51 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
                  have q52 := @Cash.Proof.left0 ℝ _ q51 q31 q12 Cash.Proof.z q31 q50 (@Cash.Proof.azl ℝ q8 q31)
                  have q53 := @Cash.Proof.cLeaf ℝ q8 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q54 := @Cash.Proof.cLeaf ℝ q8 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q55 := @Cash.Proof.both ℝ _ q12 (Cash.Proof.leaf ⟨0, 1, 0⟩ q15) q51 q31 Cash.Proof.z Cash.Proof.z Cash.Proof.z q53 q54 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                  have q59 := @Cash.Proof.hpos ℝ q8 (⟨100000000, 0, 69314718⟩) rfl
                  have q60 := @Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                  have q61 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q62 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                  have q63 := Cash.L.log2Upper _ _ q60 (Cash.Proof.left1 _ _ _ _ _ q61 q62)
                  have q64 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                  have q65 := @Cash.Proof.epsR ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                  have q66 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q65 rfl
                  have q67 := Cash.Proof.mulL _ _ _ _ _ _ q64 q66 (@Cash.Proof.aj ℝ _ _ _)
                  have q68 := Cash.L.posScaleD _ _ _ 1 q59 q67 (Cash.L.packD _ _ q63)
                  have q69 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                    ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q68
                  have q70 := @Cash.Proof.hpos ℝ q8 (⟨39914187788960, 0, 0⟩) rfl
                  have q71 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨39914187788960, 0, 0⟩) (⟨39914187788960, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                  have q72 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨39914187788960, 0, 0⟩) (⟨0, 57584000000000, 0⟩) q65 rfl
                  have q73 := Cash.Proof.mulL _ _ _ _ _ _ q71 q72 (@Cash.Proof.aj ℝ _ _ _)
                  let q74 := Cash.Proof.pre p 1 Cash.Proof.eps
                  have q75 := @Cash.Proof.cLeaf ℝ q8 q74 (⟨5, 0, 0⟩) (⟨0, 5, 0⟩) rfl
                  have q76 := Cash.Proof.both _ _ _ _ _ _ _ q50 q75 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                  have q77 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q74) rfl
                  have q78 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q8 5) (@Cash.Proof.normAtom ℝ q8 p) q77
                  have q79 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 (log q10)) q53
                  have q80 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.leaf ⟨5, 0, 0⟩ q74) q51
                  have q81 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q78 q79 q80) (And.right (Cash.L.Rules.exp (5 * p)))
                  let q82 := Cash.Proof.leaf ⟨0, 5, 0⟩ q74
                  have q83 := @Cash.L.negD ℝ _ (Cash.Proof.node q51 (Cash.Proof.leaf ⟨5, 0, 0⟩ q74)) (Cash.Proof.node q12 q82) 4 q76 (Cash.L.packD _ _ q81)
                  have q84 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q12 q82) Cash.Proof.Kind.eq q83
                  have q85 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q11) (@Eq.refl Bool true)
                  have q86 := Cash.Proof.mLeaf _ _ _ (⟨0, 5, 0⟩) (⟨0, 1, 0⟩) (⟨5, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q74) rfl
                  have q87 := @Cash.Proof.aj ℝ q8 q51 (Cash.Proof.leaf ⟨5, 0, 0⟩ q74)
                  have q88 := @Cash.Proof.mulL ℝ _ q12 q82 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q51 (Cash.Proof.leaf ⟨5, 0, 0⟩ q74) (Cash.Proof.node q51 (Cash.Proof.leaf ⟨5, 0, 0⟩ q74)) q85 q86 q87
                  have q89 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q69 q70 q73) (Cash.Proof.heqMul _ _ _ q84 q88) (@Cash.Proof.both ℝ _ _ _ q51 _ _ _ _ (@Cash.Proof.aj ℝ _ _ q51) (@Cash.Proof.aj ℝ _ _ _)
                    (@Cash.Proof.aj ℝ _ _ _))
                  have q94 := @Cash.Proof.hpos ℝ q8 (⟨50000000, 0, 34657358⟩) rfl
                  have q95 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                  have q96 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                  have q97 := Cash.L.log2Lower _ _ q60 (Cash.Proof.left0 _ _ _ _ _ q95 q96)
                  have q98 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q99 := Cash.Proof.both _ _ _ _ _ _ _ q95 q98 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                  have q100 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                  have q101 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q65 rfl
                  have q102 := Cash.Proof.mulL _ _ _ _ _ _ q100 q101 (@Cash.Proof.aj ℝ _ _ _)
                  have q103 := Cash.L.posScaleD _ _ _ 2 q94 q102 (Cash.L.negD _ _ 1 q99 (Cash.L.packD _ _ q97))
                  have q104 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q105 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                  have q106 := Cash.Proof.both _ _ _ _ _ _ _ q104 q105 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                  have q107 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                    ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q106 q103)
                  have q108 := @Cash.Proof.hpos ℝ q8 (⟨39914187213120, 0, 0⟩) rfl
                  have q109 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨39914187213120, 0, 0⟩) (⟨0, 39914187213120, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                  have q110 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨39914187213120, 0, 0⟩) (⟨57584000000000, 0, 0⟩) q65 rfl
                  have q111 := Cash.Proof.mulL _ _ _ _ _ _ q109 q110 (@Cash.Proof.aj ℝ _ _ _)
                  have q112 := @Cash.Proof.cLeaf ℝ q8 q74 (⟨0, 1, 31⟩) (⟨1, 0, 31⟩) rfl
                  have q113 := Cash.Proof.both _ _ _ _ _ _ _ q104 q112 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                  have q114 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                  have q115 := @Cash.Proof.cLeaf ℝ q8 q74 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q116 := Cash.Proof.both _ _ _ _ _ _ _ q114 q115 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                  have q117 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                  have q118 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q8 32) q117
                  have q119 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q74) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                  have q120 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 p) q118 q119
                  have q121 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q120 hp
                  have q122 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                  have q123 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 31⟩) (⟨0, 1, 31⟩) (@Cash.Proof.epsR ℝ q8 q74) rfl
                  have q124 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 31⟩ q74)
                  have q125 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 31⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q122 q123 q124) (Cash.L.negD _ _ 5 q116 (Cash.L.packD _ _ q121))
                  have q126 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 31⟩ q74)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q113 q125)
                  have q127 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨575840, 0, 0⟩) (⟨0, 575840, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                  have q128 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 31⟩) (⟨575840, 0, 0⟩) (⟨17995, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q74) rfl
                  have q129 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 575840, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨17995, 0, 0⟩ q74)
                  have q130 := Cash.Proof.hmul _ _ _ _ _ q126 (@Cash.Proof.hpos ℝ q8 (⟨575840, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q127 q128 q129)
                  have q131 := Cash.Proof.mLeaf _ _ _ (⟨20000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨20000, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q74) rfl
                  have q132 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q8 20000) (@Cash.Proof.normAtom ℝ q8 p) q131
                  have q133 := Cash.Proof.mLeaf _ _ _ (⟨2000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2000, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q74) rfl
                  have q134 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q8 2000) (@Cash.Proof.normAtom ℝ q8 p) q133
                  have q135 := @Cash.Proof.cLeaf ℝ q8 q74 (⟨2000, 0, 0⟩) (⟨0, 2000, 0⟩) rfl
                  have q136 := @Cash.Proof.aLeaf ℝ q8 q74 (⟨20000, 0, 0⟩) (⟨0, 2000, 0⟩) (⟨18000, 0, 0⟩) rfl
                  have q137 := Cash.Proof.normSub _ _ _ _ _ q132 (Cash.Proof.normNeg _ _ _ q134 q135) q136
                  have q138 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨18000, 0, 0⟩ q74) q33
                  have q139 := @Cash.Proof.cLeaf ℝ q8 q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q140 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ _ _) q139
                  have q141 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q137 q140 q138) (And.right (Cash.L.Rules.exp q5))
                  have q142 := Cash.Proof.mLeaf _ _ _ (⟨18000, 0, 0⟩) (⟨1, 0, 17999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q74) rfl
                  have q143 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 17999⟩) (⟨0, 1, 17999⟩) (@Cash.Proof.epsR ℝ q8 q29) rfl
                  have q144 := Cash.Proof.mulL _ _ _ _ _ _ q142 q143 (@Cash.Proof.aj ℝ _ _ _)
                  have q145 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 17999⟩) rfl) q144 (Cash.L.packD _ _ q141)
                  have q146 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q74) (Cash.Proof.leaf ⟨0, 1, 17999⟩ q29)) Cash.Proof.Kind.eq q145
                  have q147 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 18000, 0⟩) (⟨0, 18000, 0⟩) (@Cash.Proof.epsR ℝ q8 q74) rfl
                  have q148 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 17999⟩) (⟨0, 18000, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q29) rfl
                  have q149 := Cash.Proof.mulL _ _ _ _ _ _ q147 q148 (@Cash.Proof.aj ℝ _ _ _)
                  have q150 := @Cash.Proof.aLeaf ℝ q8 q74 (⟨17995, 0, 0⟩) (⟨0, 18000, 0⟩) (⟨0, 5, 0⟩) rfl
                  let q151 := Cash.Proof.leaf ⟨1, 0, 0⟩ q29
                  have q152 := Cash.Proof.right0 _ _ _ _ _ q150 (@Cash.Proof.aj ℝ q8 q82 q151)
                  let q153 := Cash.Proof.node q82 q151
                  have q154 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 575840, 0⟩ Cash.Proof.eps) q153
                  have q155 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q130 (Cash.Proof.heqMul _ _ _ q146 q149) (Cash.Proof.left1 _ _ _ _ _ q152 q154)
                  have q156 := @Cash.Proof.aLeaf ℝ q8 Cash.Proof.eps (⟨0, 39914187213120, 0⟩) (⟨0, 575840, 0⟩) (⟨0, 39914187788960, 0⟩) rfl
                  have q157 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨57584000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q153
                  have q158 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 39914187788960, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨57584000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                    ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q153)
                  have q159 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q107 q108 q111) q155 (Cash.Proof.both _ _ _ _ _ _ _ q156 q157 q158)
                  have q160 := Cash.Proof.right1 _ _ _ _ _ q30 (@Cash.Proof.azr ℝ q8 q82)
                  have q161 := @Cash.Proof.ajs ℝ q8 q31 (Cash.Proof.leaf ⟨57584000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                  let q162 := Cash.Proof.node (Cash.Proof.leaf ⟨57584000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q31
                  have q163 := Cash.Proof.both _ _ _ _ _ _ _ q161 q160 (@Cash.Proof.aj ℝ q8 q162 q82)
                  have q164 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 39914187788960, 0⟩ Cash.Proof.eps) (Cash.Proof.node q162 q82)
                  have q166 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨39914187788960, 0, 0⟩) (⟨0, 39914187788960, 0⟩) rfl
                  have q167 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨39914187788960, 0, 0⟩ Cash.Proof.eps) q51 (Cash.Proof.leaf ⟨0, 39914187788960, 0⟩ Cash.Proof.eps) Cash.Proof.z q51 q166 (@Cash.Proof.azl ℝ q8 q51)
                  have q168 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 57584000000000, 0⟩) (⟨57584000000000, 0, 0⟩) rfl
                  have q169 := Cash.Proof.right0 _ _ _ _ _ q168 (@Cash.Proof.azl ℝ q8 q31)
                  have q170 := Cash.Proof.both _ _ _ _ _ _ _ q169 q75 (@Cash.Proof.azr ℝ q8 q31)
                  have q171 := Cash.Proof.both _ _ _ _ _ _ _ q167 q170 (@Cash.Proof.aj ℝ q8 q51 q31)
                  have q174 := fun (q1 : ¬q2 ≤ q6) => have q25 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q24 (Cash.Proof.negLE _ _ _ q1) :); have q36 := (fun (q17 : Cash.L.D q14 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                    (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q14) q26 q28 q32 _ 1 1 _ q17 (Cash.L.packD _ _ q19) (Cash.L.packD _ _ q25) (@Cash.L.topD ℝ q8 q34) (@Eq.refl Bool true) :); have q57 := (fun (q7 : Cash.L.D q16 2) =>
                    Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q14) q47 q49 q52 _ _ 6 1 (Cash.L.refute _ _ q36) (@Cash.L.topD ℝ q8 q40) (Cash.L.negD _ _ 5 q46 (Cash.L.packD _ _ q43))
                    (Cash.L.negD _ _ _ q55 q7) (@Eq.refl Bool true) :); have q58 := (@Cash.L.unpackD ℝ q8 q16 Cash.Proof.Kind.ge (Cash.L.refute _ _ q57) :); have q92 := (fun (q90 : Cash.L.D q34 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                    (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q14) q26 q28 q32 _ 1 1 _ (@Cash.L.topD ℝ q8 q14) (Cash.L.packD _ _ q19) (Cash.L.packD _ _ q25) q90 rfl :); have q93 := (@Cash.L.unpackD ℝ q8 q34 Cash.Proof.Kind.gt
                    (Cash.L.refute _ _ q92) :); have q165 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q93 q159 (Cash.Proof.right1 _ _ _ _ _ q163 q164) :);
                    have q172 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q89 q165 q171 :); have q173 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q58 q172 q55 :); (Cash.Proof.hfalse q173 :)
                  exact Classical.byContradiction q174)))
    _ (by (set_option backward.isDefEq.respectTransparency false in
           let q2 : ℝ := Nat.cast (Finset.card (board (n p)))
           have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1998)
           have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 998)
           let q5 := 2000 * p - 1000 * p
           let q6 := rexp q5
           let q8 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
           have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 3)
           let q10 := rexp (5 * p)
           let q11 := Cash.Proof.pre (log q10) 1 Cash.Proof.eps
           let q12 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
           let q13 := Cash.Proof.pre q2 1 Cash.Proof.eps
           let q14 := Cash.Proof.leaf ⟨1, 0, 0⟩ q13
           let q15 := Cash.Proof.pre (Cash.L.Lg q14) 1 Cash.Proof.eps
           let q16 := Cash.Proof.node q12 (Cash.Proof.leaf ⟨0, 1, 0⟩ q15)
           have q18 := @And.left (0 < q6) (log q6 = q5) (Cash.L.Rules.exp q5)
           have q19 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q6 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q6) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
             (@Cash.Proof.azr ℝ _ _)) q18
           let q20 := Cash.Proof.pre q6 1 Cash.Proof.eps
           have q21 := @Cash.Proof.cLeaf ℝ q8 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q6) q21
           have q23 := @Cash.Proof.aj ℝ q8 q14 (Cash.Proof.leaf ⟨0, 1, 0⟩ q20)
           have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q2) q22 q23
           have q26 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q8 q6) (@Cash.Proof.normAtom ℝ _ _)
           have q27 := @Cash.Proof.cLeaf ℝ q8 q20 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
           have q28 := @Cash.Proof.left1 ℝ _ q14 (Cash.Proof.leaf ⟨0, 1, 0⟩ q20) (Cash.Proof.leaf ⟨1, 0, 0⟩ q20) Cash.Proof.z q14 q27 (@Cash.Proof.azr ℝ q8 q14)
           let q29 := Cash.Proof.pre (log q6) 1 Cash.Proof.eps
           have q30 := @Cash.Proof.cLeaf ℝ q8 q29 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
           let q31 := Cash.Proof.leaf ⟨1, 0, 0⟩ q15
           have q32 := Cash.Proof.left1 _ _ _ _ _ q30 (@Cash.Proof.azr ℝ q8 q31)
           let q33 := Cash.Proof.leaf ⟨0, 1, 0⟩ q29
           let q34 := Cash.Proof.node q31 q33
           have q37 := @Cash.Proof.cLeaf ℝ q8 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q38 := @Cash.Proof.normNeg ℝ _ q2 q14 (Cash.Proof.leaf ⟨0, 1, 0⟩ q13) (@Cash.Proof.normAtom ℝ q8 q2) q37
           let q39 := Cash.Proof.pre q10 1 Cash.Proof.eps
           let q40 := Cash.Proof.leaf ⟨1, 0, 0⟩ q39
           have q41 := @Cash.Proof.aj ℝ q8 q40 (Cash.Proof.leaf ⟨0, 1, 0⟩ q13)
           have q42 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q10) q38 q41
           have q43 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q42 (card hp)
           have q44 := @Cash.Proof.cLeaf ℝ q8 q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q45 := @Cash.Proof.cLeaf ℝ q8 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
           have q46 := @Cash.Proof.both ℝ _ q40 (Cash.Proof.leaf ⟨0, 1, 0⟩ q13) (Cash.Proof.leaf ⟨0, 1, 0⟩ q39) q14 Cash.Proof.z Cash.Proof.z Cash.Proof.z q44 q45 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
           have q47 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q8 q10) (@Cash.Proof.normAtom ℝ q8 (log q10))
           have q48 := @Cash.Proof.cLeaf ℝ q8 q39 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
           have q49 := Cash.Proof.left0 _ _ _ _ _ q48 (@Cash.Proof.azl ℝ q8 q14)
           have q50 := @Cash.Proof.cLeaf ℝ q8 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
           let q51 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
           have q52 := @Cash.Proof.left0 ℝ _ q51 q31 q12 Cash.Proof.z q31 q50 (@Cash.Proof.azl ℝ q8 q31)
           have q53 := @Cash.Proof.cLeaf ℝ q8 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q54 := @Cash.Proof.cLeaf ℝ q8 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
           have q55 := @Cash.Proof.both ℝ _ q12 (Cash.Proof.leaf ⟨0, 1, 0⟩ q15) q51 q31 Cash.Proof.z Cash.Proof.z Cash.Proof.z q53 q54 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
           have q59 := @Cash.Proof.hpos ℝ q8 (⟨100000000, 0, 69314718⟩) rfl
           have q60 := @Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
           have q61 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
           have q62 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
           have q63 := Cash.L.log2Upper _ _ q60 (Cash.Proof.left1 _ _ _ _ _ q61 q62)
           have q64 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
           have q65 := @Cash.Proof.epsR ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
           have q66 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q65 rfl
           have q67 := Cash.Proof.mulL _ _ _ _ _ _ q64 q66 (@Cash.Proof.aj ℝ _ _ _)
           have q68 := Cash.L.posScaleD _ _ _ 1 q59 q67 (Cash.L.packD _ _ q63)
           have q69 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
             ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q68
           have q70 := @Cash.Proof.hpos ℝ q8 (⟨2206980652960, 0, 0⟩) rfl
           have q71 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2206980652960, 0, 0⟩) (⟨2206980652960, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
           have q72 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨2206980652960, 0, 0⟩) (⟨0, 3184000000000, 0⟩) q65 rfl
           have q73 := Cash.Proof.mulL _ _ _ _ _ _ q71 q72 (@Cash.Proof.aj ℝ _ _ _)
           let q74 := Cash.Proof.pre p 1 Cash.Proof.eps
           have q75 := @Cash.Proof.cLeaf ℝ q8 q74 (⟨5, 0, 0⟩) (⟨0, 5, 0⟩) rfl
           have q76 := Cash.Proof.both _ _ _ _ _ _ _ q50 q75 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
           have q77 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q74) rfl
           have q78 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q8 5) (@Cash.Proof.normAtom ℝ q8 p) q77
           have q79 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 (log q10)) q53
           have q80 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.leaf ⟨5, 0, 0⟩ q74) q51
           have q81 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q78 q79 q80) (And.right (Cash.L.Rules.exp (5 * p)))
           let q82 := Cash.Proof.leaf ⟨0, 5, 0⟩ q74
           have q83 := @Cash.L.negD ℝ _ (Cash.Proof.node q51 (Cash.Proof.leaf ⟨5, 0, 0⟩ q74)) (Cash.Proof.node q12 q82) 4 q76 (Cash.L.packD _ _ q81)
           have q84 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q12 q82) Cash.Proof.Kind.eq q83
           have q85 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q11) (@Eq.refl Bool true)
           have q86 := Cash.Proof.mLeaf _ _ _ (⟨0, 5, 0⟩) (⟨0, 1, 0⟩) (⟨5, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q74) rfl
           have q87 := @Cash.Proof.aj ℝ q8 q51 (Cash.Proof.leaf ⟨5, 0, 0⟩ q74)
           have q88 := @Cash.Proof.mulL ℝ _ q12 q82 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q51 (Cash.Proof.leaf ⟨5, 0, 0⟩ q74) (Cash.Proof.node q51 (Cash.Proof.leaf ⟨5, 0, 0⟩ q74)) q85 q86 q87
           have q89 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q69 q70 q73) (Cash.Proof.heqMul _ _ _ q84 q88) (@Cash.Proof.both ℝ _ _ _ q51 _ _ _ _ (@Cash.Proof.aj ℝ _ _ q51) (@Cash.Proof.aj ℝ _ _ _)
             (@Cash.Proof.aj ℝ _ _ _))
           have q94 := @Cash.Proof.hpos ℝ q8 (⟨50000000, 0, 34657358⟩) rfl
           have q95 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
           have q96 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
           have q97 := Cash.L.log2Lower _ _ q60 (Cash.Proof.left0 _ _ _ _ _ q95 q96)
           have q98 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q99 := Cash.Proof.both _ _ _ _ _ _ _ q95 q98 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
           have q100 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
           have q101 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q65 rfl
           have q102 := Cash.Proof.mulL _ _ _ _ _ _ q100 q101 (@Cash.Proof.aj ℝ _ _ _)
           have q103 := Cash.L.posScaleD _ _ _ 2 q94 q102 (Cash.L.negD _ _ 1 q99 (Cash.L.packD _ _ q97))
           have q104 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q105 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
           have q106 := Cash.Proof.both _ _ _ _ _ _ _ q104 q105 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
           have q107 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
             ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q106 q103)
           have q108 := @Cash.Proof.hpos ℝ q8 (⟨2206980621120, 0, 0⟩) rfl
           have q109 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2206980621120, 0, 0⟩) (⟨0, 2206980621120, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
           have q110 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨2206980621120, 0, 0⟩) (⟨3184000000000, 0, 0⟩) q65 rfl
           have q111 := Cash.Proof.mulL _ _ _ _ _ _ q109 q110 (@Cash.Proof.aj ℝ _ _ _)
           have q112 := @Cash.Proof.cLeaf ℝ q8 q74 (⟨0, 1, 31⟩) (⟨1, 0, 31⟩) rfl
           have q113 := Cash.Proof.both _ _ _ _ _ _ _ q104 q112 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
           have q114 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
           have q115 := @Cash.Proof.cLeaf ℝ q8 q74 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q116 := Cash.Proof.both _ _ _ _ _ _ _ q114 q115 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
           have q117 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
           have q118 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q8 32) q117
           have q119 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q74) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
           have q120 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 p) q118 q119
           have q121 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q120 hp
           have q122 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
           have q123 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 31⟩) (⟨0, 1, 31⟩) (@Cash.Proof.epsR ℝ q8 q74) rfl
           have q124 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 31⟩ q74)
           have q125 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 31⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q122 q123 q124) (Cash.L.negD _ _ 5 q116 (Cash.L.packD _ _ q121))
           have q126 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 31⟩ q74)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q113 q125)
           have q127 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨31840, 0, 0⟩) (⟨0, 31840, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
           have q128 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 31⟩) (⟨31840, 0, 0⟩) (⟨995, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q74) rfl
           have q129 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 31840, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨995, 0, 0⟩ q74)
           have q130 := Cash.Proof.hmul _ _ _ _ _ q126 (@Cash.Proof.hpos ℝ q8 (⟨31840, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q127 q128 q129)
           have q131 := Cash.Proof.mLeaf _ _ _ (⟨2000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2000, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q74) rfl
           have q132 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q8 2000) (@Cash.Proof.normAtom ℝ q8 p) q131
           have q133 := Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1000, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q74) rfl
           have q134 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q8 1000) (@Cash.Proof.normAtom ℝ q8 p) q133
           have q135 := @Cash.Proof.cLeaf ℝ q8 q74 (⟨1000, 0, 0⟩) (⟨0, 1000, 0⟩) rfl
           have q136 := @Cash.Proof.aLeaf ℝ q8 q74 (⟨2000, 0, 0⟩) (⟨0, 1000, 0⟩) (⟨1000, 0, 0⟩) rfl
           have q137 := Cash.Proof.normSub _ _ _ _ _ q132 (Cash.Proof.normNeg _ _ _ q134 q135) q136
           have q138 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1000, 0, 0⟩ q74) q33
           have q139 := @Cash.Proof.cLeaf ℝ q8 q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q140 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ _ _) q139
           have q141 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q137 q140 q138) (And.right (Cash.L.Rules.exp q5))
           have q142 := Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q74) rfl
           have q143 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999⟩) (⟨0, 1, 999⟩) (@Cash.Proof.epsR ℝ q8 q29) rfl
           have q144 := Cash.Proof.mulL _ _ _ _ _ _ q142 q143 (@Cash.Proof.aj ℝ _ _ _)
           have q145 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 999⟩) rfl) q144 (Cash.L.packD _ _ q141)
           have q146 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q74) (Cash.Proof.leaf ⟨0, 1, 999⟩ q29)) Cash.Proof.Kind.eq q145
           have q147 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1000, 0⟩) (⟨0, 1000, 0⟩) (@Cash.Proof.epsR ℝ q8 q74) rfl
           have q148 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 999⟩) (⟨0, 1000, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q29) rfl
           have q149 := Cash.Proof.mulL _ _ _ _ _ _ q147 q148 (@Cash.Proof.aj ℝ _ _ _)
           have q150 := @Cash.Proof.aLeaf ℝ q8 q74 (⟨995, 0, 0⟩) (⟨0, 1000, 0⟩) (⟨0, 5, 0⟩) rfl
           let q151 := Cash.Proof.leaf ⟨1, 0, 0⟩ q29
           have q152 := Cash.Proof.right0 _ _ _ _ _ q150 (@Cash.Proof.aj ℝ q8 q82 q151)
           let q153 := Cash.Proof.node q82 q151
           have q154 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 31840, 0⟩ Cash.Proof.eps) q153
           have q155 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q130 (Cash.Proof.heqMul _ _ _ q146 q149) (Cash.Proof.left1 _ _ _ _ _ q152 q154)
           have q156 := @Cash.Proof.aLeaf ℝ q8 Cash.Proof.eps (⟨0, 2206980621120, 0⟩) (⟨0, 31840, 0⟩) (⟨0, 2206980652960, 0⟩) rfl
           have q157 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨3184000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q153
           have q158 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 2206980652960, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨3184000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
             ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q153)
           have q159 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q107 q108 q111) q155 (Cash.Proof.both _ _ _ _ _ _ _ q156 q157 q158)
           have q160 := Cash.Proof.right1 _ _ _ _ _ q30 (@Cash.Proof.azr ℝ q8 q82)
           have q161 := @Cash.Proof.ajs ℝ q8 q31 (Cash.Proof.leaf ⟨3184000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
           let q162 := Cash.Proof.node (Cash.Proof.leaf ⟨3184000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q31
           have q163 := Cash.Proof.both _ _ _ _ _ _ _ q161 q160 (@Cash.Proof.aj ℝ q8 q162 q82)
           have q164 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 2206980652960, 0⟩ Cash.Proof.eps) (Cash.Proof.node q162 q82)
           have q166 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨2206980652960, 0, 0⟩) (⟨0, 2206980652960, 0⟩) rfl
           have q167 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨2206980652960, 0, 0⟩ Cash.Proof.eps) q51 (Cash.Proof.leaf ⟨0, 2206980652960, 0⟩ Cash.Proof.eps) Cash.Proof.z q51 q166 (@Cash.Proof.azl ℝ q8 q51)
           have q168 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 3184000000000, 0⟩) (⟨3184000000000, 0, 0⟩) rfl
           have q169 := Cash.Proof.right0 _ _ _ _ _ q168 (@Cash.Proof.azl ℝ q8 q31)
           have q170 := Cash.Proof.both _ _ _ _ _ _ _ q169 q75 (@Cash.Proof.azr ℝ q8 q31)
           have q171 := Cash.Proof.both _ _ _ _ _ _ _ q167 q170 (@Cash.Proof.aj ℝ q8 q51 q31)
           have q174 := fun (q1 : ¬q2 ≤ q6) => have q25 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q24 (Cash.Proof.negLE _ _ _ q1) :); have q36 := (fun (q17 : Cash.L.D q14 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _
             (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q14) q26 q28 q32 _ 1 1 _ q17 (Cash.L.packD _ _ q19) (Cash.L.packD _ _ q25) (@Cash.L.topD ℝ q8 q34) (@Eq.refl Bool true) :); have q57 := (fun (q7 : Cash.L.D q16 2) =>
             Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q14) q47 q49 q52 _ _ 6 1 (Cash.L.refute _ _ q36) (@Cash.L.topD ℝ q8 q40) (Cash.L.negD _ _ 5 q46 (Cash.L.packD _ _ q43)) (Cash.L.negD _ _ _ q55 q7)
             (@Eq.refl Bool true) :); have q58 := (@Cash.L.unpackD ℝ q8 q16 Cash.Proof.Kind.ge (Cash.L.refute _ _ q57) :); have q92 := (fun (q90 : Cash.L.D q34 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _
             (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q14) q26 q28 q32 _ 1 1 _ (@Cash.L.topD ℝ q8 q14) (Cash.L.packD _ _ q19) (Cash.L.packD _ _ q25) q90 rfl :); have q93 := (@Cash.L.unpackD ℝ q8 q34 Cash.Proof.Kind.gt
             (Cash.L.refute _ _ q92) :); have q165 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q93 q159 (Cash.Proof.right1 _ _ _ _ _ q163 q164) :);
             have q172 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q89 q165 q171 :); have q173 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q58 q172 q55 :); (Cash.Proof.hfalse q173 :)
           exact Classical.byContradiction q174))

set_option maxHeartbeats 4000000 in
/-- Selector, as a game task. -/
theorem small (hp : 32 ≤ p) (hd : exp (-p) ≤ d.eta)
    (hx : Integer p x) (hy : Integer p y) :
    G.Get p (fun U =>
      ∃ z : G.Signal, Integer (1000000*p) z ∧
        ∀ w ∈ U, d.Cuts (w.e x) (w.e y) (w.e z)) := by
  have h2 : 1 ≤ 2*p := by (set_option backward.isDefEq.respectTransparency false in
                           have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                           have q5 := fun (q1 : ¬1 ≤ 2 * p) => have q3 : ((2 * p) : ℝ) < 1 := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination q3 + 2 * hp : (0 : ℝ) < 0) :)
                           exact Classical.byContradiction q5)
  refine (G.scatter h2 (hx.mono (by (set_option backward.isDefEq.respectTransparency false in
                                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                     have q5 := fun (q1 : ¬p ≤ 2 * p) => have q3 : ((2 * p) : ℝ) < p := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination h2 + 2 * q3 : (0 : ℝ) < 0) :)
                                     exact Classical.byContradiction q5))) (Line.base spindle)).bind (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                          have q5 := fun (q1 : ¬p + 1 ≤ 2 * p) => have q3 : ((2 * p) : ℝ) < (p + 1) := ((not_le.mp q1) :);
                                                                                                            (lt_irrefl _ (by linear_combination hp + 63 * q3 + 31 * h2 : (0 : ℝ) < 0) :)
                                                                                                          exact Classical.byContradiction q5)) ?_
  rintro Ux ⟨X,sx,wx,cx⟩
  refine (Game.Get.pair (fun u =>
    G.scatter h2 (hy.mono (by (set_option backward.isDefEq.respectTransparency false in
                               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                               have q5 := fun (q1 : ¬p ≤ 2 * p) => have q3 : ((2 * p) : ℝ) < p := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination h2 + 2 * q3 : (0 : ℝ) < 0) :)
                               exact Classical.byContradiction q5))) (north u).other)).bind (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                 have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                 have q5 := fun (q1 : ¬p + 1 + 1 ≤ 2 * p - 1) => have q3 : ((2 * p - 1) : ℝ) < (p + 1 + 1) := ((not_le.mp q1) :);
                                                                                                   (lt_irrefl _ (by linear_combination q3 + hp : (0 : ℝ) < 0) :)
                                                                                                 exact Classical.byContradiction q5)) ?_
  intro Uy h
  choose Y sy wy cy using h
  refine (Game.Get.pair (fun u => Game.Get.pair (fun v =>
    makeRange hp hd (wx u) (line u v)))).bind (by (set_option backward.isDefEq.respectTransparency false in
                                                   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 88)
                                                   have q5 := fun (q1 : ¬p + 1 + 1 + 1 ≤ 90 * p - 1 - 1) => have q3 : ((90 * p - 1 - 1) : ℝ) < (p + 1 + 1 + 1) := ((not_le.mp q1) :);
                                                     (lt_irrefl _ (by linear_combination q3 + (89 / 2) * h2 : (0 : ℝ) < 0) :)
                                                   exact Classical.byContradiction q5)) ?_
  intro Uf h
  choose f wf cf using h
  refine (Game.Get.pair (fun u => Game.Get.pair (fun v =>
    makeRange hp hd (wy u v) (-line u v)))).bind (by (set_option backward.isDefEq.respectTransparency false in
                                                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 88)
                                                      have q5 := fun (q1 : ¬p + 1 + 1 + 1 + 1 ≤ 90 * p - 1 - 1) => have q3 : ((90 * p - 1 - 1) : ℝ) < (p + 1 + 1 + 1 + 1) := ((not_le.mp q1) :);
                                                        (lt_irrefl _ (by linear_combination q3 + (89 / 2) * h2 : (0 : ℝ) < 0) :)
                                                      exact Classical.byContradiction q5)) ?_
  intro Ug h
  choose g wg cg using h
  refine (Game.Get.pair (fun u => Game.Get.pair (fun v =>
    calls hp u v (wf u v) (wg u v) d))).use (by (set_option backward.isDefEq.respectTransparency false in
                                                 have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 998)
                                                 have q5 := fun (q1 : ¬p + 1 + 1 + 1 + 1 ≤ 1000 * p - 1 - 1) => have q3 : ((1000 * p - 1 - 1) : ℝ) < (p + 1 + 1 + 1 + 1) := ((not_le.mp q1) :);
                                                   (lt_irrefl _ (by linear_combination q3 + (999 / 2) * h2 : (0 : ℝ) < 0) :)
                                                 exact Classical.byContradiction q5)) ?_
  intro U h ug uf uy ux
  choose! z wz cz using h
  refine ⟨∑ u, ∑ v, ∑ k ∈ board (n p), ∑ j ∈ board (n p), z u v k j, ?_,?_⟩
  · exact (Integer.sum_bool (fun u => Integer.sum_bool (fun v =>
      Integer.sum (fun k hk =>
        Integer.sum (fun j hj => wz u v k hk j hj) (700000*p) (by (set_option backward.isDefEq.respectTransparency false in
                                                                   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 699998)
                                                                   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 30)
                                                                   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 19998)
                                                                   let q5 := rexp (700000 * p - 32 * (20000 * p))
                                                                   let q7 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                   let q8 : ℝ := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast (Finset.card (board (n p)))) 1 Cash.Proof.eps)
                                                                   let q9 := Cash.Proof.pre (Cash.L.Lg q8) 1 Cash.Proof.eps
                                                                   let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                                                                   have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 3)
                                                                   let q12 := Cash.Proof.pre (log (rexp (5 * p))) 1 Cash.Proof.eps
                                                                   have q14 := And.left (Cash.L.Rules.exp (700000 * p - 32 * (20000 * p)))
                                                                   have q15 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q5 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q5) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                                     (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q14
                                                                   have q16 := @Cash.Proof.normAtom ℝ q7 (Nat.cast (Finset.card (board (n p))))
                                                                   have q17 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre q5 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q5) q17
                                                                   have q19 := @Cash.Proof.aj ℝ q7 q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q5 1 Cash.Proof.eps))
                                                                   have q21 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q7 q5) (@Cash.Proof.normAtom ℝ _ _)
                                                                   have q22 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre q5 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q23 := Cash.Proof.left1 _ _ _ _ _ q22 (@Cash.Proof.azr ℝ q7 q8)
                                                                   let q24 := Cash.Proof.pre (log q5) 1 Cash.Proof.eps
                                                                   have q25 := @Cash.Proof.cLeaf ℝ q7 q24 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q26 := Cash.Proof.left1 _ _ _ _ _ q25 (@Cash.Proof.azr ℝ q7 q10)
                                                                   let q27 := Cash.Proof.node q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ q24)
                                                                   have q30 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Nat.cast (Finset.card (board (n p)))) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q31 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp (5 * p)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast
                                                                     (Finset.card (board (n p)))) 1 Cash.Proof.eps))
                                                                   have q32 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (rexp (5 * p))) (Cash.Proof.normNeg _ _ _ q16 q30) q31
                                                                   have q33 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q32 (card hp)
                                                                   have q34 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (rexp (5 * p)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q35 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Nat.cast (Finset.card (board (n p)))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q36 := Cash.Proof.both _ _ _ _ _ _ _ q35 q34 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                                   have q39 := @Cash.Proof.cLeaf ℝ q7 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q40 := @Cash.Proof.cLeaf ℝ q7 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q41 := Cash.Proof.both _ _ _ _ _ _ _ q39 q40 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                                   have q43 := @Cash.Proof.hpos ℝ q7 (⟨100000000, 0, 69314718⟩) rfl
                                                                   have q44 := @Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                                   have q45 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q46 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                                                   have q47 := Cash.L.log2Upper _ _ q44 (Cash.Proof.left1 _ _ _ _ _ q45 q46)
                                                                   have q48 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                                   have q49 := @Cash.Proof.epsR ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                                   have q50 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q49 rfl
                                                                   have q51 := Cash.Proof.mulL _ _ _ _ _ _ q48 q50 (@Cash.Proof.aj ℝ _ _ _)
                                                                   have q52 := Cash.L.posScaleD _ _ _ 1 q43 q51 (Cash.L.packD _ _ q47)
                                                                   have q53 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg
                                                                     (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q52
                                                                   have q54 := @Cash.Proof.hpos ℝ q7 (⟨133073170124960, 0, 0⟩) rfl
                                                                   have q55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨133073170124960, 0, 0⟩) (⟨133073170124960, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                                   have q56 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨133073170124960, 0, 0⟩) (⟨0, 191984000000000, 0⟩) q49 rfl
                                                                   have q57 := Cash.Proof.mulL _ _ _ _ _ _ q55 q56 (@Cash.Proof.aj ℝ _ _ _)
                                                                   have q58 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   let q59 := Cash.Proof.pre p 1 Cash.Proof.eps
                                                                   have q60 := @Cash.Proof.cLeaf ℝ q7 q59 (⟨0, 1, 31⟩) (⟨1, 0, 31⟩) rfl
                                                                   have q61 := Cash.Proof.both _ _ _ _ _ _ _ q58 q60 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                                   have q62 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                                                   have q63 := @Cash.Proof.cLeaf ℝ q7 q59 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q64 := Cash.Proof.both _ _ _ _ _ _ _ q62 q63 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                                   have q65 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                                                   have q66 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q7 32) q65
                                                                   have q67 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q59) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                                                   have q68 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 p) q66 q67
                                                                   have q69 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q68 hp
                                                                   have q70 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                                   have q71 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 31⟩) (⟨0, 1, 31⟩) (@Cash.Proof.epsR ℝ q7 q59) rfl
                                                                   have q72 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 31⟩ q59)
                                                                   have q73 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 31⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q70 q71 q72) (Cash.L.negD _ _ 5 q64 (Cash.L.packD _ _ q69))
                                                                   have q74 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 31⟩ q59)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q61 q73)
                                                                   have q75 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1919840, 0, 0⟩) (⟨0, 1919840, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                                   have q76 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 31⟩) (⟨1919840, 0, 0⟩) (⟨59995, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q59) rfl
                                                                   have q77 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 1919840, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨59995, 0, 0⟩ q59)
                                                                   have q78 := Cash.Proof.hmul _ _ _ _ _ q74 (@Cash.Proof.hpos ℝ q7 (⟨1919840, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q75 q76 q77)
                                                                   have q79 := @Cash.Proof.aLeaf ℝ q7 Cash.Proof.eps (⟨133073170124960, 0, 0⟩) (⟨0, 1919840, 0⟩) (⟨133073168205120, 0, 0⟩) rfl
                                                                   have q80 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨133073168205120, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨59995, 0, 0⟩ q59)
                                                                   have q81 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨133073168205120, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨59995, 0, 0⟩ q59)) (Cash.Proof.leaf
                                                                     ⟨0, 191984000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                   have q82 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q79 q80) q81
                                                                   have q83 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q53 q54 q57) q78 q82
                                                                   have q88 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q59) rfl
                                                                   have q89 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q7 5) (@Cash.Proof.normAtom ℝ q7 p) q88
                                                                   have q90 := @Cash.Proof.cLeaf ℝ q7 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q91 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 (log (rexp (5 * p)))) q90
                                                                   have q92 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨5, 0, 0⟩ q59) (Cash.Proof.leaf ⟨0, 1, 0⟩ q12)
                                                                   have q93 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q89 q91 q92) (And.right (Cash.L.Rules.exp (5 * p)))
                                                                   have q94 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨1, 0, 4⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q59) rfl
                                                                   have q95 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 4⟩) (⟨0, 1, 4⟩) (@Cash.Proof.epsR ℝ q7 q12) rfl
                                                                   have q96 := Cash.Proof.mulL _ _ _ _ _ _ q94 q95 (@Cash.Proof.aj ℝ _ _ _)
                                                                   have q97 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 4⟩) rfl) q96 (Cash.L.packD _ _ q93)
                                                                   have q98 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q59) (Cash.Proof.leaf ⟨0, 1, 4⟩ q12)) Cash.Proof.Kind.eq q97
                                                                   have q99 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q59) rfl
                                                                   have q100 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 4⟩) (⟨5, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q12) rfl
                                                                   have q101 := Cash.Proof.heqMul _ _ _ q98 (Cash.Proof.mulL _ _ _ _ _ _ q99 q100 q92)
                                                                   have q103 := @Cash.Proof.aLeaf ℝ q7 q59 (⟨59995, 0, 0⟩) (⟨5, 0, 0⟩) (⟨60000, 0, 0⟩) rfl
                                                                   have q104 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨133073168205120, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨60000, 0, 0⟩ q59)
                                                                   have q105 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨133073168205120, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨60000, 0, 0⟩ q59)) (Cash.Proof.node q10
                                                                     (Cash.Proof.leaf ⟨0, 1, 0⟩ q12))
                                                                   have q106 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q103 q104) q105
                                                                   have q107 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 191984000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                     (Cash.Proof.leaf ⟨0, 1, 0⟩ q24)
                                                                   have q108 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨133073168205120, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨60000, 0, 0⟩ q59))
                                                                     (Cash.Proof.node q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ q12))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 191984000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q24))
                                                                   have q110 := @Cash.Proof.hpos ℝ q7 (⟨50000000, 0, 34657358⟩) rfl
                                                                   have q111 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                                                   have q112 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                   have q113 := Cash.L.log2Lower _ _ q44 (Cash.Proof.left0 _ _ _ _ _ q111 q112)
                                                                   have q114 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q115 := Cash.Proof.both _ _ _ _ _ _ _ q111 q114 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                                   have q116 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                                   have q117 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q49 rfl
                                                                   have q118 := Cash.Proof.mulL _ _ _ _ _ _ q116 q117 (@Cash.Proof.aj ℝ _ _ _)
                                                                   have q119 := Cash.L.posScaleD _ _ _ 2 q110 q118 (Cash.L.negD _ _ 1 q115 (Cash.L.packD _ _ q113))
                                                                   have q120 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩)
                                                                     (⟨50000000, 0, 34657358⟩) rfl
                                                                   have q121 := Cash.Proof.both _ _ _ _ _ _ _ q58 q120 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                                   have q122 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg
                                                                     (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q121 q119)
                                                                   have q123 := @Cash.Proof.hpos ℝ q7 (⟨133073168205120, 0, 0⟩) rfl
                                                                   have q124 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨133073168205120, 0, 0⟩) (⟨0, 133073168205120, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                                   have q125 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨133073168205120, 0, 0⟩) (⟨191984000000000, 0, 0⟩) q49 rfl
                                                                   have q126 := Cash.Proof.mulL _ _ _ _ _ _ q124 q125 (@Cash.Proof.aj ℝ _ _ _)
                                                                   have q127 := Cash.Proof.mLeaf _ _ _ (⟨700000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨700000, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q59) rfl
                                                                   have q128 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q7 700000) (@Cash.Proof.normAtom ℝ q7 p) q127
                                                                   have q129 := Cash.Proof.mLeaf _ _ _ (⟨20000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨20000, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q59) rfl
                                                                   have q130 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q7 20000) (@Cash.Proof.normAtom ℝ q7 p) q129
                                                                   have q131 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨20000, 0, 0⟩) (⟨640000, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q59) rfl
                                                                   have q132 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q7 32) q130 q131
                                                                   have q133 := @Cash.Proof.cLeaf ℝ q7 q59 (⟨640000, 0, 0⟩) (⟨0, 640000, 0⟩) rfl
                                                                   have q134 := @Cash.Proof.aLeaf ℝ q7 q59 (⟨700000, 0, 0⟩) (⟨0, 640000, 0⟩) (⟨60000, 0, 0⟩) rfl
                                                                   have q135 := Cash.Proof.normSub _ _ _ _ _ q128 (Cash.Proof.normNeg _ _ _ q132 q133) q134
                                                                   have q136 := @Cash.Proof.cLeaf ℝ q7 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q137 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ _ _) q136
                                                                   have q138 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨60000, 0, 0⟩ q59) (Cash.Proof.leaf ⟨0, 1, 0⟩ q24)
                                                                   have q139 := And.right (Cash.L.Rules.exp (700000 * p - 32 * (20000 * p)))
                                                                   have q140 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q135 q137 q138) q139
                                                                   have q141 := Cash.Proof.mLeaf _ _ _ (⟨60000, 0, 0⟩) (⟨1, 0, 59999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q59) rfl
                                                                   have q142 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 59999⟩) (⟨0, 1, 59999⟩) (@Cash.Proof.epsR ℝ q7 q24) rfl
                                                                   have q143 := Cash.Proof.mulL _ _ _ _ _ _ q141 q142 (@Cash.Proof.aj ℝ _ _ _)
                                                                   have q144 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 59999⟩) rfl) q143 (Cash.L.packD _ _ q140)
                                                                   have q145 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q59) (Cash.Proof.leaf ⟨0, 1, 59999⟩ q24)) Cash.Proof.Kind.eq q144
                                                                   have q146 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 60000, 0⟩) (⟨0, 60000, 0⟩) (@Cash.Proof.epsR ℝ q7 q59) rfl
                                                                   have q147 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 59999⟩) (⟨0, 60000, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q24) rfl
                                                                   have q148 := Cash.Proof.mulL _ _ _ _ _ _ q146 q147 (@Cash.Proof.aj ℝ _ _ _)
                                                                   have q149 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q122 q123 q126) (Cash.Proof.heqMul _ _ _ q145 q148) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                                                     (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                                   have q150 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨133073168205120, 0, 0⟩) (⟨0, 133073168205120, 0⟩) rfl
                                                                   have q151 := @Cash.Proof.cLeaf ℝ q7 q59 (⟨60000, 0, 0⟩) (⟨0, 60000, 0⟩) rfl
                                                                   have q152 := Cash.Proof.both _ _ _ _ _ _ _ q150 q151 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                                   have q153 := @Cash.Proof.azl ℝ q7 (Cash.Proof.node q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ q12))
                                                                   have q154 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 191984000000000, 0⟩)
                                                                     (⟨191984000000000, 0, 0⟩) rfl
                                                                   have q155 := Cash.Proof.both _ _ _ _ _ _ _ q154 q25 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                                   have q156 := @Cash.Proof.azr ℝ q7 (Cash.Proof.node q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ q12))
                                                                   have q157 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q152 q153) q155 q156
                                                                   have q160 := fun (q1 : ¬Nat.cast (Finset.card (board (n p))) ≤ q5) => have q20 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q16 q18 q19)
                                                                     (Cash.Proof.negLE _ _ _ q1) :); have q29 := (fun (q13 : Cash.L.D q8 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                                                                     (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q8) q21 q23 q26 _ 1 1 _ q13 (Cash.L.packD _ _ q15) (Cash.L.packD _ _ q20) (@Cash.L.topD ℝ q7 q27) (@Eq.refl Bool true) :);
                                                                     have q38 := (fun (q6 : Cash.L.D (Cash.Proof.node q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ q12)) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                                                                     (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q8) (@Cash.L.linkGiven ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _))
                                                                     (@Cash.Proof.left1 ℝ _ q8 _ _ _ q8 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ q8)) (@Cash.Proof.left1 ℝ _ q10 _ _ _ q10 (@Cash.Proof.cLeaf ℝ _ q12 _ _ rfl)
                                                                     (@Cash.Proof.azr ℝ _ q10)) _ _ 6 _ (Cash.L.refute _ _ q29) (@Cash.L.topD ℝ _ _) (Cash.L.negD _ _ 5 q36 (Cash.L.packD _ _ q33)) q6 rfl :); have q42 := (@Cash.L.unpackD ℝ q7
                                                                     (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q9) (Cash.Proof.leaf ⟨1, 0, 0⟩ q12)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q41 (Cash.L.refute _ _ q38)) :); have q86 := (fun
                                                                     (q84 : Cash.L.D q27 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q8) q21 q23 q26 _ 1 1 _ (@Cash.L.topD ℝ q7 q8)
                                                                     (Cash.L.packD _ _ q15) (Cash.L.packD _ _ q20) q84 rfl :); have q87 := (@Cash.L.unpackD ℝ q7 q27 Cash.Proof.Kind.gt (Cash.L.refute _ _ q86) :);
                                                                     have q102 := (Cash.Proof.hadd _ _ _ _ _ q87 q101 (@Cash.Proof.left0 ℝ _ q10 _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ q10 _ _ (@Cash.Proof.aj ℝ _ q10 _)
                                                                     (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q109 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q83 q102
                                                                     (Cash.Proof.both _ _ _ _ _ _ _ q106 q107 q108) :); have q158 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q109 q149 q157 :);
                                                                     have q159 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q42 q158 (@Cash.Proof.both ℝ _ _ _ q10 _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q9 _ _ (@Eq.refl Bool true)) q90
                                                                     (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) :); (Cash.Proof.hfalse q159 :)
                                                                   exact Classical.byContradiction q160)))
        (800000*p) (by (set_option backward.isDefEq.respectTransparency false in
                        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 799998)
                        have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 699998)
                        let q4 := rexp (800000 * p - 700000 * p)
                        let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                        let q7 : ℝ := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast (Finset.card (board (n p)))) 1 Cash.Proof.eps)
                        let q8 := Cash.Proof.pre (Cash.L.Lg q7) 1 Cash.Proof.eps
                        let q9 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                        have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 3)
                        let q11 := Cash.Proof.pre (log (rexp (5 * p))) 1 Cash.Proof.eps
                        have q13 := And.left (Cash.L.Rules.exp (800000 * p - 700000 * p))
                        have q14 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q4) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
                          (@Cash.Proof.azr ℝ _ _)) q13
                        have q15 := @Cash.Proof.normAtom ℝ q6 (Nat.cast (Finset.card (board (n p))))
                        have q16 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre q4 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q16
                        have q18 := @Cash.Proof.aj ℝ q6 q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q4 1 Cash.Proof.eps))
                        have q20 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) (@Cash.Proof.normAtom ℝ _ _)
                        have q21 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre q4 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q22 := Cash.Proof.left1 _ _ _ _ _ q21 (@Cash.Proof.azr ℝ q6 q7)
                        let q23 := Cash.Proof.pre (log q4) 1 Cash.Proof.eps
                        have q24 := @Cash.Proof.cLeaf ℝ q6 q23 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q25 := Cash.Proof.left1 _ _ _ _ _ q24 (@Cash.Proof.azr ℝ q6 q9)
                        let q26 := Cash.Proof.node q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ q23)
                        have q29 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Nat.cast (Finset.card (board (n p)))) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q30 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp (5 * p)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast (Finset.card (board (n p)))) 1 Cash.Proof.eps))
                        have q31 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (rexp (5 * p))) (Cash.Proof.normNeg _ _ _ q15 q29) q30
                        have q32 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q31 (card hp)
                        have q33 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (rexp (5 * p)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q34 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Nat.cast (Finset.card (board (n p)))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q35 := Cash.Proof.both _ _ _ _ _ _ _ q34 q33 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                        have q38 := @Cash.Proof.cLeaf ℝ q6 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q39 := @Cash.Proof.cLeaf ℝ q6 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q40 := Cash.Proof.both _ _ _ _ _ _ _ q38 q39 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                        have q42 := @Cash.Proof.hpos ℝ q6 (⟨100000000, 0, 69314718⟩) rfl
                        have q43 := @Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                        have q44 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q45 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                        have q46 := Cash.L.log2Upper _ _ q43 (Cash.Proof.left1 _ _ _ _ _ q44 q45)
                        have q47 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                        have q48 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                        have q49 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q48 rfl
                        have q50 := Cash.Proof.mulL _ _ _ _ _ _ q47 q49 (@Cash.Proof.aj ℝ _ _ _)
                        have q51 := Cash.L.posScaleD _ _ _ 1 q42 q50 (Cash.L.packD _ _ q46)
                        have q52 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                          ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q51
                        have q53 := @Cash.Proof.hpos ℝ q6 (⟨221796010444960, 0, 0⟩) rfl
                        have q54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨221796010444960, 0, 0⟩) (⟨221796010444960, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                        have q55 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨221796010444960, 0, 0⟩) (⟨0, 319984000000000, 0⟩) q48 rfl
                        have q56 := Cash.Proof.mulL _ _ _ _ _ _ q54 q55 (@Cash.Proof.aj ℝ _ _ _)
                        have q57 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        let q58 := Cash.Proof.pre p 1 Cash.Proof.eps
                        have q59 := @Cash.Proof.cLeaf ℝ q6 q58 (⟨0, 1, 31⟩) (⟨1, 0, 31⟩) rfl
                        have q60 := Cash.Proof.both _ _ _ _ _ _ _ q57 q59 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                        have q61 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                        have q62 := @Cash.Proof.cLeaf ℝ q6 q58 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q63 := Cash.Proof.both _ _ _ _ _ _ _ q61 q62 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                        have q64 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                        have q65 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q6 32) q64
                        have q66 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q58) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                        have q67 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 p) q65 q66
                        have q68 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q67 hp
                        have q69 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                        have q70 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 31⟩) (⟨0, 1, 31⟩) (@Cash.Proof.epsR ℝ q6 q58) rfl
                        have q71 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 31⟩ q58)
                        have q72 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 31⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q69 q70 q71) (Cash.L.negD _ _ 5 q63 (Cash.L.packD _ _ q68))
                        have q73 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 31⟩ q58)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q60 q72)
                        have q74 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3199840, 0, 0⟩) (⟨0, 3199840, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                        have q75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 31⟩) (⟨3199840, 0, 0⟩) (⟨99995, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q58) rfl
                        have q76 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 3199840, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨99995, 0, 0⟩ q58)
                        have q77 := Cash.Proof.hmul _ _ _ _ _ q73 (@Cash.Proof.hpos ℝ q6 (⟨3199840, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q74 q75 q76)
                        have q78 := @Cash.Proof.aLeaf ℝ q6 Cash.Proof.eps (⟨221796010444960, 0, 0⟩) (⟨0, 3199840, 0⟩) (⟨221796007245120, 0, 0⟩) rfl
                        have q79 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨221796007245120, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨99995, 0, 0⟩ q58)
                        have q80 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨221796007245120, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨99995, 0, 0⟩ q58)) (Cash.Proof.leaf ⟨0, 319984000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg
                          (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                        have q81 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q78 q79) q80
                        have q82 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q52 q53 q56) q77 q81
                        have q87 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q58) rfl
                        have q88 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 5) (@Cash.Proof.normAtom ℝ q6 p) q87
                        have q89 := @Cash.Proof.cLeaf ℝ q6 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q90 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (log (rexp (5 * p)))) q89
                        have q91 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨5, 0, 0⟩ q58) (Cash.Proof.leaf ⟨0, 1, 0⟩ q11)
                        have q92 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q88 q90 q91) (And.right (Cash.L.Rules.exp (5 * p)))
                        have q93 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨1, 0, 4⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q58) rfl
                        have q94 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 4⟩) (⟨0, 1, 4⟩) (@Cash.Proof.epsR ℝ q6 q11) rfl
                        have q95 := Cash.Proof.mulL _ _ _ _ _ _ q93 q94 (@Cash.Proof.aj ℝ _ _ _)
                        have q96 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 4⟩) rfl) q95 (Cash.L.packD _ _ q92)
                        have q97 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q58) (Cash.Proof.leaf ⟨0, 1, 4⟩ q11)) Cash.Proof.Kind.eq q96
                        have q98 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q58) rfl
                        have q99 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 4⟩) (⟨5, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q11) rfl
                        have q100 := Cash.Proof.heqMul _ _ _ q97 (Cash.Proof.mulL _ _ _ _ _ _ q98 q99 q91)
                        have q102 := @Cash.Proof.aLeaf ℝ q6 q58 (⟨99995, 0, 0⟩) (⟨5, 0, 0⟩) (⟨100000, 0, 0⟩) rfl
                        have q103 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨221796007245120, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨100000, 0, 0⟩ q58)
                        have q104 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨221796007245120, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨100000, 0, 0⟩ q58)) (Cash.Proof.node q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ q11))
                        have q105 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q102 q103) q104
                        have q106 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 319984000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q23)
                        have q107 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨221796007245120, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨100000, 0, 0⟩ q58)) (Cash.Proof.node q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ q11)))
                          (Cash.Proof.node (Cash.Proof.leaf ⟨0, 319984000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q23))
                        have q109 := @Cash.Proof.hpos ℝ q6 (⟨50000000, 0, 34657358⟩) rfl
                        have q110 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                        have q111 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                        have q112 := Cash.L.log2Lower _ _ q43 (Cash.Proof.left0 _ _ _ _ _ q110 q111)
                        have q113 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q114 := Cash.Proof.both _ _ _ _ _ _ _ q110 q113 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                        have q115 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                        have q116 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q48 rfl
                        have q117 := Cash.Proof.mulL _ _ _ _ _ _ q115 q116 (@Cash.Proof.aj ℝ _ _ _)
                        have q118 := Cash.L.posScaleD _ _ _ 2 q109 q117 (Cash.L.negD _ _ 1 q114 (Cash.L.packD _ _ q112))
                        have q119 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                        have q120 := Cash.Proof.both _ _ _ _ _ _ _ q57 q119 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                        have q121 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                          ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q120 q118)
                        have q122 := @Cash.Proof.hpos ℝ q6 (⟨221796007245120, 0, 0⟩) rfl
                        have q123 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨221796007245120, 0, 0⟩) (⟨0, 221796007245120, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                        have q124 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨221796007245120, 0, 0⟩) (⟨319984000000000, 0, 0⟩) q48 rfl
                        have q125 := Cash.Proof.mulL _ _ _ _ _ _ q123 q124 (@Cash.Proof.aj ℝ _ _ _)
                        have q126 := Cash.Proof.mLeaf _ _ _ (⟨800000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨800000, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q58) rfl
                        have q127 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 800000) (@Cash.Proof.normAtom ℝ q6 p) q126
                        have q128 := Cash.Proof.mLeaf _ _ _ (⟨700000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨700000, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q58) rfl
                        have q129 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 700000) (@Cash.Proof.normAtom ℝ q6 p) q128
                        have q130 := @Cash.Proof.cLeaf ℝ q6 q58 (⟨700000, 0, 0⟩) (⟨0, 700000, 0⟩) rfl
                        have q131 := @Cash.Proof.aLeaf ℝ q6 q58 (⟨800000, 0, 0⟩) (⟨0, 700000, 0⟩) (⟨100000, 0, 0⟩) rfl
                        have q132 := Cash.Proof.normSub _ _ _ _ _ q127 (Cash.Proof.normNeg _ _ _ q129 q130) q131
                        have q133 := @Cash.Proof.cLeaf ℝ q6 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q134 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ _ _) q133
                        have q135 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨100000, 0, 0⟩ q58) (Cash.Proof.leaf ⟨0, 1, 0⟩ q23)
                        have q136 := And.right (Cash.L.Rules.exp (800000 * p - 700000 * p))
                        have q137 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q132 q134 q135) q136
                        have q138 := Cash.Proof.mLeaf _ _ _ (⟨100000, 0, 0⟩) (⟨1, 0, 99999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q58) rfl
                        have q139 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 99999⟩) (⟨0, 1, 99999⟩) (@Cash.Proof.epsR ℝ q6 q23) rfl
                        have q140 := Cash.Proof.mulL _ _ _ _ _ _ q138 q139 (@Cash.Proof.aj ℝ _ _ _)
                        have q141 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 99999⟩) rfl) q140 (Cash.L.packD _ _ q137)
                        have q142 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q58) (Cash.Proof.leaf ⟨0, 1, 99999⟩ q23)) Cash.Proof.Kind.eq q141
                        have q143 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 100000, 0⟩) (⟨0, 100000, 0⟩) (@Cash.Proof.epsR ℝ q6 q58) rfl
                        have q144 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 99999⟩) (⟨0, 100000, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q23) rfl
                        have q145 := Cash.Proof.mulL _ _ _ _ _ _ q143 q144 (@Cash.Proof.aj ℝ _ _ _)
                        have q146 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q121 q122 q125) (Cash.Proof.heqMul _ _ _ q142 q145) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _)
                          (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                        have q147 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨221796007245120, 0, 0⟩) (⟨0, 221796007245120, 0⟩) rfl
                        have q148 := @Cash.Proof.cLeaf ℝ q6 q58 (⟨100000, 0, 0⟩) (⟨0, 100000, 0⟩) rfl
                        have q149 := Cash.Proof.both _ _ _ _ _ _ _ q147 q148 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                        have q150 := @Cash.Proof.azl ℝ q6 (Cash.Proof.node q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ q11))
                        have q151 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 319984000000000, 0⟩) (⟨319984000000000, 0, 0⟩) rfl
                        have q152 := Cash.Proof.both _ _ _ _ _ _ _ q151 q24 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                        have q153 := @Cash.Proof.azr ℝ q6 (Cash.Proof.node q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ q11))
                        have q154 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q149 q150) q152 q153
                        have q157 := fun (q1 : ¬Nat.cast (Finset.card (board (n p))) ≤ q4) => have q19 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q15 q17 q18) (Cash.Proof.negLE _ _ _ q1) :);
                          have q28 := (fun (q12 : Cash.L.D q7 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q7) q20 q22 q25 _ 1 1 _ q12 (Cash.L.packD _ _ q14) (Cash.L.packD _ _ q19)
                          (@Cash.L.topD ℝ q6 q26) (@Eq.refl Bool true) :); have q37 := (fun (q5 : Cash.L.D (Cash.Proof.node q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ q11)) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                          (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q7) (@Cash.L.linkGiven ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _)) (@Cash.Proof.left1 ℝ _ q7 _ _ _ q7 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                          (@Cash.Proof.azr ℝ _ q7)) (@Cash.Proof.left1 ℝ _ q9 _ _ _ q9 (@Cash.Proof.cLeaf ℝ _ q11 _ _ rfl) (@Cash.Proof.azr ℝ _ q9)) _ _ 6 _ (Cash.L.refute _ _ q28) (@Cash.L.topD ℝ _ _) (Cash.L.negD _ _ 5 q35
                          (Cash.L.packD _ _ q32)) q5 rfl :); have q41 := (@Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q8) (Cash.Proof.leaf ⟨1, 0, 0⟩ q11)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q40
                          (Cash.L.refute _ _ q37)) :); have q85 := (fun (q83 : Cash.L.D q26 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q7) q20 q22 q25 _ 1 1 _ (@Cash.L.topD ℝ q6 q7)
                          (Cash.L.packD _ _ q14) (Cash.L.packD _ _ q19) q83 rfl :); have q86 := (@Cash.L.unpackD ℝ q6 q26 Cash.Proof.Kind.gt (Cash.L.refute _ _ q85) :); have q101 := (Cash.Proof.hadd _ _ _ _ _ q86 q100
                          (@Cash.Proof.left0 ℝ _ q9 _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ q9 _ _ (@Cash.Proof.aj ℝ _ q9 _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
                          have q108 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q82 q101 (Cash.Proof.both _ _ _ _ _ _ _ q105 q106 q107) :);
                          have q155 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q108 q146 q154 :); have q156 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q41 q155 (@Cash.Proof.both ℝ _ _ _ q9 _ _ _ _
                          (@Cash.Proof.cLeaf ℝ _ q8 _ _ (@Eq.refl Bool true)) q89 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q156 :)
                        exact Classical.byContradiction q157))))).mono (by (set_option backward.isDefEq.respectTransparency false in
                                                                            have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 799998)
                                                                            have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
                                                                            have q6 := fun (q1 : ¬800000 * p + 1 + 1 ≤ 1000000 * p) => have q4 : ((1000000 * p) : ℝ) < (800000 * p + 1 + 1) := ((not_le.mp q1) :);
                                                                              (lt_irrefl _ (by linear_combination q4 + 200000 * hp : (0 : ℝ) < 0) :)
                                                                            exact Classical.byContradiction q6))
  intro w hw
  let w' : d.Prep (n p) (w.e x) (w.e y) :=
    { X := fun u => w.e (X u)
      Y := fun u v => w.e (Y u v)
      F := fun u v k => w.e (f u v k)
      G := fun u v k => w.e (g u v k)
      xs := ⟨fun u => (cx w (ux hw) u).1, by rw [← map_sum,sx]⟩
      ys := fun u => ⟨fun v => (cy u w (uy hw) v).1, by rw [← map_sum,sy]⟩
      xb := fun u v => cf u v w (uf hw)
        ((cx w (ux hw) u).2.fork ((north u).fork_meet v))
      yb := fun u v => cg u v w (ug hw)
        ((cy u w (uy hw) v).2.fork ((north u).fork_away v)) }
  simp only [map_sum]
  refine w'.cuts (w.pos x) (w.pos y) (fun u v k j => w.e (z u v k j)) ?_
  intro u v k hk j hj
  have := cz u v k hk j hj w hw
  unfold Watch.Take at this
  rw [map_mul] at this
  exact this

end Knife
end OAI.NumberTheory.RankCircuits.Sharp
