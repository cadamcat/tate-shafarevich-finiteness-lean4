-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Load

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

/-- Small payload alphabet. -/
def Small (w : ℝ) (B : Finset (𝓞 K)) :=
  ∀ a ∈ B, ∀ σ : Arch K, ‖σ a‖ ≤ exp w

def Uses (B : Finset (𝓞 K)) (x : Batch P K) :=
  ∀ a i, x.signal a i ∈ B

omit [NumberField K] in
theorem Small.cubic {w : ℝ} {B : Finset (𝓞 K)} (s : Small w B)
    {x : Batch.On P K N} (u : ∀ a i, x.signal a i ∈ B) :
    Cubic (w+2) x.signal := by
  intro a i σ
  apply (abs_har_le ..).trans
  apply (mul_le_mul_of_nonneg_left (s _ (u a i) σ) (by norm_num : (0:ℝ) ≤ 2)).trans
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := rexp (w + 2)
   let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q6 := Cash.Proof.pre (rexp w) 1 Cash.Proof.eps
   let q7 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ q6)) 1 Cash.Proof.eps
   let q8 := Cash.Proof.pre q3 1 Cash.Proof.eps
   let q9 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 1⟩ q8)) 1 Cash.Proof.eps)
   let q10 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q7) q9
   have q11 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ q6)
   have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q6) rfl
   have q13 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q12 (@Cash.L.topD ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6))
   have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q5 q8) rfl
   have q15 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
     (And.left (Cash.L.Rules.exp (w + 2)))
   have q16 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) q14 (Cash.L.packD _ _ q15)
   have q17 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q6) rfl
   have q18 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 2) (@Cash.Proof.normAtom ℝ q5 (rexp w)) q17
   have q19 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
   have q20 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q5 2) q19
   have q21 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q20 q14
   have q22 := @Cash.Proof.cLeaf ℝ q5 q8 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q23 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q5 q3 2) q21) q22
   have q24 := Cash.Proof.normSub _ _ _ _ _ q18 q23 (@Cash.Proof.aj ℝ _ _ _)
   have q26 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q6) rfl
   have q27 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR ℝ q5 q8) rfl
   have q28 := Cash.Proof.mulL _ _ _ _ _ _ q26 q27 (@Cash.Proof.aj ℝ _ _ _)
   have q30 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 3⟩) (⟨2, 0, 0⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q8) rfl
   have q31 := Cash.Proof.mulL _ _ _ _ _ _ q12 q30 (@Cash.Proof.aj ℝ _ _ _)
   have q36 := @Cash.Proof.hpos ℝ q5 (⟨100000000, 0, 69314718⟩) rfl
   have q37 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
   have q38 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q39 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
   have q40 := Cash.L.log2Upper _ _ q37 (Cash.Proof.left1 _ _ _ _ _ q38 q39)
   have q41 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
   have q42 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q43 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q42 rfl
   have q44 := Cash.Proof.mulL _ _ _ _ _ _ q41 q43 (@Cash.Proof.aj ℝ _ _ _)
   have q45 := Cash.L.posScaleD _ _ _ 1 q36 q44 (Cash.L.packD _ _ q40)
   have q46 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q45
   have q47 := @Cash.Proof.hpos ℝ q5 (⟨1063470849632879, 0, 24999999⟩) rfl
   have q48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1063470849632879, 0, 24999999⟩) (⟨1063470849632879, 0, 24999999⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
   have q49 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨1063470849632879, 0, 24999999⟩) (⟨0, 61370564, 0⟩) q42 rfl
   have q50 := Cash.Proof.mulL _ _ _ _ _ _ q48 q49 (@Cash.Proof.aj ℝ _ _ _)
   have q51 := @Cash.Proof.hpos ℝ q5 (⟨50000000, 0, 34657358⟩) rfl
   have q52 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
   have q53 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q54 := Cash.L.log2Lower _ _ q37 (Cash.Proof.left0 _ _ _ _ _ q52 q53)
   have q55 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q56 := Cash.Proof.both _ _ _ _ _ _ _ q52 q55 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q57 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
   have q58 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q42 rfl
   have q59 := Cash.Proof.mulL _ _ _ _ _ _ q57 q58 (@Cash.Proof.aj ℝ _ _ _)
   have q60 := Cash.L.posScaleD _ _ _ 2 q51 q59 (Cash.L.negD _ _ 1 q56 (Cash.L.packD _ _ q54))
   have q61 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q62 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
   have q63 := Cash.Proof.both _ _ _ _ _ _ _ q61 q62 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q64 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q63 q60)
   have q65 := @Cash.Proof.hpos ℝ q5 (⟨1063470799632879, 0, 24999999⟩) rfl
   have q66 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1063470799632879, 0, 24999999⟩) (⟨0, 1063470799632879, 24999999⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
   have q67 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨1063470799632879, 0, 24999999⟩) (⟨61370562, 0, 0⟩) q42 rfl
   have q68 := Cash.Proof.mulL _ _ _ _ _ _ q66 q67 (@Cash.Proof.aj ℝ _ _ _)
   have q69 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨1063470849632879, 0, 24999999⟩) (⟨0, 1063470799632879, 24999999⟩) (⟨2, 0, 0⟩) rfl
   have q70 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 61370564, 0⟩) (⟨61370562, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q71 := Cash.Proof.both _ _ _ _ _ _ _ q69 q70 (@Cash.Proof.aj ℝ _ _ _)
   have q72 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q46 q47 q50) (Cash.Proof.hmul _ _ _ _ _ q64 q65 q68) q71
   let q74 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q7) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre
     (log (rexp w)) 1 Cash.Proof.eps)))
   have q75 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q5 (rexp w)) (@Cash.Proof.normAtom ℝ q5 (log (rexp w)))
   have q76 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (rexp w)) 1 Cash.Proof.eps))
   have q77 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (log (rexp w)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q78 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q7)
   have q79 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q7)
   have q80 := Cash.Proof.both _ _ _ _ _ _ _ q38 (Cash.Proof.left1 _ _ _ _ _ q77 q78) q79
   have q81 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q37 q75 q11 q17 q76 q80
   have q82 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q83 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6)
   have q84 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (rexp w)) q82 q83
   have q85 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q84 (And.left (Cash.L.Rules.exp w))
   have q86 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q12 (Cash.L.weaken _ 1 3 rfl (Cash.L.packD _ _ q85))
   have q87 := @Cash.Proof.cLeaf ℝ q5 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q88 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (log (rexp w)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q89 := Cash.Proof.both _ _ _ _ _ _ _ q87 q88 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q90 := Cash.Proof.both _ _ _ _ _ _ _ q55 q89 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q92 := fun (q73 : Cash.L.D q74 3) => Cash.L.orClash _ _ _ _ q81 q86 (Cash.L.negD _ _ _ q90 q73)
   have q93 := @Cash.L.unpackD ℝ q5 q74 Cash.Proof.Kind.eq (Cash.L.refute _ _ q92)
   let q95 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log q3) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q9
   have q96 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) (@Cash.Proof.normAtom ℝ q5 (log q3))
   have q97 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
   have q98 := Cash.L.ratio _ _ _ _ _ _ (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) q37 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q97 q38
   have q99 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 1⟩ q8)
   have q100 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log q3) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q101 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (log q3) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q102 := Cash.Proof.both _ _ _ _ _ _ _ q101 q55 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q103 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 1⟩ q8)) 1 Cash.Proof.eps))
   have q104 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q96 q98 q99 q14 q100 (Cash.Proof.left0 _ _ _ _ _ q102 q103)
   have q105 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (log q3) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q106 := Cash.Proof.both _ _ _ _ _ _ _ q105 q38 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q107 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 1⟩ q8)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q108 := Cash.Proof.both _ _ _ _ _ _ _ q106 q107 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q110 := fun (q94 : Cash.L.D q95 3) => Cash.L.orClash _ _ _ _ q104 (@Cash.L.posScaleD ℝ _ _ _ _ 3 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) q14 (@Cash.L.weaken ℝ _ _ 1 3 rfl (Cash.L.packD _ _ q15))) (Cash.L.negD _ _ _ q108 q94)
   have q111 := @Cash.L.unpackD ℝ q5 q95 Cash.Proof.Kind.eq (Cash.L.refute _ _ q110)
   have q112 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q42 rfl
   have q113 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (log q3) 1 Cash.Proof.eps)
   have q114 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q113 (@Eq.refl Bool true)
   have q115 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q3) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q116 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 1⟩ q8)) 1 Cash.Proof.eps)
   have q117 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q116 (@Eq.refl Bool true)
   have q118 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q3) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 1⟩ q8)) 1 Cash.Proof.eps))
   have q119 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q114 q112 q115) q117 q118
   have q120 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ w _ _ _ _ (@Cash.Proof.normAtom ℝ _ w) (@Cash.Proof.normNat ℝ q5 2) (@Cash.Proof.ajs ℝ _ _ _))
     (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (log q3)) q105) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))) (And.right (Cash.L.Rules.exp (w + 2)))
   have q121 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre w 1 Cash.Proof.eps)
   have q122 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q121 rfl
   have q123 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) q113 rfl
   have q124 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (log q3) 1 Cash.Proof.eps))
   have q125 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (log q3) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre w 1 Cash.Proof.eps))
   have q126 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q19 q123 q124) q122 q125
   have q127 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) q126 (Cash.L.packD _ _ q120)
   have q128 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (log q3) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 1⟩
     (Cash.Proof.pre w 1 Cash.Proof.eps))) Cash.Proof.Kind.eq q127
   have q129 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) q121 rfl
   have q130 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
   have q131 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) q113 rfl
   have q132 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log q3) 1 Cash.Proof.eps))
   have q133 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log q3) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps))
   have q134 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q130 q131 q132) q129 q133
   have q135 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ w _ _ _ _ (@Cash.Proof.normAtom ℝ _ w) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (log (rexp w))) q88) (@Cash.Proof.aj ℝ _ _ _)) (And.right
     (Cash.L.Rules.exp w))
   have q136 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q128 q134) (Cash.L.unpackD _ _ (Cash.L.packD _ _ q135)) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
     (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have q137 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
   have q138 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q139 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q101 q137) q138
   have q140 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 1⟩ q8)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (rexp w)) 1 Cash.Proof.eps))
   have q141 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.node
     (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 1⟩ q8)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (rexp w)) 1 Cash.Proof.eps)))
   have q142 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ q111 q119) q136 (Cash.Proof.both _ _ _ _ _ _ _ q139 q140 q141)
   have q143 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q144 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q145 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 1⟩ q8)) 1 Cash.Proof.eps))
   have q146 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q7) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 1⟩ q8)) 1 Cash.Proof.eps))
   have q147 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q88 q145) q146
   have q148 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.node
     (Cash.Proof.leaf ⟨0, 1, 0⟩ q7) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 1⟩ q8)) 1 Cash.Proof.eps)))
   have q149 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q143 q144) q147 q148
   have q150 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q93 q142 q149
   have q151 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q72 q150 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ _ _ _
     (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azl ℝ _ _))
   have q153 := fun (q1 : ¬2 * rexp w ≤ q3 / 2) => have q25 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q24 (Cash.Proof.negLE _ _ _ q1) :); have q29 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) q28
     (Cash.L.packD _ _ q25) :); have q32 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q31 q29 :); have q34 := (fun (q4 : Cash.L.D q10 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q11 (@Cash.L.linkAtom ℝ _ _ _)
     (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q8 _ _ rfl) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.left1 ℝ _ _ q9 _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) _ _ _ _ q13 q16 q32 q4 rfl :);
     have q35 := (@Cash.L.unpackD ℝ q5 q10 Cash.Proof.Kind.gt (Cash.L.refute _ _ q34) :); have q152 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q35 q151 (@Cash.Proof.both ℝ _ _ q9 _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q7 _ _
     (@Eq.refl Bool true)) q107 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q152 :)
   exact Classical.byContradiction q153)

namespace Mask

variable {D : ℝ} {ι : K →+* F} {b : Band} {ℓ : ℝ} {m : ℕ} {w g : ℝ}
  [Spectrum.WAPI] [IsGalois ℚ K]

theorem copy {x y : Batch P K} (s : Mask ι D b ℓ m w g x) (c : x.Copy y) :
    Mask ι D b ℓ m w g y :=
  ⟨s.sealed.copy c, by rw [c.e]; exact s.entropy,c.h.trans s.height⟩


variable [Fintype N] [Nonempty N] [Laws P] {B : Finset (𝓞 K)}

/-- A single mask stain. -/
theorem dye {x v : Batch.On P K N} (s : Mask ι D b ℓ m w g x.batch)
    (pos : 0 < m) (wide : HR.rad K ≤ exp w) (hg : 1 ≤ g)
    (small : Small w B) (a : Uses B v.batch) :
    ∃ y : Batch.On P K N,
      Uses B y.batch ∧ y.batch.Tagged ι b m ∧
      v.desk.Carries v.signal y.desk y.signal ∧
      v.batch.e - m*b.ell - dimℚ K * m * exp (-g) / 4 ≤ y.batch.e ∧
      y.batch.h ≤ v.batch.h + m*b.mu*load K D ℓ m w g := by
  obtain ⟨y,tag,c,r,e,h⟩ := stain v (x := x) s.sealed.marked
  have u : Uses B y.batch := by
    intro z i
    obtain ⟨p,b⟩ := r z
    change y.signal z i ∈ B
    rw [b]
    exact a p i
  refine ⟨y,u,tag,c,?_,?_⟩
  · let δ := exp (-g) / 20
    let z := w+12*g + δ
    have cx : Cubic (w+12*g) x.signal := s.sealed.cubic
    have fit : exp (w+12*g) + exp (w+2) ≤ exp z := by
      have i : exp (w+2) ≤ exp (w+12*g) * δ := by (set_option backward.isDefEq.respectTransparency false in
                                                   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                   let q3 := rexp (w + 2)
                                                   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 10)
                                                   let q5 := rexp (w + 12 * g)
                                                   let q7 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                   let q8 := Cash.Proof.pre (log q3) 1 Cash.Proof.eps
                                                   let q9 := Cash.Proof.pre (rexp (-g)) 1 Cash.Proof.eps
                                                   let q10 := Cash.Proof.pre q5 1 q9
                                                   let q11 := Cash.Proof.leaf ⟨1, 0, 19⟩ q10
                                                   let q12 := Cash.Proof.pre (Cash.L.Lg q11) 1 Cash.Proof.eps
                                                   let q13 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
                                                   let q14 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) q13
                                                   have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 19⟩) (@Cash.Proof.epsR ℝ q7 q10) rfl
                                                   have q17 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q5 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q5) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                     (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (w + 12 * g)))
                                                   have q18 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                     (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (-g)))
                                                   have q20 := fun (q16 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q10) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ q9 q10 _ _ _ (@Cash.Proof.preL ℝ _ q5 _ q9 q9 1
                                                     (@Cash.Proof.epsL ℝ _ q9)) rfl) 1 1 _ (Cash.L.packD _ _ q17) (Cash.L.packD _ _ q18) q16 rfl
                                                   have q21 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 19⟩) rfl) q15 (Cash.L.refute _ _ q20)
                                                   have q22 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 18)
                                                   have q23 := Cash.Proof.mLeaf _ _ _ (⟨20, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                   have q24 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q7 20) q23
                                                   have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 19⟩) (@Cash.Proof.epsR ℝ q7 q9) rfl
                                                   have q26 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (rexp (-g))) q24 q25
                                                   have q27 := Eq.trans (@Cash.Rules.div_rule ℝ q7 (rexp (-g)) 20) q26
                                                   have q28 := Cash.Proof.preL q5 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q9)
                                                   have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 19⟩) q28 rfl
                                                   have q30 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q5) q27 q29
                                                   have q31 := @Cash.Proof.cLeaf ℝ q7 q10 (⟨1, 0, 19⟩) (⟨0, 1, 19⟩) rfl
                                                   have q32 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q3) (Cash.Proof.normNeg _ _ _ q30 q31) (@Cash.Proof.aj ℝ _ _ _)
                                                   let q34 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                                   have q35 := @Cash.Proof.cLeaf ℝ q7 q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q36 := @Cash.Proof.cLeaf ℝ q7 q10 (⟨0, 1, 19⟩) (⟨1, 0, 19⟩) rfl
                                                   have q37 := Cash.Proof.both _ _ _ _ _ _ _ q35 q36 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                   have q38 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q7 q3) (@Cash.Proof.normAtom ℝ q7 (log q3))
                                                   have q39 := @Cash.Proof.cLeaf ℝ q7 q34 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q40 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q34) q11 (Cash.Proof.leaf ⟨1, 0, 0⟩ q34) Cash.Proof.z q11 q39 (@Cash.Proof.azl ℝ q7 q11)
                                                   have q41 := @Cash.Proof.cLeaf ℝ q7 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   let q42 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
                                                   have q43 := Cash.Proof.left0 _ _ _ _ _ q41 (@Cash.Proof.azl ℝ q7 q42)
                                                   have q44 := @Cash.L.topD ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q34)
                                                   have q45 := @Cash.Proof.cLeaf ℝ q7 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q46 := @Cash.Proof.cLeaf ℝ q7 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   let q47 := Cash.Proof.leaf ⟨0, 1, 0⟩ q8
                                                   have q48 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) q13 q47 q42 Cash.Proof.z Cash.Proof.z Cash.Proof.z q45 q46 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                   have q52 := @Cash.Proof.hpos ℝ q7 (⟨100000000, 0, 69314718⟩) rfl
                                                   have q53 := @Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                   have q54 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q55 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                                   have q56 := Cash.L.log2Upper _ _ q53 (Cash.Proof.left1 _ _ _ _ _ q54 q55)
                                                   have q57 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                   have q58 := @Cash.Proof.epsR ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                   have q59 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q58 rfl
                                                   have q60 := Cash.Proof.mulL _ _ _ _ _ _ q57 q59 (@Cash.Proof.aj ℝ _ _ _)
                                                   have q61 := Cash.L.posScaleD _ _ _ 1 q52 q60 (Cash.L.packD _ _ q56)
                                                   have q62 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q61
                                                   have q63 := @Cash.Proof.hpos ℝ q7 (⟨10838073542149548129, 0, 26041562499⟩) rfl
                                                   have q64 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10838073542149548129, 0, 26041562499⟩) (⟨10838073542149548129, 0, 26041562499⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                   have q65 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨10838073542149548129, 0, 26041562499⟩) (⟨0, 50035311165120, 83332⟩) q58 rfl
                                                   have q66 := Cash.Proof.mulL _ _ _ _ _ _ q64 q65 (@Cash.Proof.aj ℝ _ _ _)
                                                   have q67 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q8) (@Eq.refl Bool true)
                                                   have q68 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                   let q69 := Cash.Proof.pre w 1 Cash.Proof.eps
                                                   have q70 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q7 q69) rfl
                                                   have q71 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 1⟩ q69)
                                                   let q72 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 1⟩ q69)
                                                   let q73 := Cash.Proof.leaf ⟨0, 1, 1⟩ q8
                                                   have q74 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q68 q70 q71) q67 (@Cash.Proof.aj ℝ q7 q72 q73)
                                                   have q75 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ q47 _ (@Cash.Proof.normAdd ℝ _ w _ _ _ _ (@Cash.Proof.normAtom ℝ _ w) (@Cash.Proof.normNat ℝ _ 2)
                                                     (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normNeg ℝ _ _ _ q47 (@Cash.Proof.normAtom ℝ q7 (log q3)) q45) (@Cash.Proof.aj ℝ _ _ q47)) (And.right (Cash.L.Rules.exp (w + 2)))
                                                   have q76 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) q74 (Cash.L.packD _ _ q75)
                                                   have q77 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q72 q73) Cash.Proof.Kind.eq q76
                                                   have q78 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q8) rfl
                                                   have q79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                   have q80 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q69) rfl
                                                   let q81 := Cash.Proof.leaf ⟨1, 0, 0⟩ q69
                                                   have q82 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q81
                                                   have q83 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q81) q47
                                                   have q84 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q79 q80 q82) q78 q83
                                                   let q86 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 19⟩ q9)) 1 Cash.Proof.eps
                                                   let q87 := Cash.Proof.leaf ⟨1, 0, 0⟩ q86
                                                   let q88 := Cash.Proof.pre (log (rexp (-g))) 1 Cash.Proof.eps
                                                   let q89 := Cash.Proof.leaf ⟨0, 1, 0⟩ q88
                                                   let q90 := Cash.Proof.node q87 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                     (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q89)
                                                   have q91 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 19⟩) (⟨20, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                   have q92 := @Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)
                                                   have q93 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨4, 0, 0⟩) (⟨20, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                   have q94 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                   have q95 := @Cash.Proof.aLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q96 := Cash.L.assemble _ _ _ _ _ _ q53 q53 (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) q94 q95
                                                   have q97 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2, 0, 0⟩
                                                     (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                   have q98 := Cash.L.assemble _ _ _ _ _ _ q92 q96 (@Cash.Proof.hpos ℝ q7 (⟨5, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q7 (⟨4, 0, 0⟩) rfl) q93 q97
                                                   have q99 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q100 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q101 := Cash.Proof.both _ _ _ _ _ _ _ q99 q100 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                   have q102 := Cash.L.ratio _ _ _ _ _ _ (@Cash.L.linkOne ℝ q7 Cash.L.Rules.realLaw) q98 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 19⟩) rfl) (@Cash.Proof.hpos ℝ q7 (⟨20, 0, 0⟩) rfl) q91 q101
                                                   have q103 := @Cash.Proof.cLeaf ℝ q7 q88 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q104 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                   have q105 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q106 := Cash.Proof.both _ _ _ _ _ _ _ q104 q105 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                   have q107 := Cash.Proof.both _ _ _ _ _ _ _ q106 q103 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                   have q108 := Cash.Proof.left1 _ _ _ _ _ q107 (@Cash.Proof.azr ℝ q7 q87)
                                                   have q109 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkGiven ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (rexp (-g))) (@Cash.Proof.normAtom ℝ _ _)) q102 (@Cash.L.linkAtom ℝ _ _ _) q25
                                                     (@Cash.Proof.ajs ℝ _ _ _) q108
                                                   have q111 := fun (q85 : Cash.L.D q90 3) => Cash.L.orClash _ _ _ _ q109 (@Cash.L.posScaleD ℝ _ _ _ _ 3 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 19⟩) rfl) q25 (@Cash.L.weaken ℝ _ _ 1 3
                                                     (@Eq.refl Bool true) (Cash.L.packD _ _ q18))) q85
                                                   have q112 := @Cash.L.unpackD ℝ q7 q90 Cash.Proof.Kind.eq (Cash.L.refute _ _ q111)
                                                   let q113 := Cash.Proof.node q81 q87
                                                   have q114 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q113
                                                   have q115 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q81 q87) q114
                                                   have q116 := @Cash.Proof.aj ℝ q7 q47 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                   let q117 := Cash.Proof.node q47 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                   have q118 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q117
                                                   let q119 := Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q117
                                                   have q120 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q116 q118) (@Cash.Proof.aj ℝ q7 q119 q89)
                                                   have q121 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q113) (Cash.Proof.node q119 q89)
                                                   have q122 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q77 q84) q112 (Cash.Proof.both _ _ _ _ _ _ _ q115 q120 q121)
                                                   have q123 := @Cash.Proof.aLeaf ℝ q7 Cash.Proof.eps (⟨10838073542149548129, 0, 26041562499⟩) (⟨2, 0, 0⟩) (⟨10838073594232673129, 0, 26041562499⟩) rfl
                                                   have q124 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨10838073594232673129, 0, 26041562499⟩ Cash.Proof.eps) q113
                                                   have q125 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q113 (Cash.Proof.leaf ⟨10838073542149548129, 0, 26041562499⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                                     ⟨10838073594232673129, 0, 26041562499⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨10838073594232673129, 0, 26041562499⟩ Cash.Proof.eps) q113) q123 q124
                                                   have q126 := @Cash.Proof.aLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50035311165120, 83332⟩) (⟨2, 0, 0⟩)
                                                     (⟨0, 50035310998454, 83332⟩) rfl
                                                   have q127 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 50035310998454, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q117
                                                   let q128 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 50035310998454, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q117
                                                   have q129 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q126 q127) (@Cash.Proof.aj ℝ q7 q128 q89)
                                                   have q130 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨10838073594232673129, 0, 26041562499⟩ Cash.Proof.eps) q113) (Cash.Proof.node q128 q89)
                                                   have q131 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ (Cash.Proof.hmul _ _ _ _ _ q62 q63 q66) q122 (Cash.Proof.both _ _ _ _ _ _ _ q125 q129 q130)
                                                   have q132 := @Cash.Proof.epsL ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                   have q133 := Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 0⟩) (⟨1, 0, 0⟩) (⟨83333, 0, 0⟩) q132 rfl
                                                   have q134 := @Cash.Proof.epsL ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                   have q135 := Cash.Proof.mLeaf _ _ _ (⟨193494, 0, 0⟩) (⟨1, 0, 0⟩) (⟨193494, 0, 0⟩) q134 rfl
                                                   have q136 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 83333, 0⟩) (⟨83333, 0, 0⟩) rfl
                                                   have q137 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨193494, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                   have q138 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q92 q53 (@Cash.Proof.hpos ℝ q7 (⟨5, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) q133 q135 (Cash.Proof.left1 _ _ _ _ _ q136 q137)
                                                     (@Eq.refl Bool true)
                                                   have q139 := Cash.Proof.mLeaf _ _ _ (⟨193494, 0, 0⟩) (⟨1, 0, 193493⟩) (⟨1, 0, 0⟩) q58 rfl
                                                   have q140 := @Cash.Proof.epsR ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                   have q141 := Cash.Proof.mLeaf _ _ _ (⟨0, 83333, 0⟩) (⟨1, 0, 193493⟩) (⟨0, 83333, 193493⟩) q140 rfl
                                                   have q142 := Cash.Proof.mulL _ _ _ _ _ _ q139 q141 (@Cash.Proof.aj ℝ _ _ _)
                                                   have q143 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 193493⟩) rfl) q142 (Cash.L.packD _ _ q138)
                                                   have q144 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                     ⟨0, 83333, 193493⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q143
                                                   have q145 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨193494, 0, 83332⟩) (⟨193494, 0, 83332⟩) q58 rfl
                                                   have q146 := Cash.Proof.mLeaf _ _ _ (⟨0, 83333, 193493⟩) (⟨193494, 0, 83332⟩) (⟨0, 1, 0⟩) q140 rfl
                                                   have q147 := Cash.Proof.mulL _ _ _ _ _ _ q145 q146 (@Cash.Proof.aj ℝ _ _ _)
                                                   have q148 := Cash.Proof.hmul _ _ _ _ _ q144 (@Cash.Proof.hpos ℝ q7 (⟨193494, 0, 83332⟩) rfl) q147
                                                   let q150 := Cash.Proof.pre (log q5) 1 Cash.Proof.eps
                                                   let q151 := Cash.Proof.leaf ⟨1, 0, 0⟩ q150
                                                   let q152 := Cash.Proof.node q87 (Cash.Proof.node q151 q13)
                                                   have q153 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q7 q5) (@Cash.Proof.normAtom ℝ q7 (log q5))
                                                   have q154 := @Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 19⟩ q9)
                                                   have q155 := @Cash.Proof.cLeaf ℝ q7 q86 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q156 := @Cash.Proof.cLeaf ℝ q7 q150 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   let q157 := Cash.Proof.leaf ⟨0, 1, 0⟩ q150
                                                   have q158 := @Cash.Proof.left0 ℝ _ q157 q42 q151 Cash.Proof.z q42 q156 (@Cash.Proof.azl ℝ q7 q42)
                                                   have q159 := Cash.Proof.both _ _ _ _ _ _ _ q155 q158 (@Cash.Proof.azl ℝ q7 q42)
                                                   have q160 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q153 q154 (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q11) q29 (@Cash.Proof.ajs ℝ q7 q151 q87) q159
                                                   have q161 := @Cash.Proof.cLeaf ℝ q7 q86 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q162 := @Cash.Proof.cLeaf ℝ q7 q150 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q163 := @Cash.Proof.both ℝ _ q151 q13 q157 q42 Cash.Proof.z Cash.Proof.z Cash.Proof.z q162 q46 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                   let q164 := Cash.Proof.leaf ⟨0, 1, 0⟩ q86
                                                   let q165 := Cash.Proof.node q157 q42
                                                   have q166 := @Cash.Proof.both ℝ _ q87 (Cash.Proof.node q151 q13) q164 q165 Cash.Proof.z Cash.Proof.z Cash.Proof.z q161 q163 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                   have q168 := fun (q149 : Cash.L.D q152 3) => Cash.L.orClash _ _ _ _ q160 (@Cash.L.posScaleD ℝ _ _ q11 _ 3 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 19⟩) rfl) q15 (@Cash.L.weaken ℝ _ _ 1 3
                                                     (@Eq.refl Bool true) (Cash.L.refute _ _ q20))) (Cash.L.negD _ _ _ q166 q149)
                                                   have q169 := @Cash.L.unpackD ℝ q7 q152 Cash.Proof.Kind.eq (Cash.L.refute _ _ q168)
                                                   have q170 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q86) (@Eq.refl Bool true)
                                                   have q171 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q150) (@Eq.refl Bool true)
                                                   have q172 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q12) (@Eq.refl Bool true)
                                                   have q173 := @Cash.Proof.mulL ℝ _ q151 q13 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q157 q42 q165 q171 q172 (@Cash.Proof.aj ℝ q7 q157 q42)
                                                   have q174 := @Cash.Proof.mulL ℝ _ q87 (Cash.Proof.node q151 q13) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q164 q165 (Cash.Proof.node q164 q165) q170 q173 (@Cash.Proof.aj ℝ q7 q164 q165)
                                                   have q175 := @Cash.Proof.hpos ℝ q7 (⟨50000000, 0, 34657358⟩) rfl
                                                   have q176 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                                   have q177 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                   have q178 := Cash.L.log2Lower _ _ q53 (Cash.Proof.left0 _ _ _ _ _ q176 q177)
                                                   have q179 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q180 := Cash.Proof.both _ _ _ _ _ _ _ q176 q179 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                   have q181 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                   have q182 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q58 rfl
                                                   have q183 := Cash.Proof.mulL _ _ _ _ _ _ q181 q182 (@Cash.Proof.aj ℝ _ _ _)
                                                   have q184 := Cash.L.posScaleD _ _ _ 2 q175 q183 (Cash.L.negD _ _ 1 q180 (Cash.L.packD _ _ q178))
                                                   have q185 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q186 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                                   have q187 := Cash.Proof.both _ _ _ _ _ _ _ q185 q186 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                   have q188 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q187 q184)
                                                   have q189 := @Cash.Proof.hpos ℝ q7 (⟨10838073307775485629, 0, 26041562499⟩) rfl
                                                   have q190 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10838073307775485629, 0, 26041562499⟩) (⟨0, 10838073307775485629, 26041562499⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                   have q191 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨10838073307775485629, 0, 26041562499⟩) (⟨50035310804960, 0, 83332⟩) q58 rfl
                                                   have q192 := Cash.Proof.mulL _ _ _ _ _ _ q190 q191 (@Cash.Proof.aj ℝ _ _ _)
                                                   have q193 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q169 q174) (Cash.Proof.hmul _ _ _ _ _ q188 q189 q192) (@Cash.Proof.both ℝ _ q164 q165 _ _ _ _ _
                                                     (@Cash.Proof.ajs ℝ _ q164 _) (@Cash.Proof.ajs ℝ _ q165 _) (@Cash.Proof.aj ℝ _ _ _))
                                                   have q194 := @Cash.Proof.aLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨193494, 0, 83332⟩) (⟨50035310804960, 0, 83332⟩)
                                                     (⟨50035310998454, 0, 83332⟩) rfl
                                                   have q195 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨50035310998454, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                     ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                   have q196 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨50035310998454, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                     (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q165
                                                   have q197 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q194 q195) q196
                                                   have q198 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 10838073307775485629, 26041562499⟩ Cash.Proof.eps) q164) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf
                                                     ⟨50035310998454, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                     ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q165)
                                                   have q199 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q148 q193 (Cash.Proof.right1 _ _ _ _ _ q197 q198)
                                                   let q200 := Cash.Proof.pre g 1 Cash.Proof.eps
                                                   have q201 := @Cash.Proof.cLeaf ℝ q7 q200 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q202 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 g) q201
                                                   let q203 := Cash.Proof.leaf ⟨0, 1, 0⟩ q200
                                                   have q204 := @Cash.Proof.cLeaf ℝ q7 q88 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q205 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 (log (rexp (-g)))) q204
                                                   have q206 := Cash.Proof.normSub _ _ _ _ _ q202 q205 (@Cash.Proof.ajs ℝ q7 q203 q89)
                                                   have q207 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q206 (And.right (Cash.L.Rules.exp (-g)))
                                                   have q208 := @Cash.Proof.cLeaf ℝ q7 q200 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q209 := Cash.Proof.both _ _ _ _ _ _ _ q103 q208 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                   let q210 := Cash.Proof.leaf ⟨1, 0, 0⟩ q88
                                                   have q211 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q210 (Cash.Proof.leaf ⟨1, 0, 0⟩ q200)) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q209 (Cash.L.packD _ _ q207))
                                                   have q212 := Cash.Proof.both _ _ _ _ _ _ _ q185 q208 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                   have q213 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q214 := Cash.Proof.both _ _ _ _ _ _ _ q213 q201 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                   have q215 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ g _ _ _ _ (@Cash.Proof.normAtom ℝ q7 g) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) q185)
                                                     (@Cash.Proof.ajs ℝ _ _ _)) hg
                                                   have q216 := Cash.L.negD _ _ 6 q212 (Cash.L.negD _ _ 5 q214 (Cash.L.packD _ _ q215))
                                                   have q217 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q200)) Cash.Proof.Kind.ge q216
                                                   have q218 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨11, 0, 0⟩) (⟨0, 11, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                   have q219 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨11, 0, 0⟩) (⟨11, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q200) rfl
                                                   have q220 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 11, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨11, 0, 0⟩ q200)
                                                   have q221 := Cash.Proof.hmul _ _ _ _ _ q217 (@Cash.Proof.hpos ℝ q7 (⟨11, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q218 q219 q220)
                                                   have q222 := Cash.Proof.mLeaf _ _ _ (⟨12, 0, 0⟩) (⟨1, 0, 0⟩) (⟨12, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q200) rfl
                                                   have q223 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q7 12) (@Cash.Proof.normAtom ℝ q7 g) q222
                                                   have q224 := @Cash.Proof.aj ℝ q7 q81 (Cash.Proof.leaf ⟨12, 0, 0⟩ q200)
                                                   have q225 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 w) q223 q224
                                                   have q226 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 (log q5)) q162
                                                   have q227 := Cash.Proof.normSub _ _ _ _ _ q225 q226 (@Cash.Proof.left1 ℝ _ q81 _ q157 _ _ (@Cash.Proof.aj ℝ _ _ q157) (@Cash.Proof.aj ℝ _ q81 _))
                                                   have q228 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q227 (And.right (Cash.L.Rules.exp (w + 12 * g)))
                                                   have q229 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q69) rfl
                                                   have q230 := Cash.Proof.mLeaf _ _ _ (⟨12, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 12, 0⟩) (@Cash.Proof.epsR ℝ q7 q200) rfl
                                                   have q231 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q150) rfl
                                                   have q232 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 12, 0⟩ q200) q151
                                                   have q233 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨12, 0, 0⟩ q200) q157 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 12, 0⟩ q200) q151 (Cash.Proof.node (Cash.Proof.leaf
                                                     ⟨0, 12, 0⟩ q200) q151) q230 q231 q232
                                                   let q234 := Cash.Proof.leaf ⟨0, 1, 0⟩ q69
                                                   have q235 := @Cash.Proof.aj ℝ q7 q234 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 12, 0⟩ q200) q151)
                                                   have q236 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q228)) (Cash.Proof.mulL _ _ _ _ _ _ q229 q233 q235)
                                                   have q237 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 11, 0⟩ Cash.Proof.eps) q234
                                                   have q238 := @Cash.Proof.aLeaf ℝ q7 q200 (⟨11, 0, 0⟩) (⟨0, 12, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q239 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨0, 12, 0⟩ q200) q151 (Cash.Proof.leaf ⟨11, 0, 0⟩ q200) q203 (Cash.Proof.node q203 q151) q238 (@Cash.Proof.aj ℝ q7 q203 q151)
                                                   let q240 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 11, 0⟩ Cash.Proof.eps) q234
                                                   have q241 := @Cash.Proof.aj ℝ q7 q240 (Cash.Proof.node q203 q151)
                                                   have q242 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q221 q236 (Cash.Proof.both _ _ _ _ _ _ _ q237 q239 q241)
                                                   have q243 := @Cash.Proof.right0 ℝ _ q203 q151 (Cash.Proof.leaf ⟨1, 0, 0⟩ q200) Cash.Proof.z q151 q201 (@Cash.Proof.azl ℝ q7 q151)
                                                   have q244 := @Cash.Proof.left1 ℝ _ q210 (Cash.Proof.leaf ⟨1, 0, 0⟩ q200) (Cash.Proof.node q203 q151) q151 (Cash.Proof.node q210 q151) q243 (@Cash.Proof.aj ℝ q7 q210 q151)
                                                   have q245 := @Cash.Proof.aj ℝ q7 q240 (Cash.Proof.node q210 q151)
                                                   have q246 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q211 q242 (Cash.Proof.right1 _ _ _ _ _ q244 q245)
                                                   have q247 := @Cash.Proof.aLeaf ℝ q7 Cash.Proof.eps (⟨0, 10838073307775485629, 26041562499⟩) (⟨0, 11, 0⟩) (⟨0, 10838073594232673129, 26041562499⟩) rfl
                                                   let q248 := Cash.Proof.node q234 q164
                                                   have q249 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 10838073594232673129, 26041562499⟩ Cash.Proof.eps) q248
                                                   have q250 := Cash.Proof.both _ _ _ _ _ _ _ q247 (@Cash.Proof.ajs ℝ q7 q164 q234) q249
                                                   let q251 := Cash.Proof.node q210 q42
                                                   have q252 := @Cash.Proof.right1 ℝ _ q210 q151 q165 q42 q251 q158 (@Cash.Proof.aj ℝ q7 q210 q42)
                                                   have q253 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨50035310998454, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                     (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q251
                                                   have q254 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 10838073594232673129, 26041562499⟩ Cash.Proof.eps) q248) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf
                                                     ⟨50035310998454, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                     ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q251)
                                                   have q255 := Cash.Proof.both _ _ _ _ _ _ _ q250 (Cash.Proof.left1 _ _ _ _ _ q252 q253) q254
                                                   have q256 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q199 q246 q255
                                                   have q257 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨10838073594232673129, 0, 26041562499⟩) (⟨0, 10838073594232673129, 26041562499⟩) rfl
                                                   have q258 := @Cash.Proof.cLeaf ℝ q7 q69 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q259 := Cash.Proof.both _ _ _ _ _ _ _ q258 q161 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                   have q260 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨10838073594232673129, 0, 26041562499⟩ Cash.Proof.eps) q113 (Cash.Proof.leaf
                                                     ⟨0, 10838073594232673129, 26041562499⟩ Cash.Proof.eps) q248 Cash.Proof.z Cash.Proof.z Cash.Proof.z q257 q259 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                   have q261 := Cash.Proof.right0 _ _ _ _ _ q103 (@Cash.Proof.azl ℝ q7 q42)
                                                   have q262 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50035310998454, 83332⟩) (⟨50035310998454, 0, 83332⟩) rfl
                                                   have q263 := @Cash.Proof.left1 ℝ _ q47 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩
                                                     (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) Cash.Proof.z q47 q105 (@Cash.Proof.azr ℝ q7 q47)
                                                   have q264 := Cash.Proof.both _ _ _ _ _ _ _ q262 q263 (@Cash.Proof.azl ℝ q7 q47)
                                                   have q265 := Cash.Proof.both _ _ _ _ _ _ _ q264 q261 (@Cash.Proof.aj ℝ q7 q47 q42)
                                                   have q266 := Cash.Proof.both _ _ _ _ _ _ _ q260 q265 (@Cash.Proof.azl ℝ q7 (Cash.Proof.node q47 q42))
                                                   have q267 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q131 q256 q266
                                                   have q269 := fun (q1 : ¬q3 ≤ q5 * δ) => have q33 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q32 (@Cash.Proof.negLE ℝ _ q3 _ q1) :); have q50 := (fun (q6 : Cash.L.D q14 6) =>
                                                     Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q11) q38 q40 q43 _ _ 2 5 q21 q44 (Cash.L.negD _ _ 1 q37 (Cash.L.packD _ _ q33)) (Cash.L.negD _ _ _ q48 q6)
                                                     (@Eq.refl Bool true) :); have q51 := (@Cash.L.unpackD ℝ q7 q14 Cash.Proof.Kind.gt (Cash.L.refute _ _ q50) :); have q268 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q51 q267 q48 :);
                                                     (Cash.Proof.hfalse q268 :)
                                                   exact Classical.byContradiction q269)
      unfold z; rw [exp_add (w+12*g)]
      (set_option backward.isDefEq.respectTransparency false in
       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 10)
       have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 18)
       have q10 := fun (q1 : ¬rexp (w + 12 * g) + rexp (w + 2) ≤ rexp (w + 12 * g) * rexp δ) => have q4 : (0 : ℝ) < (rexp (w + 12 * g)) := ((exp_pos (w + 12 * g)) :);
         have q6 : ((δ + 1) : ℝ) ≤ (rexp (rexp (-g) / 20)) := ((add_one_le_exp δ) :); have q7 : ((rexp (w + 2)) : ℝ) ≤ (rexp (w + 12 * g) * (rexp (-g) / 20)) := (i :);
         have q8 : ((rexp (w + 12 * g) * rexp δ) : ℝ) < (rexp (w + 12 * g) + rexp (w + 2)) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination (mul_nonneg (le_of_lt (sub_pos.mpr q4)) (sub_nonneg.mpr q6)) + q7 + q8 : (0 : ℝ) < 0) :)
       exact Classical.byContradiction q10)

    have loss : 4 * HR.rad K / exp z ≤ δ := by (set_option backward.isDefEq.respectTransparency false in
                                                rename_i qi1 qi2 _ _ _ _ _
                                                have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                                let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                let q5 := Cash.Proof.pre (rexp (-g)) 1 Cash.Proof.eps
                                                let q6 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 19⟩ q5)) 1 Cash.Proof.eps
                                                let q7 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                                                let q8 := Cash.Proof.pre (rexp z)⁻¹ 1 Cash.Proof.eps
                                                let q9 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (HR.rad K) 1 q8))) 1 Cash.Proof.eps
                                                let q10 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
                                                have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 19⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
                                                have q12 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                  (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (-g)))
                                                have q13 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 19⟩) rfl) q11 (Cash.L.packD _ _ q12)
                                                have q14 := @Cash.Rules.div_rule ℝ q4 (4 * HR.rad K) (rexp z)
                                                let q15 := Cash.Proof.pre (HR.rad K) 1 Cash.Proof.eps
                                                have q16 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q15) rfl
                                                have q17 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 4) (@Cash.Proof.normAtom ℝ q4 (HR.rad K)) q16
                                                have q18 := Cash.Proof.preL (HR.rad K) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q8)
                                                have q19 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) q18 rfl
                                                have q20 := Cash.Proof.normMul _ _ _ _ _ q17 (@Cash.Proof.normAtom ℝ q4 ((rexp z)⁻¹)) q19
                                                have q21 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 18)
                                                have q22 := Cash.Proof.mLeaf _ _ _ (⟨20, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                have q23 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q4 20) q22
                                                have q24 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp (-g))) q23 q11
                                                have q25 := Eq.trans (@Cash.Rules.div_rule ℝ q4 (rexp (-g)) 20) q24
                                                have q26 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 19⟩) (⟨0, 1, 19⟩) rfl
                                                have q27 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans q14 q20) (Cash.Proof.normNeg _ _ _ q25 q26) (@Cash.Proof.aj ℝ _ _ _)
                                                have q29 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 19⟩) (⟨1, 0, 3⟩) (⟨0, 1, 79⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
                                                have q30 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (HR.rad K) 1 q8)
                                                have q31 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) q30 (@Eq.refl Bool true)
                                                let q32 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (HR.rad K) 1 q8)
                                                have q33 := @Cash.Proof.aj ℝ q4 q32 (Cash.Proof.leaf ⟨0, 1, 79⟩ q5)
                                                have q35 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 79⟩) (⟨4, 0, 0⟩) (⟨0, 1, 19⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
                                                have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) q30 rfl
                                                have q37 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (HR.rad K) 1 q8)) (Cash.Proof.leaf ⟨0, 1, 19⟩ q5)
                                                have q39 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (HR.rad K) 1 q8))
                                                have q40 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 19⟩ q5)
                                                have q41 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 19⟩) (⟨1, 0, 19⟩) rfl
                                                have q42 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (HR.rad K) 1 q8))
                                                have q43 := @Cash.Proof.cLeaf ℝ q4 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q44 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9)
                                                have q45 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl) q36 (@Cash.L.topD ℝ q4 q32)
                                                have q46 := @Cash.Proof.cLeaf ℝ q4 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q47 := @Cash.Proof.cLeaf ℝ q4 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q48 := Cash.Proof.both _ _ _ _ _ _ _ q46 q47 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                have q52 := @Cash.Proof.hpos ℝ q4 (⟨100000000, 0, 69314718⟩) rfl
                                                have q53 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                have q54 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q55 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                                have q56 := Cash.L.log2Upper _ _ q53 (Cash.Proof.left1 _ _ _ _ _ q54 q55)
                                                have q57 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                have q58 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                have q59 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q58 rfl
                                                have q60 := Cash.Proof.mulL _ _ _ _ _ _ q57 q59 (@Cash.Proof.aj ℝ _ _ _)
                                                have q61 := Cash.L.posScaleD _ _ _ 1 q52 q60 (Cash.L.packD _ _ q56)
                                                have q62 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q61
                                                have q63 := @Cash.Proof.hpos ℝ q4 (⟨955668099684420556027, 0, 2083324999999⟩) rfl
                                                have q64 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨955668099684420556027, 0, 2083324999999⟩) (⟨955668099684420556027, 0, 2083324999999⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                have q65 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨955668099684420556027, 0, 2083324999999⟩) (⟨0, 55149504374932, 83332⟩) q58 rfl
                                                have q66 := Cash.Proof.mulL _ _ _ _ _ _ q64 q65 (@Cash.Proof.aj ℝ _ _ _)
                                                let q68 := Cash.Proof.pre (log (rexp (-g))) 1 Cash.Proof.eps
                                                let q69 := Cash.Proof.node (Cash.Proof.node q7 (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                  (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 1, 0⟩ q68)
                                                have q70 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 19⟩) (⟨20, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                have q71 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)
                                                have q72 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨4, 0, 0⟩) (⟨20, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                have q73 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                have q74 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                have q75 := Cash.L.assemble _ _ _ _ _ _ q53 q53 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q73 q74
                                                have q76 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre
                                                  (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                have q77 := Cash.L.assemble _ _ _ _ _ _ q71 q75 (@Cash.Proof.hpos ℝ q4 (⟨5, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl) q72 q76
                                                have q78 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                have q79 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q80 := Cash.Proof.both _ _ _ _ _ _ _ q78 q79 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                have q81 := Cash.L.ratio _ _ _ _ _ _ (@Cash.L.linkOne ℝ q4 Cash.L.Rules.realLaw) q77 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 19⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨20, 0, 0⟩) rfl) q70 q80
                                                have q82 := @Cash.Proof.cLeaf ℝ q4 q68 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q83 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                have q84 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q85 := Cash.Proof.both _ _ _ _ _ _ _ q83 q84 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                have q86 := Cash.Proof.left1 _ _ _ _ _ q85 (@Cash.Proof.azr ℝ q4 q7)
                                                have q87 := Cash.Proof.both _ _ _ _ _ _ _ q86 q82 (@Cash.Proof.azr ℝ q4 q7)
                                                have q88 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkGiven ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp (-g))) (@Cash.Proof.normAtom ℝ _ _)) q81 q40 q11 (@Cash.Proof.ajs ℝ _ _ _) q87
                                                have q90 := fun (q67 : Cash.L.D q69 3) => Cash.L.orClash _ _ _ _ q88 (@Cash.L.posScaleD ℝ _ _ _ _ 3 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 19⟩) rfl) q11 (@Cash.L.weaken ℝ _ _ 1 3 (@Eq.refl Bool true)
                                                  (Cash.L.packD _ _ q12))) q67
                                                have q91 := @Cash.L.unpackD ℝ q4 q69 Cash.Proof.Kind.eq (Cash.L.refute _ _ q90)
                                                have q92 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨955668099684420556027, 0, 2083324999999⟩ Cash.Proof.eps) q7
                                                have q93 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 55149504374932, 83332⟩) (⟨2, 0, 0⟩)
                                                  (⟨0, 55149504208266, 83332⟩) rfl
                                                have q94 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 55149504208266, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩
                                                  (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                have q95 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨955668099684420556027, 0, 2083324999999⟩ Cash.Proof.eps) q7) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 55149504208266, 83332⟩
                                                  (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                  ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                have q96 := Cash.Proof.both _ _ _ _ _ _ _ q92 (Cash.Proof.right0 _ _ _ _ _ q93 q94) q95
                                                have q97 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨955668099684420556027, 0, 2083324999999⟩ Cash.Proof.eps) q7) (Cash.Proof.node (Cash.Proof.leaf
                                                  ⟨0, 55149504208266, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                  ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 1, 0⟩ q68)
                                                have q98 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q62 q63 q66) q91 (Cash.Proof.right0 _ _ _ _ _ q96 q97)
                                                have q99 := And.right (And.right (Cash.L.Rules.inv (rexp z)))
                                                have q100 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 10)
                                                have q101 := @Cash.Proof.normAtom ℝ q4 (log (rexp (w + 12 * g + δ)))
                                                let q102 := Cash.Proof.pre (log (rexp (w + 12 * g + δ))) 1 Cash.Proof.eps
                                                have q103 := @Cash.Proof.cLeaf ℝ q4 q102 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q104 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (log (rexp z)⁻¹) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q105 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (log (rexp z)⁻¹)) q104
                                                have q106 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q102) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (rexp z)⁻¹) 1 Cash.Proof.eps))
                                                have q107 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q101 q103) q105 q106
                                                have q108 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q107 q99
                                                have q109 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (log (rexp z)⁻¹) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q110 := @Cash.Proof.cLeaf ℝ q4 q102 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q111 := Cash.Proof.both _ _ _ _ _ _ _ q109 q110 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                let q112 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (rexp z)⁻¹) 1 Cash.Proof.eps)
                                                have q113 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node q112 (Cash.Proof.leaf ⟨1, 0, 0⟩ q102)) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q111 (Cash.L.packD _ _ q108))
                                                have q114 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (log (rexp z)⁻¹) 1 Cash.Proof.eps)
                                                have q115 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q114 rfl
                                                have q116 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q102) rfl
                                                have q117 := Cash.Proof.mulL _ _ _ _ _ _ q115 q116 (@Cash.Proof.aj ℝ _ _ _)
                                                have q118 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                let q119 := Cash.Proof.pre g 1 Cash.Proof.eps
                                                have q120 := @Cash.Proof.cLeaf ℝ q4 q119 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q121 := Cash.Proof.both _ _ _ _ _ _ _ q118 q120 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                have q122 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q123 := @Cash.Proof.cLeaf ℝ q4 q119 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q124 := Cash.Proof.both _ _ _ _ _ _ _ q122 q123 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                have q125 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ g _ _ _ _ (@Cash.Proof.normAtom ℝ _ g) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) q118)
                                                  (@Cash.Proof.ajs ℝ _ _ _)) hg
                                                have q126 := Cash.L.negD _ _ 6 q121 (Cash.L.negD _ _ 5 q124 (Cash.L.packD _ _ q125))
                                                let q127 := Cash.Proof.leaf ⟨1, 0, 0⟩ q119
                                                have q128 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q127) Cash.Proof.Kind.ge q126
                                                have q129 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨11, 0, 0⟩) (⟨0, 11, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                have q130 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨11, 0, 0⟩) (⟨11, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q119) rfl
                                                have q131 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 11, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨11, 0, 0⟩ q119)
                                                have q132 := Cash.Proof.hmul _ _ _ _ _ q128 (@Cash.Proof.hpos ℝ q4 (⟨11, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q129 q130 q131)
                                                have q133 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.Proof.heqMul _ _ _ q113 q117) q132 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _)
                                                  (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                have q134 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                have q135 := Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 0⟩) (⟨1, 0, 0⟩) (⟨83333, 0, 0⟩) q134 rfl
                                                have q136 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                have q137 := Cash.Proof.mLeaf _ _ _ (⟨193494, 0, 0⟩) (⟨1, 0, 0⟩) (⟨193494, 0, 0⟩) q136 rfl
                                                have q138 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 83333, 0⟩) (⟨83333, 0, 0⟩) rfl
                                                have q139 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨193494, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                have q140 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q71 q53 (@Cash.Proof.hpos ℝ q4 (⟨5, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q135 q137 (Cash.Proof.left1 _ _ _ _ _ q138 q139)
                                                  (@Eq.refl Bool true)
                                                have q141 := Cash.Proof.mLeaf _ _ _ (⟨193494, 0, 0⟩) (⟨1, 0, 193493⟩) (⟨1, 0, 0⟩) q58 rfl
                                                have q142 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                have q143 := Cash.Proof.mLeaf _ _ _ (⟨0, 83333, 0⟩) (⟨1, 0, 193493⟩) (⟨0, 83333, 193493⟩) q142 rfl
                                                have q144 := Cash.Proof.mulL _ _ _ _ _ _ q141 q143 (@Cash.Proof.aj ℝ _ _ _)
                                                have q145 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 193493⟩) rfl) q144 (Cash.L.packD _ _ q140)
                                                have q146 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                  ⟨0, 83333, 193493⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q145
                                                have q147 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨193494, 0, 83332⟩) (⟨193494, 0, 83332⟩) q58 rfl
                                                have q148 := Cash.Proof.mLeaf _ _ _ (⟨0, 83333, 193493⟩) (⟨193494, 0, 83332⟩) (⟨0, 1, 0⟩) q142 rfl
                                                have q149 := Cash.Proof.mulL _ _ _ _ _ _ q147 q148 (@Cash.Proof.aj ℝ _ _ _)
                                                have q150 := Cash.Proof.hmul _ _ _ _ _ q146 (@Cash.Proof.hpos ℝ q4 (⟨193494, 0, 83332⟩) rfl) q149
                                                have q151 := @Cash.Proof.hpos ℝ q4 (⟨50000000, 0, 34657358⟩) rfl
                                                have q152 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                                have q153 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                have q154 := Cash.L.log2Lower _ _ q53 (Cash.Proof.left0 _ _ _ _ _ q152 q153)
                                                have q155 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q156 := Cash.Proof.both _ _ _ _ _ _ _ q152 q155 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                have q157 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                have q158 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q58 rfl
                                                have q159 := Cash.Proof.mulL _ _ _ _ _ _ q157 q158 (@Cash.Proof.aj ℝ _ _ _)
                                                have q160 := Cash.L.posScaleD _ _ _ 2 q151 q159 (Cash.L.negD _ _ 1 q156 (Cash.L.packD _ _ q154))
                                                have q161 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                                have q162 := Cash.Proof.both _ _ _ _ _ _ _ q118 q161 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                have q163 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q162 q160)
                                                have q164 := @Cash.Proof.hpos ℝ q4 (⟨955668076767845556027, 0, 2083324999999⟩) rfl
                                                have q165 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨955668076767845556027, 0, 2083324999999⟩) (⟨0, 955668076767845556027, 2083324999999⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                have q166 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨955668076767845556027, 0, 2083324999999⟩) (⟨55149503848106, 0, 83332⟩) q58 rfl
                                                have q167 := Cash.Proof.mulL _ _ _ _ _ _ q165 q166 (@Cash.Proof.aj ℝ _ _ _)
                                                have q168 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨193494, 0, 83332⟩) (⟨55149503848106, 0, 83332⟩)
                                                  (⟨55149504041600, 0, 83332⟩) rfl
                                                have q169 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨55149504041600, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                  ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                have q170 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 955668076767845556027, 2083324999999⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨55149504041600, 0, 83332⟩ (Cash.Proof.pre
                                                  (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                  ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                have q171 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q168 q169) q170
                                                have q172 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q150 (Cash.Proof.hmul _ _ _ _ _ q163 q164 q167) q171
                                                have q173 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨0, 11, 0⟩) (⟨0, 955668076767845556027, 2083324999999⟩) (⟨0, 955668099684420556027, 2083324999999⟩) rfl
                                                have q174 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (rexp z)⁻¹) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨11, 0, 0⟩ q119)) (Cash.Proof.node
                                                  (Cash.Proof.leaf ⟨55149504041600, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg
                                                  (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                have q175 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 955668099684420556027, 2083324999999⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log
                                                  (rexp z)⁻¹) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨11, 0, 0⟩ q119)) (Cash.Proof.node (Cash.Proof.leaf ⟨55149504041600, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))))
                                                have q176 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 955668099684420556027, 2083324999999⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩
                                                  (Cash.Proof.pre (log (rexp z)⁻¹) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨11, 0, 0⟩ q119)) (Cash.Proof.node (Cash.Proof.leaf ⟨55149504041600, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg
                                                  (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))))
                                                  (Cash.Proof.leaf ⟨0, 1, 0⟩ q102)
                                                have q177 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q173 q174 q175) q176
                                                have q178 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q133 q172 q177
                                                have q179 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨955668099684420556027, 0, 2083324999999⟩) (⟨0, 955668099684420556027, 2083324999999⟩) rfl
                                                have q180 := Cash.Proof.left0 _ _ _ _ _ q179 (@Cash.Proof.azl ℝ q4 q7)
                                                have q181 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 55149504208266, 83332⟩) (⟨55149504041600, 0, 83332⟩)
                                                  (⟨0, 2, 0⟩) rfl
                                                have q182 := Cash.Proof.both _ _ _ _ _ _ _ q181 q84 (@Cash.Proof.azr ℝ _ _)
                                                have q183 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (rexp z)⁻¹) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨11, 0, 0⟩ q119)) (Cash.Proof.leaf ⟨0, 2, 0⟩
                                                  (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                have q184 := @Cash.Proof.aj ℝ q4 q7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (rexp z)⁻¹) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨11, 0, 0⟩ q119))
                                                  (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                have q185 := Cash.Proof.both _ _ _ _ _ _ _ q180 (Cash.Proof.right1 _ _ _ _ _ q182 q183) q184
                                                have q186 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q68) (Cash.Proof.leaf ⟨0, 1, 0⟩ q102)
                                                have q187 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (rexp z)⁻¹) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                  ⟨11, 0, 0⟩ q119)) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q102)
                                                  (Cash.Proof.leaf ⟨0, 1, 0⟩ q68))
                                                have q188 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q98 q178 (Cash.Proof.both _ _ _ _ _ _ _ q185 q186 q187)
                                                let q189 := Cash.Proof.pre (log (rexp w)) 1 Cash.Proof.eps
                                                have q190 := @Cash.Proof.cLeaf ℝ q4 q189 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q191 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (log (rexp w))) q190
                                                have q192 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q189)
                                                have q193 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 w) q191 q192
                                                have q194 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q193 (And.right (Cash.L.Rules.exp w))
                                                have q195 := @Cash.Proof.cLeaf ℝ q4 q189 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q196 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre w 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q197 := Cash.Proof.both _ _ _ _ _ _ _ q195 q196 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                have q198 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q189) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps))) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q197
                                                  (Cash.L.packD _ _ q194))
                                                have q199 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q189) rfl
                                                have q200 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre w 1 Cash.Proof.eps)
                                                have q201 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q200 rfl
                                                have q202 := Cash.Proof.mulL _ _ _ _ _ _ q199 q201 (@Cash.Proof.aj ℝ _ _ _)
                                                let q204 := Cash.Proof.leaf ⟨1, 0, 0⟩ q15
                                                let q205 := Cash.Proof.pre (Cash.L.Lg q204) 1 Cash.Proof.eps
                                                let q206 := Cash.Proof.leaf ⟨1, 0, 0⟩ q205
                                                have q207 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (rexp w) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q208 := Cash.Proof.left1 _ _ _ _ _ q207 (@Cash.Proof.azr ℝ q4 q204)
                                                have q210 := Cash.Proof.left0 _ _ _ _ _ q122 (@Cash.Proof.azl ℝ q4 q204)
                                                have q211 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl)
                                                have q212 := @Cash.Proof.cLeaf ℝ q4 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q213 := Cash.Proof.both _ _ _ _ _ _ _ q118 q212 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                have q214 := @Cash.Proof.cLeaf ℝ q4 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q215 := Cash.Proof.both _ _ _ _ _ _ _ q122 q214 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                have q216 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q204 _ _ (@Cash.Proof.normAtom ℝ q4 (HR.rad K)) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                  (@Cash.Proof.normOne ℝ _) q118) (@Cash.Proof.ajs ℝ _ q204 _)) (@HR.one_le_rad _ _ qi2)
                                                have q217 := Cash.L.negD _ _ 6 q213 (Cash.L.negD _ _ 5 q215 (Cash.L.packD _ _ q216))
                                                have q219 := fun (q209 : Cash.L.D q204 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q204) (@Cash.L.linkOne ℝ q4 Cash.L.Rules.realLaw) q210
                                                  (@Cash.Proof.azr ℝ q4 q206) _ 1 5 _ q209 q211 q217 (@Cash.L.topD ℝ q4 q206) rfl
                                                have q220 := @Cash.L.topD ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp w) 1 Cash.Proof.eps))
                                                have q221 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (rexp w) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q222 := Cash.Proof.both _ _ _ _ _ _ _ q212 q221 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                have q223 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ q204 _ (@Cash.Proof.normAtom ℝ q4
                                                  (HR.rad K)) q214) (@Cash.Proof.ajs ℝ _ _ _)) wide
                                                have q225 := fun (q203 : Cash.L.D (Cash.Proof.node q206 (Cash.Proof.leaf ⟨0, 1, 0⟩ q189)) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q204)
                                                  (@Cash.L.linkGiven ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ q4 (log (rexp w)))) q208 (@Cash.Proof.left1 ℝ _ q206 _ _ _ q206 q195 (@Cash.Proof.azr ℝ _ q206)) _ _ 6 _
                                                  (Cash.L.refute _ _ q219) q220 (Cash.L.negD _ _ 5 q222 (Cash.L.packD _ _ q223)) q203 rfl
                                                have q226 := @Cash.Proof.cLeaf ℝ q4 q205 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q227 := Cash.Proof.both _ _ _ _ _ _ _ q226 q195 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                have q228 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q205) (Cash.Proof.leaf ⟨1, 0, 0⟩ q189)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q227 (Cash.L.refute _ _ q225))
                                                have q229 := Cash.Proof.mLeaf _ _ _ (⟨12, 0, 0⟩) (⟨1, 0, 11⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q119) rfl
                                                have q230 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 19⟩) (⟨1, 0, 11⟩) (⟨1, 0, 239⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
                                                have q231 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 11⟩) (⟨0, 1, 11⟩) (@Cash.Proof.epsR ℝ q4 q102) rfl
                                                have q232 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 11⟩) (⟨1, 0, 11⟩) q200 rfl
                                                have q233 := Cash.Proof.mulL _ _ _ _ _ _ q231 q232 (@Cash.Proof.aj ℝ _ _ _)
                                                have q234 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 11⟩ q102) (Cash.Proof.leaf ⟨1, 0, 11⟩ (Cash.Proof.pre w 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 239⟩ q5)
                                                have q235 := @Cash.Proof.aj ℝ q4 q127 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 11⟩ q102) (Cash.Proof.leaf ⟨1, 0, 11⟩ (Cash.Proof.pre w 1 Cash.Proof.eps))) (Cash.Proof.leaf
                                                  ⟨1, 0, 239⟩ q5))
                                                have q236 := Cash.Proof.mulL _ _ _ _ _ _ q229 (Cash.Proof.mulL _ _ _ _ _ _ q233 q230 q234) q235
                                                have q237 := Cash.Proof.mLeaf _ _ _ (⟨12, 0, 0⟩) (⟨1, 0, 0⟩) (⟨12, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q119) rfl
                                                have q238 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 12) (@Cash.Proof.normAtom ℝ q4 g) q237
                                                have q239 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨12, 0, 0⟩ q119)
                                                have q240 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 w) q238 q239
                                                have q241 := Cash.Proof.normAdd _ _ _ _ _ q240 q25 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                have q242 := Cash.Proof.normSub _ _ _ _ _ q241 (Cash.Proof.normNeg _ _ _ q101 q103) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _)
                                                  (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                have q243 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q242 (And.right (Cash.L.Rules.exp (w + 12 * g + δ)))
                                                have q244 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 11⟩) rfl) q236 (Cash.L.packD _ _ q243)
                                                have q245 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node q127 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 11⟩ q102) (Cash.Proof.leaf ⟨1, 0, 11⟩ (Cash.Proof.pre w 1 Cash.Proof.eps)))
                                                  (Cash.Proof.leaf ⟨1, 0, 239⟩ q5))) Cash.Proof.Kind.eq q244
                                                have q246 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 12, 0⟩) (⟨0, 12, 0⟩) (@Cash.Proof.epsR ℝ q4 q119) rfl
                                                have q247 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 239⟩) (⟨0, 12, 0⟩) (⟨0, 1, 19⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
                                                have q248 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 11⟩) (⟨0, 12, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q102) rfl
                                                have q249 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 11⟩) (⟨0, 12, 0⟩) (⟨0, 1, 0⟩) q200 rfl
                                                have q250 := Cash.Proof.mulL _ _ _ _ _ _ q248 q249 (@Cash.Proof.aj ℝ _ _ _)
                                                have q251 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q102) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 19⟩ q5)
                                                have q252 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 12, 0⟩ q119) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q102) (Cash.Proof.leaf ⟨0, 1, 0⟩
                                                  (Cash.Proof.pre w 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 19⟩ q5))
                                                have q253 := Cash.Proof.mulL _ _ _ _ _ _ q246 (Cash.Proof.mulL _ _ _ _ _ _ q250 q247 q251) q252
                                                have q254 := Cash.Proof.hadd _ _ _ _ _ q228 (Cash.Proof.heqMul _ _ _ q245 q253) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.right0 ℝ _ _ _ _ _ _
                                                  (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                have q255 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q102)
                                                have q256 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q102)
                                                have q257 := Cash.Proof.both _ _ _ _ _ _ _ q195 (Cash.Proof.right1 _ _ _ _ _ q196 q255) q256
                                                have q258 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q102) (Cash.Proof.leaf ⟨0, 1, 19⟩ q5)
                                                have q259 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 12, 0⟩ q119) (Cash.Proof.leaf ⟨0, 1, 0⟩ q205)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q102) (Cash.Proof.leaf
                                                  ⟨0, 1, 19⟩ q5))
                                                have q260 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q257 q258) q259
                                                have q261 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.Proof.heqMul _ _ _ q198 q202) q254 q260
                                                let q263 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨4, 0, 0⟩ q15)) 1 Cash.Proof.eps
                                                let q264 := Cash.Proof.node (Cash.Proof.node q206 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.leaf
                                                  ⟨0, 1, 0⟩ q263)
                                                have q265 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨4, 0, 0⟩ q15)
                                                have q266 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q206
                                                have q267 := @Cash.Proof.cLeaf ℝ q4 q205 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q268 := Cash.Proof.both _ _ _ _ _ _ _ q267 q78 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                have q269 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q263)
                                                have q270 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q75 (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q204) q265 q16 q266 (Cash.Proof.left0 _ _ _ _ _ q268 q269)
                                                have q271 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q15) rfl
                                                have q272 := @Cash.L.weaken ℝ _ q204 1 3 rfl (Cash.L.refute _ _ q219)
                                                have q273 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl) q271 q272
                                                have q275 := fun (q262 : Cash.L.D q264 3) => Cash.L.orClash _ _ _ _ q270 q273 (@Cash.L.negD ℝ _ q264 _ 3 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ q206 _ _ _ _ _ _ q226 q83
                                                  (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.cLeaf ℝ _ q263 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) q262)
                                                have q276 := @Cash.L.unpackD ℝ q4 q264 Cash.Proof.Kind.eq (Cash.L.refute _ _ q275)
                                                let q278 := Cash.Proof.node q112 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q263) q10)
                                                have q279 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ q4 ((rexp z)⁻¹)))
                                                  (@Cash.Proof.normAtom ℝ q4 (log (rexp z)⁻¹))
                                                have q280 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q263) q112
                                                have q281 := @Cash.Proof.cLeaf ℝ q4 q263 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q282 := Cash.Proof.both _ _ _ _ _ _ _ q109 (Cash.Proof.left0 _ _ _ _ _ q281 q44) q44
                                                have q283 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q265 q279 q39 q19 q280 q282
                                                have q286 := And.right (And.right (@Cash.Rules.inv_rule ℝ q4 (rexp z)))
                                                have q292 := @Cash.Proof.normAtom ℝ q4 (rexp (w + 12 * g + δ))
                                                have q293 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (rexp (w + 12 * g + δ)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q294 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (rexp (w + 12 * g + δ)) 1 Cash.Proof.eps))
                                                have q295 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) (Cash.Proof.normNeg _ _ _ q292 q293) q294
                                                have q297 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ q292 (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z))
                                                  (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (w + 12 * g + δ)))
                                                have q299 := fun (q291 : rexp z ≤ 0) => have q296 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q295 q291 :); have q298 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q296)
                                                  (Cash.L.negD _ _ 1 q293 (Cash.L.packD _ _ q297)) :); (Cash.L.botD _ q298 :)
                                                have q300 := fun (q285 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) 6) => have q290 := (fun (q287 : 0 < (rexp z)⁻¹) => have q288 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _
                                                  (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 ((rexp z)⁻¹)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q4 Cash.Proof.z))
                                                  (@Cash.Proof.azr ℝ _ _)) q287 :); have q289 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q288) q285 :); (Cash.L.botD _ q289 :) :); (Or.elim (And.left q286) q290 q299 :)
                                                have q301 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q18 rfl
                                                have q303 := fun (q284 : Cash.L.D q32 6) => Cash.L.Product.conflict _ _ _ q301 _ _ _ (Cash.L.refute _ _ q219) (Cash.L.refute _ _ q300) q284 (@Eq.refl Bool true)
                                                have q304 := @Cash.L.weaken ℝ _ q32 1 3 rfl (Cash.L.refute _ _ q303)
                                                have q305 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl) q36 q304
                                                have q306 := @Cash.Proof.cLeaf ℝ q4 q263 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q307 := Cash.Proof.both _ _ _ _ _ _ _ q306 q47 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                have q308 := Cash.Proof.both _ _ _ _ _ _ _ q104 q307 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                have q310 := fun (q277 : Cash.L.D q278 3) => Cash.L.orClash _ _ _ _ q283 q305 (Cash.L.negD _ _ _ q308 q277)
                                                have q311 := @Cash.L.unpackD ℝ q4 q278 Cash.Proof.Kind.eq (Cash.L.refute _ _ q310)
                                                have q312 := Cash.Proof.hadd _ _ _ _ _ q276 q311 (@Cash.Proof.both ℝ _ _ _ q112 _ _ q10 _ (@Cash.Proof.ajs ℝ _ _ q112) (@Cash.Proof.right0 ℝ _ _ q10 _ _ q10 q281 (@Cash.Proof.azl ℝ _ q10))
                                                  (@Cash.Proof.aj ℝ _ _ q10))
                                                have q313 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 g) q123
                                                have q314 := @Cash.Proof.cLeaf ℝ q4 q68 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q315 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (log (rexp (-g)))) q314
                                                have q316 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q119) (Cash.Proof.leaf ⟨0, 1, 0⟩ q68)
                                                have q317 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q313 q315 q316) (And.right (Cash.L.Rules.exp (-g)))
                                                have q318 := Cash.L.negD _ _ 4 (@Cash.Proof.both ℝ _ _ _ q127 _ _ _ _ q120 q82 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (Cash.L.packD _ _ q317)
                                                have q319 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node q127 (Cash.Proof.leaf ⟨1, 0, 0⟩ q68)) Cash.Proof.Kind.eq q318
                                                have q320 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q312 q319 (@Cash.Proof.both ℝ _ _ q10 q127 _ _ _ _ (@Cash.Proof.left0 ℝ _ q112 _ q127 _ _ (@Cash.Proof.aj ℝ _ q112 q127)
                                                  (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ q10 _) (@Cash.Proof.aj ℝ _ _ _))
                                                have q321 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q320 (@Cash.Proof.hmul ℝ _ _ _ _ _ _ (@Cash.L.unpackD ℝ _ _ _ (Cash.L.packD _ _ q12)) (@Cash.Proof.hpos ℝ q4
                                                  (⟨1, 0, 19⟩) rfl) q11) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                have q322 := @Cash.Proof.aLeaf ℝ q4 q119 (⟨0, 12, 0⟩) (⟨1, 0, 0⟩) (⟨0, 11, 0⟩) rfl
                                                have q323 := @Cash.Proof.aj ℝ q4 q112 (Cash.Proof.leaf ⟨0, 11, 0⟩ q119)
                                                have q324 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                have q325 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q112 (Cash.Proof.leaf ⟨0, 11, 0⟩ q119)) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                have q326 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q322 q323) (Cash.Proof.right0 _ _ _ _ _ q267 q324) q325
                                                have q327 := @Cash.Proof.azr ℝ q4 (Cash.Proof.node q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q68))
                                                have q328 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q102) (Cash.Proof.node q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q68))
                                                have q329 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q41 q327) q328
                                                have q330 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.node q112 (Cash.Proof.leaf ⟨0, 11, 0⟩ q119)) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q102) (Cash.Proof.node q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q68)))
                                                have q331 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q261 q321 (Cash.Proof.both _ _ _ _ _ _ _ q326 q329 q330)
                                                have q332 := @Cash.Proof.cLeaf ℝ q4 q119 (⟨11, 0, 0⟩) (⟨0, 11, 0⟩) rfl
                                                have q333 := Cash.Proof.both _ _ _ _ _ _ _ q109 q332 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                have q334 := Cash.Proof.both _ _ _ _ _ _ _ q333 q78 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                have q335 := Cash.Proof.left1 _ _ _ _ _ q334 (@Cash.Proof.azr ℝ q4 q7)
                                                have q336 := Cash.Proof.both _ _ _ _ _ _ _ q335 (@Cash.Proof.both ℝ _ _ _ _ _ _ q10 q10 q110 (@Cash.Proof.right1 ℝ _ q10 _ _ _ q10 q82 (@Cash.Proof.azr ℝ _ q10)) (@Cash.Proof.azl ℝ _ q10))
                                                  (@Cash.Proof.aj ℝ q4 q7 q10)
                                                have q337 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q188 q331 q336
                                                have q339 := fun (q1 : ¬4 * HR.rad K / rexp z ≤ δ) => have q28 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q27 (Cash.Proof.negLE _ _ _ q1) :); have q34 := (Cash.L.posScaleD _ _ _ 1
                                                  (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 3⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q31 q29 q33) (Cash.L.packD _ _ q28) :); have q38 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl)
                                                  (Cash.Proof.mulL _ _ _ _ _ _ q36 q35 q37) q34 :); have q50 := (fun (q3 : Cash.L.D (Cash.Proof.node q7 q10) 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q39 q40
                                                  (Cash.Proof.left1 _ _ _ _ _ q41 q42) (Cash.Proof.left0 _ _ _ _ _ q43 q44) _ _ _ 6 q45 q13 q38 (Cash.L.negD _ _ _ q48 q3) (@Eq.refl Bool true) :); have q51 := (@Cash.L.unpackD ℝ q4
                                                  (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q6) (Cash.Proof.leaf ⟨1, 0, 0⟩ q9)) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q48 (Cash.L.refute _ _ q50)) :);
                                                  have q338 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q51 q337 (@Cash.Proof.both ℝ _ _ _ q7 q10 _ _ _ q43 (@Cash.Proof.cLeaf ℝ _ q9 _ _ (@Eq.refl Bool true))
                                                  (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q338 :)
                                                exact Classical.byContradiction q339)
    have bnd := (cx.joined (small.cubic (x := v) a) fit).cap (x.desk.pair v.desk)
      (by (set_option backward.isDefEq.respectTransparency false in
           rename_i qi1 qi2 _ _ _ _ _
           have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
           let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
           let q5 := Cash.Proof.pre (log (rexp w)) 1 Cash.Proof.eps
           let q6 := Cash.Proof.pre (HR.rad K) 1 Cash.Proof.eps
           let q7 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
           let q8 := Cash.Proof.pre (Cash.L.Lg q7) 1 Cash.Proof.eps
           let q9 := Cash.Proof.leaf ⟨0, 1, 0⟩ q8
           let q10 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q5) q9
           have q11 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (rexp w) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
           have q12 := Cash.Proof.left0 _ _ _ _ _ q11 (@Cash.Proof.azl ℝ q4 q7)
           have q14 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
           have q15 := Cash.Proof.left0 _ _ _ _ _ q14 (@Cash.Proof.azl ℝ q4 q7)
           have q16 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl)
           have q17 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q18 := @Cash.Proof.cLeaf ℝ q4 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
           have q19 := Cash.Proof.both _ _ _ _ _ _ _ q17 q18 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
           have q20 := @Cash.Proof.cLeaf ℝ q4 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q21 := Cash.Proof.both _ _ _ _ _ _ _ q14 q20 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
           have q22 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q7 _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) q17) (@Cash.Proof.ajs ℝ _ q7 _))
             (@HR.one_le_rad _ _ qi2)
           have q23 := Cash.L.negD _ _ 6 q19 (Cash.L.negD _ _ 5 q21 (Cash.L.packD _ _ q22))
           have q25 := fun (q13 : Cash.L.D q7 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q7) (@Cash.L.linkOne ℝ q4 Cash.L.Rules.realLaw) q15 (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q13 q16 q23
             (@Cash.L.topD ℝ _ _) rfl
           have q26 := @Cash.L.topD ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp w) 1 Cash.Proof.eps))
           have q27 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (rexp w) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q28 := Cash.Proof.both _ _ _ _ _ _ _ q27 q18 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
           have q29 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ q7 _ (@Cash.Proof.normAtom ℝ _ _) q20) (@Cash.Proof.aj ℝ _ _ _)) wide
           have q30 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp w)) (@Cash.Proof.normAtom ℝ q4 (log (rexp w)))
           have q31 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
           let q32 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
           have q33 := Cash.Proof.left0 _ _ _ _ _ q31 (@Cash.Proof.azl ℝ q4 q32)
           have q34 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q35 := @Cash.Proof.cLeaf ℝ q4 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
           let q36 := Cash.Proof.leaf ⟨0, 1, 0⟩ q5
           have q37 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q5) q9 q36 q32 Cash.Proof.z Cash.Proof.z Cash.Proof.z q34 q35 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
           have q39 := fun (q3 : Cash.L.D q10 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q7) q30 q12 q33 _ _ 6 1 (Cash.L.refute _ _ q25) q26 (Cash.L.negD _ _ 5 q28 (Cash.L.packD _ _ q29))
             (Cash.L.negD _ _ _ q37 q3) (@Eq.refl Bool true)
           have q40 := @Cash.L.unpackD ℝ q4 q10 Cash.Proof.Kind.ge (Cash.L.refute _ _ q39)
           have q41 := @Cash.Proof.hpos ℝ q4 (⟨100000000, 0, 69314718⟩) rfl
           have q42 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
           have q43 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
           have q44 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
           have q45 := Cash.L.log2Upper _ _ q42 (Cash.Proof.left1 _ _ _ _ _ q43 q44)
           have q46 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
           have q47 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
           have q48 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q47 rfl
           have q49 := Cash.Proof.mulL _ _ _ _ _ _ q46 q48 (@Cash.Proof.aj ℝ _ _ _)
           have q50 := Cash.L.posScaleD _ _ _ 1 q41 q49 (Cash.L.packD _ _ q45)
           have q51 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
             ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q50
           have q52 := @Cash.Proof.hpos ℝ q4 (⟨18392150599632879, 0, 24999999⟩) rfl
           have q53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨18392150599632879, 0, 24999999⟩) (⟨18392150599632879, 0, 24999999⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
           have q54 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨18392150599632879, 0, 24999999⟩) (⟨0, 1061370564, 0⟩) q47 rfl
           have q55 := Cash.Proof.mulL _ _ _ _ _ _ q53 q54 (@Cash.Proof.aj ℝ _ _ _)
           have q56 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q4 Cash.Proof.z))
             (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (-g)))
           let q57 := Cash.Proof.pre (rexp (-g)) 1 Cash.Proof.eps
           have q58 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 19⟩) (@Cash.Proof.epsR ℝ q4 q57) rfl
           have q59 := Cash.Proof.hmul _ _ _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q56)) (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 19⟩) rfl) q58
           let q61 := Cash.Proof.leaf ⟨4, 0, 0⟩ q6
           let q62 := Cash.Proof.pre (Cash.L.Lg q61) 1 Cash.Proof.eps
           let q63 := Cash.Proof.leaf ⟨1, 0, 0⟩ q62
           let q64 := Cash.Proof.node (Cash.Proof.node q63 (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q9
           have q65 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q6) rfl
           have q66 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
           have q67 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
           have q68 := Cash.L.assemble _ _ _ _ _ _ q42 q42 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q66 q67
           have q69 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q32
           have q70 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
           have q71 := Cash.Proof.left1 _ _ _ _ _ q70 (@Cash.Proof.azr ℝ q4 q63)
           have q72 := Cash.Proof.both _ _ _ _ _ _ _ q71 q35 (@Cash.Proof.azr ℝ q4 q63)
           have q73 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q68 (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q7) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q61) q65 q69 q72
           have q74 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q6) rfl
           have q75 := @Cash.L.weaken ℝ _ q7 1 3 rfl (Cash.L.refute _ _ q25)
           have q76 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl) q74 q75
           have q77 := fun (q60 : Cash.L.D q64 3) => Cash.L.orClash _ _ _ _ q73 q76 q60
           have q78 := @Cash.L.unpackD ℝ q4 q64 Cash.Proof.Kind.eq (Cash.L.refute _ _ q77)
           have q79 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q8) (@Eq.refl Bool true)
           have q80 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q62) (@Eq.refl Bool true)
           have q81 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q47 rfl
           let q82 := Cash.Proof.leaf ⟨0, 1, 0⟩ q62
           have q83 := @Cash.Proof.aj ℝ q4 q82 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
           have q84 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q82 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q32
           have q85 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q80 q81 q83) q79 q84
           have q86 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q59 (Cash.Proof.heqMul _ _ _ q78 q85) (@Cash.Proof.right1 ℝ _ _ q32 _ _ _ (@Cash.Proof.aj ℝ _ _ q32) (@Cash.Proof.aj ℝ _ _ _))
           have q87 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1061370564, 0⟩) (⟨2, 0, 0⟩) (⟨0, 1061370562, 0⟩) rfl
           have q88 := @Cash.Proof.aj ℝ q4 q82 (Cash.Proof.leaf ⟨0, 1061370562, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
           let q89 := Cash.Proof.node q82 (Cash.Proof.leaf ⟨0, 1061370562, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
           have q90 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨18392150599632879, 0, 24999999⟩ Cash.Proof.eps) q89
           have q91 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q87 q88) q90
           let q92 := Cash.Proof.leaf ⟨1, 0, 19⟩ q57
           have q93 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨18392150599632879, 0, 24999999⟩ Cash.Proof.eps) q89) (Cash.Proof.node q92 q32)
           have q94 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q51 q52 q55) q86 (Cash.Proof.right0 _ _ _ _ _ q91 q93)
           have q95 := @Cash.Proof.hpos ℝ q4 (⟨50000000, 0, 34657358⟩) rfl
           have q96 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
           have q97 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
           have q98 := Cash.L.log2Lower _ _ q42 (Cash.Proof.left0 _ _ _ _ _ q96 q97)
           have q99 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q100 := Cash.Proof.both _ _ _ _ _ _ _ q96 q99 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
           have q101 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
           have q102 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q47 rfl
           have q103 := Cash.Proof.mulL _ _ _ _ _ _ q101 q102 (@Cash.Proof.aj ℝ _ _ _)
           have q104 := Cash.L.posScaleD _ _ _ 2 q95 q103 (Cash.L.negD _ _ 1 q100 (Cash.L.packD _ _ q98))
           have q105 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
           have q106 := Cash.Proof.both _ _ _ _ _ _ _ q17 q105 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
           have q107 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
             ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q106 q104)
           have q108 := @Cash.Proof.hpos ℝ q4 (⟨18392150299632879, 0, 24999999⟩) rfl
           have q109 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨18392150299632879, 0, 24999999⟩) (⟨0, 18392150299632879, 24999999⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
           have q110 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨18392150299632879, 0, 24999999⟩) (⟨1061370562, 0, 0⟩) q47 rfl
           have q111 := Cash.Proof.mulL _ _ _ _ _ _ q109 q110 (@Cash.Proof.aj ℝ _ _ _)
           let q112 := Cash.Proof.pre g 1 Cash.Proof.eps
           have q113 := Cash.Proof.mLeaf _ _ _ (⟨12, 0, 0⟩) (⟨1, 0, 0⟩) (⟨12, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q112) rfl
           have q114 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 12) (@Cash.Proof.normAtom ℝ q4 g) q113
           let q115 := Cash.Proof.leaf ⟨12, 0, 0⟩ q112
           have q116 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps)) q115
           have q117 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 w) q114 q116
           have q118 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 18)
           have q119 := Cash.Proof.mLeaf _ _ _ (⟨20, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
           have q120 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q4 20) q119
           have q121 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp (-g))) q120 q58
           have q122 := Eq.trans (@Cash.Rules.div_rule ℝ q4 (rexp (-g)) 20) q121
           have q123 := Cash.Proof.normAdd _ _ _ _ _ q117 q122 (@Cash.Proof.left1 ℝ _ _ q115 q92 _ _ (@Cash.Proof.ajs ℝ _ q115 q92) (@Cash.Proof.aj ℝ _ _ _))
           have q124 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 10)
           let q125 := rexp (w + 12 * g + δ)
           let q126 := log q125
           let q127 := Cash.Proof.pre q126 1 Cash.Proof.eps
           have q128 := @Cash.Proof.cLeaf ℝ q4 q127 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q129 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q126) q128
           let q130 := Cash.Proof.leaf ⟨0, 1, 0⟩ q127
           let q131 := Cash.Proof.node q115 q130
           have q132 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q115 q130) (@Cash.Proof.aj ℝ q4 q92 q131)
           have q133 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps)) (Cash.Proof.node q92 q131)
           have q134 := Cash.Proof.normSub _ _ _ _ _ q123 q129 (Cash.Proof.left1 _ _ _ _ _ q132 q133)
           have q135 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q134 (And.right (Cash.L.Rules.exp (w + 12 * g + δ)))
           have q136 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre w 1 Cash.Proof.eps)
           have q137 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q136 rfl
           have q138 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 19⟩) (⟨0, 1, 0⟩) (⟨0, 1, 19⟩) (@Cash.Proof.epsR ℝ q4 q57) rfl
           have q139 := Cash.Proof.mLeaf _ _ _ (⟨12, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 12, 0⟩) (@Cash.Proof.epsR ℝ q4 q112) rfl
           have q140 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q127) (@Eq.refl Bool true)
           let q141 := Cash.Proof.leaf ⟨1, 0, 0⟩ q127
           have q142 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 12, 0⟩ q112) q141
           let q143 := Cash.Proof.leaf ⟨0, 1, 19⟩ q57
           have q144 := @Cash.Proof.aj ℝ q4 q143 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 12, 0⟩ q112) q141)
           have q145 := Cash.Proof.mulL _ _ _ _ _ _ q138 (Cash.Proof.mulL _ _ _ _ _ _ q139 q140 q142) q144
           have q146 := Cash.Proof.mulL _ _ _ _ _ _ q137 q145 (@Cash.Proof.aj ℝ _ _ _)
           have q147 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q135)) q146
           have q148 := @Cash.Proof.cLeaf ℝ q4 q112 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
           have q149 := Cash.Proof.both _ _ _ _ _ _ _ q17 q148 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
           have q150 := @Cash.Proof.cLeaf ℝ q4 q112 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q151 := Cash.Proof.both _ _ _ _ _ _ _ q14 q150 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
           have q152 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ g _ _ _ _ (@Cash.Proof.normAtom ℝ q4 g) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) q17) (@Cash.Proof.ajs ℝ _ _ _)) hg
           have q153 := Cash.L.negD _ _ 6 q149 (Cash.L.negD _ _ 5 q151 (Cash.L.packD _ _ q152))
           have q154 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q112)) Cash.Proof.Kind.ge q153
           have q155 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨12, 0, 0⟩) (⟨0, 12, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
           have q156 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨12, 0, 0⟩) (⟨12, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q112) rfl
           have q157 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 12, 0⟩ Cash.Proof.eps) q115
           have q158 := Cash.Proof.hmul _ _ _ _ _ q154 (@Cash.Proof.hpos ℝ q4 (⟨12, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q155 q156 q157)
           have q159 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ w _ _ q36 _ (@Cash.Proof.normAtom ℝ q4 w) (@Cash.Proof.normNeg ℝ _ _ _ q36 (@Cash.Proof.normAtom ℝ q4 (log (rexp w))) q34)
             (@Cash.Proof.aj ℝ _ _ q36)) (And.right (Cash.L.Rules.exp w))
           have q160 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q158 (Cash.L.unpackD _ _ (Cash.L.packD _ _ q159)) (@Cash.Proof.both ℝ _ _ q115 _ q36 _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.ajs ℝ _ q115 q36) (@Cash.Proof.aj ℝ _ _ _))
           let q162 := Cash.Proof.node q63 q130
           have q163 := @Cash.Proof.cLeaf ℝ q4 q127 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
           have q164 := @Cash.Proof.left1 ℝ _ q63 q130 q141 Cash.Proof.z q63 q163 (@Cash.Proof.azr ℝ q4 q63)
           have q165 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl) q74 (@Cash.L.topD ℝ q4 q7)
           have q166 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q125 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q125) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q4 Cash.Proof.z))
             (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (w + 12 * g + δ)))
           have q167 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 4) (@Cash.Proof.normAtom ℝ q4 (HR.rad K)) q65
           let q168 := Cash.Proof.pre q125 1 Cash.Proof.eps
           have q169 := @Cash.Proof.cLeaf ℝ q4 q168 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q170 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q125) q169
           have q171 := @Cash.Proof.aj ℝ q4 q61 (Cash.Proof.leaf ⟨0, 1, 0⟩ q168)
           have q173 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q6) rfl
           have q174 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR ℝ q4 q168) (@Eq.refl Bool true)
           have q175 := @Cash.Proof.aj ℝ q4 q7 (Cash.Proof.leaf ⟨0, 1, 3⟩ q168)
           have q177 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 3⟩) (⟨4, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q168) rfl
           have q178 := @Cash.Proof.mulL ℝ _ q7 (Cash.Proof.leaf ⟨0, 1, 3⟩ q168) (Cash.Proof.leaf ⟨4, 0, 0⟩ Cash.Proof.eps) q61 (Cash.Proof.leaf ⟨0, 1, 0⟩ q168) (Cash.Proof.node q61 (Cash.Proof.leaf ⟨0, 1, 0⟩ q168)) q74 q177 q171
           have q180 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q4 q125) (@Cash.Proof.normAtom ℝ q4 q126)
           have q181 := @Cash.Proof.cLeaf ℝ q4 q168 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
           have q182 := @Cash.Proof.left1 ℝ _ q61 (Cash.Proof.leaf ⟨0, 1, 0⟩ q168) (Cash.Proof.leaf ⟨1, 0, 0⟩ q168) Cash.Proof.z q61 q181 (@Cash.Proof.azr ℝ q4 q61)
           have q187 := @Cash.Proof.cLeaf ℝ q4 q112 (⟨0, 12, 0⟩) (⟨12, 0, 0⟩) rfl
           have q188 := Cash.Proof.both _ _ _ _ _ _ _ q187 q128 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
           have q189 := @Cash.Proof.left1 ℝ _ q143 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 12, 0⟩ q112) q141) q131 Cash.Proof.z q143 q188 (@Cash.Proof.azr ℝ q4 q143)
           have q190 := Cash.Proof.right1 _ _ _ _ _ q189 (@Cash.Proof.aj ℝ q4 q36 q143)
           have q191 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre w 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
           have q192 := Cash.Proof.right0 _ _ _ _ _ q191 (@Cash.Proof.azl ℝ q4 q63)
           have q193 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 12, 0⟩ Cash.Proof.eps) q63
           let q194 := Cash.Proof.node q36 q143
           have q195 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 12, 0⟩ Cash.Proof.eps) q63) q194
           have q196 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q192 q193) q190 q195
           have q198 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨0, 18392150299632879, 24999999⟩) (⟨0, 12, 0⟩) (⟨0, 18392150599632879, 24999999⟩) rfl
           have q199 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1061370562, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q63
           let q200 := Cash.Proof.node q63 (Cash.Proof.leaf ⟨1061370562, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
           have q201 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 18392150599632879, 24999999⟩ Cash.Proof.eps) q200
           have q202 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 18392150599632879, 24999999⟩ Cash.Proof.eps) q200) q194
           have q203 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q198 q199 q201) q202
           have q205 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨18392150599632879, 0, 24999999⟩) (⟨0, 18392150599632879, 24999999⟩) rfl
           have q206 := @Cash.Proof.cLeaf ℝ q4 q62 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
           have q207 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1061370562, 0⟩) (⟨1061370562, 0, 0⟩) rfl
           have q208 := @Cash.Proof.both ℝ _ q82 (Cash.Proof.leaf ⟨0, 1061370562, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q63 (Cash.Proof.leaf ⟨1061370562, 0, 0⟩ (Cash.Proof.pre
             (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) Cash.Proof.z Cash.Proof.z Cash.Proof.z q206 q207 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
           have q209 := Cash.Proof.both _ _ _ _ _ _ _ q205 q208 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
           have q210 := @Cash.Proof.cLeaf ℝ q4 q57 (⟨1, 0, 19⟩) (⟨0, 1, 19⟩) rfl
           have q211 := Cash.Proof.left0 _ _ _ _ _ q210 (@Cash.Proof.azl ℝ q4 q32)
           have q212 := @Cash.Proof.right1 ℝ _ q36 q143 (Cash.Proof.node q92 q32) q32 (Cash.Proof.node q36 q32) q211 (@Cash.Proof.aj ℝ q4 q36 q32)
           have q213 := Cash.Proof.both _ _ _ _ _ _ _ q209 q212 (@Cash.Proof.azl ℝ q4 (Cash.Proof.node q36 q32))
           have q216 := fun (q1 : ¬4 * HR.rad K ≤ rexp z) => have q172 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q167 q170 q171) (Cash.Proof.negLE _ _ _ q1) :); have q176 := (Cash.L.posScaleD _ _ _ 1
             (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 3⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q173 q174 q175) (Cash.L.packD _ _ q172) :); have q179 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl) q178 q176 :); have q184 := (fun
             (q161 : Cash.L.D q162 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q61) q180 q182 q164 _ 1 _ _ q165 (Cash.L.packD _ _ q166) q179 q161 (@Eq.refl Bool true) :);
             have q185 := (@Cash.L.unpackD ℝ q4 q162 Cash.Proof.Kind.gt (Cash.L.refute _ _ q184) :); have q186 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q160 q185 (@Cash.Proof.both ℝ _ _ _ q63 q130 _ _ _
             (@Cash.Proof.left1 ℝ _ _ _ q63 _ _ (@Cash.Proof.aj ℝ _ _ q63) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.left1 ℝ _ q36 q115 q130 q131 _ (@Cash.Proof.aj ℝ q4 q115 q130) (@Cash.Proof.aj ℝ _ q36 q131)) (@Cash.Proof.aj ℝ _ _ _)) :);
             have q197 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q147 q186 q196 :); have q204 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q107 q108 q111) q197 q203 :);
             have q214 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q94 q204 q213 :); have q215 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q40 q214 q37 :); (Cash.Proof.hfalse q215 :)
           exact Classical.byContradiction q216))
    have lo : x.batch.e + v.batch.e - dimℚ K * (z-rdLog K/2+4*HR.rad K/exp z) ≤ y.batch.e := by
      apply le_of_mul_le_mul_left _ (lane_pos N)
      rw [lanes_e,e,mul_sub,mul_add,lanes_e,lanes_e]
      exact sub_le_sub le_rfl bnd
    have j : 2*δ + m*exp (-g)/10 ≤ m*exp (-g)/4 := by
      (set_option backward.isDefEq.respectTransparency false in
       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
       have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
       have q5 := @Nat.cast_one ℝ instRing.toAddGroupWithOne.toAddMonoidWithOne
       have q6 := congrFun' (@congrArg _ (ℝ → Prop) _ _ LE.le (Eq.symm q5)) (Nat.cast m)
       have q7 := @IsOrderedAddMonoid.toAddLeftMono _ _ _ instIsOrderedAddMonoid
       have q8 := @FloorSemiring.instCharZero ℝ instRing.toSemiring partialOrder FloorRing.toFloorSemiring
       have q9 := @Nat.cast_le _ _ _ q7 Real.instZeroLEOneClass q8 1 m
       have q20 := fun (q1 : ¬2 * δ + Nat.cast m * rexp (-g) / 10 ≤ Nat.cast m * rexp (-g) / 4) => have q10 : (1 : ℝ) ≤ (Nat.cast m) := ((cast (Eq.symm (Eq.trans q6 (propext q9))) pos) :);
         have q11 : ((Nat.cast m * rexp (-g) / 4) : ℝ) < (2 * δ + Nat.cast m * rexp (-g) / 10) := ((not_le.mp q1) :); have q12 : (1 : ℝ) ≤ (Nat.cast m) := ((cast (Eq.symm (Eq.trans q6 (propext q9))) pos) :);
         have q13 : ((Nat.cast m * rexp (-g) / 4) : ℝ) < (2 * δ + Nat.cast m * rexp (-g) / 10) := ((not_le.mp q1) :); have q14 : (1 : ℝ) ≤ (Nat.cast m) := ((cast (Eq.symm (Eq.trans q6 (propext q9))) pos) :);
         have q15 : (0 : ℝ) < (rexp (-g)) := ((exp_pos (-g)) :); have q16 : ((Nat.cast m * rexp (-g) / 4) : ℝ) < (2 * δ + Nat.cast m * rexp (-g) / 10) := ((not_le.mp q1) :); have q17 : (1 : ℝ) ≤ (Nat.cast m) := ((cast (Eq.symm (Eq.trans q6
         (propext q9))) pos) :); have q18 : (0 : ℝ) < (rexp (-g)) := ((exp_pos (-g)) :);
         (lt_irrefl _ (by linear_combination 10 * (mul_pos (add_pos_of_pos_of_nonneg (by norm_num : (0 : ℝ) < 1) (sub_nonneg.mpr q10)) (sub_pos.mpr q11)) + (3 / 2) * (mul_nonneg (sub_nonneg.mpr q12) (le_of_lt (add_pos (mul_pos
                            (by norm_num : (0 : ℝ) < 10) (sub_pos.mpr q13)) (mul_pos (by norm_num : (0 : ℝ) < (5 / 2)) (mul_pos (add_pos_of_pos_of_nonneg (by norm_num : (0 : ℝ) < 1) (sub_nonneg.mpr q14))
                            (sub_pos.mpr q15)))))) + 15 * q16 + (5 / 4) * (mul_pos (add_pos_of_pos_of_nonneg (by norm_num : (0 : ℝ) < 1) (sub_nonneg.mpr q17)) (sub_pos.mpr q18)) : (0 : ℝ) < 0) :)
       exact Classical.byContradiction q20)
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 qi4 _ _ qi5 qi6 _
     have q2 := @NumberField.to_charZero _ _ qi4
     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
     have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 18)
     have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 10)
     have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have q14 := fun (q1 : ¬Batch.e (Batch.On.batch v) - Nat.cast m * Band.ell b - Nat.cast (finrank ℚ K) * Nat.cast m * rexp (-g) / 4 ≤ Batch.e (Batch.On.batch y)) => have q4 : (1 : ℝ) ≤ (Nat.cast (finrank ℚ K)) := ((@deg_one _ _ qi4) :);
       have q6 : ((4 * HR.rad K / rexp z) : ℝ) ≤ (rexp (-g) / 20) := (loss :); have q7 : ((Batch.e (Batch.On.batch y)) : ℝ) < (Batch.e (Batch.On.batch v) - Nat.cast m * Band.ell b - Nat.cast (finrank ℚ K) * Nat.cast m * rexp
                                                                                 (-g) / 4) := ((not_le.mp q1) :);
       have q11 : ((Nat.cast (finrank ℚ K) * (w + 12 * g - rdLog K / 2 - Nat.cast m * rexp (-g) / 10) - Nat.cast m * Band.ell b) : ℝ) ≤ (Batch.e (Batch.On.batch x)) := ((@entropy _ _ qi2 _ _ _ _ qi4 _ _ _ _ _ _ _ _ s) :);
       have q12 : (1 : ℝ) ≤ (Nat.cast (finrank ℚ K)) := ((@deg_one _ _ qi4) :); (lt_irrefl _ (by linear_combination (1 / 4) * (mul_nonneg (le_of_lt (add_pos_of_pos_of_nonneg (by norm_num : (0 : ℝ) < 1) (sub_nonneg.mpr q4)))
                                                                                                   (sub_nonneg.mpr q6)) + (1 / 4) * lo + (1 / 4) * q7 + (1 / 4) * q11 + (1 / 4) * (mul_nonneg (le_of_lt (add_pos_of_pos_of_nonneg
                                                                                                   (by norm_num : (0 : ℝ) < 1) (sub_nonneg.mpr q12))) (sub_nonneg.mpr j)) : (0 : ℝ) < 0) :)
     exact Classical.byContradiction q14)
  · apply le_trans _ (add_le_add le_rfl s.height)
    apply le_of_mul_le_mul_left _ (lane_pos N)
    rwa [lanes_h,mul_add,lanes_h,lanes_h,add_comm _ x.desk.ht]

end Mask
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
