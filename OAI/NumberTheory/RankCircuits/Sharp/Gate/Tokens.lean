-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Correction
public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Reserve
public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Sharing

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open Encoder Stage Real

variable {K : Type} [Field K] {Ω : Type}

namespace Token

/-- Mass slot. -/
abbrev Slot (A : ℝ) : Type := Set.Icc (1/A) A

/-- Propagation guarantee for token nodes.

* Positive-slice comparisons lift from slots to the outputs.
* Tracking: given baseline tracking for v and one-token tracking
  for slots near the corresponding log frequencies, we obtain
  k-token tracking near a target log frequency. -/
structure Sound {A : ℝ} (t : ℝ) (w : Watch K Ω)
    (v : Ω → K) (x : Bool → Slot A → Ω → K)
    (k : ℕ) (a : ℝ) (y : Bool → Ω → K) : Prop where
  cross {c : w.R.Hue} {i j} : (∀ u, c.Like (w.e (x i u)) (w.e (x j u))) →
    c.Like (w.e (y i)) (w.e (y j))
  base {c : w.R.Hue} {i} : (∀ u, c.Like (w.e (x i u)) (w.e v)) →
    c.Like (w.e (y i)) (w.e v)
  track {T : w.R.Track} {i} (z : ℝ) : T.On 0 (w.e v) →
    (∀ u : Slot A, T.Window 1 (z + log u.val) (exp (-4*t)) (w.e (x i u))) →
    T.Window k (z+a) (radius t k) (w.e (y i))

variable {A t : ℝ} {w : Watch K Ω} {v : Ω → K} {x : Bool → Slot A → Ω → K}

set_option maxHeartbeats 4000000 in
lemma Sound.leaf (ht : 32 ≤ t) (u : Slot A) {b}
    (e : |log u.val - b| ≤ 0.001 * radius t 1) :
    Sound t w v x 1 b (fun i => x i u) := by
  refine ⟨fun h => h u,fun h => h u,?_⟩
  intro T i z _ g p hp
  have : 2 * radius t 1 ≤ exp (-4*t) := by (set_option backward.isDefEq.respectTransparency false in
                                            have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                            have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                            let q4 := rexp (-4 * t)
                                            let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                            let q7 := rexp (-5 * t)
                                            let q8 := Cash.Proof.pre q7 1 Cash.Proof.eps
                                            let q9 := Cash.Proof.leaf ⟨2, 0, 0⟩ q8
                                            let q10 := Cash.Proof.pre (Cash.L.Lg q9) 1 Cash.Proof.eps
                                            let q11 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
                                            let q12 := Cash.Proof.pre (log q4) 1 Cash.Proof.eps
                                            let q13 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
                                            let q14 := Cash.Proof.node q11 q13
                                            have q15 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q4) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                              (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (-4 * t)))
                                            have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                            have q17 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q6 1) q16
                                            have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q8) (@Eq.refl Bool true)
                                            let q19 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                                            have q20 := @Cash.Proof.normMul ℝ _ q7 ((Nat.cast 1)⁻¹) q19 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q19 (@Cash.Proof.normAtom ℝ q6 q7) q17 q18
                                            have q21 := Eq.trans (@Cash.Rules.div_rule ℝ q6 q7 (Nat.cast 1)) q20
                                            have q22 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q8) (@Eq.refl Bool true)
                                            have q23 := @Cash.Proof.normMul ℝ _ 2 (q7 / Nat.cast 1) (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q19 q9 (@Cash.Proof.normNat ℝ q6 2) q21 q22
                                            let q24 := Cash.Proof.pre q4 1 Cash.Proof.eps
                                            have q25 := @Cash.Proof.cLeaf ℝ q6 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q26 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q25
                                            let q27 := Cash.Proof.leaf ⟨0, 1, 0⟩ q24
                                            have q28 := Cash.Proof.normSub _ _ _ _ _ q23 q26 (@Cash.Proof.aj ℝ q6 q9 q27)
                                            have q30 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q8) rfl
                                            have q31 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q24) (@Eq.refl Bool true)
                                            let q32 := Cash.Proof.leaf ⟨0, 1, 1⟩ q24
                                            have q33 := Cash.Proof.mulL _ _ _ _ _ _ q30 q31 (@Cash.Proof.aj ℝ q6 q19 q32)
                                            have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q8) rfl
                                            have q36 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q24) rfl
                                            have q37 := @Cash.Proof.mulL ℝ _ q19 q32 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q9 q27 (Cash.Proof.node q9 q27) q35 q36 (@Cash.Proof.aj ℝ q6 q9 q27)
                                            have q39 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) (@Cash.Proof.normAtom ℝ q6 (log q4))
                                            have q40 := @Cash.Proof.cLeaf ℝ q6 q24 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have q41 := @Cash.Proof.left1 ℝ _ q9 q27 (Cash.Proof.leaf ⟨1, 0, 0⟩ q24) Cash.Proof.z q9 q40 (@Cash.Proof.azr ℝ q6 q9)
                                            have q42 := @Cash.Proof.cLeaf ℝ q6 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have q43 := Cash.Proof.left1 _ _ _ _ _ q42 (@Cash.Proof.azr ℝ q6 q11)
                                            have q44 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q35 (@Cash.L.topD ℝ q6 q19)
                                            have q48 := @Cash.Proof.hpos ℝ q6 (⟨100000000, 0, 69314718⟩) rfl
                                            have q49 := @Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                            have q50 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have q51 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                            have q52 := Cash.L.log2Upper _ _ q49 (Cash.Proof.left1 _ _ _ _ _ q50 q51)
                                            have q53 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                            have q54 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                            have q55 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q54 rfl
                                            have q56 := Cash.Proof.mulL _ _ _ _ _ _ q53 q55 (@Cash.Proof.aj ℝ _ _ _)
                                            have q57 := Cash.L.posScaleD _ _ _ 1 q48 q56 (Cash.L.packD _ _ q52)
                                            have q58 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                              ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q57
                                            have q59 := @Cash.Proof.hpos ℝ q6 (⟨108501285299632879, 0, 49999999⟩) rfl
                                            have q60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨108501285299632879, 0, 49999999⟩) (⟨108501285299632879, 0, 49999999⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                            have q61 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨108501285299632879, 0, 49999999⟩) (⟨0, 3130685282, 0⟩) q54 rfl
                                            have q62 := Cash.Proof.mulL _ _ _ _ _ _ q60 q61 (@Cash.Proof.aj ℝ _ _ _)
                                            let q64 := log q7
                                            let q65 := Cash.Proof.pre q64 1 Cash.Proof.eps
                                            let q66 := Cash.Proof.leaf ⟨0, 1, 0⟩ q65
                                            let q67 := Cash.Proof.node (Cash.Proof.node q11 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q66
                                            have q68 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                            have q69 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q7) q68 (@Cash.Proof.azr ℝ q6 q19)
                                            have q70 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q69 (And.left (Cash.L.Rules.exp (-5 * t)))
                                            have q71 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q35 (Cash.L.weaken _ 1 3 rfl (Cash.L.packD _ _ q70))
                                            have q73 := fun (q63 : Cash.L.D q67 3) => Cash.L.orClash _ _ _ _ (@Cash.L.prodLinked ℝ _ _ _ q19 q9 _ _ q11 _ q67 q49 (@Cash.L.linkGiven ℝ _ _ q7 q19 _ (@Cash.Proof.normAtom ℝ q6 q7)
                                              (@Cash.Proof.normAtom ℝ _ q64)) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q9) q22 (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.both ℝ _ _ q66 _ _ q11 _ q11 (@Cash.Proof.left1 ℝ _ q11 _ _ _ q11 q50
                                              (@Cash.Proof.azr ℝ q6 q11)) (@Cash.Proof.cLeaf ℝ _ q65 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ q6 q11))) q71 q63
                                            have q74 := @Cash.L.unpackD ℝ q6 q67 Cash.Proof.Kind.eq (Cash.L.refute _ _ q73)
                                            have q75 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q65) rfl
                                            have q76 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q10) (@Eq.refl Bool true)
                                            have q77 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q54 rfl
                                            let q78 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
                                            have q79 := @Cash.Proof.aj ℝ q6 q78 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                            let q80 := Cash.Proof.leaf ⟨1, 0, 0⟩ q65
                                            have q81 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q78 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q80
                                            have q82 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q76 q77 q79) q75 q81
                                            have q83 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨108501285299632879, 0, 49999999⟩ Cash.Proof.eps) q78
                                            have q84 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 3130685282, 0⟩) (⟨1, 0, 0⟩) (⟨0, 3130685281, 0⟩) rfl
                                            let q85 := Cash.Proof.node (Cash.Proof.leaf ⟨108501285299632879, 0, 49999999⟩ Cash.Proof.eps) q78
                                            have q86 := @Cash.Proof.aj ℝ q6 q85 (Cash.Proof.leaf ⟨0, 3130685281, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                            have q87 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q85 (Cash.Proof.leaf ⟨0, 3130685281, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q80
                                            have q88 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q83 q84 q86) q87
                                            have q89 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q58 q59 q62) (Cash.Proof.heqMul _ _ _ q74 q82) q88
                                            have q90 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                            have q91 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q6 4) q90
                                            let q92 := Cash.Proof.pre t 1 Cash.Proof.eps
                                            have q93 := Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsL ℝ q6 q92) rfl
                                            have q94 := Cash.Proof.normMul _ _ _ _ _ q91 (@Cash.Proof.normAtom ℝ q6 t) q93
                                            let q95 := Cash.Proof.leaf ⟨0, 4, 0⟩ q92
                                            have q96 := @Cash.Proof.cLeaf ℝ q6 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q97 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (log q4)) q96
                                            have q98 := Cash.Proof.normSub _ _ _ _ _ q94 q97 (@Cash.Proof.ajs ℝ q6 q95 q13)
                                            have q99 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q98 (And.right (Cash.L.Rules.exp (-4 * t)))
                                            have q100 := @Cash.Proof.cLeaf ℝ q6 q92 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                            have q101 := Cash.Proof.both _ _ _ _ _ _ _ q42 q100 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                            let q102 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
                                            have q103 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q102 (Cash.Proof.leaf ⟨4, 0, 0⟩ q92)) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q101 (Cash.L.packD _ _ q99))
                                            have q104 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q89 q103 (@Cash.Proof.both ℝ _ _ q80 q102 _ _ _ _ (@Cash.Proof.left1 ℝ _ q85 _ q102 _ _ (@Cash.Proof.ajs ℝ _ _ q102)
                                              (@Cash.Proof.aj ℝ _ q85 _)) (@Cash.Proof.aj ℝ _ q80 _) (@Cash.Proof.aj ℝ _ _ _))
                                            have q105 := @Cash.Proof.hpos ℝ q6 (⟨50000000, 0, 34657358⟩) rfl
                                            have q106 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                            have q107 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                            have q108 := Cash.L.log2Lower _ _ q49 (Cash.Proof.left0 _ _ _ _ _ q106 q107)
                                            have q109 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q110 := Cash.Proof.both _ _ _ _ _ _ _ q106 q109 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                            have q111 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                            have q112 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q54 rfl
                                            have q113 := Cash.Proof.mulL _ _ _ _ _ _ q111 q112 (@Cash.Proof.aj ℝ _ _ _)
                                            have q114 := Cash.L.posScaleD _ _ _ 2 q105 q113 (Cash.L.negD _ _ 1 q110 (Cash.L.packD _ _ q108))
                                            have q115 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q116 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                            have q117 := Cash.Proof.both _ _ _ _ _ _ _ q115 q116 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                            have q118 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                              ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q117 q114)
                                            have q119 := @Cash.Proof.hpos ℝ q6 (⟨108501283699632879, 0, 49999999⟩) rfl
                                            have q120 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨108501283699632879, 0, 49999999⟩) (⟨0, 108501283699632879, 49999999⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                            have q121 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨108501283699632879, 0, 49999999⟩) (⟨3130685281, 0, 0⟩) q54 rfl
                                            have q122 := Cash.Proof.mulL _ _ _ _ _ _ q120 q121 (@Cash.Proof.aj ℝ _ _ _)
                                            have q123 := @Cash.Proof.cLeaf ℝ q6 q65 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have q124 := @Cash.Proof.cLeaf ℝ q6 q92 (⟨0, 5, 0⟩) (⟨5, 0, 0⟩) rfl
                                            have q125 := Cash.Proof.both _ _ _ _ _ _ _ q123 q124 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                            have q126 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨5, 0, 0⟩) (⟨0, 5, 0⟩) rfl
                                            have q127 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q6 5) q126
                                            have q128 := Cash.Proof.mLeaf _ _ _ (⟨0, 5, 0⟩) (⟨1, 0, 0⟩) (⟨0, 5, 0⟩) (@Cash.Proof.epsL ℝ q6 q92) rfl
                                            have q129 := Cash.Proof.normMul _ _ _ _ _ q127 (@Cash.Proof.normAtom ℝ q6 t) q128
                                            have q130 := @Cash.Proof.cLeaf ℝ q6 q65 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q131 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q64) q130
                                            let q132 := Cash.Proof.leaf ⟨0, 5, 0⟩ q92
                                            let q133 := Cash.Proof.node q66 q132
                                            have q134 := @Cash.Proof.normSub ℝ _ (-5 * t) q64 q132 q66 q133 q129 q131 (@Cash.Proof.ajs ℝ q6 q132 q66)
                                            have q135 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q134 (And.right (Cash.L.Rules.exp (-5 * t)))
                                            let q136 := Cash.Proof.node q80 (Cash.Proof.leaf ⟨5, 0, 0⟩ q92)
                                            have q137 := @Cash.L.negD ℝ _ q133 q136 4 q125 (Cash.L.packD _ _ q135)
                                            have q138 := @Cash.L.unpackD ℝ q6 q136 Cash.Proof.Kind.eq q137
                                            have q139 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q65) rfl
                                            have q140 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 5, 0⟩) (@Cash.Proof.epsR ℝ q6 q92) rfl
                                            have q141 := Cash.Proof.mulL _ _ _ _ _ _ q139 q140 (@Cash.Proof.aj ℝ q6 q66 q132)
                                            have q142 := @Cash.Proof.heqMul ℝ _ q136 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q133 q138 q141
                                            have q143 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q118 q119 q122) q142 (@Cash.Proof.aj ℝ _ _ q133)
                                            have q144 := @Cash.Proof.cLeaf ℝ q6 q92 (⟨0, 1, 31⟩) (⟨1, 0, 31⟩) rfl
                                            have q145 := Cash.Proof.both _ _ _ _ _ _ _ q115 q144 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                            have q146 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                            have q147 := @Cash.Proof.cLeaf ℝ q6 q92 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q148 := Cash.Proof.both _ _ _ _ _ _ _ q146 q147 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                            have q149 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                            have q150 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q6 32) q149
                                            let q151 := Cash.Proof.leaf ⟨1, 0, 0⟩ q92
                                            have q152 := @Cash.Proof.ajs ℝ q6 q151 (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                            have q153 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 t) q150 q152
                                            have q154 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q153 ht
                                            have q155 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                            have q156 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 31⟩) (⟨0, 1, 31⟩) (@Cash.Proof.epsR ℝ q6 q92) rfl
                                            have q157 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 31⟩ q92)
                                            have q158 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 31⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q155 q156 q157) (Cash.L.negD _ _ 5 q148 (Cash.L.packD _ _ q154))
                                            have q159 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 31⟩ q92)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q145 q158)
                                            have q160 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                            have q161 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 31⟩) (⟨32, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q92) rfl
                                            have q162 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps) q151
                                            have q163 := Cash.Proof.hmul _ _ _ _ _ q159 (@Cash.Proof.hpos ℝ q6 (⟨32, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q160 q161 q162)
                                            have q164 := @Cash.Proof.aLeaf ℝ q6 Cash.Proof.eps (⟨0, 108501283699632879, 49999999⟩) (⟨0, 32, 0⟩) (⟨0, 108501285299632879, 49999999⟩) rfl
                                            have q165 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 108501285299632879, 49999999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨3130685281, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                              ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                            have q166 := @Cash.Proof.aLeaf ℝ q6 q92 (⟨0, 5, 0⟩) (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                            let q167 := Cash.Proof.node q66 q95
                                            have q168 := @Cash.Proof.left1 ℝ _ q66 q132 q151 q95 q167 q166 (@Cash.Proof.aj ℝ q6 q66 q95)
                                            have q169 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 108501285299632879, 49999999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨3130685281, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                              ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q167
                                            have q170 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q164 q165) q168 q169
                                            have q171 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q143 q163 q170
                                            have q172 := @Cash.Proof.cLeaf ℝ q6 q92 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                            have q173 := Cash.Proof.both _ _ _ _ _ _ _ q130 q172 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                            have q174 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨108501285299632879, 0, 49999999⟩) (⟨0, 108501285299632879, 49999999⟩) rfl
                                            have q175 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨108501285299632879, 0, 49999999⟩ Cash.Proof.eps) q78 (Cash.Proof.leaf ⟨0, 108501285299632879, 49999999⟩ Cash.Proof.eps) Cash.Proof.z q78 q174
                                              (@Cash.Proof.azl ℝ q6 q78)
                                            have q176 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 3130685281, 0⟩) (⟨3130685281, 0, 0⟩) rfl
                                            have q177 := @Cash.Proof.left1 ℝ _ q102 (Cash.Proof.leaf ⟨0, 3130685281, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                              ⟨3130685281, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) Cash.Proof.z q102 q176 (@Cash.Proof.azr ℝ q6 q102)
                                            have q178 := Cash.Proof.both _ _ _ _ _ _ _ q175 q177 (@Cash.Proof.aj ℝ q6 q78 q102)
                                            have q179 := Cash.Proof.both _ _ _ _ _ _ _ q178 q173 (@Cash.Proof.azr ℝ q6 (Cash.Proof.node q78 q102))
                                            have q180 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q104 q171 q179
                                            have q181 := @Cash.Proof.cLeaf ℝ q6 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q182 := Cash.Proof.both _ _ _ _ _ _ _ q181 q42 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                            have q184 := fun (q1 : ¬2 * radius t 1 ≤ q4) => have q29 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q28 (Cash.Proof.negLE _ _ _ q1) :); have q34 := (Cash.L.posScaleD _ _ _ 1
                                              (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q33 (Cash.L.packD _ _ q29) :); have q38 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q37 q34 :); have q46 := (fun
                                              (q5 : Cash.L.D q14 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q9) q39 q41 q43 _ 1 _ _ q44 (Cash.L.packD _ _ q15) q38 q5 (@Eq.refl Bool true) :);
                                              have q47 := (@Cash.L.unpackD ℝ q6 q14 Cash.Proof.Kind.gt (Cash.L.refute _ _ q46) :); have q183 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q47 q180 q182 :); (Cash.Proof.hfalse q183 :)
                                            exact Classical.byContradiction q184)
  exact g u p (by (set_option backward.isDefEq.respectTransparency false in
                   rename_i qi1 _
                   let q2 := log p.r
                   let q3 := log u.val
                   let q4 := q2 - (z + q3)
                   let q5 := |q4|
                   have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                   let q7 := rexp (-4 * t)
                   let q9 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                   let q10 := |q4|
                   have q11 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 z) (@Cash.Proof.normAtom ℝ q9 q3) (@Cash.Proof.aj ℝ _ _ _)
                   have q12 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre z 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   let q13 := Cash.Proof.pre q3 1 Cash.Proof.eps
                   have q14 := @Cash.Proof.cLeaf ℝ q9 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have q15 := Cash.Proof.both _ _ _ _ _ _ _ q12 q14 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
                   let q16 := Cash.Proof.pre q2 1 Cash.Proof.eps
                   let q17 := Cash.Proof.leaf ⟨1, 0, 0⟩ q16
                   let q18 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre z 1 Cash.Proof.eps)
                   let q19 := Cash.Proof.leaf ⟨0, 1, 0⟩ q13
                   let q20 := Cash.Proof.node q18 q19
                   have q21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q2) (Cash.Proof.normNeg _ _ _ q11 q15) (@Cash.Proof.ajs ℝ q9 q17 q20)
                   let q22 := Cash.Proof.pre q5 1 Cash.Proof.eps
                   have q23 := @Cash.Proof.cLeaf ℝ q9 q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have q24 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q9 q5) q23
                   let q25 := Cash.Proof.node q20 q17
                   let q26 := Cash.Proof.leaf ⟨0, 1, 0⟩ q22
                   have q27 := Cash.Proof.normSub _ _ _ _ _ q21 q24 (@Cash.Proof.ajs ℝ q9 q25 q26)
                   have q29 := fun (q8 : q10 = q4) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q27 q8
                   have q31 := @Cash.Proof.cLeaf ℝ q9 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have q32 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre z 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                   have q33 := @Cash.Proof.cLeaf ℝ q9 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                   have q34 := Cash.Proof.both _ _ _ _ _ _ _ q32 q33 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
                   have q35 := Cash.Proof.both _ _ _ _ _ _ _ q34 q31 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
                   have q36 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q21 q35) q24 (@Cash.Proof.ajs ℝ _ _ q26)
                   have q38 := fun (q30 : q10 = -q4) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q36 q30
                   have q39 := And.right (And.right (@Cash.Rules.abs_rule ℝ q9 q4))
                   let q41 := |q3 - b|
                   have q42 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have q43 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q9 b) q42
                   have q44 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q3) q43 (@Cash.Proof.ajs ℝ _ _ _)
                   have q45 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                   have q46 := Cash.Proof.both _ _ _ _ _ _ _ q45 q14 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
                   have q47 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normNeg _ _ _ q44 q46) (@Cash.Proof.both ℝ _ _ q19 _ _ _ _ _ q42 q33 (@Cash.Proof.azl ℝ q9 Cash.Proof.z))
                   have q48 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q41) q47 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                   have q49 := And.right (And.right (@Cash.Rules.abs_rule ℝ q9 (q3 - b)))
                   have q50 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q48 (And.left q49)
                   let q51 := q2 - (z + b)
                   let q52 := Cash.Proof.pre |q51| 1 Cash.Proof.eps
                   have q53 := @Cash.Proof.cLeaf ℝ q9 q52 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have q54 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q9 (|q51|)) q53
                   let q55 := Cash.Proof.pre (radius t 1) 1 Cash.Proof.eps
                   let q56 := Cash.Proof.leaf ⟨0, 1, 0⟩ q52
                   have q57 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q55) q56
                   have q58 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 (radius t 1)) q54 q57
                   have q59 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q58 hp
                   have q60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1999, 0, 999⟩) (⟨1999, 0, 999⟩) (@Cash.Proof.epsR ℝ q9 q55) rfl
                   have q61 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1999, 0, 999⟩) (⟨0, 1999, 999⟩) (@Cash.Proof.epsR ℝ q9 q52) (@Eq.refl Bool true)
                   let q62 := Cash.Proof.leaf ⟨1999, 0, 999⟩ q55
                   have q63 := @Cash.Proof.aj ℝ q9 q62 (Cash.Proof.leaf ⟨0, 1999, 999⟩ q52)
                   have q64 := Cash.Proof.hmul _ _ _ _ _ q59 (@Cash.Proof.hpos ℝ q9 (⟨1999, 0, 999⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q60 q61 q63)
                   have q65 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 (|q51|)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q9 Cash.Proof.z))
                     (@Cash.Proof.azr ℝ _ _)) (And.left (@Cash.Rules.abs_rule ℝ q9 q51))
                   have q66 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨999, 0, 999⟩) (⟨999, 0, 999⟩) (@Cash.Proof.epsR ℝ q9 q52) rfl
                   let q67 := Cash.Proof.leaf ⟨1, 0, 0⟩ q52
                   have q68 := @Cash.Proof.hmul ℝ _ Cash.Proof.Kind.ge Cash.Proof.Kind.gt q67 (Cash.Proof.leaf ⟨999, 0, 999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨999, 0, 999⟩ q52) q65 (@Cash.Proof.hpos ℝ q9 (⟨999, 0, 999⟩) rfl) q66
                   let q69 := Cash.Proof.pre q7 1 Cash.Proof.eps
                   have q70 := @Cash.Proof.cLeaf ℝ q9 q69 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have q71 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q9 q7) q70
                   let q72 := Cash.Proof.leaf ⟨1, 0, 0⟩ q22
                   let q73 := Cash.Proof.leaf ⟨0, 1, 0⟩ q69
                   have q74 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q5) q71 (@Cash.Proof.aj ℝ q9 q72 q73)
                   have q77 := @Cash.Proof.aLeaf ℝ q9 q52 (⟨0, 1999, 999⟩) (⟨999, 0, 999⟩) (⟨0, 1, 0⟩) rfl
                   have q78 := @Cash.Proof.right1 ℝ _ q73 (Cash.Proof.leaf ⟨999, 0, 999⟩ q52) (Cash.Proof.leaf ⟨0, 1999, 999⟩ q52) q56 (Cash.Proof.node q73 q56) q77 (@Cash.Proof.aj ℝ q9 q73 q56)
                   have q79 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q62 q72) (Cash.Proof.node q73 q56)
                   have q80 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q62 q72) q78 q79
                   have q82 := @Cash.Proof.cLeaf ℝ q9 q55 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                   have q83 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 q55) rfl
                   have q84 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q9 2) (@Cash.Proof.normAtom ℝ q9 (radius t 1)) q83
                   have q85 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q7) (Cash.Proof.normNeg _ _ _ q84 q82) (@Cash.Proof.ajs ℝ _ _ _)
                   have q86 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q85 this
                   have q87 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAdd ℝ _ z b _ _ _ (@Cash.Proof.normAtom ℝ q9 z) (@Cash.Proof.normAtom ℝ q9 b)
                     (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.both ℝ _ _ _ _ q18 _ _ _ q42 q12 (@Cash.Proof.azl ℝ q9 Cash.Proof.z))) (@Cash.Proof.right1 ℝ _ _ q18 q17 _ _ (@Cash.Proof.ajs ℝ _ q17 q18) (@Cash.Proof.aj ℝ _ _ _))
                   have q88 := Cash.Proof.normNeg _ _ _ q87 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q45 (@Cash.Proof.both ℝ _ q18 q17 _ _ _ _ _ q32 q31 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)) (@Cash.Proof.azl ℝ q9 Cash.Proof.z))
                   have q89 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 (|q51|)) q88 (@Cash.Proof.right1 ℝ _ _ _ q67 _ _ (@Cash.Proof.right1 ℝ _ _ _ q67 _ _ (@Cash.Proof.ajs ℝ _ q67 _) (@Cash.Proof.aj ℝ _ _ _))
                     (@Cash.Proof.aj ℝ _ _ _))
                   have q90 := And.left (And.right (@Cash.Rules.abs_rule ℝ q9 q51))
                   have q91 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q89 q90
                   have q92 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                   have q93 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q9 10)
                   have q94 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
                   have q95 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
                   have q96 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q93 q94) (@Cash.Proof.normNat ℝ q9 10) q95
                   have q97 := Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
                   have q98 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1, 0, 999⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
                   have q99 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q9 1) (Cash.Proof.invConst _ _ _ q96 q97) q98
                   have q100 := Eq.trans (@Cash.Rules.div_rule ℝ q9 (Nat.cast 1) (10 ^ 3)) q99
                   have q101 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999⟩) (⟨1, 0, 0⟩) (⟨1, 0, 999⟩) (@Cash.Proof.epsL ℝ q9 q55) rfl
                   have q102 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.decimalNeg ℝ q9 1 3) q100) (@Cash.Proof.normAtom ℝ q9 (radius t 1)) q101
                   have q103 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre q41 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have q104 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q9 q41) q103
                   let q105 := Cash.Proof.leaf ⟨1, 0, 999⟩ q55
                   let q106 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q41 1 Cash.Proof.eps)
                   have q107 := Cash.Proof.normSub _ _ _ _ _ q102 q104 (@Cash.Proof.aj ℝ q9 q105 q106)
                   have q108 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q107 e
                   let q109 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)
                   let q110 := Cash.Proof.leaf ⟨0, 1, 0⟩ q16
                   let q111 := Cash.Proof.node q67 q106
                   have q112 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q67 q106) (@Cash.Proof.aj ℝ q9 q110 q111)
                   let q113 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre z 1 Cash.Proof.eps)
                   let q114 := Cash.Proof.node q110 q111
                   have q115 := Cash.Proof.left1 _ _ _ _ _ q112 (@Cash.Proof.aj ℝ q9 q113 q114)
                   have q116 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q105 q109) (Cash.Proof.node q113 q114)
                   have q117 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q9 q109 q105) q115 q116
                   have q118 := @Cash.Proof.aLeaf ℝ q9 q55 (⟨0, 2, 0⟩) (⟨1, 0, 999⟩) (⟨0, 1999, 999⟩) rfl
                   let q119 := Cash.Proof.leaf ⟨0, 1999, 999⟩ q55
                   have q120 := Cash.Proof.right0 _ _ _ _ _ q118 (@Cash.Proof.aj ℝ q9 q119 q109)
                   let q121 := Cash.Proof.leaf ⟨1, 0, 0⟩ q69
                   let q122 := Cash.Proof.node q121 q111
                   have q123 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q121 q111) (@Cash.Proof.aj ℝ q9 q110 q122)
                   let q124 := Cash.Proof.node q110 q122
                   have q125 := Cash.Proof.right1 _ _ _ _ _ q123 (@Cash.Proof.aj ℝ q9 q113 q124)
                   have q126 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q119 q109) (Cash.Proof.node q113 q124)
                   have q127 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q86 (Cash.Proof.hadd _ _ _ _ _ q91 q108 q117) (Cash.Proof.both _ _ _ _ _ _ _ q120 q125 q126)
                   let q128 := Cash.Proof.node q109 q26
                   have q129 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q9 q26 q109) (@Cash.Proof.aj ℝ q9 q119 q128)
                   have q130 := @Cash.Proof.left0 ℝ _ q18 q19 q113 Cash.Proof.z q19 q32 (@Cash.Proof.azl ℝ q9 q19)
                   have q131 := @Cash.Proof.right0 ℝ _ q110 q122 q17 Cash.Proof.z q122 q31 (@Cash.Proof.azl ℝ q9 q122)
                   have q132 := @Cash.Proof.both ℝ _ q20 q17 q113 q124 q19 q122 (Cash.Proof.node q19 q122) q130 q131 (@Cash.Proof.aj ℝ q9 q19 q122)
                   have q133 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q119 q128) (Cash.Proof.node q19 q122)
                   have q135 := @Cash.Proof.cLeaf ℝ q9 q55 (⟨1999, 0, 999⟩) (⟨0, 1999, 999⟩) rfl
                   have q136 := Cash.Proof.right1 _ _ _ _ _ q23 (@Cash.Proof.azr ℝ q9 q109)
                   have q137 := Cash.Proof.both _ _ _ _ _ _ _ q135 q136 (@Cash.Proof.azl ℝ q9 q109)
                   have q138 := @Cash.Proof.cLeaf ℝ q9 q69 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                   have q139 := @Cash.Proof.cLeaf ℝ q9 q52 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                   have q140 := @Cash.Proof.right0 ℝ _ q67 q106 q56 Cash.Proof.z q106 q139 (@Cash.Proof.azl ℝ q9 q106)
                   have q141 := @Cash.Proof.both ℝ _ q73 q56 q121 q111 Cash.Proof.z q106 q106 q138 q140 (@Cash.Proof.azl ℝ q9 q106)
                   have q142 := @Cash.Proof.right1 ℝ _ q19 q122 (Cash.Proof.node q73 q56) q106 (Cash.Proof.node q19 q106) q141 (@Cash.Proof.aj ℝ q9 q19 q106)
                   have q143 := @Cash.Proof.aj ℝ q9 q109 (Cash.Proof.node q19 q106)
                   let q148 := Cash.Proof.leaf ⟨1, 0, 0⟩ q13
                   have q149 := And.left (And.right (@Cash.Rules.abs_rule ℝ q9 (q3 - b)))
                   have q150 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q41 _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q41) (Cash.Proof.normNeg _ _ _ q44 q46) (@Cash.Proof.right1 ℝ _ q109 q19 _ _ _
                     (@Cash.Proof.ajs ℝ _ _ q19) (@Cash.Proof.aj ℝ _ q109 _))) q149
                   have q151 := @Cash.Proof.cLeaf ℝ q9 q16 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                   have q152 := Cash.Proof.both _ _ _ _ _ _ _ q12 q151 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
                   let q153 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)
                   have q154 := @Cash.Proof.both ℝ _ q109 (Cash.Proof.node q113 q110) q153 (Cash.Proof.node q18 q17) Cash.Proof.z Cash.Proof.z Cash.Proof.z q42 q152 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
                   have q155 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 (|q51|)) (Cash.Proof.normNeg _ _ _ q88 q154) (@Cash.Proof.right1 ℝ _ q153 _ q67 _ _ (@Cash.Proof.right1 ℝ _ q18 q17 q67 _ _
                     (@Cash.Proof.ajs ℝ _ q67 q17) (@Cash.Proof.aj ℝ _ q18 _)) (@Cash.Proof.aj ℝ _ q153 _))
                   have q156 := And.right (And.right (@Cash.Rules.abs_rule ℝ q9 q51))
                   have q157 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q155 (And.left q156)
                   let q158 := Cash.Proof.node q17 q111
                   have q159 := @Cash.Proof.left1 ℝ _ q17 q67 q106 q111 q158 (@Cash.Proof.aj ℝ q9 q67 q106) (@Cash.Proof.aj ℝ q9 q17 q111)
                   have q160 := Cash.Proof.left1 _ _ _ _ _ q159 (@Cash.Proof.aj ℝ q9 q18 q158)
                   have q161 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q105 q153) (Cash.Proof.node q18 q158)
                   have q162 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q9 q153 q105) q160 q161
                   have q163 := @Cash.Proof.right0 ℝ _ q105 q153 (Cash.Proof.leaf ⟨0, 2, 0⟩ q55) q119 (Cash.Proof.node q119 q153) q118 (@Cash.Proof.aj ℝ q9 q119 q153)
                   let q164 := Cash.Proof.node q17 q122
                   have q165 := @Cash.Proof.right1 ℝ _ q17 q111 q121 q122 q164 (@Cash.Proof.aj ℝ q9 q121 q111) (@Cash.Proof.aj ℝ q9 q17 q122)
                   have q166 := Cash.Proof.right1 _ _ _ _ _ q165 (@Cash.Proof.aj ℝ q9 q18 q164)
                   have q167 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q119 q153) (Cash.Proof.node q18 q164)
                   have q168 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q86 (Cash.Proof.hadd _ _ _ _ _ q157 q108 q162) (Cash.Proof.both _ _ _ _ _ _ _ q163 q166 q167)
                   let q169 := Cash.Proof.node q153 q26
                   have q170 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q9 q26 q153) (@Cash.Proof.aj ℝ q9 q119 q169)
                   have q171 := @Cash.Proof.left0 ℝ _ q113 q148 q18 Cash.Proof.z q148 q12 (@Cash.Proof.azl ℝ q9 q148)
                   have q172 := Cash.Proof.right0 _ _ _ _ _ q151 (@Cash.Proof.azl ℝ q9 q122)
                   have q173 := @Cash.Proof.both ℝ _ (Cash.Proof.node q113 q148) q110 q18 q164 q148 q122 (Cash.Proof.node q148 q122) q171 q172 (@Cash.Proof.aj ℝ q9 q148 q122)
                   have q174 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q119 q169) (Cash.Proof.node q148 q122)
                   have q176 := Cash.Proof.right1 _ _ _ _ _ q23 (@Cash.Proof.azr ℝ q9 q153)
                   have q177 := Cash.Proof.both _ _ _ _ _ _ _ q135 q176 (@Cash.Proof.azl ℝ q9 q153)
                   have q178 := @Cash.Proof.right1 ℝ _ q148 q122 (Cash.Proof.node q73 q56) q106 (Cash.Proof.node q148 q106) q141 (@Cash.Proof.aj ℝ q9 q148 q106)
                   have q179 := @Cash.Proof.aj ℝ q9 q153 (Cash.Proof.node q148 q106)
                   have q184 := fun (q1 : ¬q5 ≤ q7) => have q75 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q74 (Cash.Proof.negLE _ _ _ q1) :); have q76 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q68 q75
                     (@Cash.Proof.right1 ℝ _ q72 q73 _ _ _ (@Cash.Proof.ajs ℝ _ _ q73) (@Cash.Proof.aj ℝ _ q72 _)) :); have q81 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q64 q76 q80 :); have q146 := (fun
                     (q40 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q26 q25)) => have q134 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q40 q127 (Cash.Proof.both _ _ _ _ _ _ _ q129 q132 q133) :);
                     have q144 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q81 q134 (Cash.Proof.both _ _ _ _ _ _ _ q137 q142 q143) :); have q145 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q50 q144
                     (@Cash.Proof.both ℝ _ _ _ q109 _ _ _ _ q45 (@Cash.Proof.both ℝ _ _ _ q19 q106 _ _ _ q14 q103 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)) (@Cash.Proof.azl ℝ q9 Cash.Proof.z)) :); (Cash.Proof.hfalse q145 :) :); have q182 := (fun
                     (q147 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q26 (Cash.Proof.node (Cash.Proof.node q113 q148) q110))) => have q175 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q147 q168
                     (Cash.Proof.both _ _ _ _ _ _ _ q170 q173 q174) :); have q180 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q81 q175 (Cash.Proof.both _ _ _ _ _ _ _ q177 q178 q179) :);
                     have q181 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q150 q180 (@Cash.Proof.both ℝ _ q109 _ q153 _ _ _ _ q42 (@Cash.Proof.both ℝ _ q19 _ q148 q106 _ _ _ q33 q103 (@Cash.Proof.azl ℝ q9 Cash.Proof.z))
                     (@Cash.Proof.azl ℝ q9 Cash.Proof.z)) :); (Cash.Proof.hfalse q181 :) :); (Or.elim (Or.imp q29 q38 (And.right q39)) q146 q182 :)
                   exact Classical.byContradiction q184))

lemma Sound.zero (a) : Sound t w v x 0 a (fun _ => v) :=
  ⟨fun _ => .refl _, fun _ => .refl _, fun _ h _ => h.window⟩

lemma Sound.join (ht : 32 ≤ t) {k a b}
    (m : ∀ s, Allocation k s) {d : Bool → Children (Ω → K)} {y}
    (zero : ∀ s j, (m s).n j = 0 → ∀ i, d i s j = v)
    (good : ∀ (s : Share) (j),
      Sound t w v x ((m s).n j) (a + log (s.val j)) (fun i => d i s j))
    (h : Correct (precision t k) w v d y)
    (e : |a-b| ≤ 0.001 * radius t k) :
    Sound t w v x k b y := by
  refine ⟨fun g => h.cross fun s j => (good s j).cross g,
    fun g => h.base fun s j => (good s j).base g,?_⟩
  intro T i z hv g p hp
  apply h.track
  intro s
  refine ⟨(m s).n,(m s).total,fun _ => (m s).zero ht,?_⟩

  intro j q hq
  rcases Nat.eq_zero_or_pos ((m s).n j) with e0|pos
  · rw [e0,zero s j e0]
    exact hv q
  · exact (good s j).track (i := i) z hv g q
      ((m s).window ht pos p.pos (by (set_option backward.isDefEq.respectTransparency false in
                                      rename_i qqi1
                                      let qq2 := log p.r
                                      let qq3 := qq2 - (z + a)
                                      let qq4 := |qq3|
                                      let qq6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                      have qq7 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre z 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      let qq8 := Cash.Proof.pre a 1 Cash.Proof.eps
                                      have qq9 := @Cash.Proof.cLeaf ℝ qq6 qq8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have qq10 := Cash.Proof.both _ _ _ _ _ _ _ qq7 qq9 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                      have qq11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ z a _ _ _ (@Cash.Proof.normAtom ℝ _ z) (@Cash.Proof.normAtom ℝ _ a) (@Cash.Proof.aj ℝ _ _ _)) qq10
                                      let qq12 := Cash.Proof.pre qq2 1 Cash.Proof.eps
                                      let qq13 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq12
                                      let qq14 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq8
                                      let qq15 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre z 1 Cash.Proof.eps)
                                      let qq16 := Cash.Proof.node qq14 qq13
                                      have qq17 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq6 qq13 qq14) (@Cash.Proof.aj ℝ qq6 qq15 qq16)
                                      have qq18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq2) qq11 qq17
                                      let qq19 := Cash.Proof.pre qq4 1 Cash.Proof.eps
                                      have qq20 := @Cash.Proof.cLeaf ℝ qq6 qq19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have qq21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq4) qq20
                                      let qq22 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq19
                                      let qq23 := Cash.Proof.node qq15 qq22
                                      have qq24 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq6 qq15 qq22) (@Cash.Proof.aj ℝ qq6 qq23 qq16)
                                      have qq26 := fun (qq5 : |qq3| = qq3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq18 qq21 qq24) qq5
                                      have qq28 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre z 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have qq29 := @Cash.Proof.cLeaf ℝ qq6 qq8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have qq30 := @Cash.Proof.cLeaf ℝ qq6 qq12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have qq31 := Cash.Proof.both _ _ _ _ _ _ _ qq29 qq30 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                      have qq32 := Cash.Proof.both _ _ _ _ _ _ _ qq28 qq31 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                      have qq33 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ qq18 qq32) qq21 (@Cash.Proof.left0 ℝ _ _ _ qq22 _ _ (@Cash.Proof.aj ℝ _ _ qq22) (@Cash.Proof.aj ℝ _ _ _))
                                      have qq35 := fun (qq27 : |qq3| = -qq3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq33 qq27
                                      have qq36 := And.right (And.right (@Cash.Rules.abs_rule ℝ qq6 qq3))
                                      have qq38 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                      have qq39 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ qq6 10)
                                      have qq40 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                      have qq41 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                      have qq42 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq39 qq40) (@Cash.Proof.normNat ℝ qq6 10) qq41
                                      have qq43 := Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                      have qq44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1, 0, 999⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                      have qq45 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq6 1) (Cash.Proof.invConst _ _ _ qq42 qq43) qq44
                                      have qq46 := Eq.trans (@Cash.Rules.div_rule ℝ qq6 (Nat.cast 1) (10 ^ 3)) qq45
                                      let qq47 := Cash.Proof.pre (radius t k) 1 Cash.Proof.eps
                                      have qq48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999⟩) (⟨1, 0, 0⟩) (⟨1, 0, 999⟩) (@Cash.Proof.epsL ℝ qq6 qq47) rfl
                                      have qq49 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.decimalNeg ℝ qq6 1 3) qq46) (@Cash.Proof.normAtom ℝ qq6 (radius t k)) qq48
                                      let qq50 := Cash.Proof.pre |a - b| 1 Cash.Proof.eps
                                      have qq51 := @Cash.Proof.cLeaf ℝ qq6 qq50 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have qq52 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq6 (|a - b|)) qq51
                                      have qq53 := @Cash.Proof.ajs ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 999⟩ qq47) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq50)
                                      have qq54 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq49 qq52 qq53) e
                                      have qq55 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have qq56 := Cash.Proof.both _ _ _ _ _ _ _ qq55 qq9 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                      have qq57 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub ℝ _ a b _ _ _ (@Cash.Proof.normAtom ℝ _ a) (@Cash.Proof.normNeg ℝ _ b _ _ (@Cash.Proof.normAtom ℝ _ b) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl))
                                        (@Cash.Proof.ajs ℝ _ _ _)) qq56
                                      have qq58 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have qq59 := Cash.Proof.both _ _ _ _ _ _ _ qq58 qq29 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                      have qq60 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 (|a - b|)) (Cash.Proof.normNeg _ _ _ qq57 qq59) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _)
                                        (@Cash.Proof.aj ℝ _ _ _))
                                      have qq61 := And.right (And.right (@Cash.Rules.abs_rule ℝ qq6 (a - b)))
                                      have qq62 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq60 (And.left qq61)
                                      let qq63 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)
                                      let qq64 := Cash.Proof.node qq63 qq22
                                      have qq65 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq6 qq22 qq63) (@Cash.Proof.aj ℝ qq6 qq15 qq64)
                                      let qq66 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq8
                                      have qq67 := @Cash.Proof.left0 ℝ _ qq14 qq13 qq66 Cash.Proof.z qq13 qq29 (@Cash.Proof.azl ℝ qq6 qq13)
                                      let qq68 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq50
                                      have qq69 := Cash.Proof.right0 _ _ _ _ _ qq67 (@Cash.Proof.aj ℝ qq6 qq13 qq68)
                                      have qq70 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node qq15 qq64) (Cash.Proof.node qq13 qq68)
                                      have qq72 := @Cash.Rules.div_rule ℝ qq6 (Nat.cast 1001) (10 ^ 3)
                                      have qq73 := Cash.Proof.mLeaf _ _ _ (⟨1001, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1001, 0, 999⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                      have qq74 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq6 1001) (Cash.Proof.invConst _ _ _ qq42 qq43) qq73
                                      have qq75 := Eq.trans (@Cash.Rules.decimalNeg ℝ qq6 1001 3) (Eq.trans qq72 qq74)
                                      have qq76 := Cash.Proof.mLeaf _ _ _ (⟨1001, 0, 999⟩) (⟨1, 0, 0⟩) (⟨1001, 0, 999⟩) (@Cash.Proof.epsL ℝ qq6 qq47) rfl
                                      have qq77 := Cash.Proof.normMul _ _ _ _ _ qq75 (@Cash.Proof.normAtom ℝ qq6 (radius t k)) qq76
                                      have qq78 := @Cash.Proof.cLeaf ℝ qq6 qq47 (⟨1001, 0, 999⟩) (⟨0, 1001, 999⟩) rfl
                                      have qq79 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq4) (Cash.Proof.normNeg _ _ _ qq77 qq78) (@Cash.Proof.aj ℝ _ _ _)
                                      have qq81 := @Cash.Proof.cLeaf ℝ qq6 qq19 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have qq82 := @Cash.Proof.left1 ℝ _ qq63 qq22 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq19) Cash.Proof.z qq63 qq81 (@Cash.Proof.azr ℝ qq6 qq63)
                                      have qq83 := Cash.Proof.left1 _ _ _ _ _ qq82 (@Cash.Proof.aj ℝ qq6 qq15 qq63)
                                      let qq84 := Cash.Proof.leaf ⟨0, 1001, 999⟩ qq47
                                      let qq85 := Cash.Proof.node qq68 qq84
                                      have qq86 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq6 qq68 qq84) (@Cash.Proof.aj ℝ qq6 qq13 qq85)
                                      let qq87 := Cash.Proof.node qq15 qq63
                                      have qq88 := @Cash.Proof.aj ℝ qq6 qq87 (Cash.Proof.node qq13 qq85)
                                      let qq90 := qq2 - (z + b)
                                      have qq91 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq2) (@Cash.Proof.normNeg ℝ _ _ _ qq87 (@Cash.Proof.normAdd ℝ _ z b _ _ _ (@Cash.Proof.normAtom ℝ _ z) (@Cash.Proof.normAtom ℝ _ b)
                                        (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.both ℝ _ _ _ qq15 qq63 _ _ _ qq7 qq58 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z))) (@Cash.Proof.ajs ℝ qq6 qq13 qq87)
                                      have qq92 := Cash.Proof.normNeg _ _ _ qq91 (@Cash.Proof.both ℝ _ qq87 qq13 _ _ _ _ _ (@Cash.Proof.both ℝ _ qq15 qq63 _ _ _ _ _ qq28 qq55 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)) qq30
                                        (@Cash.Proof.azl ℝ qq6 Cash.Proof.z))
                                      have qq93 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 (|qq90|)) qq92 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _)
                                        (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                      have qq94 := And.left (And.right (@Cash.Rules.abs_rule ℝ qq6 qq90))
                                      have qq95 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq93 qq94
                                      let qq96 := Cash.Proof.pre |qq90| 1 Cash.Proof.eps
                                      have qq97 := @Cash.Proof.cLeaf ℝ qq6 qq96 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have qq98 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq6 (|qq90|)) qq97
                                      let qq99 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq47
                                      have qq100 := @Cash.Proof.ajs ℝ qq6 qq99 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq96)
                                      have qq101 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 (radius t k)) qq98 qq100
                                      have qq102 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq101 hp
                                      let qq103 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre z 1 Cash.Proof.eps)
                                      let qq104 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)
                                      have qq105 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ qq97 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ qq6 qq103 qq104)
                                      let qq106 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq12
                                      let qq107 := Cash.Proof.node qq103 qq104
                                      have qq108 := @Cash.Proof.aj ℝ qq6 qq107 (Cash.Proof.node qq106 qq99)
                                      have qq109 := Cash.Proof.both _ _ _ _ _ _ _ qq105 (@Cash.Proof.aj ℝ qq6 qq106 qq99) qq108
                                      have qq110 := Cash.Proof.both _ _ _ _ _ _ _ qq28 qq55 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                      have qq111 := @Cash.Proof.aLeaf ℝ qq6 qq47 (⟨0, 1001, 999⟩) (⟨1, 0, 0⟩) (⟨0, 1, 999⟩) rfl
                                      have qq112 := @Cash.Proof.aj ℝ qq6 qq68 (Cash.Proof.leaf ⟨0, 1, 999⟩ qq47)
                                      have qq113 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.node qq68 (Cash.Proof.leaf ⟨0, 1, 999⟩ qq47))
                                      have qq114 := Cash.Proof.both _ _ _ _ _ _ _ qq30 (Cash.Proof.left1 _ _ _ _ _ qq111 qq112) qq113
                                      let qq119 := Cash.Proof.node qq66 qq106
                                      have qq120 := And.left (And.right (@Cash.Rules.abs_rule ℝ qq6 (a - b)))
                                      have qq121 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ qq68 _ _ (@Cash.Proof.normAtom ℝ qq6 (|a - b|)) qq57 (@Cash.Proof.right1 ℝ _ qq104 qq14 qq68 _ _
                                        (@Cash.Proof.ajs ℝ _ qq68 qq14) (@Cash.Proof.aj ℝ _ qq104 _))) qq120
                                      let qq122 := Cash.Proof.node qq104 qq22
                                      have qq123 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq6 qq22 qq104) (@Cash.Proof.aj ℝ qq6 qq103 qq122)
                                      have qq124 := @Cash.Proof.left0 ℝ _ qq66 qq106 qq14 Cash.Proof.z qq106 qq9 (@Cash.Proof.azl ℝ qq6 qq106)
                                      let qq125 := Cash.Proof.node qq106 qq68
                                      have qq126 := @Cash.Proof.right0 ℝ _ qq14 qq68 qq119 qq106 qq125 qq124 (@Cash.Proof.aj ℝ qq6 qq106 qq68)
                                      have qq127 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node qq103 qq122) qq125
                                      have qq129 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.left1 ℝ _ qq104 qq22 _ _ qq104 qq81 (@Cash.Proof.azr ℝ _ qq104)) (@Cash.Proof.aj ℝ qq6 qq103 qq104)
                                      let qq130 := Cash.Proof.node qq106 qq85
                                      have qq131 := @Cash.Proof.left1 ℝ _ qq106 qq68 qq84 qq85 qq130 (@Cash.Proof.aj ℝ qq6 qq68 qq84) (@Cash.Proof.aj ℝ qq6 qq106 qq85)
                                      have qq132 := Cash.Proof.both _ _ _ _ _ _ _ qq129 qq131 (@Cash.Proof.aj ℝ qq6 qq107 qq130)
                                      have qq134 := Cash.Proof.both _ _ _ _ _ _ _ qq7 qq58 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                      have qq135 := @Cash.Proof.cLeaf ℝ qq6 qq12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have qq136 := Cash.Proof.both _ _ _ _ _ _ _ qq134 qq135 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                      have qq137 := @Cash.Proof.normNeg ℝ _ (-qq90) (Cash.Proof.node qq107 qq106) (Cash.Proof.node qq87 qq13) qq92 qq136
                                      let qq138 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq96
                                      let qq139 := Cash.Proof.node qq15 qq138
                                      have qq140 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq6 qq138 qq15) (@Cash.Proof.aj ℝ qq6 qq139 qq63)
                                      have qq141 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node qq139 qq63) qq13
                                      have qq142 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 (|qq90|)) qq137 (Cash.Proof.right0 _ _ _ _ _ qq140 qq141)
                                      have qq143 := And.right (And.right (@Cash.Rules.abs_rule ℝ qq6 qq90))
                                      have qq144 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq142 (And.left qq143)
                                      have qq145 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.left1 ℝ _ qq15 qq138 _ _ qq15 qq97 (@Cash.Proof.azr ℝ _ qq15)) (@Cash.Proof.aj ℝ qq6 qq15 qq63)
                                      have qq146 := @Cash.Proof.aj ℝ qq6 qq87 (Cash.Proof.node qq13 qq99)
                                      have qq147 := Cash.Proof.both _ _ _ _ _ _ _ qq145 (@Cash.Proof.aj ℝ qq6 qq13 qq99) qq146
                                      have qq152 := fun (qq1 : ¬qq4 ≤ OfScientific.ofScientific 1001 true 3 * radius t k) => have qq80 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq79 (@Cash.Proof.negLE ℝ _ qq4 _ qq1) :);
                                        have qq117 := (fun (qq37 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node qq23 qq16)) => have qq71 := (Cash.Proof.hadd _ _ _ _ _ qq37 qq62 (Cash.Proof.both _ _ _ _ _ _ _ qq65 qq69 qq70) :);
                                        have qq89 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ qq71 qq80 (Cash.Proof.both _ _ _ _ _ _ _ qq83 qq86 qq88) :); have qq115 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq89
                                        (Cash.Proof.hadd _ _ _ _ _ qq95 qq102 qq109) (Cash.Proof.both _ _ _ _ _ _ _ qq110 qq114 qq113) :); have qq116 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq54 qq115
                                        (@Cash.Proof.both ℝ _ _ _ qq68 _ _ _ _ (@Cash.Proof.cLeaf ℝ _ qq50 _ _ rfl) (@Cash.Proof.cLeaf ℝ _ qq47 _ _ rfl) (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)) :); (Cash.Proof.hfalse qq116 :) :);
                                        have qq150 := (fun (qq118 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node (Cash.Proof.node qq103 qq22) qq119)) => have qq128 := (Cash.Proof.hadd _ _ _ _ _ qq118 qq121
                                        (Cash.Proof.both _ _ _ _ _ _ _ qq123 qq126 qq127) :); have qq133 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ qq128 qq80 qq132 :);
                                        have qq148 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq133 (Cash.Proof.hadd _ _ _ _ _ qq144 qq102 qq147) (@Cash.Proof.both ℝ _ qq107 qq130 qq87 _ _ _ _ qq134
                                        (@Cash.Proof.both ℝ _ qq106 qq85 qq13 qq99 _ _ _ qq135 (Cash.Proof.left1 _ _ _ _ _ qq111 qq112) qq113) qq113) :); have qq149 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq54 qq148
                                        (@Cash.Proof.both ℝ _ _ _ qq68 _ _ _ _ (@Cash.Proof.cLeaf ℝ _ qq50 _ _ rfl) (@Cash.Proof.cLeaf ℝ _ qq47 _ _ rfl) (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)) :); (Cash.Proof.hfalse qq149 :) :);
                                        (Or.elim (Or.imp qq26 qq35 (And.right qq36)) qq117 qq150 :)
                                      exact Classical.byContradiction qq152)) q.pos hq)

lemma allow {C : ℝ} (hC : 1 ≤ C) (hA : reserve C ≤ A) (ht : A ≤ t)
    {k} (hk : 1 ≤ k) (m : ∀ s, Allocation k s)
    {d : Children (Ω → K)} {thin} {z : Zoom K}
    (zero : ∀ s j, (m s).n j = 0 → d s j = v)
    (width : ∀ s j, Width z (cost A t thin ((m s).n j)) (d s j - v)) :
    Allows z C (precision t k) (cost A t thin k) v d := by
  have ht' := ((reserve_big C).trans hA).trans ht
  refine ⟨fun s j h => zero s j ((m s).zero ht' h), ?_⟩
  intro s
  obtain ⟨a,b,ha,hb,g,p⟩ := pay hC hA ht hk (m s) thin
  refine ⟨a,b,ha,hb,?_,p⟩
  intro j
  rcases Nat.eq_zero_or_pos ((m s).n j) with e|pos
  · rw [zero s j e,sub_self]
    exact .zero
  · exact (width s j).mono (g _ pos)

end Token

namespace Game

variable [CharZero K] (G : Game K) [G.Live] {σ : Arch K} {C A t : ℝ}

open Token

/-- Run the token recursion for a sign input. -/
theorem grow_sign (hf : Fuel (.focus σ) C)
    (hA : reserve C ≤ A) (ht : A ≤ t)
    (thin : Bool → Bool)
    {v : G.Signal} (hv : Sign v)
    {x : Bool → Slot A → G.Signal}
    (hx : ∀ i u, Width (.focus σ) (cost A t (thin i) 1) (x i u - v))
    {n : ℕ} (hn : 1 ≤ n) {b} (hb : Center n b) :
    G.Get t (fun U =>
      ∃ y : Bool → G.Signal,
        (∀ i, Width (.focus σ) (cost A t (thin i) n) (y i - v)) ∧
        ∀ w ∈ U, Sound t w v x n b y) := by
  have ht' := ((reserve_big C).trans hA).trans ht
  let P (U : G.Scope) (k : ℕ) (a : ℝ) :=
    ∃ y : Bool → G.Signal,
      (∀ i, Width (.focus σ) (cost A t (thin i) k) (y i - v)) ∧
      ∀ w ∈ U, Sound t w v x k a y
  refine (share ht' P ?_ ?_ (n+1) (by omega)).map
    (fun _ h => h n (by omega) hn b hb)
  · rintro _ _ sub _ _ ⟨y,g,s⟩
    exact ⟨y,g,fun w hw => s w (sub hw)⟩
  intro k hk a ha U ih
  by_cases leaf : k = 1
  · subst k
    let u : Slot A := ⟨exp a, ha.leaf hA⟩
    exact Get.pure fun _ _ _ e =>
      ⟨fun i => x i u, fun i => hx i u,
        fun _ _ => .leaf ht' u (by simpa only [u,log_exp])⟩
  let m (s : Share) : Allocation k s := (allocate (by omega) s).some
  have child (s : Share) (j : Fin 3) :
      ∃ y : Bool → G.Signal,
        ((m s).n j = 0 → ∀ i, y i = v) ∧
        (∀ i, Width (.focus σ) (cost A t (thin i) ((m s).n j)) (y i - v)) ∧
        ∀ w ∈ U, Sound t w v x ((m s).n j) (a + log (s.val j)) y := by
    rcases Nat.eq_zero_or_pos ((m s).n j) with e|pos
    · rw [e]
      exact ⟨fun _ => v,fun _ _ => rfl,fun _ => by rw [sub_self]; exact .zero,fun _ _ => .zero _⟩
    · obtain ⟨y,h⟩ := ih _ ((m s).lt hk j) pos _ ((m s).center pos ha)
      exact ⟨y,fun _ => by omega,h⟩
  choose d zero width good using child
  refine (G.correct hf (precision_big ht' hk) hv (x := fun i s j => d s j i)
    (fun i => allow hf.big hA ht hk m (fun s j e => zero s j e i)
      (fun s j => width s j i))).map ?_
  rintro V ⟨y,hy,cy⟩ sub b e
  exact ⟨y,hy,fun w hw => .join ht' m zero (fun s j => good s j w (sub hw)) (cy w hw) e⟩

end Game

/-- A zero-one signal. -/
def Bit (v : Ω → K) := ∀ i, v i = 0 ∨ v i = 1

namespace Token

/-! ## Sign scaling -/

def signed (v : Ω → K) := 1 + (-2 : K) • v

lemma sign {v : Ω → K} (h : Bit v) : Sign (signed v) := by
  intro i
  rcases h i with g|g
  · left; simp [signed,g]
  · right; simp [signed,g]; ring

def back (v : Ω → K) := (-2 : K)⁻¹ • (v - 1)

variable [CharZero K] {w : Watch K Ω} {A t : ℝ} {c : w.R.Hue} {x₁ x₂ : Ω → K}

lemma forward_back (v : Ω → K) : back (signed v) = v := by
  rw [back,signed,add_sub_cancel_left,inv_smul_smul₀ (by norm_num : (-2 : K) ≠ 0)]

omit [CharZero K] in
lemma signed_like (h : c.Like (w.e x₁) (w.e x₂)) :
    c.Like (w.e (signed x₁)) (w.e (signed x₂)) := by
  simp only [signed,map_add,map_smul]
  exact .add (.refl _) (h.smul _)

omit [CharZero K] in
lemma back_like (h : c.Like (w.e x₁) (w.e x₂)) :
    c.Like (w.e (back x₁)) (w.e (back x₂)) := by
  simp only [back,map_smul,map_sub]
  exact (h.sub (.refl _)).smul _

lemma scale {x : Bool → Slot A → Ω → K} {k : ℕ} {a v y}
    (h : Sound t w (signed v) (fun i u => signed (x i u)) k a y) :
    Sound t w v x k a (fun i => back (y i)) := by
  refine ⟨fun g => back_like (h.cross fun u => signed_like (g u)), ?_, ?_⟩
  · intro c i g
    simpa only [forward_back] using back_like (h.base (i := i) fun u => signed_like (g u))
  · intro T i z hv hx
    rw [back,map_smul,map_sub,map_one]
    refine .smul (.sub (h.track z ?_ ?_) .one) _
    · intro p
      rw [signed,map_add,map_one,map_smul,map_add,p.one,map_smul,zero_add]
      exact T.scalar _ _ (hv p) _
    · intro u
      rw [signed,map_add,map_one,map_smul]
      exact .add .one ((hx u).smul _)

/-- Input error budget. -/
def allowance (A t : ℝ) (thin : Bool) := if thin then -A*t^2 else 100*t

omit [CharZero K] in
lemma cost_forward {σ : Arch K} (hA : 1000 ≤ A) (ht : A ≤ t) {thin}
    (hx : Width (.focus σ) (allowance A t thin) (x₁ - x₂)) :
    Width (.focus σ) (cost A t thin 1) (signed x₁ - signed x₂) := by
  rw [signed,signed,add_sub_add_left_eq_sub, ← smul_sub, neg_smul,two_smul K]
  exact (hx.add hx).neg.mono (one hA ht thin)

lemma cost_back {σ : Arch K} (hA : 32 ≤ A) (ht : A ≤ t) {thin k}
    (hx : Width (.focus σ) (cost A t thin k) (x₁ - signed x₂)) :
    Width (.focus σ) (tokError k A t thin) (back x₁ - x₂) := by
  rw [← forward_back x₂,back,back, ← smul_sub,sub_sub_sub_cancel_right]
  exact hx.half.mono (cost_le hA ht thin k)

end Token

open Token

/-- Token gate on a bit signal. -/
theorem Game.grow [CharZero K] (G : Game K) [G.Live]
    {σ : Arch K} {C A t : ℝ} (hf : Fuel (.focus σ) C)
    (hA : reserve C ≤ A) (ht : A ≤ t)
    {m L : ℕ} (hm : 1 ≤ m) (hle : m ≤ L) (hle' : L ≤ 2*m)
    (thin : Bool → Bool)
    {v : G.Signal} (hv : Bit v)
    {x : Bool → Slot A → G.Signal}
    (hx : ∀ i u, Width (.focus σ) (allowance A t (thin i)) (x i u - v)) :
    G.Get t (fun U =>
      ∃ y : Bool → G.Signal,
        (∀ i, Width (.focus σ) (tokError m A t (thin i)) (y i - v)) ∧
        ∀ w ∈ U, Sound t w v x m (log L) y) := by
  refine (G.grow_sign hf hA ht thin (sign hv)
    (fun i u => cost_forward ((reserve1000 C).trans hA) ht (hx i u))
    hm (.root hm hle hle')).map ?_
  rintro U ⟨y,width,h⟩
  exact ⟨_, fun i => cost_back ((reserve_big C).trans hA) ht (width i),
    fun w hw => scale (h w hw)⟩

end OAI.NumberTheory.RankCircuits.Sharp
