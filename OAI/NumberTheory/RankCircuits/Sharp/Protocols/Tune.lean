-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Advance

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

namespace Plan

/-- LP precision u and constant A in the tuning range for p. -/
structure Tune (p : Plan K) (u A : ℝ) : Prop where
  «constant» : 10000*p.C ≤ A
  large : A ≤ u
  double : p.g = 2*u

namespace Tune
variable {p : Plan K} {u A : ℝ} (t : p.Tune u A)
include t

theorem bounds : 1 ≤ u ∧ 10000*p.C ≤ A ∧ A ≤ u ∧ p.g = 2*u :=
  ⟨by (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1 qi2
       have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 9998)
       have q8 := fun (q1 : ¬1 ≤ u) => have q2 : (u : ℝ) < 1 := ((not_le.mp q1) :); have q4 : ((10000 * p.C) : ℝ) ≤ A := ((@constant _ _ qi2 _ _ _ t) :); have q5 : (1 : ℝ) ≤ p.C := ((@abs _ _ qi2 p) :);
         have q6 : (A : ℝ) ≤ u := ((@large _ _ qi2 _ _ _ t) :); (lt_irrefl _ (by linear_combination q2 + q4 + 10000 * q5 + q6 : (0 : ℝ) < 0) :)
       exact Classical.byContradiction q8),t.constant,t.large,t.double⟩

theorem tiny : 20*p.eps ≤ exp (-u) := by
  unfold eps
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 18)
   let q3 := rexp (-p.g)
   let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q5 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)
   have q6 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
   have q7 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q8 := Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 0⟩) (⟨1, 0, 0⟩) (⟨83333, 0, 0⟩) q7 rfl
   have q9 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q10 := Cash.Proof.mLeaf _ _ _ (⟨193494, 0, 0⟩) (⟨1, 0, 0⟩) (⟨193494, 0, 0⟩) q9 rfl
   have q11 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 83333, 0⟩) (⟨83333, 0, 0⟩) rfl
   have q12 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨193494, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q13 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q5 q6 (@Cash.Proof.hpos ℝ q4 (⟨5, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q8 q10 (Cash.Proof.left0 _ _ _ _ _ q11 q12) (@Eq.refl Bool true)
   have q14 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨193494, 0, 0⟩) (⟨0, 193494, 0⟩) rfl
   have q15 := Cash.Proof.both _ _ _ _ _ _ _ q11 q14 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q16 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q17 := Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 0⟩) (⟨1, 0, 83332⟩) (⟨1, 0, 0⟩) q16 rfl
   have q18 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q19 := Cash.Proof.mLeaf _ _ _ (⟨0, 193494, 0⟩) (⟨1, 0, 83332⟩) (⟨0, 193494, 83332⟩) q18 rfl
   have q20 := Cash.Proof.mulL _ _ _ _ _ _ q17 q19 (@Cash.Proof.aj ℝ _ _ _)
   have q21 := Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 83332⟩) rfl) q20 (Cash.L.negD _ _ 1 q15 (Cash.L.packD _ _ q13))
   have q22 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q23 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 193494, 83332⟩) (⟨193494, 0, 83332⟩) rfl
   have q24 := Cash.Proof.both _ _ _ _ _ _ _ q22 q23 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q25 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨193494, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q24 q21)
   have q26 := @Cash.Proof.hpos ℝ q4 (⟨100000000, 0, 69314718⟩) rfl
   have q27 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q28 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
   have q29 := Cash.L.log2Upper _ _ q6 (Cash.Proof.left1 _ _ _ _ _ q27 q28)
   have q30 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q31 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q18 rfl
   have q32 := Cash.Proof.mulL _ _ _ _ _ _ q30 q31 (@Cash.Proof.aj ℝ _ _ _)
   have q33 := Cash.L.posScaleD _ _ _ 1 q26 q32 (Cash.L.packD _ _ q29)
   have q34 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q33
   have q35 := @Cash.Proof.hpos ℝ q4 (⟨18045228371343448610629, 0, 26041562499⟩) rfl
   have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨18045228371343448610629, 0, 26041562499⟩) (⟨18045228371343448610629, 0, 26041562499⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q37 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨18045228371343448610629, 0, 26041562499⟩) (⟨0, 83308035611165120, 83332⟩) q18 rfl
   have q38 := Cash.Proof.mulL _ _ _ _ _ _ q36 q37 (@Cash.Proof.aj ℝ _ _ _)
   have q39 := And.left (And.right (And.right (@bounds _ _ qi2 _ _ _ t)))
   let q40 := Cash.Proof.pre A 1 Cash.Proof.eps
   have q41 := @Cash.Proof.cLeaf ℝ q4 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q42 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 A) q41
   let q43 := Cash.Proof.pre u 1 Cash.Proof.eps
   let q44 := Cash.Proof.leaf ⟨1, 0, 0⟩ q43
   let q45 := Cash.Proof.leaf ⟨0, 1, 0⟩ q40
   have q46 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 u) q42 (@Cash.Proof.aj ℝ q4 q44 q45)
   have q47 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q46 q39
   have q48 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q34 q35 q38) (Cash.L.unpackD _ _ (Cash.L.packD _ _ q47)) (@Cash.Proof.both ℝ _ _ _ q44 q45 _ _ _ (@Cash.Proof.aj ℝ _ _ q44) (@Cash.Proof.aj ℝ _ _ q45)
     (@Cash.Proof.aj ℝ _ _ _))
   let q50 := Cash.Proof.pre q3 1 Cash.Proof.eps
   let q51 := Cash.Proof.leaf ⟨20, 0, 0⟩ q50
   let q52 := Cash.Proof.pre (Cash.L.Lg q51) 1 Cash.Proof.eps
   let q53 := Cash.Proof.leaf ⟨1, 0, 0⟩ q52
   let q54 := Cash.Proof.pre (log (rexp (-u))) 1 Cash.Proof.eps
   let q55 := Cash.Proof.leaf ⟨0, 1, 0⟩ q54
   let q56 := Cash.Proof.node q53 q55
   have q57 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q4 Cash.Proof.z))
     (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (-u)))
   have q58 := Cash.Proof.mLeaf _ _ _ (⟨20, 0, 0⟩) (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q50) rfl
   have q59 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 20) (@Cash.Proof.normAtom ℝ q4 q3) q58
   let q60 := Cash.Proof.pre (rexp (-u)) 1 Cash.Proof.eps
   have q61 := @Cash.Proof.cLeaf ℝ q4 q60 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q62 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp (-u))) q61
   have q63 := @Cash.Proof.aj ℝ q4 q51 (Cash.Proof.leaf ⟨0, 1, 0⟩ q60)
   have q65 := Cash.Proof.mLeaf _ _ _ (⟨20, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q50) rfl
   have q66 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 19⟩) (⟨0, 1, 19⟩) (@Cash.Proof.epsR ℝ q4 q60) rfl
   have q67 := Cash.Proof.mulL _ _ _ _ _ _ q65 q66 (@Cash.Proof.aj ℝ _ _ _)
   have q69 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q50) rfl
   have q70 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 19⟩) (⟨20, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q60) rfl
   have q72 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp (-u))) (@Cash.Proof.normAtom ℝ q4 (log (rexp (-u))))
   have q73 := @Cash.Proof.cLeaf ℝ q4 q60 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q74 := @Cash.Proof.left1 ℝ _ q51 (Cash.Proof.leaf ⟨0, 1, 0⟩ q60) (Cash.Proof.leaf ⟨1, 0, 0⟩ q60) Cash.Proof.z q51 q73 (@Cash.Proof.azr ℝ q4 q51)
   have q75 := @Cash.Proof.cLeaf ℝ q4 q54 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q76 := Cash.Proof.leaf ⟨1, 0, 0⟩ q54
   have q77 := @Cash.Proof.left1 ℝ _ q53 q55 q76 Cash.Proof.z q53 q75 (@Cash.Proof.azr ℝ q4 q53)
   have q78 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨20, 0, 0⟩) rfl) q69 (@Cash.L.topD ℝ _ _)
   have q82 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q43) rfl
   have q83 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 2) (@Cash.Proof.normAtom ℝ q4 u) q82
   let q84 := Cash.Proof.pre p.g 1 Cash.Proof.eps
   have q85 := @Cash.Proof.cLeaf ℝ q4 q84 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q86 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 p.g) q85
   let q87 := Cash.Proof.leaf ⟨0, 1, 0⟩ q84
   have q88 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨2, 0, 0⟩ q43) q87
   have q89 := And.right (And.right (And.right (@bounds _ _ qi2 _ _ _ t)))
   have q90 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q83 q86 q88) q89
   have q91 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q43) rfl
   have q92 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q84) rfl
   have q93 := @Cash.Proof.aj ℝ q4 q44 (Cash.Proof.leaf ⟨0, 1, 1⟩ q84)
   have q94 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q91 q92 q93) (Cash.L.packD _ _ q90)
   have q95 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node q44 (Cash.Proof.leaf ⟨0, 1, 1⟩ q84)) Cash.Proof.Kind.eq q94
   have q96 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q4 q43) rfl
   have q97 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q84) rfl
   let q98 := Cash.Proof.leaf ⟨1, 0, 0⟩ q84
   have q99 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 2, 0⟩ q43) q98
   have q100 := Cash.Proof.heqMul _ _ _ q95 (Cash.Proof.mulL _ _ _ _ _ _ q96 q97 q99)
   have q102 := @Cash.Proof.aLeaf ℝ q4 q43 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
   let q103 := Cash.Proof.leaf ⟨0, 1, 0⟩ q43
   have q104 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨18045228371343448610629, 0, 26041562499⟩ Cash.Proof.eps) q103
   let q105 := Cash.Proof.node (Cash.Proof.leaf ⟨18045228371343448610629, 0, 26041562499⟩ Cash.Proof.eps) q103
   have q106 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q102 q104) (@Cash.Proof.aj ℝ q4 q105 q98)
   have q107 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨0, 83308035611165120, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q53
   let q108 := Cash.Proof.node q53 (Cash.Proof.leaf ⟨0, 83308035611165120, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   let q109 := Cash.Proof.node q55 q45
   have q110 := Cash.Proof.both _ _ _ _ _ _ _ q107 (@Cash.Proof.ajs ℝ q4 q45 q55) (@Cash.Proof.aj ℝ q4 q108 q109)
   have q111 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q105 q98) (Cash.Proof.node q108 q109)
   let q114 := Cash.Proof.leaf ⟨0, 1, 0⟩ q52
   let q115 := Cash.Proof.pre (log q3) 1 Cash.Proof.eps
   let q116 := Cash.Proof.leaf ⟨1, 0, 0⟩ q115
   let q117 := Cash.Proof.node q116 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   let q118 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node q114 q117)
   have q119 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q120 := @Cash.Proof.cLeaf ℝ q4 q115 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q121 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q122 := Cash.Proof.both _ _ _ _ _ _ _ q120 q121 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q123 := Cash.Proof.left1 _ _ _ _ _ q122 (@Cash.Proof.azr ℝ q4 q53)
   have q124 := Cash.Proof.both _ _ _ _ _ _ _ q119 q123 (@Cash.Proof.azl ℝ q4 q53)
   have q125 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨5, 0, 0⟩) (⟨20, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q126 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q127 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q128 := Cash.L.assemble _ _ _ _ _ _ q6 q6 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q126 q127
   have q129 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q130 := Cash.L.assemble _ _ _ _ _ _ q128 q5 (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨5, 0, 0⟩) rfl) q125 q129
   have q131 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q4 q3) (@Cash.Proof.normAtom ℝ q4 (log q3))
   have q132 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q116
   have q133 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q117
   have q134 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q130 q131 (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q51) q58 (Cash.Proof.left1 _ _ _ _ _ q132 q133) q124
   have q135 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q3) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q4 Cash.Proof.z))
     (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (-p.g)))
   have q136 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨20, 0, 0⟩) rfl) q69 (Cash.L.weaken _ 1 3 rfl (Cash.L.packD _ _ q135))
   have q137 := @Cash.Proof.cLeaf ℝ q4 q52 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q138 := @Cash.Proof.cLeaf ℝ q4 q115 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q139 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q140 := Cash.Proof.both _ _ _ _ _ _ _ q138 q139 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q141 := Cash.Proof.both _ _ _ _ _ _ _ q137 q140 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q142 := Cash.Proof.both _ _ _ _ _ _ _ q22 q141 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q144 := fun (q113 : Cash.L.D q118 3) => Cash.L.orClash _ _ _ _ q134 q136 (Cash.L.negD _ _ _ q142 q113)
   have q145 := @Cash.L.unpackD ℝ q4 q118 Cash.Proof.Kind.eq (Cash.L.refute _ _ q144)
   have q146 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q87 _ _ q86 (@Cash.Proof.normNeg ℝ _ _ q116 _ (@Cash.Proof.normAtom ℝ q4 (log q3)) q138) (@Cash.Proof.aj ℝ _ q87 _)) (And.right (Cash.L.Rules.exp
     (-p.g)))
   have q147 := @Cash.Proof.cLeaf ℝ q4 q84 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q148 := Cash.Proof.both _ _ _ _ _ _ _ q147 q120 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q149 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node q98 q116) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q148 (Cash.L.packD _ _ q146))
   have q150 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q84) rfl
   have q151 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q115) rfl
   have q152 := Cash.Proof.mulL _ _ _ _ _ _ q150 q151 (@Cash.Proof.aj ℝ _ q87 _)
   have q153 := @Cash.Proof.hpos ℝ q4 (⟨50000000, 0, 34657358⟩) rfl
   have q154 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
   have q155 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q156 := Cash.L.log2Lower _ _ q6 (Cash.Proof.left0 _ _ _ _ _ q154 q155)
   have q157 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q158 := Cash.Proof.both _ _ _ _ _ _ _ q154 q157 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q159 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q160 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q18 rfl
   have q161 := Cash.Proof.mulL _ _ _ _ _ _ q159 q160 (@Cash.Proof.aj ℝ _ _ _)
   have q162 := Cash.L.posScaleD _ _ _ 2 q153 q161 (Cash.L.negD _ _ 1 q158 (Cash.L.packD _ _ q156))
   have q163 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q164 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
   have q165 := Cash.Proof.both _ _ _ _ _ _ _ q163 q164 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q166 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q165 q162)
   have q167 := @Cash.Proof.hpos ℝ q4 (⟨18045228110927823610629, 0, 26041562499⟩) rfl
   have q168 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨18045228110927823610629, 0, 26041562499⟩) (⟨0, 18045228110927823610629, 26041562499⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q169 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨18045228110927823610629, 0, 26041562499⟩) (⟨83308035610804960, 0, 83332⟩) q18 rfl
   have q170 := Cash.Proof.mulL _ _ _ _ _ _ q168 q169 (@Cash.Proof.aj ℝ _ _ _)
   have q171 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q149 q152) (Cash.Proof.hmul _ _ _ _ _ q166 q167 q170) (@Cash.Proof.both ℝ _ q87 _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ q87 _) (@Cash.Proof.aj ℝ _ _ _)
     (@Cash.Proof.aj ℝ _ _ _))
   have q172 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q87
   let q173 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q87
   have q174 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 18045228110927823610629, 26041562499⟩ Cash.Proof.eps) q173
   have q175 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨83308035610804960, 0, 83332⟩) (⟨83308035610971626, 0, 83332⟩) rfl
   have q176 := Cash.Proof.both _ _ _ _ _ _ _ q138 q175 (@Cash.Proof.azl ℝ _ _)
   have q177 := @Cash.Proof.aj ℝ q4 q114 (Cash.Proof.leaf ⟨83308035610971626, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   let q178 := Cash.Proof.node q114 (Cash.Proof.leaf ⟨83308035610971626, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q179 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 18045228110927823610629, 26041562499⟩ Cash.Proof.eps) q173) q178
   have q180 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q172 q174) (Cash.Proof.left1 _ _ _ _ _ q176 q177) q179
   have q181 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q145 q171 q180
   have q182 := @Cash.Proof.cLeaf ℝ q4 q43 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q183 := Cash.Proof.both _ _ _ _ _ _ _ q182 q75 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q184 := @Cash.Proof.cLeaf ℝ q4 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q185 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 u) q184
   have q186 := @Cash.Proof.cLeaf ℝ q4 q54 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q187 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (log (rexp (-u)))) q186
   have q188 := @Cash.Proof.normSub ℝ _ (-u) (log (rexp (-u))) q103 q55 (Cash.Proof.node q103 q55) q185 q187 (@Cash.Proof.aj ℝ q4 q103 q55)
   have q189 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q188 (And.right (Cash.L.Rules.exp (-u)))
   have q190 := @Cash.L.negD ℝ _ (Cash.Proof.node q103 q55) (Cash.Proof.node q44 q76) 4 q183 (Cash.L.packD _ _ q189)
   have q191 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node q44 q76) Cash.Proof.Kind.eq q190
   let q192 := Cash.Proof.pre p.C 1 Cash.Proof.eps
   have q193 := @Cash.Proof.cLeaf ℝ q4 q192 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q194 := Cash.Proof.both _ _ _ _ _ _ _ q163 q193 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q195 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q196 := @Cash.Proof.cLeaf ℝ q4 q192 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q197 := Cash.Proof.both _ _ _ _ _ _ _ q195 q196 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q198 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) q163) (@Cash.Proof.ajs ℝ _ _ _)) (@abs _ _ qi2 p)
   have q199 := Cash.L.negD _ _ 6 q194 (Cash.L.negD _ _ 5 q197 (Cash.L.packD _ _ q198))
   have q200 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q192)) Cash.Proof.Kind.ge q199
   have q201 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10000, 0, 0⟩) (⟨0, 10000, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q202 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10000, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q192) rfl
   have q203 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 10000, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨10000, 0, 0⟩ q192)
   have q204 := Cash.Proof.hmul _ _ _ _ _ q200 (@Cash.Proof.hpos ℝ q4 (⟨10000, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q201 q202 q203)
   have q205 := @Cash.Proof.cLeaf ℝ q4 q40 (⟨0, 1, 9999⟩) (⟨1, 0, 9999⟩) rfl
   have q206 := Cash.Proof.both _ _ _ _ _ _ _ q196 q205 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q207 := @Cash.Proof.cLeaf ℝ q4 q192 (⟨0, 10000, 0⟩) (⟨10000, 0, 0⟩) rfl
   have q208 := Cash.Proof.both _ _ _ _ _ _ _ q207 q41 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q209 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q192) rfl
   have q210 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 10000) (@Cash.Proof.normAtom ℝ q4 p.C) q209
   have q211 := @Cash.Proof.cLeaf ℝ q4 q192 (⟨10000, 0, 0⟩) (⟨0, 10000, 0⟩) rfl
   let q212 := Cash.Proof.leaf ⟨1, 0, 0⟩ q40
   have q213 := @Cash.Proof.ajs ℝ q4 q212 (Cash.Proof.leaf ⟨0, 10000, 0⟩ q192)
   have q214 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 A) (Cash.Proof.normNeg _ _ _ q210 q211) q213
   have q215 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q214 (And.left (And.right (@bounds _ _ qi2 _ _ _ t)))
   have q216 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨1, 0, 9999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q192) rfl
   have q217 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 9999⟩) (⟨0, 1, 9999⟩) (@Cash.Proof.epsR ℝ q4 q40) rfl
   have q218 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q192) (Cash.Proof.leaf ⟨0, 1, 9999⟩ q40)
   have q219 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 9999⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q216 q217 q218) (Cash.L.negD _ _ 5 q208 (Cash.L.packD _ _ q215))
   have q220 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q192) (Cash.Proof.leaf ⟨1, 0, 9999⟩ q40)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q206 q219)
   have q221 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10000, 0, 0⟩) (⟨0, 10000, 0⟩) (@Cash.Proof.epsR ℝ q4 q192) rfl
   have q222 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9999⟩) (⟨10000, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q40) rfl
   have q223 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 10000, 0⟩ q192) q212
   have q224 := Cash.Proof.hmul _ _ _ _ _ q220 (@Cash.Proof.hpos ℝ q4 (⟨10000, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q221 q222 q223)
   have q225 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q204 q224 (@Cash.Proof.left1 ℝ _ _ _ _ q212 _ (@Cash.Proof.right0 ℝ _ _ q212 _ _ q212 q211 (@Cash.Proof.azl ℝ _ q212)) (@Cash.Proof.aj ℝ _ _ q212))
   have q226 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q191 q225 (@Cash.Proof.both ℝ _ q44 q76 _ q212 _ _ _ (@Cash.Proof.ajs ℝ _ q44 _) (@Cash.Proof.aj ℝ _ q76 q212) (@Cash.Proof.aj ℝ _ _ _))
   have q227 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨0, 18045228110927823610629, 26041562499⟩) (⟨0, 10000, 0⟩) (⟨0, 18045228371343448610629, 26041562499⟩) rfl
   have q228 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 18045228371343448610629, 26041562499⟩ Cash.Proof.eps) q44
   let q229 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 18045228371343448610629, 26041562499⟩ Cash.Proof.eps) q44
   have q230 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q227 q228) (@Cash.Proof.aj ℝ q4 q229 q173)
   let q231 := Cash.Proof.node q76 q212
   have q232 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q229 q173) (Cash.Proof.node q178 q231)
   have q233 := Cash.Proof.both _ _ _ _ _ _ _ q230 (@Cash.Proof.aj ℝ q4 q178 q231) q232
   have q234 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q181 q226 q233
   have q235 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨18045228371343448610629, 0, 26041562499⟩) (⟨0, 18045228371343448610629, 26041562499⟩) rfl
   have q236 := Cash.Proof.both _ _ _ _ _ _ _ q235 q182 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q237 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q238 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q239 := Cash.Proof.both _ _ _ _ _ _ _ q236 (Cash.Proof.right1 _ _ _ _ _ q85 q237) q238
   have q240 := @Cash.Proof.cLeaf ℝ q4 q40 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q241 := Cash.Proof.both _ _ _ _ _ _ _ q75 q240 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q242 := @Cash.Proof.cLeaf ℝ q4 q52 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q243 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 83308035611165120, 83332⟩) (⟨83308035610971626, 0, 83332⟩) (⟨0, 193494, 83332⟩) rfl
   have q244 := Cash.Proof.both _ _ _ _ _ _ _ q242 q243 (@Cash.Proof.azl ℝ _ _)
   have q245 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨0, 193494, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q246 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 193494, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q247 := Cash.Proof.both _ _ _ _ _ _ _ q239 (Cash.Proof.both _ _ _ _ _ _ _ q244 q241 q245) q246
   have q250 := fun (q1 : ¬20 * q3 ≤ rexp (-u)) => have q64 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q59 q62 q63) (Cash.Proof.negLE _ _ _ q1) :); have q68 := (Cash.L.posScaleD _ _ _ 1
     (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 19⟩) rfl) q67 (Cash.L.packD _ _ q64) :); have q71 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨20, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q69 q70 q63) q68 :); have q80 := (fun
     (q49 : Cash.L.D q56 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q51) q72 q74 q77 _ 1 _ _ q78 (Cash.L.packD _ _ q57) q71 q49 (@Eq.refl Bool true) :);
     have q81 := (@Cash.L.unpackD ℝ q4 q56 Cash.Proof.Kind.gt (Cash.L.refute _ _ q80) :); have q101 := (Cash.Proof.hadd _ _ _ _ _ q81 q100 (@Cash.Proof.ajs ℝ _ q56 _) :);
     have q112 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q48 q101 (Cash.Proof.both _ _ _ _ _ _ _ q106 q110 q111) :); have q248 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q112 q234 q247 :);
     have q249 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q25 q248 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q119 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q249 :)
   exact Classical.byContradiction q250)

theorem soft_fee (soft : p.soft = true) {Δ} (nn : 0 ≤ Δ) :
    p.feeFor Δ ≤ exp (-u) * (1+Δ) := by
  have s : p.spread ≤ 3*p.eps := by
    have f : p.fee ≤ p.eps := by simpa only [if_pos soft,eps] using p.good.fee_le
    unfold spread θ; (set_option backward.isDefEq.respectTransparency false in
                      rename_i qi1 qi2
                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                      have q5 := fun (q1 : ¬2 * p.fee + eps p ≤ 3 * eps p) => have q3 : ((3 * eps p) : ℝ) < (2 * p.fee + eps p) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination f + (1 / 2) * q3 : (0 : ℝ) < 0) :)
                      exact Classical.byContradiction q5)
  have m : 1000*p.C*p.eps ≤ exp (-u) := by
    unfold eps
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 998)
     let q3 := rexp (-p.g)
     let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     have q5 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)
     have q6 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
     have q7 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
     have q8 := Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 0⟩) (⟨1, 0, 0⟩) (⟨83333, 0, 0⟩) q7 rfl
     have q9 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
     have q10 := Cash.Proof.mLeaf _ _ _ (⟨193494, 0, 0⟩) (⟨1, 0, 0⟩) (⟨193494, 0, 0⟩) q9 rfl
     have q11 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 83333, 0⟩) (⟨83333, 0, 0⟩) rfl
     have q12 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨193494, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q13 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q5 q6 (@Cash.Proof.hpos ℝ q4 (⟨5, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q8 q10 (Cash.Proof.left0 _ _ _ _ _ q11 q12) (@Eq.refl Bool true)
     have q14 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨193494, 0, 0⟩) (⟨0, 193494, 0⟩) rfl
     have q15 := Cash.Proof.both _ _ _ _ _ _ _ q11 q14 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q16 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
     have q17 := Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 0⟩) (⟨1, 0, 83332⟩) (⟨1, 0, 0⟩) q16 rfl
     have q18 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
     have q19 := Cash.Proof.mLeaf _ _ _ (⟨0, 193494, 0⟩) (⟨1, 0, 83332⟩) (⟨0, 193494, 83332⟩) q18 rfl
     have q20 := Cash.Proof.mulL _ _ _ _ _ _ q17 q19 (@Cash.Proof.aj ℝ _ _ _)
     have q21 := Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 83332⟩) rfl) q20 (Cash.L.negD _ _ 1 q15 (Cash.L.packD _ _ q13))
     have q22 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q23 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 193494, 83332⟩) (⟨193494, 0, 83332⟩) rfl
     have q24 := Cash.Proof.both _ _ _ _ _ _ _ q22 q23 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q25 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨193494, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg
       (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q24 q21)
     have q26 := @Cash.Proof.hpos ℝ q4 (⟨100000000, 0, 69314718⟩) rfl
     have q27 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q28 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
     have q29 := Cash.L.log2Upper _ _ q6 (Cash.Proof.left1 _ _ _ _ _ q27 q28)
     have q30 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
     have q31 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q18 rfl
     have q32 := Cash.Proof.mulL _ _ _ _ _ _ q30 q31 (@Cash.Proof.aj ℝ _ _ _)
     have q33 := Cash.L.posScaleD _ _ _ 1 q26 q32 (Cash.L.packD _ _ q29)
     have q34 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
       ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q33
     have q35 := @Cash.Proof.hpos ℝ q4 (⟨2886106703690682012984799, 0, 12499949999999⟩) rfl
     have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2886106703690682012984799, 0, 12499949999999⟩) (⟨2886106703690682012984799, 0, 12499949999999⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
     have q37 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨2886106703690682012984799, 0, 12499949999999⟩) (⟨0, 83275435443680642, 249998⟩) q18 rfl
     have q38 := Cash.Proof.mulL _ _ _ _ _ _ q36 q37 (@Cash.Proof.aj ℝ _ _ _)
     let q40 := Cash.Proof.pre p.C 1 Cash.Proof.eps
     let q41 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q40)
     let q42 := Cash.Proof.leaf ⟨1, 0, 0⟩ q40
     let q43 := Cash.Proof.pre (Cash.L.Lg q42) 1 Cash.Proof.eps
     let q44 := Cash.Proof.leaf ⟨1, 0, 0⟩ q43
     have q45 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q46 := Cash.Proof.left0 _ _ _ _ _ q45 (@Cash.Proof.azl ℝ q4 q42)
     have q48 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl)
     have q49 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q50 := @Cash.Proof.cLeaf ℝ q4 q40 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q51 := Cash.Proof.both _ _ _ _ _ _ _ q49 q50 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q52 := @Cash.Proof.cLeaf ℝ q4 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q53 := Cash.Proof.both _ _ _ _ _ _ _ q45 q52 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q54 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q42 _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) q49) (@Cash.Proof.ajs ℝ _ q42 _)) (@abs _ _ qi2 p)
     have q55 := Cash.L.negD _ _ 6 q51 (Cash.L.negD _ _ 5 q53 (Cash.L.packD _ _ q54))
     have q57 := fun (q47 : Cash.L.D q42 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q42) (@Cash.L.linkOne ℝ q4 Cash.L.Rules.realLaw) q46 (@Cash.Proof.azr ℝ q4 q44) _ 1 5 _ q47 q48 q55
       (@Cash.L.topD ℝ q4 q44) rfl
     have q58 := @Cash.Proof.cLeaf ℝ q4 q43 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q59 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q42
     have q60 := Cash.Proof.left1 _ _ _ _ _ q58 (@Cash.Proof.azr ℝ q4 q59)
     have q61 := @Cash.Proof.cLeaf ℝ q4 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q62 := Cash.Proof.both _ _ _ _ _ _ _ q51 q61 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q64 := fun (q39 : Cash.L.D (Cash.Proof.node q41 q44) 1) => Cash.L.tangentWeak _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q42) q46 q60 (Cash.L.refute _ _ q57) (Cash.L.negD _ _ _ q62 q39)
     let q65 := Cash.Proof.leaf ⟨0, 1, 0⟩ q43
     have q66 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node q59 q65) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q62 (Cash.L.refute _ _ q64))
     have q67 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 2⟩) (⟨0, 1, 2⟩) (@Cash.Proof.epsR ℝ q4 q43) rfl
     have q68 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 2⟩) (⟨0, 1, 2⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
     have q69 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 2⟩) (@Cash.Proof.epsR ℝ q4 q40) rfl
     have q70 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 2⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 2⟩ q40)
     let q71 := Cash.Proof.leaf ⟨0, 1, 2⟩ q43
     have q72 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 2⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 2⟩ q40)) q71
     have q73 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q68 q69 q70) q67 q72
     have q74 := Cash.Proof.hmul _ _ _ _ _ q66 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 2⟩) rfl) q73
     let q75 := Cash.Proof.pre p.g 1 Cash.Proof.eps
     have q76 := @Cash.Proof.cLeaf ℝ q4 q75 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q77 := Cash.Proof.pre u 1 Cash.Proof.eps
     have q78 := @Cash.Proof.cLeaf ℝ q4 q77 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q79 := Cash.Proof.both _ _ _ _ _ _ _ q76 q78 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q80 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q77) rfl
     have q81 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 2) (@Cash.Proof.normAtom ℝ q4 u) q80
     have q82 := @Cash.Proof.cLeaf ℝ q4 q75 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q83 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 p.g) q82
     have q84 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨2, 0, 0⟩ q77) (Cash.Proof.leaf ⟨0, 1, 0⟩ q75)
     have q85 := And.right (And.right (And.right (@bounds _ _ qi2 _ _ _ t)))
     have q86 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q81 q83 q84) q85
     have q87 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q75) (Cash.Proof.leaf ⟨0, 2, 0⟩ q77)) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q79 (Cash.L.packD _ _ q86))
     have q88 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 2⟩) (@Cash.Proof.epsR ℝ q4 q75) rfl
     have q89 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 2⟩) (⟨0, 2, 2⟩) (@Cash.Proof.epsR ℝ q4 q77) rfl
     let q90 := Cash.Proof.leaf ⟨1, 0, 2⟩ q75
     let q91 := Cash.Proof.leaf ⟨0, 2, 2⟩ q77
     have q92 := Cash.Proof.mulL _ _ _ _ _ _ q88 q89 (@Cash.Proof.aj ℝ q4 q90 q91)
     have q93 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q74 (Cash.Proof.heqMul _ _ _ q87 q92) (@Cash.Proof.both ℝ _ _ q71 q90 q91 _ _ _ (@Cash.Proof.left1 ℝ _ _ _ q90 _ _ (@Cash.Proof.ajs ℝ _ _ q90) (@Cash.Proof.aj ℝ _ _ _))
       (@Cash.Proof.aj ℝ _ q71 q91) (@Cash.Proof.aj ℝ _ _ _))
     have q95 := @Cash.L.topD ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
     let q98 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1000, 0, 0⟩ q40)) 1 Cash.Proof.eps
     let q99 := Cash.Proof.leaf ⟨0, 1, 2⟩ q98
     let q100 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 2⟩ q43) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     let q101 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q99) q100
     have q102 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨125, 0, 0⟩) (⟨1000, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
     have q103 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
     have q104 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
     have q105 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
     have q106 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q107 := Cash.L.assemble _ _ _ _ _ _ q6 q6 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q105 q106
     have q108 := Cash.L.assemble _ _ _ _ _ _ q107 q6 (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q103 q104
     have q109 := Cash.Proof.mLeaf _ _ _ (⟨25, 0, 0⟩) (⟨5, 0, 0⟩) (⟨125, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
     have q110 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
     have q111 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (⟨25, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
     have q112 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q113 := Cash.L.assemble _ _ _ _ _ _ q5 q5 (@Cash.Proof.hpos ℝ q4 (⟨5, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨5, 0, 0⟩) rfl) q111 q112
     have q114 := Cash.L.assemble _ _ _ _ _ _ q113 q5 (@Cash.Proof.hpos ℝ q4 (⟨25, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨5, 0, 0⟩) rfl) q109 q110
     have q115 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨3, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨3, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
       ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q116 := Cash.L.assemble _ _ _ _ _ _ q108 q114 (@Cash.Proof.hpos ℝ q4 (⟨8, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨125, 0, 0⟩) rfl) q102 q115
     have q117 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1000, 0, 0⟩ q40)
     have q118 := Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1000, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q40) rfl
     have q119 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨3, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q44
     have q120 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨3, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node q44 (Cash.Proof.leaf ⟨3, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg
       (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
     have q121 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
     let q122 := Cash.Proof.leaf ⟨1, 0, 0⟩ q98
     have q123 := Cash.Proof.left0 _ _ _ _ _ q121 (@Cash.Proof.azl ℝ q4 q122)
     have q124 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
     have q125 := Cash.Proof.both _ _ _ _ _ _ _ q58 q124 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q126 := Cash.Proof.both _ _ _ _ _ _ _ q123 q125 (@Cash.Proof.azr ℝ q4 q122)
     have q127 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q116 (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q42) q117 q118 (Cash.Proof.left1 _ _ _ _ _ q119 q120) q126
     have q128 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q40) rfl
     have q129 := @Cash.L.weaken ℝ _ q42 1 3 rfl (Cash.L.refute _ _ q57)
     have q130 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1000, 0, 0⟩) rfl) q128 q129
     have q131 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) q16 rfl
     have q132 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 2⟩) (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q98) rfl
     have q133 := Cash.Proof.mulL _ _ _ _ _ _ q131 q132 (@Cash.Proof.aj ℝ _ _ q122)
     have q134 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 2⟩) (⟨3, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q43) rfl
     have q135 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) q18 rfl
     have q136 := Cash.Proof.mulL _ _ _ _ _ _ q134 q135 (@Cash.Proof.aj ℝ _ q65 _)
     have q137 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 3, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q122) (Cash.Proof.node q65 (Cash.Proof.leaf ⟨0, 3, 0⟩
       (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
     have q138 := @Cash.Proof.cLeaf ℝ q4 q98 (⟨0, 1, 2⟩) (⟨1, 0, 2⟩) rfl
     have q139 := Cash.Proof.both _ _ _ _ _ _ _ q22 q138 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q140 := @Cash.Proof.cLeaf ℝ q4 q43 (⟨1, 0, 2⟩) (⟨0, 1, 2⟩) rfl
     have q141 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q142 := Cash.Proof.both _ _ _ _ _ _ _ q140 q141 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q143 := Cash.Proof.both _ _ _ _ _ _ _ q139 q142 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q145 := fun (q97 : Cash.L.D q101 3) => have q144 := (Cash.L.posScaleD _ _ _ 3 (@Cash.Proof.hpos ℝ q4 (⟨3, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q133 q136 q137) (Cash.L.negD _ _ _ q143 q97) :);
       (Cash.L.orClash _ _ _ _ q127 q130 q144 :)
     have q146 := @Cash.L.unpackD ℝ q4 q101 Cash.Proof.Kind.eq (Cash.L.refute _ _ q145)
     let q147 := Cash.Proof.leaf ⟨10000, 0, 2⟩ q40
     let q148 := Cash.Proof.node q147 q99
     have q149 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q148
     have q150 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q147 q99) q149
     let q151 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q148
     have q152 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 10000, 2⟩ Cash.Proof.eps) q151
     have q153 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 10000, 2⟩ Cash.Proof.eps) q151) q100
     have q154 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q150 q152) q153
     have q155 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10000, 0, 2⟩) (⟨0, 10000, 2⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
     have q156 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10000, 0, 2⟩) (⟨10000, 0, 2⟩) (@Cash.Proof.epsR ℝ q4 q40) rfl
     have q157 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 10000, 2⟩ Cash.Proof.eps) q147
     have q158 := Cash.Proof.hmul _ _ _ _ _ (@Cash.L.unpackD ℝ q4 q59 Cash.Proof.Kind.ge q55) (@Cash.Proof.hpos ℝ q4 (⟨10000, 0, 2⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q155 q156 q157)
     have q159 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q158 q146 q154
     have q160 := @Cash.Proof.ajs ℝ q4 q90 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     let q161 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q90
     have q162 := Cash.Proof.right0 _ _ _ _ _ q160 (@Cash.Proof.aj ℝ q4 q161 q148)
     let q163 := Cash.Proof.node q161 q148
     have q164 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 10000, 2⟩ Cash.Proof.eps) q163
     have q165 := @Cash.Proof.cLeaf ℝ q4 q43 (⟨0, 1, 2⟩) (⟨1, 0, 2⟩) rfl
     have q166 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q167 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q91
     have q168 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q165 q166) q167
     have q169 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 10000, 2⟩ Cash.Proof.eps) q163) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
       ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q91)
     have q170 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q162 q164) q168 q169
     have q171 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 2⟩) (⟨0, 1, 2⟩) (@Cash.Proof.epsR ℝ q4 q43) rfl
     have q173 := @Cash.Proof.aj ℝ q4 q90 (Cash.Proof.node q71 q91)
     have q174 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q71 q91) q173
     have q177 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨2886106703690682012984799, 0, 12499949999999⟩) (⟨0, 10000, 2⟩) (⟨962035554008060670994933, 0, 4166649999999⟩) rfl
     have q178 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨962035554008060670994933, 0, 4166649999999⟩ Cash.Proof.eps) q163
     have q179 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 83275435443680642, 249998⟩) (⟨1, 0, 0⟩) (⟨0, 83275435443430643, 249998⟩) rfl
     have q180 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 83275435443430643, 249998⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q91
     have q181 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨962035554008060670994933, 0, 4166649999999⟩ Cash.Proof.eps) q163) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 83275435443430643, 249998⟩ (Cash.Proof.pre (Cash.L.Lg
       (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q91)
     have q182 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q177 q178) (Cash.Proof.right0 _ _ _ _ _ q179 q180) q181
     let q185 := Cash.Proof.pre (log (rexp (-u))) 1 Cash.Proof.eps
     let q186 := Cash.Proof.leaf ⟨1, 0, 0⟩ q185
     let q187 := Cash.Proof.pre p.C 1 (Cash.Proof.pre q3 1 Cash.Proof.eps)
     let q188 := Cash.Proof.leaf ⟨1000, 0, 0⟩ q187
     let q189 := Cash.Proof.pre (Cash.L.Lg q188) 1 Cash.Proof.eps
     let q190 := Cash.Proof.leaf ⟨0, 1, 0⟩ q189
     have q191 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q4 Cash.Proof.z))
       (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (-u)))
     have q192 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 1000) (@Cash.Proof.normAtom ℝ q4 p.C) q118
     have q193 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre q3 1 Cash.Proof.eps)
     have q194 := Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1000, 0, 0⟩) (Cash.Proof.preL p.C _ _ _ 1 q193) rfl
     have q195 := Cash.Proof.normMul _ _ _ _ _ q192 (@Cash.Proof.normAtom ℝ q4 q3) q194
     let q196 := Cash.Proof.pre (rexp (-u)) 1 Cash.Proof.eps
     have q197 := @Cash.Proof.cLeaf ℝ q4 q196 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q198 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp (-u))) q197
     have q199 := @Cash.Proof.aj ℝ q4 q188 (Cash.Proof.leaf ⟨0, 1, 0⟩ q196)
     have q201 := Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q187) rfl
     have q202 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999⟩) (⟨0, 1, 999⟩) (@Cash.Proof.epsR ℝ q4 q196) rfl
     have q203 := Cash.Proof.mulL _ _ _ _ _ _ q201 q202 (@Cash.Proof.aj ℝ _ _ _)
     have q205 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q187) rfl
     have q206 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 999⟩) (⟨1000, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q196) rfl
     have q208 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp (-u))) (@Cash.Proof.normAtom ℝ q4 (log (rexp (-u))))
     have q209 := @Cash.Proof.cLeaf ℝ q4 q196 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q210 := @Cash.Proof.left1 ℝ _ q188 (Cash.Proof.leaf ⟨0, 1, 0⟩ q196) (Cash.Proof.leaf ⟨1, 0, 0⟩ q196) Cash.Proof.z q188 q209 (@Cash.Proof.azr ℝ q4 q188)
     have q211 := @Cash.Proof.cLeaf ℝ q4 q185 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q212 := Cash.Proof.leaf ⟨1, 0, 0⟩ q189
     have q213 := Cash.Proof.left0 _ _ _ _ _ q211 (@Cash.Proof.azl ℝ q4 q212)
     have q214 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1000, 0, 0⟩) rfl) q205 (@Cash.L.topD ℝ _ _)
     have q215 := @Cash.Proof.cLeaf ℝ q4 q185 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q216 := @Cash.Proof.cLeaf ℝ q4 q189 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q217 := Cash.Proof.both _ _ _ _ _ _ _ q215 q216 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q221 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 2⟩) (⟨0, 1, 2⟩) (@Cash.Proof.epsR ℝ q4 q185) rfl
     have q222 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 2⟩) (@Cash.Proof.epsR ℝ q4 q189) rfl
     have q223 := Cash.Proof.mulL _ _ _ _ _ _ q221 q222 (@Cash.Proof.aj ℝ _ _ _)
     let q225 := Cash.Proof.pre (log q3) 1 Cash.Proof.eps
     have q226 := @Cash.Proof.cLeaf ℝ q4 q225 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q227 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (log q3)) q226
     have q228 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q75) (Cash.Proof.leaf ⟨0, 1, 0⟩ q225)
     have q229 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q83 q227 q228) (And.right (Cash.L.Rules.exp (-p.g)))
     have q230 := @Cash.Proof.cLeaf ℝ q4 q225 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q231 := Cash.Proof.both _ _ _ _ _ _ _ q76 q230 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     let q232 := Cash.Proof.leaf ⟨1, 0, 0⟩ q225
     have q233 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q75) q232) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q231 (Cash.L.packD _ _ q229))
     have q234 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 2⟩) (⟨0, 1, 2⟩) (@Cash.Proof.epsR ℝ q4 q75) rfl
     have q235 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 2⟩) (⟨0, 1, 2⟩) (@Cash.Proof.epsR ℝ q4 q225) rfl
     have q236 := Cash.Proof.mulL _ _ _ _ _ _ q234 q235 (@Cash.Proof.aj ℝ _ _ _)
     have q237 := @Cash.Proof.hpos ℝ q4 (⟨50000000, 0, 34657358⟩) rfl
     have q238 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
     have q239 := Cash.L.log2Lower _ _ q6 (Cash.Proof.left0 _ _ _ _ _ q238 q166)
     have q240 := Cash.Proof.both _ _ _ _ _ _ _ q238 q141 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q241 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
     have q242 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q18 rfl
     have q243 := Cash.Proof.mulL _ _ _ _ _ _ q241 q242 (@Cash.Proof.aj ℝ _ _ _)
     have q244 := Cash.L.posScaleD _ _ _ 2 q237 q243 (Cash.L.negD _ _ 1 q240 (Cash.L.packD _ _ q239))
     have q245 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
     have q246 := Cash.Proof.both _ _ _ _ _ _ _ q49 q245 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q247 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
       ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q246 q244)
     have q248 := @Cash.Proof.hpos ℝ q4 (⟨962035554008060670994933, 0, 4166649999999⟩) rfl
     have q249 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨962035554008060670994933, 0, 4166649999999⟩) (⟨0, 962035554008060670994933, 4166649999999⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
     have q250 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨962035554008060670994933, 0, 4166649999999⟩) (⟨83275435442850161, 0, 249998⟩) q18 rfl
     have q251 := Cash.Proof.mulL _ _ _ _ _ _ q249 q250 (@Cash.Proof.aj ℝ _ _ _)
     have q252 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q233 q236) (Cash.Proof.hmul _ _ _ _ _ q247 q248 q251) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)
       (@Cash.Proof.aj ℝ _ _ _))
     have q254 := @Cash.Proof.cLeaf ℝ q4 q77 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q255 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 u) q254
     have q256 := Cash.Proof.normSub _ _ _ _ _ q255 (@Cash.Proof.normNeg ℝ _ _ q186 _ (@Cash.Proof.normAtom ℝ q4 (log (rexp (-u)))) q215) (@Cash.Proof.ajs ℝ _ _ _)
     have q257 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q256 (And.right (Cash.L.Rules.exp (-u)))
     have q258 := @Cash.Proof.cLeaf ℝ q4 q77 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q259 := Cash.Proof.both _ _ _ _ _ _ _ q211 q258 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q260 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node q186 (Cash.Proof.leaf ⟨1, 0, 0⟩ q77)) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q259 (Cash.L.packD _ _ q257))
     have q261 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 2⟩) (@Cash.Proof.epsR ℝ q4 q185) rfl
     have q262 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 2⟩) (@Cash.Proof.epsR ℝ q4 q77) rfl
     have q263 := Cash.Proof.mulL _ _ _ _ _ _ q261 q262 (@Cash.Proof.aj ℝ _ _ _)
     have q264 := And.left (And.right (And.right (@bounds _ _ qi2 _ _ _ t)))
     let q265 := Cash.Proof.pre A 1 Cash.Proof.eps
     have q266 := @Cash.Proof.cLeaf ℝ q4 q265 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q267 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 A) q266
     have q268 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q77) (Cash.Proof.leaf ⟨0, 1, 0⟩ q265)
     have q269 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 u) q267 q268
     have q270 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q269 q264
     have q271 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 2⟩) (⟨0, 1, 2⟩) (@Cash.Proof.epsR ℝ q4 q265) rfl
     have q272 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 2⟩ q77) (Cash.Proof.leaf ⟨0, 1, 2⟩ q265)
     have q273 := Cash.Proof.hmul _ _ _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q270)) (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 2⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q262 q271 q272)
     have q274 := @Cash.Proof.cLeaf ℝ q4 q265 (⟨0, 1, 9999⟩) (⟨1, 0, 9999⟩) rfl
     have q275 := Cash.Proof.both _ _ _ _ _ _ _ q52 q274 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q276 := @Cash.Proof.cLeaf ℝ q4 q40 (⟨0, 10000, 0⟩) (⟨10000, 0, 0⟩) rfl
     have q277 := Cash.Proof.both _ _ _ _ _ _ _ q276 q266 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q278 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q40) rfl
     have q279 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 10000) (@Cash.Proof.normAtom ℝ q4 p.C) q278
     have q280 := @Cash.Proof.cLeaf ℝ q4 q40 (⟨10000, 0, 0⟩) (⟨0, 10000, 0⟩) rfl
     have q281 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q265) (Cash.Proof.leaf ⟨0, 10000, 0⟩ q40)
     have q282 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 A) (Cash.Proof.normNeg _ _ _ q279 q280) q281
     have q283 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q282 (And.left (And.right (@bounds _ _ qi2 _ _ _ t)))
     have q284 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨1, 0, 9999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q40) rfl
     have q285 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 9999⟩) (⟨0, 1, 9999⟩) (@Cash.Proof.epsR ℝ q4 q265) rfl
     have q286 := @Cash.Proof.aj ℝ q4 q42 (Cash.Proof.leaf ⟨0, 1, 9999⟩ q265)
     have q287 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 9999⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q284 q285 q286) (Cash.L.negD _ _ 5 q277 (Cash.L.packD _ _ q283))
     have q288 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q40) (Cash.Proof.leaf ⟨1, 0, 9999⟩ q265)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q275 q287)
     have q289 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10000, 0, 2⟩) (⟨0, 10000, 2⟩) (@Cash.Proof.epsR ℝ q4 q40) rfl
     have q290 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9999⟩) (⟨10000, 0, 2⟩) (⟨1, 0, 2⟩) (@Cash.Proof.epsR ℝ q4 q265) rfl
     have q291 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 10000, 2⟩ q40) (Cash.Proof.leaf ⟨1, 0, 2⟩ q265)
     have q292 := Cash.Proof.hmul _ _ _ _ _ q288 (@Cash.Proof.hpos ℝ q4 (⟨10000, 0, 2⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q289 q290 q291)
     have q293 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q273 q292 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q265 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _))
       (@Cash.Proof.aj ℝ _ _ _))
     let q295 := Cash.Proof.node q122 (Cash.Proof.node q232 q190)
     let q297 := Cash.Proof.leaf ⟨1, 0, 0⟩ q187
     have q298 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL p.C _ _ _ 1 q193) rfl
     have q299 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q3) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q4 Cash.Proof.z))
       (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (-p.g)))
     have q301 := fun (q296 : Cash.L.D q297 6) => Cash.L.Product.conflict _ _ _ q298 _ 1 _ (Cash.L.refute _ _ q57) (Cash.L.packD _ _ q299) q296 rfl
     have q302 := @Cash.L.weaken ℝ _ q297 1 3 rfl (Cash.L.refute _ _ q301)
     have q303 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1000, 0, 0⟩) rfl) q205 q302
     have q304 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q4 q3) (@Cash.Proof.normAtom ℝ q4 (log q3))
     have q305 := @Cash.Proof.cLeaf ℝ q4 q98 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q306 := Cash.Proof.both _ _ _ _ _ _ _ q305 (@Cash.Proof.left0 ℝ _ _ q212 q232 _ q212 q230 (@Cash.Proof.azl ℝ q4 q212)) (@Cash.Proof.azl ℝ q4 q212)
     have q307 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q117 q304 (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q188) q194 (@Cash.Proof.aj ℝ q4 q122 q232) q306
     have q308 := @Cash.Proof.cLeaf ℝ q4 q98 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q309 := Cash.Proof.both _ _ _ _ _ _ _ q308 (@Cash.Proof.both ℝ _ q232 q190 _ q212 _ _ _ q226 q216 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q311 := fun (q294 : Cash.L.D q295 3) => Cash.L.orClash _ _ _ _ q307 q303 (Cash.L.negD _ _ _ q309 q294)
     have q312 := @Cash.L.unpackD ℝ q4 q295 Cash.Proof.Kind.eq (Cash.L.refute _ _ q311)
     have q313 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 2⟩) (@Cash.Proof.epsR ℝ q4 q98) rfl
     have q314 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 2⟩) (@Cash.Proof.epsR ℝ q4 q225) rfl
     have q315 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 2⟩) (⟨0, 1, 2⟩) (@Cash.Proof.epsR ℝ q4 q189) rfl
     have q316 := Cash.Proof.mulL _ _ _ _ _ _ q314 q315 (@Cash.Proof.aj ℝ _ _ _)
     let q317 := Cash.Proof.leaf ⟨1, 0, 2⟩ q98
     let q318 := Cash.Proof.leaf ⟨1, 0, 2⟩ q225
     let q319 := Cash.Proof.leaf ⟨0, 1, 2⟩ q189
     have q320 := @Cash.Proof.aj ℝ q4 q317 (Cash.Proof.node q318 q319)
     have q321 := Cash.Proof.heqMul _ _ _ q312 (Cash.Proof.mulL _ _ _ _ _ _ q313 q316 q320)
     have q322 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q293 q321 (@Cash.Proof.both ℝ _ _ _ q317 _ _ _ _ (@Cash.Proof.aj ℝ _ _ q317) (@Cash.Proof.right1 ℝ _ q318 q319 _ _ _ (@Cash.Proof.aj ℝ _ _ q319) (@Cash.Proof.aj ℝ _ q318 _))
       (@Cash.Proof.aj ℝ _ _ _))
     have q323 := @Cash.Proof.aLeaf ℝ q4 q77 (⟨1, 0, 2⟩) (⟨1, 0, 2⟩) (⟨2, 0, 2⟩) rfl
     let q324 := Cash.Proof.leaf ⟨2, 0, 2⟩ q77
     let q325 := Cash.Proof.node q324 q319
     have q326 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨1, 0, 2⟩ q77) q319 (Cash.Proof.leaf ⟨1, 0, 2⟩ q77) q324 q325 q323 (@Cash.Proof.aj ℝ q4 q324 q319)
     let q327 := Cash.Proof.leaf ⟨1, 0, 2⟩ q185
     have q328 := Cash.Proof.left1 _ _ _ _ _ q326 (@Cash.Proof.aj ℝ q4 q327 q325)
     let q329 := Cash.Proof.node q327 q325
     have q330 := Cash.Proof.right1 _ _ _ _ _ q328 (@Cash.Proof.aj ℝ q4 q318 q329)
     let q331 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 10000, 2⟩ q40) q317
     have q332 := @Cash.Proof.aj ℝ q4 q331 (Cash.Proof.node q318 q329)
     have q333 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.Proof.heqMul _ _ _ q260 q263) q322 (Cash.Proof.right1 _ _ _ _ _ q330 q332)
     have q334 := @Cash.Proof.cLeaf ℝ q4 q225 (⟨0, 1, 2⟩) (⟨1, 0, 2⟩) rfl
     have q335 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨83275435442850161, 0, 249998⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q336 := @Cash.Proof.cLeaf ℝ q4 q185 (⟨0, 1, 2⟩) (⟨1, 0, 2⟩) rfl
     have q337 := @Cash.Proof.cLeaf ℝ q4 q189 (⟨1, 0, 2⟩) (⟨0, 1, 2⟩) rfl
     have q338 := Cash.Proof.right1 _ _ _ _ _ q337 (@Cash.Proof.azr ℝ q4 q324)
     have q339 := Cash.Proof.both _ _ _ _ _ _ _ q336 q338 (@Cash.Proof.azl ℝ q4 q324)
     have q340 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨83275435442850161, 0, 249998⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q324
     have q341 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q334 q335) q339 q340
     have q342 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 2⟩ q75) q331
     let q343 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 2⟩ q75) q331
     have q344 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 962035554008060670994933, 4166649999999⟩ Cash.Proof.eps) q343
     have q345 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 962035554008060670994933, 4166649999999⟩ Cash.Proof.eps) q343) (Cash.Proof.node (Cash.Proof.leaf ⟨83275435442850161, 0, 249998⟩ (Cash.Proof.pre (Cash.L.Lg
       (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q324)
     have q346 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q342 q344) q341 q345
     have q348 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨962035554008060670994933, 0, 4166649999999⟩) (⟨0, 962035554008060670994933, 4166649999999⟩) rfl
     have q349 := @Cash.Proof.cLeaf ℝ q4 q40 (⟨10000, 0, 2⟩) (⟨0, 10000, 2⟩) rfl
     have q350 := Cash.Proof.both _ _ _ _ _ _ _ q349 q138 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q351 := @Cash.Proof.cLeaf ℝ q4 q75 (⟨1, 0, 2⟩) (⟨0, 1, 2⟩) rfl
     have q352 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q353 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q351 q352) q350 q352
     have q354 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q355 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 83275435443430643, 249998⟩) (⟨83275435442850161, 0, 249998⟩) (⟨0, 193494, 83332⟩) rfl
     have q356 := @Cash.Proof.cLeaf ℝ q4 q77 (⟨0, 2, 2⟩) (⟨2, 0, 2⟩) rfl
     have q357 := Cash.Proof.both _ _ _ _ _ _ _ q355 q356 (@Cash.Proof.azr ℝ _ _)
     have q358 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 193494, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
       ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q359 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q348 q353 q354) q357 q358
     have q365 := fun (q363 : Cash.L.D q44 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q42) (@Cash.L.linkOne ℝ q4 Cash.L.Rules.realLaw) q46 (@Cash.Proof.azr ℝ q4 q44) _ 1 5 _
       (@Cash.L.topD ℝ q4 q42) q48 q55 q363 rfl
     have q370 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3333, 0, 0⟩) (⟨0, 3333, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
     have q371 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3333, 0, 0⟩) (⟨3333, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q40) rfl
     let q372 := Cash.Proof.leaf ⟨3333, 0, 0⟩ q40
     have q373 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 3333, 0⟩ Cash.Proof.eps) q372
     let q375 := Cash.Proof.node q372 q99
     have q376 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q375
     have q377 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q372 q99) q376
     let q378 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q375
     have q379 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 3333, 0⟩ Cash.Proof.eps) q378
     have q380 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 3333, 0⟩ Cash.Proof.eps) q378) q100
     have q381 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q377 q379) q380
     have q383 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨0, 1, 2⟩) (⟨0, 3333, 0⟩) (⟨0, 10000, 2⟩) rfl
     have q384 := @Cash.Proof.aLeaf ℝ q4 q40 (⟨1, 0, 2⟩) (⟨3333, 0, 0⟩) (⟨10000, 0, 2⟩) rfl
     have q385 := Cash.Proof.right0 _ _ _ _ _ q384 (@Cash.Proof.aj ℝ q4 q147 q99)
     have q386 := @Cash.Proof.both ℝ _ q90 (Cash.Proof.leaf ⟨1, 0, 2⟩ q40) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q375 q161 q148 q163 q160 q385
       (@Cash.Proof.aj ℝ q4 q161 q148)
     have q387 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q383 q386 q164) q168 q169
     have q392 := fun (q1 : ¬1000 * p.C * q3 ≤ rexp (-u)) => have q200 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q195 q198 q199) (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q204 := (Cash.L.posScaleD _ _ _ 1
       (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 999⟩) rfl) q203 (Cash.L.packD _ _ q200) :); have q207 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1000, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q205 q206 q199) q204 :); have q219 := (fun
       (q184 : Cash.L.D (Cash.Proof.node q186 q190) 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q188) q208 q210 q213 _ 1 _ 6 q214 (Cash.L.packD _ _ q191) q207 (Cash.L.negD _ _ _ q217 q184)
       (@Eq.refl Bool true) :); have q220 := (@Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q185) q212) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q217 (Cash.L.refute _ _ q219)) :); have q224 := (Cash.Proof.hmul _ _ _ _ _ q220
       (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 2⟩) rfl) q223 :); have q253 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q224 q252 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) :);
       have q347 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q253 q333 q346 :); have q362 := (fun (q96 : Cash.L.D q44 4) => have q172 := (Cash.Proof.heqMul _ _ _ (@Cash.L.unpackD ℝ q4 q44 Cash.Proof.Kind.eq q96) q171 :);
       have q175 := (Cash.Proof.hadd _ _ _ _ _ q172 (Cash.Proof.heqMul _ _ _ q87 q92) q174 :); have q176 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ q175 q159 q170 :);
       have q183 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q34 q35 q38) q176 q182 :); have q360 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q183 q347 q359 :);
       have q361 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q25 q360 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
       (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q361 :) :); have q366 := (Cash.L.intersect _ _ _ (Cash.L.refute _ _ q362) (Cash.L.refute _ _ q365) :); have q368 := (fun (q94 : Cash.L.D q41 5) =>
       Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q42) (@Cash.L.linkOne ℝ q4 Cash.L.Rules.realLaw) q46 (@Cash.Proof.azr ℝ q4 q44) _ _ 6 _ (Cash.L.refute _ _ q57) q95
       (Cash.L.negD _ _ _ q51 q94) q366 rfl :); have q369 := (@Cash.L.unpackD ℝ q4 q59 Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q51 (Cash.L.refute _ _ q368)) :); have q374 := (Cash.Proof.hmul _ _ _ _ _ q369 (@Cash.Proof.hpos ℝ q4
       (⟨3333, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q370 q371 q373) :); have q382 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q374 q146 q381 :);
       have q388 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q93 q382 q387 :); have q389 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q34 q35 q38) q388 q182 :);
       have q390 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q389 q347 q359 :); have q391 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q25 q390 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _
       (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q391 :)
     exact Classical.byContradiction q392)
  have n : p.spread * (10*p.eps) ≤ 30*p.eps := by (set_option backward.isDefEq.respectTransparency false in
                                                   rename_i qi1 qi2
                                                   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 28)
                                                   let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                   let q6 := Cash.Proof.pre (eps p) 1 Cash.Proof.eps
                                                   let q7 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                                                   let q8 := Cash.Proof.pre (Cash.L.Lg q7) 1 Cash.Proof.eps
                                                   let q9 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                                                   have q10 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q11 := Cash.Proof.left0 _ _ _ _ _ q10 (@Cash.Proof.azl ℝ q5 q7)
                                                   have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                   have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (eps p)) q12 (@Cash.Proof.azr ℝ q5 q7)
                                                   have q14 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q13 (And.left (@eps_pos _ _ qi2 p))
                                                   have q15 := @Cash.L.topD ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                   have q16 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q17 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q18 := Cash.Proof.both _ _ _ _ _ _ _ q16 q17 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                   have q19 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (eps p)) q19
                                                   have q21 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
                                                   have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) q20 q21
                                                   have q23 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q22 (And.right (@eps_pos _ _ qi2 p))
                                                   have q25 := fun (q4 : Cash.L.D q9 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q7) (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) q11
                                                     (@Cash.Proof.azr ℝ q5 q9) 1 _ 6 _ (Cash.L.packD _ _ q14) q15 (Cash.L.negD _ _ 5 q18 (Cash.L.packD _ _ q23)) q4 rfl
                                                   have q26 := @Cash.Proof.cLeaf ℝ q5 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q27 := @Cash.L.unpackD ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q8) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q26 (Cash.L.refute _ _ q25))
                                                   let q29 := Cash.Proof.pre (spread p) 1 Cash.Proof.eps
                                                   let q30 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨10, 0, 0⟩ (Cash.Proof.pre (eps p) 1 q29))) 1 Cash.Proof.eps)
                                                   let q31 := Cash.Proof.leaf ⟨1, 0, 0⟩ q29
                                                   let q32 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q31) 1 Cash.Proof.eps)
                                                   let q33 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨10, 0, 0⟩ q6)) 1 Cash.Proof.eps)
                                                   let q34 := Cash.Proof.node q30 (Cash.Proof.node q32 q33)
                                                   have q35 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨10, 0, 0⟩ q6)
                                                   have q36 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q31) q35 (@Cash.L.linkAtom ℝ _ _ _) (@Cash.Proof.mLeaf ℝ _ q29 q6 _ _ _ _
                                                     (@Cash.Proof.preR ℝ _ _ q29 _ q29 1 (@Cash.Proof.epsR ℝ _ q29)) rfl) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.left1 ℝ _ q30 _ _ _ q30 (@Cash.Proof.both ℝ _ q32 q33 _ _ _ _ _
                                                     (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ q30))
                                                   let q38 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (eps p) 1 q29)
                                                   have q39 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨30, 0, 0⟩ q6)
                                                   have q40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨30, 0, 0⟩) (⟨30, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q6) rfl
                                                   have q41 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q5 (⟨30, 0, 0⟩) rfl) q40 (Cash.L.packD _ _ q14)
                                                   have q42 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q6) rfl
                                                   have q43 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 10) (@Cash.Proof.normAtom ℝ q5 (eps p)) q42
                                                   have q44 := Cash.Proof.preR (eps p) _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q29)
                                                   have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) q44 rfl
                                                   have q46 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (spread p)) q43 q45
                                                   have q47 := Cash.Proof.mLeaf _ _ _ (⟨30, 0, 0⟩) (⟨1, 0, 0⟩) (⟨30, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q6) rfl
                                                   have q48 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 30) (@Cash.Proof.normAtom ℝ q5 (eps p)) q47
                                                   have q49 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨30, 0, 0⟩) (⟨0, 30, 0⟩) rfl
                                                   have q50 := Cash.Proof.normSub _ _ _ _ _ q46 (Cash.Proof.normNeg _ _ _ q48 q49) (@Cash.Proof.aj ℝ _ _ _)
                                                   have q52 := Cash.Proof.mLeaf _ _ _ (⟨0, 30, 0⟩) (⟨1, 0, 9⟩) (⟨0, 3, 0⟩) (@Cash.Proof.epsR ℝ q5 q6) rfl
                                                   have q53 := @Cash.Proof.aj ℝ q5 q38 (Cash.Proof.leaf ⟨0, 3, 0⟩ q6)
                                                   have q54 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (eps p) 1 q29)
                                                   have q55 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) q54 (@Eq.refl Bool true)
                                                   have q57 := Cash.Proof.mLeaf _ _ _ (⟨0, 3, 0⟩) (⟨10, 0, 0⟩) (⟨0, 30, 0⟩) (@Cash.Proof.epsR ℝ q5 q6) rfl
                                                   have q58 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) q54 rfl
                                                   have q59 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨10, 0, 0⟩ (Cash.Proof.pre (eps p) 1 q29)) (Cash.Proof.leaf ⟨0, 30, 0⟩ q6)
                                                   have q61 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨10, 0, 0⟩ (Cash.Proof.pre (eps p) 1 q29))
                                                   have q62 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 30, 0⟩) (⟨30, 0, 0⟩) rfl
                                                   have q63 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨10, 0, 0⟩ (Cash.Proof.pre (eps p) 1 q29))
                                                   have q64 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨30, 0, 0⟩ q6)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q65 := Cash.Proof.left1 _ _ _ _ _ q64 (@Cash.Proof.azr ℝ q5 q30)
                                                   let q67 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨30, 0, 0⟩ q6)) 1 Cash.Proof.eps)
                                                   let q68 := Cash.Proof.node q30 q67
                                                   have q75 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨10, 0, 0⟩ (Cash.Proof.pre (eps p) 1 q29))) 1 Cash.Proof.eps)
                                                   have q76 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q75 (@Eq.refl Bool true)
                                                   have q77 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg q31) 1 Cash.Proof.eps)
                                                   have q78 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q77 (@Eq.refl Bool true)
                                                   have q79 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨10, 0, 0⟩ q6)) 1 Cash.Proof.eps)
                                                   have q80 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q79 (@Eq.refl Bool true)
                                                   have q81 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q31) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                     ⟨10, 0, 0⟩ q6)) 1 Cash.Proof.eps))
                                                   have q82 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨10, 0, 0⟩ (Cash.Proof.pre (eps p) 1 q29))) 1 Cash.Proof.eps)) (Cash.Proof.node
                                                     (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q31) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨10, 0, 0⟩ q6)) 1 Cash.Proof.eps)))
                                                   have q83 := Cash.Proof.mulL _ _ _ _ _ _ q76 (Cash.Proof.mulL _ _ _ _ _ _ q78 q80 q81) q82
                                                   let q85 := Cash.Proof.leaf ⟨3, 0, 0⟩ q6
                                                   let q86 := Cash.Proof.pre (Cash.L.Lg q85) 1 Cash.Proof.eps
                                                   let q87 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q86) q32
                                                   have q88 := @Cash.Proof.cLeaf ℝ q5 q29 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q89 := Cash.Proof.left0 _ _ _ _ _ q88 (@Cash.Proof.azl ℝ q5 q85)
                                                   have q90 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q6) rfl
                                                   have q91 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨3, 0, 0⟩) rfl) q90 (@Cash.L.topD ℝ q5 q7)
                                                   have q93 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q44 rfl
                                                   have q96 := @Cash.Proof.cLeaf ℝ q5 q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q97 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
                                                   have q98 := Cash.Proof.both _ _ _ _ _ _ _ q96 q97 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                   have q99 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
                                                   have q100 := Cash.Proof.both _ _ _ _ _ _ _ q88 q99 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                   have q101 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q85 _ _ (@Cash.Proof.normMul ℝ _ _ _ _ q7 q85 (@Cash.Proof.normNat ℝ _ 3) (@Cash.Proof.normAtom ℝ q5
                                                     (eps p)) (@Cash.Proof.mLeaf ℝ _ _ q6 q6 _ _ _ (@Cash.Proof.epsL ℝ q5 q6) (@Eq.refl Bool true))) (@Cash.Proof.normNeg ℝ _ _ q31 _ (@Cash.Proof.normAtom ℝ q5 (spread p)) q96)
                                                     (@Cash.Proof.ajs ℝ _ q85 _)) s
                                                   have q102 := Cash.L.negD _ _ 6 q98 (Cash.L.negD _ _ 5 q100 (Cash.L.packD _ _ q101))
                                                   have q106 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg q31) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q107 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨10, 0, 0⟩ q6)) 1 Cash.Proof.eps))
                                                   have q108 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q86) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨10, 0, 0⟩ q6)) 1 Cash.Proof.eps))
                                                   have q109 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q106 q107) q108
                                                   have q110 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨10, 0, 0⟩ (Cash.Proof.pre (eps p) 1 q29))) 1 Cash.Proof.eps)) (Cash.Proof.node
                                                     (Cash.Proof.leaf ⟨1, 0, 0⟩ q86) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨10, 0, 0⟩ q6)) 1 Cash.Proof.eps)))
                                                   let q113 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q9
                                                   let q114 := Cash.Proof.node q113 (Cash.Proof.leaf ⟨0, 1, 0⟩ q86)
                                                   have q115 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)
                                                   have q116 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q6) rfl
                                                   have q117 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q9
                                                   have q118 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q119 := @Cash.Proof.cLeaf ℝ q5 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q120 := Cash.Proof.both _ _ _ _ _ _ _ q118 q119 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                   have q121 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q86)
                                                   have q122 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q115 (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q7) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q85) q116 q117
                                                     (Cash.Proof.left0 _ _ _ _ _ q120 q121)
                                                   have q123 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨3, 0, 0⟩) rfl) q90 (Cash.L.weaken _ 1 3 rfl (Cash.L.packD _ _ q14))
                                                   have q124 := @Cash.Proof.cLeaf ℝ q5 q86 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q125 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q126 := Cash.Proof.both _ _ _ _ _ _ _ q125 q26 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                   have q127 := Cash.Proof.both _ _ _ _ _ _ _ q126 q124 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                   have q129 := fun (q112 : Cash.L.D q114 3) => Cash.L.orClash _ _ _ _ q122 q123 (Cash.L.negD _ _ _ q127 q112)
                                                   have q130 := @Cash.L.unpackD ℝ q5 q114 Cash.Proof.Kind.eq (Cash.L.refute _ _ q129)
                                                   let q136 := Cash.Proof.node q9 (Cash.Proof.node q33 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                     (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))))
                                                   have q137 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q138 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q139 := Cash.Proof.both _ _ _ _ _ _ _ q137 q138 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                   have q140 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨10, 0, 0⟩ q6)) 1 Cash.Proof.eps))
                                                   have q141 := Cash.Proof.both _ _ _ _ _ _ _ q119 (Cash.Proof.left1 _ _ _ _ _ q139 q140) q107
                                                   have q142 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                   have q143 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)
                                                   have q144 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨5, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                   have q145 := Cash.L.assemble _ _ _ _ _ _ q142 q143 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨5, 0, 0⟩) rfl) q144 (@Cash.Proof.aj ℝ _ _ _)
                                                   have q146 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                     ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q9
                                                   have q147 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q145 (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q7) q35 q42 q146 q141
                                                   have q148 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q6) rfl
                                                   have q149 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨10, 0, 0⟩) rfl) q148 (Cash.L.weaken _ 1 3 rfl (Cash.L.packD _ _ q14))
                                                   have q150 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨10, 0, 0⟩ q6)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q151 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q152 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q153 := Cash.Proof.both _ _ _ _ _ _ _ q151 q152 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                   have q154 := Cash.Proof.both _ _ _ _ _ _ _ q150 q153 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                   have q155 := Cash.Proof.both _ _ _ _ _ _ _ q26 q154 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                   have q157 := fun (q135 : Cash.L.D q136 3) => Cash.L.orClash _ _ _ _ q147 q149 (Cash.L.negD _ _ _ q155 q135)
                                                   have q158 := @Cash.L.unpackD ℝ q5 q136 Cash.Proof.Kind.eq (Cash.L.refute _ _ q157)
                                                   have q160 := @Cash.Proof.aLeaf ℝ q5 q8 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q161 := Cash.Proof.right1 _ _ _ _ _ q160 (@Cash.Proof.aj ℝ _ q30 _)
                                                   have q162 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node q30 (Cash.Proof.leaf
                                                     ⟨2, 0, 0⟩ q8))
                                                   have q163 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q86) q33
                                                   have q164 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q86) q33) (Cash.Proof.node q67 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg
                                                     (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))))
                                                   have q165 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node q30
                                                     (Cash.Proof.leaf ⟨2, 0, 0⟩ q8))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q86) q33) (Cash.Proof.node q67 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre
                                                     (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                     ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))))
                                                   have q166 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q161 q162) (Cash.Proof.right0 _ _ _ _ _ q163 q164) q165
                                                   let q169 := Cash.Proof.node q113 (Cash.Proof.node q67 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                     (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))))
                                                   have q170 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨6, 0, 0⟩) (⟨30, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                   have q171 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨2, 0, 0⟩) (⟨6, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                   have q172 := Cash.L.assemble _ _ _ _ _ _ q115 q142 (@Cash.Proof.hpos ℝ q5 (⟨3, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q171 (@Cash.Proof.aj ℝ _ _ _)
                                                   have q173 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩
                                                     (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                   have q174 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf
                                                     ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                     ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                   have q175 := Cash.L.assemble _ _ _ _ _ _ q143 q172 (@Cash.Proof.hpos ℝ q5 (⟨5, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨6, 0, 0⟩) rfl) q170 (Cash.Proof.right1 _ _ _ _ _ q173 q174)
                                                   have q176 := @Cash.Proof.aj ℝ q5 q113 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                     ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                   have q177 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨30, 0, 0⟩ q6)) 1 Cash.Proof.eps))
                                                   have q178 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨30, 0, 0⟩ q6)) 1 Cash.Proof.eps))
                                                   have q179 := Cash.Proof.both _ _ _ _ _ _ _ q120 (Cash.Proof.left1 _ _ _ _ _ q139 q177) q178
                                                   have q180 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q175 (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q7) q39 q47 (Cash.Proof.left0 _ _ _ _ _ q117 q176) q179
                                                   have q181 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨30, 0, 0⟩) rfl) q40 (Cash.L.weaken _ 1 3 rfl (Cash.L.packD _ _ q14))
                                                   have q183 := fun (q168 : Cash.L.D q169 3) => Cash.L.orClash _ _ _ _ q180 q181 (@Cash.L.negD ℝ _ q169 _ 3 (@Cash.Proof.both ℝ _ q113 _ _ _ _ _ _ q126
                                                     (@Cash.Proof.both ℝ _ q67 _ _ _ _ _ _ q64 q153 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) q168)
                                                   have q184 := @Cash.L.unpackD ℝ q5 q169 Cash.Proof.Kind.eq (Cash.L.refute _ _ q183)
                                                   have q185 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨30, 0, 0⟩ q6)) 1 Cash.Proof.eps)
                                                   have q186 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q185 (@Eq.refl Bool true)
                                                   have q187 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                   have q188 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q187 rfl
                                                   have q189 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                   have q190 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q189 rfl
                                                   have q191 := Cash.Proof.mulL _ _ _ _ _ _ q188 q190 (@Cash.Proof.aj ℝ _ _ _)
                                                   have q192 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨30, 0, 0⟩ q6)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩
                                                     (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                     ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                   have q193 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                   have q194 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q193 rfl
                                                   have q195 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q8) rfl
                                                   have q196 := Cash.Proof.mulL _ _ _ _ _ _ q194 q195 (@Cash.Proof.aj ℝ _ _ _)
                                                   have q197 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                     ⟨0, 1, 0⟩ q8)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨30, 0, 0⟩ q6)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩
                                                     (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                     ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))))
                                                   have q198 := Cash.Proof.mulL _ _ _ _ _ _ q196 (Cash.Proof.mulL _ _ _ _ _ _ q186 q191 q192) q197
                                                   have q199 := @Cash.Proof.aLeaf ℝ q5 q8 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q200 := Cash.Proof.left1 _ _ _ _ _ q199 (@Cash.Proof.aj ℝ q5 q30 q9)
                                                   have q201 := Cash.Proof.both _ _ _ _ _ _ _ q125 q200 (@Cash.Proof.azl ℝ q5 (Cash.Proof.node q30 q9))
                                                   have q202 := Cash.Proof.both _ _ _ _ _ _ _ q64 q153 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                   have q203 := @Cash.Proof.azr ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q86) q33)
                                                   have q204 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q30 q9) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q86) q33)
                                                   have q205 := Cash.Proof.both _ _ _ _ _ _ _ q201 (Cash.Proof.left1 _ _ _ _ _ q202 q203) q204
                                                   have q209 := fun (q1 : ¬spread p * (10 * eps p) ≤ 30 * eps p) => have q51 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q50 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                                                     have q56 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 9⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q55 q52 q53) (Cash.L.packD _ _ q51) :); have q60 := (Cash.L.posScaleD _ _ _ _
                                                     (@Cash.Proof.hpos ℝ q5 (⟨10, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q58 q57 q59) q56 :); have q70 := (fun (q37 : Cash.L.D q38 6) => have q66 := (Cash.L.posScaleD _ _ _ _
                                                     (@Cash.Proof.hpos ℝ q5 (⟨10, 0, 0⟩) rfl) q58 q37 :); (Cash.L.OrderBox.conflict _ _ _ _ _ _ q61 q39 (Cash.Proof.left1 _ _ _ _ _ q62 q63) q65 _ _ _ _ q66 q41 q60 (@Cash.L.topD ℝ q5 q68)
                                                     (@Eq.refl Bool true) :) :); have q71 := (@Cash.L.weaken ℝ _ q38 1 3 rfl (Cash.L.refute _ _ q70) :); have q72 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5
                                                     (⟨10, 0, 0⟩) rfl) q58 q71 :); have q73 := (fun (q28 : Cash.L.D q34 3) => Cash.L.orClash _ _ _ _ q36 q72 q28 :); have q74 := (@Cash.L.unpackD ℝ q5 q34 Cash.Proof.Kind.eq
                                                     (Cash.L.refute _ _ q73) :); have q95 := (fun (q92 : Cash.L.D q31 6) => Cash.L.Product.conflict _ _ _ q93 _ 1 _ q92 (Cash.L.packD _ _ q14) (Cash.L.refute _ _ q70) (@Eq.refl Bool true) :);
                                                     have q104 := (fun (q84 : Cash.L.D q87 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q85) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q31) q89
                                                     (@Cash.Proof.left1 ℝ _ _ q32 _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) _ _ 5 _ q91 (Cash.L.refute _ _ q95) q102 q84 rfl :);
                                                     have q105 := (@Cash.L.unpackD ℝ q5 q87 Cash.Proof.Kind.ge (Cash.L.refute _ _ q104) :); have q111 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q74 q83) q105
                                                     (Cash.Proof.left1 _ _ _ _ _ q109 q110) :); have q133 := (fun (q131 : Cash.L.D q68 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q61 q39 (Cash.Proof.left1 _ _ _ _ _ q62 q63) q65 _ _ _ _
                                                     (@Cash.L.posScaleD ℝ _ q38 _ _ 7 (@Cash.Proof.hpos ℝ q5 (⟨10, 0, 0⟩) rfl) q58 (@Cash.L.topD ℝ _ q38)) q41 q60 q131 rfl :); have q134 := (@Cash.L.unpackD ℝ q5 q68 Cash.Proof.Kind.gt
                                                     (Cash.L.refute _ _ q133) :); have q159 := (Cash.Proof.hadd _ _ _ _ _ q134 q158 (@Cash.Proof.both ℝ _ q30 q67 q9 _ _ _ _ (@Cash.Proof.aj ℝ _ q30 q9) (@Cash.Proof.right1 ℝ _ q33 _ q67 _ _
                                                     (@Cash.Proof.aj ℝ _ q67 _) (@Cash.Proof.aj ℝ _ q33 _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q167 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q130 q159 q166 :);
                                                     have q206 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q167 (Cash.Proof.heqMul _ _ _ q184 q198) q205 :);
                                                     have q207 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q111 q206 (@Cash.Proof.both ℝ _ _ _ _ _ q9 _ q9 (@Cash.Proof.right0 ℝ _ q30 q9 _ _ q9
                                                     (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ q9)) (@Cash.Proof.both ℝ _ _ _ _ q33 _ _ _ (@Cash.Proof.cLeaf ℝ _ q86 _ _ (@Eq.refl Bool true))
                                                     (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azr ℝ q5 q9)) :);
                                                     have q208 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q27 q207 q119 :); (Cash.Proof.hfalse q208 :)
                                                   exact Classical.byContradiction q209)
  rw [feeFor,quote,if_pos soft,add_sub_cancel_left,toll]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 18)
   have q11 := fun (q1 : ¬100 * p.C * eps p + 2 * eps p + eps p * Δ + (p.C + 10) * (10 * eps p) + spread p * (Δ + 10 * eps p) ≤ rexp (-u) * (1 + Δ)) => have q2 : (1 : ℝ) ≤ p.C := ((@abs _ _ qi2 p) :);
     have q3 : (0 : ℝ) < (eps p) := ((And.left (@eps_pos _ _ qi2 p)) :); have q5 : ((20 * eps p) : ℝ) ≤ (rexp (-u)) := ((@tiny _ _ qi2 _ _ _ t) :);
     have q6 : ((rexp (-u) * (1 + Δ)) : ℝ) < (100 * p.C * eps p + 2 * eps p + eps p * Δ + (p.C + 10) * (10 * eps p) + spread p * (Δ + 10 * eps p)) := ((not_le.mp q1) :); have q7 : (0 : ℝ) < (eps p) := ((And.left (@eps_pos _ _ qi2 p)) :);
     have q8 : (1 : ℝ) ≤ p.C := ((@abs _ _ qi2 p) :); have q9 : (0 : ℝ) < (eps p) := ((And.left (@eps_pos _ _ qi2 p)) :);
     (lt_irrefl _ (by linear_combination (mul_nonneg (sub_nonneg.mpr q2) (le_of_lt (sub_pos.mpr q3))) + (1 / 132) * (mul_nonneg (sub_nonneg.mpr nn) (sub_nonneg.mpr q5)) + (1 / 132) * n + (1 / 132) * q6 + (4 / 33) * (mul_nonneg (le_of_lt
                        (sub_pos.mpr q7)) (sub_nonneg.mpr nn)) + (379 / 66) * (mul_pos (add_pos_of_pos_of_nonneg (by norm_num : (0 : ℝ) < 1) (sub_nonneg.mpr q8)) (sub_pos.mpr q9)) + (1 / 132) * m + (1 / 132) * (mul_nonneg
                        (sub_nonneg.mpr nn) (sub_nonneg.mpr s)) : (0 : ℝ) < 0) :)
   exact Classical.byContradiction q11)

theorem crude_fee (hard : p.soft = false) {Δ} (nn : 0 ≤ Δ) :
    p.feeFor Δ ≤ 500*(p.C*u^2) * (Δ + p.eps) := by
  have c : p.C ≤ p.C*u^2 := by (set_option backward.isDefEq.respectTransparency false in
                                rename_i qi1 qi2
                                let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                let q4 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre p.C 1 (Cash.Proof.pre u 2 Cash.Proof.eps))
                                let q5 := Cash.Proof.pre (Cash.L.Lg q4) 1 Cash.Proof.eps
                                let q6 := Cash.Proof.leaf ⟨1, 0, 0⟩ q5
                                let q7 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre p.C 1 Cash.Proof.eps)
                                let q8 := Cash.Proof.pre (Cash.L.Lg q7) 1 Cash.Proof.eps
                                let q9 := Cash.Proof.leaf ⟨0, 1, 0⟩ q8
                                have q10 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre p.C 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q11 := Cash.Proof.left1 _ _ _ _ _ q10 (@Cash.Proof.azr ℝ q3 q4)
                                have q13 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre u 2 Cash.Proof.eps)
                                have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL p.C _ _ _ 1 q13) rfl
                                have q16 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q17 := Cash.Proof.left0 _ _ _ _ _ q16 (@Cash.Proof.azl ℝ q3 q7)
                                have q18 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl)
                                have q19 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q20 := Cash.Proof.both _ _ _ _ _ _ _ q19 q10 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                have q21 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre p.C 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q22 := Cash.Proof.both _ _ _ _ _ _ _ q16 q21 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                have q23 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q7 _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) q19)
                                  (@Cash.Proof.ajs ℝ _ q7 _)) (@abs _ _ qi2 p)
                                have q24 := Cash.L.negD _ _ 6 q20 (Cash.L.negD _ _ 5 q22 (Cash.L.packD _ _ q23))
                                have q26 := fun (q15 : Cash.L.D q7 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q7) (@Cash.L.linkOne ℝ q3 Cash.L.Rules.realLaw) q17
                                  (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q15 q18 q24 (@Cash.L.topD ℝ _ _) rfl
                                let q28 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre u 2 Cash.Proof.eps)
                                have q29 := Cash.Proof.preB u _ _ _ 1 1 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q29 rfl
                                let q32 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre u 1 Cash.Proof.eps)
                                have q33 := Cash.Proof.left0 _ _ _ _ _ q16 (@Cash.Proof.azl ℝ q3 q32)
                                have q34 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre u 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q35 := Cash.Proof.both _ _ _ _ _ _ _ q19 q34 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                have q36 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre u 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q37 := Cash.Proof.both _ _ _ _ _ _ _ q16 q36 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                have q38 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ u _ q32 _ _ (@Cash.Proof.normAtom ℝ _ u) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) q19)
                                  (@Cash.Proof.ajs ℝ _ q32 _)) (And.left (@bounds _ _ qi2 _ _ _ t))
                                have q39 := Cash.L.negD _ _ 6 q35 (Cash.L.negD _ _ 5 q37 (Cash.L.packD _ _ q38))
                                have q41 := fun (q31 : Cash.L.D q32 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q32) (@Cash.L.linkOne ℝ q3 Cash.L.Rules.realLaw) q33
                                  (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q31 q18 q39 (@Cash.L.topD ℝ _ _) rfl
                                have q43 := fun (q27 : Cash.L.D q28 6) => Cash.L.Product.conflict _ _ _ q30 _ _ _ (Cash.L.refute _ _ q41) (Cash.L.refute _ _ q41) q27 rfl
                                have q45 := fun (q12 : Cash.L.D q4 6) => Cash.L.Product.conflict _ _ _ q14 _ _ _ (Cash.L.refute _ _ q26) (Cash.L.refute _ _ q43) q12 rfl
                                have q46 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q3 u)
                                have q47 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 p.C) (Cash.Proof.powDouble _ _ _ _ q46 q30) q14
                                have q48 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre p.C 1 (Cash.Proof.pre u 2 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q49 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 p.C) (Cash.Proof.normNeg _ _ _ q47 q48) (@Cash.Proof.ajs ℝ _ q7 _)
                                have q54 := @Cash.Proof.cLeaf ℝ q3 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q55 := @Cash.Proof.cLeaf ℝ q3 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q56 := Cash.Proof.both _ _ _ _ _ _ _ q54 q55 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                let q59 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q32) 1 Cash.Proof.eps)
                                have q61 := fun (q58 : Cash.L.D q59 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q32) (@Cash.L.linkOne ℝ q3 Cash.L.Rules.realLaw) q33
                                  (@Cash.Proof.azr ℝ q3 q59) _ 1 5 _ (@Cash.L.topD ℝ q3 q32) q18 q39 q58 rfl
                                have q62 := @Cash.L.unpackD ℝ q3 q59 Cash.Proof.Kind.ge (Cash.L.refute _ _ q61)
                                have q63 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (Cash.L.Lg q32) 1 Cash.Proof.eps)
                                have q64 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q63 (@Eq.refl Bool true)
                                have q65 := Cash.Proof.hmul _ _ _ _ _ q62 (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) q64
                                have q66 := @Cash.Proof.aLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg q32) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                have q67 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg q32) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                let q68 := Cash.Proof.pre (Cash.L.Lg q28) 1 Cash.Proof.eps
                                have q69 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q68)
                                have q70 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q32) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q28) q30 q66 (Cash.Proof.left0 _ _ _ _ _ q67 q69)
                                have q71 := @Cash.Proof.cLeaf ℝ q3 q68 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q72 := Cash.Proof.both _ _ _ _ _ _ _ q67 q71 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                have q73 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q3 q68) rfl
                                have q74 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q63 rfl
                                have q75 := @Cash.Proof.aj ℝ q3 q59 (Cash.Proof.leaf ⟨0, 1, 1⟩ q68)
                                have q76 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q74 q73 q75) (Cash.L.negD _ _ 4 q72 (Cash.L.packD _ _ q70))
                                have q77 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node q59 (Cash.Proof.leaf ⟨0, 1, 1⟩ q68)) Cash.Proof.Kind.eq q76
                                have q78 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q68) rfl
                                have q79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q63 rfl
                                have q80 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg q32) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q68)
                                have q81 := Cash.Proof.heqMul _ _ _ q77 (Cash.Proof.mulL _ _ _ _ _ _ q79 q78 q80)
                                let q83 := Cash.Proof.node q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q68) q9)
                                have q84 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) (Cash.Proof.leaf ⟨1, 0, 0⟩ q68)
                                have q85 := @Cash.Proof.cLeaf ℝ q3 q68 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q86 := Cash.Proof.both _ _ _ _ _ _ _ q85 q55 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                have q87 := Cash.Proof.left1 _ _ _ _ _ q86 (@Cash.Proof.azr ℝ q3 q6)
                                have q88 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q7) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q28) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q4) q14 q84 q87
                                have q89 := @Cash.L.weaken ℝ _ q4 1 3 rfl (Cash.L.refute _ _ q45)
                                have q90 := fun (q82 : Cash.L.D q83 3) => Cash.L.orClash _ _ _ _ q88 q89 q82
                                have q91 := @Cash.L.unpackD ℝ q3 q83 Cash.Proof.Kind.eq (Cash.L.refute _ _ q90)
                                have q92 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg q32) 1 Cash.Proof.eps))
                                have q93 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg q32) 1 Cash.Proof.eps)) q9
                                have q94 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q71 q92) q93
                                have q95 := @Cash.Proof.aj ℝ q3 q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg q32) 1 Cash.Proof.eps)) q9)
                                have q96 := Cash.Proof.hadd _ _ _ _ _ q81 q91 (Cash.Proof.right1 _ _ _ _ _ q94 q95)
                                have q97 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q65 q96 (@Cash.Proof.right1 ℝ _ q6 _ _ q9 _ (@Cash.Proof.right0 ℝ _ _ q9 _ _ q9 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
                                  (@Cash.Proof.azl ℝ _ q9)) (@Cash.Proof.aj ℝ _ q6 q9))
                                have q99 := fun (q1 : (¬p.C ≤ p.C * u ^ 2 :)) => have q50 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q49 (Cash.Proof.negLE _ _ _ q1) :); have q51 := (Cash.L.negD _ _ 1
                                  (@Cash.Proof.both ℝ _ _ q7 q4 _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q21 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (Cash.L.packD _ _ q50) :); have q53 := (fun (q2 : Cash.L.D (Cash.Proof.node q6 q9) 5) =>
                                  Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q4) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q7) q11 (@Cash.Proof.left1 ℝ _ q6 q9 _ _ q6
                                  (@Cash.Proof.cLeaf ℝ _ q8 _ _ rfl) (@Cash.Proof.azr ℝ _ q6)) _ _ 2 _ (Cash.L.refute _ _ q45) (@Cash.L.topD ℝ q3 q7) q51 q2 rfl :); have q57 := (@Cash.L.unpackD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf
                                  ⟨0, 1, 0⟩ q5) (Cash.Proof.leaf ⟨1, 0, 0⟩ q8)) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q56 (Cash.L.refute _ _ q53)) :); have q98 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q57 q97
                                  (@Cash.Proof.both ℝ _ _ _ q6 q9 _ _ _ (@Cash.Proof.cLeaf ℝ _ q5 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q8 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :);
                                  (Cash.Proof.hfalse q98 :)
                                exact Classical.byContradiction q99)
  have f : p.fee ≤ 4*(p.C*u^2) := by
    apply p.good.fee_le.trans
    rw [if_neg (by simp [hard]),t.double]
    exact le_of_eq (by ring)
  generalize p.C*u^2 = v at c f ⊢
  have s : p.spread ≤ 10*v := by unfold spread θ; (set_option backward.isDefEq.respectTransparency false in
                                                   rename_i qi1 qi2
                                                   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                   have q7 := fun (q1 : ¬2 * p.fee + eps p ≤ 10 * v) => have q3 : ((eps p) : ℝ) ≤ 1 := ((And.right (@eps_pos _ _ qi2 p)) :); have q4 : (1 : ℝ) ≤ p.C := ((@abs _ _ qi2 p) :);
                                                     have q5 : ((10 * v) : ℝ) < (2 * p.fee + eps p) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination q3 + 2 * q4 + q5 + 2 * f + 2 * c : (0 : ℝ) < 0) :)
                                                   exact Classical.byContradiction q7)
  rw [feeFor,quote,if_neg (by simp [hard]),toll]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 498)
   have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q19 := fun (q1 : ¬100 * p.C * eps p + 2 * eps p + (p.C + 10 - Wing.q p.t) * Δ + (p.C + 10) * (10 * eps p) + spread p * (Δ + 10 * eps p) ≤ 500 * v * (Δ + eps p)) => have q3 : (1 : ℝ) ≤ p.C := ((@abs _ _ qi2 p) :);
     have q4 : (0 : ℝ) < (eps p) := ((And.left (@eps_pos _ _ qi2 p)) :); have q5 : (0 : ℝ) < (eps p) := ((And.left (@eps_pos _ _ qi2 p)) :); have q6 : (0 : ℝ) < (Wing.q p.t) := ((And.left (Protocols.rate p.t)) :);
     have q7 : (0 : ℝ) < (eps p) := ((And.left (@eps_pos _ _ qi2 p)) :);
     have q8 : ((500 * v * (Δ + eps p)) : ℝ) < (100 * p.C * eps p + 2 * eps p + (p.C + 10 - Wing.q p.t) * Δ + (p.C + 10) * (10 * eps p) + spread p * (Δ + 10 * eps p)) := ((not_le.mp q1) :); have q9 : (0 : ℝ) < (eps p) := ((And.left
     (@eps_pos _ _ qi2 p)) :); have q10 : ((Wing.q p.t) : ℝ) ≤ (Wing.p p.t) := ((And.right (Protocols.rate p.t)) :); have q11 : (1 : ℝ) ≤ p.C := ((@abs _ _ qi2 p) :); have q13 : ((Wing.p p.t) : ℝ) ≤ 2 := ((And.left (And.right
     (Protocols.price p.t))) :); have q14 : (0 : ℝ) < (eps p) := ((And.left (@eps_pos _ _ qi2 p)) :); have q15 : (0 : ℝ) < (eps p) := ((And.left (@eps_pos _ _ qi2 p)) :); have q16 : (1 : ℝ) ≤ p.C := ((@abs _ _ qi2 p) :);
     have q17 : (1 : ℝ) ≤ p.C := ((@abs _ _ qi2 p) :); (lt_irrefl _ (by linear_combination (mul_nonneg (sub_nonneg.mpr nn) (le_of_lt (add_pos_of_pos_of_nonneg (by norm_num : (0 : ℝ) < 1) (sub_nonneg.mpr q3)))) + (9 / 155) * (mul_nonneg
                                                                          (sub_nonneg.mpr s) (le_of_lt (add_pos_of_pos_of_nonneg (sub_pos.mpr q4) (mul_nonneg (by norm_num : (0 : ℝ) ≤ (1 / 10)) (sub_nonneg.mpr nn))))) + (1 / 155) * (mul_pos
                                                                          (add_pos_of_pos_of_nonneg (sub_pos.mpr q5) (sub_nonneg.mpr nn)) (sub_pos.mpr q6)) + (72 / 31) * (mul_nonneg (le_of_lt (add_pos_of_pos_of_nonneg (sub_pos.mpr q7)
                                                                          (mul_nonneg (by norm_num : (0 : ℝ) ≤ (1 / 10)) (sub_nonneg.mpr nn)))) (sub_nonneg.mpr c)) + (9 / 1550) * q8 + (2 / 31) * (mul_pos (add_pos_of_pos_of_nonneg
                                                                          (sub_pos.mpr q9) (mul_nonneg (by norm_num : (0 : ℝ) ≤ (1 / 10)) (sub_nonneg.mpr nn))) (add_pos_of_pos_of_nonneg (mul_pos (by norm_num : (0 : ℝ) < (9 / 10))
                                                                          (by norm_num : (0 : ℝ) < 1)) (add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ (1 / 10)) (sub_nonneg.mpr q10)) (add_nonneg (mul_nonneg
                                                                          (by norm_num : (0 : ℝ) ≤ (1 / 10)) (sub_nonneg.mpr q11)) (mul_nonneg (by norm_num : (0 : ℝ) ≤ (1 / 10))
                                                                          (sub_nonneg.mpr q13)))))) + (791 / 775) * q14 + (81 / 31) * (mul_nonneg (sub_nonneg.mpr nn) (sub_nonneg.mpr c)) + (52 / 31) * (mul_nonneg (le_of_lt
                                                                          (add_pos_of_pos_of_nonneg (sub_pos.mpr q15) (sub_nonneg.mpr nn))) (sub_nonneg.mpr q16)) + (50 / 31) * (mul_nonneg (sub_nonneg.mpr nn) (le_of_lt
                                                                          (add_pos_of_pos_of_nonneg (mul_pos (by norm_num : (0 : ℝ) < (11 / 10)) (by norm_num : (0 : ℝ) < 1)) (mul_nonneg (by norm_num : (0 : ℝ) ≤ (1 / 10))
                                                                          (sub_nonneg.mpr q17))))) : (0 : ℝ) < 0) :)
   exact Classical.byContradiction q19)

set_option maxHeartbeats 4000000 in
theorem hard_fee (hard : p.soft = false) {Δ d} (nn : 0 ≤ Δ)
    (b : Δ ≤ d + 3*p.eps + 3*u/p.t.L) :
    p.feeFor Δ ≤ (A * u^4) * (max 0 d + exp (-u) + (p.t.L:ℝ)⁻¹) := by
  apply (t.crude_fee hard nn).trans
  have i : d ≤ 3*u * max 0 d := by (set_option backward.isDefEq.respectTransparency false in
                                    rename_i qi1 qi2
                                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                                    have q3 := And.left (And.right (And.right (@bounds _ _ qi2 _ _ _ t)))
                                    have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 9998)
                                    have q8 := @Cash.Rules.max_rule ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) 0 d
                                    have q27 := fun (q1 : ¬d ≤ 3 * u * max 0 d) => have q4 : (A : ℝ) ≤ u := (q3 :); have q5 : (1 : ℝ) ≤ p.C := ((@abs _ _ qi2 p) :); have q7 : ((10000 * p.C) : ℝ) ≤ A := ((And.left (And.right
                                      (@bounds _ _ qi2 _ _ _ t))) :); have q9 : (d : ℝ) ≤ (max 0 d) := ((And.left (And.right q8)) :); have q10 : (A : ℝ) ≤ u := (q3 :); have q11 : (1 : ℝ) ≤ p.C := ((@abs _ _ qi2 p) :);
                                      have q12 : ((10000 * p.C) : ℝ) ≤ A := ((And.left (And.right (@bounds _ _ qi2 _ _ _ t))) :); have q13 : (0 : ℝ) ≤ (max 0 d) := ((And.left q8) :);
                                      have q14 : ((3 * u * max 0 d) : ℝ) < d := ((not_le.mp q1) :); have q15 : (d : ℝ) ≤ (max 0 d) := ((And.left (And.right q8)) :); have q16 : (A : ℝ) ≤ u := (q3 :);
                                      have q17 : (1 : ℝ) ≤ p.C := ((@abs _ _ qi2 p) :); have q18 : ((10000 * p.C) : ℝ) ≤ A := ((And.left (And.right (@bounds _ _ qi2 _ _ _ t))) :); have q19 : (d : ℝ) ≤ (max 0 d) := ((And.left
                                      (And.right q8)) :); have q20 : (A : ℝ) ≤ u := (q3 :); have q21 : (1 : ℝ) ≤ p.C := ((@abs _ _ qi2 p) :); have q22 : ((10000 * p.C) : ℝ) ≤ A := ((And.left (And.right (@bounds _ _ qi2 _ _ _ t))) :);
                                      have q23 : (0 : ℝ) ≤ (max 0 d) := ((And.left q8) :); have q24 : ((3 * u * max 0 d) : ℝ) < d := ((not_le.mp q1) :); have q25 : ((3 * u * max 0 d) : ℝ) < d := ((not_le.mp q1) :);
                                      (lt_irrefl _ (by linear_combination (mul_pos (add_pos_of_pos_of_nonneg (mul_pos (by norm_num : (0 : ℝ) < 9999) (by norm_num : (0 : ℝ) < 1)) (add_nonneg (sub_nonneg.mpr q4) (add_nonneg (mul_nonneg
                                                         (by norm_num : (0 : ℝ) ≤ 10000) (sub_nonneg.mpr q5)) (sub_nonneg.mpr q7)))) (add_pos_of_nonneg_of_pos (add_nonneg (sub_nonneg.mpr q9) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3)
                                                         (mul_nonneg (le_of_lt (add_pos_of_pos_of_nonneg (mul_pos (by norm_num : (0 : ℝ) < 10000) (by norm_num : (0 : ℝ) < 1)) (add_nonneg (sub_nonneg.mpr q10) (add_nonneg (mul_nonneg
                                                         (by norm_num : (0 : ℝ) ≤ 10000) (sub_nonneg.mpr q11)) (sub_nonneg.mpr q12))))) (sub_nonneg.mpr q13)))) (sub_pos.mpr q14))) + q15 + 2 * (mul_pos (add_pos_of_pos_of_nonneg (mul_pos
                                                         (by norm_num : (0 : ℝ) < 10000) (by norm_num : (0 : ℝ) < 1)) (add_nonneg (sub_nonneg.mpr q16) (add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10000) (sub_nonneg.mpr q17))
                                                         (sub_nonneg.mpr q18)))) (add_pos_of_nonneg_of_pos (add_nonneg (sub_nonneg.mpr q19) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (mul_nonneg (le_of_lt (add_pos_of_pos_of_nonneg (mul_pos
                                                         (by norm_num : (0 : ℝ) < 10000) (by norm_num : (0 : ℝ) < 1)) (add_nonneg (sub_nonneg.mpr q20) (add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10000) (sub_nonneg.mpr q21))
                                                         (sub_nonneg.mpr q22))))) (sub_nonneg.mpr q23)))) (sub_pos.mpr q24))) + q25 : (0 : ℝ) < 0) :)
                                    exact Classical.byContradiction q27)
  have j : 4*p.eps ≤ 3*u * exp (-u) := by (set_option backward.isDefEq.respectTransparency false in
                                           rename_i qi1 qi2
                                           have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                           have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                                           let q4 := rexp (-u)
                                           let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                           have q6 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                           have q7 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)
                                           have q8 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                           have q9 := Cash.Proof.mLeaf _ _ _ (⟨193493, 0, 0⟩) (⟨1, 0, 0⟩) (⟨193493, 0, 0⟩) q8 rfl
                                           have q10 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                           have q11 := Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 0⟩) (⟨1, 0, 0⟩) (⟨83333, 0, 0⟩) q10 rfl
                                           have q12 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 193493, 0⟩) (⟨193493, 0, 0⟩) rfl
                                           have q13 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨83333, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                           have q14 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q6 q7 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨5, 0, 0⟩) rfl) q9 q11 (Cash.Proof.left0 _ _ _ _ _ q12 q13) (@Eq.refl Bool true)
                                           have q15 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨83333, 0, 0⟩) (⟨0, 83333, 0⟩) rfl
                                           have q16 := Cash.Proof.both _ _ _ _ _ _ _ q12 q15 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q17 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                           have q18 := Cash.Proof.mLeaf _ _ _ (⟨193493, 0, 0⟩) (⟨1, 0, 193492⟩) (⟨1, 0, 0⟩) q17 rfl
                                           have q19 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                           have q20 := Cash.Proof.mLeaf _ _ _ (⟨0, 83333, 0⟩) (⟨1, 0, 193492⟩) (⟨0, 83333, 193492⟩) q19 rfl
                                           have q21 := Cash.Proof.mulL _ _ _ _ _ _ q18 q20 (@Cash.Proof.aj ℝ _ _ _)
                                           have q22 := Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 193492⟩) rfl) q21 (Cash.L.negD _ _ 1 q16 (Cash.L.packD _ _ q14))
                                           have q23 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q24 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 83333, 193492⟩) (⟨83333, 0, 193492⟩) rfl
                                           have q25 := Cash.Proof.both _ _ _ _ _ _ _ q23 q24 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q26 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                             ⟨83333, 0, 193492⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q25 q22)
                                           have q27 := @Cash.Proof.hpos ℝ q5 (⟨100000000, 0, 69314718⟩) rfl
                                           have q28 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q29 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                           have q30 := Cash.L.log2Upper _ _ q6 (Cash.Proof.left1 _ _ _ _ _ q28 q29)
                                           have q31 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                           have q32 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q17 rfl
                                           have q33 := Cash.Proof.mulL _ _ _ _ _ _ q31 q32 (@Cash.Proof.aj ℝ _ _ _)
                                           have q34 := Cash.L.posScaleD _ _ _ 1 q27 q33 (Cash.L.packD _ _ q30)
                                           have q35 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                             ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q34
                                           have q36 := @Cash.Proof.hpos ℝ q5 (⟨5378358032896939704936927, 0, 75583203124999999⟩) rfl
                                           have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨5378358032896939704936927, 0, 75583203124999999⟩) (⟨5378358032896939704936927, 0, 75583203124999999⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                           have q38 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨5378358032896939704936927, 0, 75583203124999999⟩) (⟨0, 310373214260419332, 3023328124⟩) q17 rfl
                                           have q39 := Cash.Proof.mulL _ _ _ _ _ _ q37 q38 (@Cash.Proof.aj ℝ _ _ _)
                                           let q41 := Cash.Proof.pre (eps p) 1 Cash.Proof.eps
                                           let q42 := Cash.Proof.leaf ⟨4, 0, 0⟩ q41
                                           let q43 := Cash.Proof.pre (Cash.L.Lg q42) 1 Cash.Proof.eps
                                           let q44 := Cash.Proof.leaf ⟨1, 0, 0⟩ q43
                                           let q45 := Cash.Proof.leaf ⟨1, 0, 0⟩ q41
                                           let q46 := Cash.Proof.pre (Cash.L.Lg q45) 1 Cash.Proof.eps
                                           let q47 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q46)
                                           let q48 := Cash.Proof.node q44 q47
                                           have q49 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q41) rfl
                                           have q50 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                           have q51 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                           have q52 := Cash.L.assemble _ _ _ _ _ _ q6 q6 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q50 q51
                                           let q53 := Cash.Proof.leaf ⟨1, 0, 0⟩ q46
                                           have q54 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q53
                                           have q55 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                           have q56 := @Cash.Proof.cLeaf ℝ q5 q46 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q57 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q46)
                                             (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q53 Cash.Proof.z Cash.Proof.z Cash.Proof.z q55 q56
                                             (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q58 := Cash.Proof.left1 _ _ _ _ _ q57 (@Cash.Proof.azr ℝ q5 q44)
                                           have q59 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q52 (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q45) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q42) q49 q54 q58
                                           have q60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q41) rfl
                                           have q61 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q62 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (eps p)) q61 (@Cash.Proof.azr ℝ q5 q45)
                                           have q63 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q62 (And.left (@eps_pos _ _ qi2 p))
                                           have q64 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl) q60 (Cash.L.weaken _ 1 3 rfl (Cash.L.packD _ _ q63))
                                           have q65 := fun (q40 : Cash.L.D q48 3) => Cash.L.orClash _ _ _ _ q59 q64 q40
                                           have q66 := @Cash.L.unpackD ℝ q5 q48 Cash.Proof.Kind.eq (Cash.L.refute _ _ q65)
                                           have q67 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 83333, 967464⟩) (⟨0, 83333, 967464⟩) (@Cash.Proof.epsR ℝ q5 q43) (@Eq.refl Bool true)
                                           have q68 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 83333, 967464⟩) (⟨166666, 0, 967464⟩) q17 rfl
                                           have q69 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 83333, 967464⟩) (⟨83333, 0, 967464⟩) (@Cash.Proof.epsR ℝ q5 q46) (@Eq.refl Bool true)
                                           let q70 := Cash.Proof.leaf ⟨83333, 0, 967464⟩ q46
                                           have q71 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨166666, 0, 967464⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q70
                                           let q72 := Cash.Proof.leaf ⟨0, 83333, 967464⟩ q43
                                           have q73 := @Cash.Proof.aj ℝ q5 q72 (Cash.Proof.node (Cash.Proof.leaf ⟨166666, 0, 967464⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q70)
                                           have q74 := Cash.Proof.mulL _ _ _ _ _ _ q67 (Cash.Proof.mulL _ _ _ _ _ _ q68 q69 q71) q73
                                           let q76 := Cash.Proof.leaf ⟨20, 0, 0⟩ q41
                                           let q77 := Cash.Proof.pre (Cash.L.Lg q76) 1 Cash.Proof.eps
                                           let q78 := Cash.Proof.leaf ⟨1, 0, 0⟩ q77
                                           let q79 := Cash.Proof.node (Cash.Proof.node q78 q47) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                           have q80 := Cash.Proof.mLeaf _ _ _ (⟨20, 0, 0⟩) (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q41) rfl
                                           have q81 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨4, 0, 0⟩) (⟨20, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                           have q82 := Cash.L.assemble _ _ _ _ _ _ q7 q52 (@Cash.Proof.hpos ℝ q5 (⟨5, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl) q81 (@Cash.Proof.ajs ℝ _ _ _)
                                           have q83 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q53) (Cash.Proof.leaf ⟨1, 0, 0⟩
                                             (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                           have q84 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q85 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ q78 q47 _ _ q78 q57 (@Cash.Proof.azr ℝ _ q78)) q84 (@Cash.Proof.azr ℝ q5 q78)
                                           have q86 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q82 (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q45) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q76) q80 (Cash.Proof.left0 _ _ _ _ _ q54 q83) q85
                                           have q87 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q41) rfl
                                           have q88 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨20, 0, 0⟩) rfl) q87 (Cash.L.weaken _ 1 3 rfl (Cash.L.packD _ _ q63))
                                           have q89 := fun (q75 : Cash.L.D q79 3) => Cash.L.orClash _ _ _ _ q86 q88 q75
                                           have q90 := @Cash.L.unpackD ℝ q5 q79 Cash.Proof.Kind.eq (Cash.L.refute _ _ q89)
                                           have q91 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨83333, 0, 967464⟩) (⟨0, 83333, 967464⟩) q19 rfl
                                           have q92 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨83333, 0, 967464⟩) (⟨83333, 0, 967464⟩) (@Cash.Proof.epsR ℝ q5 q77) rfl
                                           have q93 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨83333, 0, 967464⟩) (⟨0, 166666, 967464⟩) q17 rfl
                                           have q94 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨83333, 0, 967464⟩) (⟨0, 83333, 967464⟩) (@Cash.Proof.epsR ℝ q5 q46) rfl
                                           let q95 := Cash.Proof.leaf ⟨0, 83333, 967464⟩ q46
                                           have q96 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 166666, 967464⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q95
                                           let q97 := Cash.Proof.leaf ⟨83333, 0, 967464⟩ q77
                                           let q98 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 166666, 967464⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q95
                                           have q99 := Cash.Proof.mulL _ _ _ _ _ _ q92 (Cash.Proof.mulL _ _ _ _ _ _ q93 q94 q96) (@Cash.Proof.aj ℝ q5 q97 q98)
                                           have q100 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q97 q98) (Cash.Proof.leaf ⟨0, 83333, 967464⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                           have q101 := Cash.Proof.heqMul _ _ _ q90 (Cash.Proof.mulL _ _ _ _ _ _ q99 q91 q100)
                                           have q102 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨166666, 0, 967464⟩) (⟨0, 166666, 967464⟩) rfl
                                           have q103 := @Cash.Proof.cLeaf ℝ q5 q46 (⟨83333, 0, 967464⟩) (⟨0, 83333, 967464⟩) rfl
                                           have q104 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨166666, 0, 967464⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q70 (Cash.Proof.leaf
                                             ⟨0, 166666, 967464⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q95 Cash.Proof.z Cash.Proof.z Cash.Proof.z q102 q103
                                             (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           let q105 := Cash.Proof.node q72 q97
                                           have q106 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q72 q97) q104 (@Cash.Proof.azr ℝ q5 q105)
                                           have q107 := @Cash.Proof.aj ℝ q5 q105 (Cash.Proof.leaf ⟨0, 83333, 967464⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                           have q108 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q66 q74) q101 (Cash.Proof.right0 _ _ _ _ _ q106 q107)
                                           have q109 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ (Cash.Proof.hmul _ _ _ _ _ q35 q36 q39) q108 (@Cash.Proof.right0 ℝ _ q105 _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ q105 _ _
                                             (@Cash.Proof.aj ℝ _ _ q105) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                           let q111 := Cash.Proof.pre q4 1 Cash.Proof.eps
                                           let q112 := Cash.Proof.pre u 1 q111
                                           let q113 := Cash.Proof.leaf ⟨3, 0, 0⟩ q112
                                           let q114 := Cash.Proof.pre (Cash.L.Lg q113) 1 Cash.Proof.eps
                                           let q115 := Cash.Proof.leaf ⟨0, 1, 0⟩ q114
                                           let q116 := Cash.Proof.node q44 q115
                                           have q117 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl) q60 (@Cash.L.topD ℝ q5 q45)
                                           have q118 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q112) rfl
                                           have q120 := Cash.Proof.preL u _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q111)
                                           have q121 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q120 rfl
                                           let q123 := Cash.Proof.pre u 1 Cash.Proof.eps
                                           let q124 := Cash.Proof.leaf ⟨1, 0, 0⟩ q123
                                           have q125 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q126 := Cash.Proof.left0 _ _ _ _ _ q125 (@Cash.Proof.azl ℝ q5 q124)
                                           have q127 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl)
                                           have q128 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q129 := @Cash.Proof.cLeaf ℝ q5 q123 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q130 := Cash.Proof.both _ _ _ _ _ _ _ q128 q129 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q131 := @Cash.Proof.cLeaf ℝ q5 q123 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q132 := Cash.Proof.both _ _ _ _ _ _ _ q125 q131 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q133 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ u _ q124 _ _ (@Cash.Proof.normAtom ℝ _ u) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) q128)
                                             (@Cash.Proof.ajs ℝ _ q124 _)) (And.left (@bounds _ _ qi2 _ _ _ t))
                                           have q134 := Cash.L.negD _ _ 6 q130 (Cash.L.negD _ _ 5 q132 (Cash.L.packD _ _ q133))
                                           have q136 := fun (q122 : Cash.L.D q124 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q124) (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) q126
                                             (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q122 q127 q134 (@Cash.L.topD ℝ _ _) rfl
                                           have q137 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q4) q61 (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (-u)))
                                           have q139 := fun (q119 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q112) 6) => Cash.L.Product.conflict _ _ _ q121 _ 1 _ (Cash.L.refute _ _ q136) (Cash.L.packD _ _ q137) q119 rfl
                                           have q140 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨3, 0, 0⟩) rfl) q118 (Cash.L.refute _ _ q139)
                                           have q141 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 4) (@Cash.Proof.normAtom ℝ q5 (eps p)) q49
                                           have q142 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q123) rfl
                                           have q143 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 3) (@Cash.Proof.normAtom ℝ q5 u) q142
                                           have q144 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) q120 rfl
                                           have q145 := Cash.Proof.normMul _ _ _ _ _ q143 (@Cash.Proof.normAtom ℝ q5 q4) q144
                                           have q146 := @Cash.Proof.cLeaf ℝ q5 q112 (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
                                           have q147 := Cash.Proof.normSub _ _ _ _ _ q141 (Cash.Proof.normNeg _ _ _ q145 q146) (@Cash.Proof.aj ℝ _ q42 _)
                                           have q149 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q41) rfl
                                           have q150 := Cash.Proof.mLeaf _ _ _ (⟨0, 3, 0⟩) (⟨1, 0, 3⟩) (⟨0, 3, 3⟩) (@Cash.Proof.epsR ℝ q5 q112) rfl
                                           have q151 := Cash.Proof.mulL _ _ _ _ _ _ q149 q150 (@Cash.Proof.aj ℝ _ q45 _)
                                           have q153 := Cash.Proof.mLeaf _ _ _ (⟨0, 3, 3⟩) (⟨4, 0, 0⟩) (⟨0, 3, 0⟩) (@Cash.Proof.epsR ℝ q5 q112) rfl
                                           have q154 := Cash.Proof.mulL _ _ _ _ _ _ q60 q153 (@Cash.Proof.aj ℝ _ q42 _)
                                           have q156 := @Cash.Proof.cLeaf ℝ q5 q112 (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
                                           have q157 := Cash.Proof.left1 _ _ _ _ _ q156 (@Cash.Proof.azr ℝ q5 q42)
                                           have q158 := @Cash.Proof.cLeaf ℝ q5 q114 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q159 := @Cash.Proof.left1 ℝ _ q44 q115 (Cash.Proof.leaf ⟨1, 0, 0⟩ q114) Cash.Proof.z q44 q158 (@Cash.Proof.azr ℝ q5 q44)
                                           have q163 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨83333, 0, 967464⟩) (⟨83333, 0, 967464⟩) (@Cash.Proof.epsR ℝ q5 q43) rfl
                                           have q164 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨83333, 0, 967464⟩) (⟨0, 83333, 967464⟩) (@Cash.Proof.epsR ℝ q5 q114) (@Eq.refl Bool true)
                                           let q165 := Cash.Proof.leaf ⟨0, 83333, 967464⟩ q114
                                           have q166 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨83333, 0, 967464⟩ q43) q165
                                           let q169 := Cash.Proof.pre (Cash.L.Lg q124) 1 Cash.Proof.eps
                                           let q170 := Cash.Proof.leaf ⟨1, 0, 0⟩ q169
                                           let q171 := Cash.Proof.pre A 1 Cash.Proof.eps
                                           let q172 := Cash.Proof.leaf ⟨1, 0, 0⟩ q171
                                           let q173 := Cash.Proof.pre (Cash.L.Lg q172) 1 Cash.Proof.eps
                                           let q174 := Cash.Proof.leaf ⟨0, 1, 0⟩ q173
                                           let q175 := Cash.Proof.node q170 q174
                                           have q176 := Cash.Proof.left0 _ _ _ _ _ q129 (@Cash.Proof.azl ℝ q5 q172)
                                           let q178 := Cash.Proof.pre p.C 1 Cash.Proof.eps
                                           have q179 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨10000, 0, 0⟩ q178)
                                           have q180 := @Cash.Proof.cLeaf ℝ q5 q178 (⟨0, 10000, 0⟩) (⟨10000, 0, 0⟩) rfl
                                           have q181 := Cash.Proof.left0 _ _ _ _ _ q180 (@Cash.Proof.azl ℝ q5 q172)
                                           have q182 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10000, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q178) rfl
                                           let q184 := Cash.Proof.leaf ⟨1, 0, 0⟩ q178
                                           have q185 := Cash.Proof.left0 _ _ _ _ _ q125 (@Cash.Proof.azl ℝ q5 q184)
                                           have q186 := @Cash.Proof.cLeaf ℝ q5 q178 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q187 := Cash.Proof.both _ _ _ _ _ _ _ q128 q186 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q188 := @Cash.Proof.cLeaf ℝ q5 q178 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q189 := Cash.Proof.both _ _ _ _ _ _ _ q125 q188 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q190 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q184 _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) q128)
                                             (@Cash.Proof.ajs ℝ _ q184 _)) (@abs _ _ qi2 p)
                                           have q191 := Cash.L.negD _ _ 6 q187 (Cash.L.negD _ _ 5 q189 (Cash.L.packD _ _ q190))
                                           have q193 := fun (q183 : Cash.L.D q184 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q184) (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) q185
                                             (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q183 q127 q191 (@Cash.L.topD ℝ _ _) rfl
                                           have q194 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨10000, 0, 0⟩) rfl) q182 (Cash.L.refute _ _ q193)
                                           have q195 := @Cash.Proof.cLeaf ℝ q5 q171 (⟨0, 1, 9999⟩) (⟨1, 0, 9999⟩) rfl
                                           have q196 := Cash.Proof.both _ _ _ _ _ _ _ q188 q195 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q197 := @Cash.Proof.cLeaf ℝ q5 q171 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q198 := Cash.Proof.both _ _ _ _ _ _ _ q180 q197 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q199 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q178) rfl
                                           have q200 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 10000) (@Cash.Proof.normAtom ℝ q5 p.C) q199
                                           have q201 := @Cash.Proof.cLeaf ℝ q5 q178 (⟨10000, 0, 0⟩) (⟨0, 10000, 0⟩) rfl
                                           have q202 := @Cash.Proof.ajs ℝ q5 q172 (Cash.Proof.leaf ⟨0, 10000, 0⟩ q178)
                                           have q203 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 A) (Cash.Proof.normNeg _ _ _ q200 q201) q202
                                           have q204 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q203 (And.left (And.right (@bounds _ _ qi2 _ _ _ t)))
                                           have q205 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨1, 0, 9999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q178) rfl
                                           have q206 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 9999⟩) (⟨0, 1, 9999⟩) (@Cash.Proof.epsR ℝ q5 q171) rfl
                                           have q207 := @Cash.Proof.aj ℝ q5 q184 (Cash.Proof.leaf ⟨0, 1, 9999⟩ q171)
                                           have q208 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 9999⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q205 q206 q207) (Cash.L.negD _ _ 5 q198 (Cash.L.packD _ _ q204))
                                           have q209 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10000, 0, 0⟩) (⟨0, 10000, 0⟩) (@Cash.Proof.epsR ℝ q5 q178) rfl
                                           have q210 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9999⟩) (⟨10000, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q171) rfl
                                           have q211 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 10000, 0⟩ q178) q172
                                           have q212 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q5 (⟨10000, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q209 q210 q211) (Cash.L.negD _ _ _ q196 q208)
                                           let q213 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨10000, 0, 0⟩ q178)) 1 Cash.Proof.eps
                                           have q214 := @Cash.Proof.cLeaf ℝ q5 q213 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           let q215 := Cash.Proof.leaf ⟨1, 0, 0⟩ q173
                                           have q216 := Cash.Proof.left0 _ _ _ _ _ q214 (@Cash.Proof.azl ℝ q5 q215)
                                           have q217 := @Cash.Proof.cLeaf ℝ q5 q213 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q218 := @Cash.Proof.cLeaf ℝ q5 q173 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q219 := Cash.Proof.both _ _ _ _ _ _ _ q217 q218 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           let q220 := Cash.Proof.leaf ⟨1, 0, 0⟩ q213
                                           let q221 := Cash.Proof.node q220 q174
                                           have q223 := fun (q177 : Cash.L.D q172 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q172) q179 q181 q216 _ _ _ 7 q177 q194 q212 (Cash.L.negD _ _ _ q219
                                             (@Cash.L.topD ℝ q5 q221)) (@Eq.refl Bool true)
                                           have q224 := @Cash.Proof.cLeaf ℝ q5 q171 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q225 := Cash.Proof.both _ _ _ _ _ _ _ q131 q224 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q226 := And.left (And.right (And.right (@bounds _ _ qi2 _ _ _ t)))
                                           have q227 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ u A q124 _ _ (@Cash.Proof.normAtom ℝ q5 u) (@Cash.Proof.normNeg ℝ _ A q172 _ (@Cash.Proof.normAtom ℝ q5 A) q197)
                                             (@Cash.Proof.aj ℝ _ q124 _)) q226
                                           have q228 := @Cash.Proof.cLeaf ℝ q5 q169 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q229 := Cash.Proof.left0 _ _ _ _ _ q228 (@Cash.Proof.azl ℝ q5 q215)
                                           have q230 := @Cash.Proof.cLeaf ℝ q5 q169 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q231 := Cash.Proof.both _ _ _ _ _ _ _ q230 q218 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q233 := fun (q168 : Cash.L.D q175 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q172)
                                             (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q124) q176 q229 _ _ 6 1 (Cash.L.refute _ _ q223) (@Cash.L.topD ℝ q5 q124) (Cash.L.negD _ _ 5 q225 (Cash.L.packD _ _ q227))
                                             (Cash.L.negD _ _ _ q231 q168) (@Eq.refl Bool true)
                                           have q234 := @Cash.L.unpackD ℝ q5 q175 Cash.Proof.Kind.ge (Cash.L.refute _ _ q233)
                                           have q235 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨83333, 0, 967464⟩) (⟨83333, 0, 967464⟩) (@Cash.Proof.epsR ℝ q5 q169) rfl
                                           have q236 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨83333, 0, 967464⟩) (⟨0, 83333, 967464⟩) (@Cash.Proof.epsR ℝ q5 q173) rfl
                                           have q237 := Cash.Proof.mulL _ _ _ _ _ _ q235 q236 (@Cash.Proof.aj ℝ _ _ _)
                                           have q238 := Cash.Proof.hmul _ _ _ _ _ q234 (@Cash.Proof.hpos ℝ q5 (⟨83333, 0, 967464⟩) rfl) q237
                                           let q240 := Cash.Proof.pre (log q4) 1 Cash.Proof.eps
                                           have q241 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q5 (⟨20, 0, 0⟩) rfl) q87 (Cash.L.packD _ _ q63)
                                           have q242 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 20) (@Cash.Proof.normAtom ℝ q5 (eps p)) q80
                                           have q243 := @Cash.Proof.cLeaf ℝ q5 q41 (⟨20, 0, 0⟩) (⟨0, 20, 0⟩) rfl
                                           have q244 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q4) (Cash.Proof.normNeg _ _ _ q242 q243) (@Cash.Proof.ajs ℝ _ _ _)
                                           have q245 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q244 (@tiny _ _ qi2 _ _ _ t)
                                           have q246 := @Cash.Proof.cLeaf ℝ q5 q41 (⟨0, 20, 0⟩) (⟨20, 0, 0⟩) rfl
                                           have q247 := @Cash.Proof.cLeaf ℝ q5 q111 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q248 := Cash.Proof.both _ _ _ _ _ _ _ q246 q247 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q249 := Cash.Proof.mLeaf _ _ _ (⟨20, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q41) rfl
                                           have q250 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 19⟩) (⟨0, 1, 19⟩) (@Cash.Proof.epsR ℝ q5 q111) rfl
                                           have q251 := Cash.Proof.mulL _ _ _ _ _ _ q249 q250 (@Cash.Proof.aj ℝ _ q45 _)
                                           have q252 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 19⟩) rfl) q251 (Cash.L.negD _ _ 5 q248 (Cash.L.packD _ _ q245))
                                           have q253 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 19⟩) (⟨20, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q111) rfl
                                           have q254 := Cash.Proof.mulL _ _ _ _ _ _ q87 q253 (@Cash.Proof.aj ℝ _ q76 _)
                                           have q255 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨20, 0, 0⟩) rfl) q254 q252
                                           have q256 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q5 q4) (@Cash.Proof.normAtom ℝ q5 (log q4))
                                           have q257 := @Cash.Proof.cLeaf ℝ q5 q111 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q258 := Cash.Proof.left1 _ _ _ _ _ q257 (@Cash.Proof.azr ℝ q5 q76)
                                           have q259 := @Cash.Proof.cLeaf ℝ q5 q240 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q260 := Cash.Proof.left1 _ _ _ _ _ q259 (@Cash.Proof.azr ℝ q5 q78)
                                           have q261 := @Cash.L.topD ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q111)
                                           have q263 := fun (q239 : Cash.L.D (Cash.Proof.node q78 (Cash.Proof.leaf ⟨0, 1, 0⟩ q240)) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                                             (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q76) q256 q258 q260 _ _ _ _ q241 q261 q255 q239 (@Eq.refl Bool true)
                                           have q264 := @Cash.Proof.cLeaf ℝ q5 q77 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q265 := Cash.Proof.both _ _ _ _ _ _ _ q264 q259 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           let q266 := Cash.Proof.leaf ⟨1, 0, 0⟩ q240
                                           have q267 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q77) q266) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q265 (Cash.L.refute _ _ q263))
                                           have q268 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨83333, 0, 967464⟩) (⟨0, 83333, 967464⟩) (@Cash.Proof.epsR ℝ q5 q77) rfl
                                           have q269 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨83333, 0, 967464⟩) (⟨83333, 0, 967464⟩) (@Cash.Proof.epsR ℝ q5 q240) rfl
                                           have q270 := Cash.Proof.mulL _ _ _ _ _ _ q268 q269 (@Cash.Proof.aj ℝ _ _ _)
                                           have q271 := Cash.Proof.hmul _ _ _ _ _ q267 (@Cash.Proof.hpos ℝ q5 (⟨83333, 0, 967464⟩) rfl) q270
                                           let q273 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ q123)) 1 Cash.Proof.eps
                                           let q274 := Cash.Proof.leaf ⟨1, 0, 0⟩ q273
                                           let q275 := Cash.Proof.node q274 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q169) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                             ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                           have q276 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)
                                           have q277 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨3, 0, 0⟩ q123)
                                           have q278 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q170
                                           have q279 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q280 := Cash.Proof.both _ _ _ _ _ _ _ q228 q279 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q281 := Cash.Proof.left1 _ _ _ _ _ q280 (@Cash.Proof.azr ℝ q5 q274)
                                           have q282 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q276 (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q124) q277 q142 q278 q281
                                           have q283 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q123) rfl
                                           have q284 := @Cash.L.weaken ℝ _ q124 1 3 rfl (Cash.L.refute _ _ q136)
                                           have q285 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨3, 0, 0⟩) rfl) q283 q284
                                           have q286 := fun (q272 : Cash.L.D q275 3) => Cash.L.orClash _ _ _ _ q282 q285 q272
                                           have q287 := @Cash.L.unpackD ℝ q5 q275 Cash.Proof.Kind.eq (Cash.L.refute _ _ q286)
                                           have q288 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨83333, 0, 967464⟩) (⟨83333, 0, 967464⟩) (@Cash.Proof.epsR ℝ q5 q273) (@Eq.refl Bool true)
                                           have q289 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨83333, 0, 967464⟩) (⟨0, 83333, 967464⟩) (@Cash.Proof.epsR ℝ q5 q169) rfl
                                           have q290 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                           have q291 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨83333, 0, 967464⟩) (⟨0, 83333, 967464⟩) q290 rfl
                                           have q292 := Cash.Proof.mulL _ _ _ _ _ _ q289 q291 (@Cash.Proof.aj ℝ _ _ _)
                                           let q293 := Cash.Proof.leaf ⟨83333, 0, 967464⟩ q273
                                           have q294 := @Cash.Proof.aj ℝ q5 q293 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 83333, 967464⟩ q169) (Cash.Proof.leaf ⟨0, 83333, 967464⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                             ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                           have q295 := Cash.Proof.heqMul _ _ _ q287 (Cash.Proof.mulL _ _ _ _ _ _ q288 q292 q294)
                                           have q296 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q271 q295 (@Cash.Proof.both ℝ _ _ _ q293 _ _ _ _ (@Cash.Proof.aj ℝ _ _ q293) (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                           have q297 := @Cash.Proof.cLeaf ℝ q5 q169 (⟨83333, 0, 967464⟩) (⟨0, 83333, 967464⟩) rfl
                                           have q298 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨0, 83333, 967464⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                           let q299 := Cash.Proof.leaf ⟨0, 83333, 967464⟩ q173
                                           let q300 := Cash.Proof.leaf ⟨83333, 0, 967464⟩ q240
                                           let q301 := Cash.Proof.node q299 q300
                                           have q302 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 83333, 967464⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q301
                                           have q303 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q297 q298) (@Cash.Proof.aj ℝ q5 q299 q300) q302
                                           have q304 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 83333, 967464⟩ q77) q293) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 83333, 967464⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                             ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q301)
                                           have q305 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q238 q296 (Cash.Proof.right1 _ _ _ _ _ q303 q304)
                                           have q307 := @Cash.Proof.cLeaf ℝ q5 q43 (⟨0, 83333, 967464⟩) (⟨83333, 0, 967464⟩) rfl
                                           have q308 := @Cash.Proof.cLeaf ℝ q5 q77 (⟨83333, 0, 967464⟩) (⟨0, 83333, 967464⟩) rfl
                                           have q309 := @Cash.Proof.both ℝ _ q72 q97 (Cash.Proof.leaf ⟨83333, 0, 967464⟩ q43) (Cash.Proof.leaf ⟨0, 83333, 967464⟩ q77) Cash.Proof.z Cash.Proof.z Cash.Proof.z q307 q308
                                             (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q310 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨5378358032896939704936927, 0, 75583203124999999⟩ Cash.Proof.eps)
                                           have q311 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 310373214260419332, 3023328124⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q293
                                           let q312 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 310373214260419332, 3023328124⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q293
                                           have q313 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨5378358032896939704936927, 0, 75583203124999999⟩ Cash.Proof.eps) q312
                                           have q314 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q309 q310) q311 q313
                                           have q315 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 83333, 967464⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 83333, 967464⟩
                                             (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                           let q316 := Cash.Proof.node q301 q165
                                           have q317 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 83333, 967464⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                             ⟨0, 83333, 967464⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q316
                                           have q318 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨5378358032896939704936927, 0, 75583203124999999⟩ Cash.Proof.eps) q312) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf
                                             ⟨0, 83333, 967464⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 83333, 967464⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                             ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q316)
                                           have q319 := Cash.Proof.both _ _ _ _ _ _ _ q314 (Cash.Proof.right0 _ _ _ _ _ q315 q317) q318
                                           let q322 := Cash.Proof.pre (Cash.L.Lg q184) 1 Cash.Proof.eps
                                           let q323 := Cash.Proof.leaf ⟨1, 0, 0⟩ q322
                                           have q325 := fun (q321 : Cash.L.D q323 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q184) (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) q185
                                             (@Cash.Proof.azr ℝ q5 q323) _ 1 5 _ (@Cash.L.topD ℝ q5 q184) q127 q191 q321 rfl
                                           have q326 := @Cash.L.unpackD ℝ q5 q323 Cash.Proof.Kind.ge (Cash.L.refute _ _ q325)
                                           have q327 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨83333, 0, 967464⟩) (⟨83333, 0, 967464⟩) (@Cash.Proof.epsR ℝ q5 q322) rfl
                                           have q328 := Cash.Proof.hmul _ _ _ _ _ q326 (@Cash.Proof.hpos ℝ q5 (⟨83333, 0, 967464⟩) rfl) q327
                                           have q329 := @Cash.Proof.hpos ℝ q5 (⟨50000000, 0, 34657358⟩) rfl
                                           have q330 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                           have q331 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                           have q332 := Cash.L.log2Lower _ _ q6 (Cash.Proof.left0 _ _ _ _ _ q330 q331)
                                           have q333 := Cash.Proof.both _ _ _ _ _ _ _ q330 q23 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q334 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                           have q335 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q17 rfl
                                           have q336 := Cash.Proof.mulL _ _ _ _ _ _ q334 q335 (@Cash.Proof.aj ℝ _ _ _)
                                           have q337 := Cash.L.posScaleD _ _ _ 2 q329 q336 (Cash.L.negD _ _ 1 q333 (Cash.L.packD _ _ q332))
                                           have q338 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                           have q339 := Cash.Proof.both _ _ _ _ _ _ _ q128 q338 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q340 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                             ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q339 q337)
                                           have q341 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨5378358032896939704936927, 0, 75583203124999999⟩) (⟨0, 5378358032896939704936927, 75583203124999999⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                           have q342 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨5378358032896939704936927, 0, 75583203124999999⟩) (⟨310373218738158306, 0, 3023328124⟩) q17 rfl
                                           have q343 := Cash.Proof.mulL _ _ _ _ _ _ q341 q342 (@Cash.Proof.aj ℝ _ _ _)
                                           have q344 := Cash.Proof.mLeaf _ _ _ (⟨198120, 0, 0⟩) (⟨1, 0, 0⟩) (⟨198120, 0, 0⟩) q8 rfl
                                           have q345 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                           have q346 := Cash.Proof.mLeaf _ _ _ (⟨125000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨125000, 0, 0⟩) q345 rfl
                                           have q347 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 198120, 0⟩) (⟨198120, 0, 0⟩) rfl
                                           have q348 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨125000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                           have q349 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q6 q276 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨3, 0, 0⟩) rfl) q344 q346 (Cash.Proof.left0 _ _ _ _ _ q347 q348)
                                             (@Eq.refl Bool true)
                                           have q350 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨125000, 0, 0⟩) (⟨0, 125000, 0⟩) rfl
                                           have q351 := Cash.Proof.both _ _ _ _ _ _ _ q347 q350 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q352 := Cash.Proof.mLeaf _ _ _ (⟨198120, 0, 0⟩) (⟨1, 0, 198119⟩) (⟨1, 0, 0⟩) q17 rfl
                                           have q353 := Cash.Proof.mLeaf _ _ _ (⟨0, 125000, 0⟩) (⟨1, 0, 198119⟩) (⟨0, 3125, 4952⟩) q290 rfl
                                           have q354 := Cash.Proof.mulL _ _ _ _ _ _ q352 q353 (@Cash.Proof.aj ℝ _ _ _)
                                           have q355 := Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 198119⟩) rfl) q354 (Cash.L.negD _ _ 1 q351 (Cash.L.packD _ _ q349))
                                           have q356 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 3125, 4952⟩) (⟨3125, 0, 4952⟩) rfl
                                           have q357 := Cash.Proof.both _ _ _ _ _ _ _ q23 q356 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q358 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                             ⟨3125, 0, 4952⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q357 q355)
                                           have q359 := @Cash.Proof.hpos ℝ q5 (⟨412748349, 0, 3023328124⟩) rfl
                                           have q360 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨412748349, 0, 3023328124⟩) (⟨0, 412748349, 3023328124⟩) q17 rfl
                                           have q361 := Cash.Proof.mLeaf _ _ _ (⟨3125, 0, 4952⟩) (⟨412748349, 0, 3023328124⟩) (⟨83333, 0, 967464⟩) q290 rfl
                                           have q362 := Cash.Proof.mulL _ _ _ _ _ _ q360 q361 (@Cash.Proof.aj ℝ _ _ _)
                                           have q363 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨310373218738158306, 0, 3023328124⟩) (⟨0, 412748349, 3023328124⟩)
                                             (⟨310373218325409957, 0, 3023328124⟩) rfl
                                           have q364 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 5378358032896939704936927, 75583203124999999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨310373218325409957, 0, 3023328124⟩ (Cash.Proof.pre (Cash.L.Lg
                                             (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                           have q365 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 5378358032896939704936927, 75583203124999999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨310373218325409957, 0, 3023328124⟩
                                             (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨83333, 0, 967464⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                             ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                           have q366 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q363 q364) q365
                                           have q367 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q340 q36 q343) (Cash.Proof.hmul _ _ _ _ _ q358 q359 q362) q366
                                           have q368 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q328 q367 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _)
                                             (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                           let q370 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 3⟩ q322))
                                             (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 3⟩ q213))
                                           have q371 := Cash.Proof.mLeaf _ _ _ (⟨625, 0, 0⟩) (⟨16, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                           have q372 := Cash.Proof.mLeaf _ _ _ (⟨25, 0, 0⟩) (⟨25, 0, 0⟩) (⟨625, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                           have q373 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                                           have q374 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (⟨25, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                           have q375 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                           have q376 := Cash.L.assemble _ _ _ _ _ _ q7 q7 (@Cash.Proof.hpos ℝ q5 (⟨5, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨5, 0, 0⟩) rfl) q374 q375
                                           have q377 := Cash.L.assemble _ _ _ _ _ _ q376 q376 (@Cash.Proof.hpos ℝ q5 (⟨25, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨25, 0, 0⟩) rfl) q372 q373
                                           have q378 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                           have q379 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                                           have q380 := Cash.L.assemble _ _ _ _ _ _ q52 q52 (@Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl) q378 q379
                                           have q381 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre
                                             (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                           have q382 := Cash.L.assemble _ _ _ _ _ _ q377 q380 (@Cash.Proof.hpos ℝ q5 (⟨625, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨16, 0, 0⟩) rfl) q371 q381
                                           have q383 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q323
                                           have q384 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q323) (Cash.Proof.leaf
                                             ⟨4, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                           have q385 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                           have q386 := @Cash.Proof.cLeaf ℝ q5 q322 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q387 := Cash.Proof.both _ _ _ _ _ _ _ q385 q386 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q388 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                           have q389 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q220 (Cash.Proof.leaf ⟨4, 0, 0⟩
                                             (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) Cash.Proof.z q220 q388 (@Cash.Proof.azl ℝ q5 q220)
                                           have q390 := Cash.Proof.both _ _ _ _ _ _ _ q387 q389 (@Cash.Proof.azl ℝ q5 q220)
                                           have q391 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q382 (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q184) q179 q199 (Cash.Proof.left0 _ _ _ _ _ q383 q384) q390
                                           have q392 := @Cash.L.weaken ℝ _ q184 1 3 rfl (Cash.L.refute _ _ q193)
                                           have q393 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨10000, 0, 0⟩) rfl) q182 q392
                                           have q394 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) q17 rfl
                                           have q395 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 3⟩) (⟨4, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q322) rfl
                                           have q396 := Cash.Proof.mulL _ _ _ _ _ _ q394 q395 (@Cash.Proof.aj ℝ _ _ _)
                                           have q397 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) q19 rfl
                                           have q398 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 3⟩) (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q213) rfl
                                           have q399 := Cash.Proof.mulL _ _ _ _ _ _ q397 q398 (@Cash.Proof.aj ℝ _ _ q220)
                                           have q400 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                             ⟨0, 1, 0⟩ q322)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q220)
                                           have q401 := @Cash.Proof.cLeaf ℝ q5 q322 (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) rfl
                                           have q402 := Cash.Proof.both _ _ _ _ _ _ _ q23 q401 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q403 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q404 := @Cash.Proof.cLeaf ℝ q5 q213 (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) rfl
                                           have q405 := Cash.Proof.both _ _ _ _ _ _ _ q403 q404 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q406 := Cash.Proof.both _ _ _ _ _ _ _ q402 q405 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q408 := fun (q369 : Cash.L.D q370 3) => have q407 := (Cash.L.posScaleD _ _ _ 3 (@Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q396 q399 q400)
                                             (Cash.L.negD _ _ _ q406 q369) :); (Cash.L.orClash _ _ _ _ q391 q393 q407 :)
                                           have q409 := @Cash.L.unpackD ℝ q5 q370 Cash.Proof.Kind.eq (Cash.L.refute _ _ q408)
                                           have q410 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 333332, 967464⟩) (⟨0, 333332, 967464⟩) q17 rfl
                                           have q411 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 3⟩) (⟨0, 333332, 967464⟩) (⟨0, 83333, 967464⟩) (@Cash.Proof.epsR ℝ q5 q322) rfl
                                           have q412 := Cash.Proof.mulL _ _ _ _ _ _ q410 q411 (@Cash.Proof.aj ℝ _ _ _)
                                           have q413 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 333332, 967464⟩) (⟨0, 333332, 967464⟩) q19 rfl
                                           have q414 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 3⟩) (⟨0, 333332, 967464⟩) (⟨83333, 0, 967464⟩) (@Cash.Proof.epsR ℝ q5 q213) rfl
                                           have q415 := Cash.Proof.mulL _ _ _ _ _ _ q413 q414 (@Cash.Proof.aj ℝ _ _ _)
                                           let q416 := Cash.Proof.leaf ⟨0, 83333, 967464⟩ q322
                                           let q417 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 333332, 967464⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q416
                                           have q418 := @Cash.Proof.aj ℝ q5 q417 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 333332, 967464⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                             (Cash.Proof.leaf ⟨83333, 0, 967464⟩ q213))
                                           have q419 := Cash.Proof.heqMul _ _ _ q409 (Cash.Proof.mulL _ _ _ _ _ _ q412 q415 q418)
                                           have q422 := fun (q420 : Cash.L.D q221 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q172) q179 q181 q216 _ _ _ 2 (@Cash.L.topD ℝ q5 q172) q194 q212
                                             (@Cash.L.negD ℝ _ q221 _ 1 q219 q420) rfl
                                           have q423 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q213) q215) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q219 (Cash.L.refute _ _ q422))
                                           have q424 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨83333, 0, 967464⟩) (⟨0, 83333, 967464⟩) (@Cash.Proof.epsR ℝ q5 q213) rfl
                                           have q425 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨83333, 0, 967464⟩) (⟨83333, 0, 967464⟩) (@Cash.Proof.epsR ℝ q5 q173) rfl
                                           have q426 := Cash.Proof.mulL _ _ _ _ _ _ q424 q425 (@Cash.Proof.aj ℝ _ _ _)
                                           have q427 := Cash.Proof.hmul _ _ _ _ _ q423 (@Cash.Proof.hpos ℝ q5 (⟨83333, 0, 967464⟩) rfl) q426
                                           have q428 := @Cash.Proof.cLeaf ℝ q5 q213 (⟨83333, 0, 967464⟩) (⟨0, 83333, 967464⟩) rfl
                                           let q429 := Cash.Proof.leaf ⟨83333, 0, 967464⟩ q173
                                           have q430 := Cash.Proof.right0 _ _ _ _ _ q428 (@Cash.Proof.azl ℝ q5 q429)
                                           have q431 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 333332, 967464⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q429
                                           have q432 := @Cash.Proof.aj ℝ q5 q417 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 333332, 967464⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q429)
                                           have q433 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q430 q431) q432
                                           have q434 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q419 q427 q433
                                           let q436 := Cash.Proof.node q274 (Cash.Proof.node q266 q115)
                                           have q437 := @Cash.Proof.cLeaf ℝ q5 q273 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q438 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q114)
                                           have q439 := Cash.Proof.both _ _ _ _ _ _ _ q437 (Cash.Proof.left0 _ _ _ _ _ q259 q438) q438
                                           have q440 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q277 q256 (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q113) q144 (@Cash.Proof.aj ℝ q5 q274 q266) q439
                                           have q441 := @Cash.Proof.cLeaf ℝ q5 q273 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q442 := @Cash.Proof.cLeaf ℝ q5 q240 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q443 := Cash.Proof.both _ _ _ _ _ _ _ q442 q158 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q444 := Cash.Proof.both _ _ _ _ _ _ _ q441 q443 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q446 := fun (q435 : Cash.L.D q436 3) => Cash.L.orClash _ _ _ _ q440 (@Cash.L.posScaleD ℝ _ _ q113 _ 3 (@Cash.Proof.hpos ℝ q5 (⟨3, 0, 0⟩) rfl) q118 (@Cash.L.weaken ℝ _ _ 1 3
                                             (@Eq.refl Bool true) (Cash.L.refute _ _ q139))) (Cash.L.negD _ _ _ q444 q435)
                                           have q447 := @Cash.L.unpackD ℝ q5 q436 Cash.Proof.Kind.eq (Cash.L.refute _ _ q446)
                                           have q448 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 83333, 967464⟩) (⟨0, 83333, 967464⟩) (@Cash.Proof.epsR ℝ q5 q273) rfl
                                           have q449 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 83333, 967464⟩) (⟨0, 83333, 967464⟩) (@Cash.Proof.epsR ℝ q5 q240) rfl
                                           have q450 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 83333, 967464⟩) (⟨83333, 0, 967464⟩) (@Cash.Proof.epsR ℝ q5 q114) rfl
                                           let q451 := Cash.Proof.leaf ⟨0, 83333, 967464⟩ q240
                                           let q452 := Cash.Proof.leaf ⟨83333, 0, 967464⟩ q114
                                           have q453 := Cash.Proof.mulL _ _ _ _ _ _ q449 q450 (@Cash.Proof.aj ℝ q5 q451 q452)
                                           let q454 := Cash.Proof.leaf ⟨0, 83333, 967464⟩ q273
                                           have q455 := @Cash.Proof.aj ℝ q5 q454 (Cash.Proof.node q451 q452)
                                           have q456 := Cash.Proof.heqMul _ _ _ q447 (Cash.Proof.mulL _ _ _ _ _ _ q448 q453 q455)
                                           let q457 := Cash.Proof.node q416 q454
                                           have q458 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 333332, 967464⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q457
                                           have q459 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q416 q454) q458
                                           let q460 := Cash.Proof.node q429 q451
                                           have q461 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q429 q451) (@Cash.Proof.aj ℝ q5 q460 q452)
                                           let q462 := Cash.Proof.node q460 q452
                                           have q463 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 333332, 967464⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q462
                                           have q464 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 333332, 967464⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q457)
                                             (Cash.Proof.node (Cash.Proof.leaf ⟨0, 333332, 967464⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q462)
                                           have q465 := Cash.Proof.both _ _ _ _ _ _ _ q459 (Cash.Proof.left1 _ _ _ _ _ q461 q463) q464
                                           have q466 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q434 q456 q465
                                           have q467 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨310373218325409957, 0, 3023328124⟩) (⟨0, 333332, 967464⟩)
                                             (⟨310373217283747457, 0, 3023328124⟩) rfl
                                           have q468 := @Cash.Proof.cLeaf ℝ q5 q322 (⟨83333, 0, 967464⟩) (⟨0, 83333, 967464⟩) rfl
                                           have q469 := @Cash.Proof.right0 ℝ _ q416 q454 (Cash.Proof.leaf ⟨83333, 0, 967464⟩ q322) Cash.Proof.z q454 q468 (@Cash.Proof.azl ℝ q5 q454)
                                           have q470 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨310373217283747457, 0, 3023328124⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q454
                                           let q471 := Cash.Proof.node (Cash.Proof.leaf ⟨310373217283747457, 0, 3023328124⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q454
                                           have q472 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 5378358032896939704936927, 75583203124999999⟩ Cash.Proof.eps) q471
                                           have q473 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q467 q469 q470) q472
                                           have q474 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨83333, 0, 967464⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 333332, 967464⟩
                                             (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                           have q475 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 333332, 967464⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                             ⟨83333, 0, 967464⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q462
                                           have q476 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 5378358032896939704936927, 75583203124999999⟩ Cash.Proof.eps) q471) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf
                                             ⟨0, 333332, 967464⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨83333, 0, 967464⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                             ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q462)
                                           have q477 := Cash.Proof.both _ _ _ _ _ _ _ q473 (Cash.Proof.right0 _ _ _ _ _ q474 q475) q476
                                           have q478 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q368 q466 q477
                                           have q479 := @Cash.Proof.cLeaf ℝ q5 q173 (⟨0, 83333, 967464⟩) (⟨83333, 0, 967464⟩) rfl
                                           have q480 := @Cash.Proof.cLeaf ℝ q5 q240 (⟨83333, 0, 967464⟩) (⟨0, 83333, 967464⟩) rfl
                                           have q481 := Cash.Proof.both _ _ _ _ _ _ _ q479 q480 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q482 := @Cash.Proof.cLeaf ℝ q5 q114 (⟨0, 83333, 967464⟩) (⟨83333, 0, 967464⟩) rfl
                                           have q483 := @Cash.Proof.both ℝ _ q301 q165 q460 q452 Cash.Proof.z Cash.Proof.z Cash.Proof.z q481 q482 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q484 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 83333, 967464⟩) (⟨0, 333332, 967464⟩) (⟨0, 83333, 193492⟩) rfl
                                           have q485 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 83333, 967464⟩) (⟨83333, 0, 967464⟩) rfl
                                           have q486 := Cash.Proof.both _ _ _ _ _ _ _ q484 q485 (@Cash.Proof.azr ℝ _ _)
                                           have q487 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨0, 83333, 193492⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                           have q488 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨5378358032896939704936927, 0, 75583203124999999⟩) (⟨0, 5378358032896939704936927, 75583203124999999⟩) rfl
                                           have q489 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 310373214260419332, 3023328124⟩)
                                             (⟨310373217283747457, 0, 3023328124⟩) (⟨1, 0, 0⟩) rfl
                                           have q490 := @Cash.Proof.cLeaf ℝ q5 q273 (⟨83333, 0, 967464⟩) (⟨0, 83333, 967464⟩) rfl
                                           have q491 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                           have q492 := Cash.Proof.both _ _ _ _ _ _ _ q488 (Cash.Proof.both _ _ _ _ _ _ _ q489 q490 q491) q331
                                           have q493 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 83333, 193492⟩
                                             (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                           have q494 := Cash.Proof.both _ _ _ _ _ _ _ q492 (Cash.Proof.both _ _ _ _ _ _ _ q486 q483 q487) q493
                                           have q497 := fun (q1 : ¬4 * eps p ≤ 3 * u * q4) => have q148 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q147 (Cash.Proof.negLE _ _ _ q1) :); have q152 := (Cash.L.posScaleD _ _ _ 1
                                             (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 3⟩) rfl) q151 (Cash.L.packD _ _ q148) :); have q155 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl) q154 q152 :); have q161 := (fun
                                             (q110 : Cash.L.D q116 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q42)
                                             (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q113) q157 q159 _ _ _ _ q117 q140 q155 q110 (@Eq.refl Bool true) :); have q162 := (@Cash.L.unpackD ℝ q5 q116 Cash.Proof.Kind.gt
                                             (Cash.L.refute _ _ q161) :); have q167 := (Cash.Proof.hmul _ _ _ _ _ q162 (@Cash.Proof.hpos ℝ q5 (⟨83333, 0, 967464⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q163 q164 q166) :);
                                             have q306 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q167 q305 (@Cash.Proof.both ℝ _ _ q165 _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ q293 _ _ _ (@Cash.Proof.aj ℝ _ _ _)
                                             (@Cash.Proof.aj ℝ _ _ q293)) (@Cash.Proof.right1 ℝ _ _ q301 q165 _ _ (@Cash.Proof.ajs ℝ _ q165 q301) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
                                             have q320 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q109 q306 q319 :); have q495 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q320 q478 q494 :);
                                             have q496 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q26 q495 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q28 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
                                             (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q496 :)
                                           exact Classical.byContradiction q497)
  have x : Δ + p.eps ≤ 3*u * (max 0 d + exp (-u) + (p.t.L:ℝ)⁻¹) := by (set_option backward.isDefEq.respectTransparency false in
                                                                       rename_i qi1 qi2
                                                                       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                                                                       have q5 := fun (q1 : ¬Δ + eps p ≤ 3 * u * (max 0 d + rexp (-u) + (Nat.cast p.t.L)⁻¹)) =>
                                                                         have q3 : ((3 * u * (max 0 d + rexp (-u) + (Nat.cast p.t.L)⁻¹)) : ℝ) < (Δ + eps p) := ((not_le.mp q1) :);
                                                                         (lt_irrefl _ (by linear_combination i + q3 + j + b : (0 : ℝ) < 0) :)
                                                                       exact Classical.byContradiction q5)
  apply (mul_le_mul_of_nonneg_left x (by (set_option backward.isDefEq.respectTransparency false in
                                          rename_i qi1 qi2
                                          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 498)
                                          let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                          let q4 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre p.C 1 Cash.Proof.eps)
                                          have q5 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q6 := Cash.Proof.left0 _ _ _ _ _ q5 (@Cash.Proof.azl ℝ q3 q4)
                                          have q8 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre u 2 Cash.Proof.eps)
                                          have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL p.C _ _ _ 1 q8) rfl
                                          have q10 := Cash.Proof.preB u _ _ _ 1 1 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                          have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q10 rfl
                                          let q12 := Cash.Proof.pre p.C 1 (Cash.Proof.pre u 2 Cash.Proof.eps)
                                          have q13 := Cash.Proof.mLeaf _ _ _ (⟨500, 0, 0⟩) (⟨1, 0, 499⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q12) rfl
                                          have q14 := @Cash.Proof.cLeaf ℝ q3 q12 (⟨0, 500, 0⟩) (⟨500, 0, 0⟩) rfl
                                          have q15 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q3 u)
                                          have q16 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 p.C) (Cash.Proof.powDouble _ _ _ _ q15 q11) q9
                                          have q17 := Cash.Proof.mLeaf _ _ _ (⟨500, 0, 0⟩) (⟨1, 0, 0⟩) (⟨500, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q12) rfl
                                          have q18 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 500) q16 q17
                                          have q19 := @Cash.Proof.cLeaf ℝ q3 q12 (⟨500, 0, 0⟩) (⟨0, 500, 0⟩) rfl
                                          have q20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) (Cash.Proof.normNeg _ _ _ q18 q19) (@Cash.Proof.azl ℝ _ _)
                                          have q25 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl)
                                          have q26 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q27 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre p.C 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q28 := Cash.Proof.both _ _ _ _ _ _ _ q26 q27 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                          have q29 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre p.C 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q30 := Cash.Proof.both _ _ _ _ _ _ _ q5 q29 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                          have q31 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q4 _ _ (@Cash.Proof.normAtom ℝ q3 p.C) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) q26)
                                            (@Cash.Proof.ajs ℝ _ q4 _)) (@abs _ _ qi2 p)
                                          have q32 := Cash.L.negD _ _ 6 q28 (Cash.L.negD _ _ 5 q30 (Cash.L.packD _ _ q31))
                                          have q34 := fun (q1 : (¬0 ≤ 500 * (p.C * u ^ 2) :)) => have q21 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q20 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q22 := (Cash.L.posScaleD _ _ _ 2
                                            (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 499⟩) rfl) q13 (Cash.L.negD _ _ 1 q14 (Cash.L.packD _ _ q21)) :); have q24 := (fun (q7 : Cash.L.D q4 5) => Cash.L.Product.conflict _ _ _ q9 _ 5 _ q7
                                            (Cash.L.packD _ _ (Cash.Proof.hsq _ _ q11)) q22 rfl :); (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q4) (@Cash.L.linkOne ℝ q3 Cash.L.Rules.realLaw) q6
                                                                                                       (@Cash.Proof.azr ℝ _ _) _ 1 5 _ (Cash.L.refute _ _ q24) q25 q32 (@Cash.L.topD ℝ _ _) rfl :)
                                          exact Classical.byContradiction q34))).trans
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by (set_option backward.isDefEq.respectTransparency false in
                                        rename_i qi1 qi2
                                        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 498)
                                        have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                                        let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                        have q5 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)
                                        have q6 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                        have q7 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                        have q8 := Cash.Proof.mLeaf _ _ _ (⟨125000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨125000, 0, 0⟩) q7 rfl
                                        have q9 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                        have q10 := Cash.Proof.mLeaf _ _ _ (⟨198121, 0, 0⟩) (⟨1, 0, 0⟩) (⟨198121, 0, 0⟩) q9 rfl
                                        have q11 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 125000, 0⟩) (⟨125000, 0, 0⟩) rfl
                                        have q12 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨198121, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        have q13 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q5 q6 (@Cash.Proof.hpos ℝ q4 (⟨3, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q8 q10 (Cash.Proof.left1 _ _ _ _ _ q11 q12) (@Eq.refl Bool true)
                                        have q14 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                        have q15 := Cash.Proof.mLeaf _ _ _ (⟨198121, 0, 0⟩) (⟨1, 0, 198120⟩) (⟨1, 0, 0⟩) q14 rfl
                                        have q16 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                        have q17 := Cash.Proof.mLeaf _ _ _ (⟨0, 125000, 0⟩) (⟨1, 0, 198120⟩) (⟨0, 125000, 198120⟩) q16 rfl
                                        have q18 := Cash.Proof.mulL _ _ _ _ _ _ q15 q17 (@Cash.Proof.aj ℝ _ _ _)
                                        have q19 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 198120⟩) rfl) q18 (Cash.L.packD _ _ q13)
                                        have q20 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                          ⟨0, 125000, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q19
                                        have q21 := @Cash.Proof.hpos ℝ q4 (⟨100000000, 0, 69314718⟩) rfl
                                        have q22 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q23 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                        have q24 := Cash.L.log2Upper _ _ q6 (Cash.Proof.left1 _ _ _ _ _ q22 q23)
                                        have q25 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                        have q26 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q14 rfl
                                        have q27 := Cash.Proof.mulL _ _ _ _ _ _ q25 q26 (@Cash.Proof.aj ℝ _ _ _)
                                        have q28 := Cash.L.posScaleD _ _ _ 1 q21 q27 (Cash.L.packD _ _ q24)
                                        have q29 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                          ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q28
                                        have q30 := @Cash.Proof.hpos ℝ q4 (⟨36453905047552092013113777, 0, 75045533149999999⟩) rfl
                                        have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨36453905047552092013113777, 0, 75045533149999999⟩) (⟨36453905047552092013113777, 0, 75045533149999999⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                        have q32 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨36453905047552092013113777, 0, 75045533149999999⟩) (⟨0, 1051837346337711966, 1500910662⟩) q14 rfl
                                        have q33 := Cash.Proof.mulL _ _ _ _ _ _ q31 q32 (@Cash.Proof.aj ℝ _ _ _)
                                        let q35 := Cash.Proof.pre p.C 1 Cash.Proof.eps
                                        let q36 := Cash.Proof.leaf ⟨1, 0, 0⟩ q35
                                        let q37 := Cash.Proof.pre (Cash.L.Lg q36) 1 Cash.Proof.eps
                                        let q38 := Cash.Proof.leaf ⟨1, 0, 0⟩ q37
                                        have q39 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q40 := Cash.Proof.left0 _ _ _ _ _ q39 (@Cash.Proof.azl ℝ q4 q36)
                                        have q41 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl)
                                        have q42 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q43 := @Cash.Proof.cLeaf ℝ q4 q35 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q44 := Cash.Proof.both _ _ _ _ _ _ _ q42 q43 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                        have q45 := @Cash.Proof.cLeaf ℝ q4 q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q46 := Cash.Proof.both _ _ _ _ _ _ _ q39 q45 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                        have q47 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q36 _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) q42)
                                          (@Cash.Proof.ajs ℝ _ q36 _)) (@abs _ _ qi2 p)
                                        have q48 := Cash.L.negD _ _ 6 q44 (Cash.L.negD _ _ 5 q46 (Cash.L.packD _ _ q47))
                                        have q50 := fun (q34 : Cash.L.D q38 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q36) (@Cash.L.linkOne ℝ q4 Cash.L.Rules.realLaw) q40
                                          (@Cash.Proof.azr ℝ q4 q38) _ 1 5 _ (@Cash.L.topD ℝ q4 q36) q41 q48 q34 rfl
                                        have q51 := @Cash.L.unpackD ℝ q4 q38 Cash.Proof.Kind.ge (Cash.L.refute _ _ q50)
                                        have q52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨125000, 0, 198120⟩) (⟨125000, 0, 198120⟩) (@Cash.Proof.epsR ℝ q4 q37) rfl
                                        have q53 := Cash.Proof.hmul _ _ _ _ _ q51 (@Cash.Proof.hpos ℝ q4 (⟨125000, 0, 198120⟩) rfl) q52
                                        let q55 := Cash.Proof.pre A 1 Cash.Proof.eps
                                        let q56 := Cash.Proof.leaf ⟨1, 0, 0⟩ q55
                                        let q57 := Cash.Proof.pre (Cash.L.Lg q56) 1 Cash.Proof.eps
                                        let q58 := Cash.Proof.leaf ⟨1, 0, 0⟩ q57
                                        let q59 := Cash.Proof.pre u 1 Cash.Proof.eps
                                        let q60 := Cash.Proof.leaf ⟨1, 0, 0⟩ q59
                                        let q61 := Cash.Proof.pre (Cash.L.Lg q60) 1 Cash.Proof.eps
                                        let q62 := Cash.Proof.leaf ⟨0, 1, 0⟩ q61
                                        have q63 := @Cash.Proof.cLeaf ℝ q4 q55 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q64 := Cash.Proof.left1 _ _ _ _ _ q63 (@Cash.Proof.azr ℝ q4 q60)
                                        let q66 := Cash.Proof.leaf ⟨10000, 0, 0⟩ q35
                                        have q67 := Cash.Proof.left1 _ _ _ _ _ q63 (@Cash.Proof.azr ℝ q4 q66)
                                        have q68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10000, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q35) rfl
                                        have q71 := fun (q69 : Cash.L.D q36 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q36) (@Cash.L.linkOne ℝ q4 Cash.L.Rules.realLaw) q40
                                          (@Cash.Proof.azr ℝ q4 q38) _ 1 5 _ q69 q41 q48 (@Cash.L.topD ℝ q4 q38) rfl
                                        have q72 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨10000, 0, 0⟩) rfl) q68 (Cash.L.refute _ _ q71)
                                        have q73 := @Cash.Proof.cLeaf ℝ q4 q35 (⟨0, 10000, 0⟩) (⟨10000, 0, 0⟩) rfl
                                        have q74 := @Cash.Proof.cLeaf ℝ q4 q55 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q75 := Cash.Proof.both _ _ _ _ _ _ _ q73 q74 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                        have q76 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q35) rfl
                                        have q77 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 10000) (@Cash.Proof.normAtom ℝ q4 p.C) q76
                                        have q78 := @Cash.Proof.cLeaf ℝ q4 q35 (⟨10000, 0, 0⟩) (⟨0, 10000, 0⟩) rfl
                                        have q79 := @Cash.Proof.ajs ℝ q4 q56 (Cash.Proof.leaf ⟨0, 10000, 0⟩ q35)
                                        have q80 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 A) (Cash.Proof.normNeg _ _ _ q77 q78) q79
                                        have q81 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q80 (And.left (And.right (@bounds _ _ qi2 _ _ _ t)))
                                        have q82 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨1, 0, 9999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q35) rfl
                                        have q83 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 9999⟩) (⟨0, 1, 9999⟩) (@Cash.Proof.epsR ℝ q4 q55) rfl
                                        have q84 := @Cash.Proof.aj ℝ q4 q36 (Cash.Proof.leaf ⟨0, 1, 9999⟩ q55)
                                        have q85 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 9999⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q82 q83 q84) (Cash.L.negD _ _ 5 q75 (Cash.L.packD _ _ q81))
                                        have q86 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 9999⟩) (⟨10000, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q55) rfl
                                        have q87 := @Cash.Proof.aj ℝ q4 q66 (Cash.Proof.leaf ⟨0, 1, 0⟩ q55)
                                        have q88 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨10000, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q68 q86 q87) q85
                                        have q89 := @Cash.Proof.cLeaf ℝ q4 q57 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        let q90 := Cash.Proof.pre (Cash.L.Lg q66) 1 Cash.Proof.eps
                                        let q91 := Cash.Proof.leaf ⟨1, 0, 0⟩ q90
                                        have q92 := Cash.Proof.left0 _ _ _ _ _ q89 (@Cash.Proof.azl ℝ q4 q91)
                                        have q93 := @Cash.Proof.cLeaf ℝ q4 q57 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q94 := @Cash.Proof.cLeaf ℝ q4 q90 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q95 := Cash.Proof.both _ _ _ _ _ _ _ q93 q94 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                        let q96 := Cash.Proof.node q58 (Cash.Proof.leaf ⟨0, 1, 0⟩ q90)
                                        have q98 := fun (q65 : Cash.L.D q56 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q66)
                                          (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q56) q67 q92 _ _ _ 7 q72 q65 q88 (Cash.L.negD _ _ _ q95 (@Cash.L.topD ℝ q4 q96)) (@Eq.refl Bool true)
                                        have q99 := And.left (And.right (And.right (@bounds _ _ qi2 _ _ _ t)))
                                        have q100 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ u A q60 _ _ (@Cash.Proof.normAtom ℝ _ u) (@Cash.Proof.normNeg ℝ _ A q56 _ (@Cash.Proof.normAtom ℝ q4 A) q74)
                                          (@Cash.Proof.aj ℝ _ q60 _)) q99
                                        let q101 := Cash.Proof.leaf ⟨1, 0, 0⟩ q61
                                        have q102 := Cash.Proof.left0 _ _ _ _ _ q89 (@Cash.Proof.azl ℝ q4 q101)
                                        have q103 := @Cash.Proof.cLeaf ℝ q4 q61 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q104 := Cash.Proof.both _ _ _ _ _ _ _ q93 q103 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                        have q106 := fun (q54 : Cash.L.D (Cash.Proof.node q58 q62) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q60)
                                          (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q56) q64 q102 _ _ 5 2 (@Cash.L.topD ℝ q4 q60) (Cash.L.refute _ _ q98) (Cash.L.packD _ _ q100) (Cash.L.negD _ _ _ q104 q54) (@Eq.refl Bool true)
                                        let q107 := Cash.Proof.leaf ⟨0, 1, 0⟩ q57
                                        have q108 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node q107 q101) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q104 (Cash.L.refute _ _ q106))
                                        have q109 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨125000, 0, 198120⟩) (⟨0, 125000, 198120⟩) (@Cash.Proof.epsR ℝ q4 q57) rfl
                                        have q110 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨125000, 0, 198120⟩) (⟨125000, 0, 198120⟩) (@Cash.Proof.epsR ℝ q4 q61) rfl
                                        have q111 := Cash.Proof.mulL _ _ _ _ _ _ q109 q110 (@Cash.Proof.aj ℝ _ _ _)
                                        have q112 := Cash.Proof.hmul _ _ _ _ _ q108 (@Cash.Proof.hpos ℝ q4 (⟨125000, 0, 198120⟩) rfl) q111
                                        have q113 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q53 q112 (@Cash.Proof.ajs ℝ _ _ _)
                                        have q114 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q29 q30 q33) q113 (@Cash.Proof.aj ℝ _ _ _)
                                        let q115 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre u 2 Cash.Proof.eps)
                                        have q116 := Cash.Proof.preB u _ _ _ 1 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                        have q117 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q116 rfl
                                        have q118 := @Cash.Proof.aLeaf ℝ q4 q61 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have q119 := @Cash.Proof.cLeaf ℝ q4 q61 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        let q120 := Cash.Proof.pre (Cash.L.Lg q115) 1 Cash.Proof.eps
                                        let q121 := Cash.Proof.leaf ⟨1, 0, 0⟩ q120
                                        have q122 := Cash.Proof.left1 _ _ _ _ _ q119 (@Cash.Proof.azr ℝ q4 q121)
                                        have q123 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q60) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q115) q117 q118 q122
                                        have q124 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨125000, 0, 198120⟩) (⟨125000, 0, 198120⟩) (@Cash.Proof.epsR ℝ q4 q120) (@Eq.refl Bool true)
                                        have q125 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨125000, 0, 198120⟩) (⟨0, 250000, 198120⟩) (@Cash.Proof.epsR ℝ q4 q61) rfl
                                        let q126 := Cash.Proof.leaf ⟨125000, 0, 198120⟩ q120
                                        let q127 := Cash.Proof.leaf ⟨0, 250000, 198120⟩ q61
                                        have q128 := Cash.Proof.mulL _ _ _ _ _ _ q124 q125 (@Cash.Proof.aj ℝ q4 q126 q127)
                                        have q129 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q123)) q128
                                        have q130 := @Cash.Proof.hpos ℝ q4 (⟨50000000, 0, 34657358⟩) rfl
                                        have q131 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                        have q132 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        have q133 := Cash.L.log2Lower _ _ q6 (Cash.Proof.left0 _ _ _ _ _ q131 q132)
                                        have q134 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q135 := Cash.Proof.both _ _ _ _ _ _ _ q131 q134 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                        have q136 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                        have q137 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q14 rfl
                                        have q138 := Cash.Proof.mulL _ _ _ _ _ _ q136 q137 (@Cash.Proof.aj ℝ _ _ _)
                                        have q139 := Cash.L.posScaleD _ _ _ 2 q130 q138 (Cash.L.negD _ _ 1 q135 (Cash.L.packD _ _ q133))
                                        have q140 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                        have q141 := Cash.Proof.both _ _ _ _ _ _ _ q42 q140 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                        have q142 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                          ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q141 q139)
                                        have q143 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨36453905047552092013113777, 0, 75045533149999999⟩) (⟨0, 36453905047552092013113777, 75045533149999999⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                        have q144 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨36453905047552092013113777, 0, 75045533149999999⟩) (⟨11570210976637689333, 0, 16510017292⟩) q14 rfl
                                        have q145 := Cash.Proof.mulL _ _ _ _ _ _ q143 q144 (@Cash.Proof.aj ℝ _ _ _)
                                        have q146 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q129 (Cash.Proof.hmul _ _ _ _ _ q142 q30 q145) (@Cash.Proof.left0 ℝ _ q126 q127 _ _ _ (@Cash.Proof.right1 ℝ _ _ _ q126 _ _
                                          (@Cash.Proof.aj ℝ _ q126 _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ q127))
                                        let q147 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre u 4 Cash.Proof.eps)
                                        have q148 := Cash.Proof.preB u _ _ _ 2 2 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                        have q149 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q148 rfl
                                        have q150 := @Cash.Proof.aLeaf ℝ q4 q120 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have q151 := @Cash.Proof.cLeaf ℝ q4 q120 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        let q152 := Cash.Proof.pre (Cash.L.Lg q147) 1 Cash.Proof.eps
                                        let q153 := Cash.Proof.leaf ⟨1, 0, 0⟩ q152
                                        have q154 := Cash.Proof.left0 _ _ _ _ _ q151 (@Cash.Proof.azl ℝ q4 q153)
                                        have q155 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q115) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q147) q149 q150 q154
                                        have q156 := @Cash.Proof.cLeaf ℝ q4 q152 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q157 := Cash.Proof.both _ _ _ _ _ _ _ q151 q156 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                        have q158 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q120) rfl
                                        have q159 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q152) rfl
                                        let q160 := Cash.Proof.leaf ⟨0, 1, 1⟩ q152
                                        have q161 := Cash.Proof.mulL _ _ _ _ _ _ q158 q159 (@Cash.Proof.aj ℝ q4 q121 q160)
                                        have q162 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) q161 (Cash.L.negD _ _ 4 q157 (Cash.L.packD _ _ q155))
                                        have q163 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node q121 q160) Cash.Proof.Kind.eq q162
                                        have q164 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 250000, 198120⟩) (⟨0, 250000, 198120⟩) (@Cash.Proof.epsR ℝ q4 q120) rfl
                                        have q165 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 250000, 198120⟩) (⟨125000, 0, 198120⟩) (@Cash.Proof.epsR ℝ q4 q152) rfl
                                        let q166 := Cash.Proof.leaf ⟨0, 250000, 198120⟩ q120
                                        have q167 := @Cash.Proof.aj ℝ q4 q166 (Cash.Proof.leaf ⟨125000, 0, 198120⟩ q152)
                                        have q168 := Cash.Proof.heqMul _ _ _ q163 (Cash.Proof.mulL _ _ _ _ _ _ q164 q165 q167)
                                        let q170 := Cash.Proof.pre u 2 q35
                                        let q171 := Cash.Proof.leaf ⟨500, 0, 0⟩ q170
                                        let q172 := Cash.Proof.pre (Cash.L.Lg q171) 1 Cash.Proof.eps
                                        let q173 := Cash.Proof.leaf ⟨1, 0, 0⟩ q172
                                        let q174 := Cash.Proof.leaf ⟨1, 0, 0⟩ q170
                                        let q175 := Cash.Proof.pre (Cash.L.Lg q174) 1 Cash.Proof.eps
                                        let q176 := Cash.Proof.leaf ⟨0, 1, 0⟩ q175
                                        let q177 := Cash.Proof.node (Cash.Proof.node q173 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q176))
                                          (Cash.Proof.leaf ⟨0, 3, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        have q178 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨125, 0, 0⟩) (⟨500, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                        have q179 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                        have q180 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have q181 := Cash.L.assemble _ _ _ _ _ _ q6 q6 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q179 q180
                                        have q182 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)
                                        have q183 := Cash.Proof.mLeaf _ _ _ (⟨25, 0, 0⟩) (⟨5, 0, 0⟩) (⟨125, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                        have q184 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                        have q185 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (⟨25, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                        have q186 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have q187 := Cash.L.assemble _ _ _ _ _ _ q182 q182 (@Cash.Proof.hpos ℝ q4 (⟨5, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨5, 0, 0⟩) rfl) q185 q186
                                        have q188 := Cash.L.assemble _ _ _ _ _ _ q187 q182 (@Cash.Proof.hpos ℝ q4 (⟨25, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨5, 0, 0⟩) rfl) q183 q184
                                        have q189 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨3, 0, 0⟩ (Cash.Proof.pre
                                          (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        have q190 := Cash.L.assemble _ _ _ _ _ _ q181 q188 (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨125, 0, 0⟩) rfl) q178 q189
                                        have q191 := Cash.Proof.mLeaf _ _ _ (⟨500, 0, 0⟩) (⟨1, 0, 0⟩) (⟨500, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q170) rfl
                                        have q192 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
                                        have q193 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have q194 := @Cash.Proof.cLeaf ℝ q4 q175 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        let q195 := Cash.Proof.leaf ⟨1, 0, 0⟩ q175
                                        have q196 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q176 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre
                                          (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q195 Cash.Proof.z Cash.Proof.z Cash.Proof.z q193 q194 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                        have q197 := Cash.Proof.left1 _ _ _ _ _ q196 (@Cash.Proof.azr ℝ q4 q173)
                                        have q198 := Cash.Proof.both _ _ _ _ _ _ _ q197 q192 (@Cash.Proof.azr ℝ q4 q173)
                                        have q199 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q190 (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q174) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q171) q191 (@Cash.Proof.left0 ℝ _ _ _ _ _ _
                                          (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) q198
                                        have q200 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨500, 0, 0⟩) (⟨500, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q170) rfl
                                        have q202 := Cash.Proof.preR u _ _ _ 2 (@Cash.Proof.epsR ℝ q4 q35)
                                        have q203 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q202 rfl
                                        have q206 := Cash.Proof.left0 _ _ _ _ _ q39 (@Cash.Proof.azl ℝ q4 q60)
                                        have q207 := @Cash.Proof.cLeaf ℝ q4 q59 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q208 := Cash.Proof.both _ _ _ _ _ _ _ q42 q207 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                        have q209 := @Cash.Proof.cLeaf ℝ q4 q59 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q210 := Cash.Proof.both _ _ _ _ _ _ _ q39 q209 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                        have q211 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ u _ q60 _ _ (@Cash.Proof.normAtom ℝ _ u) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) q42)
                                          (@Cash.Proof.ajs ℝ _ q60 _)) (And.left (@bounds _ _ qi2 _ _ _ t))
                                        have q212 := Cash.L.negD _ _ 6 q208 (Cash.L.negD _ _ 5 q210 (Cash.L.packD _ _ q211))
                                        have q214 := fun (q205 : Cash.L.D q60 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q60) (@Cash.L.linkOne ℝ q4 Cash.L.Rules.realLaw) q206
                                          (@Cash.Proof.azr ℝ q4 q101) _ 1 5 _ q205 q41 q212 (@Cash.L.topD ℝ q4 q101) rfl
                                        have q216 := fun (q204 : Cash.L.D q115 6) => Cash.L.Product.conflict _ _ _ q117 _ _ _ (Cash.L.refute _ _ q214) (Cash.L.refute _ _ q214) q204 rfl
                                        have q218 := fun (q201 : Cash.L.D q174 6) => Cash.L.Product.conflict _ _ _ q203 _ _ _ (Cash.L.refute _ _ q71) (Cash.L.refute _ _ q216) q201 rfl
                                        have q219 := @Cash.L.weaken ℝ _ q174 1 3 rfl (Cash.L.refute _ _ q218)
                                        have q220 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨500, 0, 0⟩) rfl) q200 q219
                                        have q221 := fun (q169 : Cash.L.D q177 3) => Cash.L.orClash _ _ _ _ q199 q220 q169
                                        have q222 := @Cash.L.unpackD ℝ q4 q177 Cash.Proof.Kind.eq (Cash.L.refute _ _ q221)
                                        have q223 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 125000, 198120⟩) (⟨0, 125000, 198120⟩) (@Cash.Proof.epsR ℝ q4 q172) (@Eq.refl Bool true)
                                        have q224 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 125000, 198120⟩) (⟨250000, 0, 198120⟩) q14 rfl
                                        have q225 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 125000, 198120⟩) (⟨125000, 0, 198120⟩) (@Cash.Proof.epsR ℝ q4 q175) (@Eq.refl Bool true)
                                        let q226 := Cash.Proof.leaf ⟨125000, 0, 198120⟩ q175
                                        have q227 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨250000, 0, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q226
                                        let q228 := Cash.Proof.leaf ⟨0, 125000, 198120⟩ q172
                                        have q229 := @Cash.Proof.aj ℝ q4 q228 (Cash.Proof.node (Cash.Proof.leaf ⟨250000, 0, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q226)
                                        have q230 := Cash.Proof.mulL _ _ _ _ _ _ q223 (Cash.Proof.mulL _ _ _ _ _ _ q224 q225 q227) q229
                                        have q231 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                        have q232 := Cash.Proof.mLeaf _ _ _ (⟨0, 3, 0⟩) (⟨0, 125000, 198120⟩) (⟨375000, 0, 198120⟩) q231 rfl
                                        have q233 := Cash.Proof.mulL _ _ _ _ _ _ q230 q232 (@Cash.Proof.aj ℝ _ _ _)
                                        let q235 := Cash.Proof.pre A 1 (Cash.Proof.pre u 4 Cash.Proof.eps)
                                        let q236 := Cash.Proof.leaf ⟨1, 0, 0⟩ q235
                                        let q237 := Cash.Proof.pre (Cash.L.Lg q236) 1 Cash.Proof.eps
                                        let q238 := Cash.Proof.leaf ⟨1, 0, 0⟩ q237
                                        let q239 := Cash.Proof.node q238 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q152) q107)
                                        have q240 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre u 4 Cash.Proof.eps)
                                        have q241 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL A _ _ _ 1 q240) rfl
                                        have q242 := @Cash.Proof.cLeaf ℝ q4 q152 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q243 := Cash.Proof.both _ _ _ _ _ _ _ q242 q89 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                        have q244 := Cash.Proof.left1 _ _ _ _ _ q243 (@Cash.Proof.azr ℝ q4 q238)
                                        have q245 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q56) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q147) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q236) q241
                                          (@Cash.Proof.ajs ℝ q4 q58 q153) q244
                                        have q249 := fun (q247 : Cash.L.D q147 6) => Cash.L.Product.conflict _ _ _ q149 _ _ _ (Cash.L.refute _ _ q216) (Cash.L.refute _ _ q216) q247 rfl
                                        have q251 := fun (q246 : Cash.L.D q236 6) => Cash.L.Product.conflict _ _ _ q241 _ _ _ (Cash.L.refute _ _ q98) (Cash.L.refute _ _ q249) q246 rfl
                                        have q252 := @Cash.L.weaken ℝ _ q236 1 3 rfl (Cash.L.refute _ _ q251)
                                        have q253 := fun (q234 : Cash.L.D q239 3) => Cash.L.orClash _ _ _ _ q245 q252 q234
                                        have q254 := @Cash.L.unpackD ℝ q4 q239 Cash.Proof.Kind.eq (Cash.L.refute _ _ q253)
                                        have q255 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨125000, 0, 198120⟩) (⟨125000, 0, 198120⟩) (@Cash.Proof.epsR ℝ q4 q237) rfl
                                        have q256 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨125000, 0, 198120⟩) (⟨0, 125000, 198120⟩) (@Cash.Proof.epsR ℝ q4 q152) rfl
                                        have q257 := Cash.Proof.mulL _ _ _ _ _ _ q256 q109 (@Cash.Proof.aj ℝ _ _ _)
                                        let q258 := Cash.Proof.leaf ⟨125000, 0, 198120⟩ q237
                                        let q259 := Cash.Proof.leaf ⟨0, 125000, 198120⟩ q57
                                        let q260 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 125000, 198120⟩ q152) q259
                                        have q261 := Cash.Proof.mulL _ _ _ _ _ _ q255 q257 (@Cash.Proof.aj ℝ q4 q258 q260)
                                        let q262 := Cash.Proof.node q226 q258
                                        have q263 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨250000, 0, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q262
                                        have q264 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q226 q258) q263
                                        let q265 := Cash.Proof.node (Cash.Proof.leaf ⟨250000, 0, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q262
                                        have q266 := Cash.Proof.left1 _ _ _ _ _ q264 (@Cash.Proof.aj ℝ q4 q228 q265)
                                        have q267 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨375000, 0, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q260
                                        have q268 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q228 q265) (Cash.Proof.node q260 (Cash.Proof.leaf ⟨375000, 0, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                          ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                        have q269 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q222 q233) (Cash.Proof.heqMul _ _ _ q254 q261) (Cash.Proof.both _ _ _ _ _ _ _ q266 q267 q268)
                                        have q270 := @Cash.Proof.aj ℝ q4 q166 (Cash.Proof.leaf ⟨250000, 0, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        let q271 := Cash.Proof.node q166 (Cash.Proof.leaf ⟨250000, 0, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        have q272 := Cash.Proof.right0 _ _ _ _ _ q270 (@Cash.Proof.aj ℝ q4 q271 q262)
                                        let q273 := Cash.Proof.node q271 q262
                                        have q274 := Cash.Proof.right1 _ _ _ _ _ q272 (@Cash.Proof.aj ℝ q4 q228 q273)
                                        have q275 := @Cash.Proof.cLeaf ℝ q4 q152 (⟨125000, 0, 198120⟩) (⟨0, 125000, 198120⟩) rfl
                                        have q276 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨0, 125000, 198120⟩ q152) q259 (Cash.Proof.leaf ⟨125000, 0, 198120⟩ q152) Cash.Proof.z q259 q275 (@Cash.Proof.azl ℝ q4 q259)
                                        have q277 := @Cash.Proof.aj ℝ q4 q259 (Cash.Proof.leaf ⟨375000, 0, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        have q278 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q228 q273) (Cash.Proof.node q259 (Cash.Proof.leaf ⟨375000, 0, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                          ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                        have q279 := Cash.Proof.both _ _ _ _ _ _ _ q274 (Cash.Proof.right0 _ _ _ _ _ q276 q277) q278
                                        have q280 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q168 q269 q279
                                        have q281 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 36453905047552092013113777, 75045533149999999⟩ Cash.Proof.eps) q228
                                        have q282 := @Cash.Proof.aLeaf ℝ q4 q120 (⟨125000, 0, 198120⟩) (⟨0, 250000, 198120⟩) (⟨0, 125000, 198120⟩) rfl
                                        have q283 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨11570210976637689333, 0, 16510017292⟩) (⟨250000, 0, 198120⟩)
                                          (⟨11570210997470939333, 0, 16510017292⟩) rfl
                                        let q284 := Cash.Proof.leaf ⟨0, 125000, 198120⟩ q120
                                        have q285 := @Cash.Proof.aj ℝ q4 q284 (Cash.Proof.leaf ⟨11570210997470939333, 0, 16510017292⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        let q286 := Cash.Proof.node q284 (Cash.Proof.leaf ⟨11570210997470939333, 0, 16510017292⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        have q287 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q282 q283 q285) (@Cash.Proof.aj ℝ q4 q286 q262)
                                        let q288 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 36453905047552092013113777, 75045533149999999⟩ Cash.Proof.eps) q228
                                        let q289 := Cash.Proof.node q286 q262
                                        have q290 := Cash.Proof.both _ _ _ _ _ _ _ q281 q287 (@Cash.Proof.aj ℝ q4 q288 q289)
                                        let q291 := Cash.Proof.node q259 q127
                                        have q292 := @Cash.Proof.aj ℝ q4 q291 (Cash.Proof.leaf ⟨375000, 0, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        have q293 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q127 q259) q292
                                        have q294 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q288 q289) (Cash.Proof.node q291 (Cash.Proof.leaf ⟨375000, 0, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                          ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                        have q295 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q146 q280 (Cash.Proof.both _ _ _ _ _ _ _ q290 q293 q294)
                                        have q296 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨36453905047552092013113777, 0, 75045533149999999⟩) (⟨0, 36453905047552092013113777, 75045533149999999⟩) rfl
                                        have q297 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨0, 36453905047552092013113777, 75045533149999999⟩ Cash.Proof.eps) q228 (Cash.Proof.leaf
                                          ⟨36453905047552092013113777, 0, 75045533149999999⟩ Cash.Proof.eps) Cash.Proof.z q228 q296 (@Cash.Proof.azl ℝ q4 q228)
                                        have q298 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1051837346337711966, 1500910662⟩)
                                          (⟨11570210997470939333, 0, 16510017292⟩) (⟨26822301101, 0, 2358573898⟩) rfl
                                        have q299 := @Cash.Proof.aj ℝ q4 q284 (Cash.Proof.leaf ⟨26822301101, 0, 2358573898⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        let q300 := Cash.Proof.node q284 (Cash.Proof.leaf ⟨26822301101, 0, 2358573898⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        have q301 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q298 q299) (@Cash.Proof.aj ℝ q4 q300 q262)
                                        let q302 := Cash.Proof.node q300 q262
                                        have q303 := Cash.Proof.both _ _ _ _ _ _ _ q297 q301 (@Cash.Proof.aj ℝ q4 q228 q302)
                                        have q304 := @Cash.Proof.aLeaf ℝ q4 q57 (⟨0, 125000, 198120⟩) (⟨0, 125000, 198120⟩) (⟨0, 250000, 198120⟩) rfl
                                        have q305 := @Cash.Proof.aLeaf ℝ q4 q61 (⟨125000, 0, 198120⟩) (⟨0, 250000, 198120⟩) (⟨0, 125000, 198120⟩) rfl
                                        have q306 := Cash.Proof.both _ _ _ _ _ _ _ q304 q305 (@Cash.Proof.aj ℝ _ _ _)
                                        let q307 := Cash.Proof.leaf ⟨125000, 0, 198120⟩ q37
                                        have q308 := @Cash.Proof.ajs ℝ q4 q307 (Cash.Proof.leaf ⟨375000, 0, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        let q309 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 250000, 198120⟩ q57) (Cash.Proof.leaf ⟨0, 125000, 198120⟩ q61)
                                        let q310 := Cash.Proof.node (Cash.Proof.leaf ⟨375000, 0, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q307
                                        have q311 := Cash.Proof.both _ _ _ _ _ _ _ q306 q308 (@Cash.Proof.aj ℝ q4 q309 q310)
                                        have q312 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q228 q302) (Cash.Proof.node q309 q310)
                                        have q313 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q114 q295 (Cash.Proof.both _ _ _ _ _ _ _ q303 q311 q312)
                                        have q316 := fun (q314 : Cash.L.D q96 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q66) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q56) q67 q92 _ _ _ 1 q72
                                          (@Cash.L.topD ℝ q4 q56) q88 (@Cash.L.negD ℝ _ q96 _ 2 q95 q314) rfl
                                        have q317 := @Cash.L.unpackD ℝ q4 q96 Cash.Proof.Kind.ge (Cash.L.refute _ _ q316)
                                        have q318 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨250000, 0, 198120⟩) (⟨250000, 0, 198120⟩) (@Cash.Proof.epsR ℝ q4 q57) rfl
                                        have q319 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨250000, 0, 198120⟩) (⟨0, 250000, 198120⟩) (@Cash.Proof.epsR ℝ q4 q90) rfl
                                        have q320 := Cash.Proof.mulL _ _ _ _ _ _ q318 q319 (@Cash.Proof.aj ℝ _ _ _)
                                        have q321 := Cash.Proof.hmul _ _ _ _ _ q317 (@Cash.Proof.hpos ℝ q4 (⟨250000, 0, 198120⟩) rfl) q320
                                        let q323 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ q59)) 1 Cash.Proof.eps
                                        let q324 := Cash.Proof.leaf ⟨1, 0, 0⟩ q323
                                        let q325 := Cash.Proof.node q324 (Cash.Proof.node q62 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                        have q326 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨3, 0, 0⟩ q59)
                                        have q327 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q59) rfl
                                        have q328 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q101
                                        have q329 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q330 := Cash.Proof.both _ _ _ _ _ _ _ q103 q329 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                        have q331 := Cash.Proof.left1 _ _ _ _ _ q330 (@Cash.Proof.azr ℝ q4 q324)
                                        have q332 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q5 (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q60) q326 q327 q328 q331
                                        have q333 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q59) rfl
                                        have q334 := @Cash.L.weaken ℝ _ q60 1 3 rfl (Cash.L.refute _ _ q214)
                                        have q335 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨3, 0, 0⟩) rfl) q333 q334
                                        have q336 := fun (q322 : Cash.L.D q325 3) => Cash.L.orClash _ _ _ _ q332 q335 q322
                                        have q337 := @Cash.L.unpackD ℝ q4 q325 Cash.Proof.Kind.eq (Cash.L.refute _ _ q336)
                                        have q338 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 125000, 198120⟩) (⟨0, 125000, 198120⟩) (@Cash.Proof.epsR ℝ q4 q323) (@Eq.refl Bool true)
                                        have q339 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 125000, 198120⟩) (⟨125000, 0, 198120⟩) (@Cash.Proof.epsR ℝ q4 q61) rfl
                                        have q340 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 125000, 198120⟩) (⟨125000, 0, 198120⟩) q16 rfl
                                        have q341 := Cash.Proof.mulL _ _ _ _ _ _ q339 q340 (@Cash.Proof.aj ℝ _ _ _)
                                        let q342 := Cash.Proof.leaf ⟨125000, 0, 198120⟩ q61
                                        have q343 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 125000, 198120⟩ q323) (Cash.Proof.node q342 (Cash.Proof.leaf ⟨125000, 0, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                          ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                        have q344 := Cash.Proof.heqMul _ _ _ q337 (Cash.Proof.mulL _ _ _ _ _ _ q338 q341 q343)
                                        have q345 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q321 q344 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ q342 _ _ _ _ (@Cash.Proof.aj ℝ _ _ q342) (@Cash.Proof.aj ℝ _ _ _)
                                          (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                        let q347 := Cash.Proof.pre u 3 q35
                                        let q348 := Cash.Proof.leaf ⟨1500, 0, 0⟩ q347
                                        let q349 := Cash.Proof.pre (Cash.L.Lg q348) 1 Cash.Proof.eps
                                        let q350 := Cash.Proof.leaf ⟨0, 1, 0⟩ q349
                                        let q351 := Cash.Proof.node (Cash.Proof.node q173 q324) q350
                                        have q352 := Cash.Proof.preB u _ _ _ 2 1 (@Cash.Proof.epsR ℝ q4 q35)
                                        have q353 := Cash.Proof.mLeaf _ _ _ (⟨500, 0, 0⟩) (⟨3, 0, 0⟩) (⟨1500, 0, 0⟩) q352 rfl
                                        have q354 := @Cash.Proof.cLeaf ℝ q4 q172 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q355 := @Cash.Proof.cLeaf ℝ q4 q323 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q356 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q172) (Cash.Proof.leaf ⟨0, 1, 0⟩ q323) q173 q324 Cash.Proof.z Cash.Proof.z Cash.Proof.z q354 q355 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                        let q357 := Cash.Proof.leaf ⟨1, 0, 0⟩ q349
                                        have q358 := Cash.Proof.left0 _ _ _ _ _ q356 (@Cash.Proof.azl ℝ q4 q357)
                                        have q359 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q171) q326 (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q348) q353 (@Cash.Proof.aj ℝ q4 q173 q324) q358
                                        have q360 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1500, 0, 0⟩) (⟨1500, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q347) rfl
                                        let q362 := Cash.Proof.leaf ⟨1, 0, 0⟩ q347
                                        have q363 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q352 rfl
                                        have q365 := fun (q361 : Cash.L.D q362 6) => Cash.L.Product.conflict _ _ _ q363 _ _ _ (Cash.L.refute _ _ q218) (Cash.L.refute _ _ q214) q361 rfl
                                        have q366 := @Cash.L.weaken ℝ _ q362 1 3 rfl (Cash.L.refute _ _ q365)
                                        have q367 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1500, 0, 0⟩) rfl) q360 q366
                                        have q368 := @Cash.Proof.cLeaf ℝ q4 q349 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q369 := @Cash.Proof.cLeaf ℝ q4 q172 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q370 := @Cash.Proof.cLeaf ℝ q4 q323 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q371 := @Cash.Proof.both ℝ _ q173 q324 (Cash.Proof.leaf ⟨0, 1, 0⟩ q172) (Cash.Proof.leaf ⟨0, 1, 0⟩ q323) Cash.Proof.z Cash.Proof.z Cash.Proof.z q369 q370 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                        have q372 := Cash.Proof.both _ _ _ _ _ _ _ q371 q368 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                        have q374 := fun (q346 : Cash.L.D q351 3) => Cash.L.orClash _ _ _ _ q359 q367 (Cash.L.negD _ _ _ q372 q346)
                                        have q375 := @Cash.L.unpackD ℝ q4 q351 Cash.Proof.Kind.eq (Cash.L.refute _ _ q374)
                                        have q376 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨125000, 0, 198120⟩) (⟨0, 125000, 198120⟩) (@Cash.Proof.epsR ℝ q4 q349) rfl
                                        have q377 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨125000, 0, 198120⟩) (⟨125000, 0, 198120⟩) (@Cash.Proof.epsR ℝ q4 q172) rfl
                                        have q378 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨125000, 0, 198120⟩) (⟨125000, 0, 198120⟩) (@Cash.Proof.epsR ℝ q4 q323) rfl
                                        let q379 := Cash.Proof.leaf ⟨125000, 0, 198120⟩ q172
                                        let q380 := Cash.Proof.leaf ⟨125000, 0, 198120⟩ q323
                                        have q381 := Cash.Proof.mulL _ _ _ _ _ _ q377 q378 (@Cash.Proof.aj ℝ q4 q379 q380)
                                        let q382 := Cash.Proof.leaf ⟨0, 125000, 198120⟩ q349
                                        have q383 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q379 q380) q382
                                        have q384 := Cash.Proof.heqMul _ _ _ q375 (Cash.Proof.mulL _ _ _ _ _ _ q381 q376 q383)
                                        let q386 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf
                                          ⟨0, 1, 3⟩ q90) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 3⟩ q37))
                                        have q387 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                        have q388 := @Cash.Proof.cLeaf ℝ q4 q37 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q389 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                        have q390 := @Cash.Proof.left1 ℝ _ q91 (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre
                                          (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) Cash.Proof.z q91 q389 (@Cash.Proof.azr ℝ q4 q91)
                                        have q391 := Cash.Proof.both _ _ _ _ _ _ _ q390 q388 (@Cash.Proof.azr ℝ q4 q91)
                                        have q392 := Cash.Proof.both _ _ _ _ _ _ _ q387 q391 (@Cash.Proof.azl ℝ q4 q91)
                                        have q393 := Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨625, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                        have q394 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                        have q395 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                                        have q396 := Cash.L.assemble _ _ _ _ _ _ q181 q181 (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl) q394 q395
                                        have q397 := Cash.Proof.mLeaf _ _ _ (⟨25, 0, 0⟩) (⟨25, 0, 0⟩) (⟨625, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                        have q398 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                                        have q399 := Cash.L.assemble _ _ _ _ _ _ q187 q187 (@Cash.Proof.hpos ℝ q4 (⟨25, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨25, 0, 0⟩) rfl) q397 q398
                                        have q400 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre
                                          (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        have q401 := Cash.L.assemble _ _ _ _ _ _ q396 q399 (@Cash.Proof.hpos ℝ q4 (⟨16, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨625, 0, 0⟩) rfl) q393 q400
                                        have q402 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q38
                                        have q403 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨4, 0, 0⟩
                                          (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q38)
                                        have q404 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q401 (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q36) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q66) q76 (Cash.Proof.left1 _ _ _ _ _ q402 q403) q392
                                        have q405 := @Cash.L.weaken ℝ _ q36 1 3 rfl (Cash.L.refute _ _ q71)
                                        have q406 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨10000, 0, 0⟩) rfl) q68 q405
                                        have q407 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) q14 rfl
                                        have q408 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 3⟩) (⟨4, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q37) rfl
                                        have q409 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 3⟩) (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q90) rfl
                                        have q410 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) q231 rfl
                                        have q411 := Cash.Proof.mulL _ _ _ _ _ _ q409 q410 (@Cash.Proof.aj ℝ _ q91 _)
                                        let q412 := Cash.Proof.node q91 (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        let q413 := Cash.Proof.leaf ⟨0, 1, 0⟩ q37
                                        have q414 := Cash.Proof.mulL _ _ _ _ _ _ q411 q408 (@Cash.Proof.aj ℝ q4 q412 q413)
                                        have q415 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node q412 q413)
                                        have q416 := @Cash.Proof.cLeaf ℝ q4 q37 (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) rfl
                                        have q417 := @Cash.Proof.cLeaf ℝ q4 q90 (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) rfl
                                        have q418 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q419 := Cash.Proof.both _ _ _ _ _ _ _ q417 q418 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                        have q420 := Cash.Proof.both _ _ _ _ _ _ _ q419 q416 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                        have q421 := Cash.Proof.both _ _ _ _ _ _ _ q134 q420 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                        have q423 := fun (q385 : Cash.L.D q386 3) => have q422 := (Cash.L.posScaleD _ _ _ 3 (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q407 q414 q415)
                                          (Cash.L.negD _ _ _ q421 q385) :); (Cash.L.orClash _ _ _ _ q404 q406 q422 :)
                                        have q424 := @Cash.L.unpackD ℝ q4 q386 Cash.Proof.Kind.eq (Cash.L.refute _ _ q423)
                                        have q425 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1000000, 198120⟩) (⟨0, 1000000, 198120⟩) q14 rfl
                                        have q426 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 3⟩) (⟨0, 1000000, 198120⟩) (⟨0, 250000, 198120⟩) (@Cash.Proof.epsR ℝ q4 q37) rfl
                                        have q427 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 3⟩) (⟨0, 1000000, 198120⟩) (⟨250000, 0, 198120⟩) (@Cash.Proof.epsR ℝ q4 q90) rfl
                                        have q428 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1000000, 198120⟩) (⟨0, 1000000, 198120⟩) q231 rfl
                                        have q429 := Cash.Proof.mulL _ _ _ _ _ _ q427 q428 (@Cash.Proof.aj ℝ _ _ _)
                                        let q430 := Cash.Proof.leaf ⟨250000, 0, 198120⟩ q90
                                        let q431 := Cash.Proof.node q430 (Cash.Proof.leaf ⟨0, 1000000, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        let q432 := Cash.Proof.leaf ⟨0, 250000, 198120⟩ q37
                                        have q433 := Cash.Proof.mulL _ _ _ _ _ _ q429 q426 (@Cash.Proof.aj ℝ q4 q431 q432)
                                        have q434 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1000000, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node q431 q432)
                                        have q435 := Cash.Proof.heqMul _ _ _ q424 (Cash.Proof.mulL _ _ _ _ _ _ q425 q433 q434)
                                        have q436 := @Cash.Proof.ajs ℝ q4 q380 (Cash.Proof.leaf ⟨0, 1000000, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        let q437 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1000000, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q380
                                        have q438 := Cash.Proof.left1 _ _ _ _ _ q436 (@Cash.Proof.aj ℝ q4 q379 q437)
                                        let q439 := Cash.Proof.node q382 q430
                                        have q440 := @Cash.Proof.aj ℝ q4 q439 (Cash.Proof.leaf ⟨0, 1000000, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        have q441 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q382 q430) q440
                                        let q442 := Cash.Proof.node q439 (Cash.Proof.leaf ⟨0, 1000000, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        have q443 := Cash.Proof.right0 _ _ _ _ _ q441 (@Cash.Proof.aj ℝ q4 q442 q432)
                                        have q444 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q379 q437) (Cash.Proof.node q442 q432)
                                        have q445 := Cash.Proof.hadd _ _ _ _ _ q384 q435 (Cash.Proof.both _ _ _ _ _ _ _ q438 q443 q444)
                                        have q446 := Cash.Proof.mLeaf _ _ _ (⟨193493, 0, 0⟩) (⟨1, 0, 0⟩) (⟨193493, 0, 0⟩) q9 rfl
                                        have q447 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                        have q448 := Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 0⟩) (⟨1, 0, 0⟩) (⟨83333, 0, 0⟩) q447 rfl
                                        have q449 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 193493, 0⟩) (⟨193493, 0, 0⟩) rfl
                                        have q450 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨83333, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        have q451 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q6 q182 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨5, 0, 0⟩) rfl) q446 q448 (Cash.Proof.left0 _ _ _ _ _ q449 q450)
                                          (@Eq.refl Bool true)
                                        have q452 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨83333, 0, 0⟩) (⟨0, 83333, 0⟩) rfl
                                        have q453 := Cash.Proof.both _ _ _ _ _ _ _ q449 q452 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                        have q454 := Cash.Proof.mLeaf _ _ _ (⟨193493, 0, 0⟩) (⟨1, 0, 193492⟩) (⟨1, 0, 0⟩) q14 rfl
                                        have q455 := Cash.Proof.mLeaf _ _ _ (⟨0, 83333, 0⟩) (⟨1, 0, 193492⟩) (⟨0, 83333, 193492⟩) q231 rfl
                                        have q456 := Cash.Proof.mulL _ _ _ _ _ _ q454 q455 (@Cash.Proof.aj ℝ _ _ _)
                                        have q457 := Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 193492⟩) rfl) q456 (Cash.L.negD _ _ 1 q453 (Cash.L.packD _ _ q451))
                                        have q458 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 83333, 193492⟩) (⟨83333, 0, 193492⟩) rfl
                                        have q459 := Cash.Proof.both _ _ _ _ _ _ _ q134 q458 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                        have q460 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                          ⟨83333, 0, 193492⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q459 q457)
                                        have q461 := @Cash.Proof.hpos ℝ q4 (⟨120933125000, 0, 16510017292⟩) rfl
                                        have q462 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨120933125000, 0, 16510017292⟩) (⟨0, 120933125000, 16510017292⟩) q14 rfl
                                        have q463 := Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 193492⟩) (⟨120933125000, 0, 16510017292⟩) (⟨625000, 0, 198120⟩) q231 rfl
                                        have q464 := Cash.Proof.mulL _ _ _ _ _ _ q462 q463 (@Cash.Proof.aj ℝ _ _ _)
                                        have q465 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1000000, 198120⟩) (⟨0, 120933125000, 16510017292⟩)
                                          (⟨0, 29180875000, 2358573898⟩) rfl
                                        have q466 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 29180875000, 2358573898⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q380
                                        let q467 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 29180875000, 2358573898⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q380
                                        have q468 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q465 q466) (@Cash.Proof.aj ℝ q4 q379 q467)
                                        have q469 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1000000, 198120⟩) (⟨625000, 0, 198120⟩) (⟨0, 375000, 198120⟩) rfl
                                        have q470 := @Cash.Proof.aj ℝ q4 q439 (Cash.Proof.leaf ⟨0, 375000, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        let q471 := Cash.Proof.node q439 (Cash.Proof.leaf ⟨0, 375000, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        have q472 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q469 q470) (@Cash.Proof.aj ℝ q4 q471 q432)
                                        have q473 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q379 q467) (Cash.Proof.node q471 q432)
                                        have q474 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q445 (Cash.Proof.hmul _ _ _ _ _ q460 q461 q464) (Cash.Proof.both _ _ _ _ _ _ _ q468 q472 q473)
                                        have q476 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1500, 0, 0⟩) rfl) q360 (@Cash.L.topD ℝ q4 q362)
                                        have q477 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q4 u)
                                        have q478 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 p.C) (Cash.Proof.powDouble _ _ _ _ q477 q117) q203
                                        have q479 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 500) q478 q191
                                        have q480 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 3) (@Cash.Proof.normAtom ℝ q4 u) q327
                                        have q481 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q477 q117) q149
                                        have q482 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 A) q481 q241
                                        have q483 := @Cash.Proof.cLeaf ℝ q4 q235 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q484 := @Cash.Proof.aj ℝ q4 q348 (Cash.Proof.leaf ⟨0, 1, 0⟩ q235)
                                        have q485 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q479 q480 q353) (Cash.Proof.normNeg _ _ _ q482 q483) q484
                                        have q487 := Cash.Proof.mLeaf _ _ _ (⟨1500, 0, 0⟩) (⟨1, 0, 1499⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q347) rfl
                                        have q488 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1499⟩) (⟨0, 1, 1499⟩) (@Cash.Proof.epsR ℝ q4 q235) rfl
                                        have q489 := Cash.Proof.mulL _ _ _ _ _ _ q487 q488 (@Cash.Proof.aj ℝ _ q362 _)
                                        have q491 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1499⟩) (⟨1500, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q235) rfl
                                        have q493 := @Cash.Proof.cLeaf ℝ q4 q235 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q494 := @Cash.Proof.left1 ℝ _ q348 (Cash.Proof.leaf ⟨0, 1, 0⟩ q235) q236 Cash.Proof.z q348 q493 (@Cash.Proof.azr ℝ q4 q348)
                                        have q495 := @Cash.Proof.cLeaf ℝ q4 q237 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q496 := Cash.Proof.left0 _ _ _ _ _ q495 (@Cash.Proof.azl ℝ q4 q357)
                                        have q497 := @Cash.Proof.cLeaf ℝ q4 q237 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q498 := Cash.Proof.both _ _ _ _ _ _ _ q497 q368 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                        have q502 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨125000, 0, 198120⟩) (⟨0, 125000, 198120⟩) (@Cash.Proof.epsR ℝ q4 q237) rfl
                                        have q503 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨125000, 0, 198120⟩) (⟨125000, 0, 198120⟩) (@Cash.Proof.epsR ℝ q4 q349) rfl
                                        have q504 := Cash.Proof.mulL _ _ _ _ _ _ q502 q503 (@Cash.Proof.aj ℝ _ _ _)
                                        let q507 := Cash.Proof.node (Cash.Proof.node q121 q176) q38
                                        have q508 := @Cash.Proof.cLeaf ℝ q4 q120 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q509 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q120) q195 q121 Cash.Proof.z q195 q508 (@Cash.Proof.azl ℝ q4 q195)
                                        have q510 := Cash.Proof.both _ _ _ _ _ _ _ q509 q388 (@Cash.Proof.azr ℝ q4 q195)
                                        have q511 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q36) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q115) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q174) q203
                                          (@Cash.Proof.ajs ℝ q4 q38 q121) q510
                                        have q512 := @Cash.Proof.cLeaf ℝ q4 q37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q513 := @Cash.Proof.cLeaf ℝ q4 q120 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q514 := @Cash.Proof.both ℝ _ q121 q176 (Cash.Proof.leaf ⟨0, 1, 0⟩ q120) q195 Cash.Proof.z Cash.Proof.z Cash.Proof.z q513 q194 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                        have q515 := Cash.Proof.both _ _ _ _ _ _ _ q514 q512 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                        have q517 := fun (q506 : Cash.L.D q507 3) => Cash.L.orClash _ _ _ _ q511 q219 (Cash.L.negD _ _ _ q515 q506)
                                        have q518 := @Cash.L.unpackD ℝ q4 q507 Cash.Proof.Kind.eq (Cash.L.refute _ _ q517)
                                        have q519 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨125000, 0, 198120⟩) (⟨0, 125000, 198120⟩) (@Cash.Proof.epsR ℝ q4 q175) rfl
                                        let q520 := Cash.Proof.leaf ⟨0, 125000, 198120⟩ q175
                                        have q521 := Cash.Proof.mulL _ _ _ _ _ _ q124 q519 (@Cash.Proof.aj ℝ q4 q126 q520)
                                        have q522 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q126 q520) q307
                                        have q523 := Cash.Proof.heqMul _ _ _ q518 (Cash.Proof.mulL _ _ _ _ _ _ q521 q52 q522)
                                        have q525 := @Cash.Proof.aLeaf ℝ q4 q37 (⟨0, 250000, 198120⟩) (⟨125000, 0, 198120⟩) (⟨0, 125000, 198120⟩) rfl
                                        have q526 := @Cash.Proof.cLeaf ℝ q4 q349 (⟨0, 125000, 198120⟩) (⟨125000, 0, 198120⟩) rfl
                                        have q527 := @Cash.Proof.left0 ℝ _ q382 q430 (Cash.Proof.leaf ⟨125000, 0, 198120⟩ q349) Cash.Proof.z q430 q526 (@Cash.Proof.azl ℝ q4 q430)
                                        have q528 := @Cash.Proof.aj ℝ q4 q430 (Cash.Proof.leaf ⟨0, 375000, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        let q529 := Cash.Proof.node q430 (Cash.Proof.leaf ⟨0, 375000, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        let q530 := Cash.Proof.leaf ⟨0, 125000, 198120⟩ q37
                                        have q531 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q527 q528) q525 (@Cash.Proof.aj ℝ q4 q529 q530)
                                        have q532 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨0, 29180875000, 2358573898⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q126
                                        let q533 := Cash.Proof.node q520 (Cash.Proof.leaf ⟨0, 125000, 198120⟩ q237)
                                        let q534 := Cash.Proof.node q126 (Cash.Proof.leaf ⟨0, 29180875000, 2358573898⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        let q535 := Cash.Proof.node q380 q533
                                        have q536 := Cash.Proof.both _ _ _ _ _ _ _ q532 (@Cash.Proof.aj ℝ q4 q380 q533) (@Cash.Proof.aj ℝ q4 q534 q535)
                                        let q537 := Cash.Proof.node q534 q535
                                        have q538 := Cash.Proof.left1 _ _ _ _ _ q536 (@Cash.Proof.aj ℝ q4 q379 q537)
                                        have q539 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q379 q537) (Cash.Proof.node q529 q530)
                                        have q541 := @Cash.Proof.cLeaf ℝ q4 q323 (⟨0, 125000, 198120⟩) (⟨125000, 0, 198120⟩) rfl
                                        have q542 := @Cash.Proof.right0 ℝ _ q380 q533 (Cash.Proof.leaf ⟨0, 125000, 198120⟩ q323) Cash.Proof.z q533 q541 (@Cash.Proof.azl ℝ q4 q533)
                                        have q543 := Cash.Proof.right1 _ _ _ _ _ q542 (@Cash.Proof.aj ℝ q4 q534 q533)
                                        have q544 := @Cash.Proof.aj ℝ q4 q379 (Cash.Proof.node q534 q533)
                                        have q545 := @Cash.Proof.cLeaf ℝ q4 q90 (⟨0, 250000, 198120⟩) (⟨250000, 0, 198120⟩) rfl
                                        have q546 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 375000, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        have q547 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨125000, 0, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q530
                                        let q548 := Cash.Proof.node (Cash.Proof.leaf ⟨125000, 0, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q530
                                        have q549 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 375000, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q548
                                        have q550 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q545 q546) q547 q549
                                        have q551 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨250000, 0, 198120⟩ q57) q342) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 375000, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                          ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q548)
                                        have q552 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q543 q544) (Cash.Proof.left1 _ _ _ _ _ q550 q551) (@Cash.Proof.aj ℝ _ _ _)
                                        have q554 := @Cash.Proof.cLeaf ℝ q4 q172 (⟨0, 125000, 198120⟩) (⟨125000, 0, 198120⟩) rfl
                                        have q555 := @Cash.Proof.cLeaf ℝ q4 q120 (⟨0, 125000, 198120⟩) (⟨125000, 0, 198120⟩) rfl
                                        have q556 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨26822301101, 0, 2358573898⟩) (⟨0, 29180875000, 2358573898⟩)
                                          (⟨0, 1, 0⟩) rfl
                                        have q557 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        have q558 := @Cash.Proof.cLeaf ℝ q4 q175 (⟨125000, 0, 198120⟩) (⟨0, 125000, 198120⟩) rfl
                                        have q559 := @Cash.Proof.cLeaf ℝ q4 q237 (⟨125000, 0, 198120⟩) (⟨0, 125000, 198120⟩) rfl
                                        have q560 := @Cash.Proof.both ℝ _ q226 q258 q520 (Cash.Proof.leaf ⟨0, 125000, 198120⟩ q237) Cash.Proof.z Cash.Proof.z Cash.Proof.z q558 q559 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                        have q561 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        have q562 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q555 q556 q557) q560 q561
                                        have q563 := @Cash.Proof.cLeaf ℝ q4 q57 (⟨0, 250000, 198120⟩) (⟨250000, 0, 198120⟩) rfl
                                        have q564 := @Cash.Proof.cLeaf ℝ q4 q61 (⟨0, 125000, 198120⟩) (⟨125000, 0, 198120⟩) rfl
                                        have q565 := Cash.Proof.both _ _ _ _ _ _ _ q563 q564 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                        have q566 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨375000, 0, 198120⟩) (⟨0, 375000, 198120⟩) rfl
                                        have q567 := @Cash.Proof.cLeaf ℝ q4 q37 (⟨125000, 0, 198120⟩) (⟨0, 125000, 198120⟩) rfl
                                        have q568 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨125000, 0, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        have q569 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨125000, 0, 198120⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        have q570 := Cash.Proof.both _ _ _ _ _ _ _ q566 (Cash.Proof.right1 _ _ _ _ _ q567 q568) q569
                                        have q571 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q554 q562 q557) (Cash.Proof.both _ _ _ _ _ _ _ q565 q570 q569) (@Cash.Proof.aj ℝ _ _ _)
                                        have q574 := fun (q1 : (¬500 * (p.C * u ^ 2) * (3 * u) ≤ A * u ^ 4 :)) => have q486 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q485 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                                          have q490 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1499⟩) rfl) q489 (Cash.L.packD _ _ q486) :); have q492 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1500, 0, 0⟩) rfl)
                                          (Cash.Proof.mulL _ _ _ _ _ _ q360 q491 q484) q490 :); have q500 := (fun (q475 : Cash.L.D (Cash.Proof.node q238 q350) 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                                          (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q348) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q236) q494 q496 _ _ _ 6 q476 (Cash.L.refute _ _ q251) q492 (Cash.L.negD _ _ _ q498 q475)
                                          (@Eq.refl Bool true) :); have q501 := (@Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q237) q357) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q498 (Cash.L.refute _ _ q500)) :);
                                          have q505 := (Cash.Proof.hmul _ _ _ _ _ q501 (@Cash.Proof.hpos ℝ q4 (⟨125000, 0, 198120⟩) rfl) q504 :); have q524 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q505 q523
                                          (@Cash.Proof.both ℝ _ _ _ _ q307 _ _ _ (@Cash.Proof.right1 ℝ _ q126 q520 _ _ _ (@Cash.Proof.ajs ℝ _ _ q520) (@Cash.Proof.aj ℝ _ q126 _)) (@Cash.Proof.aj ℝ _ _ q307) (@Cash.Proof.aj ℝ _ _ _)) :);
                                          have q540 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q474 q524 (Cash.Proof.both _ _ _ _ _ _ _ q538 q531 q539) :);
                                          have q553 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q345 q540 q552 :); have q572 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q313 q553 q571 :);
                                          have q573 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q20 q572 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q134 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :);
                                          (Cash.Proof.hfalse q573 :)
                                        exact Classical.byContradiction q574)) (by positivity)

end Tune
end Plan
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
